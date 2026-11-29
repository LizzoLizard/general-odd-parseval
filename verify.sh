#!/bin/sh
# Check everything in this bundle. Needs Lean 4.15.0 on PATH (see lean-toolchain) and python3.
set -eu
cd "$(dirname "$0")"
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== 1. Lean version"
lean --version | grep -q 'version 4\.15\.0' || fail "need Lean 4.15.0, found: $(lean --version)"
lean --version

echo "== 2. SHA-256 checksums"
if command -v sha256sum >/dev/null 2>&1; then (cd lean && sha256sum -c SHA256SUMS) || fail "checksum mismatch"
else (cd lean && shasum -a 256 -c SHA256SUMS) || fail "checksum mismatch"; fi

echo "== 3. Forbidden tokens outside comments"
for f in lean/ChallengeDefs.lean lean/Solution.lean lean/GeneralOddParseval.lean; do
  hits=$(python3 tools/strip_comments.py "$f" | grep -n -E \
    '(^|[^A-Za-z0-9_.])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option|opaque)([^A-Za-z0-9_]|$)' || true)
  [ -z "$hits" ] || { echo "$hits"; fail "forbidden token in $f"; }
  echo "$f: clean"
done

echo "== 4. Compile"
build=$(mktemp -d "${TMPDIR:-/tmp}/gop.XXXXXX")
trap 'rm -rf "$build"' EXIT
for m in ChallengeDefs Challenge GeneralOddParseval Solution; do
  start=$(date +%s)
  LEAN_PATH="$build" lean -o "$build/$m.olean" "lean/$m.lean" > "$build/$m.log" 2>&1 \
    || { cat "$build/$m.log"; fail "$m did not compile"; }
  if [ "$m" != Challenge ] && grep -q -E 'error|declaration uses .sorry.' "$build/$m.log"; then
    cat "$build/$m.log"; fail "$m reported errors"; fi
  echo "$m: compiled in $(( $(date +%s) - start )) s"
done

echo "== 5. Comparator: Solution proves exactly the statements in Challenge"
LEAN_PATH="$build" lean/check_comparator.sh > "$build/cmp.out" 2>&1 || { cat "$build/cmp.out"; fail "comparator check failed"; }
cat "$build/cmp.out"

echo "== 6. Axioms of the 24 theorems in the proof file"
cat > "$build/Check.lean" <<'LEAN'
import GeneralOddParseval
#print axioms GeneralOddParseval.unconstrained_exact_residue
#print axioms GeneralOddParseval.balanced_tierA_no_nl
#print axioms GeneralOddParseval.balanced_tierB_no_nl
#print axioms GeneralOddParseval.parsevalBalPeak_exact
#print axioms GeneralOddParseval.infinitely_many_odd_beat_balanced_parseval
#print axioms GeneralOddParseval.infinitely_many_odd_unconstrained_zero_free
#print axioms GeneralOddParseval.no_balanced_7var_nl58
#print axioms GeneralOddParseval.no_balanced_9var_nl244
#print axioms GeneralOddParseval.no_balanced_13var_nl4050
#print axioms GeneralOddParseval.no_balanced_17var_nl65354
#print axioms GeneralOddParseval.no_balanced_27var_nl67103070
#print axioms GeneralOddParseval.no_balanced_29var_nl268423870
#print axioms GeneralOddParseval.no_balanced_33var_nl4294920954
#print axioms GeneralOddParseval.no_balanced_35var_nl17179776502
#print axioms GeneralOddParseval.no_balanced_37var_nl68719291372
#print axioms GeneralOddParseval.no_balanced_39var_nl274877536216
#print axioms GeneralOddParseval.no_balanced_41var_nl1099510886320
#print axioms GeneralOddParseval.tierA_exact_criterion
#print axioms GeneralOddParseval.tierB_exact_criterion
#print axioms GeneralOddParseval.cascade_gain_at_most_two
#print axioms GeneralOddParseval.exact_coverage
#print axioms GeneralOddParseval.digit_criterion_beats_balanced_parseval
#print axioms GeneralOddParseval.covered_dimension_zero_free
#print axioms GeneralOddParseval.tierA_dimension_residue
LEAN
LEAN_PATH="$build" lean "$build/Check.lean" > "$build/check.out" 2>&1 || { cat "$build/check.out"; fail "axiom check failed"; }
cat "$build/check.out"
python3 - "$build/check.out" <<'PY'
import re, sys
txt = re.sub(r'\s+', ' ', open(sys.argv[1]).read())
found = re.findall(r"depends on axioms: \[([^\]]*)\]", txt)
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = [f for f in found if not set(a.strip() for a in f.split(",")) <= ok]
if len(found) != 24 or bad:
    sys.exit(f"FAIL: expected 24 theorems within [propext, Classical.choice, Quot.sound]; got {len(found)}, bad={bad}")
print("PASS: all 24 theorems use only propext, Classical.choice, Quot.sound.")
PY

echo "== ALL CHECKS PASSED"
