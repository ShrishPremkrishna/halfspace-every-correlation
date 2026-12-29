#!/bin/bash
# Two proof checkers written independently of Lean's kernel read the proof of Solution.lean with everything
# it uses, mathlib included. The theorems on low degrees are the hypotheses `firstTwoLevels` and `firstFourLevels`
# there, so the other two packages are not read again. Run after python3 build.py SolutionAudit. Both checkers come with the Lean toolchain.
#   ./second-kernel.sh export    the proof, the bare statements and the altered one (needs 5 GB of disk)
#   ./second-kernel.sh compare   con-leche checks the proof and matches it with the bare statements
#   ./second-kernel.sh control   con-leche must refuse the proof when the theorem is replaced by the one with the correlation 0 included
#   ./second-kernel.sh nanoda    nanoda checks the proof
set -o pipefail
cd "$(dirname "$0")"
bin=$HOME/.elan/toolchains/$(sed 's,/,--,;s,:,---,' lean-toolchain)/bin; export PATH=$bin:$PATH
export LEAN_PATH=$PWD/.out LEAN_NUM_THREADS=1
[ "$1" = export ] && for d in "${LEAN_PACKAGE_DIR:-.lake/packages}"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$(cd "$d" && pwd); done
k=.out/kernel; mkdir -p $k; E=EveryCorrelation; names="$E.comparison_of $E.infimum_of $E.Vote.condorcet_of $E.Vote.condorcetSharp_of $E.Vote.condorcetLimit_holds $E.Vote.majorities_holds"
target() { # name, conclusion of the first theorem: the statements of Challenge.lean with the proofs left open
  { echo 'import Challenge'
    echo "theorem $E.comparison_of : $E.firstTwoLevels → $E.firstFourLevels → $E.$2 := sorry"
    echo "theorem $E.infimum_of : $E.comparison → $E.infimum := sorry"
    echo "theorem $E.Vote.condorcet_of : $E.comparison → $E.condorcet := sorry"
    echo "theorem $E.Vote.condorcetSharp_of : $E.comparison → $E.condorcetSharp := sorry"
    echo "theorem $E.Vote.condorcetLimit_holds : $E.condorcetLimit := sorry"
    echo "theorem $E.Vote.majorities_holds : $E.majorities := sorry"
  } > $k/$1.lean
  lean -o $k/$1.olean $k/$1.lean > $k/$1.log && LEAN_PATH=$PWD/$k:$LEAN_PATH leanexport $1 -- $names > $k/$1.ndjson; }
case "$1" in
export) target Target comparison && target Altered atZero && leanexport Solution -- $names > $k/proof.ndjson || { echo "FAIL: export"; exit 1; }
  ls -l $k/*.ndjson; shasum -a 256 $k/proof.ndjson ;;
compare) con-leche --jobs=${JOBS:-1} --verified --compare $k/Target.ndjson $k/proof.ndjson 2>&1 | tee $k/compare.log | tail -5 || { echo "FAIL: con-leche"; exit 1; }
  echo "OK: con-leche accepts the proof and the statements are those of Challenge.lean" ;;
control) if con-leche --jobs=${JOBS:-1} --trusted --compare $k/Altered.ndjson $k/proof.ndjson > $k/control.log 2>&1; then echo "FAIL: the altered statement passed"; exit 1; fi
  tail -5 $k/control.log; echo "OK if the line above names a mismatch: the altered statement is refused" ;;
nanoda) echo '{"use_stdin": true, "permitted_axioms": ["propext","Classical.choice","Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true, "stack_size_bytes": 268435456, "num_threads": '${JOBS:-1}'}' > $k/nanoda.json
  nanoda_bin $k/nanoda.json < $k/proof.ndjson 2>&1 | tee $k/nanoda.log | tail -5 | cut -c1-300 || { echo "FAIL: nanoda"; exit 1; }
  echo "OK: nanoda accepts the proof" ;;
*) sed -n 2,9p "$0" ;;
esac
