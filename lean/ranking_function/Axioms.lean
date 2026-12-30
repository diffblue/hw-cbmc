/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `RankingFunction` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import RankingFunction

#print axioms RankingFunction.no_infinite_descent
#print axioms RankingFunction.eventually_constant
#print axioms RankingFunction.ranking_sound
#print axioms RankingFunction.ranking_sound_AF
#print axioms RankingFunction.queryUnsat_of_mem
#print axioms RankingFunction.queryUnsat_of_nil
#print axioms RankingFunction.engine_sound
#print axioms RankingFunction.engine_sound_AF
#print axioms RankingFunction.rankingCheck_inconclusive_iff
