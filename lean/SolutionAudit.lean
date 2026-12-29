import Solution
import Band.Paper
import Vote.Numbers

/-! # Statements and axioms, with the two theorems on low degrees as hypotheses -/
open EveryCorrelation
#check (comparison_of : firstTwoLevels → firstFourLevels → comparison)
#check (Vote.condorcet_of : comparison → condorcet)
#check (Vote.condorcetSharp_of : comparison → condorcetSharp)
#check (infimum_of : comparison → infimum)
#check (Vote.majorities_holds : majorities)
#check (Vote.condorcetLimit_holds : condorcetLimit)
#check (not_atZero : ¬ atZero)
#print axioms comparison_of
#print axioms Vote.condorcet_of
#print axioms Vote.condorcetSharp_of
#print axioms infimum_of
#print axioms Vote.majorities_holds
#print axioms Vote.condorcetLimit_holds
#print axioms not_atZero
#print axioms Every.Band.Paper.inverse
#print axioms Every.Band.Paper.fourth
#print axioms Every.Band.Paper.mean_lt
#print axioms Every.Band.Paper.kk_vaaler
#print axioms Vote.ends
#print axioms Vote.guilbaud_num
#print axioms Vote.from_first
#print axioms Vote.five
