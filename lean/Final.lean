import Solution
import Half.Final
import ListConclusion

/-! # The theorems

The module `Half.Final` is that of the public package halfspace-two-over-pi and `ListConclusion` that of the package on degree three. Both are fixed by commit in `lakefile.toml`. -/
namespace EveryCorrelation

theorem firstTwoLevels_holds : firstTwoLevels := fun n a t b hb => Halfspace.weight_ge_two_div_pi n a t b hb

theorem firstFourLevels_holds : firstFourLevels := fun n a t b hb => Halfspace.ThreeLists.closed.2 n a t b hb

theorem verified : comparison := comparison_of firstTwoLevels_holds firstFourLevels_holds

theorem majorities_verified : majorities := Vote.majorities_holds

theorem infimum_verified : infimum := infimum_of verified

theorem condorcet_verified : condorcet := Vote.condorcet_of verified

theorem condorcetLimit_verified : condorcetLimit := Vote.condorcetLimit_holds

theorem condorcetSharp_verified : condorcetSharp := Vote.condorcetSharp_of verified

end EveryCorrelation
