import Mathlib

/-! The results of the paper, from mathlib alone. No part of the proof is imported.
A point of the cube is a function `Fin n → Bool`; the bit `true` stands for `1`, `false` for `-1`. -/
namespace EveryCorrelation
open Finset Real Filter Topology
noncomputable section
variable {n : ℕ}

/-! ## Halfspaces -/

/-- The mean over the cube, all points equally likely. -/
def mean (F : (Fin n → Bool) → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The halfspace with weights `a`, threshold `t` and the value `b` at every tie. -/
def half (a : Fin n → ℝ) (t b : ℝ) (x : Fin n → Bool) : ℝ :=
  if ∑ i, a i * (if x i then (1 : ℝ) else -1) = t then b else Real.sign (∑ i, a i * (if x i then (1 : ℝ) else -1) - t)

/-- The noise stability `S_r(f)`, by Fourier coefficients. -/
def stability (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), r ^ A.card * mean (fun x => f x * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) ^ 2

/-- **The theorem.** Every halfspace, with every threshold and both values at the ties, is more stable than the limit of majorities, at every correlation between zero and one. -/
def comparison : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 → 2 / π * arcsin r < stability r (half a t b)

/-- The constant is the limit for majorities of an odd number of bits. -/
def majorities : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun m : ℕ => stability r (half (fun _ : Fin (2 * m + 1) => 1) 0 1)) atTop (𝓝 (2 / π * arcsin r))

/-- The constant is the infimum over all halfspaces. -/
def infimum : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → IsGLB {s : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), (b = 1 ∨ b = -1) ∧ s = stability r (half a t b)} (2 / π * arcsin r)

/-- An altered statement, with the correlation 0 included. It is false. -/
def atZero : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 → 2 / π * arcsin r < stability r (half a t b)

/-! ## The two theorems on low degrees on which the proof depends -/

/-- The theorem of the public package halfspace-two-over-pi: the mean and the first coefficients of a halfspace have at least the squared weight `2/π`. -/
def firstTwoLevels : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 →
    2 / π ≤ mean (half a t b) ^ 2 + ∑ i, mean (fun x => half a t b x * (if x i then (1 : ℝ) else -1)) ^ 2

/-- The theorem of the package on degree three: the coefficients of the degrees 0 to 3 have more than the squared weight `7/(3π)`. -/
def firstFourLevels : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (t b : ℝ), b = 1 ∨ b = -1 →
    7 / (3 * π) < ∑ A : Finset (Fin n) with A.card ≤ 3, mean (fun x => half a t b x * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) ^ 2

/-! ## Weighted voting with three candidates

Three candidates `A`, `B`, `C`. Every voter has one of the six strict orders. All profiles have the same probability, so the voters are independent and uniform. One weight vector decides all three pairs.
A ranking records the outcomes of `A > B`, `B > C` and `C > A`. The six columns are `ABC`, `ACB`, `BAC`, `BCA`, `CAB`, `CBA`. -/

abbrev Ranking := Fin 6
def ab : Ranking → Bool := ![true, true, false, false, true, false]
def bc : Ranking → Bool := ![true, false, true, true, false, false]
def ca : Ranking → Bool := ![false, false, false, true, true, true]

/-- The weighted count of the votes; `true` counts `1` and `false` counts `-1`. -/
def score (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, a i * (if x i then (1 : ℝ) else -1)

/-- No vote between two candidates can end in a tie. -/
def NoTies (a : Fin n → ℝ) : Prop := ∀ x, score a x ≠ 0

/-- Some candidate beats both others: `A`, `B` or `C`. -/
def winner (a : Fin n → ℝ) (p : Fin n → Ranking) : Prop :=
  (0 < score a (ab ∘ p) ∧ score a (ca ∘ p) < 0) ∨ (0 < score a (bc ∘ p) ∧ score a (ab ∘ p) < 0) ∨ (0 < score a (ca ∘ p) ∧ score a (bc ∘ p) < 0)

open Classical in
/-- The probability of a Condorcet winner. -/
def probability (a : Fin n → ℝ) : ℝ := (∑ p : Fin n → Ranking, if winner a p then (1 : ℝ) else 0) / 6 ^ n

/-- Guilbaud's number, `.91226...`. -/
def guilbaud : ℝ := 3 / 4 + 3 / (2 * π) * arcsin (1 / 3)

/-- **The corollary.** Every weighted majority without ties elects a Condorcet winner with probability above Guilbaud's number. -/
def condorcet : Prop := ∀ (n : ℕ) (a : Fin n → ℝ), NoTies a → guilbaud < probability a

/-- Guilbaud's number is the limit for equal weights and an odd number of voters. -/
def condorcetLimit : Prop := Tendsto (fun m : ℕ => probability (fun _ : Fin (2 * m + 1) => (1 : ℝ))) atTop (𝓝 guilbaud)

/-- No larger constant is possible: Guilbaud's number is the infimum over all numbers of voters and all weights without ties. -/
def condorcetSharp : Prop := IsGLB {p : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ), NoTies a ∧ p = probability a} guilbaud

end
end EveryCorrelation
