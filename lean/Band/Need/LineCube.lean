import Cube.Cube
import Gauss.Defs

noncomputable section
namespace Every.Line
open Every Every.Noise Finset Real
variable {n : ℕ}

lemma characters (x y : Cube n) :
    ∑ A : Finset (Fin n), walsh A x * walsh A y = if x = y then (2:ℝ)^n else 0 := by
  have e : (∑ A : Finset (Fin n), walsh A x * walsh A y) =
      ∏ i, (1 + sg (x i) * sg (y i)) := by
    simp only [prod_one_add, powerset_univ, prod_mul_distrib, walsh]
  rw [e]
  split
  · subst y
    have k (i : Fin n) : 1 + sg (x i) * sg (x i) = 2 := by cases h : x i <;> norm_num [sg]
    simp only [k, prod_const, card_univ, Fintype.card_fin]
  · rename_i h
    obtain ⟨i,he⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases h₁ : x i <;> cases h₂ : y i <;> simp_all [sg]

lemma inversion (f : Cube n → ℝ) (x : Cube n) :
    (∑ A : Finset (Fin n), walsh A x * coeff f A) = f x := by
  simp only [coeff, ← Ex_mul_left]
  rw [← Ex_sum univ (fun A y => walsh A x * (f y * walsh A y))]
  have e (y : Cube n) : (∑ A : Finset (Fin n), walsh A x * (f y * walsh A y)) =
      f y * (if x=y then (2:ℝ)^n else 0) := by
    rw [← characters, mul_sum]
    exact sum_congr rfl fun A _ => by ring
  simp only [e, Ex, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

end Every.Line
