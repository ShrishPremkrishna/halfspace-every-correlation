import Mathlib

/-! # Nonnegative polynomials on a box, by the substitution `x = (a + b t) / (1 + t)`

A polynomial is the list of its coefficients, one in two variables a list of lists: the outer index is the power of `x`, the inner one that of `y`.
`nonneg1`, `nonneg2`: if all coefficients after the substitutions are nonnegative, the polynomial is nonnegative on the half open box. -/
namespace Every.Band.Dual.Bern

def add : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: add a b
def smul (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)
/-- Times `a + b t`. -/
def lin (a b : ℚ) (l : List ℚ) : List ℚ := add (smul a l) (0 :: smul b l)
/-- Times `c (1 + t)^k`. -/
def bin (c : ℚ) : ℕ → List ℚ
  | 0 => [c]
  | k + 1 => lin 1 1 (bin c k)
def hom (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: l => add (bin c l.length) (lin a b (hom a b l))
def ok1 (a b : ℚ) (l : List ℚ) : Bool := (hom a b l).all (0 ≤ ·)

def add2 : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => add x y :: add2 a b
def lin2 (a b : ℚ) (l : List (List ℚ)) : List (List ℚ) := add2 (l.map (smul a)) ([] :: l.map (smul b))
def bin2 (c : List ℚ) : ℕ → List (List ℚ)
  | 0 => [c]
  | k + 1 => lin2 1 1 (bin2 c k)
def hom2 (a b : ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | c :: l => add2 (bin2 c l.length) (lin2 a b (hom2 a b l))
def ok2 (a b c d : ℚ) (l : List (List ℚ)) : Bool := (hom2 a b l).all (ok1 c d)

noncomputable section
def ev (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: l => c + x * ev x l
def ev2 (x y : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | c :: l => ev y c + x * ev2 x y l
variable {x y t : ℝ}

theorem ev_add : ∀ a b : List ℚ, ev x (add a b) = ev x a + ev x b
  | [], b => by simp [add, ev]
  | c :: a, [] => by simp [add, ev]
  | c :: a, d :: b => by rw [add, ev, ev, ev, ev_add a b]; push_cast; ring
theorem ev_smul (c : ℚ) : ∀ l : List ℚ, ev x (smul c l) = c * ev x l
  | [] => by simp [smul, ev]
  | d :: l => by
    have := ev_smul c l
    rw [smul] at this ⊢; rw [List.map_cons, ev, ev, this]; push_cast; ring
theorem ev_lin (a b : ℚ) (l : List ℚ) : ev t (lin a b l) = (a + b * t) * ev t l := by
  rw [lin, ev_add, ev, ev_smul, ev_smul]; push_cast; ring
theorem ev_bin (c : ℚ) : ∀ k, ev t (bin c k) = c * (1 + t) ^ k
  | 0 => by simp [bin, ev]
  | k + 1 => by rw [bin, ev_lin, ev_bin c k]; push_cast; ring
theorem ev_hom {a b : ℚ} (hx : a + b * t = x * (1 + t)) : ∀ l : List ℚ, ev t (hom a b l) * (1 + t) = (1 + t) ^ l.length * ev x l
  | [] => by simp [hom, ev]
  | c :: l => by
    rw [hom, ev_add, ev_bin, ev_lin, hx, List.length_cons, ev]
    linear_combination x * (1 + t) * ev_hom hx l
theorem ev_nonneg (ht : 0 ≤ t) : ∀ l : List ℚ, l.all (0 ≤ ·) = true → 0 ≤ ev t l
  | [], _ => le_rfl
  | c :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg ht (ev_nonneg ht l h.2))

theorem subst {a b : ℚ} (h0 : (a : ℝ) ≤ x) (h1 : x < b) : ∃ t : ℝ, 0 ≤ t ∧ a + b * t = x * (1 + t) :=
  ⟨(x - a) / (b - x), div_nonneg (by linarith) (by linarith), by have : (b : ℝ) - x ≠ 0 := by linarith
                                                                 field_simp; ring⟩

theorem nonneg1 {a b : ℚ} {l : List ℚ} (h : ok1 a b l = true) (h0 : (a : ℝ) ≤ x) (h1 : x < b) : 0 ≤ ev x l := by
  obtain ⟨t, ht, e⟩ := subst h0 h1
  have h2 := mul_nonneg (ev_nonneg ht _ h) (by linarith : 0 ≤ 1 + t)
  rw [ev_hom e] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

theorem ev2_add : ∀ a b : List (List ℚ), ev2 x y (add2 a b) = ev2 x y a + ev2 x y b
  | [], b => by simp [add2, ev2]
  | c :: a, [] => by simp [add2, ev2]
  | c :: a, d :: b => by rw [add2, ev2, ev2, ev2, ev2_add a b, ev_add]; ring
theorem ev2_smul (c : ℚ) : ∀ l : List (List ℚ), ev2 x y (l.map (smul c)) = c * ev2 x y l
  | [] => by simp [ev2]
  | d :: l => by rw [List.map_cons, ev2, ev2, ev2_smul c l, ev_smul]; ring
theorem ev2_lin (a b : ℚ) (l : List (List ℚ)) : ev2 t y (lin2 a b l) = (a + b * t) * ev2 t y l := by
  rw [lin2, ev2_add, ev2, ev2_smul, ev2_smul, ev]; ring
theorem ev2_bin (c : List ℚ) : ∀ k, ev2 t y (bin2 c k) = ev y c * (1 + t) ^ k
  | 0 => by simp [bin2, ev2]
  | k + 1 => by rw [bin2, ev2_lin, ev2_bin c k]; push_cast; ring
theorem ev2_hom {a b : ℚ} (hx : a + b * t = x * (1 + t)) : ∀ l : List (List ℚ), ev2 t y (hom2 a b l) * (1 + t) = (1 + t) ^ l.length * ev2 x y l
  | [] => by simp [hom2, ev2]
  | c :: l => by
    rw [hom2, ev2_add, ev2_bin, ev2_lin, hx, List.length_cons, ev2]
    linear_combination x * (1 + t) * ev2_hom hx l
theorem ev2_nonneg {c d : ℚ} (ht : 0 ≤ t) (h0 : (c : ℝ) ≤ y) (h1 : y < d) : ∀ l : List (List ℚ), l.all (ok1 c d) = true → 0 ≤ ev2 t y l
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact add_nonneg (nonneg1 h.1 h0 h1) (mul_nonneg ht (ev2_nonneg ht h0 h1 l h.2))

theorem nonneg2 {a b c d : ℚ} {l : List (List ℚ)} (h : ok2 a b c d l = true) (h0 : (a : ℝ) ≤ x) (h1 : x < b) (h2 : (c : ℝ) ≤ y) (h3 : y < d) : 0 ≤ ev2 x y l := by
  obtain ⟨t, ht, e⟩ := subst h0 h1
  have h4 := mul_nonneg (ev2_nonneg ht h2 h3 _ h) (by linarith : 0 ≤ 1 + t)
  rw [ev2_hom e] at h4
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

end
end Every.Band.Dual.Bern
