import Band.Mask.Tensor
import Common.Law

/-! # The Gram inequality of the mask with the mixed terms
`T(a)` is the visible sign. The sum over `A` has the pure products of signs, the second one sign and one other coordinate of the mask. -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP Tri
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The visible sign. -/
def vis (a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := Real.sign (lin (restr a I) x)
/-- `E h Y_i (1_j - p)`. -/
def Nm (p : ℝ) (a : Fin n → ℝ) (i j : Fin n) : ℝ := EQ p fun I x => vis a I x * Yv p I x i * ((if j ∈ I then 1 else 0) - p)

def eB : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun b := univ.filter fun i => b i = true
  invFun I i := decide (i ∈ I)
  left_inv b := by funext i; simp
  right_inv I := by ext i; simp

/-- The letter of a coordinate. -/
def lt3 (t : Bool × Bool) : Fin 3 := if t.1 then (if t.2 then 1 else 2) else 0
def zt (I : Finset (Fin n)) (x : Cube n) (i : Fin n) : Fin 3 := lt3 (decide (i ∈ I), x i)
def P3 (p : ℝ) : Fin 3 → ℝ := ![1 - p, p / 2, p / 2]
def mb (p : ℝ) (t : Bool × Bool) : ℝ := (if t.1 then p else 1 - p) / 2

theorem EQ_avg (p : ℝ) (F : Finset (Fin n) → Cube n → ℝ) : EQ p F = avg (mb p) fun t => F (eB fun i => (t i).1) fun i => (t i).2 := by
  have h1 : EQ p F = ∑ I, ∑ x, mu p I / 2 ^ n * F I x := by
    simp only [EQ, EI, Ex]; refine sum_congr rfl fun I _ => ?_
    rw [← mul_sum]; ring
  rw [h1, ← Equiv.sum_comp eB, avg, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
  congr 1
  simp only [mu, mb, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, eB, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
  rfl

theorem EQ_letters (p : ℝ) (s : Vec n (Fin 3) → ℝ) : (EQ p fun I x => s (zt I x)) = avg (P3 p) s := by
  rw [EQ_avg]
  have h := push (n := n) (mb p) lt3 (fun _ => ()) (fun x _ => P3 p x) (fun x y => by
    fin_cases x <;> simp [Fintype.sum_prod_type, lt3, mb, P3]) s fun _ => 1
  have e : ∀ t : Vec n (Bool × Bool), zt (eB fun i => (t i).1) (fun i => (t i).2) = lt3 ∘ t := fun t => by
    funext i; simp [zt, eB]
  simp only [e]; simp only [mul_one] at h; rw [h]; simp [pair, avg]

/-- The sign of a ternary row. -/
def row3 (a : Fin n → ℝ) (z : Vec n (Fin 3)) : ℝ := Real.sign (∑ i, a i * lval (z i))

theorem row3_flip (a : Fin n → ℝ) (z : Vec n (Fin 3)) : row3 a (Tri.flip ∘ z) = -row3 a z := by
  have h : ∀ y : Fin 3, lval (Tri.flip y) = -lval y := fun y => by fin_cases y <;> simp [lval, Tri.flip]
  simp only [row3, Function.comp_apply, h, mul_neg, sum_neg_distrib, Real.sign_neg]

theorem row3_le (a : Fin n → ℝ) (z : Vec n (Fin 3)) : |row3 a z| ≤ 1 := by
  unfold row3; rcases Real.sign_apply_eq (∑ i, a i * lval (z i)) with h | h | h <;> rw [h] <;> simp

theorem lval_zt (I : Finset (Fin n)) (x : Cube n) (i : Fin n) : lval (zt I x i) = if i ∈ I then sg (x i) else 0 := by
  by_cases h : i ∈ I <;> cases hx : x i <;> simp [zt, lt3, h, hx, lval, sg]

theorem row3_zt (a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : row3 a (zt I x) = vis a I x := by
  unfold row3 vis lin restr; congr 1
  exact sum_congr rfl fun i _ => by rw [lval_zt]; split_ifs <;> simp

/-- The factors of the three characters. -/
def ch (p : ℝ) (j z : Fin 3) : ℝ := ![1, lval z / (2 * p), 2 / (p * (1 - p)) * ((if z = 0 then 0 else 1) - p)] j

theorem ternary_ch (hp : 0 < p) (hp1 : p < 1) (z j : Fin 3) : ternary p z j = P3 p z * ch p j z := by
  have h1 : 1 - p ≠ 0 := by linarith
  fin_cases z <;> fin_cases j <;> simp [ternary, P3, ch, lval] <;> field_simp <;> ring

theorem coord_eq (hp : 0 < p) (hp1 : p < 1) (a : Fin n → ℝ) (t : Vec n (Fin 3)) :
    coord (ternary p) (row3 a) t = EQ p fun I x => (∏ i, ch p (t i) (zt I x i)) * vis a I x := by
  have h := EQ_letters p fun z => (∏ i, ch p (t i) (z i)) * row3 a z
  simp only [row3_zt] at h
  rw [h, coord, avg]
  exact sum_congr rfl fun z _ => by simp only [ternary_ch hp hp1, prod_mul_distrib]; ring

def tA (A : Finset (Fin n)) (i : Fin n) : Fin 3 := if i ∈ A then 1 else 0
def tM (i j k : Fin n) : Fin 3 := if k = i then 1 else if k = j then 2 else 0

theorem coord_A (hp : 0 < p) (hp1 : p < 1) (a : Fin n → ℝ) (A : Finset (Fin n)) :
    coord (ternary p) (row3 a) (tA A) = (√p / (2 * p)) ^ A.card * EQ p fun I x => vis a I x * YS p A I x := by
  have hd := sqrt_pos.2 hp
  rw [coord_eq hp hp1, ← EQ_mul_left]
  refine EQ_congr fun I x => ?_
  have e : ∀ i, ch p (tA A i) (zt I x i) = if i ∈ A then √p / (2 * p) * Yv p I x i else 1 := fun i => by
    by_cases h : i ∈ A
    · simp only [tA, h, ite_true, ch, Matrix.cons_val_one, Matrix.cons_val_zero, lval_zt, Yv]; split_ifs
      · field_simp
      · simp
    · simp [tA, h, ch]
  simp only [e]; rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const, YS]; ring

theorem coord_M (hp : 0 < p) (hp1 : p < 1) (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    coord (ternary p) (row3 a) (tM i j) = √p / (2 * p) * (2 / (p * (1 - p))) * Nm p a i j := by
  have hd := sqrt_pos.2 hp
  rw [coord_eq hp hp1, Nm, ← EQ_mul_left]
  refine EQ_congr fun I x => ?_
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), prod_eq_one (s := (univ.erase i).erase j)]
  · have e1 : ch p (tM i j i) (zt I x i) = √p / (2 * p) * Yv p I x i := by
      simp only [tM, ite_true, ch, Matrix.cons_val_one, Matrix.cons_val_zero, lval_zt, Yv]; split_ifs
      · field_simp
      · simp
    have e2 : ch p (tM i j j) (zt I x j) = 2 / (p * (1 - p)) * ((if j ∈ I then 1 else 0) - p) := by
      by_cases h : j ∈ I <;> cases hx : x j <;> simp [tM, hij.symm, ch, zt, lt3, h, hx]
    rw [e1, e2]; ring
  · intro k hk
    have h1 := (mem_erase.1 hk).1; have h2 := (mem_erase.1 (mem_erase.1 hk).2).1
    simp [tM, h1, h2, ch]

theorem w_A (p : ℝ) (A : Finset (Fin n)) : ∏ i, weights p (tA A i) = (2 * p) ^ A.card := by
  have e : ∀ i, weights p (tA A i) = if i ∈ A then 2 * p else 1 := fun i => by by_cases h : i ∈ A <;> simp [tA, h, weights]
  simp only [e]; rw [prod_ite_mem, univ_inter, prod_const]

theorem w_M (p : ℝ) {i j : Fin n} (hij : i ≠ j) : ∏ k, weights p (tM i j k) = 2 * p * (p * (1 - 2 * p) / 8) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), prod_eq_one (s := (univ.erase i).erase j)]
  · simp [tM, hij.symm, weights]
  · intro k hk
    have h1 := (mem_erase.1 hk).1; have h2 := (mem_erase.1 (mem_erase.1 hk).2).1
    simp [tM, h1, h2, weights]

/-- The embedding of the kept terms. -/
def keep : Finset (Fin n) ⊕ {q : Fin n × Fin n // q.1 ≠ q.2} → Vec n (Fin 3)
  | .inl A => tA A
  | .inr q => tM q.1.1 q.1.2

theorem keep_inj : Function.Injective (keep (n := n)) := by
  have hA : ∀ (A : Finset (Fin n)) i, tA A i ≠ 2 := fun A i => by unfold tA; split_ifs <;> decide
  have hM : ∀ {i j : Fin n}, i ≠ j → tM i j j = 2 := fun h => by simp [tM, h.symm]
  rintro (A | ⟨⟨i, j⟩, h⟩) (A' | ⟨⟨i', j'⟩, h'⟩) e <;> simp only [keep] at e
  · congr 1; ext i; have := congrFun e i; by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ A' <;> simp_all [tA]
  · exact absurd ((congrFun e j').trans (hM h')) (hA _ _)
  · exact absurd ((congrFun e j).symm.trans (hM h)) (hA _ _)
  · have h1 := congrFun e i; have h2 := congrFun e j
    rw [hM h] at h2
    have a1 : i = i' := by by_contra hc; simp only [tM, ite_true, hc, ite_false] at h1; split_ifs at h1 <;> simp at h1
    have a2 : j = j' := by by_contra hc; simp only [tM, hc, ite_false] at h2; split_ifs at h2 <;> simp at h2
    subst a1; subst a2; rfl

/-- The Gram inequality. -/
theorem gram_mask (hp : 0 < p) (hp1 : p < 1 / 2) (a : Fin n → ℝ) :
    ∑ A : Finset (Fin n), (1 / 2) ^ A.card * (EQ p fun I x => vis a I x * YS p A I x) ^ 2 +
      (1 - 2 * p) / (4 * p * (1 - p) ^ 2) * ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, Nm p a q.1.1 q.1.2 ^ 2 ≤ 1 / 3 := by
  have hd := sq_sqrt hp.le
  have h1 : 1 - p ≠ 0 := by linarith
  refine le_trans ?_ (triangle hp.le hp1.le (row3_flip a) (row3_le a))
  set g : Vec n (Fin 3) → ℝ := fun t => (∏ i, weights p (t i)) * coord (ternary p) (row3 a) t ^ 2 with hg
  have h2 : ∑ k, g (keep k) ≤ ∑ t, g t := by
    rw [← sum_image fun x _ y _ h => keep_inj h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ =>
      mul_nonneg (prod_nonneg fun _ _ => weights_nn hp.le hp1.le _) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) h2
  rw [Fintype.sum_sum_type, mul_sum]
  congr 1
  · refine sum_congr rfl fun A _ => ?_
    simp only [hg, keep]
    have k : ∀ (u c E : ℝ) (m : ℕ), u ^ m * (c ^ m * E) ^ 2 = (u * c ^ 2) ^ m * E ^ 2 := fun u c E m => by ring
    have k2 : 2 * p * (√p / (2 * p)) ^ 2 = 1 / 2 := by rw [div_pow, hd]; field_simp
    rw [w_A, coord_A hp (by linarith), k, k2]
  · refine sum_congr rfl fun q _ => ?_
    simp only [hg, keep]
    rw [w_M p q.2, coord_M hp (by linarith) a q.2, mul_pow, mul_pow, div_pow, hd]
    field_simp; ring
end
end Every.Band
