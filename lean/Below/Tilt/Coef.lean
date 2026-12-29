import Below.Tilt.Affine
import Below.Tilt.Gate

/-! # The coefficients of the cubic test, its dual norm and its pairing with a strict sign -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual Tri
noncomputable section
variable {n : ℕ}

/-! ## One letter -/

/-- The tilted factor. -/
def ell1 (a : ℝ) (z : Fin 3) : ℝ := if z = 0 then 1 - a / 3 else 1 + a
def hat (φ : Fin 3 → ℝ) (j : Fin 3) : ℝ := ∑ z, tb (1 / 4) z j * φ z

theorem sq4 : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
theorem sq16 : √(1 / 4 * (1 - 1 / 4) : ℝ) = √3 / 4 := by
  rw [show (1 / 4 * (1 - 1 / 4) : ℝ) = 3 / 4 ^ 2 by norm_num, sqrt_div (by norm_num), sqrt_sq (by norm_num)]
theorem r3 : √(3 : ℝ) * √3 = 3 := mul_self_sqrt (by norm_num)
theorem r3p : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)

/-- `y^k ℓ`, `k = 0, 1, 2`. -/
def lt (k : ℕ) (a : ℝ) (z : Fin 3) : ℝ := (2 * lval z) ^ k * ell1 a z

theorem hat0 (a : ℝ) : √3 * hat (lt 0 a) 2 = a ∧ hat (lt 0 a) 0 = 1 ∧ hat (lt 0 a) 1 = 0 := by
  have h := r3; have h3 := r3p.ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hat, tb, fi, lt, sq4, sq16, ell1, P3, lval, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num; field_simp; ring
  · norm_num; ring
  · norm_num
theorem hat1 (a : ℝ) : hat (lt 1 a) 2 = 0 ∧ hat (lt 1 a) 0 = 0 ∧ hat (lt 1 a) 1 = 1 + a := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hat, tb, fi, lt, sq4, sq16, ell1, P3, lval, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num
  · norm_num
  · norm_num; ring
theorem hat2 (a : ℝ) : √3 * hat (lt 2 a) 2 = 3 * (1 + a) ∧ hat (lt 2 a) 0 = 1 + a ∧ hat (lt 2 a) 1 = 0 := by
  have h := r3; have h3 := r3p.ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hat, tb, fi, lt, sq4, sq16, ell1, P3, lval, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num; field_simp; ring
  · norm_num; ring
  · norm_num

/-! ## Products -/

theorem coord_prod (A : Fin 3 → Fin 3 → ℝ) (φ : Fin n → Fin 3 → ℝ) (t : Vec n (Fin 3)) : coord A (fun z => ∏ i, φ i (z i)) t = ∏ i, ∑ z, A z (t i) * φ i z := by
  rw [Fintype.prod_sum, coord]; exact sum_congr rfl fun z _ => by rw [prod_mul_distrib]

theorem coord_sum {ι : Type*} (A : Fin 3 → Fin 3 → ℝ) (R : Finset ι) (c : ι → ℝ) (f : ι → Vec n (Fin 3) → ℝ) (t : Vec n (Fin 3)) :
    coord A (fun z => ∑ k ∈ R, c k * f k z) t = ∑ k ∈ R, c k * coord A (f k) t := by
  simp only [coord, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring
theorem coord_sub (A : Fin 3 → Fin 3 → ℝ) (f g : Vec n (Fin 3) → ℝ) (t : Vec n (Fin 3)) : coord A (fun z => f z - g z) t = coord A f t - coord A g t := by
  simp only [coord, mul_sub, sum_sub_distrib]
theorem coord_smul (A : Fin 3 → Fin 3 → ℝ) (c : ℝ) (f : Vec n (Fin 3) → ℝ) (t : Vec n (Fin 3)) : coord A (fun z => c * f z) t = c * coord A f t := by
  simp only [coord, mul_sum]; exact sum_congr rfl fun z _ => by ring

/-- The product with signs at `A` and squares at `B`. -/
def deg (A B : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ A then 1 else if i ∈ B then 2 else 0
def Ph (a : Fin n → ℝ) (A B : Finset (Fin n)) (z : Vec n (Fin 3)) : ℝ := ∏ i, lt (deg A B i) (a i) (z i)

theorem Ph_ne (a : Fin n → ℝ) {A B S T : Finset (Fin n)} (h : S ≠ A) : coord (tb (1 / 4)) (Ph a A B) (tST S T) = 0 := by
  have h1 : ∃ i, ¬(i ∈ S ↔ i ∈ A) := by by_contra hc; push Not at hc; exact h (Finset.ext hc)
  obtain ⟨i, hi⟩ := h1
  unfold Ph; rw [coord_prod]
  refine prod_eq_zero (mem_univ i) ?_
  change hat (lt (deg A B i) (a i)) (tST S T i) = 0
  by_cases h2 : i ∈ S
  · have h3 : i ∉ A := by tauto
    rw [deg, ite_eq_right h3, tST, ite_eq_left h2]
    split_ifs
    · exact (hat2 _).2.2
    · exact (hat0 _).2.2
  · have h3 : i ∈ A := by tauto
    rw [deg, ite_eq_left h3, tST, ite_eq_right h2]
    split_ifs
    · exact (hat1 _).1
    · exact (hat1 _).2.1

theorem Ph_eq (a : Fin n → ℝ) {A B T : Finset (Fin n)} (hd : Disjoint A T) (hB : Disjoint A B) :
    √3 ^ T.card * coord (tb (1 / 4)) (Ph a A B) (tST A T) = (∏ i ∈ A, (1 + a i)) * ∏ i, (if i ∈ T then (if i ∈ B then 3 * (1 + a i) else a i) else if i ∈ B then 1 + a i else 1) := by
  unfold Ph; rw [coord_prod]
  have e1 : √3 ^ T.card = ∏ i, if i ∈ T then √3 else 1 := by rw [prod_ite_mem, univ_inter, prod_const]
  have e2 : ∏ i ∈ A, (1 + a i) = ∏ i, if i ∈ A then 1 + a i else 1 := by rw [prod_ite_mem, univ_inter]
  rw [e1, e2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change _ * hat (lt (deg A B i) (a i)) (tST A T i) = _
  by_cases h1 : i ∈ A
  · have h2 := disjoint_left.1 hd h1; have h3 := disjoint_left.1 hB h1
    simp only [deg, tST, h1, h2, h3, ite_true, ite_false, (hat1 (a i)).2.2]; ring
  · by_cases h2 : i ∈ T <;> by_cases h3 : i ∈ B <;> simp only [deg, tST, h1, h2, h3, ite_true, ite_false, one_mul]
    · exact (hat2 _).1
    · exact (hat0 _).1
    · exact (hat2 _).2.1
    · exact (hat0 _).2.1

theorem Ph_zero (a : Fin n → ℝ) {A T : Finset (Fin n)} (hd : Disjoint A T) :
    √3 ^ T.card * coord (tb (1 / 4)) (Ph a A ∅) (tST A T) = (∏ i ∈ A, (1 + a i)) * el a T := by
  rw [Ph_eq a hd (disjoint_empty_right A)]; congr 1
  simp only [notMem_empty, ite_false]; rw [prod_ite_mem, univ_inter, el]

theorem Ph_one (a : Fin n → ℝ) {A T : Finset (Fin n)} (hd : Disjoint A T) {j : Fin n} (hj : j ∉ A) :
    √3 ^ T.card * coord (tb (1 / 4)) (Ph a A {j}) (tST A T) = (∏ i ∈ A, (1 + a i)) * ((1 + a j) * em a j T) := by
  rw [Ph_eq a hd (by simpa using hj)]; congr 1
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have e : ∏ i ∈ univ.erase j, (if i ∈ T then (if i ∈ ({j} : Finset (Fin n)) then 3 * (1 + a i) else a i) else if i ∈ ({j} : Finset (Fin n)) then 1 + a i else 1) =
      el a (T.erase j) := by
    have : ∀ i ∈ univ.erase j, (if i ∈ T then (if i ∈ ({j} : Finset (Fin n)) then 3 * (1 + a i) else a i) else if i ∈ ({j} : Finset (Fin n)) then 1 + a i else 1) = if i ∈ T then a i else 1 := fun i hi => by
      have h := (mem_erase.1 hi).1; simp [h]
    rw [prod_congr rfl this, prod_ite_mem, el]; congr 1; ext i; simp
  rw [e, em]
  by_cases h : j ∈ T
  · simp [h]; ring
  · simp [h]

/-! ## The test in letters -/

def yy (v : Fin n → ℝ) (z : Vec n (Fin 3)) (i : Fin n) : ℝ := v i * (2 * lval (z i))
def ts (c : ℝ) (v a : Fin n → ℝ) (z : Vec n (Fin 3)) : ℝ := (∑ i, yy v z i - c * (∑ i, yy v z i) ^ 3) * ∏ i, ell1 (a i) (z i)

theorem vis_test (c : ℝ) (v a : Fin n → ℝ) : Vis (test c v a) (ts c v a) := fun I x => by
  have e1 : zq (1 / 4) v I x = ∑ i, yy v (zt I x) i := by
    rw [zq_eq]; refine sum_congr rfl fun i _ => ?_
    rw [yy, Yv, lval_zt, sq4]; split_ifs <;> ring
  have e2 : rho a I = ∏ i, ell1 (a i) (zt I x i) := prod_congr rfl fun i _ => by
    by_cases h : i ∈ I <;> cases hx : x i <;> simp [ell1, zt, lt3, h, hx]
  rw [test, ts, e1, e2]

theorem yy_sq (v : Fin n → ℝ) (z : Vec n (Fin 3)) (i : Fin n) : yy v z i ^ 3 = 4 * v i ^ 2 * yy v z i := by
  unfold yy; generalize z i = k; fin_cases k <;> simp [lval] <;> ring

theorem Ph_val (a : Fin n → ℝ) (A B : Finset (Fin n)) (z : Vec n (Fin 3)) : Ph a A B z = (∏ i, (2 * lval (z i)) ^ deg A B i) * ∏ i, ell1 (a i) (z i) := by
  unfold Ph lt; rw [prod_mul_distrib]
theorem deg_A (A : Finset (Fin n)) (q : Fin n → ℝ) : ∏ i, q i ^ deg A ∅ i = ∏ i ∈ A, q i := by
  rw [← univ_inter A, ← prod_ite_mem]; refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [deg, h]
theorem deg_AB {i j : Fin n} (h : j ≠ i) (q : Fin n → ℝ) : ∏ k, q k ^ deg {i} {j} k = q i * q j ^ 2 := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨h, mem_univ j⟩), prod_eq_one, mul_one]
  · simp [deg, h]
  · intro k hk
    have h1 := (mem_erase.1 hk).1; have h2 := (mem_erase.1 (mem_erase.1 hk).2).1
    simp [deg, h1, h2]

/-- The expansion of the test into products. -/
theorem ts_eq (c : ℝ) (v a : Fin n → ℝ) (z : Vec n (Fin 3)) : ts c v a z =
    ∑ i, v i * ((1 - 4 * c * v i ^ 2) * Ph a {i} ∅ z - 3 * c * ∑ j ∈ univ.erase i, v j ^ 2 * Ph a {i} {j} z) -
      6 * c * ∑ A ∈ univ.powersetCard 3, (∏ i ∈ A, v i) * Ph a A ∅ z := by
  set Q := ∏ i, ell1 (a i) (z i) with hQ
  have h3 := (es_all (yy v z) univ).2.2
  have e1 : ∀ i, Ph a {i} ∅ z = 2 * lval (z i) * Q := fun i => by rw [Ph_val, deg_A, prod_singleton]
  have e2 : ∀ i, ∑ j ∈ univ.erase i, v j ^ 2 * Ph a {i} {j} z = 2 * lval (z i) * Q * (∑ j, yy v z j ^ 2 - yy v z i ^ 2) := fun i => by
    rw [← add_sum_erase univ (fun j => yy v z j ^ 2) (mem_univ i), add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Ph_val, deg_AB (mem_erase.1 hj).1, yy]; ring
  have e3 : ∑ A ∈ univ.powersetCard 3, (∏ i ∈ A, v i) * Ph a A ∅ z = es 3 (yy v z) univ * Q := by
    rw [es, sum_mul]; refine sum_congr rfl fun A _ => ?_
    have e : ∏ i ∈ A, yy v z i = (∏ i ∈ A, v i) * ∏ i ∈ A, 2 * lval (z i) := prod_mul_distrib
    rw [Ph_val, deg_A, e, ← hQ]; ring
  have e4 : ∑ i, v i * ((1 - 4 * c * v i ^ 2) * Ph a {i} ∅ z - 3 * c * ∑ j ∈ univ.erase i, v j ^ 2 * Ph a {i} {j} z) =
      Q * (∑ i, yy v z i + 2 * c * ∑ i, yy v z i ^ 3 - 3 * c * ((∑ i, yy v z i) * ∑ j, yy v z j ^ 2)) := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := yy_sq v z i
    have h' : yy v z i * yy v z i ^ 2 = yy v z i ^ 3 := by ring
    rw [e1, e2]
    have e5 : v i * ((1 - 4 * c * v i ^ 2) * (2 * lval (z i) * Q) - 3 * c * (2 * lval (z i) * Q * (∑ j, yy v z j ^ 2 - yy v z i ^ 2))) =
        Q * (yy v z i - c * (4 * v i ^ 2 * yy v z i) - 3 * c * (yy v z i * ∑ j, yy v z j ^ 2 - yy v z i * yy v z i ^ 2)) := by
      have : yy v z i = v i * (2 * lval (z i)) := rfl
      generalize ∑ j, yy v z j ^ 2 = X
      rw [this]; ring
    rw [e5, ← h, h']; ring
  rw [e4, e3, ts, ← hQ]
  linear_combination (c * Q) * h3

/-! ## The coefficients -/

/-- With `√3 ^ |T|` absorbed. -/
theorem cq_test (c : ℝ) (v a : Fin n → ℝ) {S T : Finset (Fin n)} (hd : Disjoint S T) : √3 ^ T.card * cq (1 / 4) (test c v a) S T =
    ∑ i, (if S = {i} then v i * (1 + a i) * ea a (fun j => -3 * c * (v j ^ 2 * (1 + a j))) (1 - 4 * c * v i ^ 2) (univ.erase i) T else 0) -
      if S.card = 3 then 6 * c * (∏ i ∈ S, v i * (1 + a i)) * el a T else 0 := by
  have h1 : coord (tb (1 / 4)) (ts c v a) (tST S T) =
      ∑ i, v i * ((1 - 4 * c * v i ^ 2) * coord (tb (1 / 4)) (Ph a {i} ∅) (tST S T) - 3 * c * ∑ j ∈ univ.erase i, v j ^ 2 * coord (tb (1 / 4)) (Ph a {i} {j}) (tST S T)) -
      6 * c * ∑ A ∈ univ.powersetCard 3, (∏ i ∈ A, v i) * coord (tb (1 / 4)) (Ph a A ∅) (tST S T) := by
    rw [show ts c v a = _ from funext (ts_eq c v a), coord_sub, coord_sum, coord_smul, coord_sum]
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [coord_sub, coord_smul, coord_smul, coord_sum]
  rw [← coord_tb (vis_test c v a) hd, h1, mul_sub, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · subst h
      have k1 := Ph_zero a hd
      have k2 : √3 ^ T.card * ∑ j ∈ univ.erase i, v j ^ 2 * coord (tb (1 / 4)) (Ph a {i} {j}) (tST {i} T) = (1 + a i) * ∑ j ∈ univ.erase i, v j ^ 2 * (1 + a j) * em a j T := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun j hj => ?_
        have k := Ph_one a hd (j := j) (by simpa using (mem_erase.1 hj).1)
        rw [prod_singleton] at k; linear_combination v j ^ 2 * k
      rw [prod_singleton] at k1
      have k3 : ∑ j ∈ univ.erase i, -3 * c * (v j ^ 2 * (1 + a j)) * em a j T = -3 * c * ∑ j ∈ univ.erase i, v j ^ 2 * (1 + a j) * em a j T := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [ea, k3]
      linear_combination v i * (1 - 4 * c * v i ^ 2) * k1 - 3 * c * v i * k2
    · rw [Ph_ne a h, sum_eq_zero fun j _ => by rw [Ph_ne a h, mul_zero]]; ring
  · split_ifs with h
    · rw [sum_eq_single_of_mem S (by simp [mem_powersetCard, h]) fun A _ hA => by rw [Ph_ne a (Ne.symm hA), mul_zero]]
      have k := Ph_zero a hd
      rw [prod_mul_distrib]; linear_combination 6 * c * (∏ i ∈ S, v i) * k
    · rw [sum_eq_zero fun A hA => ?_]; · ring
      rw [Ph_ne a fun e => h (by rw [e]; exact (mem_powersetCard.1 hA).2), mul_zero]

theorem single_sum (i : Fin n) (f : Fin n → ℝ) : (∑ k, if ({i} : Finset (Fin n)) = {k} then f k else 0) = f i := by
  rw [sum_eq_single i (fun k _ hk => ite_eq_right (by simpa using hk.symm)) fun h => absurd (mem_univ i) h]; simp
theorem cq_one (c : ℝ) (v a : Fin n → ℝ) (i : Fin n) {T : Finset (Fin n)} (hd : Disjoint {i} T) : √3 ^ T.card * cq (1 / 4) (test c v a) {i} T =
    v i * (1 + a i) * ea a (fun j => -3 * c * (v j ^ 2 * (1 + a j))) (1 - 4 * c * v i ^ 2) (univ.erase i) T := by
  rw [cq_test c v a hd, single_sum i fun k => v k * (1 + a k) * ea a (fun j => -3 * c * (v j ^ 2 * (1 + a j))) (1 - 4 * c * v k ^ 2) (univ.erase k) T]; simp
theorem cq_three (c : ℝ) (v a : Fin n → ℝ) {S T : Finset (Fin n)} (hS : S.card = 3) (hd : Disjoint S T) : √3 ^ T.card * cq (1 / 4) (test c v a) S T =
    -(6 * c * (∏ i ∈ S, v i * (1 + a i)) * el a T) := by
  rw [cq_test c v a hd, ite_eq_left hS, sum_eq_zero fun i _ => ite_eq_right fun h => by rw [h] at hS; simp at hS]; ring
theorem cq_other (c : ℝ) (v a : Fin n → ℝ) {S T : Finset (Fin n)} (h1 : S.card ≠ 1) (h3 : S.card ≠ 3) (hd : Disjoint S T) : cq (1 / 4) (test c v a) S T = 0 := by
  have h := cq_test c v a hd
  rw [ite_eq_right h3, sum_eq_zero fun i _ => ite_eq_right fun h => h1 (by rw [h]; simp), sub_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_pos r3p _).ne'

theorem split13 (f : Finset (Fin n) → ℝ) (h : ∀ S, S.card ≠ 1 → S.card ≠ 3 → f S = 0) : ∑ S, f S = ∑ i, f {i} + ∑ S ∈ univ.powersetCard 3, f S := by
  rw [← sum_one, show (univ : Finset (Fin n)).powersetCard 3 = univ.filter fun S : Finset (Fin n) => S.card = 3 by ext S; simp [mem_powersetCard], sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h1 : S.card = 1
  · simp [h1]
  · by_cases h3 : S.card = 3
    · simp [h3]
    · simp [h1, h3, h S h1 h3]

theorem disj_pow (S : Finset (Fin n)) : (univ.filter fun T : Finset (Fin n) => Disjoint S T) = (univ \ S).powerset := by
  ext T; simp only [mem_filter, mem_univ, true_and, mem_powerset, disjoint_left, subset_iff, mem_sdiff]
  exact ⟨fun h i hi hs => h hs hi, fun h i hi ht => h ht hi⟩

theorem dual_norm : DualNorm := fun n v a c => by
  have sq3 : ∀ (S T : Finset (Fin n)), (3 : ℝ) ^ T.card * cq (1 / 4) (test c v a) S T ^ 2 = (√3 ^ T.card * cq (1 / 4) (test c v a) S T) ^ 2 := fun S T => by
    rw [mul_pow, ← pow_mul, mul_comm T.card 2, pow_mul, sq_sqrt (by norm_num)]
  have pos : ∀ i, 1 + a i ^ 2 ≠ 0 := fun i => by positivity
  rw [dual, split13]
  · have e1 : ∀ i, ∑ T : Finset (Fin n) with Disjoint {i} T, 2 ^ (({i} : Finset (Fin n)).card - 1) * (3 : ℝ) ^ T.card * cq (1 / 4) (test c v a) {i} T ^ 2 =
        (∏ i, (1 + a i ^ 2)) * (v i ^ 2 * wi (a i) * ((1 - 3 * c * ∑ j, v j ^ 2 * Ai (a j) - c * v i ^ 2 * (4 - 3 * Ai (a i))) ^ 2 +
          9 * c ^ 2 * (∑ j, v j ^ 4 * Di (a j) - v i ^ 4 * Di (a i)))) := fun i => by
      have e : ∀ T ∈ univ.filter fun T : Finset (Fin n) => Disjoint {i} T, 2 ^ (({i} : Finset (Fin n)).card - 1) * (3 : ℝ) ^ T.card * cq (1 / 4) (test c v a) {i} T ^ 2 =
          (v i * (1 + a i)) ^ 2 * ea a (fun j => -3 * c * (v j ^ 2 * (1 + a j))) (1 - 4 * c * v i ^ 2) (univ.erase i) T ^ 2 := fun T hT => by
        rw [card_singleton, Nat.sub_self, pow_zero, one_mul, sq3, cq_one c v a i (mem_filter.1 hT).2]; ring
      rw [sum_congr rfl e, ← mul_sum, disj_pow, sdiff_singleton_eq_erase, ea_sq, ← mul_prod_erase univ (fun i => 1 + a i ^ 2) (mem_univ i),
        ← add_sum_erase univ (fun j => v j ^ 2 * Ai (a j)) (mem_univ i), ← add_sum_erase univ (fun j => v j ^ 4 * Di (a j)) (mem_univ i), add_sub_cancel_left]
      have k1 : ∑ j ∈ univ.erase i, -3 * c * (v j ^ 2 * (1 + a j)) * ((1 + 3 * a j) / (1 + a j ^ 2)) = -3 * c * ∑ j ∈ univ.erase i, v j ^ 2 * Ai (a j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold Ai; ring
      have k2 : ∑ j ∈ univ.erase i, (-3 * c * (v j ^ 2 * (1 + a j))) ^ 2 * ((3 - a j) / (1 + a j ^ 2)) ^ 2 = 9 * c ^ 2 * ∑ j ∈ univ.erase i, v j ^ 4 * Di (a j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold Di; ring
      rw [k1, k2, wi]
      have := pos i
      field_simp; ring
    have e3 : ∑ S ∈ univ.powersetCard 3, ∑ T : Finset (Fin n) with Disjoint S T, 2 ^ (S.card - 1) * (3 : ℝ) ^ T.card * cq (1 / 4) (test c v a) S T ^ 2 =
        (∏ i, (1 + a i ^ 2)) * (144 * c ^ 2 * es 3 (fun i => v i ^ 2 * wi (a i)) univ) := by
      rw [es, mul_sum, mul_sum]; refine sum_congr rfl fun S hS => ?_
      have hS := (mem_powersetCard.1 hS).2
      have e : ∀ T ∈ univ.filter fun T : Finset (Fin n) => Disjoint S T, 2 ^ (S.card - 1) * (3 : ℝ) ^ T.card * cq (1 / 4) (test c v a) S T ^ 2 =
          144 * c ^ 2 * (∏ i ∈ S, v i * (1 + a i)) ^ 2 * el a T ^ 2 := fun T hT => by
        rw [mul_assoc, sq3, cq_three c v a hS (mem_filter.1 hT).2, hS]; ring
      rw [sum_congr rfl e, ← mul_sum, disj_pow, el_sq, ← prod_sdiff (subset_univ S), ← prod_pow]
      have : ∏ i ∈ S, (v i * (1 + a i)) ^ 2 = (∏ i ∈ S, (1 + a i ^ 2)) * ∏ i ∈ S, v i ^ 2 * wi (a i) := by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by have := pos i; unfold wi; field_simp
      rw [this]; ring
    rw [sum_congr rfl fun i _ => e1 i, e3, ← mul_sum, ← mul_add, UU]
    congr 2
    have := (es_all (fun i => v i ^ 2 * wi (a i)) univ).2.2
    linear_combination 24 * c ^ 2 * this
  · intro S h1 h3
    exact sum_eq_zero fun T hT => by rw [cq_other c v a h1 h3 (mem_filter.1 hT).2]; ring

/-! ## The pairing -/

theorem ea_empty (a β : Fin n → ℝ) (α : ℝ) (R : Finset (Fin n)) : ea a β α R ∅ = α + ∑ j ∈ R, β j := by simp [ea, el, em]

theorem cube_pair (f : Cube n → ℝ) (w : Fin n → ℝ) : (Ex fun y => f y * lin w y ^ 3) =
    ∑ i, coeff f {i} * (w i * (3 * ∑ j, w j ^ 2 - 2 * w i ^ 2)) + 6 * ∑ S ∈ univ.powersetCard 3, coeff f S * ∏ i ∈ S, w i := by
  have hs : ∀ (y : Cube n) i, sg (y i) ^ 2 = 1 := fun y i => by cases y i <;> simp [sg]
  have e : ∀ y : Cube n, f y * lin w y ^ 3 = ∑ i, w i * (3 * ∑ j, w j ^ 2 - 2 * w i ^ 2) * (f y * walsh {i} y) + 6 * ∑ S ∈ univ.powersetCard 3, (∏ i ∈ S, w i) * (f y * walsh S y) := fun y => by
    have h3 := (es_all (fun i => w i * sg (y i)) univ).2.2
    have k2 : ∑ i, (w i * sg (y i)) ^ 2 = ∑ i, w i ^ 2 := sum_congr rfl fun i _ => by rw [mul_pow, hs, mul_one]
    have k1 : ∑ i, w i * (3 * ∑ j, w j ^ 2 - 2 * w i ^ 2) * (f y * walsh {i} y) = f y * (3 * (∑ i, w i * sg (y i)) * ∑ j, w j ^ 2 - 2 * ∑ i, (w i * sg (y i)) ^ 3) := by
      generalize ∑ j, w j ^ 2 = X
      have : ∀ i ∈ univ, w i * (3 * X - 2 * w i ^ 2) * (f y * walsh {i} y) = 3 * X * f y * (w i * sg (y i)) - 2 * f y * (w i * sg (y i)) ^ 3 := fun i _ => by
        rw [walsh_single]; have := hs y i
        linear_combination (2 * f y * w i ^ 3 * sg (y i)) * this
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
    have k3 : ∑ S ∈ univ.powersetCard 3, (∏ i ∈ S, w i) * (f y * walsh S y) = f y * es 3 (fun i => w i * sg (y i)) univ := by
      rw [es, mul_sum]; exact sum_congr rfl fun S _ => by rw [prod_mul_distrib, walsh]; ring
    rw [k1, k3]; rw [k2] at h3; unfold lin; linear_combination -(f y) * h3
  rw [Ex_congr e, Ex_add, Ex_sum univ fun i y => w i * (3 * ∑ j, w j ^ 2 - 2 * w i ^ 2) * (f y * walsh {i} y), Ex_mul_left, Ex_sum (univ.powersetCard 3) fun S y => (∏ i ∈ S, w i) * (f y * walsh S y)]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [Ex_mul_left, coeff]; ring
  · congr 1; exact sum_congr rfl fun S _ => by rw [Ex_mul_left, coeff]; ring

theorem pairing : Pairing := fun n α v a c x hx => by
  rw [cube_pair, pairf, split13]
  · have e1 : ∀ i, coeff (sgn α) {i} * cq (1 / 4) (test c v a) {i} ∅ = x * (v i ^ 2 * (1 + a i) * (1 - 4 * c * v i ^ 2 - 3 * c * (LL v a - v i ^ 2 * (1 + a i)))) := fun i => by
      have h := cq_one c v a i (disjoint_empty_right _)
      rw [card_empty, pow_zero, one_mul, ea_empty, ← mul_sum] at h
      rw [h, hx, LL, ← add_sum_erase univ (fun j => v j ^ 2 * (1 + a j)) (mem_univ i)]; ring
    have e3 : ∑ S ∈ univ.powersetCard 3, coeff (sgn α) S * cq (1 / 4) (test c v a) S ∅ = -(6 * c) * ∑ S ∈ univ.powersetCard 3, coeff (sgn α) S * ∏ i ∈ S, v i * (1 + a i) := by
      rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
      have h := cq_three c v a (mem_powersetCard.1 hS).2 (disjoint_empty_right S)
      rw [card_empty, pow_zero, one_mul] at h
      rw [h, el, prod_empty]; ring
    have eM : ∑ j, (v j * (1 + a j)) ^ 2 = MM v a := sum_congr rfl fun j _ => by ring
    rw [e3, sum_congr rfl fun i _ => e1 i, eM, sum_congr rfl fun i _ => show coeff (sgn α) {i} * (v i * (1 + a i) * (3 * MM v a - 2 * (v i * (1 + a i)) ^ 2)) =
      x * (v i ^ 2 * (1 + a i) * (3 * MM v a - 2 * (v i * (1 + a i)) ^ 2)) by rw [hx]; ring, ← mul_sum, ← mul_sum]
    have e4 : ∑ i, v i ^ 2 * (1 + a i) * (1 - 4 * c * v i ^ 2 - 3 * c * (LL v a - v i ^ 2 * (1 + a i))) + c * ∑ i, v i ^ 2 * (1 + a i) * (3 * MM v a - 2 * (v i * (1 + a i)) ^ 2) = lx c v a := by
      have : lx c v a = ∑ i, (v i ^ 2 * (1 + a i) * (1 + 3 * c * (MM v a - LL v a)) - c * (v i ^ 4 * ((1 + a i) * (1 - 3 * a i) + 2 * (1 + a i) ^ 3))) := by
        rw [sum_sub_distrib, ← sum_mul, ← mul_sum, lx]; change _ = LL v a * _ - _; ring
      rw [this, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    linear_combination x * e4
  · intro S h1 h3; rw [cq_other c v a h1 h3 (disjoint_empty_right S), mul_zero]
end
end Every.Tilt
