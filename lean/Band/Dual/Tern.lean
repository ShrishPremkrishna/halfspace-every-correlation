import Band.Dual.Interfaces
import Band.Mask.Gram

/-! # The sparse cube in letters: the orthonormal basis `Y_S Z_T`, Parseval, and the Gram inequality with every mask term -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP Tri
noncomputable section
variable {n : ℕ} {p : ℝ}

/-- The basis of one letter. -/
def fi (p : ℝ) (j z : Fin 3) : ℝ := ![1, lval z / √p, ((if z = 0 then 0 else 1) - p) / √(p * (1 - p))] j
def tb (p : ℝ) (z j : Fin 3) : ℝ := P3 p z * fi p j z
def tST (S T : Finset (Fin n)) (i : Fin n) : Fin 3 := if i ∈ S then 1 else if i ∈ T then 2 else 0

theorem tST_one (S T : Finset (Fin n)) (i : Fin n) : tST S T i = 1 ↔ i ∈ S := by
  unfold tST; split_ifs <;> simp_all
theorem tST_two {S T : Finset (Fin n)} (h : Disjoint S T) (i : Fin n) : tST S T i = 2 ↔ i ∈ T := by
  unfold tST
  by_cases h1 : i ∈ S
  · simp [h1, disjoint_left.1 h h1]
  · by_cases h2 : i ∈ T <;> simp [h1, h2]

theorem sum_ST (f : Vec n (Fin 3) → ℝ) : ∑ t, f t = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, f (tST S T) := by
  rw [sum_sigma']
  refine sum_bij' (fun t _ => (⟨univ.filter fun i => t i = 1, univ.filter fun i => t i = 2⟩ : (_ : Finset (Fin n)) × Finset (Fin n))) (fun q _ => tST q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    rw [disjoint_filter]; intro i _ h; rw [h]; decide
  · intro _ _; exact mem_univ _
  · intro t _; funext i
    simp only [tST, mem_filter, mem_univ, true_and]
    generalize t i = u; fin_cases u <;> simp
  · rintro ⟨S, T⟩ h
    have hd : Disjoint S T := (mem_filter.1 (mem_sigma.1 h).2).2
    have e1 : (univ.filter fun i => tST S T i = 1) = S := by ext i; rw [mem_filter, tST_one]; simp
    have e2 : (univ.filter fun i => tST S T i = 2) = T := by ext i; rw [mem_filter, tST_two hd]; simp
    simp only [e1, e2]
  · intro t _; congr 1; funext i
    simp only [tST, mem_filter, mem_univ, true_and]
    generalize t i = u; fin_cases u <;> simp

theorem prod_ST (w : Fin 3 → ℝ) (h0 : w 0 = 1) {S T : Finset (Fin n)} (h : Disjoint S T) : ∏ i, w (tST S T i) = w 1 ^ S.card * w 2 ^ T.card := by
  have e : ∀ i, w (tST S T i) = (if i ∈ S then w 1 else 1) * if i ∈ T then w 2 else 1 := fun i => by
    by_cases h1 : i ∈ S
    · simp [tST, h1, disjoint_left.1 h h1]
    · by_cases h2 : i ∈ T <;> simp [tST, h1, h2, h0]
  simp only [e]; rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const]

theorem fi_prod (S T : Finset (Fin n)) (h : Disjoint S T) (I : Finset (Fin n)) (x : Cube n) :
    ∏ i, fi p (tST S T i) (zt I x i) = YS p S I x * ZS p T I := by
  have e : ∀ i, fi p (tST S T i) (zt I x i) = (if i ∈ S then Yv p I x i else 1) * if i ∈ T then ((if i ∈ I then 1 else 0) - p) / √(p * (1 - p)) else 1 := fun i => by
    by_cases h1 : i ∈ S
    · simp only [tST, h1, ite_true, disjoint_left.1 h h1, ite_false, mul_one, fi, Matrix.cons_val_one, Matrix.cons_val_zero, lval_zt, Yv]
      split_ifs <;> simp
    · by_cases h2 : i ∈ T
      · by_cases h3 : i ∈ I <;> cases hx : x i <;> simp [tST, h1, h2, fi, zt, lt3, h3, hx]
      · simp [tST, h1, h2, fi]
  simp only [e]; rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, YS, ZS]

/-- `F` is a function of the visible letters. -/
def Vis (F : Finset (Fin n) → Cube n → ℝ) (s : Vec n (Fin 3) → ℝ) : Prop := ∀ I x, F I x = s (zt I x)

theorem coord_tb {F : Finset (Fin n) → Cube n → ℝ} {s : Vec n (Fin 3) → ℝ} (hF : Vis F s) {S T : Finset (Fin n)} (h : Disjoint S T) :
    coord (tb p) s (tST S T) = cq p F S T := by
  have h1 := EQ_letters p fun z => (∏ i, fi p (tST S T i) (z i)) * s z
  rw [cq, coord]
  have e : (EQ p fun I x => F I x * (YS p S I x * ZS p T I)) = EQ p fun I x => (∏ i, fi p (tST S T i) (zt I x i)) * s (zt I x) :=
    EQ_congr fun I x => by rw [fi_prod S T h, hF I x]; ring
  rw [e, h1, avg]
  exact sum_congr rfl fun z _ => by simp only [tb, prod_mul_distrib]; ring

theorem gram_tb (hp : 0 < p) (hp1 : p < 1) (x y : Fin 3) : gram (fun _ => 1) (tb p) (tb p) x y = if x = y then P3 p x else 0 := by
  have h1 : 0 < 1 - p := by linarith
  have e1 : √p * √p = p := mul_self_sqrt hp.le
  have e2 : √(p * (1 - p)) * √(p * (1 - p)) = p * (1 - p) := mul_self_sqrt (by positivity)
  have k1 : ∀ a b : ℝ, a / √p * (b / √p) = a * b / p := fun a b => by rw [div_mul_div_comm, e1]
  have k2 : ∀ a b : ℝ, a / √(p * (1 - p)) * (b / √(p * (1 - p))) = a * b / (p * (1 - p)) := fun a b => by rw [div_mul_div_comm, e2]
  have e : gram (fun _ => 1) (tb p) (tb p) x y = P3 p x * P3 p y * (1 + lval x * lval y / p +
      ((if x = 0 then 0 else 1) - p) * ((if y = 0 then 0 else 1) - p) / (p * (1 - p))) := by
    rw [← k1, ← k2]; simp only [gram, tb, fi, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have h3 := h1.ne'
  have h4 := hp.ne'
  rw [e]
  fin_cases x <;> fin_cases y <;> simp [P3, lval] <;> field_simp <;> first | ring1 | (right; ring1)

/-- Parseval on the sparse cube. -/
theorem parsevalQ (hp : 0 < p) (hp1 : p < 1) {F K : Finset (Fin n) → Cube n → ℝ} {s u : Vec n (Fin 3) → ℝ} (hF : Vis F s) (hK : Vis K u) :
    (EQ p fun I x => F I x * K I x) = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, cq p F S T * cq p K S T := by
  have h1 := factor (fun _ : Fin 3 => (1 : ℝ)) (tb p) (tb p) s u
  have h2 : pair (gram (fun _ => 1) (tb p) (tb p)) s u = avg (P3 p) fun z => s z * u z := by
    rw [pair, avg]; refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single x]
    · simp only [gram_tb hp hp1, ite_true]; ring
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ i) (by rw [gram_tb hp hp1, ite_eq_right fun h => hi h.symm]), zero_mul, zero_mul]
    · intro h; exact absurd (mem_univ x) h
  rw [h2, ← EQ_letters] at h1
  rw [EQ_congr fun I x => show F I x * K I x = s (zt I x) * u (zt I x) by rw [hF, hK], h1, avg, sum_ST]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T hT => ?_
  have hd := (mem_filter.1 hT).2
  rw [coord_tb hF hd, coord_tb hK hd]; simp

theorem vis_vis (a : Fin n → ℝ) : Vis (vis a) (row3 a) := fun I x => (row3_zt a I x).symm

/-- The Gram inequality with every term. -/
theorem gram_full (hp : 0 < p) (hp1 : p < 1 / 2) (a : Fin n → ℝ) :
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2) ^ S.card * ((1 - 2 * p) / (2 * (1 - p))) ^ T.card * cq p (vis a) S T ^ 2 ≤ 1 / 3 := by
  have h := triangle hp.le hp1.le (row3_flip a) (row3_le a)
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < p * (1 - p) := mul_pos hp h1
  set c : Fin 3 → ℝ := ![1, √p / (2 * p), 2 / √(p * (1 - p))] with hc
  have e1 : ∀ z j, ternary p z j = tb p z j * c j := fun z j => by
    have hs := sqrt_pos.2 hp
    have hq := sqrt_pos.2 h2
    have q1 : √p ^ 2 = p := sq_sqrt hp.le
    have q2 : √(p * (1 - p)) ^ 2 = p * (1 - p) := sq_sqrt h2.le
    have k1 : ∀ a : ℝ, a / √p * (√p / (2 * p)) = a / (2 * p) := fun a => by field_simp
    have k2 : ∀ a : ℝ, a / √(p * (1 - p)) * (2 / √(p * (1 - p))) = a * 2 / (p * (1 - p)) := fun a => by rw [div_mul_div_comm, ← sq, q2]
    have h3 : 1 - p ≠ 0 := h1.ne'
    rw [tb, mul_assoc]
    fin_cases j
    · fin_cases z <;> simp [ternary, P3, fi, hc]
    · have : fi p 1 z * c 1 = lval z / (2 * p) := k1 _
      change ternary p z 1 = P3 p z * (fi p 1 z * c 1); rw [this]
      fin_cases z <;> simp [ternary, P3, lval] <;> field_simp <;> ring
    · have : fi p 2 z * c 2 = ((if z = 0 then 0 else 1) - p) * 2 / (p * (1 - p)) := k2 _
      change ternary p z 2 = P3 p z * (fi p 2 z * c 2); rw [this]
      fin_cases z <;> simp [ternary, P3] <;> field_simp
  have e2 : ∀ t : Vec n (Fin 3), coord (ternary p) (row3 a) t = (∏ i, c (t i)) * coord (tb p) (row3 a) t := fun t => by
    rw [coord, coord, mul_sum]; refine sum_congr rfl fun x _ => ?_
    simp only [e1, prod_mul_distrib]; ring
  rw [avg, sum_ST] at h
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => sum_congr rfl fun T hT => ?_)) h
  have hd := (mem_filter.1 hT).2
  rw [e2, coord_tb (vis_vis a) hd, prod_ST _ rfl hd, prod_ST _ rfl hd]
  have k : ∀ (u w c d E : ℝ) (m k : ℕ), u ^ m * w ^ k * (c ^ m * d ^ k * E) ^ 2 = (u * c ^ 2) ^ m * (w * d ^ 2) ^ k * E ^ 2 := fun u w c d E m k => by ring
  rw [k]
  have e3 : weights p 1 * c 1 ^ 2 = 1 / 2 := by
    change 2 * p * (√p / (2 * p)) ^ 2 = _; rw [div_pow, sq_sqrt hp.le]; field_simp
  have e4 : weights p 2 * c 2 ^ 2 = (1 - 2 * p) / (2 * (1 - p)) := by
    change p * (1 - 2 * p) / 8 * (2 / √(p * (1 - p))) ^ 2 = _; rw [div_pow, sq_sqrt h2.le]; field_simp; ring
  rw [e3, e4]
end
end Every.Band.Dual
