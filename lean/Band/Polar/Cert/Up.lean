import Band.Polar.Radial

/-! # Fixed-point numbers with outward rounding

`Up x a`: `0 ≤ x ≤ a/N`; `Lo x a`: `a/N ≤ x`. All computations of the certificate are on natural numbers. -/
noncomputable section
namespace Band.Cert
open Real

/-- The unit `2^40`. -/
def N : ℕ := 1099511627776
/-- Product and quotients by constants, rounded up. -/
def mu (a b : ℕ) : ℕ := a*b/N+1
def du (a k : ℕ) : ℕ := a/k+1

structure Up (x : ℝ) (a : ℕ) : Prop where
  nn : 0 ≤ x
  le : x*N ≤ a
def Lo (x : ℝ) (a : ℕ) : Prop := (a:ℝ) ≤ x*N

lemma N0 : (0:ℝ) < N := by norm_num [N]
lemma div_up (a b : ℕ) : (a:ℝ)/b ≤ (a/b+1 : ℕ) := by
  push_cast; exact (Nat.lt_floor_add_one _).le.trans (by rw [Nat.floor_div_eq_div])
lemma div_lo (a b : ℕ) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := Nat.cast_div_le
lemma sub_up (a b : ℕ) : (a:ℝ)-b ≤ (a-b : ℕ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add

variable {x y K : ℝ} {a b k : ℕ}
namespace Up
lemma le' (h : Up x a) : x ≤ a/N := (le_div_iff₀ N0).mpr h.le
lemma mk' (h : 0 ≤ x) (h' : x ≤ a/N) : Up x a := ⟨h,(le_div_iff₀ N0).mp h'⟩
lemma mono (h : Up x a) (h0 : 0 ≤ y) (h1 : y ≤ x) : Up y a := ⟨h0,(mul_le_mul_of_nonneg_right h1 N0.le).trans h.le⟩
lemma one : Up 1 N := ⟨zero_le_one,by simp⟩
lemma add (h : Up x a) (g : Up y b) : Up (x+y) (a+b) := ⟨add_nonneg h.nn g.nn,by push_cast; linarith [h.le,g.le]⟩
lemma mul (h : Up x a) (g : Up y b) : Up (x*y) (mu a b) := by
  refine mk' (mul_nonneg h.nn g.nn) ?_
  have k := mul_le_mul h.le' g.le' g.nn (by have := N0; positivity)
  have u := div_up (a*b) N
  rw [le_div_iff₀ N0]
  have := mul_le_mul_of_nonneg_right k N0.le
  refine this.trans (le_trans (le_of_eq ?_) u)
  have := N0.ne'
  push_cast; field_simp
lemma nmul (hK : K = (k:ℝ)) (h : Up x a) : Up (K*x) (k*a) := by
  subst hK; exact ⟨mul_nonneg (Nat.cast_nonneg _) h.nn,by push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)⟩
lemma ndiv (hK : K = (k:ℝ)) (h : Up x a) : Up (x/K) (du a k) := by
  subst hK
  refine ⟨div_nonneg h.nn (Nat.cast_nonneg _),le_trans ?_ (div_up a k)⟩
  rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h.le (Nat.cast_nonneg _)
/-- A rational number. -/
lemma rat (h0 : 0 ≤ x) (h : x ≤ (a:ℝ)/k) : Up x (du (a*N) k) := by
  refine ⟨h0,le_trans ?_ (div_up (a*N) k)⟩
  push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h N0.le
lemma min_l (h : Up x a) (b : ℕ) (hb : a ≤ b) : Up x (min a b) := by rwa [min_eq_left hb]
/-- The inverse of a number with a lower bound. -/
lemma inv (h : Lo y b) (hb : 0 < b) : Up (1/y) (du (N*N) b) := by
  have b0 : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have y0 : 0 < y := by
    by_contra h'; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h') N0.le
    unfold Lo at h; linarith
  refine ⟨by positivity,le_trans ?_ (div_up (N*N) b)⟩
  unfold Lo at h
  push_cast; rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ y0 b0]
  nlinarith [mul_le_mul_of_nonneg_left h N0.le]
end Up

lemma Lo.sub (h : (b:ℝ) ≤ y*N) (g : Up x a) (hxy : x ≤ y) : Lo (y-x) (b-a) := by
  unfold Lo
  rcases le_total a b with k|k
  · rw [Nat.cast_sub k]; linarith [g.le]
  · rw [Nat.sub_eq_zero_of_le k]; push_cast; exact mul_nonneg (by linarith) N0.le
lemma Lo.mul (h : Lo x a) (g : Lo y b) (h0 : 0 ≤ x) : Lo (x*y) (a*b/N) := by
  unfold Lo at *
  refine (div_lo _ _).trans ?_
  rw [div_le_iff₀ N0]
  push_cast
  nlinarith [mul_le_mul h g (Nat.cast_nonneg _) (by have := N0; positivity)]

/-! ## The exponential -/
def sq (a : ℕ) : ℕ := mu a a
/-- `e^(-x) ≤ (1-h+h²/2)^1024`, `h = x/1024`. -/
def expU (a : ℕ) : ℕ :=
  sq (sq (sq (sq (sq (sq (sq (sq (sq (sq (N-a/1024+du (mu (a/1024) (a/1024)) 2))))))))))

lemma exp_two {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  have := quadratic_le_exp_of_nonneg h
  have e : exp (-x)*exp x = 1 := by rw [← exp_add]; simp
  have p := exp_pos (-x)
  have q : (1-x+x^2/2)*(1+x+x^2/2) = 1+x^4/4 := by ring
  have r : 0 < 1+x+x^2/2 := by positivity
  have s : exp (-x)*(1+x+x^2/2) ≤ 1 := (mul_le_mul_of_nonneg_left this p.le).trans e.le
  refine le_of_mul_le_mul_right (s.trans ?_) r
  rw [q]; have : 0 ≤ x^4 := by positivity
  linarith

lemma Up.sq (h : Up x a) : Up (x^2) (sq a) := by rw [pow_two]; exact h.mul h

lemma exp_up (h : Lo x a) (_ : 0 ≤ x) : Up (exp (-x)) (expU a) := by
  set b := a/1024 with hb
  set z : ℝ := (b:ℝ)/N with hz
  have z0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) N0.le
  have hz1 : z ≤ x/1024 := by
    rw [hz,div_le_div_iff₀ N0 (by norm_num)]
    have := div_lo a 1024
    unfold Lo at h
    rw [← hb] at this
    push_cast at this
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  have uz : Up z b := .mk' z0 le_rfl
  have B : Up (exp (-(x/1024))) (N-b+du (mu b b) 2) := by
    refine ⟨(exp_pos _).le,?_⟩
    have e1 : exp (-(x/1024)) ≤ 1-z+z^2/2 := (exp_le_exp.mpr (by linarith)).trans (exp_two z0)
    have e2 := ((uz.mul uz).ndiv (K := 2) (k := 2) (by norm_num)).le
    have e3 := sub_up N b
    have e4 : z*N = b := by rw [hz]; exact div_mul_cancel₀ _ N0.ne'
    have := mul_le_mul_of_nonneg_right e1 N0.le
    push_cast
    nlinarith
  have e : exp (-x) = ((((((((((exp (-(x/1024)))^2)^2)^2)^2)^2)^2)^2)^2)^2)^2 := by
    simp only [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]; exact B.sq.sq.sq.sq.sq.sq.sq.sq.sq.sq

end Band.Cert
