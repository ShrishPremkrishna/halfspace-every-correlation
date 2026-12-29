import Band.Need.Coord

/-! # One pair of factors: the form with two cosines, the growth bound, the difference

`fr r q u` is the factor `cos s cos t + sin s sin t / r` at `s² + t² = 2 r² u`, `s t = r² q u`;
the other sign is `fr r (-q) u`. -/
noncomputable section
namespace Band
open Real

lemma chain {F G : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (G x) x) (h0 : 0 ≤ F 0)
    (hG : ∀ x, 0 ≤ x → 0 ≤ G x) : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx =>
  Every.Need.grow (b := x) (fun y _ => hd y) h0 (fun y hy => hG y hy.1) x ⟨hx,le_rfl⟩

/-! ## Taylor bounds of the cosine -/

lemma dpow (k : ℕ) (c x : ℝ) : HasDerivAt (fun x : ℝ => x^(k+1)/c) ((k+1)*x^k/c) x := by
  simpa using (hasDerivAt_pow (k+1) x).div_const c

lemma sin3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x-(x-x^3/6) :=
  chain (G := fun x => cos x-(1-x^2/2)) (fun x => ((hasDerivAt_sin x).sub
    ((hasDerivAt_id' x).sub (dpow 2 6 x))).congr_deriv (by push_cast; ring)) (by simp)
    fun x _ => by linarith [one_sub_sq_div_two_le_cos (x := x)]
lemma cos4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1-x^2/2+x^4/24)-cos x :=
  chain (G := fun x => sin x-(x-x^3/6)) (fun x => ((((hasDerivAt_const x (1:ℝ)).sub (dpow 1 2 x)).add
    (dpow 3 24 x)).sub (hasDerivAt_cos x)).congr_deriv (by push_cast; ring)) (by simp) sin3
lemma sin5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x-x^3/6+x^5/120)-sin x :=
  chain (G := fun x => (1-x^2/2+x^4/24)-cos x) (fun x => ((((hasDerivAt_id' x).sub (dpow 2 6 x)).add
    (dpow 4 120 x)).sub (hasDerivAt_sin x)).congr_deriv (by push_cast; ring)) (by simp) cos4
lemma cos6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x-(1-x^2/2+x^4/24-x^6/720) :=
  chain (G := fun x => (x-x^3/6+x^5/120)-sin x) (fun x => ((hasDerivAt_cos x).sub
    ((((hasDerivAt_const x (1:ℝ)).sub (dpow 1 2 x)).add (dpow 3 24 x)).sub (dpow 5 720 x))).congr_deriv
    (by push_cast; ring)) (by simp) sin5
lemma sin7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x-(x-x^3/6+x^5/120-x^7/5040) :=
  chain (G := fun x => cos x-(1-x^2/2+x^4/24-x^6/720)) (fun x => ((hasDerivAt_sin x).sub
    ((((hasDerivAt_id' x).sub (dpow 2 6 x)).add (dpow 4 120 x)).sub (dpow 6 5040 x))).congr_deriv
    (by push_cast; ring)) (by simp) cos6
lemma cos8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1-x^2/2+x^4/24-x^6/720+x^8/40320)-cos x :=
  chain (G := fun x => sin x-(x-x^3/6+x^5/120-x^7/5040)) (fun x => (((((((hasDerivAt_const x (1:ℝ)).sub
    (dpow 1 2 x)).add (dpow 3 24 x)).sub (dpow 5 720 x)).add (dpow 7 40320 x)).sub
    (hasDerivAt_cos x))).congr_deriv (by push_cast; ring)) (by simp) sin7

/-- The same with `y = x²`. -/
lemma cos_sq {y : ℝ} (hy : 0 ≤ y) :
    1-y/2 ≤ cos √y ∧ cos √y ≤ 1-y/2+y^2/24 ∧ 1-y/2+y^2/24-y^3/720 ≤ cos √y ∧
    cos √y ≤ 1-y/2+y^2/24-y^3/720+y^4/40320 := by
  have h0 := sqrt_nonneg y
  have h2 := sq_sqrt hy
  have h4 := cos4 _ h0
  have h6 := cos6 _ h0
  have h8 := cos8 _ h0
  have e4 : √y^4 = y^2 := by rw [show √y^4 = (√y^2)^2 by ring,h2]
  have e6 : √y^6 = y^3 := by rw [show √y^6 = (√y^2)^3 by ring,h2]
  have e8 : √y^8 = y^4 := by rw [show √y^8 = (√y^2)^4 by ring,h2]
  rw [h2,e4] at h4
  rw [h2,e4,e6] at h6
  rw [h2,e4,e6,e8] at h8
  have := one_sub_sq_div_two_le_cos (x := √y)
  rw [h2] at this
  exact ⟨this,by linarith,by linarith,by linarith⟩

/-! ## The factor -/

def fr (r q u : ℝ) := (1+r)/(2*r)*cos √(2*r^2*u*(1-q))-(1-r)/(2*r)*cos √(2*r^2*u*(1+q))

lemma fp_eq {r q u s t : ℝ} (hr : 0 < r) (h1 : s^2+t^2 = 2*r^2*u) (h2 : s*t = r^2*q*u) :
    Every.Need.fp (1/r) s t = fr r q u := by
  have e1 : 2*r^2*u*(1-q) = (s-t)^2 := by linear_combination -h1+2*h2
  have e2 : 2*r^2*u*(1+q) = (s+t)^2 := by linear_combination -h1-2*h2
  unfold fr Every.Need.fp
  rw [e1,e2,sqrt_sq_eq_abs,sqrt_sq_eq_abs,cos_abs,cos_abs,cos_sub,cos_add]
  field_simp; ring

lemma fm_eq {r q u s t : ℝ} (hr : 0 < r) (h1 : s^2+t^2 = 2*r^2*u) (h2 : s*t = r^2*q*u) :
    Every.Need.fm (1/r) s t = fr r (-q) u := by
  rw [← fp_eq (s := s) (t := -t) hr (by linear_combination h1) (by linear_combination -h2)]
  unfold Every.Need.fp Every.Need.fm; rw [cos_neg,sin_neg]; ring

end Band
