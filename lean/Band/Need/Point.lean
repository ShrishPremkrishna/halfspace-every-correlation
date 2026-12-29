import Mathlib

/-! # The two factors cos a cos b ± ρ sin a sin b on the square [0,1/2]²

With m = a²+b² and p = ρ tan a tan b their logarithms are compared with polynomials of degree six;
the last lemma multiplies the factors and subtracts the two products. -/
noncomputable section
namespace Every.Need
open Real Set

lemma grow {F G : ℝ → ℝ} {b : ℝ} (hd : ∀ x ∈ Icc 0 b, HasDerivAt F (G x) x)
    (h0 : 0 ≤ F 0) (hG : ∀ x ∈ Icc 0 b, 0 ≤ G x) : ∀ x ∈ Icc 0 b, 0 ≤ F x := by
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hG x (interior_subset hx))
  exact fun x hx => h0.trans (m ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1)

lemma cos_half {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_gt_three]⟩

lemma dtan {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : HasDerivAt tan (1+tan a^2) a := by
  have e := (cos_half h).ne'
  refine (hasDerivAt_tan e).congr_deriv ?_
  rw [one_div,← inv_one_add_tan_sq e,inv_inv]

lemma dlogcos {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun a => log (cos a)) (-tan a) a := by
  refine ((hasDerivAt_cos a).log (cos_half h).ne').congr_deriv ?_
  rw [tan_eq_sin_div_cos,neg_div]

lemma tan_low {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : a+a^3/3 ≤ tan a := by
  refine sub_nonneg.mp (grow (F := fun a => tan a-(a+a^3/3)) (G := fun a => tan a^2-a^2)
    (fun x hx => ?_) (by simp) (fun x hx => ?_) a h)
  · refine ((dtan hx).sub ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3))).congr_deriv ?_
    norm_num
  · have := le_tan hx.1 (by linarith [hx.2,pi_gt_three])
    exact sub_nonneg.mpr (pow_le_pow_left₀ hx.1 this 2)

lemma tan_low5 {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : a+a^3/3+2*a^5/15 ≤ tan a := by
  refine sub_nonneg.mp (grow (F := fun a => tan a-(a+a^3/3+2*a^5/15))
    (G := fun a => tan a^2-a^2-2*a^4/3) (fun x hx => ?_) (by simp) (fun x hx => ?_) a h)
  · refine ((dtan hx).sub (((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 15))).congr_deriv ?_
    norm_num; ring
  · have h1 := pow_le_pow_left₀ (by have := hx.1; positivity) (tan_low hx) 2
    have : 0 ≤ x^6 := by positivity
    nlinarith

def tanP (a : ℝ) := a+a^3/3+2*a^5/15+a^7/16

lemma tan_up {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : tan a ≤ tanP a := by
  have k := grow (F := fun a => arctan (tanP a)-a)
    (G := fun a => 1/(1+tanP a^2)*(1+a^2+2*a^4/3+7*a^6/16)-1) (b := 1/2) (fun x _ => ?_)
    (by simp [tanP]) (fun x hx => ?_) a h
  · have k' : a ≤ arctan (tanP a) := by linarith
    have := tan_le_tan_of_lt_of_le_pi_div_two' h k'
    rwa [tan_arctan] at this
  · have d : HasDerivAt tanP (1+x^2+2*x^4/3+7*x^6/16) x := by
      refine ((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        (((hasDerivAt_pow 5 x).const_mul 2).div_const 15)).add
        ((hasDerivAt_pow 7 x).div_const 16)).congr_deriv ?_
      norm_num; ring
    exact d.arctan.sub (hasDerivAt_id' x)
  · rw [one_div,← div_eq_inv_mul,sub_nonneg,one_le_div (by positivity)]
    obtain ⟨h0,h1⟩ := hx
    set v := x^2 with hv
    have v0 : 0 ≤ v := sq_nonneg x
    have v1 : v ≤ 1/4 := by nlinarith
    have e : tanP x^2 = v*(1+v/3+2*v^2/15+v^3/16)^2 := by unfold tanP; rw [hv]; ring
    rw [e,show x^4 = v^2 by rw [hv]; ring,show x^6 = v^3 by rw [hv]; ring]
    have key : 0 ≤ v^3*(43/720-(77/360)*v-(107/1800)*v^2*1-(1/60)*v^3-v^4/256) := by
      apply mul_nonneg (by positivity)
      nlinarith [mul_nonneg v0 v0,mul_nonneg v0 (sub_nonneg.mpr v1),pow_nonneg v0 3,pow_nonneg v0 4,
        pow_le_pow_left₀ v0 v1 2,pow_le_pow_left₀ v0 v1 3,pow_le_pow_left₀ v0 v1 4]
    nlinarith [key]
where
  tan_le_tan_of_lt_of_le_pi_div_two' {a y : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) (k : a ≤ arctan y) :
      tan a ≤ tan (arctan y) := by
    rcases k.eq_or_lt with e|l
    · rw [← e]
    · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [h.1,pi_pos]) (arctan_lt_pi_div_two y) l).le

lemma logcos_up {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) : log (cos a) ≤ -(a^2/2+a^4/12+a^6/45) := by
  refine sub_nonneg.mp (grow (F := fun a => -(a^2/2+a^4/12+a^6/45)-log (cos a))
    (G := fun a => tan a-(a+a^3/3+2*a^5/15)) (fun x hx => ?_) (by simp)
    (fun x hx => sub_nonneg.mpr (tan_low5 hx)) a h)
  refine (((((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).div_const 12)).add
    ((hasDerivAt_pow 6 x).div_const 45)).neg.sub (dlogcos hx)).congr_deriv ?_
  norm_num; ring

lemma logcos_low {a : ℝ} (h : a ∈ Icc (0:ℝ) (1/2)) :
    -(a^2/2+a^4/12+a^6/45+a^8/128) ≤ log (cos a) := by
  refine sub_nonneg.mp (grow (F := fun a => log (cos a)-(-(a^2/2+a^4/12+a^6/45+a^8/128)))
    (G := fun a => tanP a-tan a) (fun x hx => ?_) (by simp)
    (fun x hx => sub_nonneg.mpr (tan_up hx)) a h)
  refine ((dlogcos hx).sub ((((hasDerivAt_pow 2 x).div_const 2).add
    ((hasDerivAt_pow 4 x).div_const 12)).add ((hasDerivAt_pow 6 x).div_const 45) |>.add
    ((hasDerivAt_pow 8 x).div_const 128)).neg).congr_deriv ?_
  unfold tanP; norm_num; ring

lemma log_one_add {p : ℝ} (hp : 0 ≤ p) : log (1+p) ≤ p-p^2/2+p^3/3 := by
  refine sub_nonneg.mp (grow (F := fun p => p-p^2/2+p^3/3-log (1+p)) (G := fun p => p^3/(1+p))
    (b := p) (fun x hx => ?_) (by simp) (fun x hx => ?_) p ⟨hp,le_rfl⟩)
  · have h0 : 1+x ≠ 0 := by linarith [hx.1]
    refine (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3) |>.sub (((hasDerivAt_id' x).const_add 1).log h0)).congr_deriv ?_
    norm_num; field_simp; ring
  · have := hx.1; positivity

lemma artanh_up {p : ℝ} (hp : 0 ≤ p) (h1 : p < 1) :
    log (1+p)-log (1-p) ≤ 2*(p+p^3/3+p^5/(5*(1-p^2))) := by
  refine sub_nonneg.mp (grow (F := fun p => 2*(p+p^3/3+p^5/(5*(1-p^2)))-(log (1+p)-log (1-p)))
    (G := fun p => 4*p^6/(5*(1-p^2)^2)) (b := p) (fun x hx => ?_) (by simp) (fun x hx => ?_)
    p ⟨hp,le_rfl⟩)
  · have x1 : x < 1 := hx.2.trans_lt h1
    have h0 : 1+x ≠ 0 := by linarith [hx.1]
    have h2 : 1-x ≠ 0 := by linarith
    have h3 : 1-x^2 ≠ 0 := by rw [show 1-x^2 = (1-x)*(1+x) by ring]; exact mul_ne_zero h2 h0
    refine (((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div (((hasDerivAt_pow 2 x).const_sub 1).const_mul 5)
        (mul_ne_zero (by norm_num) h3))).const_mul 2).sub
      ((((hasDerivAt_id' x).const_add 1).log h0).sub
        (((hasDerivAt_id' x).const_sub 1).log h2))).congr_deriv ?_
    have e : 1/(1+x)-(-1)/(1-x) = 2/(1-x^2) := by
      rw [show 1-x^2 = (1-x)*(1+x) by ring]; field_simp; ring
    rw [e]; norm_num; field_simp; ring
  · positivity

end Every.Need
