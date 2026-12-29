import Band.Need.Cap

/-! # The difference of the two products inside the square -/
noncomputable section
namespace Every.Need
open Real Finset
variable {n : ℕ} {v : Fin n → ℝ} {ρ h s t : ℝ}

lemma exp_neg_two {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2/2 := by
  refine sub_nonneg.mp (grow (F := fun d => 1-d+d^2/2-exp (-d)) (G := fun d => -1+d+exp (-d))
    (b := d) (fun x _ => ?_) (by simp) (fun x _ => by linarith [add_one_le_exp (-x)]) d ⟨hd,le_rfl⟩)
  refine ((((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
    (hasDerivAt_id' x).neg.exp).congr_deriv ?_
  norm_num

/-- Only a lower bound of the exponent is needed. -/
lemma core {Lp Lm M X Z W y : ℝ} (hu : Lp ≤ -M/2+y) (hs : Lp+Lm ≤ -M-2*X)
    (hd : Lp-Lm ≤ 2*y+2*Z) (hZ : 0 ≤ Z) (hy : 0 ≤ y) (hW : X-Z ≤ W) :
    (exp Lp-exp Lm)/2 ≤ exp (-M/2)*(sinh y*(1-X+W^2/2)+Z*cosh y) := by
  set u := -M/2+y-Lp with hu'
  have u0 : 0 ≤ u := by linarith
  have u1 : X-Z ≤ u := by linarith
  have a1 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have a2 : exp (-u) ≤ 1-(X-Z)+W^2/2 := by
    rcases le_total 0 (X-Z) with k|k
    · have h1 := exp_le_exp.mpr (neg_le_neg u1)
      have h2 := exp_neg_two k
      have h3 := pow_le_pow_left₀ k hW 2
      linarith
    · linarith [sq_nonneg W]
  have e1 : exp Lp = exp (-M/2)*(exp (-u)*exp y) := by
    rw [← exp_add,← exp_add]; congr 1; rw [hu']; ring
  have e2 : exp (-M/2)*(exp (-u)*(exp (-y)*(1-2*Z))) ≤ exp Lm := by
    have h1 := add_one_le_exp (-(2*Z))
    have h2 : exp (-M/2)*(exp (-u)*(exp (-y)*(1-2*Z))) ≤
        exp (-M/2)*(exp (-u)*(exp (-y)*exp (-(2*Z)))) := by gcongr; linarith
    refine h2.trans ?_
    rw [← exp_add,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    rw [hu']; linarith
  have s0 : 0 ≤ sinh y := sinh_nonneg_iff.mpr hy
  have e3 : (exp Lp-exp Lm)/2 ≤ exp (-M/2)*(exp (-u)*sinh y+exp (-u)*(Z*exp (-y))) := by
    rw [e1,sinh_eq]; linarith
  refine e3.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have k1 := mul_le_mul_of_nonneg_right a2 s0
  have k2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ Z*exp (-y) by positivity)
  have k3 : cosh y = sinh y+exp (-y) := by rw [cosh_eq,sinh_eq]; ring
  rw [k3]; linarith

def Pp (ρ : ℝ) (v : Fin n → ℝ) (s t : ℝ) := ∏ i, fp ρ (s*v i) (t*v i)
def Pm (ρ : ℝ) (v : Fin n → ℝ) (s t : ℝ) := ∏ i, fm ρ (s*v i) (t*v i)

lemma fp_abs (ρ s t x : ℝ) : fp ρ (s*x) (t*x) = fp ρ (s*|x|) (t*|x|) := by
  rcases abs_choice x with h|h <;> rw [h]
  unfold fp; simp only [mul_neg,cos_neg,sin_neg]; ring
lemma fm_abs (ρ s t x : ℝ) : fm ρ (s*x) (t*x) = fm ρ (s*|x|) (t*|x|) := by
  rcases abs_choice x with h|h <;> rw [h]
  unfold fm; simp only [mul_neg,cos_neg,sin_neg]; ring

lemma p4_nonneg (hr : 1.4142 ≤ ρ) (s t : ℝ) : 0 ≤ e4 ρ s t-o4 ρ s t := by
  have h : 1.9999 ≤ ρ^2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 2)
  have k : s^2*t^2 ≤ 0.50005*(ρ*s*t)^2 := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (s*t))
    linarith [sq_nonneg (s*t)]
  have e : e4 ρ s t-o4 ρ s t = ((s^2+t^2)^2-2*(s^2*t^2))/12+(ρ*s*t)^2/2-ρ*s*t*(s^2+t^2)/3 := by
    unfold e4 o4; ring
  rw [e]
  have : 0 ≤ ((s^2+t^2)-2*(ρ*s*t))^2/12+(ρ*s*t)^2/12*0.9999 := by positivity
  linarith

lemma p6_le (hr : 1.4142 ≤ ρ) (hs : 0 ≤ s) (ht : 0 ≤ t) : e6 ρ s t-o6 ρ s t ≤ (s^2+t^2)^3/45 := by
  have hst : 0 ≤ s*t := mul_nonneg hs ht
  have e : (s^2+t^2)^3/45-(e6 ρ s t-o6 ρ s t) = s*t*(s*t*(s^2+t^2)/15-ρ^2*(s*t)*(s^2+t^2)/3+
      ρ*(2*((s^2+t^2)^2-2*(s*t)^2)/15+(s*t)^2/9+ρ^2*(s*t)^2/3)) := by unfold e6 o6; ring
  have hm : 2*(s*t) ≤ s^2+t^2 := by linarith [sq_nonneg (s-t)]
  rw [← sub_nonneg,e]
  apply mul_nonneg hst
  generalize s*t = q at *
  generalize s^2+t^2 = m at *
  have hr0 : 0 ≤ ρ := by linarith
  have hr2 : 1.9999 ≤ ρ^2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 2)
  have k : q*m/15-ρ^2*q*m/3+ρ*(2*(m^2-2*q^2)/15+q^2/9+ρ^2*q^2/3) =
      ρ*(2/15*(m-5/4*(ρ*q))^2+(ρ*q)^2/8-7/45*q^2)+q*m/15 := by ring
  rw [k]
  have : 0 ≤ (ρ*q)^2/8-7/45*q^2 := by
    rw [mul_pow]; have := mul_le_mul_of_nonneg_right hr2 (sq_nonneg q); linarith [sq_nonneg q]
  have : 0 ≤ q*m := mul_nonneg hst (by linarith)
  have : 0 ≤ 2/15*(m-5/4*(ρ*q))^2+(ρ*q)^2/8-7/45*q^2 := by
    linarith [sq_nonneg (m-5/4*(ρ*q))]
  positivity

lemma q8_nonneg (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) : 0 ≤ q8 ρ := by
  have := one_sub_pos h0 h2
  have : 0 ≤ 0.0153*ρ^4/(1-0.0893*ρ^2) := div_nonneg (by positivity) (by linarith)
  unfold q8; positivity

/-- The exponent terms. -/
def xx (ρ B E s t : ℝ) := B*e4 ρ s t+E*e6 ρ s t
def zz (ρ B E h s t : ℝ) := B*o4 ρ s t+E*o6 ρ s t+q8 ρ*(ρ*s*t*(s^2+t^2)^3)*(h^2*E)
def ww (ρ B E s t : ℝ) := B*(e4 ρ s t-o4 ρ s t)+E*((s^2+t^2)^3/45)

theorem inside (hr : 1.4142 ≤ ρ) (h2 : ρ ≤ 2) (hv : ∑ i, v i^2 = 1) (hh : ∀ i, |v i| ≤ h)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s*h ≤ 1/2) (ht' : t*h ≤ 1/2) :
    (Pp ρ v s t-Pm ρ v s t)/2 ≤ exp (-(s^2+t^2)/2)*
      (sinh (ρ*s*t)*(1-xx ρ (∑ i, v i^4) (∑ i, v i^6) s t+ww ρ (∑ i, v i^4) (∑ i, v i^6) s t^2/2)+
        zz ρ (∑ i, v i^4) (∑ i, v i^6) h s t*cosh (ρ*s*t)) := by
  have hr0 : 0 ≤ ρ := by linarith
  have B0 : 0 ≤ ∑ i, v i^4 := sum_nonneg fun i _ => by positivity
  have E0 : 0 ≤ ∑ i, v i^6 := sum_nonneg fun i _ => by positivity
  have mem (i : Fin n) {u : ℝ} (hu : 0 ≤ u) (hu' : u*h ≤ 1/2) : u*|v i| ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(mul_le_mul_of_nonneg_left (hh i) hu).trans hu'⟩
  have p2 (i : Fin n) : |v i|^2 = v i^2 := sq_abs _
  have pos (i : Fin n) := factors_pos hr0 h2 (mem i hs hs') (mem i ht ht')
  have eP : Pp ρ v s t = exp (∑ i, log (fp ρ (s*|v i|) (t*|v i|))) := by
    rw [exp_sum]; exact prod_congr rfl fun i _ => by rw [exp_log (pos i).1,fp_abs]
  have eM : Pm ρ v s t = exp (∑ i, log (fm ρ (s*|v i|) (t*|v i|))) := by
    rw [exp_sum]; exact prod_congr rfl fun i _ => by rw [exp_log (pos i).2,fm_abs]
  rw [eP,eM,show -(s^2+t^2)/2 = -(s^2+t^2)/2 from rfl]
  have q0 := q8_nonneg hr0 h2
  have hp := p4_nonneg hr s t
  refine core (M := s^2+t^2) ?_ ?_ ?_ ?_ (by positivity) ?_
  · have h1 := sum_le_sum fun i (_ : i ∈ univ) => cap hr h2 (mem i hs hs') (mem i ht ht')
    refine h1.trans (le_of_eq ?_)
    have e : -(s^2+t^2)/2+ρ*s*t = (-(s^2+t^2)/2+ρ*s*t)*∑ i, v i^2 := by rw [hv,mul_one]
    rw [e,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← p2]; ring
  · have h1 := sum_le_sum fun i (_ : i ∈ univ) => sum_log hr0 h2 (mem i hs hs') (mem i ht ht')
    rw [sum_add_distrib] at h1
    refine h1.trans (le_of_eq ?_)
    have e : -(s^2+t^2)-2*xx ρ (∑ i, v i^4) (∑ i, v i^6) s t = -(s^2+t^2)*(∑ i, v i^2)-
        2*((∑ i, v i^4)*e4 ρ s t+(∑ i, v i^6)*e6 ρ s t) := by rw [hv,mul_one]; rfl
    rw [e,sum_mul,sum_mul,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← p2,show v i^4 = (|v i|^2)^2 by rw [p2]; ring,show v i^6 = (|v i|^2)^3 by rw [p2]; ring]
    unfold e4 e6; ring
  · have h1 := sum_le_sum fun i (_ : i ∈ univ) => diff_log hr0 h2 (mem i hs hs') (mem i ht ht')
    rw [sum_sub_distrib] at h1
    refine h1.trans ?_
    have e : 2*(ρ*s*t)+2*zz ρ (∑ i, v i^4) (∑ i, v i^6) h s t = 2*(ρ*s*t)*(∑ i, v i^2)+
        2*((∑ i, v i^4)*o4 ρ s t+(∑ i, v i^6)*o6 ρ s t+
        (∑ i, v i^6)*(q8 ρ*(ρ*s*t*(s^2+t^2)^3)*h^2)) := by rw [hv,mul_one]; unfold zz; ring
    rw [e,sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h8 : (|v i|^2)^4 ≤ (|v i|^2)^3*h^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ (|v i|^2)^3 by positivity)
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8
      (show 0 ≤ q8 ρ*(ρ*s*t*(s^2+t^2)^3) by positivity)
    rw [← p2,show v i^4 = (|v i|^2)^2 by rw [p2]; ring,show v i^6 = (|v i|^2)^3 by rw [p2]; ring]
    unfold o4 o6
    linarith
  · unfold zz o4 o6; positivity
  · have h6 := mul_le_mul_of_nonneg_left (p6_le hr hs ht) E0
    have : 0 ≤ q8 ρ*(ρ*s*t*(s^2+t^2)^3)*(h^2*∑ i, v i^6) := by positivity
    unfold xx zz ww; linarith

end Every.Need
