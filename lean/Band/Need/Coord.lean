import Band.Need.Point

/-! # One coordinate: the logarithms of the two factors against polynomials in (a,b) -/
noncomputable section
namespace Every.Need
open Real Set

def e4 (ρ s t : ℝ) := (s^4+t^4)/12+ρ^2*(s^2*t^2)/2
def o4 (ρ s t : ℝ) := ρ*s*t*(s^2+t^2)/3
def e6 (ρ s t : ℝ) := (s^6+t^6)/45+ρ^2*(s^2*t^2)*(s^2+t^2)/3
def o6 (ρ s t : ℝ) := ρ*s*t*(2*(s^4+t^4)/15+s^2*t^2/9+ρ^2*(s^2*t^2)/3)
def q8 (ρ : ℝ) := 0.0625+0.118*ρ^2+0.0153*ρ^4/(1-0.0893*ρ^2)

variable {a b ρ : ℝ}

/-- tan a tan b over ab, from above. -/
def tq (a b : ℝ) := 1+(a^2+b^2)/3+(2*(a^4+b^4)/15+a^2*b^2/9)+
  ((a^6+b^6)/16+0.06*(a^2*b^2)*(a^2+b^2))

lemma sq_half (h : a ∈ Icc (0:ℝ) (1/2)) : a^2 ≤ 1/4 := by nlinarith [h.1,h.2]

lemma tt_up (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    tan a*tan b ≤ a*b*tq a b := by
  have h1 := mul_le_mul (tan_up ha) (tan_up hb)
    (tan_nonneg_of_nonneg_of_le_pi_div_two hb.1 (by linarith [hb.2,pi_gt_three]))
    (by have := ha.1; unfold tanP; positivity)
  refine h1.trans ?_
  have e : tanP a*tanP b = a*b*((1+a^2/3+2*(a^2)^2/15+(a^2)^3/16)*
    (1+b^2/3+2*(b^2)^2/15+(b^2)^3/16)) := by unfold tanP; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha.1 hb.1)
  unfold tq
  have ha' := sq_half ha
  have hb' := sq_half hb
  rw [show a^4 = (a^2)^2 by ring,show b^4 = (b^2)^2 by ring,show a^6 = (a^2)^3 by ring,
    show b^6 = (b^2)^3 by ring]
  have a0 := sq_nonneg a
  have b0 := sq_nonneg b
  generalize a^2 = x at *
  generalize b^2 = y at *
  have key : (x^2+y^2)/48+4*(x*y)/225+x*y*(x+y)/120+x^2*y^2/256 ≤ (0.06-2/45)*(x+y) := by
    have h2 : x*y ≤ (x+y)/8 := by nlinarith
    have h3 : x^2 ≤ x/4 := by nlinarith
    have h4 : y^2 ≤ y/4 := by nlinarith
    have h5 : 0 ≤ x*y := by positivity
    have h6 : x*y*(x+y) ≤ (x+y)/16 := by nlinarith
    have h7 : x^2*y^2 ≤ (x+y)/128 := by nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ x*y by positivity)
  linarith

lemma tt_low (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    a*b*(1+(a^2+b^2)/3) ≤ tan a*tan b := by
  have h0a := ha.1
  have h0b := hb.1
  refine le_trans ?_ (mul_le_mul (tan_low ha) (tan_low hb) (by positivity)
    (le_trans (by positivity) (tan_low ha)))
  have : 0 ≤ a*b*(a^2*b^2)/9 := by positivity
  linarith

lemma tq_bounds (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    1 ≤ tq a b ∧ tq a b ≤ 1+0.39*(a^2+b^2) ∧
    tq a b ≤ 1+(a^2+b^2)/3+0.15*(a^2+b^2)^2 ∧ a^2*b^2 ≤ (a^2+b^2)^2/4 ∧ a^2+b^2 ≤ 1/2 := by
  have ha' := sq_half ha
  have hb' := sq_half hb
  unfold tq
  rw [show a^4 = (a^2)^2 by ring,show b^4 = (b^2)^2 by ring,show a^6 = (a^2)^3 by ring,
    show b^6 = (b^2)^3 by ring]
  have a0 := sq_nonneg a
  have b0 := sq_nonneg b
  generalize a^2 = x at *
  generalize b^2 = y at *
  have p := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have h3 : x^3 ≤ x^2/4 := by nlinarith [sq_nonneg x]
  have h4 : y^3 ≤ y^2/4 := by nlinarith [sq_nonneg y]
  have h5 : 0 ≤ x*y := by positivity
  have h6 : x*y*(x+y) ≤ x*y/2 := by nlinarith
  refine ⟨?_,?_,?_,by nlinarith [sq_nonneg (x-y)],by linarith⟩
  · have : 0 ≤ x*y*(x+y) := by positivity
    have : 0 ≤ x^3 := by positivity
    have : 0 ≤ y^3 := by positivity
    nlinarith [sq_nonneg x,sq_nonneg y]
  · nlinarith [mul_nonneg a0 (sub_nonneg.mpr ha'),mul_nonneg b0 (sub_nonneg.mpr hb')]
  · nlinarith

/-- The two factors. -/
def fp (ρ a b : ℝ) := cos a*cos b+ρ*(sin a*sin b)
def fm (ρ a b : ℝ) := cos a*cos b-ρ*(sin a*sin b)

lemma factor_eq (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    fp ρ a b = cos a*cos b*(1+ρ*(tan a*tan b)) ∧ fm ρ a b = cos a*cos b*(1-ρ*(tan a*tan b)) := by
  have h1 := (cos_half ha).ne'
  have h2 := (cos_half hb).ne'
  unfold fp fm
  rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos]
  constructor <;> field_simp

lemma p_bounds (hr : 0 ≤ ρ) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ ρ*(tan a*tan b) ∧ ρ*(tan a*tan b) ≤ ρ*(a*b)*tq a b ∧
    (ρ*(a*b)*tq a b)^2 ≤ 0.0893*ρ^2 ∧ 0 ≤ ρ*(a*b)*tq a b := by
  have h0a := ha.1
  have h0b := hb.1
  obtain ⟨t1,t2,-,-,hm⟩ := tq_bounds ha hb
  have ta := tan_nonneg_of_nonneg_of_le_pi_div_two ha.1 (by linarith [ha.2,pi_gt_three])
  have tb := tan_nonneg_of_nonneg_of_le_pi_div_two hb.1 (by linarith [hb.2,pi_gt_three])
  refine ⟨by positivity,?_,?_,by positivity⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (tt_up ha hb) hr
  · have h1 : a*b*tq a b ≤ 1/4*1.195 := by
      apply mul_le_mul _ (by linarith) (by linarith) (by norm_num)
      nlinarith [ha.2,hb.2]
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ρ)
    nlinarith

lemma one_sub_pos (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) : 0.6 ≤ 1-0.0893*ρ^2 := by nlinarith

lemma factors_pos (hr : 0 ≤ ρ) (h2 : ρ ≤ 2) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    0 < fp ρ a b ∧ 0 < fm ρ a b := by
  obtain ⟨p0,p1,p2,p3⟩ := p_bounds hr ha hb
  obtain ⟨e1,e2⟩ := factor_eq (ρ := ρ) ha hb
  have h1 := cos_half ha
  have h3 := cos_half hb
  have := one_sub_pos hr h2
  have : ρ*(a*b)*tq a b < 1 := by nlinarith
  rw [e1,e2]
  exact ⟨by positivity,mul_pos (by positivity) (by linarith)⟩

/-- The sum of the logarithms from above. -/
lemma sum_log (hr : 0 ≤ ρ) (h2 : ρ ≤ 2) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    log (fp ρ a b)+log (fm ρ a b) ≤ -(a^2+b^2)-2*(e4 ρ a b+e6 ρ a b) := by
  obtain ⟨p0,p1,p2,p3⟩ := p_bounds hr ha hb
  obtain ⟨e1,e2⟩ := factor_eq (ρ := ρ) ha hb
  have h1 := cos_half ha
  have h3 := cos_half hb
  have := one_sub_pos hr h2
  have hp : ρ*(tan a*tan b) < 1 := by nlinarith
  set p := ρ*(tan a*tan b) with hpd
  have k1 : ρ*(a*b*(1+(a^2+b^2)/3)) ≤ p := mul_le_mul_of_nonneg_left (tt_low ha hb) hr
  have h0a := ha.1
  have h0b := hb.1
  have k2 := pow_le_pow_left₀ (by positivity) k1 2
  have l1 := log_le_sub_one_of_pos (show 0 < (1+p)*(1-p) from mul_pos (by linarith) (by linarith))
  rw [log_mul (by linarith) (by linarith)] at l1
  have hc := (mul_pos h1 h3).ne'
  rw [e1,e2,log_mul hc (show 1+p ≠ 0 by linarith),log_mul hc (show 1-p ≠ 0 by linarith),
    log_mul h1.ne' h3.ne']
  have c1 := logcos_up ha
  have c2 := logcos_up hb
  unfold e4 e6
  have : 0 ≤ ρ^2*(a^2*b^2)*((a^2+b^2)^2/9) := by positivity
  linarith

lemma cube_tq (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    tq a b^3 ≤ 1+1.414*(a^2+b^2) ∧ tq a b^5 ≤ 2.44 := by
  obtain ⟨t1,t2,-,-,hm⟩ := tq_bounds ha hb
  have m0 : 0 ≤ a^2+b^2 := by positivity
  generalize a^2+b^2 = m at *
  constructor
  · refine (pow_le_pow_left₀ (by linarith) t2 3).trans ?_
    nlinarith [mul_nonneg m0 (sub_nonneg.mpr hm),mul_nonneg (mul_nonneg m0 m0) (sub_nonneg.mpr hm)]
  · exact (pow_le_pow_left₀ (by linarith) (show tq a b ≤ 1.195 by linarith) 5).trans (by norm_num)

/-- The difference of the logarithms from above. -/
lemma diff_log (hr : 0 ≤ ρ) (h2 : ρ ≤ 2) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    log (fp ρ a b)-log (fm ρ a b) ≤
      2*(ρ*a*b+(o4 ρ a b+o6 ρ a b+q8 ρ*(ρ*a*b*(a^2+b^2)^3))) := by
  obtain ⟨p0,p1,p2,p3⟩ := p_bounds hr ha hb
  obtain ⟨e1,e2⟩ := factor_eq (ρ := ρ) ha hb
  have h1 := cos_half ha
  have h3 := cos_half hb
  have hs := one_sub_pos hr h2
  obtain ⟨t1,-,-,tm,hm⟩ := tq_bounds ha hb
  obtain ⟨c3,c5⟩ := cube_tq ha hb
  have hp : ρ*(tan a*tan b) < 1 := by nlinarith
  have hc := (mul_pos h1 h3).ne'
  rw [e1,e2,log_mul hc (show 1+ρ*(tan a*tan b) ≠ 0 by linarith),
    log_mul hc (show 1-ρ*(tan a*tan b) ≠ 0 by linarith)]
  have l := artanh_up p0 hp
  set p := ρ*(tan a*tan b) with hpd
  set y := ρ*(a*b) with hy
  have y0 : 0 ≤ y := by have := ha.1; have := hb.1; positivity
  set P := y*tq a b with hP
  have m0 : 0 ≤ a^2+b^2 := by positivity
  have pP := pow_le_pow_left₀ p0 p1 2
  have k5 : p^5/(5*(1-p^2)) ≤ P^5/(5*(1-0.0893*ρ^2)) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ p0 p1 5) (by linarith) (by linarith)
  have k3 : p^3 ≤ P^3 := pow_le_pow_left₀ p0 p1 3
  have y2 : y^2 = ρ^2*(a^2*b^2) := by rw [hy]; ring
  have g3 : P^3 ≤ y*(y^2+1.414/4*ρ^2*(a^2+b^2)^3) := by
    have h := mul_le_mul_of_nonneg_left c3 (show 0 ≤ y^3 by positivity)
    have h' : y^2*(a^2+b^2) ≤ ρ^2*((a^2+b^2)^2/4)*(a^2+b^2) := by
      rw [y2]; gcongr
    have h4 := mul_le_mul_of_nonneg_left h' y0
    rw [hP,mul_pow]; linarith
  have g5 : P^5 ≤ y*(0.07625*ρ^4*(a^2+b^2)^3) := by
    have h := mul_le_mul_of_nonneg_left c5 (show 0 ≤ y^5 by positivity)
    have h6 : (a^2*b^2)^2 ≤ (a^2+b^2)^3/32 := by
      refine (pow_le_pow_left₀ (by positivity) tm 2).trans ?_
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (a^2+b^2)^3 by positivity)
      linarith
    have h7 : y^4 ≤ ρ^4*((a^2+b^2)^3/32) := by
      rw [show y^4 = ρ^4*(a^2*b^2)^2 by rw [hy]; ring]; gcongr
    have h8 := mul_le_mul_of_nonneg_left h7 y0
    rw [hP,mul_pow]; linarith
  have g5' : P^5/(5*(1-0.0893*ρ^2)) ≤ y*(0.0153*ρ^4/(1-0.0893*ρ^2)*(a^2+b^2)^3) := by
    rw [div_le_iff₀ (by linarith)]
    have e : y*(0.0153*ρ^4/(1-0.0893*ρ^2)*(a^2+b^2)^3)*(5*(1-0.0893*ρ^2)) =
        y*(0.0765*ρ^4*(a^2+b^2)^3) := by
      have hn : 1-0.0893*ρ^2 ≠ 0 := by linarith
      generalize 1-0.0893*ρ^2 = d at *
      field_simp; ring
    rw [e]
    refine g5.trans ?_
    gcongr; norm_num
  have tail : (a^6+b^6)/16+0.06*(a^2*b^2)*(a^2+b^2) ≤ 0.0625*(a^2+b^2)^3 := by
    have : 0 ≤ a^2*b^2*(a^2+b^2) := by positivity
    nlinarith
  have g1 : P ≤ y*(1+(a^2+b^2)/3+(2*(a^4+b^4)/15+a^2*b^2/9)+0.0625*(a^2+b^2)^3) := by
    rw [hP]; apply mul_le_mul_of_nonneg_left _ y0; unfold tq; linarith
  have g0 : 0 ≤ y*(ρ^2*(a^2+b^2)^3) := by positivity
  have fin : ρ*a*b+(o4 ρ a b+o6 ρ a b+q8 ρ*(ρ*a*b*(a^2+b^2)^3)) =
      y*(1+(a^2+b^2)/3+(2*(a^4+b^4)/15+a^2*b^2/9)+0.0625*(a^2+b^2)^3)+
      y*(y^2+0.354*ρ^2*(a^2+b^2)^3)/3+y*(0.0153*ρ^4/(1-0.0893*ρ^2)*(a^2+b^2)^3) := by
    rw [y2]; unfold o4 o6 q8; rw [hy]; ring
  rw [fin]
  linarith

end Every.Need
