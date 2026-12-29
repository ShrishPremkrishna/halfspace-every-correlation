import Band.Need.Gauss

/-! # Integrals over the quadrant and their linear calculus

`Has F I`: F is integrable over s,t > 0 with integral I. The tilted moments
`∬ s^i t^j cosh(ρst) e^{-ρ²(s²+t²)/2}` follow a two-step recursion in i. -/
noncomputable section
namespace Every.Need
open Real MeasureTheory Set
variable {ρ : ℝ} {F G : ℝ → ℝ → ℝ} {I J : ℝ}

lemma icongr {f g : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) (e : ∀ t ∈ Ioi (0:ℝ), g t = f t) :
    IntegrableOn g (Ioi 0) := h.congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi

def half : Measure ℝ := volume.restrict (Ioi 0)
def quad : Measure (ℝ×ℝ) := half.prod half
instance : SFinite half := by unfold half; infer_instance
instance : SFinite quad := by unfold quad; infer_instance

lemma half_ae {p : ℝ → Prop} (h : ∀ t, 0 < t → p t) : ∀ᵐ t ∂half, p t :=
  (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => h t ht)

lemma quad_eq : quad = (volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0) := Measure.prod_restrict _ _

lemma quad_ae {p : ℝ×ℝ → Prop} (h : ∀ s t, 0 < s → 0 < t → p (s,t)) : ∀ᵐ z ∂quad, p z := by
  rw [quad_eq,ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
  exact .of_forall fun z hz => h z.1 z.2 hz.1 hz.2

def Has (F : ℝ → ℝ → ℝ) (I : ℝ) : Prop :=
  Integrable (fun z : ℝ×ℝ => F z.1 z.2) quad ∧ ∫ z, F z.1 z.2 ∂quad = I

lemma Has.add (h : Has F I) (k : Has G J) : Has (fun s t => F s t+G s t) (I+J) :=
  ⟨iadd h.1 k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩
lemma Has.sub (h : Has F I) (k : Has G J) : Has (fun s t => F s t-G s t) (I-J) :=
  ⟨isub h.1 k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩
lemma Has.mul (c : ℝ) (h : Has F I) : Has (fun s t => c*F s t) (c*I) :=
  ⟨h.1.const_mul c,by rw [integral_const_mul,h.2]⟩
lemma Has.zero : Has (fun _ _ => 0) 0 := ⟨integrable_zero _ _ _,by simp⟩
lemma Has.congr (h : Has F I) (k : ∀ s t, 0 < s → 0 < t → G s t = F s t) : Has G I := by
  have e := quad_ae (p := fun z => G z.1 z.2 = F z.1 z.2) k
  exact ⟨h.1.congr (e.mono fun _ h => h.symm),(integral_congr_ae e).trans h.2⟩
lemma Has.val (h : Has F I) (e : I = J) : Has F J := e ▸ h
lemma Has.mono (h : Has F I) (k : Has G J) (l : ∀ s t, 0 < s → 0 < t → F s t ≤ G s t) : I ≤ J := by
  rw [← h.2,← k.2]
  exact integral_mono_ae h.1 k.1 (quad_ae (p := fun z => F z.1 z.2 ≤ G z.1 z.2) l)
lemma Has.swap (h : Has F I) : Has (fun s t => F t s) I :=
  ⟨h.1.swap,(integral_prod_swap (μ := half) (ν := half) (fun z => F z.1 z.2)).trans h.2⟩

/-- Tonelli: first over s, then over t. -/
lemma Has.iter {g : ℝ → ℝ} (hm : Measurable fun z : ℝ×ℝ => F z.1 z.2)
    (h0 : ∀ s t, 0 < s → 0 < t → 0 ≤ F s t)
    (h1 : ∀ t, 0 < t → IntegrableOn (fun s => F s t) (Ioi 0) ∧ ∫ s in Ioi 0, F s t = g t)
    (h2 : IntegrableOn g (Ioi 0)) (h3 : ∫ t in Ioi 0, g t = I) : Has F I := by
  have k : Integrable (fun z : ℝ×ℝ => F z.1 z.2) quad := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨half_ae fun t ht => (h1 t ht).1,?_⟩
    refine Integrable.congr (f := g) h2 (half_ae fun t ht => ?_)
    rw [← (h1 t ht).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => (norm_of_nonneg (h0 s t hs ht)).symm
  refine ⟨k,?_⟩
  rw [quad,integral_prod_symm _ k,← h3]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (h1 t ht).2

lemma Has.nonneg (h : Has F I) (h0 : ∀ s t, 0 < s → 0 < t → 0 ≤ F s t) : 0 ≤ I :=
  Has.zero.mono h h0

/-! ## Inner integrals -/

/-- The inner tilted moment, for cosh when i is even and for sinh when i is odd, normalised. -/
def A (ρ t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t/ρ
  | k+2 => ((k+1)*A ρ t k+ρ*t*A ρ t (k+1))/ρ^2

lemma A_nonneg (hr : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) : ∀ k, 0 ≤ A ρ t k
  | 0 => zero_le_one
  | 1 => by unfold A; positivity
  | k+2 => by
    have := A_nonneg hr ht k
    have := A_nonneg hr ht (k+1)
    unfold A; positivity

lemma inner (hr : 0 < ρ) (t : ℝ) : ∀ k,
    (Even k → ch (ρ^2) (ρ*t) k = √(π/2)/ρ*exp (t^2/2)*A ρ t k) ∧
    (Odd k → sh (ρ^2) (ρ*t) k = √(π/2)/ρ*exp (t^2/2)*A ρ t k) := by
  have hp : 0 < ρ^2 := by positivity
  have z : ch (ρ^2) (ρ*t) 0 = √(π/2)/ρ*exp (t^2/2)*A ρ t 0 := by
    rw [ch_zero hp,sqrt_sq hr.le,A,mul_one,show (ρ*t)^2/(2*ρ^2) = t^2/2 by field_simp]
  have o := sh_one hp (ρ*t)
  rw [z] at o
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨fun _ => z,fun h => by simp at h⟩
  | one =>
    refine ⟨fun h => by simp at h,fun _ => ?_⟩
    apply mul_left_cancel₀ hp.ne'
    rw [o]; unfold A; field_simp
  | more k ih1 ih2 =>
    constructor <;> intro h <;> apply mul_left_cancel₀ hp.ne'
    · have he : Even k := by simpa [parity_simps] using h
      rw [ch_step hp,ih1.1 he,ih2.2 he.add_one]
      conv_rhs => unfold A
      field_simp
    · have he : Odd k := by simpa [parity_simps] using h
      rw [sh_step hp,ih1.2 he,ih2.1 he.add_one]
      conv_rhs => unfold A
      field_simp

/-! ## Outer integrals -/

/-- The second coordinate has the Gaussian weight with l = ρ²-1. -/
def gm (l : ℝ) (k : ℕ) := hm l k/hm l 0

lemma hm_pos {l : ℝ} (hl : 0 < l) : 0 < hm l 0 := by rw [hm_zero hl]; positivity
lemma gm_zero {l : ℝ} (hl : 0 < l) : gm l 0 = 1 := div_self (hm_pos hl).ne'
lemma gm_step {l : ℝ} (hl : 0 < l) (k : ℕ) : gm l (k+2) = (k+1)*gm l k/l := by
  have := hm_step hl k
  unfold gm; rw [eq_div_iff hl.ne',div_mul_eq_mul_div,mul_comm,this]; ring

/-- Mixed moments: E s^i t^j. -/
def mom (l ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, j => gm l j
  | 1, j => gm l (j+1)/ρ
  | i+2, j => ((i+1)*mom l ρ i j+ρ*mom l ρ (i+1) (j+1))/ρ^2

/-- The same with one factor 1/t, for odd i. -/
def moq (l ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, j => gm l j/ρ
  | i+2, j => ((i+1)*moq l ρ i j+ρ*mom l ρ (i+1) j)/ρ^2

lemma outer {l : ℝ} (hl : 0 < l) (ρ : ℝ) : ∀ i j,
    IntegrableOn (fun t => t^j*A ρ t i*exp (-(l*t^2/2))) (Ioi 0) ∧
    ∫ t in Ioi 0, t^j*A ρ t i*exp (-(l*t^2/2)) = hm l 0*mom l ρ i j := by
  have b (j : ℕ) : ∫ t in Ioi (0:ℝ), t^j*exp (-(l*t^2/2)) = hm l 0*gm l j := by
    unfold gm; rw [mul_div_cancel₀ _ (hm_pos hl).ne']; rfl
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro j; simp only [A,mul_one]; exact ⟨pow_int hl j,by rw [b,mom]⟩
  | one =>
    intro j
    have e (t : ℝ) : t^j*A ρ t 1*exp (-(l*t^2/2)) = 1/ρ*(t^(j+1)*exp (-(l*t^2/2))) := by
      unfold A; ring
    simp only [e]
    refine ⟨(pow_int hl _).const_mul _,?_⟩
    rw [integral_const_mul,b,mom]; ring
  | more k ih1 ih2 =>
    intro j
    have e (t : ℝ) : t^j*A ρ t (k+2)*exp (-(l*t^2/2)) =
        (k+1)/ρ^2*(t^j*A ρ t k*exp (-(l*t^2/2)))+
        ρ/ρ^2*(t^(j+1)*A ρ t (k+1)*exp (-(l*t^2/2))) := by
      conv_lhs => unfold A
      ring
    simp only [e]
    have i1 := (ih1 j).1.const_mul ((k+1)/ρ^2)
    have i2 := (ih2 (j+1)).1.const_mul (ρ/ρ^2)
    refine ⟨iadd i1 i2,?_⟩
    rw [integral_add i1 i2,integral_const_mul,integral_const_mul,(ih1 j).2,(ih2 (j+1)).2,mom]; ring

lemma outer_q {l : ℝ} (hl : 0 < l) (ρ : ℝ) : ∀ i j, Odd i →
    IntegrableOn (fun t => t^j/t*A ρ t i*exp (-(l*t^2/2))) (Ioi 0) ∧
    ∫ t in Ioi 0, t^j/t*A ρ t i*exp (-(l*t^2/2)) = hm l 0*moq l ρ i j := by
  have b (j : ℕ) : ∫ t in Ioi (0:ℝ), t^j*exp (-(l*t^2/2)) = hm l 0*gm l j := by
    unfold gm; rw [mul_div_cancel₀ _ (hm_pos hl).ne']; rfl
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro j h; simp at h
  | one =>
    intro j _
    have e (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : t^j/t*A ρ t 1*exp (-(l*t^2/2)) =
        1/ρ*(t^j*exp (-(l*t^2/2))) := by
      have : t ≠ 0 := (mem_Ioi.mp ht).ne'
      unfold A; field_simp
    refine ⟨icongr ((pow_int hl j).const_mul (1/ρ)) e,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul,b,moq]; ring
  | more k ih1 ih2 =>
    intro j h
    have hk : Odd k := by simpa [parity_simps] using h
    have e (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : t^j/t*A ρ t (k+2)*exp (-(l*t^2/2)) =
        (k+1)/ρ^2*(t^j/t*A ρ t k*exp (-(l*t^2/2)))+
        ρ/ρ^2*(t^j*A ρ t (k+1)*exp (-(l*t^2/2))) := by
      have : t ≠ 0 := (mem_Ioi.mp ht).ne'
      conv_lhs => unfold A
      field_simp
    have i1 := (ih1 j hk).1.const_mul ((k+1)/ρ^2)
    have i2 := (outer hl ρ (k+1) j).1.const_mul (ρ/ρ^2)
    refine ⟨icongr (iadd i1 i2) e,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e,integral_add i1 i2,integral_const_mul,
      integral_const_mul,(ih1 j hk).2,(outer hl ρ (k+1) j).2,moq]; ring

/-! ## The blocks -/

def wt (ρ s t : ℝ) := exp (-(ρ^2*(s^2+t^2)/2))
/-- The common factor of all tilted moments. -/
def c1 (ρ : ℝ) := √(π/2)/ρ*hm (ρ^2-1) 0

lemma wt_split (ρ s t : ℝ) : wt ρ s t = exp (-(ρ^2*s^2/2))*exp (-(ρ^2*t^2/2)) := by
  rw [wt,← exp_add]; congr 1; ring
lemma wt_join (ρ t : ℝ) : exp (t^2/2)*exp (-(ρ^2*t^2/2)) = exp (-((ρ^2-1)*t^2/2)) := by
  rw [← exp_add]; congr 1; ring
lemma wt_pos (ρ s t : ℝ) : 0 < wt ρ s t := exp_pos _

lemma cosh_block (hr : 1 < ρ) {i : ℕ} (hi : Even i) (j : ℕ) :
    Has (fun s t => s^i*t^j*cosh (ρ*s*t)*wt ρ s t) (c1 ρ*mom (ρ^2-1) ρ i j) := by
  have hr0 : 0 < ρ := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  have hp : 0 < ρ^2 := by positivity
  have o := outer hl ρ i j
  refine Has.iter (g := fun t => √(π/2)/ρ*(t^j*A ρ t i*exp (-((ρ^2-1)*t^2/2))))
    (by unfold wt; fun_prop) (fun s t hs ht => by have := wt_pos ρ s t; have := cosh_pos (ρ*s*t); positivity)
    (fun t _ => ?_) (o.1.const_mul _) (by rw [integral_const_mul,o.2]; unfold c1; ring)
  have e (s : ℝ) : s^i*t^j*cosh (ρ*s*t)*wt ρ s t =
      t^j*exp (-(ρ^2*t^2/2))*(s^i*cosh (ρ*t*s)*exp (-(ρ^2*s^2/2))) := by
    rw [wt_split,show ρ*s*t = ρ*t*s by ring]; ring
  simp only [e]
  refine ⟨(ch_int hp _ _).const_mul _,?_⟩
  have h := (inner hr0 t i).1 hi
  unfold ch at h
  rw [integral_const_mul,h,← wt_join]; ring

lemma sinh_block (hr : 1 < ρ) {i : ℕ} (hi : Odd i) (j : ℕ) :
    Has (fun s t => s^i*t^j*sinh (ρ*s*t)*wt ρ s t) (c1 ρ*mom (ρ^2-1) ρ i j) := by
  have hr0 : 0 < ρ := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  have hp : 0 < ρ^2 := by positivity
  have o := outer hl ρ i j
  refine Has.iter (g := fun t => √(π/2)/ρ*(t^j*A ρ t i*exp (-((ρ^2-1)*t^2/2))))
    (by unfold wt; fun_prop) (fun s t hs ht => by
      have := wt_pos ρ s t; have := sinh_nonneg_iff.mpr (show 0 ≤ ρ*s*t by positivity); positivity)
    (fun t _ => ?_) (o.1.const_mul _) (by rw [integral_const_mul,o.2]; unfold c1; ring)
  have e (s : ℝ) : s^i*t^j*sinh (ρ*s*t)*wt ρ s t =
      t^j*exp (-(ρ^2*t^2/2))*(s^i*sinh (ρ*t*s)*exp (-(ρ^2*s^2/2))) := by
    rw [wt_split,show ρ*s*t = ρ*t*s by ring]; ring
  simp only [e]
  refine ⟨(sh_int hp _ _).const_mul _,?_⟩
  have h := (inner hr0 t i).2 hi
  unfold sh at h
  rw [integral_const_mul,h,← wt_join]; ring

/-- s^(i+1) t^j sinh(ρst)/(st) for odd i. -/
lemma quot_block (hr : 1 < ρ) {i : ℕ} (hi : Odd i) (j : ℕ) :
    Has (fun s t => s^(i+1)*t^j*(sinh (ρ*s*t)/(s*t))*wt ρ s t) (c1 ρ*moq (ρ^2-1) ρ i j) := by
  have hr0 : 0 < ρ := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  have hp : 0 < ρ^2 := by positivity
  have o := outer_q hl ρ i j hi
  refine Has.iter (g := fun t => √(π/2)/ρ*(t^j/t*A ρ t i*exp (-((ρ^2-1)*t^2/2))))
    (by unfold wt; fun_prop) (fun s t hs ht => by
      have := wt_pos ρ s t; have := sinh_nonneg_iff.mpr (show 0 ≤ ρ*s*t by positivity); positivity)
    (fun t ht => ?_) (o.1.const_mul _) (by rw [integral_const_mul,o.2]; unfold c1; ring)
  have e (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : s^(i+1)*t^j*(sinh (ρ*s*t)/(s*t))*wt ρ s t =
      t^j/t*exp (-(ρ^2*t^2/2))*(s^i*sinh (ρ*t*s)*exp (-(ρ^2*s^2/2))) := by
    have : s ≠ 0 := (mem_Ioi.mp hs).ne'
    rw [wt_split,show ρ*s*t = ρ*t*s by ring,pow_succ]; field_simp
  refine ⟨icongr ((sh_int hp _ _).const_mul _) e,?_⟩
  have h := (inner hr0 t i).2 hi
  unfold sh at h
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul,h,← wt_join]; ring

/-- Without tilt. -/
lemma plain_block (hr : 0 < ρ) (i j : ℕ) :
    Has (fun s t => s^i*t^j*wt ρ s t) (hm (ρ^2) i*hm (ρ^2) j) := by
  have hp : 0 < ρ^2 := by positivity
  refine Has.iter (g := fun t => hm (ρ^2) i*(t^j*exp (-(ρ^2*t^2/2))))
    (by unfold wt; fun_prop) (fun s t hs ht => by have := wt_pos ρ s t; positivity)
    (fun t _ => ?_) ((pow_int hp j).const_mul _) (by rw [integral_const_mul]; rfl)
  have e (s : ℝ) : s^i*t^j*wt ρ s t = t^j*exp (-(ρ^2*t^2/2))*(s^i*exp (-(ρ^2*s^2/2))) := by
    rw [wt_split]; ring
  simp only [e]
  refine ⟨(pow_int hp _).const_mul _,?_⟩
  rw [integral_const_mul]; unfold hm; ring

end Every.Need
