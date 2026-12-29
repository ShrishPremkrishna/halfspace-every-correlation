import Band.Need.Quad

/-! # The quadrant integral in the variables `a = t/s ∈ (0,1)`, `Y = s²` -/
noncomputable section
namespace Band
open Real MeasureTheory Set Every.Need

/-- `t = a s`, then Fubini. -/
lemma slope {H : ℝ × ℝ → ℝ} (h : Integrable H quad) :
    IntegrableOn (fun a => ∫ s in Ioi (0:ℝ), s*H (s,a*s)) (Ioi 0) ∧
    ∫ z, H z ∂quad = ∫ a in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), s*H (s,a*s) := by
  -- the map (s,a) ↦ (s, a s) on the quadrant
  have hd (p : ℝ × ℝ) (_ : p ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) : HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1,p.2*p.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) p := by
    refine (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.mul hasFDerivAt_fst).congr_fderiv ?_)).hasFDerivWithinAt
    ext <;> simp
  have inj : InjOn (fun p : ℝ × ℝ => (p.1,p.2*p.1)) (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
    rintro ⟨x,y⟩ hx ⟨x',y'⟩ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,e2⟩ := e
    rw [mul_right_cancel₀ (ne_of_gt hx.1) e2]
  have im : (fun p : ℝ × ℝ => (p.1,p.2*p.1)) '' (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) = Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by
    ext ⟨x,y⟩
    simp only [mem_image,mem_prod,mem_Ioi,Prod.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,rfl,rfl⟩; exact ⟨ha,mul_pos hb ha⟩
    · rintro ⟨hx,hy⟩; exact ⟨x,y/x,⟨hx,div_pos hy hx⟩,rfl,div_mul_cancel₀ _ hx.ne'⟩
  have det (p : ℝ × ℝ) : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = p.1 := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have ms : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have h' : IntegrableOn H (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) (volume.prod volume) := by
    rw [quad_eq] at h; exact h
  have i1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume) (F := ℝ) ms hd inj H)
  have i2 := (integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) (F := ℝ) ms hd inj H)
  rw [im] at i1 i2
  simp only [det,smul_eq_mul] at i1 i2
  have e : ∀ᵐ p ∂(quad : Measure (ℝ × ℝ)), |p.1| * H (p.1,p.2*p.1) = p.1*H (p.1,p.2*p.1) :=
    quad_ae fun s t hs _ => by rw [abs_of_pos hs]
  have j1 : Integrable (fun p : ℝ × ℝ => p.1*H (p.1,p.2*p.1)) quad := by
    have := i1.mp h'
    refine Integrable.congr ?_ e
    rw [quad_eq]; exact this
  have j2 : ∫ z, H z ∂quad = ∫ p, p.1*H (p.1,p.2*p.1) ∂quad := by
    rw [← integral_congr_ae e]
    rw [quad_eq]; exact i2
  exact ⟨j1.integral_prod_right,by rw [j2]; exact integral_prod_symm _ j1⟩

/-- The sectors `t < s` and `s < t` contribute the same. -/
theorem sector {H : ℝ × ℝ → ℝ} (h : Integrable H quad) (hs : ∀ s t, H (s,t) = H (t,s)) :
    IntegrableOn (fun a => ∫ s in Ioi (0:ℝ), s*H (s,a*s)) (Ioc 0 1) ∧
    ∫ z, H z ∂quad = 2*∫ a in Ioc (0:ℝ) 1, ∫ s in Ioi (0:ℝ), s*H (s,a*s) := by
  have ml : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
  have mlt : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have k (p : ℝ → ℝ → Prop) (S : Set ℝ) (hS : MeasurableSet S) (hS' : S ⊆ Ioi 0) (mp : MeasurableSet {z : ℝ × ℝ | p z.2 z.1})
      (hp : ∀ a s, 0 < a → 0 < s → (p (a*s) s ↔ a ∈ S)) :
      IntegrableOn (fun a => ∫ s in Ioi (0:ℝ), s*H (s,a*s)) S ∧
      ∫ z, {z : ℝ × ℝ | p z.2 z.1}.indicator H z ∂quad = ∫ a in S, ∫ s in Ioi (0:ℝ), s*H (s,a*s) := by
    obtain ⟨-,e⟩ := slope (h.indicator mp)
    refine ⟨(slope h).1.mono_set hS',?_⟩
    rw [e,show ∫ a in S, _ = ∫ a in Ioi 0 ∩ S, ∫ s in Ioi (0:ℝ), s*H (s,a*s) by rw [inter_eq_right.mpr hS'],
      ← setIntegral_indicator hS]
    refine setIntegral_congr_fun measurableSet_Ioi fun a a0 => ?_
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      show s*_ = s*_
      rw [indicator_of_mem (show (s,a*s) ∈ {z : ℝ × ℝ | p z.2 z.1} from (hp a s a0 hs).mpr ha)]
    · rw [indicator_of_notMem ha]
      refine (setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioi fun s hs => ?_).trans (by simp)
      show s*_ = (0:ℝ)
      rw [indicator_of_notMem (show (s,a*s) ∉ {z : ℝ × ℝ | p z.2 z.1} from fun h => ha ((hp a s a0 hs).mp h)),mul_zero]
  obtain ⟨n1,k1⟩ := k (fun t s => t ≤ s) (Ioc 0 1) measurableSet_Ioc (fun _ h => h.1) ml
    fun a s a0 hs => ⟨fun h => ⟨a0,by nlinarith⟩,fun h => by nlinarith [h.2]⟩
  obtain ⟨-,k2⟩ := k (fun t s => t < s) (Ioo 0 1) measurableSet_Ioo (fun _ h => h.1) mlt
    fun a s a0 hs => ⟨fun h => ⟨a0,by nlinarith⟩,fun h => by nlinarith [h.2]⟩
  refine ⟨n1,?_⟩
  have e0 : ∫ z, H z ∂quad = ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator H z ∂quad+
      ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator H z ∂quad := by
    rw [← integral_add (h.indicator ml) (h.indicator ml.compl)]
    exact integral_congr_ae (.of_forall fun z => (indicator_self_add_compl_apply _ _ _).symm)
  have e1 : ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator H z ∂quad = ∫ z, {z : ℝ × ℝ | z.2 < z.1}.indicator H z ∂quad := by
    rw [quad,← integral_prod_swap (μ := half) (ν := half) (fun z => {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator H z)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    obtain ⟨s,t⟩ := z
    simp only [indicator,mem_compl_iff,mem_ofPred_eq,Prod.swap_prod_mk,not_le,hs s t]
  rw [e0,e1,k1,k2,integral_Ioc_eq_integral_Ioo]; ring
end Band
