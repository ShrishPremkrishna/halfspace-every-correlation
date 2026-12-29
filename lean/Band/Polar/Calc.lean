import Band.Polar.Radial

/-! # Linear calculus for integrals over the half line -/
noncomputable section
namespace Band
open Real MeasureTheory Set
variable {f g : ℝ → ℝ} {I J c T : ℝ}

def HasI (f : ℝ → ℝ) (I : ℝ) : Prop := IntegrableOn f (Ioi 0) ∧ ∫ X in Ioi (0:ℝ), f X = I

lemma HasI.add (h : HasI f I) (k : HasI g J) : HasI (fun X => f X+g X) (I+J) :=
  ⟨Integrable.add h.1 k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩
lemma HasI.sub (h : HasI f I) (k : HasI g J) : HasI (fun X => f X-g X) (I-J) :=
  ⟨Integrable.sub h.1 k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩
lemma HasI.mul (c : ℝ) (h : HasI f I) : HasI (fun X => c*f X) (c*I) :=
  ⟨Integrable.const_mul h.1 c,by rw [integral_const_mul,h.2]⟩

/-- A function that need not be integrable, below an integrable one. -/
lemma HasI.above (k : HasI g J) (h : ∀ X, 0 < X → f X ≤ g X) (h0 : 0 ≤ J) : ∫ X in Ioi (0:ℝ), f X ≤ J := by
  by_cases hf : IntegrableOn f (Ioi 0)
  · rw [← k.2]; exact setIntegral_mono_on hf k.1 measurableSet_Ioi h
  · rw [integral_undef hf]; exact h0

def mo (c : ℝ) (k : ℕ) (X : ℝ) := X^k*exp (-(c*X))
lemma has_mo (hc : 0 < c) (k : ℕ) : HasI (mo c k) (k.factorial/c^(k+1)) := moment hc k

/-- Powers on `(0,T]`. -/
def lo (T : ℝ) (k : ℕ) : ℝ → ℝ := (Ioc 0 T).indicator fun X => X^k
lemma has_lo (hT : 0 ≤ T) (k : ℕ) : HasI (lo T k) (T^(k+1)/(k+1)) := by
  have i : IntegrableOn (fun X : ℝ => X^k) (Ioc 0 T) := (continuous_pow k).integrableOn_Ioc
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).mpr i).integrableOn,?_⟩
  unfold lo
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun x (hx : x ∈ Ioc 0 T) => hx.1),
    ← intervalIntegral.integral_of_le hT,integral_pow]; simp

/-- The tail beyond `T`. -/
def hi (T c : ℝ) (k : ℕ) : ℝ → ℝ := (Ioi T).indicator (mo c k)
lemma has_hi (hc : 0 < c) (hT : 0 ≤ T) : HasI (hi T c 0) (exp (-(c*T))/c) ∧
    HasI (hi T c 1) (exp (-(c*T))*(T/c+1/c^2)) ∧ HasI (hi T c 2) (exp (-(c*T))*(T^2/c+2*T/c^2+2/c^3)) := by
  have m (k : ℕ) (J : ℝ) (e : ∫ X in Ioi (0:ℝ), mo c k (X+T) = J) : HasI (hi T c k) J := by
    refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr
      ((has_mo hc k).1.mono_set (Ioi_subset_Ioi hT))).integrableOn,?_⟩
    unfold hi
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hT),← e,
      ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,← integral_add_right_eq_self _ T]
    congr 1; ext X; simp [indicator]
  have x (X : ℝ) : exp (-(c*(X+T))) = exp (-(c*T))*exp (-(c*X)) := by rw [← exp_add]; congr 1; ring
  have m0 := has_mo hc 0
  have m1 := has_mo hc 1
  have m2 := has_mo hc 2
  refine ⟨m 0 _ ?_,m 1 _ ?_,m 2 _ ?_⟩
  · have := (m0.mul (exp (-(c*T)))).2
    refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) (this.trans ?_)
    · simp only [mo]; rw [x]; ring
    · simp; ring
  · have := ((m1.add (m0.mul T)).mul (exp (-(c*T)))).2
    refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) (this.trans ?_)
    · simp only [mo]; rw [x]; ring
    · simp; ring
  · have := (((m2.add (m1.mul (2*T))).add (m0.mul (T^2))).mul (exp (-(c*T)))).2
    refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) (this.trans ?_)
    · simp only [mo]; rw [x]; ring
    · simp; ring
end Band
