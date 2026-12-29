import Band.Need.Table
import Band.Need.Zero
import Band.Polar.Defs
import Band.Polar.Change
import Band.Polar.Inner
import Band.Polar.Products

/-! # From the radial bound at each slope `a = t/s` to the inverse bound

`Good r q B D d e` says that the radial bound at `r, q` is at most `e`, for some admissible choice in the minima. -/
noncomputable section
namespace Band
open Real MeasureTheory Set Every.Need

def Good (r q B D d e : ℝ) : Prop := ∃ cA cB τ dA dB : ℝ, 0 ≤ cA ∧ 0 ≤ cB ∧ 0 ≤ τ ∧ 0 ≤ dA ∧ 0 ≤ dB ∧
  (∀ X, 0 < X → 1-exp (-(2*(r*q)*X)) ≤ cA+cB*X) ∧ (∀ X, 0 < X → 1-exp (-(2*(r*q)*X)) ≤ dA+dB*X) ∧
  (∀ X, 1.4/(B*(1+r*q)) < X → min (2*(r*q)*X) 2 ≤ τ*X) ∧
  val (r*q) (r^2) (Pq r q) (Vq r q+d*(1-r*q)^3) (Hq r q) B D cA cB τ dA dB (1-r^2-(r-r^2)*q) (1.4/(B*(1+r*q))) ≤ e

/-- The integrand less its reference. -/
def diff {n : ℕ} (r B : ℝ) (v : Fin n → ℝ) (s t : ℝ) :=
  exp (-((1-r^2)/r^2*(s^2+t^2)/2))*((Pp (1/r) v s t-Pm (1/r) v s t)/2/(s*t))-
  (sinh (1/r*s*t)/(s*t)*wt (1/r) s t+B*((o4 (1/r) s t*(cosh (1/r*s*t)/(s*t))-e4 (1/r) s t*(sinh (1/r*s*t)/(s*t)))*wt (1/r) s t))

variable {n : ℕ} {v : Fin n → ℝ} {r a e : ℝ} {R d : ℚ}

lemma diff_eq {q X s t : ℝ} (B : ℝ) (h0 : 0 < r) (hq : 0 < q) (hX : 0 < X) (hs : s^2+t^2 = 2*r^2*X) (ht : s*t = r^2*q*X) :
    diff r B v s t = (exp (-((1-r^2)*X))*(Pp (1/r) v s t-Pm (1/r) v s t)-ref (r*q) (r^2) (Pq r q) B X)/X*(1/(2*r^2*q)) := by
  have w : wt (1/r) s t = exp (-X) := by unfold wt; congr 1; rw [hs]; field_simp
  have y : 1/r*s*t = r*q*X := by rw [mul_assoc,ht]; field_simp
  have w1 : exp (-((1-r*q)*X)) = exp (-X)*(cosh (r*q*X)+sinh (r*q*X)) := by
    rw [cosh_add_sinh,← exp_add]; congr 1; ring
  have w2 : exp (-((1+r*q)*X)) = exp (-X)*(cosh (r*q*X)-sinh (r*q*X)) := by
    rw [cosh_sub_sinh,← exp_add]; congr 1; ring
  have o : o4 (1/r) s t = r*q*X*(2*r^2*X)/3 := by unfold o4; rw [y,hs]
  have e : e4 (1/r) s t = (r^2*X-r*q*X)^2/3+(1-r^2)*(r*q*X)^2/6+r*q*X*(2*r^2*X)/3 := by
    have : e4 (1/r) s t = ((s^2+t^2)^2-2*(s*t)^2)/12+(1/r)^2*(s*t)^2/2 := by unfold e4; ring
    rw [this,hs,ht]; field_simp; ring
  unfold diff ref
  rw [w,y,o,e,w1,w2,ht,show -((1-r^2)/r^2*(s^2+t^2)/2) = -((1-r^2)*X) by rw [hs]; field_simp]
  unfold Pq
  field_simp; ring

lemma slope_le (hd : Row R d) (h : 1/2 ≤ r) (hr : r ≤ R) (hv : ∑ i, v i^2 = 1) (a0 : 0 < a)
    (g : Good r (2*a/(1+a^2)) (∑ i, v i^4) (∑ i, v i^6) d e) :
    ∫ s in Ioi (0:ℝ), s*diff r (∑ i, v i^4) v s (a*s) ≤ e/(2*(2*a/(1+a^2))*(1+a^2)) := by
  have hR : (R:ℝ) ≤ 0.9 ∧ (0:ℝ) < d := by
    rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h0 : 0 < r := by linarith
  have h1 : r ≤ 0.9 := hr.trans hR.1
  set q := 2*a/(1+a^2) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 := by rw [hq,div_le_one (by positivity)]; linarith [sq_nonneg (a-1)]
  set B := ∑ i, v i^4 with hBd
  have hB : 0 < B := by
    obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => v i^2) (by rw [hv]; exact one_ne_zero)
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨i,Finset.mem_univ i,?_⟩
    have : v i ≠ 0 := fun h => hi (by simp [h])
    positivity
  have hD : 0 ≤ ∑ i, v i^6 := Finset.sum_nonneg fun i _ => by positivity
  set c := (1+a^2)/(2*r^2) with hc
  have c0 : 0 < c := by positivity
  set N := fun X : ℝ => exp (-((1-r^2)*X))*(Pp (1/r) v √(X/c) (a*√(X/c))-Pm (1/r) v √(X/c) (a*√(X/c))) with hN
  have rel {X : ℝ} (hX : 0 < X) : √(X/c)^2+(a*√(X/c))^2 = 2*r^2*X ∧ √(X/c)*(a*√(X/c)) = r^2*q*X := by
    have := sq_sqrt (div_nonneg hX.le c0.le)
    constructor
    · rw [mul_pow,this,hc]; field_simp
    · rw [show √(X/c)*(a*√(X/c)) = a*√(X/c)^2 by ring,this,hc,hq]; field_simp
  have e1 : ∫ s in Ioi (0:ℝ), s*diff r B v s (a*s) = ∫ s in Ioi (0:ℝ), s*(fun X => (N X-ref (r*q) (r^2) (Pq r q) B X)/X*(1/(2*r^2*q))) (c*s^2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    have k : √(c*s^2/c) = s := by rw [mul_div_cancel_left₀ _ c0.ne',sqrt_sq hs'.le]
    have hX : 0 < c*s^2 := by positivity
    obtain ⟨r1,r2⟩ := rel hX
    rw [k] at r1 r2
    simp only [hN]
    rw [diff_eq B h0 q0 hX r1 r2,k]
  rw [e1,radial_change c0 (fun X => (N X-ref (r*q) (r^2) (Pq r q) B X)/X*(1/(2*r^2*q))),integral_mul_const]
  obtain ⟨cA,cB,τ,dA,dB,cA0,cB0,τ0,dA0,dB0,gc,gd,gτ,gv⟩ := g
  have hz : 0 < 1-r*q := by nlinarith
  have ha : 0 < 1-r^2-(r-r^2)*q := by nlinarith [mul_le_mul_of_nonneg_left q1 (show 0 ≤ r-r^2 by nlinarith)]
  have I := inner_le (y := r*q) (w := r^2) (P := Pq r q) (κ := Vq r q+d*(1-r*q)^3) (H := Hq r q) (B := B) (D := ∑ i, v i^6)
    (by positivity) hz (by positivity) (Pq_nonneg h0 (by linarith))
    (add_nonneg (Vq_nonneg h0 (by linarith)) (mul_nonneg hR.2.le (by positivity))) (by unfold Hq; positivity) hB hD rfl
    cA0 cB0 dA0 dB0 τ0 gc gd gτ ha (N := N) (fun X hX => by
      obtain ⟨r1,r2⟩ := rel hX
      obtain ⟨s1,s2⟩ := six h1 q0.le q1 hX.le hv r1 r2 hd h hr
      exact ⟨⟨_,_,split_prod h0 hv r1 r2,s1,s2⟩,tail_abs h0 q0.le q1 hX.le hv r1 r2 (by linarith)⟩)
  have := mul_le_mul_of_nonneg_left (I.trans gv) (show 0 ≤ 1/(2*c)*(1/(2*r^2*q)) by positivity)
  refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
  rw [hc]; field_simp

/-- **The inverse bound from an angular bound**: `E a` bounds the error per `q B` at the slope `a`. -/
theorem polar_of (hd : Row R d) (h : 1/2 ≤ r) (hr : r ≤ R) (hv : ∑ i, v i^2 = 1) {E : ℝ → ℝ} {S : ℝ}
    (hE : IntegrableOn (fun a => E a/(1+a^2)) (Ioc 0 1)) (hS : ∫ a in Ioc (0:ℝ) 1, E a/(1+a^2) ≤ S)
    (g : ∀ a, 0 < a → a ≤ 1 → Good r (2*a/(1+a^2)) (∑ i, v i^4) (∑ i, v i^6) d (2*a/(1+a^2)*(∑ i, v i^4)*E a)) :
    DD (1/r) ((1-r^2)/r^2) v ≤ 2/π*arcsin r+(Jr r+4/π^2*S)*∑ i, v i^4 := by
  have hR : (R:ℝ) ≤ 0.9 := by
    rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  have w1 : 0 < 1-r^2 := by nlinarith
  have hρ : 1 < 1/r := by rw [lt_div_iff₀ h0]; linarith
  set B := ∑ i, v i^4 with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have F := form (l := (1-r^2)/r^2) (by positivity) (1/r) v
  have G := (order_zero hρ).add ((has_first hρ).mul B)
  obtain ⟨i1,i2⟩ := F.sub G
  obtain ⟨j1,j2⟩ := sector (H := fun z => diff r B v z.1 z.2) i1 (fun s t => by
    have e1 : Pp (1/r) v s t = Pp (1/r) v t s := Finset.prod_congr rfl fun i _ => by unfold fp; ring
    have e2 : Pm (1/r) v s t = Pm (1/r) v t s := Finset.prod_congr rfl fun i _ => by unfold fm; ring
    unfold diff wt o4 e4
    rw [e1,e2,show 1/r*s*t = 1/r*t*s by ring,mul_comm s t,add_comm (s^2)]; ring_nf)
  have k : ∫ a in Ioc (0:ℝ) 1, ∫ s in Ioi (0:ℝ), s*diff r B v s (a*s) ≤ B/2*S := by
    refine (setIntegral_mono_on j1 (hE.const_mul (B/2)) measurableSet_Ioc fun a ha => ?_).trans ?_
    · have a0 := ha.1
      refine (slope_le hd h hr hv ha.1 (g a ha.1 ha.2)).trans_eq ?_
      field_simp
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hS (by positivity)
  have tot : DD (1/r) ((1-r^2)/r^2) v/(2/π)^2-(π/2*arcsin (1/(1/r))+B*(2*(1/r)*c1 (1/r)*F1 (1/(1/r)^2))) ≤ B*S := by
    rw [← i2]; refine le_trans (le_of_eq j2) ?_; linarith
  have ec : c1 (1/r) = π/2*(r^2/√(1-r^2)) := by
    have e : (1/r)^2-1 = (1-r^2)/r^2 := by field_simp
    unfold c1
    rw [e,hm_zero (by positivity),sqrt_div w1.le,sqrt_sq h0.le]
    have := mul_self_sqrt (show 0 ≤ π/2 by positivity)
    field_simp
    linear_combination 2*this
  rw [ec,one_div_one_div,show 1/(1/r)^2 = r^2 by field_simp] at tot
  have m := mul_le_mul_of_nonneg_left tot (show 0 ≤ (2/π)^2 by positivity)
  have hq : 0 < √(1-r^2) := sqrt_pos.mpr w1
  have e1 : (2/π)^2*(DD (1/r) ((1-r^2)/r^2) v/(2/π)^2-(π/2*arcsin r+B*(2*(1/r)*(π/2*(r^2/√(1-r^2)))*F1 (r^2)))) =
      DD (1/r) ((1-r^2)/r^2) v-(2/π*arcsin r+Jr r*B) := by
    unfold F1 Jr; field_simp; ring
  rw [e1] at m
  linarith [show (2/π)^2*(B*S) = 4/π^2*S*B by ring]
end Band
