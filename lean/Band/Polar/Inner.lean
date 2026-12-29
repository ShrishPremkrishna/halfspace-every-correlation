import Band.Polar.Calc

/-! # The radial integral at a fixed `y = r q`, before division by `q`

`g = 1 - e^(-2yX)` is at most `cA + cB X` with `(cA,cB) = (1,0)` or `(0,2y)`; likewise `(dA,dB)` in the tail. -/
noncomputable section
namespace Band
open Real MeasureTheory Set

lemma ez_eq (y X : ℝ) : exp (-((1-y)*X))-exp (-((1+y)*X)) = (1-exp (-(2*y*X)))*exp (-((1-y)*X)) := by
  have : exp (-((1+y)*X)) = exp (-(2*y*X))*exp (-((1-y)*X)) := by rw [← exp_add]; congr 1; ring
  rw [this]; ring

section
variable (y w P κ H B D cA cB τ dA dB a T : ℝ)

def ref (X : ℝ) := (exp (-((1-y)*X))-exp (-((1+y)*X)))*(1-P*B*X^2)+exp (-((1+y)*X))*(y*(4*w*B*X^2/3))

/-- The majorant. -/
def maj (X : ℝ) :=
  P^2*B^2/2*(mo (1-y) 3 X-mo (1+y) 3 X)+
  κ*D*((mo (1-y) 2 X-mo (1+y) 2 X)+B*(1-y)^2/2*(mo (1-y) 4 X-mo (1+y) 4 X)+
    B^2*(1-y)^4/8*(mo (1-y) 6 X-mo (1+y) 6 X))+
  κ*D*(B^3*(1-y)^6/48)*(cA*mo (0.74*(1-y)) 8 X+cB*mo (0.74*(1-y)) 9 X)+
  y*(4*w*B/3)*(B*(1+y)^2/2*mo (1+y) 3 X+B^2*(1+y)^4/8*mo (1+y) 5 X+B^3*(1+y)^6/48*mo (0.74*(1+y)) 7 X)+
  y*(H*D)*(mo (1+y) 2 X+B*(1+y)^2/2*mo (1+y) 4 X+B^2*(1+y)^4/8*mo (1+y) 6 X+B^3*(1+y)^6/48*mo (0.74*(1+y)) 8 X)+
  exp (-(0.3848/B))*(κ*D*(cA*lo T 2 X+cB*lo T 3 X)+y*(4*w*B/3)*lo T 1 X+y*(H*D)*lo T 2 X)+
  (τ*hi T a 0 X+P*B*(dA*hi T (1-y) 1 X+dB*hi T (1-y) 2 X))

/-- Its integral. -/
def val :=
  P^2*B^2/2*((3).factorial/(1-y)^4-(3).factorial/(1+y)^4)+
  κ*D*(((2).factorial/(1-y)^3-(2).factorial/(1+y)^3)+B*(1-y)^2/2*((4).factorial/(1-y)^5-(4).factorial/(1+y)^5)+
    B^2*(1-y)^4/8*((6).factorial/(1-y)^7-(6).factorial/(1+y)^7))+
  κ*D*(B^3*(1-y)^6/48)*(cA*((8).factorial/(0.74*(1-y))^9)+cB*((9).factorial/(0.74*(1-y))^10))+
  y*(4*w*B/3)*(B*(1+y)^2/2*((3).factorial/(1+y)^4)+B^2*(1+y)^4/8*((5).factorial/(1+y)^6)+
    B^3*(1+y)^6/48*((7).factorial/(0.74*(1+y))^8))+
  y*(H*D)*((2).factorial/(1+y)^3+B*(1+y)^2/2*((4).factorial/(1+y)^5)+B^2*(1+y)^4/8*((6).factorial/(1+y)^7)+
    B^3*(1+y)^6/48*((8).factorial/(0.74*(1+y))^9))+
  exp (-(0.3848/B))*(κ*D*(cA*(T^3/3)+cB*(T^4/4))+y*(4*w*B/3)*(T^2/2)+y*(H*D)*(T^3/3))+
  (τ*(exp (-(a*T))/a)+P*B*(dA*(exp (-((1-y)*T))*(T/(1-y)+1/(1-y)^2))+
    dB*(exp (-((1-y)*T))*(T^2/(1-y)+2*T/(1-y)^2+2/(1-y)^3))))

variable {y w P κ H B D cA cB τ dA dB a T}

lemma has_maj (hy : 0 < y) (hz : 0 < 1-y) (ha : 0 < a) (hT : 0 ≤ T) :
    HasI (maj y w P κ H B D cA cB τ dA dB a T) (val y w P κ H B D cA cB τ dA dB a T) := by
  have hZ : 0 < 1+y := by linarith
  have z (k : ℕ) := has_mo hz k
  have Z (k : ℕ) := has_mo hZ k
  have z' (k : ℕ) := has_mo (show 0 < 0.74*(1-y) by positivity) k
  have Z' (k : ℕ) := has_mo (show 0 < 0.74*(1+y) by positivity) k
  have l1 := has_lo hT 1
  have l2 := has_lo hT 2
  have l3 := has_lo hT 3
  norm_num only at l1 l2 l3
  have t := (has_hi ha hT).1
  obtain ⟨-,t1,t2⟩ := has_hi hz hT
  exact (((((((z 3).sub (Z 3)).mul (P^2*B^2/2)).add ((((((z 2).sub (Z 2)).add (((z 4).sub (Z 4)).mul (B*(1-y)^2/2))).add
    (((z 6).sub (Z 6)).mul (B^2*(1-y)^4/8))).mul (κ*D)))).add ((((z' 8).mul cA).add ((z' 9).mul cB)).mul (κ*D*(B^3*(1-y)^6/48)))).add
    ((((((Z 3).mul (B*(1+y)^2/2)).add ((Z 5).mul (B^2*(1+y)^4/8))).add ((Z' 7).mul (B^3*(1+y)^6/48))).mul (y*(4*w*B/3))))).add
    ((((((Z 2).add ((Z 4).mul (B*(1+y)^2/2))).add ((Z 6).mul (B^2*(1+y)^4/8))).add ((Z' 8).mul (B^3*(1+y)^6/48))).mul (y*(H*D))))).add
    ((((((l2.mul cA).add (l3.mul cB)).mul (κ*D)).add (l1.mul (y*(4*w*B/3)))).add (l2.mul (y*(H*D)))).mul (exp (-(0.3848/B)))) |>.add
    ((t.mul τ).add (((t1.mul dA).add (t2.mul dB)).mul (P*B)))

set_option linter.unusedSectionVars false
variable (hy : 0 < y) (hz : 0 < 1-y) (hw : 0 ≤ w) (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hH : 0 ≤ H) (hB : 0 < B) (hD : 0 ≤ D)
  (hT : T = 1.4/(B*(1+y))) (cA0 : 0 ≤ cA) (cB0 : 0 ≤ cB) (dA0 : 0 ≤ dA) (dB0 : 0 ≤ dB) (τ0 : 0 ≤ τ)
  (hc : ∀ X, 0 < X → 1-exp (-(2*y*X)) ≤ cA+cB*X) (hd : ∀ X, 0 < X → 1-exp (-(2*y*X)) ≤ dA+dB*X)
  (hτ : ∀ X, T < X → min (2*y*X) 2 ≤ τ*X)
include hy hz hw hP hκ hH hB hD hT cA0 cB0 dA0 dB0 τ0 hc hd hτ

lemma maj_low {A1 A2 X : ℝ} (hX : 0 < X) (hXT : X ≤ T)
    (h1 : A1 ≤ 1-P*B*X^2+(P*B*X^2)^2/2+κ*D*X^3*exp (B*((1-y)*X)^2/2))
    (h2 : A1-A2 ≤ y*(4*w*B*X^2/3+H*D*X^3)*exp (B*((1+y)*X)^2/2)) :
    exp (-((1-y)*X))*A1-exp (-((1+y)*X))*A2-ref y w P B X ≤ maj y w P κ H B D cA cB τ dA dB a T X*X := by
  have hBZ : B*((1+y)*X) ≤ 1.4 := by
    rw [hT,le_div_iff₀ (by positivity)] at hXT; linarith
  have hBz : B*((1-y)*X) ≤ 1.4 := by
    have : 0 ≤ B*(y*X) := by positivity
    linarith
  have g1 := grow_le hB (show 0 ≤ (1-y)*X by positivity) hBz
  have g2 := grow_le hB (show 0 ≤ (1+y)*X by positivity) hBZ
  have r1 := rem_nonneg (u := (1-y)*X) hB.le
  have ez := ez_eq y X
  have hyX : 0 < y*X := by positivity
  have G0 : 0 ≤ 1-exp (-(2*y*X)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have G1 := hc X hX
  have i1 : lo T 1 X = X^1 := indicator_of_mem (show X ∈ Ioc 0 T from ⟨hX,hXT⟩) _
  have i2 : lo T 2 X = X^2 := indicator_of_mem (show X ∈ Ioc 0 T from ⟨hX,hXT⟩) _
  have i3 : lo T 3 X = X^3 := indicator_of_mem (show X ∈ Ioc 0 T from ⟨hX,hXT⟩) _
  have j (c : ℝ) (k : ℕ) : hi T c k X = 0 := indicator_of_notMem (by simpa using hXT) _
  unfold maj ref
  rw [i1,i2,i3,j,j,j]
  unfold mo
  -- the four products
  have p1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ exp (-((1-y)*X))-exp (-((1+y)*X)) by rw [ez]; positivity)
  have p2 := mul_le_mul_of_nonneg_left h2 (exp_pos (-((1+y)*X))).le
  have q1 := mul_le_mul_of_nonneg_left g1 G0
  have q1' := mul_le_mul_of_nonneg_right G1 r1
  have q12 : (1-exp (-(2*y*X)))*(exp (-((1-y)*X))*exp (B*((1-y)*X)^2/2)) ≤
      (1-exp (-(2*y*X)))*(exp (-((1-y)*X))*(1+B*((1-y)*X)^2/2+B^2*((1-y)*X)^4/8))+(cA+cB*X)*rem B ((1-y)*X) := by
    rw [mul_add (1-exp (-(2*y*X)))] at q1; linarith only [q1,q1']
  have q2 := mul_le_mul_of_nonneg_left q12 (show 0 ≤ κ*D*X^3 by positivity)
  have q3 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ y*(4*w*B*X^2/3+H*D*X^3) by positivity)
  unfold rem at q2 q3
  rw [show 0.74*((1-y)*X) = 0.74*(1-y)*X by ring] at q2
  rw [show 0.74*((1+y)*X) = 0.74*(1+y)*X by ring] at q3
  rw [ez] at p1 ⊢
  have eZ : exp (-((1+y)*X)) = exp (-((1-y)*X))-(1-exp (-(2*y*X)))*exp (-((1-y)*X)) := by linarith
  generalize exp (-(2*y*X)) = u0 at *
  generalize exp (-((1-y)*X)) = u1 at *
  generalize exp (-((1+y)*X)) = u2 at *
  generalize exp (B*((1-y)*X)^2/2) = E1 at *
  generalize exp (B*((1+y)*X)^2/2) = E2 at *
  generalize exp (-(0.3848/B)) = e3 at *
  generalize exp (-(0.74*(1-y)*X)) = e1 at *
  generalize exp (-(0.74*(1+y)*X)) = e2 at *
  subst eZ
  linarith

lemma maj_high {N X : ℝ} (hX : 0 < X) (hXT : T < X) (h : |N| ≤ min (2*y*X) 2*exp (-(a*X))) :
    N-ref y w P B X ≤ maj y w P κ H B D cA cB τ dA dB a T X*X := by
  have T0 : 0 < T := by rw [hT]; positivity
  have i (k : ℕ) : lo T k X = 0 := indicator_of_notMem (fun h : X ∈ Ioc 0 T => absurd h.2 (not_le.mpr hXT)) _
  have j (c : ℝ) (k : ℕ) : hi T c k X = mo c k X := indicator_of_mem (show X ∈ Ioi T from hXT) _
  have ez := ez_eq y X
  have eZ : exp (-((1+y)*X)) ≤ exp (-((1-y)*X)) := exp_le_exp.mpr (by
    have : 0 < y*X := by positivity
    linarith)
  have m (k : ℕ) : 0 ≤ mo (1-y) k X-mo (1+y) k X := by
    unfold mo; rw [← mul_sub]; exact mul_nonneg (by positivity) (sub_nonneg.mpr eZ)
  have mp (c : ℝ) (k : ℕ) : 0 ≤ mo c k X := by unfold mo; positivity
  have a1 := (le_abs_self N).trans (h.trans (mul_le_mul_of_nonneg_right (hτ X hXT) (exp_pos _).le))
  have a2 := mul_le_mul_of_nonneg_right (hd X hX) (show 0 ≤ exp (-((1-y)*X))*(P*B*X^2) by positivity)
  have a3 : 0 ≤ exp (-((1+y)*X))*(y*(4*w*B*X^2/3)) := by positivity
  have a4 := sub_nonneg.mpr eZ
  have key : N-ref y w P B X ≤ (τ*mo a 0 X+P*B*(dA*mo (1-y) 1 X+dB*mo (1-y) 2 X))*X := by
    unfold ref mo
    rw [mul_sub (exp (-((1-y)*X))-exp (-((1+y)*X))),mul_one,ez]
    rw [ez] at a4
    linarith
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hX.le)
  unfold maj
  rw [i,i,i,j,j,j]
  refine le_add_of_nonneg_left ?_
  have hZ : 0 ≤ 1+y := by linarith
  simp only [mul_zero,add_zero]
  have t1 := mul_nonneg (show 0 ≤ P^2*B^2/2 by positivity) (m 3)
  have t2 := mul_nonneg (show 0 ≤ κ*D by positivity) (add_nonneg (add_nonneg (m 2)
    (mul_nonneg (show 0 ≤ B*(1-y)^2/2 by positivity) (m 4))) (mul_nonneg (show 0 ≤ B^2*(1-y)^4/8 by positivity) (m 6)))
  have t3 := mul_nonneg (show 0 ≤ κ*D*(B^3*(1-y)^6/48) by positivity)
    (add_nonneg (mul_nonneg cA0 (mp (0.74*(1-y)) 8)) (mul_nonneg cB0 (mp (0.74*(1-y)) 9)))
  have t4 := mul_nonneg (show 0 ≤ y*(4*w*B/3) by positivity) (add_nonneg (add_nonneg
    (mul_nonneg (show 0 ≤ B*(1+y)^2/2 by positivity) (mp (1+y) 3)) (mul_nonneg (show 0 ≤ B^2*(1+y)^4/8 by positivity) (mp (1+y) 5)))
    (mul_nonneg (show 0 ≤ B^3*(1+y)^6/48 by positivity) (mp (0.74*(1+y)) 7)))
  have t5 := mul_nonneg (show 0 ≤ y*(H*D) by positivity) (add_nonneg (add_nonneg (add_nonneg (mp (1+y) 2)
    (mul_nonneg (show 0 ≤ B*(1+y)^2/2 by positivity) (mp (1+y) 4))) (mul_nonneg (show 0 ≤ B^2*(1+y)^4/8 by positivity) (mp (1+y) 6)))
    (mul_nonneg (show 0 ≤ B^3*(1+y)^6/48 by positivity) (mp (0.74*(1+y)) 8)))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5

/-- The integral of the difference from the reference, divided by `X`. -/
theorem inner_le (ha : 0 < a) {N : ℝ → ℝ}
    (h : ∀ X, 0 < X → (∃ A1 A2, N X = exp (-((1-y)*X))*A1-exp (-((1+y)*X))*A2 ∧
      A1 ≤ 1-P*B*X^2+(P*B*X^2)^2/2+κ*D*X^3*exp (B*((1-y)*X)^2/2) ∧
      A1-A2 ≤ y*(4*w*B*X^2/3+H*D*X^3)*exp (B*((1+y)*X)^2/2)) ∧ |N X| ≤ min (2*y*X) 2*exp (-(a*X))) :
    ∫ X in Ioi (0:ℝ), (N X-ref y w P B X)/X ≤ val y w P κ H B D cA cB τ dA dB a T := by
  have T0 : 0 < T := by rw [hT]; positivity
  have hm := has_maj (w := w) (P := P) (κ := κ) (H := H) (B := B) (D := D) (cA := cA) (cB := cB) (τ := τ)
    (dA := dA) (dB := dB) hy hz ha T0.le
  have hZ : 0 < 1+y := by linarith
  refine hm.above (fun X hX => ?_) ?_
  · rw [div_le_iff₀ hX]
    obtain ⟨⟨A1,A2,e,h1,h2⟩,h3⟩ := h X hX
    rcases le_or_gt X T with k|k
    · rw [e]; exact maj_low hy hz hw hP hκ hH hB hD hT cA0 cB0 dA0 dB0 τ0 hc hd hτ hX k h1 h2
    · exact maj_high hy hz hw hP hκ hH hB hD hT cA0 cB0 dA0 dB0 τ0 hc hd hτ hX k h3
  · unfold val
    have p (k : ℕ) (f : ℝ) (hf : 0 ≤ f) : 0 ≤ f/(1-y)^k-f/(1+y)^k := sub_nonneg.mpr (by gcongr; linarith)
    have := p 4 (3).factorial (by positivity); have := p 3 (2).factorial (by positivity)
    have := p 5 (4).factorial (by positivity); have := p 7 (6).factorial (by positivity)
    positivity
end
end Band
