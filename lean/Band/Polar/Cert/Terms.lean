import Band.Polar.Inner
import Band.Polar.Cert.Up

/-! # The terms of `val`, divided by `q B`, and their upper bounds in fixed point

`y2 = y²`, `σ = 1/(1-y²)`, `j = 1/(1+y)`, `i = 1/(1-y)`, `δ = D/B`, `κ3 = κ/(1-y²)³`, `κz = κ/(1-y)³`, `f k = e^(-.3848/B) T^k`. -/
noncomputable section
namespace Band.Cert
open Real

def t1R (r P B y2 σ : ℝ) := 24*(r*(P*P)*(B*((1+y2)*(σ*σ*(σ*σ)))))
def t1U (r P B y2 σ : ℕ) : ℕ := 24*(mu (mu r (mu P P)) (mu B (mu (N+y2) (mu (mu σ σ) (mu σ σ)))))
def brR (y2 B j2 : ℝ) := 2*(3*1+y2)+12*(B*((5*1+10*y2+y2*y2)*j2))+90*(B*B*((7*1+35*y2+21*(y2*y2)+y2*y2*y2)*(j2*j2)))
def brU (y2 B j2 : ℕ) : ℕ := 2*(3*N+y2)+12*(mu B (mu (5*N+10*y2+mu y2 y2) j2))+
  90*(mu (mu B B) (mu (7*N+35*y2+21*(mu y2 y2)+mu (mu y2 y2) y2) (mu j2 j2)))
def t2R (r δ κ3 br : ℝ) := 2*(r*(δ*(κ3*br)))
def t2U (r δ κ3 br : ℕ) : ℕ := 2*(mu r (mu δ (mu κ3 br)))
/-- `m k = B³/48 (k!)/.74^(k+1)`. -/
def αR (κ κz m8 f3 : ℝ) := κz*m8+κ*(f3/3)
def αU (κ κz m8 f3 : ℕ) : ℕ := mu κz m8+mu κ (du f3 3)
def βR (κ κz i m9 f4 : ℝ) := κz*(m9*i)+κ*(f4/4)
def βU (κ κz i m9 f4 : ℕ) : ℕ := mu κz (mu m9 i)+mu κ (du f4 4)
def t4R (r w B j2 m7 f2 : ℝ) := 4*(r*(w*((3*B+15*(B*B)+m7)*j2+f2/2)))/3
def t4U (r w B j2 m7 f2 : ℕ) : ℕ := du (4*(mu r (mu w (mu (3*B+15*(mu B B)+m7) j2+du f2 2)))) 3
def t5R (r H δ B j3 m8 f3 : ℝ) := r*(H*(δ*((2*1+12*B+90*(B*B)+m8)*j3+f3/3)))
def t5U (r H δ B j3 m8 f3 : ℕ) : ℕ := mu r (mu H (mu δ (mu (2*N+12*B+90*(mu B B)+m8) j3+du f3 3)))

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
section
variable {r P B y2 σ j2 j3 δ κ κ3 κz br m7 m8 m9 f2 f3 f4 i w H : ℝ}
  {r' P' B' y2' σ' j2' j3' δ' κ' κ3' κz' br' m7' m8' m9' f2' f3' f4' i' w' H' : ℕ}
lemma t1_up (_ : Up r r') (_ : Up P P') (_ : Up B B') (_ : Up y2 y2') (_ : Up σ σ') : Up (t1R r P B y2 σ) (t1U r' P' B' y2' σ') := by
  unfold t1R t1U
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma br_up (_ : Up y2 y2') (_ : Up B B') (_ : Up j2 j2') : Up (brR y2 B j2) (brU y2' B' j2') := by
  unfold brR brU
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma t2_up (_ : Up r r') (_ : Up δ δ') (_ : Up κ3 κ3') (_ : Up br br') : Up (t2R r δ κ3 br) (t2U r' δ' κ3' br') := by
  unfold t2R t2U
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma α_up (_ : Up κ κ') (_ : Up κz κz') (_ : Up m8 m8') (_ : Up f3 f3') : Up (αR κ κz m8 f3) (αU κ' κz' m8' f3') := by
  unfold αR αU
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma β_up (_ : Up κ κ') (_ : Up κz κz') (_ : Up i i') (_ : Up m9 m9') (_ : Up f4 f4') : Up (βR κ κz i m9 f4) (βU κ' κz' i' m9' f4') := by
  unfold βR βU
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma t4_up (_ : Up r r') (_ : Up w w') (_ : Up B B') (_ : Up j2 j2') (_ : Up m7 m7') (_ : Up f2 f2') :
    Up (t4R r w B j2 m7 f2) (t4U r' w' B' j2' m7' f2') := by
  unfold t4R t4U
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
lemma t5_up (_ : Up r r') (_ : Up H H') (_ : Up δ δ') (_ : Up B B') (_ : Up j3 j3') (_ : Up m8 m8') (_ : Up f3 f3') :
    Up (t5R r H δ B j3 m8 f3) (t5U r' H' δ' B' j3' m8' f3') := by
  unfold t5R t5U
  repeat' first | assumption | exact Up.one | apply Up.add | apply Up.mul | exact Up.nmul (by norm_num) (by assumption) | apply Up.nmul (by norm_num) | apply Up.ndiv (by norm_num)
end

/-- `B³/48 k!/.74^(k+1)`. -/
def mR (B : ℝ) (k : ℕ) : ℝ := B^3/48*(k.factorial/0.74^(k+1))

variable {r q w P κ H B D cA cB τ dA dB a T : ℝ}
section pieces
set_option linter.unusedSectionVars false
variable (hq : 0 < q) (hB : 0 < B) (hz : 0 < 1-r*q) (hZ : 0 < 1+r*q)
include hq hB hz hZ
lemma p1 : P^2*B^2/2*((3).factorial/(1-r*q)^4-(3).factorial/(1+r*q)^4) = q*B*t1R r P B ((r*q)*(r*q)) (1/(1-(r*q)*(r*q))) := by
  rw [show 1-r*q*(r*q) = (1-r*q)*(1+r*q) by ring]
  unfold t1R; norm_num [Nat.factorial]; field_simp; ring
lemma p2 : κ*D*(((2).factorial/(1-r*q)^3-(2).factorial/(1+r*q)^3)+B*(1-r*q)^2/2*((4).factorial/(1-r*q)^5-(4).factorial/(1+r*q)^5)+
    B^2*(1-r*q)^4/8*((6).factorial/(1-r*q)^7-(6).factorial/(1+r*q)^7)) =
    q*B*t2R r (D/B) (κ*(1/(1-(r*q)*(r*q)))^3) (brR ((r*q)*(r*q)) B (1/(1+r*q)*(1/(1+r*q)))) := by
  rw [show 1-r*q*(r*q) = (1-r*q)*(1+r*q) by ring]
  unfold t2R brR; norm_num [Nat.factorial]; field_simp; ring
lemma p3 {e : ℝ} : κ*D*(B^3*(1-r*q)^6/48)*(cA*((8).factorial/(0.74*(1-r*q))^9)+cB*((9).factorial/(0.74*(1-r*q))^10))+
    e*(κ*D*(cA*(T^3/3)+cB*(T^4/4))) =
    q*B*(D/B*(cA/q*αR κ (κ*(1/(1-r*q))^3) (mR B 8) (e*T^3)+cB/q*βR κ (κ*(1/(1-r*q))^3) (1/(1-r*q)) (mR B 9) (e*T^4))) := by
  unfold αR βR mR
  generalize ((8).factorial:ℝ) = F8
  generalize ((9).factorial:ℝ) = F9
  rw [mul_pow,mul_pow]
  field_simp; ring
lemma p4 {e : ℝ} : (r*q)*(4*w*B/3)*(B*(1+r*q)^2/2*((3).factorial/(1+r*q)^4)+B^2*(1+r*q)^4/8*((5).factorial/(1+r*q)^6)+
    B^3*(1+r*q)^6/48*((7).factorial/(0.74*(1+r*q))^8))+e*((r*q)*(4*w*B/3)*(T^2/2)) =
    q*B*t4R r w B (1/(1+r*q)*(1/(1+r*q))) (mR B 7) (e*T^2) := by
  unfold t4R mR
  generalize ((7).factorial:ℝ) = F7
  rw [mul_pow]; norm_num only [Nat.factorial]; field_simp; ring
lemma p5 {e : ℝ} : (r*q)*(H*D)*((2).factorial/(1+r*q)^3+B*(1+r*q)^2/2*((4).factorial/(1+r*q)^5)+B^2*(1+r*q)^4/8*((6).factorial/(1+r*q)^7)+
    B^3*(1+r*q)^6/48*((8).factorial/(0.74*(1+r*q))^9))+e*((r*q)*(H*D)*(T^3/3)) =
    q*B*t5R r H (D/B) B (1/(1+r*q)*(1/(1+r*q))*(1/(1+r*q))) (mR B 8) (e*T^3) := by
  unfold t5R mR
  generalize ((8).factorial:ℝ) = F8
  rw [mul_pow]; norm_num only [Nat.factorial]; field_simp; ring
end pieces
/-- `val` as a sum of these terms; `A, C, E, F` carry the choices in the minima. -/
lemma val_eq (hq : 0 < q) (hB : 0 < B) (hz : 0 < 1-r*q) (hZ : 0 < 1+r*q) :
    val (r*q) w P κ H B D cA cB τ dA dB a T = q*B*(
      t1R r P B ((r*q)*(r*q)) (1/(1-(r*q)*(r*q)))+
      t2R r (D/B) (κ*(1/(1-(r*q)*(r*q)))^3) (brR ((r*q)*(r*q)) B (1/(1+r*q)*(1/(1+r*q))))+
      D/B*(cA/q*αR κ (κ*(1/(1-r*q))^3) (mR B 8) (exp (-(0.3848/B))*T^3)+
        cB/q*βR κ (κ*(1/(1-r*q))^3) (1/(1-r*q)) (mR B 9) (exp (-(0.3848/B))*T^4))+
      t4R r w B (1/(1+r*q)*(1/(1+r*q))) (mR B 7) (exp (-(0.3848/B))*T^2)+
      t5R r H (D/B) B (1/(1+r*q)*(1/(1+r*q))*(1/(1+r*q))) (mR B 8) (exp (-(0.3848/B))*T^3)+
      τ/q*(exp (-(a*T))/B*(1/a))+
      P*(dA/q*(exp (-((1-r*q)*T))*T*(1/(1-r*q))+exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))))+
        dB/q*(exp (-((1-r*q)*T))*T^2*(1/(1-r*q))+2*(exp (-((1-r*q)*T))*T*(1/(1-r*q)*(1/(1-r*q))))+
          2*(exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))*(1/(1-r*q))))))) := by
  have h1 := p1 (P := P) hq hB hz hZ
  have h2 := p2 (κ := κ) (D := D) hq hB hz hZ
  have h3 := p3 (κ := κ) (D := D) (cA := cA) (cB := cB) (T := T) (e := exp (-(0.3848/B))) hq hB hz hZ
  have h4 := p4 (w := w) (T := T) (e := exp (-(0.3848/B))) hq hB hz hZ
  have h5 := p5 (H := H) (D := D) (T := T) (e := exp (-(0.3848/B))) hq hB hz hZ
  have h6 : τ*(exp (-(a*T))/a) = q*B*(τ/q*(exp (-(a*T))/B*(1/a))) := by field_simp
  have h7 : P*B*(dA*(exp (-((1-r*q)*T))*(T/(1-r*q)+1/(1-r*q)^2))+
      dB*(exp (-((1-r*q)*T))*(T^2/(1-r*q)+2*T/(1-r*q)^2+2/(1-r*q)^3))) =
      q*B*(P*(dA/q*(exp (-((1-r*q)*T))*T*(1/(1-r*q))+exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))))+
        dB/q*(exp (-((1-r*q)*T))*T^2*(1/(1-r*q))+2*(exp (-((1-r*q)*T))*T*(1/(1-r*q)*(1/(1-r*q))))+
          2*(exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))*(1/(1-r*q))))))) := by field_simp
  unfold val
  linear_combination h1+h2+h3+h4+h5+h6+h7
end Band.Cert
