import Band.Need.Form
import Band.Polar.Paired
import Band.Polar.Positive
import Band.Polar.Tele

/-! # The two products, and the bounds for the tail -/
noncomputable section
namespace Band
open Real Finset
variable {n : ℕ} {v : Fin n → ℝ} {r q X s t : ℝ}

def Hq (r q : ℝ) := 4*r^4/3+0.95*(r*q)^2

lemma prod_exp (hv : ∑ i, v i^2 = 1) (c : ℝ) : ∏ i, exp (c*(v i^2*X)) = exp (c*X) := by
  rw [← exp_sum]; congr 1
  rw [← mul_sum,← sum_mul,hv,one_mul]

lemma prod_exp_sq (c : ℝ) : ∏ i, exp (c*(v i^2*X)^2) = exp (c*((∑ i, v i^4)*X^2)) := by
  rw [← exp_sum]; congr 1
  rw [← mul_sum,sum_mul]; congr 1
  exact sum_congr rfl fun i _ => by ring

set_option linter.unusedSectionVars false
section
variable (h0 : 0 < r) (h1 : r ≤ 0.9) (q0 : 0 ≤ q) (q1 : q ≤ 1) (hX : 0 ≤ X) (hv : ∑ i, v i^2 = 1)
  (hs : s^2+t^2 = 2*r^2*X) (ht : s*t = r^2*q*X)

include hs in
lemma coor (i : Fin n) : (s*v i)^2+(t*v i)^2 = 2*r^2*(v i^2*X) := by linear_combination v i^2*hs
include ht in
lemma coor' (i : Fin n) : s*v i*(t*v i) = r^2*q*(v i^2*X) := by linear_combination v i^2*ht

include h0 hv hs ht in
/-- The products with the exponentials distributed over the coordinates. -/
lemma split_prod : exp (-((1-r^2)*X))*(Every.Need.Pp (1/r) v s t-Every.Need.Pm (1/r) v s t) =
    exp (-((1-r*q)*X))*∏ i, (exp ((r^2-r*q)*(v i^2*X))*fr r q (v i^2*X))-
    exp (-((1+r*q)*X))*∏ i, (exp ((r^2+r*q)*(v i^2*X))*fr r (-q) (v i^2*X)) := by
  have e1 : Every.Need.Pp (1/r) v s t = ∏ i, fr r q (v i^2*X) :=
    prod_congr rfl fun i _ => fp_eq h0 (coor hs i) (coor' ht i)
  have e2 : Every.Need.Pm (1/r) v s t = ∏ i, fr r (-q) (v i^2*X) :=
    prod_congr rfl fun i _ => fm_eq h0 (coor hs i) (coor' ht i)
  rw [e1,e2,prod_mul_distrib,prod_mul_distrib,prod_exp hv,prod_exp hv,← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show -((1-r*q)*X)+(r^2-r*q)*X = -((1-r^2)*X) by ring,show -((1+r*q)*X)+(r^2+r*q)*X = -((1-r^2)*X) by ring]
  ring

include h0 q0 q1 hX hv hs ht in
theorem tail_abs (h1 : r ≤ 1) : |exp (-((1-r^2)*X))*(Every.Need.Pp (1/r) v s t-Every.Need.Pm (1/r) v s t)| ≤
    min (2*(r*q)*X) 2*exp (-((1-r^2-(r-r^2)*q)*X)) := by
  have hc : 0 ≤ (r-r^2)*q := mul_nonneg (by nlinarith) q0
  have u0 (i : Fin n) : 0 ≤ v i^2*X := by positivity
  have ss (a b : ℝ) (hab : 0 ≤ a*b) : |sin a*sin b| ≤ a*b := by
    rw [abs_mul,← abs_of_nonneg hab,abs_mul]
    exact mul_le_mul abs_sin_le_abs abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
  have S (i : Fin n) := ss (s*v i) (t*v i) (by rw [coor' ht i]; have := u0 i; positivity)
  have r1 : 0 ≤ 1/r-1 := by rw [sub_nonneg,le_div_iff₀ h0]; linarith
  have ex (i : Fin n) : 1+(1/r-1)*(s*v i*(t*v i)) ≤ exp ((r-r^2)*q*(v i^2*X)) := by
    have : (1/r-1)*(s*v i*(t*v i)) = (r-r^2)*q*(v i^2*X) := by rw [coor' ht i]; field_simp
    rw [this]; linarith [add_one_le_exp ((r-r^2)*q*(v i^2*X))]
  have bp (i : Fin n) : |Every.Need.fp (1/r) (s*v i) (t*v i)| ≤ exp ((r-r^2)*q*(v i^2*X)) := by
    refine le_trans ?_ (ex i)
    have e : Every.Need.fp (1/r) (s*v i) (t*v i) = cos (s*v i-t*v i)+(1/r-1)*(sin (s*v i)*sin (t*v i)) := by
      unfold Every.Need.fp; rw [cos_sub]; ring
    rw [e]; refine (abs_add_le _ _).trans (add_le_add (abs_cos_le_one _) ?_)
    rw [abs_mul,abs_of_nonneg r1]; exact mul_le_mul_of_nonneg_left (S i) r1
  have bm (i : Fin n) : |Every.Need.fm (1/r) (s*v i) (t*v i)| ≤ exp ((r-r^2)*q*(v i^2*X)) := by
    refine le_trans ?_ (ex i)
    have e : Every.Need.fm (1/r) (s*v i) (t*v i) = cos (s*v i+t*v i)+-((1/r-1)*(sin (s*v i)*sin (t*v i))) := by
      unfold Every.Need.fm; rw [cos_add]; ring
    rw [e]; refine (abs_add_le _ _).trans (add_le_add (abs_cos_le_one _) ?_)
    rw [abs_neg,abs_mul,abs_of_nonneg r1]; exact mul_le_mul_of_nonneg_left (S i) r1
  have bd (i : Fin n) : |Every.Need.fp (1/r) (s*v i) (t*v i)-Every.Need.fm (1/r) (s*v i) (t*v i)| ≤
      2*(r*q)*(v i^2*X)*exp ((r-r^2)*q*(v i^2*X)) := by
    have e : Every.Need.fp (1/r) (s*v i) (t*v i)-Every.Need.fm (1/r) (s*v i) (t*v i) = 2/r*(sin (s*v i)*sin (t*v i)) := by
      unfold Every.Need.fm Every.Need.fp; ring
    have k := mul_le_mul_of_nonneg_left (S i) (show 0 ≤ 2/r by positivity)
    have k2 : 2/r*(s*v i*(t*v i)) = 2*(r*q)*(v i^2*X) := by rw [coor' ht i]; field_simp
    rw [e,abs_mul,abs_of_nonneg (by positivity)]
    refine (k.trans_eq k2).trans (le_mul_of_one_le_right (by have := u0 i; positivity) (one_le_exp (mul_nonneg hc (u0 i))))
  have T := tele_abs univ (fun i _ => bp i) (fun i _ => bm i) fun i _ => bd i
  have A := prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg _) fun i _ => bp i
  have C := prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg _) fun i _ => bm i
  rw [← abs_prod,prod_exp hv] at A C
  rw [prod_exp hv,← mul_sum,← sum_mul,hv,one_mul] at T
  have k : |Every.Need.Pp (1/r) v s t-Every.Need.Pm (1/r) v s t| ≤ min (2*(r*q)*X) 2*exp ((r-r^2)*q*X) := by
    rcases min_choice (2*(r*q)*X) 2 with h|h <;> rw [h]
    · exact T
    · refine (abs_sub _ _).trans ?_
      unfold Every.Need.Pp Every.Need.Pm; linarith
  rw [abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add]; congr 2; ring

include h1 q0 q1 hX hv hs ht in
/-- The two products. `R d` is the row of `r`. -/
theorem six {R d : ℚ} (hd : Row R d) (h : 1/2 ≤ r) (hr : r ≤ R) :
    ∏ i, (exp ((r^2-r*q)*(v i^2*X))*fr r q (v i^2*X)) ≤
      1-Pq r q*(∑ i, v i^4)*X^2+(Pq r q*(∑ i, v i^4)*X^2)^2/2+
        (Vq r q+d*(1-r*q)^3)*(∑ i, v i^6)*X^3*exp ((∑ i, v i^4)*((1-r*q)*X)^2/2) ∧
    ∏ i, (exp ((r^2-r*q)*(v i^2*X))*fr r q (v i^2*X))-∏ i, (exp ((r^2+r*q)*(v i^2*X))*fr r (-q) (v i^2*X)) ≤
      r*q*(4*r^2*(∑ i, v i^4)*X^2/3+Hq r q*(∑ i, v i^6)*X^3)*exp ((∑ i, v i^4)*((1+r*q)*X)^2/2) := by
  have h0 : 0 < r := by linarith
  have u0 (i : Fin n) : 0 ≤ v i^2*X := by positivity
  have d0 : (0:ℝ) < d := by rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have P0 := Pq_nonneg (q := q) h0 (by linarith)
  have V0 := Vq_nonneg (q := q) h0 (by linarith)
  have hz : 0 ≤ 1-r*q := by nlinarith
  have ec (c u : ℝ) : exp (c^2*u^2/2) = exp (c^2/2*u^2) := by congr 1; ring
  have pc (c : ℝ) : ∏ i, exp (c^2/2*(v i^2*X)^2) = exp ((∑ i, v i^4)*(c*X)^2/2) := by
    rw [prod_exp_sq]; congr 1; ring
  constructor
  · refine (le_abs_self _).trans ?_
    rw [abs_prod]
    have T := tele_up univ (f := fun i => |exp ((r^2-r*q)*(v i^2*X))*fr r q (v i^2*X)|)
      (a := fun i => exp (-Pq r q*(v i^2*X)^2)) (c := fun i => exp ((1-r*q)^2/2*(v i^2*X)^2))
      (e := fun i => (Vq r q+d*(1-r*q)^3)*(v i^2*X)^3) (fun i _ => abs_nonneg _)
      (fun i _ => by rw [← ec]; exact growth h0 (by linarith) (by linarith) q1 (u0 i)) (fun i _ => (exp_pos _).le)
      (fun i _ => exp_le_one_iff.mpr (by have : 0 ≤ Pq r q*(v i^2*X)^2 := by positivity
                                         linarith))
      (fun i _ => one_le_exp (by positivity)) (fun i _ => by have := u0 i; positivity)
      (fun i _ => by
        have := positive hd h hr q0 q1 (u0 i)
        rw [ec,← neg_mul] at this; exact this)
    rw [prod_exp_sq,pc,← mul_sum] at T
    have q2 := Every.Need.exp_neg_two (d := Pq r q*(∑ i, v i^4)*X^2) (by
      have : 0 ≤ ∑ i, v i^4 := sum_nonneg fun i _ => by positivity
      positivity)
    have e3 : ∑ i, (v i^2*X)^3 = (∑ i, v i^6)*X^3 := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [e3,show -Pq r q*((∑ i, v i^4)*X^2) = -(Pq r q*(∑ i, v i^4)*X^2) by ring] at T
    linarith
  · refine (le_abs_self _).trans ?_
    have T := tele_abs univ (f := fun i => exp ((r^2-r*q)*(v i^2*X))*fr r q (v i^2*X))
      (g := fun i => exp ((r^2+r*q)*(v i^2*X))*fr r (-q) (v i^2*X)) (c := fun i => exp ((1+r*q)^2/2*(v i^2*X)^2))
      (e := fun i => r*q*(4*r^2*(v i^2*X)^2/3+Hq r q*(v i^2*X)^3))
      (fun i _ => (growth h0 (by linarith) (by linarith) q1 (u0 i)).trans (exp_le_exp.mpr (by
        have : 0 ≤ r*q*(v i^2*X)^2 := by positivity
        linarith)))
      (fun i _ => by
        have := growth (q := -q) h0 (by linarith) (by linarith) (by linarith) (u0 i)
        rw [show r^2-r*(-q) = r^2+r*q by ring,show 1-r*(-q) = 1+r*q by ring,ec] at this; exact this)
      (fun i _ => by
        have := paired h0 h1 q0 (u0 i) (coor hs i) (coor' ht i)
        rw [ec] at this; exact this)
    rw [pc] at T
    refine T.trans_eq ?_
    congr 1
    rw [← mul_sum,sum_add_distrib]
    have e2 : ∑ i, 4*r^2*(v i^2*X)^2/3 = 4*r^2*(∑ i, v i^4)*X^2/3 := by
      rw [mul_sum,sum_mul,sum_div]; exact sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, Hq r q*(v i^2*X)^3 = Hq r q*(∑ i, v i^6)*X^3 := by
      rw [mul_sum,sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [e2,e3]
end
end Band
