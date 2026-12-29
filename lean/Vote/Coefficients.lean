import Mathlib

/-! # Signs of ±1 sums against a character

`sum_sign`: for `|A| = 2 k + 1` in `2 m + 1` voters, the sum of sign times character over the cube is twice
the middle coefficient of (1-t)^(2k) (1+t)^(2(m-k)), which `middle` evaluates. -/
noncomputable section
namespace EveryCorrelation.Vote
open Polynomial Finset

def e (b : Bool) : ℝ := if b then 1 else -1

def core (m k : ℕ) : ℝ[X] := (1-X)^(2*k) * (1+X)^(2*(m-k))

lemma core_degree {m k : ℕ} (h : k ≤ m) : (core m k).natDegree ≤ 2*m := by
  have h₁ : (1-X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h₂ : (1+X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  refine natDegree_mul_le.trans ?_
  have := (natDegree_pow_le (p := (1-X : ℝ[X])) (n := 2*k)).trans (Nat.mul_le_mul_left _ h₁)
  have := (natDegree_pow_le (p := (1+X : ℝ[X])) (n := 2*(m-k))).trans (Nat.mul_le_mul_left _ h₂)
  omega

/-- The two-variable binomial identity ((1+t)+s(1-t))^N = ((1+s)+t(1-s))^N, read at s^(2k) t^m, N = 2m. -/
lemma middle {m k : ℕ} (h : k ≤ m) :
    ((2*m).choose (2*k) : ℝ) * (core m k).coeff m = (-1)^k * (2*m).choose m * m.choose k := by
  let L : ℝ[X] := ∑ j ∈ range (2*m+1), C (((2*m).choose j : ℝ) * ((1-X)^j*(1+X)^(2*m-j) : ℝ[X]).coeff m) * X^j
  let R : ℝ[X] := C ((2*m).choose m : ℝ) * (1-X^2)^m
  have hLR : L = R := by
    refine Polynomial.funext fun s => ?_
    have hp : (∑ j ∈ range (2*m+1), C (s^j*((2*m).choose j:ℝ)) * ((1-X)^j*(1+X)^(2*m-j)) : ℝ[X]) =
        ∑ j ∈ range (2*m+1), C ((1-s)^j*(1+s)^(2*m-j)*((2*m).choose j:ℝ)) * X^j := by
      have h₁ := add_pow (C s*(1-X)) (1+X : ℝ[X]) (2*m)
      have h₂ := add_pow (C (1-s)*X) (C (1+s) : ℝ[X]) (2*m)
      rw [show C s*(1-X)+(1+X) = C (1-s)*X+C (1+s) by simp only [map_sub,map_add,map_one]; ring,h₂] at h₁
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (h₁.symm.trans (sum_congr rfl fun j _ => ?_))
      · simp only [map_mul,map_pow,map_natCast,mul_pow]; ring
      · simp only [map_mul,map_pow,map_natCast,mul_pow]; ring
    have hc := congrArg (fun p : ℝ[X] => p.coeff m) hp
    simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow] at hc
    simp only [L,R,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hc.trans ?_)
    · ring
    · rw [sum_eq_single m]
      · rw [ite_eq_left rfl,show 2*m-m = m by omega,show (1:ℝ)-s^2 = (1-s)*(1+s) by ring,mul_pow]; ring
      · intro j _ hj; rw [ite_eq_right (Ne.symm hj),mul_zero]
      · intro hj; exact absurd (mem_range.mpr (by omega)) hj
  have hc := congrArg (fun p : ℝ[X] => p.coeff (2*k)) hLR
  have hl : L.coeff (2*k) = ((2*m).choose (2*k) : ℝ) * (core m k).coeff m := by
    simp only [L,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
    rw [sum_eq_single (2*k)]
    · rw [ite_eq_left rfl,mul_one,core,show 2*m-2*k = 2*(m-k) by omega]
    · intro j _ hj; rw [ite_eq_right (Ne.symm hj),mul_zero]
    · intro hj; exact absurd (mem_range.mpr (by omega)) hj
  have hr : R.coeff (2*k) = (-1)^k * (2*m).choose m * m.choose k := by
    have he : ((1-X^2)^m : ℝ[X]) = ∑ j ∈ range (m+1), C ((-1)^j*(m.choose j:ℝ)) * X^(2*j) := by
      rw [show (1-X^2 : ℝ[X]) = -X^2+1 by ring,add_pow]
      refine sum_congr rfl fun j _ => ?_
      simp only [map_mul,map_pow,map_neg,map_one,map_natCast,one_pow,mul_one,neg_pow (X^2 : ℝ[X]),← pow_mul]
      ring
    simp only [R,coeff_C_mul,he,finsetSum_coeff,coeff_X_pow]
    rw [sum_eq_single k]
    · rw [ite_eq_left rfl]; ring
    · intro j _ hj; rw [ite_eq_right (by omega),mul_zero]
    · intro hj; exact absurd (mem_range.mpr (by omega)) hj
  exact hl.symm.trans (hc.trans hr)

def falses {n : ℕ} (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = false).card

lemma falses_le {n : ℕ} (x : Fin n → Bool) : falses x ≤ n := (card_filter_le _ _).trans (by simp)

lemma sum_falses {n : ℕ} (x : Fin n → Bool) : ∑ i, e (x i) = n - 2*falses x := by
  have h (i : Fin n) : e (x i) = 1 - 2*(if x i = false then 1 else 0) := by
    cases x i <;> norm_num [e]
  simp only [h,sum_sub_distrib,← mul_sum,sum_boole,falses]
  simp

/-- The generating polynomial of a character by the number of false entries. -/
lemma generate {n : ℕ} (A : Finset (Fin n)) :
    ∑ x : Fin n → Bool, C (∏ i ∈ A, e (x i)) * X^falses x = ((1-X)^A.card * (1+X)^(n-A.card) : ℝ[X]) := by
  let g : Fin n → Bool → ℝ[X] := fun i b => (if i ∈ A then C (e b) else 1) * (if b = false then X else 1)
  have hx (x : Fin n → Bool) : C (∏ i ∈ A, e (x i)) * X^falses x = ∏ i, g i (x i) := by
    simp only [g,prod_mul_distrib]
    congr 1
    · rw [map_prod,prod_ite_mem,univ_inter]
    · rw [prod_ite,prod_const_one,mul_one,prod_const,falses]
  have hg (i : Fin n) : ∑ b, g i b = if i ∈ A then 1-X else 1+X := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ A
    · simp [g,hi,e]; ring
    · simp [g,hi,e]
  simp only [hx]
  rw [← Fintype.piFinset_univ,← prod_univ_sum]
  simp only [hg]
  rw [prod_ite,prod_const,prod_const]
  congr 2
  · congr 1; ext i; simp
  · rw [show univ.filter (fun i => i ∉ A) = Aᶜ by ext i; simp,card_compl,Fintype.card_fin]

/-- Telescoping of a polynomial (1-X) q of degree at most 2m+1 at the middle. -/
lemma telescope (q : ℝ[X]) {m : ℕ} (h : q.natDegree ≤ 2*m) :
    ∑ b ∈ range (2*m+2), (if b ≤ m then (1:ℝ) else -1) * ((1-X)*q).coeff b = 2*q.coeff m := by
  have hz : q.coeff (2*m+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hs (N : ℕ) : ∑ b ∈ range (N+1), ((1-X)*q).coeff b = q.coeff N := by
    induction N with
    | zero => simp [sub_mul,mul_coeff_zero]
    | succ N ih => rw [sum_range_succ,ih,sub_mul,one_mul,coeff_sub,coeff_X_mul]; ring
  have hd : ∑ b ∈ range (2*m+2), (if b ≤ m then (1:ℝ) else -1) * ((1-X)*q).coeff b =
      2*(∑ b ∈ range (m+1), ((1-X)*q).coeff b) - ∑ b ∈ range (2*m+2), ((1-X)*q).coeff b := by
    have hf : ∑ b ∈ range (m+1), ((1-X)*q).coeff b =
        ∑ b ∈ range (2*m+2), if b ≤ m then ((1-X)*q).coeff b else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext b; simp only [mem_range,mem_filter]; omega
    rw [hf,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hd,hs m,hs (2*m+1),hz,sub_zero]

theorem sum_sign {m k : ℕ} (hk : k ≤ m) {A : Finset (Fin (2*m+1))} (hA : A.card = 2*k+1) :
    ∑ x : Fin (2*m+1) → Bool, Real.sign (∑ i, e (x i)) * ∏ i ∈ A, e (x i) = 2*(core m k).coeff m := by
  have hg := generate A
  rw [hA,show 2*m+1-(2*k+1) = 2*(m-k) by omega,pow_succ',mul_assoc] at hg
  rw [← telescope _ (core_degree hk),core,← hg]
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx := falses_le x
  rw [sum_eq_single (falses x),ite_eq_left rfl,mul_one,sum_falses]
  · congr 1
    by_cases h : falses x ≤ m
    · rw [ite_eq_left h,Real.sign_of_pos]
      have : (falses x:ℝ) ≤ m := by exact_mod_cast h
      push_cast; linarith
    · rw [ite_eq_right h,Real.sign_of_neg]
      have : (m:ℝ)+1 ≤ falses x := by exact_mod_cast (not_le.mp h)
      push_cast; linarith
  · intro b _ hb; rw [ite_eq_right hb,mul_zero,mul_zero]
  · intro hh; exact absurd (mem_range.mpr (by omega)) hh

end EveryCorrelation.Vote
