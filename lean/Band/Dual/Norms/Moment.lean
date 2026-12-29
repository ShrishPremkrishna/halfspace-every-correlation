import Band.Dual.Interfaces
import Wide.Signed.HI
import Band.Need.Gauss

/-! # `Moment`: the weights, their signed moments and the negative part -/
namespace Every.Band.Dual
open Real MeasureTheory
open Erasure.Wide (HI)
open Every.Need (hm hm_zero hm_step pow_int)
open scoped Nat
noncomputable section
variable {z p q L h D r : ℝ}

/-- The moment of a single weight. -/
def gz (z q : ℝ) (i : ℕ) : ℝ := k0 / √(1 - q * z ^ 2) * (z ^ 2 / (1 - q * z ^ 2)) ^ i * ((2 * i - 1)‼ : ℕ)

theorem df_step (i : ℕ) : (2 * (i + 1) - 1)‼ = (2 * i + 1) * (2 * i - 1)‼ := by
  rcases i with - | i
  · rfl
  · rw [show 2 * (i + 1 + 1) - 1 = 2 * (i + 1) - 1 + 2 by omega, Nat.doubleFactorial_add_two, show 2 * (i + 1) - 1 + 2 = 2 * (i + 1) + 1 by omega]
theorem df_odd (i : ℕ) : (2 * i + 1)‼ = (2 * i + 1) * (2 * i - 1)‼ := by
  rw [← df_step]; congr 1
theorem gz_step (z q : ℝ) (i : ℕ) : gz z q (i + 1) = (2 * i + 1) * (z ^ 2 / (1 - q * z ^ 2)) * gz z q i := by
  rw [gz, gz, df_step]; push_cast; ring

theorem hm_even {c : ℝ} (hc : 0 < c) : ∀ i : ℕ, hm c (2 * i) = √(π / 2) / √c * (1 / c) ^ i * ((2 * i - 1)‼ : ℕ)
  | 0 => by rw [Nat.mul_zero, hm_zero hc]; simp
  | i + 1 => by
    have k := hm_step hc (2 * i)
    rw [hm_even hc i] at k
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, ← mul_right_inj' hc.ne', k, show 2 * i + 2 - 1 = 2 * (i + 1) - 1 by omega, df_step]
    rw [pow_succ]; push_cast; field_simp

theorem single (hz : 0 < z) (hq : q * z ^ 2 < 1) (i : ℕ) :
    HI (fun x => x ^ (2 * i) * exp (q * x ^ 2 / 2) * (1 / z * exp (-x ^ 2 / (2 * z ^ 2)))) (gz z q i / Ko) := by
  have hA : 0 < 1 - q * z ^ 2 := by linarith
  have hc : 0 < (1 - q * z ^ 2) / z ^ 2 := by positivity
  have e (x : ℝ) : 1 / z * (x ^ (2 * i) * exp (-((1 - q * z ^ 2) / z ^ 2 * x ^ 2 / 2))) = x ^ (2 * i) * exp (q * x ^ 2 / 2) * (1 / z * exp (-x ^ 2 / (2 * z ^ 2))) := by
    rw [show -((1 - q * z ^ 2) / z ^ 2 * x ^ 2 / 2) = q * x ^ 2 / 2 + -x ^ 2 / (2 * z ^ 2) by field_simp; ring, exp_add]; ring
  have k : HI (fun x => 1 / z * (x ^ (2 * i) * exp (-((1 - q * z ^ 2) / z ^ 2 * x ^ 2 / 2)))) (1 / z * hm ((1 - q * z ^ 2) / z ^ 2) (2 * i)) :=
    HI.mul ⟨pow_int hc _, rfl⟩ _
  simp only [e] at k
  convert k using 1
  rw [hm_even hc, gz, sqrt_div hA.le, sqrt_sq hz.le, one_div_div, ← Erasure.Scalar.k0_half, Ko]
  field_simp

theorem HI_unique {f : ℝ → ℝ} {x y : ℝ} (h : HI f x) (h' : HI f y) : x = y := by rw [← h.2, ← h'.2]
theorem Ko_pos : 0 < Ko := by rw [Ko]; positivity

theorem one_mom (hz : 0 < z) (hq : q * z ^ 2 < 1) (i : ℕ) :
    HI (fun x => x ^ (2 * i) * exp (q * x ^ 2 / 2) * (oneM z).W x) ((oneM z).sg q i / Ko) := single hz hq i

/-- What the parameters of a pair satisfy. -/
structure Par (z p L h D : ℝ) : Prop where
  z0 : 0 < z
  p0 : 0 < p
  p1 : p < 1
  L0 : 0 < L
  D0 : 0 < D
  h0 : 0 < h
  hL : L ^ 2 = (1 - z ^ 2) / (1 - p)
  hh : z ^ 2 - p = h * D

theorem Par.lt (P : Par z p L h D) : p < z ^ 2 := by have := P.hh; have := mul_pos P.h0 P.D0; linarith
theorem Par.qp (P : Par z p L h D) (q0 : 0 ≤ q) (hq : q * z ^ 2 < 1) : q * p < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left P.lt.le q0) hq

theorem sgP_eq (P : Par z p L h D) (q0 : 0 ≤ q) (hq : q * z ^ 2 < 1) : ∀ i, sgP z p L h q i = (L * gz z q i - gz √p q i) / D := by
  have hE := P.qp q0 hq
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p1 := P.p1
  have A0 : 0 < 1 - q * z ^ 2 := by linarith
  have E0 : 0 < 1 - q * p := by linarith
  have P0 : 0 < 1 - p := by linarith
  have sp := sq_sqrt P.p0.le
  intro i
  induction i with
  | zero =>
    have a := sqrt_pos.2 A0; have e := sqrt_pos.2 E0
    have a2 := sq_sqrt A0.le; have e2 := sq_sqrt E0.le
    have hL := P.hL; have hh := P.hh
    simp only [sgP, gz, sp, pow_zero, Nat.mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, mul_one]
    generalize √(1 - q * z ^ 2) = α at *
    generalize √(1 - q * p) = ε at *
    rw [← a2, ← e2, div_eq_div_iff (by positivity) D0.ne']
    have k : (1 - p) * (L ^ 2 * ε ^ 2 - α ^ 2) = (q - 1) * (h * D) := by
      rw [hL, a2, e2, ← hh]; field_simp; ring
    have k2 : (L * (k0 / α) - k0 / ε) * (α ^ 2 * ε ^ 2 * (1 - p) * (L / α + 1 / ε)) = k0 * ((1 - p) * (L ^ 2 * ε ^ 2 - α ^ 2)) := by field_simp; ring
    rw [k2, k]; ring
  | succ i ih =>
    have hh := P.hh
    rw [sgP, ih, gz_step, gz_step, df_odd, sp]
    have e2 : k0 * ((2 * i + 1) * (2 * i - 1)‼ : ℕ) * (p / (1 - q * p)) ^ i / √(1 - q * p) = (2 * i + 1) * gz √p q i := by
      rw [gz, sp]; push_cast; ring
    rw [e2]
    have e3 : h / ((1 - q * z ^ 2) * (1 - q * p)) = (z ^ 2 / (1 - q * z ^ 2) - p / (1 - q * p)) / D := by
      have : z ^ 2 / (1 - q * z ^ 2) - p / (1 - q * p) = (z ^ 2 - p) / ((1 - q * z ^ 2) * (1 - q * p)) := by
        rw [div_sub_div _ _ A0.ne' E0.ne']; congr 1; ring
      rw [this, hh]; field_simp
    rw [mul_div_assoc _ h, e3]; ring

theorem pair_mom (P : Par z p L h D) (q0 : 0 ≤ q) (hq : q * z ^ 2 < 1) (i : ℕ) :
    HI (fun x => x ^ (2 * i) * exp (q * x ^ 2 / 2) * (pairM z p L h D).W x) ((pairM z p L h D).sg q i / Ko) := by
  have a := (single P.z0 hq i).mul L
  have b := single (z := √p) (sqrt_pos.2 P.p0) (by rw [sq_sqrt P.p0.le]; exact P.qp q0 hq) i
  have k := (a.sub b).mul (1 / D)
  have e : (pairM z p L h D).sg q i / Ko = 1 / D * (L * (gz z q i / Ko) - gz √p q i / Ko) := by
    change sgP z p L h q i / Ko = _
    rw [sgP_eq P q0 hq]; ring
  rw [e]
  refine k.congr fun x _ => ?_
  simp only [pairM]; rw [sq_sqrt P.p0.le]; ring

/-- `-W ≤ H e^(-x²/2p) (1 - x²/X)`. -/
theorem neg_W (P : Par z p L h D) (x : ℝ) : -(pairM z p L h D).W x ≤ HP z p L h * exp (-x ^ 2 / (2 * p)) * (1 - x ^ 2 / XP z p L h) := by
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p1 := P.p1; have p0 := P.p0; have h0 := P.h0
  have P0 : 0 < 1 - p := by linarith
  have d0 := sqrt_pos.2 p0
  have sp := sq_sqrt p0.le
  have hz : z ^ 2 = p + h * D := by linarith [P.hh]
  have e1 : exp (-x ^ 2 / (2 * z ^ 2)) = exp (-x ^ 2 / (2 * p)) * exp (x ^ 2 * (h * D) / (2 * p * z ^ 2)) := by
    rw [← exp_add]; congr 1; rw [show h * D = z ^ 2 - p by linarith]; field_simp; ring
  have e2 := add_one_le_exp (x ^ 2 * (h * D) / (2 * p * z ^ 2))
  have p' := exp_pos (-x ^ 2 / (2 * p))
  have e3 : HP z p L h * (1 - x ^ 2 / XP z p L h) = (1 / √p - L / z) / D - L / z * (x ^ 2 * h / (2 * p * z ^ 2)) := by
    have a : (1 / √p - L / z) / D = HP z p L h := by
      have : (z - √p * L) * (z + √p * L) * (1 - p) = h * D := by
        have : (z - √p * L) * (z + √p * L) = z ^ 2 - √p ^ 2 * L ^ 2 := by ring
        rw [this, sp, P.hL, ← P.hh]; field_simp; ring
      rw [HP, div_sub_div _ _ d0.ne' z0.ne', div_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination √p * z * this
    have b : HP z p L h / XP z p L h = L / z * (h / (2 * p * z ^ 2)) := by
      have : HP z p L h ≠ 0 := by rw [HP]; positivity
      rw [XP]; field_simp
    rw [a, mul_sub, mul_one, mul_div_left_comm, b]; ring
  have e4 : -(pairM z p L h D).W x = exp (-x ^ 2 / (2 * p)) * ((1 / √p - L / z * exp (x ^ 2 * (h * D) / (2 * p * z ^ 2))) / D) := by
    simp only [pairM]; rw [e1]; ring
  rw [e4, show HP z p L h * exp (-x ^ 2 / (2 * p)) * (1 - x ^ 2 / XP z p L h) = HP z p L h * (1 - x ^ 2 / XP z p L h) * exp (-x ^ 2 / (2 * p)) by ring, e3, mul_comm (exp (-x ^ 2 / (2 * p)))]
  refine mul_le_mul_of_nonneg_right ?_ p'.le
  rw [show (1 / √p - L / z) / D - L / z * (x ^ 2 * h / (2 * p * z ^ 2)) = (1 / √p - L / z * (x ^ 2 * (h * D) / (2 * p * z ^ 2) + 1)) / D by field_simp; ring]
  gcongr

theorem Par.HP0 (P : Par z p L h D) : 0 < HP z p L h := by
  have z0 := P.z0; have L0 := P.L0; have p0 := P.p0; have h0 := P.h0; have P0 : 0 < 1 - p := by linarith [P.p1]
  rw [HP]; positivity
theorem Par.XP0 (P : Par z p L h D) : 0 < XP z p L h := by
  have z0 := P.z0; have L0 := P.L0; have p0 := P.p0; have h0 := P.h0; have := P.HP0
  rw [XP]; positivity

theorem W_pos (P : Par z p L h D) {x : ℝ} (hx : XP z p L h ≤ x ^ 2) : 0 ≤ (pairM z p L h D).W x := by
  have k := neg_W P x
  have : HP z p L h * exp (-x ^ 2 / (2 * p)) * (1 - x ^ 2 / XP z p L h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.HP0.le (exp_pos _).le) (by rw [sub_nonpos, one_le_div P.XP0]; exact hx)
  linarith

theorem W_cont (z p L h D : ℝ) : Continuous (pairM z p L h D).W := by simp only [pairM]; fun_prop

theorem neg_part (P : Par z p L h D) (q0 : 0 ≤ q) (hq : q * z ^ 2 < 1) (i : ℕ) :
    IntegrableOn (fun x => x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-(pairM z p L h D).W x)) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-(pairM z p L h D).W x)) ≤ (pairM z p L h D).ng q i := by
  have X0 := P.XP0; have H0 := P.HP0; have p0 := P.p0
  set X := XP z p L h with hX
  set H := HP z p L h with hH
  set g : ℝ → ℝ := (Set.Ioc 0 √X).indicator fun x => H * (x ^ (2 * i) - x ^ (2 * i + 2) / X) with hg
  have sX := sq_sqrt X0.le
  have s0 := sqrt_pos.2 X0
  have hcont : Continuous fun x : ℝ => H * (x ^ (2 * i) - x ^ (2 * i + 2) / X) := by fun_prop
  have gi : IntegrableOn g (Set.Ioi 0) := by
    exact ((integrable_indicator_iff measurableSet_Ioc).2 hcont.integrableOn_Ioc).integrableOn
  have hle (x : ℝ) (hx : 0 < x) : x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-(pairM z p L h D).W x) ≤ g x := by
    rcases le_or_gt x √X with h' | h'
    · rw [hg, Set.indicator_of_mem (show x ∈ Set.Ioc 0 √X from ⟨hx, h'⟩)]
      have x2 : x ^ 2 ≤ X := by rw [← sX]; exact pow_le_pow_left₀ hx.le h' 2
      have t0 : 0 ≤ 1 - x ^ 2 / X := by rw [sub_nonneg, div_le_one X0]; exact x2
      have k : max 0 (-(pairM z p L h D).W x) ≤ H * exp (-x ^ 2 / (2 * p)) * (1 - x ^ 2 / X) := max_le (by positivity) (neg_W P x)
      have e : exp (q * x ^ 2 / 2) * exp (-x ^ 2 / (2 * p)) ≤ 1 := by
        rw [← exp_add, exp_le_one_iff]
        have : q ≤ 1 / p := by rw [le_div_iff₀ p0]; exact (P.qp q0 hq).le
        have := mul_le_mul_of_nonneg_right this (sq_nonneg x)
        have e : -x ^ 2 / (2 * p) = -(1 / p * x ^ 2) / 2 := by field_simp
        rw [e]; linarith
      calc _ ≤ x ^ (2 * i) * exp (q * x ^ 2 / 2) * (H * exp (-x ^ 2 / (2 * p)) * (1 - x ^ 2 / X)) := mul_le_mul_of_nonneg_left k (by positivity)
        _ = (exp (q * x ^ 2 / 2) * exp (-x ^ 2 / (2 * p))) * (x ^ (2 * i) * H * (1 - x ^ 2 / X)) := by ring
        _ ≤ 1 * (x ^ (2 * i) * H * (1 - x ^ 2 / X)) := mul_le_mul_of_nonneg_right e (by positivity)
        _ = _ := by ring
    · rw [hg, Set.indicator_of_notMem (fun k : x ∈ Set.Ioc 0 √X => absurd k.2 (not_le.2 h')), max_eq_left, mul_zero]
      have := W_pos P (x := x) (by rw [← hX, ← sX]; exact pow_le_pow_left₀ s0.le h'.le 2)
      linarith
  have fi : IntegrableOn (fun x => x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-(pairM z p L h D).W x)) (Set.Ioi 0) := by
    refine Integrable.mono' gi ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    · have := W_cont z p L h D
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · have hx' : (0 : ℝ) < x := hx
      rw [norm_of_nonneg (mul_nonneg (by positivity) (le_max_left _ _))]; exact hle x hx'
  refine ⟨fi, ?_⟩
  have v : ∫ x in Set.Ioi (0 : ℝ), g x = H * (√X ^ (2 * i + 1) / (2 * i + 1) - √X ^ (2 * i + 3) / (2 * i + 3) / X) := by
    rw [hg, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le s0.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => x ^ (2 * i)).intervalIntegrable _ _) ((by fun_prop : Continuous fun x : ℝ => x ^ (2 * i + 2) / X).intervalIntegrable _ _),
      intervalIntegral.integral_div, integral_pow, integral_pow]
    rw [zero_pow (by omega), zero_pow (by omega)]; push_cast; ring
  have k : _ ≤ _ := setIntegral_mono_on fi gi measurableSet_Ioi fun x hx => hle x hx
  rw [v] at k
  refine (mul_le_mul_of_nonneg_left k Ko_pos.le).trans (le_of_eq ?_)
  change _ = ngP z p L h q i
  rw [ngP, ← hX, ← hH]
  have e1 : √X ^ (2 * i + 1) = X ^ i * √X := by rw [pow_succ, pow_mul, sX]
  have e3 : √X ^ (2 * i + 3) = X ^ i * X * √X := by rw [show 2 * i + 3 = 2 * (i + 1) + 1 by ring, pow_succ, pow_mul, sX, pow_succ]
  rw [e1, e3]; field_simp; ring

/-! ## The three weights -/

theorem pp_facts (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : 1 / 20 ≤ pp r ∧ pp r < 1 / 4 := by rw [pp]; constructor <;> linarith
theorem dd_sq (h2 : r ≤ 9 / 10) : dd r ^ 2 = pp r := sq_sqrt (by rw [pp]; linarith)

theorem parA (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : Par r (pp r) (2 * dd r) ((1 + r) / 2) (Dl r) := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  refine ⟨by linarith, by linarith, by linarith, ?_, by rw [Dl]; linarith, by linarith, ?_, by rw [pp, Dl]; ring⟩
  · have : 0 < dd r := sqrt_pos.2 (by linarith)
    linarith
  · rw [mul_pow, dd_sq h2, pp, eq_div_iff (by linarith)]; ring

theorem be_sq (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : (2 * be r) ^ 2 = (1 - (1 / 2) ^ 2) / (1 - pp r) := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  rw [be, ud, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_pow, div_pow, sq_sqrt (by linarith), sq_sqrt (by norm_num)]; ring
theorem be_pos (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : 0 < be r := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  have : 0 < √(1 - pp r) := sqrt_pos.2 (by linarith)
  have : 0 < √(3 / 4 : ℝ) := by positivity
  rw [be, ud]; positivity

theorem parT (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : Par (1 / 2) (pp r) (2 * be r) (1 / 4) (Dl r) := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  exact ⟨by norm_num, by linarith, by linarith, by linarith [be_pos h1 h2], by rw [Dl]; linarith, by norm_num, be_sq h1 h2, by rw [pp, Dl]; ring⟩

theorem XP_eq (P : Par z p L h D) : XP z p L h = 2 * √p * z ^ 2 / (L * (1 - p) * (z + √p * L)) := by
  have z0 := P.z0; have L0 := P.L0; have p0 := P.p0; have h0 := P.h0; have P0 : 0 < 1 - p := by linarith [P.p1]
  have d0 := sqrt_pos.2 p0
  rw [XP, HP, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [sq_sqrt p0.le]

theorem XA (h1 : 1 / 2 < r) (h2 : r ≤ 0.635) : XP r (pp r) (2 * dd r) ((1 + r) / 2) ≤ 0.51 := by
  have h2' : r ≤ 9 / 10 := by linarith
  have P := parA h1 h2'
  have d0 : 0 < dd r := by have := P.L0; linarith
  have : √(pp r) * (2 * dd r) = 1 - r := by have := dd_sq h2'; rw [dd] at *; rw [pp] at *; linarith
  rw [XP_eq P, this, show √(pp r) = dd r from rfl, pp, div_le_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))]
  have q : r ^ 2 ≤ 0.51 * ((1 + r) / 2) := by nlinarith
  have := mul_le_mul_of_nonneg_left q d0.le
  nlinarith

theorem XT (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : XP (1 / 2) (pp r) (2 * be r) (1 / 4) ≤ 0.51 := by
  have P := parT h1 h2
  obtain ⟨a, b⟩ := pp_facts h1 h2
  have L0 := P.L0
  have hL := P.hL
  have d0 := sqrt_pos.2 P.p0
  have d2 := sq_sqrt P.p0.le
  rw [XP_eq P]
  generalize 2 * be r = L at *
  generalize √(pp r) = d at *
  generalize pp r = p at *
  have P0 : 0 < 1 - p := by linarith
  rw [eq_div_iff P0.ne'] at hL
  have L1 : L ≤ 1 := by nlinarith
  have k : 3 / 4 ≤ L * (1 - p) := by nlinarith
  have d1 : d ≤ 1 / 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have e : L * (1 - p) * (1 / 2 + d * L) = L * (1 - p) / 2 + d * (L ^ 2 * (1 - p)) := by ring
  rw [e, hL]; nlinarith

/-- One weight: its moments and its sign. -/
def Good (M : Mo) : Prop :=
  (∀ q, 0 ≤ q → q * M.Z < 1 → ∀ i : ℕ,
    IntegrableOn (fun x : ℝ => x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x) = M.sg q i ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-M.W x)) ≤ M.ng q i) ∧
  ∀ x : ℝ, 0.51 ≤ x ^ 2 → 0 ≤ M.W x

theorem goodP (P : Par z p L h D) (hX : XP z p L h ≤ 0.51) : Good (pairM z p L h D) := by
  refine ⟨fun q q0 hq i => ?_, fun x hx => W_pos P (hX.trans hx)⟩
  have k := pair_mom P q0 hq i
  exact ⟨k.1, by rw [k.2, mul_div_cancel₀ _ Ko_pos.ne'], (neg_part P q0 hq i).2⟩

theorem oneW (hz : 0 < z) (x : ℝ) : 0 ≤ (oneM z).W x := mul_nonneg (by positivity) (exp_pos _).le

theorem goodO (hz : 0 < z) : Good (oneM z) := by
  refine ⟨fun q q0 hq i => ?_, fun x _ => oneW hz x⟩
  have k := one_mom hz hq i
  refine ⟨k.1, by rw [k.2, mul_div_cancel₀ _ Ko_pos.ne'], ?_⟩
  have e (x : ℝ) : max 0 (-(oneM z).W x) = 0 := max_eq_left (by linarith [oneW hz x])
  simp only [e, mul_zero, integral_zero]; exact le_rfl

theorem moment : Moment := by
  intro r h1 h2 M hM
  have : Good M := by
    rcases hM with ⟨h, rfl⟩ | rfl | rfl
    · exact goodP (parA h1 h2) (XA h1 h)
    · exact goodP (parT h1 h2) (XT h1 h2)
    · exact goodO (sqrt_pos.2 (by linarith [(pp_facts h1 h2).1]))
  exact this

end
end Every.Band.Dual
