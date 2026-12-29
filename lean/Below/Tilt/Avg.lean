import Below.Tilt.Main
import Band.Dual.Cert.Exp

/-! # From the tilt inequality to one inequality in `s = √B` and one coordinate `z = v_i²/s`

`gap > 0` for every `z` in `[0,1]` gives `δ > r B`. Tilt one half. -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual
noncomputable section
variable {n : ℕ}

/-! ## The functions, `a = z/2` -/

def Ls (s : ℝ) : ℝ := 1 + s / 2
def ms (s z : ℝ) : ℝ := Ls s + s * (1 + z / 2) / 2
def Xs (s z : ℝ) : ℝ := 1 + s / (1 + (z / 2) ^ 2)
def bz (c s z : ℝ) : ℝ := 1 - 3 * c * (1 + s * (2 + z / 2) / (1 + (z / 2) ^ 2))
def bu (c s : ℝ) : ℝ := 1 - 3 * c * (1 + 2 * s)
def bl (c s : ℝ) : ℝ := bu c s - 3 * c * s / 8
def lw (c s : ℝ) : ℝ := (1 + 4 * s / 5) * bl c s ^ 2 - 4 * c * bu c s * s ^ 2
def Hz (z : ℝ) : ℝ := 4 - 3 * Ai (z / 2)
/-- The dual norm over `∏ (1 + a_i²)`, one coordinate; `β` is the mean of `bz`. -/
def vz (c s β z : ℝ) : ℝ := (1 + s) * bz c s z ^ 2 + (Xs s z - (1 + s)) * bl c s ^ 2 - 2 * c * s ^ 2 * (wi (z / 2) * Hz z) * β + 9 * c ^ 2 * s ^ 2 * Di (z / 2) * (1 + s) +
  c ^ 2 * s ^ 3 * (wi (z / 2) * z) * (Hz z ^ 2 - 9 * Di (z / 2)) + 24 * c ^ 2 * (Xs s z ^ 3 - 3 * s ^ 2 * (1 + 4 * s / 5) * wi (z / 2) ^ 2 + 2 * s ^ 3 * z * wi (z / 2) ^ 3)
def uz (c s β z : ℝ) : ℝ := exp (1 / 4) * (vz c s β z - lw c s * z ^ 2 / 41)
def Ez (z : ℝ) : ℝ := (1 + z / 2) * (1 - 3 * (z / 2)) + 2 * (1 + z / 2) ^ 3 - 0.28 * (1 + z / 2) ^ 4
def fz (c s z : ℝ) : ℝ := Ls s + c * (3 * Ls s * (s * (1 + z / 2) / 2) - s ^ 2 * Ez z - 2 * ms s z * √(ms s z))
/-- The price of the change of sign over `s`; `t` is any upper bound. -/
def ts1 (c s : ℝ) : ℝ := if c = 0 then 0 else 4 * √c * (0.7358 + 1.6241 * c + 1.3443 * c ^ 2) * exp ((s / 2 - 1) / (2 * c) + s ^ 2 / (24 * c ^ 2)) / s
def t0 (s : ℝ) : ℝ := √(Ls s) / (2 * (1 + √(Ls s)))
/-- The pairing with `f` minus the visible one, over `s`. -/
def dz (c s z : ℝ) : ℝ := t0 s + c * s * ((1 + z / 2) / 2 * (3 * t0 s - (1 + z / 2) / 2 * ((2 * √(ms s z) + √(Ls s)) / (√(ms s z) + √(Ls s)) ^ 2)) - Ez z) -
  s * ((1 + z / 2) * max 0 (3 * (z / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))
def Qs (s r : ℝ) : ℝ := 2 / 3 + r * s ^ 2
def gap (r R c s β z : ℝ) : ℝ := k0 * dz c s z - ts1 c s - k0 * fz c s z * (3 * r * s) / (2 * Qs s r) -
  √(r / (2 * R)) * (uz c s β z + R - (2 * (k0 * fz c s z) * (k0 * (Ls s * (1 - 2 * c * √(Ls s)))) - (k0 * (Ls s * (1 - 2 * c * √(Ls s)))) ^ 2) / Qs s r)

/-! ## One coordinate -/

theorem Ls_pos {s : ℝ} (h : 0 < s) : 1 < Ls s := by unfold Ls; linarith
theorem ms_pos {s z : ℝ} (h : 0 < s) (hz : 0 ≤ z) : 1 < ms s z := by
  have : 0 ≤ s * (1 + z / 2) / 2 := by positivity
  have := Ls_pos h; unfold ms; linarith

/-- The cancellation of the terms of order one. -/
theorem core {v y A s c : ℝ} (hv : 0 < v) (hy : 0 < y) (h1 : s = 2 * (v ^ 2 - 1)) (h2 : s * A = y ^ 2 - v ^ 2) (E : ℝ) :
    v ^ 2 + c * (3 * v ^ 2 * (s * A) - s ^ 2 * E - 2 * y ^ 2 * y) - v * (1 - 2 * c * v ^ 2) =
      s * (v / (2 * (1 + v)) + c * s * (A * (3 * (v / (2 * (1 + v))) - A * ((2 * y + v) / (y + v) ^ 2)) - E)) := by
  have a : v ^ 2 - v = s * (v / (2 * (1 + v))) := by rw [h1]; field_simp; ring
  have b : 3 * v ^ 2 * (y ^ 2 - v ^ 2) - 2 * y ^ 2 * y + 2 * v ^ 2 * v = (y ^ 2 - v ^ 2) * (3 * (v ^ 2 - v) - (y ^ 2 - v ^ 2) * ((2 * y + v) / (y + v) ^ 2)) := by field_simp; ring
  rw [← h2] at b
  linear_combination a + c * b + 3 * c * s * A * a

theorem Ai_eq (a : ℝ) : Ai a = 1 + 2 * a * (2 + a) / (1 + a ^ 2) := by unfold Ai; field_simp; ring
theorem wi_eq (a : ℝ) : wi a = 1 + 2 * a / (1 + a ^ 2) := by unfold wi; field_simp; ring
theorem wi_bd {a : ℝ} (h0 : 0 ≤ a) : 0 ≤ wi a ∧ wi a ≤ 2 := by
  unfold wi; refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - 1)]
theorem Hz_le {z : ℝ} (h0 : 0 ≤ z) : Hz z ≤ 1 := by
  unfold Hz; rw [Ai_eq]; have : 0 ≤ 2 * (z / 2) * (2 + z / 2) / (1 + (z / 2) ^ 2) := by positivity
  linarith
theorem wH_le {z : ℝ} (h0 : 0 ≤ z) : wi (z / 2) * Hz z ≤ 2 := by
  have h := wi_bd (show 0 ≤ z / 2 by positivity)
  have := mul_le_mul_of_nonneg_left (Hz_le h0) h.1; linarith
theorem Xs_bd {s z : ℝ} (hs : 0 ≤ s) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 1 + 4 * s / 5 ≤ Xs s z ∧ Xs s z ≤ 1 + s := by
  have : 1 + (z / 2) ^ 2 ≤ 5 / 4 := by nlinarith
  unfold Xs; constructor
  · have : s / (5 / 4) ≤ s / (1 + (z / 2) ^ 2) := div_le_div_of_nonneg_left hs (by positivity) this
    linarith
  · have : s / (1 + (z / 2) ^ 2) ≤ s := div_le_self hs (by nlinarith [sq_nonneg z])
    linarith
theorem bz_bd {c s z : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h0 : 0 ≤ z) (h1 : z ≤ 1) : bl c s ≤ bz c s z ∧ bz c s z ≤ bu c s := by
  have k1 : 2 ≤ (2 + z / 2) / (1 + (z / 2) ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have k2 : (2 + z / 2) / (1 + (z / 2) ^ 2) ≤ 17 / 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (z / 2 - 4 / 17)]
  have e : bz c s z = 1 - 3 * c * (1 + s * ((2 + z / 2) / (1 + (z / 2) ^ 2))) := by unfold bz; ring
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hs) hc
  have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k2 hs) hc
  rw [e]; unfold bl bu; constructor <;> linarith

/-- The tangent of `y³` in `y²`. -/
theorem cube_tan {Y y : ℝ} (hY : 0 < Y) (hy : 0 < y) : Y ^ 3 + 3 / 2 * Y * (y ^ 2 - Y ^ 2) ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (y - Y)) (show 0 ≤ y + Y / 2 by positivity)]

theorem log_one {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 4) : 1 + y ≤ exp (y - 2 / 5 * y ^ 2) := by
  have u0 : 0 ≤ y - 2 / 5 * y ^ 2 := by nlinarith
  have h := quadratic_le_exp_of_nonneg u0
  have : 0 ≤ y ^ 2 * (1 / 10 - 2 / 5 * y + 2 / 25 * y ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith

/-! ## The means -/

/-- The data: `v` a unit vector, `s = √B`, `z_i = v_i²/s`; the weights are `z_i²`. -/
structure Dat (v z : Fin n → ℝ) (s : ℝ) : Prop where
  s0 : 0 < s
  sB : s ^ 2 = B4 v
  vz : ∀ i, v i ^ 2 = s * z i
  z0 : ∀ i, 0 ≤ z i
  z1 : ∀ i, z i ≤ 1
  sz : s * ∑ i, z i = 1
  ss : ∑ i, z i ^ 2 = 1

theorem dat {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (hB : 0 < B4 v) : Dat v (fun i => v i ^ 2 / √(B4 v)) √(B4 v) := by
  have s0 := sqrt_pos.2 hB
  have s2 := sq_sqrt hB.le
  have ss : ∑ i, (v i ^ 2 / √(B4 v)) ^ 2 = 1 := by
    have : ∀ i, (v i ^ 2 / √(B4 v)) ^ 2 = v i ^ 4 / B4 v := fun i => by rw [div_pow, s2]; ring
    simp only [this]; rw [← sum_div]; exact div_self hB.ne'
  refine ⟨s0, s2, fun i => by field_simp, fun i => by positivity, fun i => ?_, ?_, ss⟩
  · have h : (v i ^ 2 / √(B4 v)) ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← ss]; exact single_le_sum (f := fun i => (v i ^ 2 / √(B4 v)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact le_of_sq_le_sq h zero_le_one
  · rw [← hv, mul_sum]; exact sum_congr rfl fun i _ => by field_simp

variable {v z : Fin n → ℝ} {s c : ℝ}

/-- `∑ v_i² (1 + z_i g_i) = ∑ z_i² (1 + s g_i)`. -/
theorem Dat.one (h : Dat v z s) (g : Fin n → ℝ) : ∑ i, v i ^ 2 * (1 + z i * g i) = ∑ i, z i ^ 2 * (1 + s * g i) := by
  have e1 : ∀ i, v i ^ 2 * (1 + z i * g i) = s * z i + s * (z i ^ 2 * g i) := fun i => by rw [h.vz]; ring
  have e2 : ∀ i, z i ^ 2 * (1 + s * g i) = z i ^ 2 + s * (z i ^ 2 * g i) := fun i => by ring
  simp only [e1, e2]; rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h.sz, h.ss]
theorem Dat.four (h : Dat v z s) (g : Fin n → ℝ) : ∑ i, v i ^ 4 * g i = s ^ 2 * ∑ i, z i ^ 2 * g i := by
  rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [show v i ^ 4 = (v i ^ 2) ^ 2 by ring, h.vz]; ring
theorem Dat.six (h : Dat v z s) (g : Fin n → ℝ) : ∑ i, v i ^ 6 * g i = s ^ 3 * ∑ i, z i ^ 2 * (z i * g i) := by
  rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [show v i ^ 6 = (v i ^ 2) ^ 3 by ring, h.vz]; ring
theorem Dat.const (h : Dat v z s) (k : ℝ) : ∑ i, z i ^ 2 * k = k := by rw [← sum_mul, h.ss, one_mul]

theorem Dat.L (h : Dat v z s) : LL v (fun i => z i / 2) = Ls s := by
  rw [LL, sum_congr rfl fun i _ => show v i ^ 2 * (1 + z i / 2) = v i ^ 2 * (1 + z i * (1 / 2)) by ring, h.one fun i => 1 / 2, h.const]; unfold Ls; ring
theorem Dat.M (h : Dat v z s) : MM v (fun i => z i / 2) = ∑ i, z i ^ 2 * ms s (z i) := by
  rw [MM, sum_congr rfl fun i _ => show v i ^ 2 * (1 + z i / 2) ^ 2 = v i ^ 2 * (1 + z i * (1 + z i / 4)) by ring, h.one fun i => 1 + z i / 4]
  exact sum_congr rfl fun i _ => by unfold ms Ls; ring
theorem Dat.X (h : Dat v z s) : ∑ i, v i ^ 2 * wi (z i / 2) = ∑ i, z i ^ 2 * Xs s (z i) := by
  rw [sum_congr rfl fun i _ => show v i ^ 2 * wi (z i / 2) = v i ^ 2 * (1 + z i * (1 / (1 + (z i / 2) ^ 2))) by rw [wi_eq]; ring, h.one fun i => 1 / (1 + (z i / 2) ^ 2)]
  exact sum_congr rfl fun i _ => by unfold Xs; ring
theorem Dat.b (h : Dat v z s) (c : ℝ) : 1 - 3 * c * ∑ i, v i ^ 2 * Ai (z i / 2) = ∑ i, z i ^ 2 * bz c s (z i) := by
  rw [sum_congr rfl fun i _ => show v i ^ 2 * Ai (z i / 2) = v i ^ 2 * (1 + z i * ((2 + z i / 2) / (1 + (z i / 2) ^ 2))) by rw [Ai_eq]; ring, h.one fun i => (2 + z i / 2) / (1 + (z i / 2) ^ 2),
    sum_congr rfl fun i _ => show z i ^ 2 * bz c s (z i) = z i ^ 2 * 1 - 3 * c * (z i ^ 2 * (1 + s * ((2 + z i / 2) / (1 + (z i / 2) ^ 2)))) by unfold bz; ring,
    sum_sub_distrib, h.const, ← mul_sum]

/-- The pairing. -/
theorem Dat.f (h : Dat v z s) (hc : 0 ≤ c) : ∑ i, z i ^ 2 * fz c s (z i) ≤
    lx c v (fun i => z i / 2) - c * (2 * √(MM v (fun i => z i / 2)) ^ 3 - 0.28 * ∑ i, v i ^ 4 * (1 + z i / 2) ^ 4) := by
  have hm : ∀ i, 0 < ms s (z i) := fun i => by linarith [ms_pos h.s0 (h.z0 i)]
  have M0 : 0 < MM v (fun i => z i / 2) := by
    rw [h.M]
    have : ∑ i, z i ^ 2 * 1 ≤ ∑ i, z i ^ 2 * ms s (z i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ms_pos h.s0 (h.z0 i)).le (sq_nonneg _)
    rw [h.const] at this; linarith
  set Y := √(MM v (fun i => z i / 2)) with hY
  have Y0 : 0 < Y := sqrt_pos.2 M0
  have Y2 : Y ^ 2 = ∑ i, z i ^ 2 * ms s (z i) := by rw [← h.M]; exact sq_sqrt M0.le
  have k : Y ^ 3 ≤ ∑ i, z i ^ 2 * (ms s (z i) * √(ms s (z i))) := by
    have : ∑ i, z i ^ 2 * (Y ^ 3 + 3 / 2 * Y * (ms s (z i) - Y ^ 2)) = Y ^ 3 := by
      have e : ∀ i, z i ^ 2 * (Y ^ 3 + 3 / 2 * Y * (ms s (z i) - Y ^ 2)) = z i ^ 2 * (Y ^ 3 - 3 / 2 * Y * Y ^ 2) + 3 / 2 * Y * (z i ^ 2 * ms s (z i)) := fun i => by ring
      simp only [e]; rw [sum_add_distrib, h.const, ← mul_sum, ← Y2]; ring
    rw [← this]; refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have q := cube_tan Y0 (sqrt_pos.2 (hm i))
    rw [sq_sqrt (hm i).le] at q
    refine q.trans_eq ?_
    rw [show √(ms s (z i)) ^ 3 = √(ms s (z i)) ^ 2 * √(ms s (z i)) by ring, sq_sqrt (hm i).le]
  have e1 : ∑ i, z i ^ 2 * fz c s (z i) = Ls s + c * (3 * Ls s * (∑ i, z i ^ 2 * ms s (z i) - Ls s) - s ^ 2 * ∑ i, z i ^ 2 * Ez (z i)) - 2 * c * ∑ i, z i ^ 2 * (ms s (z i) * √(ms s (z i))) := by
    have e : ∀ i, z i ^ 2 * fz c s (z i) = z i ^ 2 * (Ls s - 3 * c * Ls s ^ 2) + 3 * c * Ls s * (z i ^ 2 * ms s (z i)) - c * s ^ 2 * (z i ^ 2 * Ez (z i)) - 2 * c * (z i ^ 2 * (ms s (z i) * √(ms s (z i)))) := fun i => by
      have : s * (1 + z i / 2) / 2 = ms s (z i) - Ls s := by unfold ms; ring
      unfold fz; rw [this]; ring
    simp only [e]; rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, h.const, ← mul_sum, ← mul_sum, ← mul_sum]; ring
  have e2 : ∑ i, v i ^ 4 * ((1 + z i / 2) * (1 - 3 * (z i / 2)) + 2 * (1 + z i / 2) ^ 3) - 0.28 * ∑ i, v i ^ 4 * (1 + z i / 2) ^ 4 = s ^ 2 * ∑ i, z i ^ 2 * Ez (z i) := by
    rw [h.four, h.four, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by unfold Ez; ring
  have k2 := mul_le_mul_of_nonneg_left k hc
  rw [e1, lx, h.L, h.M, ← e2]; linarith

/-- The visible side. -/
theorem Dat.g (h : Dat v z s) (hc : 0 ≤ c) : gg c v (fun i => z i / 2) = ∑ i, z i ^ 2 * (k0 * (√(Ls s) * (1 - 2 * c * Ls s) + s ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) + s * ts1 c s) := by
  have e1 : qq v (fun i => z i / 2) = s ^ 2 * ∑ i, z i ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) := h.four _
  have e2 : tl c v (fun i => z i / 2) = s * ts1 c s := by
    unfold tl ts1; split_ifs with h0
    · ring
    · have s0 := h.s0
      rw [h.L, ← h.sB, mul_div_cancel₀ _ s0.ne']; congr 2
      have : 0 < c := lt_of_le_of_ne hc (Ne.symm h0)
      unfold Ls; field_simp; ring
  have L0 : 0 < Ls s := by linarith [Ls_pos h.s0]
  have e3 : √(Ls s) ^ 3 = Ls s * √(Ls s) := by rw [show √(Ls s) ^ 3 = √(Ls s) ^ 2 * √(Ls s) by ring, sq_sqrt L0.le]
  have e : ∀ i, z i ^ 2 * (k0 * (√(Ls s) * (1 - 2 * c * Ls s) + s ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) + s * ts1 c s) =
      z i ^ 2 * (k0 * (√(Ls s) * (1 - 2 * c * Ls s)) + s * ts1 c s) + k0 * s ^ 2 * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s))) * (z i ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1))) := fun i => by ring
  simp only [e]; rw [sum_add_distrib, h.const, ← mul_sum, gg, e1, e2, h.L, e3]; ring

set_option maxHeartbeats 1600000 in
/-- The dual norm. -/
theorem Dat.u (h : Dat v z s) (hc : 0 ≤ c) (hb : 0 ≤ bl c s) (hw : 0 ≤ lw c s) : ∃ β, bl c s ≤ β ∧ β ≤ bu c s ∧ UU c v (fun i => z i / 2) ≤ ∑ i, z i ^ 2 * uz c s β (z i) := by
  have s0 := h.s0
  set β := ∑ i, z i ^ 2 * bz c s (z i) with hβ
  have bd := fun i => bz_bd hc s0.le (h.z0 i) (h.z1 i)
  have b1 : bl c s ≤ β := by rw [← h.const (bl c s)]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bd i).1 (sq_nonneg _)
  have b2 : β ≤ bu c s := by rw [← h.const (bu c s)]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bd i).2 (sq_nonneg _)
  have β0 := hb.trans b1
  refine ⟨β, b1, b2, ?_⟩
  have xd := fun i => Xs_bd s0.le (h.z0 i) (h.z1 i)
  have w0 := fun i => wi_bd (show 0 ≤ z i / 2 by have := h.z0 i; positivity)
  set χ := ∑ i, z i ^ 2 * Xs s (z i) with hχ
  have x1 : 1 + 4 * s / 5 ≤ χ := by rw [← h.const (1 + 4 * s / 5)]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (xd i).1 (sq_nonneg _)
  have x2 : χ ≤ 1 + s := by rw [← h.const (1 + s)]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (xd i).2 (sq_nonneg _)
  have D0 : ∀ a, 0 ≤ Di a := fun a => sq_nonneg _
  -- the two factors
  set P := ∏ i, (1 + (z i / 2) ^ 2) with hP
  set V := UU c v (fun i => z i / 2) / P with hV
  have P0 : 0 < P := prod_pos fun i _ => by positivity
  have eU : UU c v (fun i => z i / 2) = P * V := by rw [hV]; field_simp
  have V1 : V = ∑ i, v i ^ 2 * wi (z i / 2) * ((β - c * v i ^ 2 * Hz (z i)) ^ 2 + 9 * c ^ 2 * (∑ j, v j ^ 4 * Di (z j / 2) - v i ^ 4 * Di (z i / 2))) +
      24 * c ^ 2 * (χ ^ 3 - 3 * χ * ∑ i, (v i ^ 2 * wi (z i / 2)) ^ 2 + 2 * ∑ i, (v i ^ 2 * wi (z i / 2)) ^ 3) := by
    rw [hV, UU, h.X, h.b, mul_div_cancel_left₀ _ P0.ne']; rfl
  have e3 := (es_all (fun i => v i ^ 2 * wi (z i / 2)) univ).2.2
  rw [h.X] at e3
  have e30 : 0 ≤ es 3 (fun i => v i ^ 2 * wi (z i / 2)) univ := sum_nonneg fun S _ => prod_nonneg fun i _ => mul_nonneg (sq_nonneg _) (w0 i).1
  -- expansion
  have V2 : V = χ * β ^ 2 - 2 * c * s ^ 2 * β * ∑ i, z i ^ 2 * (wi (z i / 2) * Hz (z i)) + 9 * c ^ 2 * s ^ 2 * χ * ∑ i, z i ^ 2 * Di (z i / 2) +
      c ^ 2 * s ^ 3 * ∑ i, z i ^ 2 * (z i * (wi (z i / 2) * (Hz (z i) ^ 2 - 9 * Di (z i / 2)))) +
      24 * c ^ 2 * (χ ^ 3 - 3 * χ * (s ^ 2 * ∑ i, z i ^ 2 * wi (z i / 2) ^ 2) + 2 * (s ^ 3 * ∑ i, z i ^ 2 * (z i * wi (z i / 2) ^ 3))) := by
    rw [V1, ← h.four fun i => wi (z i / 2) ^ 2, ← h.six fun i => wi (z i / 2) ^ 3, sum_congr rfl fun i _ => show (v i ^ 2 * wi (z i / 2)) ^ 2 = v i ^ 4 * wi (z i / 2) ^ 2 by ring,
      sum_congr rfl fun i _ => show (v i ^ 2 * wi (z i / 2)) ^ 3 = v i ^ 6 * wi (z i / 2) ^ 3 by ring]
    congr 1
    have a4 := h.four fun i => wi (z i / 2) * Hz (z i)
    have aD := h.four fun i => Di (z i / 2)
    have a6 := h.six fun i => wi (z i / 2) * (Hz (z i) ^ 2 - 9 * Di (z i / 2))
    set DD := ∑ j, v j ^ 4 * Di (z j / 2) with hDD
    have e : ∀ i, v i ^ 2 * wi (z i / 2) * ((β - c * v i ^ 2 * Hz (z i)) ^ 2 + 9 * c ^ 2 * (DD - v i ^ 4 * Di (z i / 2))) =
        (β ^ 2 + 9 * c ^ 2 * DD) * (v i ^ 2 * wi (z i / 2)) - 2 * c * β * (v i ^ 4 * (wi (z i / 2) * Hz (z i))) + c ^ 2 * (v i ^ 6 * (wi (z i / 2) * (Hz (z i) ^ 2 - 9 * Di (z i / 2)))) := fun i => by ring
    simp only [e]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h.X, a4, a6, aD]; ring
  -- lower bound
  have wH : ∑ i, z i ^ 2 * (wi (z i / 2) * Hz (z i)) ≤ 2 := by
    refine (sum_le_sum fun i _ => ?_).trans_eq (h.const 2)
    exact mul_le_mul_of_nonneg_left (wH_le (h.z0 i)) (sq_nonneg _)
  have V3 : lw c s ≤ V := by
    have k1 : χ * β ^ 2 - 2 * c * s ^ 2 * β * ∑ i, z i ^ 2 * (wi (z i / 2) * Hz (z i)) ≤ V := by
      have a4 := h.four fun i => wi (z i / 2) * Hz (z i)
      have l : ∑ i, (β ^ 2 * (v i ^ 2 * wi (z i / 2)) - 2 * c * β * (v i ^ 4 * (wi (z i / 2) * Hz (z i)))) ≤
          ∑ i, v i ^ 2 * wi (z i / 2) * ((β - c * v i ^ 2 * Hz (z i)) ^ 2 + 9 * c ^ 2 * (∑ j, v j ^ 4 * Di (z j / 2) - v i ^ 4 * Di (z i / 2))) := sum_le_sum fun i _ => by
        have q1 : 0 ≤ ∑ j, v j ^ 4 * Di (z j / 2) - v i ^ 4 * Di (z i / 2) := sub_nonneg.2 (single_le_sum (f := fun j => v j ^ 4 * Di (z j / 2)) (fun j _ => mul_nonneg (by positivity) (D0 _)) (mem_univ i))
        have q2 : 0 ≤ v i ^ 2 * wi (z i / 2) := mul_nonneg (sq_nonneg _) (w0 i).1
        have q3 := mul_nonneg q2 (add_nonneg (sq_nonneg (c * v i ^ 2 * Hz (z i))) (mul_nonneg (show 0 ≤ 9 * c ^ 2 by positivity) q1))
        linarith
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h.X, a4] at l
      have q4 := mul_nonneg (show 0 ≤ 24 * c ^ 2 by positivity) (show 0 ≤ 6 * es 3 (fun i => v i ^ 2 * wi (z i / 2)) univ by positivity)
      rw [e3] at q4
      rw [V1]; linarith
    refine le_trans ?_ k1
    have a1 : (1 + 4 * s / 5) * bl c s ^ 2 ≤ χ * β ^ 2 := mul_le_mul x1 (pow_le_pow_left₀ hb b1 2) (sq_nonneg _) (by linarith)
    have a2 : 2 * c * s ^ 2 * β * ∑ i, z i ^ 2 * (wi (z i / 2) * Hz (z i)) ≤ 2 * c * s ^ 2 * β * 2 := mul_le_mul_of_nonneg_left wH (by positivity)
    have a3 : 2 * c * s ^ 2 * β * 2 ≤ 2 * c * s ^ 2 * bu c s * 2 := by gcongr
    unfold lw; linarith
  -- upper bound
  have V4 : V ≤ ∑ i, z i ^ 2 * Tilt.vz c s β (z i) := by
    have a1 : χ * β ^ 2 ≤ (1 + s) * ∑ i, z i ^ 2 * bz c s (z i) ^ 2 + (χ - (1 + s)) * bl c s ^ 2 := by
      have j : β ^ 2 ≤ ∑ i, z i ^ 2 * bz c s (z i) ^ 2 := by
        have : ∑ i, z i ^ 2 * (β ^ 2 + 2 * β * (bz c s (z i) - β)) = β ^ 2 := by
          have e : ∀ i, z i ^ 2 * (β ^ 2 + 2 * β * (bz c s (z i) - β)) = z i ^ 2 * (β ^ 2 - 2 * β * β) + 2 * β * (z i ^ 2 * bz c s (z i)) := fun i => by ring
          simp only [e]; rw [sum_add_distrib, h.const, ← mul_sum, ← hβ]; ring
        rw [← this]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (bz c s (z i) - β)]) (sq_nonneg _)
      have j1 := mul_le_mul_of_nonneg_left j (show 0 ≤ 1 + s by linarith)
      have j2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb b1 2) (show 0 ≤ 1 + s - χ by linarith)
      linarith
    have a2 : 9 * c ^ 2 * s ^ 2 * χ * ∑ i, z i ^ 2 * Di (z i / 2) ≤ 9 * c ^ 2 * s ^ 2 * (1 + s) * ∑ i, z i ^ 2 * Di (z i / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x2 (by positivity)) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (D0 _))
    have a3 : χ ^ 3 ≤ ∑ i, z i ^ 2 * Xs s (z i) ^ 3 := by
      have : ∑ i, z i ^ 2 * (χ ^ 3 + 3 * χ ^ 2 * (Xs s (z i) - χ)) = χ ^ 3 := by
        have e : ∀ i, z i ^ 2 * (χ ^ 3 + 3 * χ ^ 2 * (Xs s (z i) - χ)) = z i ^ 2 * (χ ^ 3 - 3 * χ ^ 2 * χ) + 3 * χ ^ 2 * (z i ^ 2 * Xs s (z i)) := fun i => by ring
        simp only [e]; rw [sum_add_distrib, h.const, ← mul_sum, ← hχ]; ring
      rw [← this]; refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : 0 ≤ (Xs s (z i) - χ) ^ 2 * (Xs s (z i) + 2 * χ) := mul_nonneg (sq_nonneg _) (by linarith [(xd i).1])
      linarith [show (Xs s (z i) - χ) ^ 2 * (Xs s (z i) + 2 * χ) = Xs s (z i) ^ 3 - (χ ^ 3 + 3 * χ ^ 2 * (Xs s (z i) - χ)) by ring]
    have a4 : (1 + 4 * s / 5) * (s ^ 2 * ∑ i, z i ^ 2 * wi (z i / 2) ^ 2) ≤ χ * (s ^ 2 * ∑ i, z i ^ 2 * wi (z i / 2) ^ 2) :=
      mul_le_mul_of_nonneg_right x1 (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => by positivity))
    have c2 : 0 ≤ 24 * c ^ 2 := by positivity
    have a5 := mul_le_mul_of_nonneg_left a3 c2
    have a6 := mul_le_mul_of_nonneg_left a4 c2
    have e : ∑ i, z i ^ 2 * Tilt.vz c s β (z i) = (1 + s) * ∑ i, z i ^ 2 * bz c s (z i) ^ 2 + (χ - (1 + s)) * bl c s ^ 2 - 2 * c * s ^ 2 * β * ∑ i, z i ^ 2 * (wi (z i / 2) * Hz (z i)) +
        9 * c ^ 2 * s ^ 2 * (1 + s) * ∑ i, z i ^ 2 * Di (z i / 2) + c ^ 2 * s ^ 3 * ∑ i, z i ^ 2 * (z i * (wi (z i / 2) * (Hz (z i) ^ 2 - 9 * Di (z i / 2)))) +
        24 * c ^ 2 * (∑ i, z i ^ 2 * Xs s (z i) ^ 3) - 72 * c ^ 2 * ((1 + 4 * s / 5) * (s ^ 2 * ∑ i, z i ^ 2 * wi (z i / 2) ^ 2)) + 48 * c ^ 2 * (s ^ 3 * ∑ i, z i ^ 2 * (z i * wi (z i / 2) ^ 3)) := by
      have e : ∀ i, z i ^ 2 * Tilt.vz c s β (z i) = (1 + s) * (z i ^ 2 * bz c s (z i) ^ 2) + bl c s ^ 2 * (z i ^ 2 * Xs s (z i)) + z i ^ 2 * (-(1 + s) * bl c s ^ 2) - 2 * c * s ^ 2 * β * (z i ^ 2 * (wi (z i / 2) * Hz (z i))) +
          9 * c ^ 2 * s ^ 2 * (1 + s) * (z i ^ 2 * Di (z i / 2)) + c ^ 2 * s ^ 3 * (z i ^ 2 * (z i * (wi (z i / 2) * (Hz (z i) ^ 2 - 9 * Di (z i / 2))))) +
          24 * c ^ 2 * (z i ^ 2 * Xs s (z i) ^ 3) - 72 * c ^ 2 * (1 + 4 * s / 5) * s ^ 2 * (z i ^ 2 * wi (z i / 2) ^ 2) + 48 * c ^ 2 * s ^ 3 * (z i ^ 2 * (z i * wi (z i / 2) ^ 3)) := fun i => by unfold Tilt.vz; ring
      simp only [e]; simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; rw [h.const, ← hχ]; ring
    rw [V2, e]; linarith
  -- the product
  have hz2 : ∑ i, z i ^ 2 * z i ^ 2 ≤ 1 := by
    rw [← h.const 1]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_one₀ (h.z0 i) (h.z1 i)) (sq_nonneg _)
  set t := ∑ i, z i ^ 2 * z i ^ 2 with ht
  have t0 : 0 ≤ t := sum_nonneg fun i _ => by positivity
  have P1 : P ≤ exp (1 / 4) * (1 - t / 41) := by
    have k : P ≤ ∏ i, exp ((z i / 2) ^ 2 - 2 / 5 * ((z i / 2) ^ 2) ^ 2) := prod_le_prod₀ (fun i _ => by positivity) fun i _ => log_one (sq_nonneg _) (by nlinarith [h.z0 i, h.z1 i])
    have e : ∑ i, ((z i / 2) ^ 2 - 2 / 5 * ((z i / 2) ^ 2) ^ 2) = 1 / 4 + -(t / 40) := by
      have : ∀ i, (z i / 2) ^ 2 - 2 / 5 * ((z i / 2) ^ 2) ^ 2 = 1 / 4 * z i ^ 2 - 1 / 40 * (z i ^ 2 * z i ^ 2) := fun i => by ring
      simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h.ss]; ring
    rw [← exp_sum, e, exp_add] at k
    refine k.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have := Every.Band.Dual.Cert.exp_two (show 0 ≤ t / 40 by positivity)
    nlinarith
  have hV0 := hw.trans V3
  have e : ∑ i, z i ^ 2 * uz c s β (z i) = exp (1 / 4) * (∑ i, z i ^ 2 * Tilt.vz c s β (z i) - lw c s * t / 41) := by
    rw [ht, mul_sum, sum_div, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun i _ => by unfold uz; ring
  rw [eU, e]
  refine (mul_le_mul_of_nonneg_right P1 hV0).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have := mul_le_mul_of_nonneg_right V3 t0
  linarith

/-! ## The conclusion -/

theorem delta_of_gap {α v : Fin n → ℝ} {x r R c : ℝ} (ha : Strict α) (h1 : ∀ i, coeff (sgn α) {i} = x * v i) (hv : ∑ i, v i ^ 2 = 1) (hx : k0 ≤ x) (hB : 0 < B4 v)
    (hc : 0 ≤ c) (hs : c = 0 ∨ √(B4 v) ≤ 0.28) (hr : 0 < r) (hr1 : r * √(B4 v) ^ 2 ≤ 1) (hR : 0 < R) (hb : 0 ≤ bl c √(B4 v)) (hw : 0 ≤ lw c √(B4 v)) (hF : 0 ≤ 1 - 2 * c * √(Ls √(B4 v)))
    (hf : ∀ z, 0 ≤ z → z ≤ 1 → 0 < fz c √(B4 v) z)
    (hg : ∀ β, bl c √(B4 v) ≤ β → β ≤ bu c √(B4 v) → ∀ z, 0 ≤ z → z ≤ 1 → 0 < gap r R c √(B4 v) β z) : r * √(B4 v) ^ 2 < dl α := by
  by_contra hD; push Not at hD
  have h := dat hv hB
  have kp := k0_gt
  set s := √(B4 v) with hs'
  set z : Fin n → ℝ := fun i => v i ^ 2 / s with hz
  have s0 := h.s0
  have ea : (fun i => z i / 2) = fun i => v i ^ 2 / (2 * s) := by funext i; simp only [hz]; ring
  have hA : ∀ i, 0 ≤ z i / 2 ∧ z i / 2 ≤ 1 / 2 := fun i => ⟨by have := h.z0 i; positivity, by linarith [h.z1 i]⟩
  obtain ⟨Y, hY1, hY2⟩ : ∃ Y, (Ex fun y => |lin (fun i => v i * (1 + z i / 2)) y| ^ 3) ≤ k0 * Y ∧
      c * Y ≤ c * (2 * √(MM v (fun i => z i / 2)) ^ 3 - 0.28 * ∑ i, v i ^ 4 * (1 + z i / 2) ^ 4) := by
    rcases hs with h0 | h0
    · refine ⟨(Ex fun y => |lin (fun i => v i * (1 + z i / 2)) y| ^ 3) / k0, ?_, by rw [h0]; simp⟩
      rw [mul_div_cancel₀ _ (by linarith)]
    · refine ⟨2 * √(MM v (fun i => z i / 2)) ^ 3 - 0.28 * ∑ i, v i ^ 4 * (1 + z i / 2) ^ 4, ?_, le_rfl⟩
      have := third_gain n v hv hB h0
      simp only [← hs'] at this
      have e : ∀ i, z i / 2 = v i ^ 2 / (2 * s) := fun i => congrFun ea i
      simp only [e]; exact this
  have Y0 : 0 ≤ Y := by
    have : 0 ≤ k0 * Y := (Ex_nonneg fun y => by positivity).trans hY1
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have F1 : ∑ i, z i ^ 2 * fz c s (z i) ≤ ff c Y v (fun i => z i / 2) := (h.f hc).trans (by unfold ff; linarith)
  have F0 : 0 ≤ ∑ i, z i ^ 2 * fz c s (z i) := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hf _ (h.z0 i) (h.z1 i)).le
  have hff := F0.trans F1
  have hlx : 0 ≤ lx c v (fun i => z i / 2) := by have := mul_nonneg hc Y0; unfold ff at hff; linarith
  obtain ⟨t1, t2⟩ := tilt_ineq n α v (fun i => z i / 2) c x Y (r * s ^ 2) ha h1 hv hx hA hc hY1 hlx hff hD
  obtain ⟨β, b1, b2, hU⟩ := h.u hc hb hw
  have hG := h.g hc
  have key : 0 < ∑ i, z i ^ 2 * gap r R c s β (z i) := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hg β b1 b2 _ (h.z0 i) (h.z1 i)).le) fun h0 => ?_
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg (z i)) (hg β b1 b2 _ (h.z0 i) (h.z1 i)).le).1 h0.symm
    have h3 : ∀ i ∈ univ, z i ^ 2 = 0 := fun i hi => (mul_eq_zero.1 (h2 i hi)).resolve_right (hg β b1 b2 _ (h.z0 i) (h.z1 i)).ne'
    have := h.ss; rw [sum_eq_zero h3] at this; norm_num at this
  set Q := Qs s r with hQ
  have eQ : 2 / 3 + r * s ^ 2 = Q := rfl
  have Q0 : 0 < Q := by rw [← eQ]; positivity
  rw [eQ] at t1 t2
  set Φ := k0 * ff c Y v (fun i => z i / 2) with hΦ
  set Φ0 := k0 * ∑ i, z i ^ 2 * fz c s (z i) with hΦ0
  set S := k0 * (Ls s * (1 - 2 * c * √(Ls s))) with hS
  have S0 : 0 ≤ S := mul_nonneg (by linarith) (mul_nonneg (by linarith [Ls_pos s0]) hF)
  have Φ1 : Φ0 ≤ Φ := mul_le_mul_of_nonneg_left F1 (by linarith)
  set τ := √(r / (2 * R)) with hτ
  have τ0 : 0 ≤ τ := sqrt_nonneg _
  have τ2 : τ ^ 2 = r / (2 * R) := sq_sqrt (by positivity)
  -- the tangent of the root
  have T1 : √(2 * (r * s ^ 2) * (UU c v (fun i => z i / 2) - Φ ^ 2 / Q)) ≤ τ * s * (UU c v (fun i => z i / 2) - Φ ^ 2 / Q + R) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    generalize UU c v (fun i => z i / 2) - Φ ^ 2 / Q = X at *
    have e : (τ * s * (X + R)) ^ 2 = r * s ^ 2 * ((X + R) ^ 2 / (2 * R)) := by rw [mul_pow, mul_pow, τ2]; ring
    have k : 2 * X ≤ (X + R) ^ 2 / (2 * R) := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (X - R)]
    rw [e]; have := mul_le_mul_of_nonneg_left k (show 0 ≤ r * s ^ 2 by positivity); linarith
  have θ0 : 0 ≤ 1 - 3 * (r * s ^ 2) / (2 * Q) := by rw [sub_nonneg, div_le_one (by positivity), ← eQ]; linarith
  have T2 : Φ0 * (1 - 3 * (r * s ^ 2) / (2 * Q)) ≤ Φ * (1 - 3 * (r * s ^ 2) / (2 * Q)) := mul_le_mul_of_nonneg_right Φ1 θ0
  have T3 : (2 * Φ0 * S - S ^ 2) / Q ≤ Φ ^ 2 / Q := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Φ - S), mul_le_mul_of_nonneg_right Φ1 S0]) Q0.le
  have T4 : τ * s * (UU c v (fun i => z i / 2) - Φ ^ 2 / Q + R) ≤ τ * s * (∑ i, z i ^ 2 * uz c s β (z i) - (2 * Φ0 * S - S ^ 2) / Q + R) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have fin : s * ∑ i, z i ^ 2 * gap r R c s β (z i) = Φ0 * (1 - 3 * (r * s ^ 2) / (2 * Q)) - gg c v (fun i => z i / 2) - τ * s * (∑ i, z i ^ 2 * uz c s β (z i) - (2 * Φ0 * S - S ^ 2) / Q + R) := by
    have L0 : 0 < Ls s := by linarith [Ls_pos s0]
    have one : ∀ i, s * (z i ^ 2 * gap r R c s β (z i)) = (k0 * (1 - 3 * (r * s ^ 2) / (2 * Q)) + τ * s * (2 * k0 * S / Q)) * (z i ^ 2 * fz c s (z i)) -
        z i ^ 2 * (k0 * (√(Ls s) * (1 - 2 * c * Ls s) + s ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) + s * ts1 c s) -
        τ * s * (z i ^ 2 * uz c s β (z i)) - z i ^ 2 * (τ * s * (S ^ 2 / Q + R)) := fun i => by
      have m0 : 0 < ms s (z i) := by linarith [ms_pos s0 (h.z0 i)]
      have c1 := core (v := √(Ls s)) (y := √(ms s (z i))) (A := (1 + z i / 2) / 2) (s := s) (c := c) (sqrt_pos.2 L0) (sqrt_pos.2 m0) (by rw [sq_sqrt L0.le]; unfold Ls; ring)
        (by rw [sq_sqrt L0.le, sq_sqrt m0.le]; unfold ms; ring) (Ez (z i))
      rw [sq_sqrt L0.le, sq_sqrt m0.le] at c1
      have c2 : fz c s (z i) - √(Ls s) * (1 - 2 * c * Ls s) = s * (dz c s (z i) + s * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) := by
        rw [dz, t0, sub_add_cancel, ← c1, fz]; ring
      have c3 : fz c s (z i) = √(Ls s) * (1 - 2 * c * Ls s) + s * (dz c s (z i) + s * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) := by linarith
      have g1 : gap r R c s β (z i) = k0 * dz c s (z i) - ts1 c s - k0 * fz c s (z i) * (3 * r * s) / (2 * Q) - τ * (uz c s β (z i) + R - (2 * (k0 * fz c s (z i)) * S - S ^ 2) / Q) := rfl
      have g2 : s * (k0 * dz c s (z i)) = k0 * fz c s (z i) - k0 * (√(Ls s) * (1 - 2 * c * Ls s) + s ^ 2 * ((1 + z i / 2) * max 0 (3 * (z i / 2) - 1)) * (1 + 6 * c * Ls s) / (24 * (Ls s * √(Ls s)))) := by
        rw [c3]; ring
      rw [g1]; linear_combination z i ^ 2 * g2
    rw [mul_sum, sum_congr rfl fun i _ => one i, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h.const, ← hG, hΦ0]; ring
  have := mul_pos s0 key
  linarith
end
end Every.Tilt
