import Wide.Signed.Taylor

/-!
# Interval arithmetic in units of `1/D`, `D = 10^12`, on natural numbers

For nonnegative quantities only. The kernel computes with natural numbers, so a table is one `decide +kernel`.
-/
namespace Every.Band.Fix
open Real

structure Iv where
  lo : ℕ
  hi : ℕ

def D : ℕ := 10 ^ 12
/-- `x` lies in the interval. -/
def Mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x * 10 ^ 12 ∧ x * 10 ^ 12 ≤ I.hi

namespace Iv
def add (I J : Iv) : Iv := ⟨Nat.add I.lo J.lo, Nat.add I.hi J.hi⟩
/-- For `max 0 (x - y)`. -/
def sub (I J : Iv) : Iv := ⟨Nat.sub I.lo J.hi, Nat.sub I.hi J.lo⟩
def mul (I J : Iv) : Iv := ⟨Nat.div (Nat.mul I.lo J.lo) D, Nat.succ (Nat.div (Nat.mul I.hi J.hi) D)⟩
/-- Sound when `0 < J.lo`. -/
def div (I J : Iv) : Iv := ⟨Nat.div (Nat.mul I.lo D) J.hi, Nat.succ (Nat.div (Nat.mul I.hi D) J.lo)⟩
/-- Times `p / q`. -/
def scale (p q : ℕ) (I : Iv) : Iv := ⟨Nat.div (Nat.mul I.lo p) q, Nat.succ (Nat.div (Nat.mul I.hi p) q)⟩
/-- `x + p / 10^12`. -/
def shift (p : ℕ) (I : Iv) : Iv := ⟨Nat.add I.lo p, Nat.add I.hi p⟩
end Iv

variable {x y : ℝ} {I J : Iv}

theorem nonneg (h : Mem x I) : 0 ≤ x := by
  have : (0 : ℝ) ≤ I.lo := Nat.cast_nonneg _
  by_contra hx
  nlinarith [h.1, not_le.1 hx]

theorem Dr : ((D : ℕ) : ℝ) = 10 ^ 12 := by norm_num [D]

theorem div_lo (a b : ℕ) : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem div_hi (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((Nat.succ (Nat.div a b) : ℕ) : ℝ) := by
  have h : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have h' : (a : ℝ) ≤ b * ((a / b : ℕ) + 1 : ℝ) := by exact_mod_cast h.le
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  change _ ≤ (((a / b) + 1 : ℕ) : ℝ) * b
  push_cast at h' ⊢; linarith

theorem add_mem (hx : Mem x I) (hy : Mem y J) : Mem (x + y) (I.add J) := by
  constructor
  · change ((I.lo + J.lo : ℕ) : ℝ) ≤ _; push_cast; linarith [hx.1, hy.1]
  · change _ ≤ ((I.hi + J.hi : ℕ) : ℝ); push_cast; linarith [hx.2, hy.2]

theorem sub_lo (a b : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h : (a : ℝ) - b ≤ z) : ((Nat.sub a b : ℕ) : ℝ) ≤ z := by
  change ((a - b : ℕ) : ℝ) ≤ z
  rcases le_total b a with h1 | h1
  · rw [Nat.cast_sub h1]; exact h
  · rw [Nat.sub_eq_zero_of_le h1]; simpa using h0
theorem sub_hi (a b : ℕ) : (a : ℝ) - b ≤ ((Nat.sub a b : ℕ) : ℝ) := by
  change _ ≤ ((a - b : ℕ) : ℝ)
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith

/-- The upper end is right without a condition on the sign. -/
theorem sub_le (hx : Mem x I) (hy : Mem y J) : (x - y) * 10 ^ 12 ≤ ((I.sub J).hi : ℝ) :=
  le_trans (by linarith [hx.2, hy.1]) (sub_hi _ _)

theorem sub_max (hx : Mem x I) (hy : Mem y J) : Mem (max 0 (x - y)) (I.sub J) := by
  constructor
  · refine sub_lo _ _ (by positivity) ?_
    nlinarith [hx.1, hy.2, le_max_right 0 (x - y)]
  · rcases le_total 0 (x - y) with h | h
    · rw [max_eq_right h]; exact sub_le hx hy
    · rw [max_eq_left h, zero_mul]; exact Nat.cast_nonneg _

theorem sub_mem (hx : Mem x I) (hy : Mem y J) (h : 0 ≤ x - y) : Mem (x - y) (I.sub J) := by
  have := sub_max hx hy; rwa [max_eq_right h] at this

theorem mul_mem (hx : Mem x I) (hy : Mem y J) : Mem (x * y) (I.mul J) := by
  have x0 := nonneg hx
  have y0 := nonneg hy
  have a0 : (0 : ℝ) ≤ I.lo := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ J.lo := Nat.cast_nonneg _
  constructor
  · refine (div_lo _ _).trans ?_
    change ((I.lo * J.lo : ℕ) : ℝ) / _ ≤ _
    rw [Dr, div_le_iff₀ (by positivity)]; push_cast
    nlinarith [mul_le_mul hx.1 hy.1 b0 (by positivity)]
  · refine le_trans ?_ (div_hi _ (by norm_num [D]))
    change _ ≤ ((I.hi * J.hi : ℕ) : ℝ) / _
    rw [Dr, le_div_iff₀ (by positivity)]; push_cast
    nlinarith [mul_le_mul hx.2 hy.2 (by positivity) (Nat.cast_nonneg I.hi)]

theorem div_mem (hx : Mem x I) (hy : Mem y J) (h : 0 < J.lo) : Mem (x / y) (I.div J) := by
  have x0 := nonneg hx
  have hl : (0 : ℝ) < J.lo := by exact_mod_cast h
  have y0 : 0 < y := by by_contra hc; nlinarith [hy.1, not_lt.1 hc]
  have hh : (0 : ℝ) < J.hi := by nlinarith [hy.2]
  constructor
  · refine (div_lo _ _).trans ?_
    change ((I.lo * D : ℕ) : ℝ) / _ ≤ _
    push_cast; rw [Dr, div_le_iff₀ hh, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ y0]
    nlinarith [mul_le_mul hx.1 hy.2 (by positivity) (by positivity)]
  · refine le_trans ?_ (div_hi _ h)
    change _ ≤ ((I.hi * D : ℕ) : ℝ) / _
    push_cast; rw [Dr, le_div_iff₀ hl, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ y0]
    nlinarith [mul_le_mul hx.2 hy.1 hl.le (Nat.cast_nonneg I.hi)]

theorem scale_mem (p : ℕ) {q : ℕ} (hq : 0 < q) (hx : Mem x I) : Mem (p / q * x) (I.scale p q) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  constructor
  · refine (div_lo _ _).trans ?_
    change ((I.lo * p : ℕ) : ℝ) / _ ≤ _
    push_cast; rw [div_le_iff₀ q0, show (p / q * x * 10 ^ 12 * q : ℝ) = x * 10 ^ 12 * p by field_simp]
    exact mul_le_mul_of_nonneg_right hx.1 p0
  · refine le_trans ?_ (div_hi _ hq)
    change _ ≤ ((I.hi * p : ℕ) : ℝ) / _
    push_cast; rw [le_div_iff₀ q0, show (p / q * x * 10 ^ 12 * q : ℝ) = x * 10 ^ 12 * p by field_simp]
    exact mul_le_mul_of_nonneg_right hx.2 p0

theorem shift_mem (p : ℕ) (hx : Mem x I) : Mem (x + p / 10 ^ 12) (I.shift p) := by
  have e : (x + p / 10 ^ 12) * 10 ^ 12 = x * 10 ^ 12 + p := by field_simp
  constructor <;> rw [e]
  · change ((I.lo + p : ℕ) : ℝ) ≤ _; push_cast; linarith [hx.1]
  · change _ ≤ ((I.hi + p : ℕ) : ℝ); push_cast; linarith [hx.2]

/-- A number between two others. -/
theorem hull {z : ℝ} (hx : Mem x I) (hy : Mem y J) (h1 : x ≤ z) (h2 : z ≤ y) : Mem z ⟨I.lo, J.hi⟩ :=
  ⟨hx.1.trans (by simpa using h1), le_trans (by simpa using h2) hy.2⟩

/-- `p / q` itself. -/
def rat (p q : ℕ) : Iv := ⟨Nat.div (Nat.mul p D) q, Nat.succ (Nat.div (Nat.mul p D) q)⟩
theorem rat_mem (p : ℕ) {q : ℕ} (hq : 0 < q) : Mem ((p : ℝ) / q) (rat p q) := by
  have e : (p : ℝ) / q * 10 ^ 12 = ((p * D : ℕ) : ℝ) / q := by push_cast; rw [Dr]; ring
  constructor <;> rw [e]
  · exact div_lo _ _
  · exact div_hi _ hq

/-- The constant one. -/
def one : Iv := ⟨D, D⟩
theorem one_mem : Mem 1 one := by simp [Mem, one, Dr]

/-! ## Square roots -/

def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | k + 1, a, g => newton k a (Nat.div (Nat.add g (Nat.div a g)) 2)
/-- Enclosure of a square root, checked. -/
def rootOk (I R : Iv) : Bool := Nat.ble (Nat.mul R.lo R.lo) (Nat.mul I.lo D) && Nat.ble (Nat.mul I.hi D) (Nat.mul R.hi R.hi)
/-- Newton's method from the start `g`; `rootOk` has to be checked. -/
def root (g : ℕ) (I : Iv) : Iv := ⟨Nat.pred (newton 5 (Nat.mul I.lo D) g), Nat.succ (Nat.succ (newton 5 (Nat.mul I.hi D) g))⟩

theorem root_mem {R : Iv} (hx : Mem x I) (h : rootOk I R = true) : Mem √x R := by
  have x0 := nonneg hx
  simp only [rootOk, Bool.and_eq_true, Nat.ble_eq] at h
  have h1 : (R.lo : ℝ) * R.lo ≤ I.lo * 10 ^ 12 := by rw [← Dr]; exact_mod_cast h.1
  have h2 : (I.hi : ℝ) * 10 ^ 12 ≤ R.hi * R.hi := by rw [← Dr]; exact_mod_cast h.2
  have s := sqrt_nonneg x
  have e := mul_self_sqrt x0
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [hx.1]
  · refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    nlinarith [hx.2]

end Every.Band.Fix
