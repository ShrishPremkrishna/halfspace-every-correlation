import Band.Dual.Numbers

/-!
# Interval arithmetic in units of `2^-64`, on integers

`In x I`: if `I.ok`, then `I.lo ≤ x 2^64 ≤ I.hi`. An operation outside its range (a divisor that may be zero, a root of a number that may be
negative) puts `ok = false`, so that every rule below holds without a condition; the table tests `ok` once, at the end.
Of an exponential only the upper end is computed.
-/
namespace Every.Band.Dual.Cert
open Real

def N : ℕ := 18446744073709551616
structure Iv where
  lo : ℤ
  hi : ℤ
  ok : Bool

/-- `0 ≤ a`. -/
def nn : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false
def imin (a b : ℤ) : ℤ := cond (nn (Int.sub b a)) a b
def imax (a b : ℤ) : ℤ := cond (nn (Int.sub b a)) b a
def fl (a : ℤ) : ℤ := Int.ediv a (.ofNat N)
def up (a : ℤ) : ℤ := Int.add (Int.ediv a (.ofNat N)) (.ofNat 1)

namespace Iv
def nat (n : ℕ) : Iv := ⟨.ofNat (Nat.mul n N), .ofNat (Nat.mul n N), true⟩
def rat (a b : ℕ) : Iv := ⟨.ofNat (Nat.div (Nat.mul a N) b), .ofNat (Nat.succ (Nat.div (Nat.mul a N) b)), Nat.ble 1 b⟩
def add (I J : Iv) : Iv := ⟨Int.add I.lo J.lo, Int.add I.hi J.hi, and I.ok J.ok⟩
def sub (I J : Iv) : Iv := ⟨Int.sub I.lo J.hi, Int.sub I.hi J.lo, and I.ok J.ok⟩
def mul (I J : Iv) : Iv :=
  cond (and (nn I.lo) (nn J.lo)) ⟨fl (Int.mul I.lo J.lo), up (Int.mul I.hi J.hi), and I.ok J.ok⟩
    ⟨fl (imin (imin (Int.mul I.lo J.lo) (Int.mul I.lo J.hi)) (imin (Int.mul I.hi J.lo) (Int.mul I.hi J.hi))),
     up (imax (imax (Int.mul I.lo J.lo) (Int.mul I.lo J.hi)) (imax (Int.mul I.hi J.lo) (Int.mul I.hi J.hi))), and I.ok J.ok⟩
def inv (I : Iv) : Iv :=
  ⟨Int.ediv (.ofNat (Nat.mul N N)) I.hi, Int.add (Int.ediv (.ofNat (Nat.mul N N)) I.lo) (.ofNat 1), and I.ok (nn (Int.sub I.lo (.ofNat 1)))⟩
/-- Direct for a nonnegative dividend: the divisor may be above `2^64` (factorials). -/
def div (I J : Iv) : Iv :=
  cond (nn I.lo) ⟨Int.ediv (Int.mul I.lo (.ofNat N)) J.hi, Int.add (Int.ediv (Int.mul I.hi (.ofNat N)) J.lo) (.ofNat 1),
    and I.ok (and J.ok (nn (Int.sub J.lo (.ofNat 1))))⟩ (mul I (inv J))
def pow (I : Iv) (k : ℕ) : Iv :=
  Nat.rec (nat 1) (fun j _ => ⟨.ofNat (Nat.div (Nat.pow I.lo.toNat (Nat.succ j)) (Nat.pow N j)),
    .ofNat (Nat.succ (Nat.div (Nat.pow I.hi.toNat (Nat.succ j)) (Nat.pow N j))), and I.ok (nn I.lo)⟩) k
def min (I J : Iv) : Iv := ⟨imin I.lo J.lo, imin I.hi J.hi, and I.ok J.ok⟩
def max (I J : Iv) : Iv := ⟨imax I.lo J.lo, imax I.hi J.hi, and I.ok J.ok⟩
/-- `min x (v/d)` for `d ≥ 0`, also when `d` may be zero. -/
def mind (I V D : Iv) : Iv :=
  cond (nn (Int.sub D.lo (.ofNat 1))) (min I (div V D)) ⟨.ofNat 0, I.hi, and (and I.ok (and V.ok D.ok)) (and (nn I.lo) (and (nn V.lo) (nn D.lo)))⟩

/-- Newton from above; the result is tested. -/
def newton (n : ℕ) : ℕ := (fun s : ℕ → ℕ => s (s (s (s (s (s (s (Nat.pow 2 (Nat.succ (Nat.div (Nat.log2 n) 2)))))))))) fun g => Nat.div (Nat.add g (Nat.div n g)) 2
def sqrt (I : Iv) : Iv :=
  (fun a b g h : ℕ => (⟨.ofNat g, .ofNat h, and (and I.ok (nn I.lo)) (and (Nat.ble (Nat.mul g g) a) (Nat.ble b (Nat.mul h h)))⟩ : Iv))
    (Nat.mul I.lo.toNat N) (Nat.mul I.hi.toNat N) (Nat.pred (newton (Nat.mul I.lo.toNat N))) (Nat.succ (newton (Nat.mul I.hi.toNat N)))

def mu (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) N)
def sq10 (a : ℕ) : ℕ := (fun s : ℕ → ℕ => s (s (s (s (s (s (s (s (s (s a)))))))))) fun a => mu a a
/-- Upper bound of `e^x`: `x < 0` by `(1 - h + h²/2)^1024`, `0 ≤ x ≤ 1` by `(1 + h + h²)^1024`. -/
def expU : ℤ → ℕ
  | .ofNat a => (fun h => sq10 (Nat.add (Nat.add N h) (mu h h))) (Nat.succ (Nat.div a 1024))
  | .negSucc a => (fun h => sq10 (Nat.add (Nat.sub N h) (Nat.succ (Nat.div (mu h h) 2)))) (Nat.div a 1024)
def exp (I : Iv) : Iv := ⟨.ofNat 0, .ofNat (expU I.hi), and I.ok (nn (Int.sub (.ofNat N) I.hi))⟩
def sum (f : ℕ → Iv) (k : ℕ) : Iv := Nat.rec (nat 0) (fun j s => add s (f j)) k
end Iv

def In (x : ℝ) (I : Iv) : Prop := I.ok = true → (I.lo : ℝ) ≤ x * N ∧ x * N ≤ I.hi

noncomputable section
theorem N0 : (0 : ℝ) < N := by norm_num [N]
theorem nn_iff {a : ℤ} : nn a = true ↔ 0 ≤ a := by cases a <;> simp [nn]
theorem imin_eq (a b : ℤ) : imin a b = min a b := by
  unfold imin
  by_cases h : a ≤ b
  · rw [nn_iff.2 (by change 0 ≤ b - a; omega), min_eq_left h]; rfl
  · have e : nn (Int.sub b a) = false := Bool.eq_false_iff.2 fun e => h (by have := nn_iff.1 e; change 0 ≤ b - a at this; omega)
    rw [e, min_eq_right (by omega)]; rfl
theorem imax_eq (a b : ℤ) : imax a b = max a b := by
  unfold imax
  by_cases h : a ≤ b
  · rw [nn_iff.2 (by change 0 ≤ b - a; omega), max_eq_right h]; rfl
  · have e : nn (Int.sub b a) = false := Bool.eq_false_iff.2 fun e => h (by have := nn_iff.1 e; change 0 ≤ b - a at this; omega)
    rw [e, max_eq_left (by omega)]; rfl
theorem ediv_lo (a : ℤ) {b : ℤ} (hb : 0 < b) : ((Int.ediv a b : ℤ) : ℝ) ≤ a / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast Int.ediv_mul_le a hb.ne'
theorem ediv_hi (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ((Int.add (Int.ediv a b) (.ofNat 1) : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]; exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le
theorem fl_le (a : ℤ) : (fl a : ℝ) * N ≤ a := (le_div_iff₀ N0).1 (by simpa [fl] using ediv_lo a (b := .ofNat N) (by decide))
theorem le_up (a : ℤ) : (a : ℝ) ≤ up a * N := (div_le_iff₀ N0).1 (by simpa [up] using ediv_hi a (b := .ofNat N) (by decide))
theorem ndiv_lo (a b : ℕ) : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem ndiv_hi (a b : ℕ) : (a : ℝ) / b ≤ ((Nat.succ (Nat.div a b) : ℕ) : ℝ) := by
  rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le.trans (by rw [Nat.floor_div_eq_div]; rfl)

namespace In
variable {x y z : ℝ} {I J K : Iv}
theorem nat (n : ℕ) : In (n : ℝ) (.nat n) := fun _ => by
  have : ((n * N : ℕ) : ℝ) = n * N := by push_cast; rfl
  exact ⟨this.le, this.ge⟩
theorem ofNat (n : ℕ) [n.AtLeastTwo] : In (OfNat.ofNat n : ℝ) (.nat n) := nat n
theorem one : In 1 (.nat 1) := by simpa using nat 1
theorem zero : In 0 (.nat 0) := by simpa using nat 0
theorem odd (l : ℕ) : In (2 * (l : ℝ) + 1) (.nat (2 * l + 1)) := by simpa using nat (2 * l + 1)
theorem even (l : ℕ) : In (2 * (l : ℝ)) (.nat (2 * l)) := by simpa using nat (2 * l)
theorem rat {a b : ℕ} (h : x = a / b) : In x (.rat a b) := fun hb => by
  have hb : 1 ≤ b := by simpa [Iv.rat] using hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : x * N = ((a * N : ℕ) : ℝ) / b := by rw [h]; push_cast; ring
  rw [e]; exact ⟨ndiv_lo _ _, ndiv_hi _ _⟩
theorem add (h : In x I) (g : In y J) : In (x + y) (I.add J) := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a; have g := g b
  constructor
  · change ((I.lo + J.lo : ℤ) : ℝ) ≤ _; push_cast; linarith [h.1, g.1]
  · change _ ≤ ((I.hi + J.hi : ℤ) : ℝ); push_cast; linarith [h.2, g.2]
theorem sub (h : In x I) (g : In y J) : In (x - y) (I.sub J) := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a; have g := g b
  constructor
  · change ((I.lo - J.hi : ℤ) : ℝ) ≤ _; push_cast; linarith [h.1, g.2]
  · change _ ≤ ((I.hi - J.lo : ℤ) : ℝ); push_cast; linarith [h.2, g.1]
/-- A product on a rectangle lies between the products at the corners. -/
theorem corners {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have A (t : ℝ) : min (t * c) (t * d) ≤ t * y ∧ t * y ≤ max (t * c) (t * d) := by
    rcases le_total 0 t with h | h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h3 h), le_max_of_le_right (mul_le_mul_of_nonneg_left h4 h)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h4 h), le_max_of_le_left (mul_le_mul_of_nonpos_left h3 h)⟩
  rcases le_total 0 y with h | h
  · exact ⟨min_le_of_left_le ((A a).1.trans (mul_le_mul_of_nonneg_right h1 h)), le_max_of_le_right ((mul_le_mul_of_nonneg_right h2 h).trans (A b).2)⟩
  · exact ⟨min_le_of_right_le ((A b).1.trans (mul_le_mul_of_nonpos_right h2 h)), le_max_of_le_left ((mul_le_mul_of_nonpos_right h1 h).trans (A a).2)⟩
theorem mul (h : In x I) (g : In y J) : In (x * y) (I.mul J) := fun k => by
  have n := N0
  have e : x * y * N * N = x * N * (y * N) := by ring
  unfold Iv.mul at k ⊢
  cases s : and (nn I.lo) (nn J.lo) <;> rw [s] at k <;> obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k <;> have h := h a <;> have g := g b
  · have c := corners h.1 h.2 g.1 g.2
    simp only [Bool.cond_false, imin_eq, imax_eq]
    constructor <;> refine le_of_mul_le_mul_right ?_ n <;> rw [e]
    · refine (fl_le _).trans (le_trans (le_of_eq ?_) c.1); push_cast [Int.mul_def]; rfl
    · refine le_trans (c.2.trans (le_of_eq ?_)) (le_up _); push_cast [Int.mul_def]; rfl
  · obtain ⟨s, t⟩ := Bool.and_eq_true_iff.1 s
    have s : (0 : ℝ) ≤ I.lo := by exact_mod_cast nn_iff.1 s
    have t : (0 : ℝ) ≤ J.lo := by exact_mod_cast nn_iff.1 t
    simp only [Bool.cond_true]
    constructor <;> refine le_of_mul_le_mul_right ?_ n <;> rw [e]
    · refine (fl_le _).trans (le_trans (le_of_eq ?_) (mul_le_mul h.1 g.1 t (s.trans h.1))); push_cast [Int.mul_def]; rfl
    · refine le_trans ((mul_le_mul h.2 g.2 (t.trans g.1) (s.trans (h.1.trans h.2))).trans (le_of_eq ?_)) (le_up _); push_cast [Int.mul_def]; rfl
theorem inv (h : In x I) : In x⁻¹ I.inv := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a
  have b : 0 < I.lo := by have := nn_iff.1 b; change 0 ≤ I.lo - 1 at this; omega
  have b' : (0 : ℝ) < I.lo := by exact_mod_cast b
  have n := N0
  have p : 0 < x * N := b'.trans_le h.1
  have q : (0 : ℝ) < I.hi := p.trans_le h.2
  have x0 : x ≠ 0 := by rintro rfl; simp at p
  have e : x⁻¹ * N = ((Int.ofNat (N * N) : ℤ) : ℝ) / (x * N) := by simp; field_simp
  rw [e]
  have w : (0 : ℝ) ≤ ((Int.ofNat (N * N) : ℤ) : ℝ) := Int.cast_nonneg (Int.natCast_nonneg (N * N))
  exact ⟨(ediv_lo _ (by exact_mod_cast q)).trans (div_le_div_of_nonneg_left w p h.2), (div_le_div_of_nonneg_left w b' h.1).trans (ediv_hi _ b)⟩
theorem div (h : In x I) (g : In y J) : In (x / y) (I.div J) := by
  unfold Iv.div
  cases s : nn I.lo
  · rw [div_eq_mul_inv]; exact h.mul g.inv
  · intro k
    simp only [Bool.cond_true, Bool.and_eq_true] at k ⊢
    obtain ⟨a, b, c⟩ := k
    have h := h a; have g := g b
    have c : 0 < J.lo := by have := nn_iff.1 c; change 0 ≤ J.lo - 1 at this; omega
    have c' : (0 : ℝ) < J.lo := by exact_mod_cast c
    have s : (0 : ℝ) ≤ I.lo := by exact_mod_cast nn_iff.1 s
    have n := N0
    have p : 0 < y * N := c'.trans_le g.1
    have q : (0 : ℝ) < J.hi := p.trans_le g.2
    have y0 : y ≠ 0 := by rintro rfl; simp at p
    have e : x / y * N = x * N * N / (y * N) := by field_simp
    have t (a : ℤ) : ((Int.mul a (.ofNat N) : ℤ) : ℝ) = a * N := by push_cast [Int.mul_def]; rfl
    rw [e]
    constructor
    · refine (ediv_lo _ (by exact_mod_cast q)).trans ?_
      rw [t]; exact div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_right h.1 n.le) p g.2
    · refine le_trans ?_ (ediv_hi _ c)
      rw [t]; exact div_le_div₀ (mul_nonneg (s.trans (h.1.trans h.2)) n.le) (mul_le_mul_of_nonneg_right h.2 n.le) c' g.1
theorem min (h : In x I) (g : In y J) : In (min x y) (I.min J) := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a; have g := g b
  unfold Iv.min; simp only [imin_eq]; push_cast
  rw [min_mul_of_nonneg _ _ N0.le]; exact ⟨min_le_min h.1 g.1, min_le_min h.2 g.2⟩
theorem max (h : In x I) (g : In y J) : In (max x y) (I.max J) := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a; have g := g b
  unfold Iv.max; simp only [imax_eq]; push_cast
  rw [max_mul_of_nonneg _ _ N0.le]; exact ⟨max_le_max h.1 g.1, max_le_max h.2 g.2⟩
theorem lo_nn (h : In x I) (k : I.ok = true) (g : nn I.lo = true) : 0 ≤ x := by
  have g : (0 : ℝ) ≤ I.lo := by exact_mod_cast nn_iff.1 g
  exact nonneg_of_mul_nonneg_left (g.trans (h k).1) N0
theorem mind (h : In x I) (g : In y J) (f : In z K) : In (Min.min x (y / z)) (I.mind J K) := by
  unfold Iv.mind
  cases s : nn (Int.sub K.lo (.ofNat 1))
  · intro k
    simp only [Bool.cond_false, Bool.and_eq_true] at k ⊢
    obtain ⟨⟨a, b, c⟩, d, e, i⟩ := k
    have x0 := h.lo_nn a d
    refine ⟨?_, (mul_le_mul_of_nonneg_right (min_le_left _ _) N0.le).trans (h a).2⟩
    simpa using mul_nonneg (le_min x0 (div_nonneg (g.lo_nn b e) (f.lo_nn c i))) N0.le
  · exact h.min (g.div f)
theorem pow (h : In x I) (k : ℕ) : In (x ^ k) (I.pow k) := by
  cases k with
  | zero => simpa [Iv.pow] using one
  | succ j =>
    intro k
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
    have x0 := h.lo_nn a b
    have h := h a
    have n := N0
    have b := nn_iff.1 b
    have l : ((I.lo.toNat : ℕ) : ℝ) = I.lo := by exact_mod_cast Int.toNat_of_nonneg b
    have u : (I.hi : ℝ) ≤ (I.hi.toNat : ℕ) := by exact_mod_cast Int.self_le_toNat I.hi
    have e : x ^ (j + 1) * N = (x * N) ^ (j + 1) / ((N ^ j : ℕ) : ℝ) := by push_cast; field_simp; ring
    have p : (0 : ℝ) < ((N ^ j : ℕ) : ℝ) := by push_cast; positivity
    rw [e]
    constructor
    · refine (ndiv_lo (I.lo.toNat ^ (j + 1)) (N ^ j)).trans (div_le_div_of_nonneg_right ?_ p.le)
      push_cast [l]; exact pow_le_pow_left₀ (by exact_mod_cast b) h.1 _
    · refine le_trans (div_le_div_of_nonneg_right ?_ p.le) (ndiv_hi (I.hi.toNat ^ (j + 1)) (N ^ j))
      push_cast; exact pow_le_pow_left₀ (by positivity) (h.2.trans u) _
theorem sqrt (h : In x I) : In √x I.sqrt := fun k => by
  simp only [Iv.sqrt, Bool.and_eq_true, Nat.ble_eq] at k ⊢
  obtain ⟨⟨a, b⟩, c, d⟩ := k
  have x0 := h.lo_nn a b
  have h := h a
  have n := N0
  have l : ((I.lo.toNat : ℕ) : ℝ) = I.lo := by exact_mod_cast Int.toNat_of_nonneg (nn_iff.1 b)
  have u : (I.hi : ℝ) ≤ (I.hi.toNat : ℕ) := by exact_mod_cast Int.self_le_toNat I.hi
  have e : √x * N = √(x * N * N) := by rw [mul_assoc, sqrt_mul x0, sqrt_mul_self n.le]
  rw [e]
  constructor
  · refine le_sqrt_of_sq_le ?_
    have c : ((_ * _ : ℕ) : ℝ) ≤ ((I.lo.toNat * N : ℕ) : ℝ) := Nat.cast_le.2 c
    push_cast [l] at c
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, pow_two]
    exact c.trans (mul_le_mul_of_nonneg_right h.1 n.le)
  · refine sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    have d : ((I.hi.toNat * N : ℕ) : ℝ) ≤ ((_ * _ : ℕ) : ℝ) := Nat.cast_le.2 d
    push_cast only [Nat.cast_mul] at d
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, pow_two]
    exact (mul_le_mul_of_nonneg_right (h.2.trans u) n.le).trans d
theorem sum {f : ℕ → ℝ} {F : ℕ → Iv} (h : ∀ i, In (f i) (F i)) (k : ℕ) : In (∑ i ∈ Finset.range k, f i) (.sum F k) := by
  induction k with
  | zero => simpa [Iv.sum] using zero
  | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (h k)
end In
end
end Every.Band.Dual.Cert
