import Below.Nine.Rem
import Below.One.Rest
import Common.Main

/-! # The shape of `E_q`, and `R_6 (.9, E_q (s))` against the tilt for `.13 ≤ s ≤ .28` -/
namespace Every.Nine
open Real Finset Every.Erasure Every.Band Every.One
noncomputable section

/-! ## Monotonicity -/

theorem y0_le {s : ℝ} : y0 s ≤ k0 := by rw [y0]; have := sq_nonneg s; linarith [show 0 ≤ 0.126 * s ^ 2 / (1 / 20) by positivity]
theorem y0_gt {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.28) : 0 < y0 s := by
  have := pow_le_pow_left₀ h0 h1 2
  have k := k0_gt
  rw [y0]; norm_num at this ⊢; linarith

theorem parts_mono {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 0.28) : y0 t ≤ y0 s ∧ ww t ≤ ww s := by
  have q := pow_le_pow_left₀ h0 h 2
  have q3 := pow_le_pow_left₀ h0 h 3
  have a : y0 t ≤ y0 s := by rw [y0, y0]; linarith
  have tp := y0_gt (h0.trans h) h1
  have a2 := pow_le_pow_left₀ tp.le a 2
  have kk : 2 / π = k0 ^ 2 := Every.k0_sq.symm
  have sk : y0 s ^ 2 ≤ 2 / π := by rw [kk]; exact pow_le_pow_left₀ (tp.le.trans a) y0_le 2
  have hm : hh s ≤ hh t := by
    rw [hh, hh]
    refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right q k0_pos.le) (sqrt_le_sqrt ?_)) (by norm_num)
    exact mul_le_mul q3 (by linarith) (by linarith) (by have := h0.trans h; positivity)
  have K1 := K_lt
  refine ⟨a, ?_⟩
  rw [ww, ww]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by have := k0_pos; positivity)) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by norm_num; linarith)))
  have : √(3 + 17 * s ^ 2) ≤ √(3 + 17 * t ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

theorem E9_mono {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 0.28) : E9 s ≤ E9 t := by
  obtain ⟨a, b⟩ := parts_mono h0 h h1
  rw [E9, E9]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left a k0_pos.le
  linarith

theorem E9_zero : 0 < E9 0 := by
  have r := sqrt_pos.2 (show (0 : ℝ) < 1 / 20 by norm_num)
  have r2 : √(1 / 20 : ℝ) ^ 2 = 1 / 20 := sq_sqrt (by norm_num)
  have r1 : √(1 / 20 : ℝ) ≤ 1 := sqrt_le_one.2 (by norm_num)
  have g := OP.G_ge3 r.le r1
  have j : 2 / π * (1 + 1 / 120) ≤ Dual.Jz √(1 / 20) := by
    rw [Dual.Jz, le_div_iff₀ r]; rw [r2] at g; linarith
  have kk : k0 * k0 = 2 / π := by rw [← sq, Every.k0_sq]
  have e : y0 0 = k0 := by rw [y0]; norm_num
  have h : hh 0 = 0 := by rw [hh]; norm_num
  have s3 : (1.732 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have w : ww 0 ≤ k0 / 6 * (3 * k0 - 1.732) := by
    rw [ww, e, h]
    have := sqrt_nonneg ((1 - k0 ^ 2) * (0.02 + (1 / 20) ^ 2 * (1 - 2 / π)))
    have m := mul_le_mul_of_nonneg_left s3 (show 0 ≤ k0 / 6 by have := k0_pos; positivity)
    have e0 : √(3 + 17 * (0 : ℝ) ^ 2) = √3 := by norm_num
    rw [e0]; linarith
  rw [E9, e]
  refine mul_pos (by positivity) ?_
  have K1 := K_lt; have K2 := K_gt; have k1 := k0_gt; have k2 := k0_lt
  rw [kk]
  have : k0 / 6 * (3 * k0 - 1.732) = (3 * (2 / π) - 1.732 * k0) / 6 := by rw [← kk]; ring
  rw [this] at w
  linarith

/-- The shape of `E_q`. -/
theorem nineShape : NineShape :=
  ⟨fun _ h0 h1 => E9_zero.trans_le (E9_mono le_rfl h0 h1), fun _ hs _ ht h => E9_mono hs.1 h ht.2⟩

/-! ## Large fourth sums -/

theorem K7 : (0.6366197 : ℝ) < 2 / π ∧ 2 / π < 0.6366198 :=
  ⟨by rw [lt_div_iff₀ pi_pos]; nlinarith [pi_lt_d20], by rw [div_lt_iff₀ pi_pos]; nlinarith [pi_gt_d20]⟩
theorem k7 : (0.7978845 : ℝ) < k0 ∧ k0 < 0.7978846 :=
  ⟨lt_sqrt_of_sq_lt (by have := K7.1; norm_num at this ⊢; linarith), by rw [k0, sqrt_lt' (by norm_num)]; have := K7.2; norm_num at this ⊢; linarith⟩

/-- `R_6 (.9, E_q (s))` by `M = κ y_0 + p w`: the arcsine at `√p` cancels. -/
theorem R6_eq (s : ℝ) : Rn 0.9 3 (E9 s) = (5 / 9) ^ 6 * (10 / 9 - 20 / 9 * (√(1 / 20) * (k0 * y0 s + 1 / 20 * ww s)) - 2 / π * (1 + 0.81 / 6 + 3 / 40 * 0.81 ^ 2)) - 2 / 3 +
    2 / π * (1 + 1 / 24 + 3 / 640) := by
  have r := sqrt_pos.2 (show (0 : ℝ) < 1 / 20 by norm_num)
  have e : ∀ z : ℝ, ∑ i ∈ range 3, z ^ (2 * i) * aj (2 * i + 1) = 2 / π * (1 + z ^ 2 / 6 + 3 / 40 * z ^ 4) := fun z => by
    simp only [sum_range_succ, sum_range_zero]
    norm_num [aj_one, aj_three, aj_five]; ring
  have g := G_double (p := 1 / 20) (by norm_num) (by norm_num)
  have j9 : Dual.Jz 0.9 = 10 / 9 - 20 / 9 * √(1 / 20) * Dual.Jz √(1 / 20) := by
    rw [Dual.Jz, Dual.Jz, show (0.9 : ℝ) = 1 - 2 * (1 / 20) by norm_num, g]
    have : 20 / 9 * √(1 / 20) * (Erasure.G √(1 / 20) / √(1 / 20)) = 20 / 9 * Erasure.G √(1 / 20) := by field_simp
    rw [this]; ring
  rw [Rn_eq (by norm_num) (by norm_num), rest, rest, e, e, j9, show Dual.Jz (1 / 2) = 2 / 3 from G_half', E9]
  norm_num; ring

/-- One interval `[a, b]`; `r1`, `r2`, `r3` are upper bounds of the three roots at `b`. -/
theorem row_real {a b r1 r2 r3 y X m M : ℝ} (hy : y = 7978845 / 10000000 - 252 / 100 * b ^ 2) (hX : X = 3 * y - r1 - 21 / 20 * (20 * (b ^ 2 * (7978846 / 10000000) + r2)))
    (m1 : m ≤ 7978845 / 10000000 * X) (m2 : m ≤ 7978846 / 10000000 * X) (hM : M = 7978845 / 10000000 * y + 1 / 20 * (m / 6 - r3))
    (a0 : 0 ≤ a) (b1 : b ≤ 28 / 100) (p1 : 0 ≤ r1) (p2 : 0 ≤ r2) (p3 : 0 ≤ r3) (y0' : 0 ≤ y) (M0 : 0 ≤ M) (c1 : 3 + 17 * b ^ 2 ≤ r1 ^ 2)
    (c2 : b ^ 3 * (6366198 / 10000000 - y ^ 2) ≤ r2 ^ 2) (c3 : (1 - y ^ 2) * (2 / 100 + 1 / 400 * (1 - 6366197 / 10000000)) ≤ r3 ^ 2) {s : ℝ} (h0 : a ≤ s) (h1 : s ≤ b) :
    2236067 / 10000000 * M ≤ √(1 / 20) * (k0 * y0 s + 1 / 20 * ww s) := by
  have K1 : (6366197 / 10000000 : ℝ) < 2 / π := lt_of_le_of_lt (by norm_num) K7.1
  have K2 : 2 / π < (6366198 / 10000000 : ℝ) := K7.2.trans_le (by norm_num)
  have k1 : (7978845 / 10000000 : ℝ) ≤ k0 := le_trans (by norm_num) k7.1.le
  have k2 : k0 ≤ (7978846 / 10000000 : ℝ) := k7.2.le.trans (by norm_num)
  have b1 : b ≤ 0.28 := b1.trans (by norm_num)
  have s0 : 0 ≤ s := a0.trans h0
  have b0 : 0 ≤ b := s0.trans h1
  obtain ⟨n1, n2⟩ := parts_mono s0 h1 b1
  have ey : y0 b = k0 - 252 / 100 * b ^ 2 := by rw [y0]; ring
  have yl : y ≤ y0 b := by rw [ey, hy]; linarith
  have y2 : y ^ 2 ≤ y0 b ^ 2 := pow_le_pow_left₀ y0' yl 2
  have q1 : √(3 + 17 * b ^ 2) ≤ r1 := (sqrt_le_left p1).2 c1
  have q2 : √(b ^ 3 * (2 / π - y0 b ^ 2)) ≤ r2 :=
    (sqrt_le_left p2).2 (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) c2)
  have q3 : √((1 - y0 b ^ 2) * (0.02 + (1 / 20) ^ 2 * (1 - 2 / π))) ≤ r3 := by
    refine (sqrt_le_left p3).2 (le_trans ?_ c3)
    have : y0 b ^ 2 ≤ 1 := pow_le_one₀ (y0'.trans yl) (y0_le.trans (k2.trans (by norm_num)))
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have qh : hh b ≤ 20 * (b ^ 2 * (7978846 / 10000000) + r2) := by
    rw [hh, div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left k2 (sq_nonneg b)
    linarith
  have qX : X ≤ 3 * y0 b - √(3 + 17 * b ^ 2) - (1 + 1 / 20) * hh b := by rw [hX]; linarith
  have km : m ≤ k0 * X := by
    rcases le_total 0 X with h | h
    · exact m1.trans (mul_le_mul_of_nonneg_right k1 h)
    · exact m2.trans (mul_le_mul_of_nonpos_right k2 h)
  have qw : m / 6 - r3 ≤ ww b := by
    rw [ww]
    have := km.trans (mul_le_mul_of_nonneg_left qX k0_pos.le)
    have e : k0 / 6 * (3 * y0 b - √(3 + 17 * b ^ 2) - (1 + 1 / 20) * hh b) = k0 * (3 * y0 b - √(3 + 17 * b ^ 2) - (1 + 1 / 20) * hh b) / 6 := by ring
    rw [e]; exact sub_le_sub (div_le_div_of_nonneg_right this (by norm_num)) q3
  have qM : M ≤ k0 * y0 s + 1 / 20 * ww s := by
    have := mul_le_mul k1 (yl.trans n1) y0' k0_pos.le
    rw [hM]; linarith
  exact mul_le_mul (le_sqrt_of_sq_le (by norm_num)) qM M0 (sqrt_nonneg _)

def yQ (b : ℚ) : ℚ := 7978845 / 10000000 - 252 / 100 * b ^ 2
def XQ (b r1 r2 : ℚ) : ℚ := 3 * yQ b - r1 - 21 / 20 * (20 * (b ^ 2 * (7978846 / 10000000) + r2))
def MQ (b r1 r2 r3 : ℚ) : ℚ := 7978845 / 10000000 * yQ b + 1 / 20 * (min (7978845 / 10000000 * XQ b r1 r2) (7978846 / 10000000 * XQ b r1 r2) / 6 - r3)
def finQ (a b r1 r2 r3 : ℚ) : Prop := (5 / 9) ^ 6 * (10 / 9 - 20 / 9 * (2236067 / 10000000 * MQ b r1 r2 r3)) - 2 / 3 +
    6366198 / 10000000 * (1 + 1 / 24 + 3 / 640 - (5 / 9) ^ 6 * (1 + 81 / 600 + 3 / 40 * (81 / 100) ^ 2)) < (74 / 1000 - 14 / 100 * (b - 13 / 100)) * a ^ 2
instance (a b r1 r2 r3 : ℚ) : Decidable (finQ a b r1 r2 r3) := by unfold finQ; infer_instance

structure Row (a b r1 r2 r3 : ℚ) : Prop where
  a0 : 0 ≤ a
  b1 : b ≤ 28 / 100
  p1 : 0 ≤ r1
  p2 : 0 ≤ r2
  p3 : 0 ≤ r3
  y0 : 0 ≤ yQ b
  M0 : 0 ≤ MQ b r1 r2 r3
  c1 : 3 + 17 * b ^ 2 ≤ r1 ^ 2
  c2 : b ^ 3 * (6366198 / 10000000 - yQ b ^ 2) ≤ r2 ^ 2
  c3 : (1 - yQ b ^ 2) * (2 / 100 + 1 / 400 * (1 - 6366197 / 10000000)) ≤ r3 ^ 2
  fin : finQ a b r1 r2 r3

def rowOk (a b r1 r2 r3 : ℚ) : Bool :=
  decide (0 ≤ a) && decide (b ≤ 28 / 100) && decide (0 ≤ r1) && decide (0 ≤ r2) && decide (0 ≤ r3) && decide (0 ≤ yQ b) && decide (0 ≤ MQ b r1 r2 r3) &&
    decide (3 + 17 * b ^ 2 ≤ r1 ^ 2) && decide (b ^ 3 * (6366198 / 10000000 - yQ b ^ 2) ≤ r2 ^ 2) &&
    decide ((1 - yQ b ^ 2) * (2 / 100 + 1 / 400 * (1 - 6366197 / 10000000)) ≤ r3 ^ 2) && decide (finQ a b r1 r2 r3)

theorem row_of {a b r1 r2 r3 : ℚ} (h : rowOk a b r1 r2 r3 = true) : Row a b r1 r2 r3 := by
  unfold rowOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem row_sound {a b r1 r2 r3 : ℚ} (h : rowOk a b r1 r2 r3 = true) {s : ℝ} (h0 : (a : ℝ) ≤ s) (h1 : s ≤ b) :
    Rn 0.9 3 (E9 s) < (0.074 - 0.14 * (s - 0.13)) * s ^ 2 := by
  have R := row_of h
  have b1 := (Rat.cast_le (K := ℝ)).2 R.b1
  have c1 := (Rat.cast_le (K := ℝ)).2 R.c1
  have c2 := (Rat.cast_le (K := ℝ)).2 R.c2
  have c3 := (Rat.cast_le (K := ℝ)).2 R.c3
  have fin := (Rat.cast_lt (K := ℝ)).2 R.fin
  push_cast at b1 c1 c2 c3 fin
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast R.a0
  have pr := row_real (y := (yQ b : ℝ)) (X := (XQ b r1 r2 : ℝ)) (m := ((min (7978845 / 10000000 * XQ b r1 r2) (7978846 / 10000000 * XQ b r1 r2) : ℚ) : ℝ)) (M := (MQ b r1 r2 r3 : ℝ))
    (by rw [yQ]; push_cast; rfl) (by rw [XQ]; push_cast; rfl) (by push_cast; exact min_le_left _ _) (by push_cast; exact min_le_right _ _) (by rw [MQ]; push_cast; rfl)
    a0 b1 (by exact_mod_cast R.p1) (by exact_mod_cast R.p2) (by exact_mod_cast R.p3) (by exact_mod_cast R.y0) (by exact_mod_cast R.M0) c1 c2 c3 h0 h1
  have K2 : 2 / π < (6366198 / 10000000 : ℝ) := K7.2.trans_le (by norm_num)
  have s0 : 0 ≤ s := a0.trans h0
  have sq : (74 / 1000 - 14 / 100 * ((b : ℝ) - 13 / 100)) * (a : ℝ) ^ 2 ≤ (0.074 - 0.14 * (s - 0.13)) * s ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ a0 h0 2) (sq_nonneg _) (by linarith)
  refine lt_of_le_of_lt ?_ (fin.trans_le sq)
  rw [R6_eq]
  generalize √(1 / 20) * (k0 * y0 s + 1 / 20 * ww s) = V at pr
  generalize 2236067 / 10000000 * (MQ b r1 r2 r3 : ℝ) = W at pr
  generalize 2 / π = K at K2
  have c : (0 : ℝ) ≤ 1 + 1 / 24 + 3 / 640 - (5 / 9) ^ 6 * (1 + 81 / 600 + 3 / 40 * (81 / 100) ^ 2) := by norm_num
  have m := mul_le_mul_of_nonneg_right K2.le c
  have e : (5 / 9 : ℝ) ^ 6 * (20 / 9 * W) ≤ (5 / 9 : ℝ) ^ 6 * (20 / 9 * V) := by gcongr
  refine le_trans (le_of_eq ?_) (sub_nonneg.1 ?_ : (5 / 9 : ℝ) ^ 6 * (10 / 9 - 20 / 9 * V) - 2 / 3 + K * (1 + 1 / 24 + 3 / 640 - (5 / 9) ^ 6 * (1 + 81 / 600 + 3 / 40 * (81 / 100) ^ 2)) ≤ _)
  · ring
  · linarith

/-- `b` in units of `10^-5`, the roots in units of `10^-7`. -/
def bigRows : List (ℕ × ℕ × ℕ × ℕ) := [(13058, 18137997, 121886, 948303), (13117, 18145233, 123252, 948950), (13234, 18159670, 125987, 950240), (13468, 18188893, 131563, 952845),
  (13702, 18218579, 137282, 955483), (13937, 18248858, 143168, 958165), (14406, 18310669, 155350, 963612), (14875, 18374307, 168115, 969181), (15812, 18506845, 195392, 980658),
  (16750, 18646599, 225104, 992582), (18625, 18946541, 291873, 1017576), (20500, 19272844, 368688, 1043872), (22375, 19624192, 455732, 1071183), (24250, 19999266, 553097, 1099227),
  (26125, 20396757, 660788, 1127733), (28000, 20815379, 778719, 1156438)]

def runs : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | a, (b, r1, r2, r3) :: l => rowOk (a / 100000) (b / 100000) (r1 / 10000000) (r2 / 10000000) (r3 / 10000000) && runs b l

theorem runs_ok : runs 13000 bigRows = true := by decide +kernel

theorem runs_sound : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ), runs a l = true → ∀ (s : ℝ), (a : ℝ) / 100000 ≤ s → (∃ t ∈ l.getLast?, s ≤ (t.1 : ℝ) / 100000) →
    Rn 0.9 3 (E9 s) < (0.074 - 0.14 * (s - 0.13)) * s ^ 2
  | [], _, _, s, _, h => by obtain ⟨t, ht, _⟩ := h; simp at ht
  | (b, r1, r2, r3) :: l, a, h, s, h0, h1 => by
    rw [runs, Bool.and_eq_true] at h
    rcases le_total s ((b : ℝ) / 100000) with c | c
    · exact row_sound h.1 (by push_cast; exact h0) (by push_cast; exact c)
    · rcases l with _ | ⟨x, l⟩
      · obtain ⟨t, ht, h2⟩ := h1
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ht
        subst ht
        exact row_sound h.1 (by push_cast; exact h0) (by push_cast; exact h2)
      · exact runs_sound (x :: l) b h.2 s c (by rwa [List.getLast?_cons_cons] at h1)

/-- Large fourth sums. -/
theorem nineLarge : NineLarge := fun s h0 h1 =>
  runs_sound bigRows 13000 runs_ok s (by norm_num at h0 ⊢; exact h0) ⟨(28000, 20815379, 778719, 1156438), by simp [bigRows], by norm_num at h1 ⊢; exact h1⟩
end
end Every.Nine
