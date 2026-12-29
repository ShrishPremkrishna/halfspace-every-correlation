import Below.Grid.Meet
import Below.Nine.Shape
import Band.Dual.Cert.SoundA

/-! # The right side: `Jd`, `G9`, `E9`, `rest`, `fee`, `goal` of `Fn.lean` enclose what they stand for -/
namespace Every.Band.Grid.Gl
open Real Finset Every.Erasure Every.One
open Every.Band.Dual (Ko)
open Every.Band.Copy (aj_sum')
open Every.Band.Dual.Cert
noncomputable section
variable {x y s : ℝ} {I J S : Iv} {M : ℕ}

/-! ## Operations on intervals -/

theorem In.sq (h : In x I) : In (x ^ 2) (K.sq I) := by rw [pow_two]; exact h.mul h

theorem In.hull (h : In x I) (g : In y J) {z : ℝ} (h1 : x ≤ z) (h2 : z ≤ y) : In z (K.hull I J) := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have h := h a; have g := g b
  have n := N0
  constructor
  · change ((imin I.lo J.lo : ℤ) : ℝ) ≤ _
    rw [imin_eq, Int.cast_min]
    exact (min_le_left _ _).trans (h.1.trans (mul_le_mul_of_nonneg_right h1 n.le))
  · change _ ≤ ((imax I.hi J.hi : ℤ) : ℝ)
    rw [imax_eq, Int.cast_max]
    exact ((mul_le_mul_of_nonneg_right h2 n.le).trans g.2).trans (le_max_right _ _)

theorem lt_of (h : In x I) (g : In y J) (k : K.lt I J = true) : x < y := by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k1
  have h := (h a).2; have g := (g b).1
  have k2 := nn_iff.1 k2
  change 0 ≤ J.lo - I.hi - 1 at k2
  have k3 : (I.hi : ℝ) + 1 ≤ J.lo := by exact_mod_cast (by omega : I.hi + 1 ≤ J.lo)
  exact lt_of_mul_lt_mul_right (by linarith : x * Dual.Cert.N < y * Dual.Cert.N) N0.le

theorem le_of (h : In x I) (g : In y J) (k : K.le I J = true) : x ≤ y := by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k1
  have h := (h a).2; have g := (g b).1
  have k2 := nn_iff.1 k2
  change 0 ≤ J.lo - I.hi at k2
  have k3 : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast (by omega : I.hi ≤ J.lo)
  exact le_of_mul_le_mul_right (by linarith : x * Dual.Cert.N ≤ y * Dual.Cert.N) N0

theorem all_of {f : ℕ → Bool} : ∀ {k : ℕ}, K.all k f = true → ∀ i < k, f i = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | c
    · exact all_of (k := k) b i c
    · rw [c]; exact a

/-! ## `G_k` and `J_z` -/

theorem aj_choose (l : ℕ) : aj (2 * l + 1) = 2 / π * (Nat.choose (2 * l) l : ℝ) / ((4 ^ l * (2 * l + 1) : ℕ) : ℝ) := by
  induction l with
  | zero => rw [aj_one]; simp
  | succ l ih =>
    have h : ((l : ℝ) + 1) * (Nat.choose (2 * (l + 1)) (l + 1) : ℝ) = 2 * (2 * l + 1) * (Nat.choose (2 * l) l : ℝ) := by
      have := Nat.succ_mul_centralBinom_succ l
      simp only [Nat.centralBinom] at this
      exact_mod_cast this
    have e : (Nat.choose (2 * (l + 1)) (l + 1) : ℝ) = 2 * (2 * l + 1) * (Nat.choose (2 * l) l : ℝ) / (l + 1) := by rw [eq_div_iff (by positivity)]; linarith
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, aj_step, ih, e]
    push_cast; rw [pow_succ]; field_simp; ring

theorem in_aj (l : ℕ) : In (aj (2 * l + 1)) (K.aj l) := by
  rw [aj_choose]
  exact (in_Ko.mul (In.nat (Nat.choose (2 * l) l))).div (In.nat (4 ^ l * (2 * l + 1)))

theorem aj_le_one (l : ℕ) : aj (2 * l + 1) ≤ 1 := by
  have h := aj_sum' (z := 1) one_pos le_rfl
  have g : G 1 / 1 = 1 := by rw [G, arcsin_one]; have := pi_pos; field_simp
  rw [g] at h
  have := le_hasSum h l fun i _ => mul_nonneg (aj_nonneg _) (by positivity)
  simpa using this

theorem rest_le {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (N : ℕ) : rest z N ≤ (z ^ 2) ^ N / (1 - z ^ 2) := by
  have z1 : z ^ 2 < 1 := by nlinarith
  have g := (hasSum_geometric_of_lt_one (sq_nonneg z) z1).mul_left ((z ^ 2) ^ N)
  refine (hasSum_le (fun i => ?_) (rest_sum h0 h1.le N) g).trans (le_of_eq (by rw [div_eq_mul_inv]))
  refine (mul_le_of_le_one_right (by positivity) (aj_le_one _)).trans (le_of_eq ?_)
  rw [pow_mul, pow_add]

theorem rt_sq : √(1 / 20 : ℝ) ^ 2 = 1 / 20 := sq_sqrt (by norm_num)
theorem rt_pos : 0 < √(1 / 20 : ℝ) := sqrt_pos.2 (by norm_num)
theorem rt_lt : √(1 / 20 : ℝ) < 1 := by rw [sqrt_lt' one_pos]; norm_num
theorem in_rt : In √(1 / 20) K.rt := (In.rat (by norm_num)).sqrt

theorem in_Jd : In (Dual.Jz √(1 / 20)) K.Jd := by
  have e : Dual.Jz √(1 / 20) = ∑ i ∈ range 12, aj (2 * i + 1) * (1 / (20 ^ i : ℕ) : ℝ) + rest √(1 / 20) 12 := by
    rw [rest, add_comm, sub_add_eq_add_sub, add_sub_assoc, left_eq_add, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_mul, rt_sq]; push_cast; rw [div_pow, one_pow]; ring
  rw [e]
  refine (In.sum (fun i => (in_aj i).mul (In.rat (by simp))) 12).add (In.hull In.zero (In.rat (x := 1 / 1000000000000000) (by norm_num)) (rest_nonneg rt_pos rt_lt.le 12) ?_)
  refine (rest_le rt_pos rt_lt 12).trans ?_
  rw [rt_sq]; norm_num

theorem G9_eq : Dual.Jz 0.9 = (1 - 2 * √(1 / 20) * Dual.Jz √(1 / 20)) / (9 / 10) := by
  have g := G_double (p := 1 / 20) (by norm_num) (by norm_num)
  have r := rt_pos
  have c : √(1 / 20) * (G √(1 / 20) / √(1 / 20)) = G √(1 / 20) := mul_div_cancel₀ _ r.ne'
  rw [Dual.Jz, Dual.Jz, mul_assoc, c, show (0.9 : ℝ) = 1 - 2 * (1 / 20) by norm_num, g, show (1 - 2 * (1 / 20) : ℝ) = 9 / 10 by norm_num]
theorem in_G9 : In (Dual.Jz 0.9) K.G9 := by
  rw [G9_eq]; exact (In.one.sub (((In.ofNat 2).mul in_rt).mul in_Jd)).div (In.rat (by norm_num))

/-! ## `E_q` -/

theorem in_y0 (h : In s S) : In (y0 s) (K.y0 S) := by
  have e : y0 s = k0 - 252 / 100 * s ^ 2 := by rw [y0]; ring
  rw [e]; exact in_k0.sub ((In.rat (by norm_num)).mul (In.sq h))
theorem in_hh (h : In s S) : In (hh s) (K.hh S) := by
  have e : hh s = (s ^ 2 * k0 + √(s * s ^ 2 * (2 / π - y0 s ^ 2))) * 20 := by rw [hh, show s * s ^ 2 = s ^ 3 by ring]; ring
  rw [e]
  exact (((In.sq h).mul in_k0).add ((h.mul (In.sq h)).mul (in_Ko.sub (In.sq (in_y0 h)))).sqrt).mul (In.ofNat 20)
theorem in_ww (h : In s S) : In (ww s) (K.ww S) := by
  have e : ww s = k0 / 6 * (3 * y0 s - √(3 + 17 * s ^ 2) - 105 / 100 * hh s) - √((1 - y0 s ^ 2) * (2 / 100 + 1 / 400 * (1 - 2 / π))) := by
    rw [ww]; norm_num
  rw [e]
  refine ((in_k0.div (In.ofNat 6)).mul ((((In.ofNat 3).mul (in_y0 h)).sub ((In.ofNat 3).add ((In.ofNat 17).mul (In.sq h))).sqrt).sub ((In.rat (by norm_num)).mul (in_hh h)))).sub ?_
  exact ((In.one.sub (In.sq (in_y0 h))).mul ((In.rat (by norm_num)).add ((In.rat (by norm_num)).mul (In.one.sub in_Ko)))).sqrt
theorem in_E9 (h : In s S) : In (E9 s) (K.E9 S) := by
  have e : E9 s = 2 * √(1 / 20) / (9 / 10) * (Dual.Jz √(1 / 20) - k0 * y0 s - ww s / 20) := by
    rw [E9, show (0.9 : ℝ) = 9 / 10 by norm_num]; ring
  rw [e]
  exact (((In.ofNat 2).mul in_rt).div (In.rat (by norm_num))).mul ((in_Jd.sub (in_k0.mul (in_y0 h))).sub ((in_ww h).div (In.ofNat 20)))

/-! ## `R_n` -/

theorem in_fee (h : In s S) (M : ℕ) : In (Rn 0.9 M (E9 s)) (K.fee M S) := by
  have e : Rn 0.9 M (E9 s) = (5 / 9) ^ (2 * M) * E9 s + ((5 / 9) ^ (2 * M) * (Dual.Jz 0.9 - ∑ i ∈ range M, aj (2 * i + 1) * (81 / 100) ^ i) -
      (2 / 3 - ∑ i ∈ range M, aj (2 * i + 1) * (1 / (4 ^ i : ℕ) : ℝ))) := by
    rw [Rn_eq (by norm_num) (by norm_num), rest, rest, show Dual.Jz (1 / 2) = 2 / 3 from G_half']
    have a : ∑ i ∈ range M, (0.9 : ℝ) ^ (2 * i) * aj (2 * i + 1) = ∑ i ∈ range M, aj (2 * i + 1) * (81 / 100) ^ i :=
      sum_congr rfl fun i _ => by rw [pow_mul]; norm_num; ring
    have b : ∑ i ∈ range M, (1 / 2 : ℝ) ^ (2 * i) * aj (2 * i + 1) = ∑ i ∈ range M, aj (2 * i + 1) * (1 / (4 ^ i : ℕ) : ℝ) :=
      sum_congr rfl fun i _ => by rw [pow_mul]; push_cast; rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]; ring
    rw [a, b, show (1 / 2 / 0.9 : ℝ) = 5 / 9 by norm_num]; ring
  have p : In ((5 / 9 : ℝ) ^ (2 * M)) (.pow (.rat 5 9) (2 * M)) := (In.rat (by norm_num)).pow _
  rw [e]
  refine (p.mul (in_E9 h)).add ((p.mul (in_G9.sub (In.sum (fun i => (in_aj i).mul ((In.rat (by norm_num)).pow i)) M))).sub ?_)
  exact (In.rat (by norm_num)).sub (In.sum (fun i => (in_aj i).mul (In.rat (by simp))) M)

theorem in_bet (M j : ℕ) : In (bet 0.9 M j) (K.bet M j) := by
  rw [bet, show (1 / 2 / 0.9 : ℝ) = 5 / 9 by norm_num]
  exact In.one.sub ((In.rat (by norm_num)).pow _)

theorem bet_pos (hM : 4 ≤ M) : 0 < bet 0.9 M 7 := by
  rw [bet, show (1 / 2 / 0.9 : ℝ) = 5 / 9 by norm_num, sub_pos]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- One step of the comparison. -/
theorem goal_one (hM : 4 ≤ M) {p q : ℕ} (hp : 0 < p) (hq : q ≤ 1300) {cost : Iv} (h1 : K.le (.nat 0) (K.fee M (.rat q 10000)) = true)
    (h2 : K.lt cost (.div (.sub (.rat 74 1000) (.div (K.fee M (.rat q 10000)) (K.sq (.rat p 10000)))) (K.bet M 7)) = true)
    (s0 : (p : ℝ) / 10000 ≤ s) (s1 : s ≤ (q : ℝ) / 10000) {X : ℝ} (hX : In X cost) : Rn 0.9 M (E9 s) + bet 0.9 M 7 * (X * s ^ 2) < 0.074 * s ^ 2 := by
  have Q := in_fee (s := (q : ℝ) / 10000) (S := .rat q 10000) (In.rat (by norm_num)) M
  have P : In ((p : ℝ) / 10000) (.rat p 10000) := In.rat (by norm_num)
  have p0' : (0 : ℝ) < p := by exact_mod_cast hp
  have p0 : (0 : ℝ) < (p : ℝ) / 10000 := by positivity
  have q1 : (q : ℝ) / 10000 ≤ 0.28 := by
    have : (q : ℝ) ≤ 1300 := by exact_mod_cast hq
    rw [div_le_iff₀ (by norm_num)]; linarith
  have b0 := bet_pos hM
  have a1 := le_of In.zero Q h1
  have a2 := lt_of hX (((In.rat (x := 0.074) (by norm_num)).sub (Q.div (In.sq P))).div (in_bet M 7)) h2
  rw [lt_div_iff₀ b0] at a2
  have m : Rn 0.9 M (E9 s) ≤ Rn 0.9 M (E9 ((q : ℝ) / 10000)) := Rn_mono (by norm_num) M (Every.Nine.E9_mono (p0.le.trans s0) s1 q1)
  have s2 : 0 < s ^ 2 := by have := p0.trans_le s0; positivity
  have m2 : Rn 0.9 M (E9 ((q : ℝ) / 10000)) ≤ Rn 0.9 M (E9 ((q : ℝ) / 10000)) / ((p : ℝ) / 10000) ^ 2 * s ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0.le s0 2) a1
  have a3 := mul_lt_mul_of_pos_right a2 s2
  linarith

/-- **The right side.** `X` is any number that is at most one enclosed by `cost`. -/
theorem right_side (hM : 4 ≤ M) {a b : ℕ} (ha : 0 < a) (hb : b ≤ 1300) {cost : Iv} (h : K.all (Nat.succ (Nat.div (Nat.sub b a) 3)) (fun i => K.goal M a b cost i) = true)
    (s0 : (a : ℝ) / 10000 ≤ s) (s1 : s ≤ (b : ℝ) / 10000) {X : ℝ} (hX : ∃ y, X ≤ y ∧ In y cost) :
    Rn 0.9 M (E9 s) + bet 0.9 M 7 * (X * s ^ 2) < 0.074 * s ^ 2 := by
  obtain ⟨y, hy, hY⟩ := hX
  have b0 := bet_pos hM
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sq_nonneg s)) b0.le)) ?_
  rw [div_le_iff₀ (by norm_num)] at s0
  rw [le_div_iff₀ (by norm_num)] at s1
  have ab : a ≤ b := by exact_mod_cast s0.trans s1
  -- the step that contains `s`
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊(s * 10000 - a) / 3⌋₊ := ⟨_, rfl⟩
  have x0 : 0 ≤ (s * 10000 - a) / 3 := by linarith
  have i1 : (i : ℝ) ≤ (s * 10000 - a) / 3 := by rw [hi]; exact Nat.floor_le x0
  have i2 : (s * 10000 - a) / 3 < i + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
  have i3 : a + 3 * i ≤ b := by
    have : (a : ℝ) + 3 * i ≤ b := by linarith
    exact_mod_cast this
  have i4 : i < Nat.succ (Nat.div (Nat.sub b a) 3) := by
    change i < (b - a) / 3 + 1
    omega
  have g := all_of h i i4
  have e1 : Nat.add a (Nat.mul 3 i) = a + 3 * i := rfl
  have e2 : Nat.add a (Nat.mul 3 (Nat.succ i)) = a + 3 * (i + 1) := rfl
  unfold K.goal at g
  simp only [e1, e2] at g
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
  have p1 : ((a + 3 * i : ℕ) : ℝ) / 10000 ≤ s := by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
  by_cases c : a + 3 * (i + 1) ≤ b
  · rw [Nat.ble_eq_true_of_le c] at g1 g2
    exact goal_one hM (by omega) (c.trans hb) g1 g2 p1 (by rw [le_div_iff₀ (by norm_num)]; push_cast; linarith) hY
  · rw [Bool.eq_false_iff.2 fun e => c (Nat.le_of_ble_eq_true e)] at g1 g2
    exact goal_one hM (by omega) hb g1 g2 p1 (by rw [le_div_iff₀ (by norm_num)]; exact s1) hY

/-- **`GoalSound`** of `Meet.lean`. -/
theorem goalSound : GoalSound := fun _ _ _ _ _ _ hM ha _ hb s0 s1 hy h => right_side (by omega) ha hb h s0 s1 hy

end
end Every.Band.Grid.Gl
