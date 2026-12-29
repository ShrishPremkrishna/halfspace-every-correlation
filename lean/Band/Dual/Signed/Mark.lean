import Band.Dual.Signed.Contract
import Band.Dual.Signed.Replace
import Band.Dual.Signed.TailS

/-! # `Signed`: the contraction on the sparse cube at one frequency

`y = x ^ 2`, `N = e^(y/2)`, `G_S = P ∏_{i ∈ S} (1 - L_i)` with `P = ∏ F_m ≥ 1`, `L_i = 1 - T_m/F_m`. The main term is `mt m v x`. -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C m x : ℝ}

/-- `(l-3) B (y² F_0/24 - y N/6)`. -/
def mt (m : ℝ) (v : Fin n → ℝ) (x : ℝ) : ℝ := (m - 3) * B4 v * ((x ^ 2) ^ 2 * F0 x / 24 - x ^ 2 * exp (x ^ 2 / 2) / 6)
/-- `w = b_i y`. -/
def ww (v : Fin n → ℝ) (x : ℝ) (i : Fin n) : ℝ := v i ^ 2 * x ^ 2
def Li (m : ℝ) (v : Fin n → ℝ) (x : ℝ) (i : Fin n) : ℝ := 1 - Tl m (ww v x i) / Fl m (ww v x i)

theorem ww_nonneg (v : Fin n → ℝ) (x : ℝ) (i : Fin n) : 0 ≤ ww v x i := by unfold ww; positivity
theorem B4_nonneg (v : Fin n → ℝ) : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
theorem b_le (v : Fin n → ℝ) (i : Fin n) : v i ^ 2 ≤ √(B4 v) := by
  refine le_sqrt_of_sq_le ?_
  rw [← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)

theorem GX_split (h : ∀ i, 1 ≤ Fl m (ww v x i)) (S : Finset (Fin n)) :
    GX m v S ∅ x = (∏ i, Fl m (ww v x i)) * ∏ i ∈ S, (1 - Li m v x i) := by
  have e : ∏ i ∈ S, (1 - Li m v x i) = ∏ i, if i ∈ S then 1 - Li m v x i else 1 := by rw [prod_ite_mem, univ_inter]
  rw [e, ← prod_mul_distrib, GX]
  refine prod_congr rfl fun i _ => ?_
  have h0 : Fl m (ww v x i) ≠ 0 := (one_pos.trans_le (h i)).ne'
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, Li, sub_sub_cancel]; rw [mul_div_cancel₀ _ h0, ww]
  · simp [hi, ww]

/-- `P = e^Λ`, with the two bounds of `Λ`. -/
theorem PF (hF : Fac10) (hv : ∑ i, v i ^ 2 = 1) (h4 : 4 ≤ m) (h20 : m ≤ 20) (x : ℝ) :
    ∃ L, ∏ i, Fl m (ww v x i) = exp L ∧ 0 ≤ L ∧ L ≤ m * B4 v * x ^ 4 / 24 ∧ L ≤ (m - 3) / 24 * B4 v * x ^ 4 + 0.0375 * D6 v * x ^ 6 := by
  obtain ⟨L, a, b, c, d, -⟩ := Pi_near hF hv h4 h20 x
  refine ⟨L, ?_, b, c, d⟩
  rw [Pi_Fl hv (by linarith)] at a
  exact mul_left_cancel₀ (exp_pos _).ne' a

theorem exp_56 {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 0.273) : exp L - 1 ≤ L + 0.56 * L ^ 2 := by
  have h := exp_bound' h0 (by linarith) (n := 4) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1), mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sub_nonneg.2 h1)]

/-- What `Fac10` gives for `L_i` in the near range. -/
theorem Li_near (hF : Fac10) (h4 : 4 ≤ m) (h20 : m ≤ 20) (hB : B4 v ≤ C) (hC : C ≤ 0.005) (hf : m * √C * Yo ≤ 9.8) (hx : x ^ 2 * √(B4 v) ≤ Yo * √C) (i : Fin n) :
    1 ≤ Fl m (ww v x i) ∧ 0 ≤ Li m v x i ∧ Li m v x i ≤ 1 ∧ Li m v x i ≤ m * x ^ 2 / 6 * v i ^ 2 ∧
      Li m v x i ≤ ((m - 3) / 6 * x ^ 2 + 0.225 * √C * (x ^ 2) ^ 2) * v i ^ 2 ∧
      ((m - 3) / 6 * x ^ 2 - bT m * √C * (x ^ 2) ^ 2) * v i ^ 2 ≤ Li m v x i := by
  have w0 := ww_nonneg v x i
  have y0 : 0 ≤ x ^ 2 := sq_nonneg x
  have b0 : 0 ≤ v i ^ 2 := sq_nonneg _
  have wr : ww v x i ≤ Yo * √C := by
    refine le_trans ?_ hx
    rw [ww, mul_comm]; exact mul_le_mul_of_nonneg_left (b_le v i) y0
  have bC : v i ^ 2 ≤ √C := (b_le v i).trans (sqrt_le_sqrt hB)
  have s1 : √C ≤ 0.0711 := by rw [sqrt_le_left (by norm_num)]; norm_num at hC ⊢; linarith
  have w1 : ww v x i ≤ 1 := by
    refine wr.trans ?_; rw [Yo]; norm_num at s1 ⊢; linarith
  have mw : m * ww v x i ≤ 9.8 := by
    refine le_trans ?_ hf
    have := mul_le_mul_of_nonneg_left wr (by linarith : 0 ≤ m)
    linarith
  obtain ⟨⟨f1, -, -, l0, lu, -⟩, g⟩ := hF m _ h4 h20 w0
  obtain ⟨t0, -, -, ll⟩ := g mw
  have fp := one_pos.trans_le f1
  have bt : 0 ≤ bT m := by unfold bT; positivity
  have ws : ww v x i ^ 2 ≤ √C * (x ^ 2) ^ 2 * v i ^ 2 := by
    have := mul_le_mul_of_nonneg_right bC (mul_nonneg (sq_nonneg (x ^ 2)) b0)
    rw [ww]; linarith
  have q := div_nonneg t0 fp.le
  refine ⟨f1, l0, by rw [Li]; linarith, ?_, ?_, ?_⟩
  · have e : m * x ^ 2 / 6 * v i ^ 2 = m / 6 * ww v x i := by rw [ww]; ring
    rw [e]; refine lu.trans ?_; nlinarith
  · refine lu.trans ?_
    have e : (m - 3) / 6 * ww v x i = (m - 3) / 6 * x ^ 2 * v i ^ 2 := by rw [ww]; ring
    rw [e]; linarith
  · refine le_trans ?_ ll
    have e : (m - 3) / 6 * ww v x i = (m - 3) / 6 * x ^ 2 * v i ^ 2 := by rw [ww]; ring
    have := mul_le_mul_of_nonneg_left ws bt
    rw [e]; linarith

variable (hF : Fac10) (h4 : 4 ≤ m) (h20 : m ≤ 20) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (hC : C ≤ 0.005) (hf : m * √C * Yo ≤ 9.8)
include hF h4 h20 hv hB hC hf

/-- `Signed`, upper bound, for `x ≤ R_0`. -/
theorem mark_up (hmC : m * C ≤ 0.033) (hx : x ^ 2 * √(B4 v) ≤ Yo * √C) :
    AA (sq2 v) x (fun S => GX m v S ∅ x - 1) ≤ mt m v x + B4 v * exp (x ^ 2 / 2) *
      (((m - 3) / 6 + bT m) * √C * (x ^ 2) ^ 2 + (m - 3) / 6 * C * ((x ^ 2) ^ 2 + (x ^ 2) ^ 3) / 2 + (m / 6) ^ 2 * C * (x ^ 2) ^ 3 / 2 +
        0.0375 * √C * (x ^ 2) ^ 3 + 0.56 * (m / 24) ^ 2 * C * (x ^ 2) ^ 4) := by
  have L (i : Fin n) := Li_near hF h4 h20 hB hC hf hx i
  have b0 (i : Fin n) : 0 ≤ sq2 v i := sq_nonneg _
  have B0 := B4_nonneg v
  have C0 : 0 ≤ C := B0.trans hB
  have s0 := sqrt_nonneg C
  have y0 : 0 ≤ x ^ 2 := sq_nonneg x
  have bt : 0 ≤ bT m := by unfold bT; positivity
  have a0 : 0 ≤ (m - 3) / 6 := by linarith
  obtain ⟨Λ, e, l0, l1, l2⟩ := PF hF hv h4 h20 x
  have P1 : 1 ≤ ∏ i, Fl m (ww v x i) := by rw [e]; exact one_le_exp l0
  set y := x ^ 2 with hy
  set A := (m - 3) / 6 * y - bT m * √C * y ^ 2 with hA
  -- pointwise in `S`
  have pt (S : Finset (Fin n)) : GX m v S ∅ x - 1 ≤ (exp Λ - 1) * 1 + ((-((m - 3) / 6 * y)) * ∑ i ∈ S, sq2 v i + ((bT m * √C * y ^ 2) * ∑ i ∈ S, sq2 v i +
      (m * y / 6) ^ 2 / 2 * ∑ i ∈ S, sq2 v i * ∑ k ∈ S.erase i, sq2 v k)) := by
    have b := bonferroni (fun i => (L i).2.1) (fun i => (L i).2.2.1) S
    have p1 : ∏ i ∈ S, (1 - Li m v x i) ≤ 1 := prod_le_one₀ (fun i _ => sub_nonneg.2 (L i).2.2.1) fun i _ => by linarith [(L i).2.1]
    have s1 : A * ∑ i ∈ S, sq2 v i ≤ ∑ i ∈ S, Li m v x i := by rw [mul_sum]; exact sum_le_sum fun i _ => (L i).2.2.2.2.2
    have s2 : ∑ i ∈ S, Li m v x i * ∑ k ∈ S.erase i, Li m v x k ≤ (m * y / 6) ^ 2 * ∑ i ∈ S, sq2 v i * ∑ k ∈ S.erase i, sq2 v k := by
      rw [mul_sum]; refine sum_le_sum fun i _ => ?_
      have : (m * y / 6) ^ 2 * (sq2 v i * ∑ k ∈ S.erase i, sq2 v k) = (m * y / 6 * sq2 v i) * ∑ k ∈ S.erase i, m * y / 6 * sq2 v k := by rw [← mul_sum]; ring
      rw [this]
      exact mul_le_mul (L i).2.2.2.1 (sum_le_sum fun k _ => (L k).2.2.2.1) (sum_nonneg fun k _ => (L k).2.1) (mul_nonneg (by positivity) (b0 i))
    rw [GX_split (fun i => (L i).1), ← e]
    have h := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 p1)
    rw [hA] at s1
    linarith
  refine (AA_mono b0 pt).trans ?_
  rw [AA_add, AA_add, AA_add, AA_mul, AA_mul, AA_mul, AA_mul]
  have o := (AA_one (x := x) b0 hv).1
  obtain ⟨wu, wl⟩ := AA_w (x := x) b0 hv
  have pr := AA_pair (x := x) b0 hv
  rw [B4_eq, D6_eq] at wl
  rw [B4_eq] at wu pr
  have N0 := exp_pos (x ^ 2 / 2)
  have f0 := F0_le x
  have F00 : 0 ≤ F0 x := (F0_sum x).nonneg fun l => wt_nonneg x l
  have D1 := D6_le hB
  have E0 : 0 ≤ exp Λ - 1 := by linarith [one_le_exp l0]
  have x4 : x ^ 4 = y ^ 2 := by rw [hy]; ring
  have x6 : x ^ 6 = y ^ 3 := by rw [hy]; ring
  rw [x4] at l1 l2; rw [x6] at l2
  rw [← hy] at wu wl pr f0 N0
  have ys : y ^ 2 * B4 v ≤ Yo ^ 2 * C := by
    have := pow_le_pow_left₀ (mul_nonneg y0 (sqrt_nonneg _)) hx 2
    rwa [mul_pow, mul_pow, sq_sqrt B0, sq_sqrt C0] at this
  have l3 : Λ ≤ 0.273 := by
    refine l1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left ys (by linarith : 0 ≤ m)
    have h2 := mul_le_mul_of_nonneg_left hmC (sq_nonneg Yo)
    have h3 : Yo ^ 2 * 0.033 ≤ 6.53 := by rw [Yo]; norm_num
    linarith
  have ex := exp_56 l0 l3
  have l4 : Λ ^ 2 ≤ (m / 24) ^ 2 * (C * B4 v) * y ^ 4 := by
    refine (pow_le_pow_left₀ l0 l1 2).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB B0) (show 0 ≤ (m / 24) ^ 2 * y ^ 4 by positivity)
    linarith
  -- the three pieces
  have q1 : (exp Λ - 1) * AA (sq2 v) x (fun _ => 1) ≤ (m - 3) / 24 * B4 v * y ^ 2 * F0 x + (0.0375 * √C * B4 v * y ^ 3 + 0.56 * ((m / 24) ^ 2 * (C * B4 v) * y ^ 4)) * exp (y / 2) := by
    refine (mul_le_mul_of_nonneg_left o E0).trans ?_
    have k1 : exp Λ - 1 ≤ (m - 3) / 24 * B4 v * y ^ 2 + (0.0375 * √C * B4 v * y ^ 3 + 0.56 * ((m / 24) ^ 2 * (C * B4 v) * y ^ 4)) := by
      have := mul_le_mul_of_nonneg_right D1 (show 0 ≤ 0.0375 * y ^ 3 by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_right k1 F00).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left f0 (by positivity))
  have q2 := mul_le_mul_of_nonneg_left wl (show 0 ≤ (m - 3) / 6 * y by positivity)
  have q2a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D1 (show 0 ≤ y * exp (y / 2) by positivity)) (show 0 ≤ (m - 3) / 6 * y by positivity)
  have q2b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB B0) (show 0 ≤ (m - 3) / 6 * y * ((y + y ^ 2) * exp (y / 2)) / 2 by positivity)
  have q3 := mul_le_mul_of_nonneg_left wu (show 0 ≤ bT m * √C * y ^ 2 by positivity)
  have q4 := mul_le_mul_of_nonneg_left pr (show 0 ≤ (m * y / 6) ^ 2 / 2 by positivity)
  have q4a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB B0) (show 0 ≤ (m * y / 6) ^ 2 / 2 * (y * exp (y / 2)) by positivity)
  rw [mt, ← hy]
  linarith

omit hF h4 h20 hv hB hC hf in
theorem union_low {L : Fin n → ℝ} (h0 : ∀ i, 0 ≤ L i) (h1 : ∀ i, L i ≤ 1) (S : Finset (Fin n)) : 1 - ∑ i ∈ S, L i ≤ ∏ i ∈ S, (1 - L i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have a1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 a))
    have a2 := mul_nonneg (h0 a) (sum_nonneg fun i (_ : i ∈ S) => h0 i)
    linarith

/-- `Signed`, lower bound, for `y ≤ .51`. -/
theorem mark_low (hmC : m * C ≤ 0.033) (hy : x ^ 2 ≤ 0.51) :
    mt m v x - B4 v * exp (x ^ 2 / 2) * (0.225 * 1.002 * √C * (x ^ 2) ^ 2 + 0.002 * ((m - 3) / 6) * x ^ 2 + (m - 3) / 6 / 4 * (x ^ 2) ^ 2) ≤
      AA (sq2 v) x (fun S => GX m v S ∅ x - 1) := by
  have B0 := B4_nonneg v
  have C0 : 0 ≤ C := B0.trans hB
  have s0 := sqrt_nonneg C
  have hx : x ^ 2 * √(B4 v) ≤ Yo * √C :=
    mul_le_mul (hy.trans (by rw [Yo]; norm_num)) (sqrt_le_sqrt hB) (sqrt_nonneg _) (by rw [Yo]; positivity)
  have L (i : Fin n) := Li_near hF h4 h20 hB hC hf hx i
  have b0 (i : Fin n) : 0 ≤ sq2 v i := sq_nonneg _
  have y0 : 0 ≤ x ^ 2 := sq_nonneg x
  have a0 : 0 ≤ (m - 3) / 6 := by linarith
  obtain ⟨Λ, e, l0, l1, -⟩ := PF hF hv h4 h20 x
  have P1 : 1 ≤ ∏ i, Fl m (ww v x i) := by rw [e]; exact one_le_exp l0
  have P2 : ∏ i, Fl m (ww v x i) ≤ 1.002 := by
    have h1 : m * B4 v * x ^ 4 / 24 ≤ 0.001 := by
      have a := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ m)
      have b : x ^ 4 ≤ 0.2601 := by nlinarith
      have := mul_le_mul (a.trans hmC) b (by positivity) (by norm_num)
      linarith
    have := exp_56 l0 (by linarith)
    rw [e]; nlinarith
  set y := x ^ 2 with hyd
  have pt (S : Finset (Fin n)) : (-(1.002 * ((m - 3) / 6 * y + 0.225 * √C * y ^ 2))) * ∑ i ∈ S, sq2 v i ≤ GX m v S ∅ x - 1 := by
    have b : 1 - ∑ i ∈ S, Li m v x i ≤ ∏ i ∈ S, (1 - Li m v x i) := union_low (fun i => (L i).2.1) (fun i => (L i).2.2.1) S
    have s1 : ∑ i ∈ S, Li m v x i ≤ ((m - 3) / 6 * y + 0.225 * √C * y ^ 2) * ∑ i ∈ S, sq2 v i := by rw [mul_sum]; exact sum_le_sum fun i _ => (L i).2.2.2.2.1
    have s2 : 0 ≤ ∑ i ∈ S, Li m v x i := sum_nonneg fun i _ => (L i).2.1
    rw [GX_split fun i => (L i).1]
    have h1 := mul_le_mul_of_nonneg_left b (zero_le_one.trans P1)
    have h2 := mul_le_mul_of_nonneg_right P2 s2
    linarith
  refine le_trans ?_ (AA_mono b0 pt)
  rw [AA_mul]
  have wu := (AA_w (x := x) b0 hv).1
  rw [B4_eq] at wu
  have f0 := F0_le x
  rw [← hyd] at wu f0
  have q := mul_le_mul_of_nonneg_left wu (show 0 ≤ 1.002 * ((m - 3) / 6 * y + 0.225 * √C * y ^ 2) by positivity)
  have k := mul_le_mul_of_nonneg_left f0 (show 0 ≤ (m - 3) / 6 * (B4 v * y ^ 2 / 4) by positivity)
  rw [mt, ← hyd]
  linarith

end
end Every.Band.Dual.Sig
