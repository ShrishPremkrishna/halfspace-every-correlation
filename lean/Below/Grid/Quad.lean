import Below.Grid.QuadB
import Below.Grid.Damped

/-! # The quadrature: `quadSound` -/
namespace Every.Band.Grid
open Real Finset MeasureTheory Every.Erasure.Wide Every.Band.Dual Every.Band.Dual.Cert Every.Band.Copy
noncomputable section
variable {H s sa sb R L a : ℝ} {N : ℕ} {Hi Sa Sb Ri : Iv}

/-- An upper sum over `N` equal bins of `(0, L]`. -/
theorem quad (hL : 0 < L) (hN : 0 < N) (ha : 0 ≤ a) {g : ℝ → ℝ} {c : ℕ → ℝ} (c0 : ∀ i < N, 0 ≤ c i) (hi : IntegrableOn (fun t => km (t / L) * g t) (Set.Ioi a))
    (h : ∀ i < N, ∀ t, a < t → L * i / N < t → t ≤ L * (i + 1) / N → km (t / L) * g t ≤ c i) :
    ∫ t in Set.Ioi a, km (t / L) * g t ≤ L / N * ∑ i ∈ range N, c i := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set B : ℕ → Set ℝ := fun i => Set.Ioc (L * i / N) (L * (i + 1) / N)
  set F : ℝ → ℝ := fun t => ∑ i ∈ range N, (B i).indicator (fun _ => c i) t with hF
  have i1 : ∀ i ∈ range N, Integrable ((B i).indicator fun _ => c i) := fun i _ => by
    rw [integrable_indicator_iff measurableSet_Ioc]; exact integrableOn_const (by simp)
  have iF : Integrable F := integrable_finsetSum _ i1
  have F0 : ∀ t, 0 ≤ F t := fun t => sum_nonneg fun i hi => Set.indicator_nonneg (fun _ _ => c0 i (mem_range.1 hi)) t
  have p : ∀ t ∈ Set.Ioi a, km (t / L) * g t ≤ F t := fun t ht => by
    have t0 : 0 < t := ha.trans_lt ht
    by_cases hl : t ≤ L
    · have q0 : 0 < t * N / L := by positivity
      obtain ⟨i, hi⟩ : ∃ i, ⌈t * N / L⌉₊ = i + 1 := ⟨⌈t * N / L⌉₊ - 1, by have := Nat.ceil_pos.2 q0; omega⟩
      have b1 := Nat.le_ceil (t * N / L)
      have b2 := Nat.ceil_lt_add_one q0.le
      rw [hi] at b1 b2; push_cast at b1 b2
      have iN : i < N := by
        have : ⌈t * N / L⌉₊ ≤ N := Nat.ceil_le.2 (by rw [div_le_iff₀ hL]; nlinarith)
        omega
      have m1 : L * i / N < t := by
        rw [div_lt_iff₀ N0]; have : (i : ℝ) < t * N / L := by linarith
        rw [lt_div_iff₀ hL] at this; linarith
      have m2 : t ≤ L * (i + 1) / N := by
        rw [le_div_iff₀ N0]; rw [div_le_iff₀ hL] at b1; linarith
      refine (h i iN t ht m1 m2).trans ?_
      have := single_le_sum (f := fun i => (B i).indicator (fun _ => c i) t) (fun j hj => Set.indicator_nonneg (fun _ _ => c0 j (mem_range.1 hj)) t) (mem_range.2 iN)
      rwa [Set.indicator_of_mem (show t ∈ B i from ⟨m1, m2⟩)] at this
    · rw [km_out (by rw [le_div_iff₀ hL]; linarith), zero_mul]; exact F0 t
  refine (setIntegral_mono_on hi iF.integrableOn measurableSet_Ioi p).trans ((setIntegral_le_integral iF (Filter.Eventually.of_forall F0)).trans (le_of_eq ?_))
  rw [hF, integral_finsetSum _ i1, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by gcongr; linarith), smul_eq_mul]; ring

theorem LH_zc (H0 : 0 < H) (s0 : 0 < s) : LH H s = zcR / (H * s) := by unfold LH zcR; field_simp; norm_num
/-- A bin in the letter `z = H s t`. -/
theorem bin (H0 : 0 < H) (s0 : 0 < s) {t : ℝ} {i : ℕ} (h0 : LH H s * i / N < t) (h1 : t ≤ LH H s * (i + 1) / N) : ziR N i ≤ H * s * t ∧ H * s * t ≤ ziR N (i + 1) := by
  have p : 0 < H * s := mul_pos H0 s0
  have e : ∀ x : ℝ, H * s * (LH H s * x / N) = zcR * x / N := fun x => by rw [LH_zc H0 s0]; field_simp
  constructor
  · rw [ziR, ← e]; exact mul_le_mul_of_nonneg_left h0.le p.le
  · rw [ziR, Nat.cast_add_one, ← e]; exact mul_le_mul_of_nonneg_left h1 p.le

theorem in_dz (N : ℕ) : In (zcR / N) (K.dz N) := by unfold K.dz; iv [in_zc]

/-- The setting: `s ∈ [sa, sb]`. -/
structure Rng (H s sa sb : ℝ) (N : ℕ) (Hi Sa Sb : Iv) : Prop where
  H0 : 0 < H
  a0 : 0 < sa
  h1 : sa ≤ s
  h2 : s ≤ sb
  b1 : sb < 1
  N0 : 0 < N
  iH : In H Hi
  ia : In sa Sa
  ib : In sb Sb

theorem JQ_ok (h : Rng H s sa sb N Hi Sa Sb) : Le (J0D H s) (K.JQ Hi Sa Sb N) := by
  obtain ⟨H0, a0, h1, h2, b1, N0, iH, ia, ib⟩ := h
  have s0 := a0.trans_le h1
  have sb0 := s0.trans_le h2
  have hL := LH_pos s0 H0
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  choose m m0 mi mb using mu_ok iH ib H0 b1 N
  set r := sb / sa with hr
  set b := sb / s with hb
  have b1' : 1 ≤ b := (one_le_div s0).2 h2
  have br : b ≤ r := div_le_div_of_nonneg_left sb0.le a0 h1
  set x : ℕ → ℝ := fun i => 45 / 1000 * m i with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => mul_nonneg (by norm_num) (m0 i)
  set c : ℕ → ℝ := fun i => kpR N i * (eUR (x i) * max 1 (r / (1 + 2 * x i * (r - 1)))) with hc
  have ic : ∀ i, In (c i) (K.tJ Hi Sb (Iv.div Sb Sa) N i) := fun i => by
    have := mi i
    simp only [hc, hx, hr]; unfold K.tJ; dsimp only; iv [in_kp, in_eU]
  have kp0 : ∀ i < N, 0 ≤ kpR N i := fun i hi =>
    (km_bin hi one_pos (t := 1 * (i + 1) / N) (by gcongr; linarith) le_rfl).2
  have key := quad (N := N) hL N0 le_rfl (g := fun t => exp (-((1 - 0.91) * mu0 H s t / 2))) (c := fun i => kpR N i * exp (-(x i * b ^ 2)))
    (fun i hi => mul_nonneg (kp0 i hi) (exp_pos _).le)
    (km_int hL (C := 1) (by have := mu0_meas H s; fun_prop) (fun t _ => (exp_pos _).le) fun t _ => exp_le_one_iff.2 (by have := mu0_nn (s := s) H t; norm_num; linarith))
    fun i hi t _ t1 t2 => by
      obtain ⟨z1, z2⟩ := bin (N := N) H0 s0 t1 t2
      have := mb i s t s0 h2 z1 z2
      refine mul_le_mul (km_bin hi hL t1 t2).1 (exp_le_exp.2 ?_) (exp_pos _).le (kp0 i hi)
      simp only [hx]; norm_num; linarith
  refine ⟨zcR / N * (∑ i ∈ range N, c i) / (π * (H * sb)), ?_, ?_⟩
  · have S : ∑ i ∈ range N, kpR N i * exp (-(x i * b ^ 2)) ≤ s / sb * ∑ i ∈ range N, c i := by
      rw [mul_sum]; refine sum_le_sum fun i hi => ?_
      have o := (outer (x0 i) b1' br).trans (mul_le_mul_of_nonneg_right (eUR_ge (x0 i)) (le_max_of_le_left zero_le_one))
      have o2 := mul_le_mul_of_nonneg_left o (kp0 i (mem_range.1 hi))
      rw [div_mul_eq_mul_div, le_div_iff₀ sb0]
      have o3 := mul_le_mul_of_nonneg_left o2 s0.le
      refine (le_of_eq ?_).trans o3
      rw [hb]; field_simp
    have p := pi_pos
    unfold J0D
    refine (mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left S (by positivity))) (by positivity)).trans (le_of_eq ?_)
    rw [LH_zc H0 s0]; field_simp
  · unfold K.JQ
    exact ((in_dz N).mul (In.sum ic N)).div (in_pi.mul (iH.mul ib))

/-- The other two integrals: `q t ≤ p (H s) / z^j` with the cut at `c` in the letter `z`. -/
theorem tail_ok (h : Rng H s sa sb N Hi Sa Sb) (ha : 0 < a) {e c : ℝ} (e0 : 0 < e) (c0 : 0 < c) (hc : c ≤ H * s * a) {j : ℕ} {F : ℕ → Iv}
    (hF : ∀ i m, 0 ≤ m → In m (K.mu Hi Sb N i) → ∃ f, In f (F i) ∧ ((ziR N (i + 1) < c ∧ f = 0) ∨ f = kpR N i * eUR (m / e) / max (ziR N i) c ^ j)) :
    ∃ S, In S (Iv.sum F N) ∧ ∫ t in Set.Ioi a, km (t / LH H s) * (exp (-(mu0 H s t / e)) / t ^ j) ≤ LH H s / N * ((H * s) ^ j * S) := by
  obtain ⟨H0, a0, h1, h2, b1, N0, iH, ia, ib⟩ := h
  have s0 := a0.trans_le h1
  have p : 0 < H * s := mul_pos H0 s0
  have hL := LH_pos s0 H0
  choose m m0 mi mb using mu_ok iH ib H0 b1 N
  choose f fi ff using fun i => hF i (m i) (m0 i) (mi i)
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have kp0 : ∀ i < N, 0 ≤ kpR N i := fun i hi => (km_bin hi one_pos (t := 1 * (i + 1) / N) (by gcongr; linarith) le_rfl).2
  have M0 : ∀ i, 0 < max (ziR N i) c := fun i => c0.trans_le (le_max_right _ _)
  have eU0 : ∀ i, 0 ≤ eUR (m i / e) := fun i => (exp_pos _).le.trans (eUR_ge (div_nonneg (m0 i) e0.le))
  have f0 : ∀ i < N, 0 ≤ f i := fun i hi => by
    rcases ff i with ⟨_, g⟩ | g
    · exact g.ge
    · rw [g]; exact div_nonneg (mul_nonneg (kp0 i hi) (eU0 i)) (pow_pos (M0 i) j).le
  refine ⟨∑ i ∈ range N, f i, In.sum fi N, ?_⟩
  have key := quad (N := N) hL N0 ha.le (g := fun t => exp (-(mu0 H s t / e)) / t ^ j) (c := fun i => (H * s) ^ j * f i) (fun i hi => mul_nonneg (by positivity) (f0 i hi))
    (km_int hL (C := 1 / a ^ j) (by have := mu0_meas H s; fun_prop) (fun t ht => div_nonneg (exp_pos _).le (pow_pos (ha.trans ht) j).le) fun t ht =>
      div_le_div₀ zero_le_one (exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mu0_nn H t) e0.le))) (pow_pos ha j) (pow_le_pow_left₀ ha.le ht.le j))
    fun i hi t ht t1 t2 => by
      obtain ⟨z1, z2⟩ := bin (N := N) H0 s0 t1 t2
      have t0 : 0 < t := ha.trans ht
      have zc' : c ≤ H * s * t := hc.trans (mul_le_mul_of_nonneg_left ht.le p.le)
      rcases ff i with ⟨g, _⟩ | g
      · exact absurd (g.trans_le (zc'.trans z2)) (lt_irrefl _)
      rw [g]
      have q := mb i s t s0 h2 z1 z2
      have q1 : m i ≤ mu0 H s t := by
        refine le_trans ?_ q
        have : (1 : ℝ) ≤ (sb / s) ^ 2 := one_le_pow₀ ((one_le_div s0).2 h2)
        exact le_mul_of_one_le_right (m0 i) this
      have q2 : exp (-(mu0 H s t / e)) ≤ eUR (m i / e) := (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right q1 e0.le))).trans (eUR_ge (div_nonneg (m0 i) e0.le))
      have q3 : max (ziR N i) c ^ j ≤ (H * s * t) ^ j := pow_le_pow_left₀ (M0 i).le (max_le z1 zc') j
      have q4 : exp (-(mu0 H s t / e)) / (H * s * t) ^ j ≤ eUR (m i / e) / max (ziR N i) c ^ j := div_le_div₀ (eU0 i) q2 (pow_pos (M0 i) j) q3
      have q5 : (H * s) ^ j * (exp (-(mu0 H s t / e)) / (H * s * t) ^ j) = exp (-(mu0 H s t / e)) / t ^ j := by
        rw [mul_pow (H * s) t, mul_div_assoc', mul_div_mul_left _ _ (pow_pos p j).ne']
      calc _ = km (t / LH H s) * ((H * s) ^ j * (exp (-(mu0 H s t / e)) / (H * s * t) ^ j)) := by rw [q5]
        _ ≤ kpR N i * ((H * s) ^ j * (eUR (m i / e) / max (ziR N i) c ^ j)) :=
          mul_le_mul (km_bin hi hL t1 t2).1 (mul_le_mul_of_nonneg_left q4 (by positivity)) (mul_nonneg (by positivity) (div_nonneg (exp_pos _).le (by positivity))) (kp0 i hi)
        _ = _ := by ring
  rwa [← mul_sum] at key

theorem MQ_ok (h : Rng H s sa sb N Hi Sa Sb) :
    Le (2 / π / s ^ 2 * ∫ t in Set.Ioi (π / (2 * √s)), km (t / LH H s) * exp (-(mu0 H s t / 2)) / t ^ 2) (K.MQ Hi Sa Sb N) := by
  have ⟨H0, a0, h1, h2, b1, N0, iH, ia, ib⟩ := h
  have s0 := a0.trans_le h1
  have q0 := sqrt_pos.2 s0
  have p0 := pi_pos
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have ic : In (π * H * √sa / 2) (Iv.div (Iv.mul (Iv.mul K.pi Hi) (Iv.sqrt Sa)) (Iv.nat 2)) := ((in_pi.mul iH).mul ia.sqrt).div (In.ofNat 2)
  obtain ⟨S, iS, hS⟩ := tail_ok h (a := π / (2 * √s)) (by positivity) (e := 2) two_pos (c := π * H * √sa / 2) (by have := sqrt_pos.2 a0; positivity)
    (by
      have e : H * s * (π / (2 * √s)) = π * H * √s / 2 := by
        rw [show H * s * (π / (2 * √s)) = H * (√s * √s) * (π / (2 * √s)) by rw [mul_self_sqrt s0.le]]; field_simp
      rw [e]; have := sqrt_le_sqrt h1; gcongr) (j := 2) (F := K.tM Hi Sb (Iv.div (Iv.mul (Iv.mul K.pi Hi) (Iv.sqrt Sa)) (Iv.nat 2)) N)
    fun i m m0 mi => by
      unfold K.tM
      cases c : K.lt (K.zi N (Nat.succ i)) (Iv.div (Iv.mul (Iv.mul K.pi Hi) (Iv.sqrt Sa)) (Iv.nat 2))
      · refine ⟨_, ?_, Or.inr rfl⟩
        rw [sq (max _ _)]
        rw [Bool.cond_false]; iv [in_kp, in_eU, qin_sq, in_zi]
      · exact ⟨0, In.zero, Or.inl ⟨lt_sound c (in_zi N (i + 1)) ic, rfl⟩⟩
  refine ⟨Dual.Ko * H * (zcR / N) / sa * S, ?_, ?_⟩
  · have e : (fun t => km (t / LH H s) * exp (-(mu0 H s t / 2)) / t ^ 2) = fun t => km (t / LH H s) * (exp (-(mu0 H s t / 2)) / t ^ 2) := by funext t; ring
    have I0 : 0 ≤ ∫ t in Set.Ioi (π / (2 * √s)), km (t / LH H s) * (exp (-(mu0 H s t / 2)) / t ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (km_nn _) (by positivity)
    have hz := zc_pos
    have S0 : 0 ≤ S := by
      have := I0.trans hS
      rw [LH_zc H0 s0, ← mul_assoc] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)
    rw [e]
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
    calc _ = Dual.Ko * H * (zcR / N) / s * S := by rw [LH_zc H0 s0]; unfold Dual.Ko; field_simp
      _ ≤ _ := by unfold Dual.Ko; gcongr
  · unfold K.MQ
    exact (((in_Ko.mul iH).mul (in_dz N)).div ia).mul iS

theorem TQ_ok (h : Rng H s sa sb N Hi Sa Sb) (R0 : 0 < R) (iR : In R Ri) : Le (TtD H R s) (K.TQ Hi Ri Sa Sb N) := by
  have ⟨H0, a0, h1, h2, b1, N0, iH, ia, ib⟩ := h
  have s0 := a0.trans_le h1
  have p0 := pi_pos
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have ic : In (R * H * sa) (Iv.mul (Iv.mul Ri Hi) Sa) := (iR.mul iH).mul ia
  obtain ⟨S, iS, hS⟩ := tail_ok h (a := R) R0 (e := 4) four_pos (c := R * H * sa) (by positivity)
    (by have := mul_le_mul_of_nonneg_left h1 (mul_pos R0 H0).le; linarith) (j := 1) (F := K.tT Hi Sb (Iv.mul (Iv.mul Ri Hi) Sa) N)
    fun i m m0 mi => by
      unfold K.tT
      cases c : K.lt (K.zi N (Nat.succ i)) (Iv.mul (Iv.mul Ri Hi) Sa)
      · refine ⟨_, ?_, Or.inr rfl⟩
        rw [pow_one]
        rw [Bool.cond_false]; iv [in_kp, in_eU, in_zi]
      · exact ⟨0, In.zero, Or.inl ⟨lt_sound c (in_zi N (i + 1)) ic, rfl⟩⟩
  refine ⟨√2 * Dual.Ko * (zcR / N) / sa * S, ?_, ?_⟩
  · have e : (fun t => km (t / LH H s) * exp (-(mu0 H s t / 4)) / t) = fun t => km (t / LH H s) * (exp (-(mu0 H s t / 4)) / t ^ 1) := by funext t; rw [pow_one]; ring
    have I0 : 0 ≤ ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-(mu0 H s t / 4)) / t ^ 1) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (km_nn _) (div_nonneg (exp_pos _).le (pow_pos (R0.trans ht) 1).le)
    have hz := zc_pos
    have S0 : 0 ≤ S := by
      have := I0.trans hS
      rw [LH_zc H0 s0, ← mul_assoc] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)
    unfold TtD
    rw [e]
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
    calc _ = √2 * Dual.Ko * (zcR / N) / s * S := by rw [LH_zc H0 s0]; unfold Dual.Ko; field_simp
      _ ≤ _ := by unfold Dual.Ko; gcongr
  · unfold K.TQ
    exact ((((In.ofNat 2).sqrt.mul in_Ko).mul (in_dz N)).div ia).mul iS

theorem Le.add_in {x y : ℝ} {I J : Iv} (h : In x I) (g : Le y J) : Le (x + y) (Iv.add I J) := by
  obtain ⟨z, a, b⟩ := g; exact ⟨x + z, by linarith, h.add b⟩

theorem m0_ok {d db : ℝ} {Db : Iv} (h : Rng H s sa sb N Hi Sa Sb) (d0 : 0 ≤ d) (hd : d ≤ db) (id : In db Db) : Le (m0D H s d) (K.m0 Hi Sa Sb Db N) := by
  obtain ⟨y, y1, y2⟩ := MQ_ok h
  have s0 := h.a0.trans_le h.h1
  have iH := h.iH
  have ib := h.ib
  refine ⟨k0 * (227 / 100 * H * (227 / 100 * H) / 24 + 1 / 12 + 105 / 1000 * (sb * db)) + y, ?_, ?_⟩
  · refine add_le_add ?_ y1
    have k : 0 ≤ k0 := by unfold k0; positivity
    have e : (2.27 * H) ^ 2 / 24 + 1 / 12 + 0.105 * (s * d) ≤ 227 / 100 * H * (227 / 100 * H) / 24 + 1 / 12 + 105 / 1000 * (sb * db) := by
      have := mul_le_mul h.h2 hd d0 (s0.le.trans h.h2)
      norm_num; nlinarith
    exact mul_le_mul_of_nonneg_left e k
  · unfold K.m0
    refine In.add ?_ y2
    iv [in_k0, qin_sq]

/-- What the flag of a row gives. -/
theorem quadSound : QuadSound := fun r s d hr hm hsd => by
  have hs := hr
  simp only [K.Row.side, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
  obtain ⟨⟨⟨a0, b1⟩, R0, H0, H1⟩, ⟨N0, -⟩, -⟩ := hs
  have a0' : (0 : ℝ) < r.a := by exact_mod_cast a0
  have b1' : (r.b : ℝ) ≤ 1300 := by exact_mod_cast b1
  have R0' : (0 : ℝ) < r.R := by exact_mod_cast R0
  have H0' : (0 : ℝ) < r.H := by exact_mod_cast H0
  have h : Rng r.Hr s (r.a / 10000) (r.b / 10000) r.N r.Hv r.sa r.sb :=
    ⟨by unfold K.Row.Hr; positivity, by positivity, hm.s0, hm.s1, by linarith, N0, In.rat (by unfold K.Row.Hr; norm_num), In.rat (by norm_num), In.rat (by norm_num)⟩
  have s0 := h.a0.trans_le h.h1
  exact ⟨JQ_ok h, m0_ok h (s0.le.trans hsd) hm.d1 (In.rat (by norm_num)), TQ_ok h (by unfold K.Row.Rr; positivity) (In.rat (by unfold K.Row.Rr; norm_num))⟩

end
end Every.Band.Grid
