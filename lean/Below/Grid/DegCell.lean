import Below.Grid.DegPt
import Below.Grid.Six
import Below.Grid.DegMeet

/-! # One degree: the pointwise bound of the price of one set from the checked cells (`CellSound` of DegMeet) -/
namespace Every.Band.Grid
open Real Finset Every.Band.Dual.Cert
noncomputable section

theorem find_cell {t : ℝ} {m : ℕ} (hm : 0 < m) (t0 : 0 ≤ t) (t1 : t ≤ m) : ∃ i < m, (i : ℝ) ≤ t ∧ t ≤ (i + 1 : ℕ) := by
  by_cases c : ⌊t⌋₊ < m
  · exact ⟨_, c, Nat.floor_le t0, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := (Nat.le_floor_iff t0).1 (not_lt.1 c)
    exact ⟨j, by omega, le_trans (by push_cast; linarith) this, t1⟩

theorem in_ui {u : ℝ} {l m i : ℕ} (h1 : √((2 * l + 1 : ℕ) : ℝ) * i / m ≤ u) (h2 : u ≤ √((2 * l + 1 : ℕ) : ℝ) * (i + 1 : ℕ) / m) : In u (K.ui l m i) := fun k => by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  have r := (In.nat (2 * l + 1)).sqrt
  have a := ((r.mul (In.nat i)).div (In.nat m)) k1
  have b := ((r.mul (In.nat (i + 1))).div (In.nat m)) k2
  exact ⟨a.1.trans (mul_le_mul_of_nonneg_right h1 N0.le), (mul_le_mul_of_nonneg_right h2 N0.le).trans b.2⟩

/-- The two bounds of `e_S`; `E²` is replaced by `B E` in the upper one. -/
def eL (R s c d : ℝ) (k : ℕ) (u v : ℝ) : ℝ := Ji R k 0 (s * u) - c * Ji R k 1 (s * u) / 24 - (s * s * (1 - v) / 12 + 8 / 1000 * (s * s * v)) * Ji R k 2 (s * u) - 41 / 1000 * (s * (s * s) * d) * Ji R k 3 (s * u) - 1
def eH (R s c : ℝ) (k : ℕ) (u v : ℝ) : ℝ := Ji R k 0 (s * u) - c * Ji R k 1 (s * u) / 40 - s * s * (1 - v) / 12 * (Ji R k 2 (s * u) - c * Ji R k 3 (s * u) / 40 - s * s * Ji R k 4 (s * u) / 24) - 1
/-- The combination of the six functions. -/
def sx (a b c d e f : ℤ) (k : ℕ) (s u v : ℝ) : ℝ :=
  (a : ℝ) / 10000000 + (b : ℝ) / 10000000 * u + (c : ℝ) / 10000000 * v + (d : ℝ) / 10000000 * (u * u - v) +
    (e : ℝ) / 10000000 * ((1 - 2 / ((k * k : ℕ) : ℝ)) * (u * (u * u)) - (3 - 4 / (k : ℝ)) * (u * v)) + (f : ℝ) / 10000000 * ((u - k * s) * (u - k * s))

theorem sx_eq (a b c d e f : ℤ) (k : ℕ) (s u v : ℝ) : sx a b c d e f k s u v = ∑ i, lamr [a, b, c, d, e, f] i * six k s u v i := by
  simp only [Fin.sum_univ_six, lamr, six]
  simp [sx]; ring

structure InJ (R : ℝ) (k : ℕ) (a : ℝ) (J : K.J5) : Prop where
  h0 : In (Ji R k 0 a) J.j0
  h1 : In (Ji R k 1 a) J.j1
  h2 : In (Ji R k 2 a) J.j2
  h3 : In (Ji R k 3 a) J.j3
  h4 : In (Ji R k 4 a) J.j4

variable {R s c d u v : ℝ} {k : ℕ} {S C D U V : Iv} {J : K.J5}
theorem in_eL (hJ : InJ R k (s * u) J) (hs : In s S) (hc : In c C) (hd : In d D) (hv : In v V) : In (eL R s c d k u v) (K.eLo S D C J V) := by
  have B := in_sq hs
  exact (((hJ.h0.sub ((hc.mul hJ.h1).div (In.ofNat 24))).sub ((((B.mul (In.one.sub hv)).div (In.ofNat 12)).add ((In.rat (by norm_num)).mul (B.mul hv))).mul hJ.h2)).sub
    (((In.rat (by norm_num)).mul ((hs.mul B).mul hd)).mul hJ.h3)).sub In.one
theorem in_eH (hJ : InJ R k (s * u) J) (hs : In s S) (hc : In c C) (hv : In v V) : In (eH R s c k u v) (K.eHi S C J V) := by
  have B := in_sq hs
  exact ((hJ.h0.sub ((hc.mul hJ.h1).div (In.ofNat 40))).sub (((B.mul (In.one.sub hv)).div (In.ofNat 12)).mul
    ((hJ.h2.sub ((hc.mul hJ.h3).div (In.ofNat 40))).sub ((B.mul hJ.h4).div (In.ofNat 24))))).sub In.one
theorem in_sx (a b c d e f : ℤ) (hs : In s S) (hu : In u U) (hv : In v V) : In (sx a b c d e f k s u v) (K.six [a, b, c, d, e, f] k S U V) :=
  (((((in_int a).add ((in_int b).mul hu)).add ((in_int c).mul hv)).add ((in_int d).mul ((in_sq hu).sub hv))).add
    ((in_int e).mul (((In.one.sub (In.rat (by norm_num))).mul (hu.mul (in_sq hu))).sub (((In.ofNat 3).sub (In.rat (by norm_num))).mul (hu.mul hv))))).add ((in_int f).mul (in_sq (hu.sub ((In.nat k).mul hs))))

theorem eL_le {Q w : ℝ} (h : evLo R s c (s ^ 3 * d) k u w ≤ Q) : eL R s c d k u w ≤ Q - 1 := by
  have : eL R s c d k u w = evLo R s c (s ^ 3 * d) k u w - 1 := by unfold eL evLo; ring
  rw [this]; linarith
theorem le_eH (R0 : 0 ≤ R) {Q w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (h : Q ≤ evHi R s c k u w) : Q - 1 ≤ eH R s c k u w := by
  have j := Ji_nonneg R0 k 4 (s * u)
  have e : eH R s c k u w = evHi R s c k u w - 1 + s ^ 4 * ((1 - w) * w) * Ji R k 4 (s * u) / 288 := by unfold eH evHi; ring
  have : 0 ≤ s ^ 4 * ((1 - w) * w) * Ji R k 4 (s * u) / 288 := by have := mul_nonneg (sub_nonneg.2 w1) w0; positivity
  rw [e]; linarith

/-! ## The tests -/

theorem uCell_or {x : K.Ctx} {C : K.C5} {f b g δ : Iv} {l m i : ℕ} {L : List ℤ} (h : K.uCell x C f b g l L δ m i = true) :
    K.lt (K.v1 x.db (K.ui l m i)) (K.v0 l (K.ui l m i)) = true ∨
    K.corner x f b g l L δ (K.ui l m i) (K.zr x.M l x.s (K.ui l m i) (K.hull (K.v0 l (K.ui l m i)) (K.v1 x.db (K.ui l m i)))) (K.j5 C (Iv.mul x.s (K.ui l m i))) (K.v0 l (K.ui l m i)) = true ∧
    K.corner x f b g l L δ (K.ui l m i) (K.zr x.M l x.s (K.ui l m i) (K.hull (K.v0 l (K.ui l m i)) (K.v1 x.db (K.ui l m i)))) (K.j5 C (Iv.mul x.s (K.ui l m i))) (K.v1 x.db (K.ui l m i)) = true := by
  rcases Bool.or_eq_true_iff.1 h with q | q
  · exact .inl q
  · exact .inr (Bool.and_eq_true_iff.1 q)

theorem in_lop (Z : Iv) : In ((Z.lo : ℝ) / N) (K.lop Z) := fun _ => by
  have := N0.ne'; rw [div_mul_cancel₀ _ this]; exact ⟨le_rfl, le_rfl⟩
theorem in_hip (Z : Iv) : In ((Z.hi : ℝ) / N) (K.hip Z) := fun _ => by
  have := N0.ne'; rw [div_mul_cancel₀ _ this]; exact ⟨le_rfl, le_rfl⟩

theorem four_ok {f q b g δ e Z : Iv} (h : K.four f q b g δ e Z = true) : Z.ok = true := by
  have h1 := (ok_and h).1
  have h2 : (Iv.mul f (K.pk b g e (K.lop Z))).ok = true := (ok_and (ok_and (ok_and h1).1).1).1
  have h3 : (Iv.sub (Iv.mul b (K.sq e)) (Iv.mul (Iv.mul (Iv.nat 2) e) (K.lop Z))).ok = true := (ok_and (ok_mul h2).2).1
  exact (ok_mul (ok_and h3).2).2

theorem four_le {f q b g δ e Z : Iv} {f' q' b' g' δ' e' : ℝ} (h : K.four f q b g δ e Z = true) (hf : In f' f) (hq : In q' q) (hb : In b' b) (hg : In g' g) (hδ : In δ' δ) (he : In e' e) :
    ∀ y ∈ ({(Z.lo : ℝ) / N, (Z.hi : ℝ) / N} : Set ℝ), f' * Copy.pk b' g' e' y - q' ≤ δ' := by
  obtain ⟨h1, h2⟩ := ok_and h
  rintro y (rfl | rfl)
  · exact of_le h1 ((hf.mul (in_pk hb hg he (in_lop Z))).sub hq) hδ
  · exact of_le h2 ((hf.mul (in_pk hb hg he (in_hip Z))).sub hq) hδ

/-! ## One set -/

theorem cell {n : ℕ} {v : Fin n → ℝ} {s d db R H ρ δ : ℝ} (h : Dir v s d) {x : K.Ctx} (hs : In s x.s) (hd : In d x.d) (hdb : In db x.db) (hdd : d ≤ db)
    (hms : ∀ t ≤ 60, In (mm R t) (x.ms.getD t (.nat 0))) (hw2 : In ((2.27 * H * s) ^ 2) x.w2) (hρ : In ρ x.ρ) (R0 : 0 < R) (H0 : 0 < H) (hsR : s * R ^ 2 ≤ 3.42) (hwR : 2.27 * H * s * R ≤ 1.6)
    (hM : x.M ≤ 6) {θ : ℕ → ℝ} (hθ : ∀ j ∈ Copy.Jn x.M, 0 ≤ θ j ∧ θ j ≤ Copy.bst 0.9 x.M j) {l m : ℕ} (l1 : 1 ≤ l) (lM : l < x.M) (m0 : 0 < m) {L : List ℤ} (hL : K.lamOk L = true)
    (hbg : K.lt (K.bst x.M l) (K.gk x.ρ l) = true) {Δ : Iv} (hδ : In δ Δ)
    (hc : ∀ i < m, K.uCell x (K.c5 x.ms l) (K.fac x.s l) (K.bst x.M l) (K.gk x.ρ l) l L Δ m i = true) (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) :
    (1 / 2) ^ (2 * l) * Erasure.aj (2 * l + 1) / s ^ 2 *
      Copy.pk (Copy.bst 0.9 x.M (2 * l + 1)) (Copy.gk 0.91 ρ 40 (2 * l + 1)) (Copy.Ev Erasure.Wide.km (LH H s) R v S - 1) (Copy.zP v x.M θ S) ≤
    ∑ i, lamr L i * six (2 * l + 1) s (uS v s S) (wS v s S) i + δ := by
  have s0 := h.s0
  obtain ⟨a, b, c, e, f, g, rfl⟩ : ∃ a b c d e f, L = [a, b, c, d, e, f] := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, L⟩⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | exact absurd hL Bool.false_ne_true
  obtain ⟨⟨u0, w0, w1, w2, w3⟩, E, -⟩ := envelope n v s d h S _ hS (by omega)
  obtain ⟨E1, E2⟩ := E H R H0 R0 hsR hwR
  have iz := fun {U W : Iv} (hu : In (uS v s S) U) (hw : In (wS v s S) W) => in_zr h hM l1 hθ S hS hs hu hw
  rw [← sx_eq]
  set u := uS v s S
  set w := wS v s S
  set k := 2 * l + 1 with hk
  have k0' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have k11 : (k : ℝ) ≤ 11 := by exact_mod_cast (by omega : k ≤ 11)
  have w00 : 0 ≤ w := le_trans (by positivity) w0
  have u2 : u ^ 2 ≤ k := by have := (div_le_iff₀ k0').1 (w0.trans w2); linarith
  have u1 : u ≤ √(k : ℝ) := le_sqrt_of_sq_le u2
  have r0 : 0 < √(k : ℝ) := sqrt_pos.2 k0'
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  -- the cell
  obtain ⟨i, im, i1, i2⟩ := find_cell (t := u * m / √(k : ℝ)) m0 (by positivity) (by rw [div_le_iff₀ r0]; nlinarith)
  have hu : In u (K.ui l m i) := in_ui (by rw [div_le_iff₀ m0']; rw [le_div_iff₀ r0] at i1; linarith) (by rw [le_div_iff₀ m0']; rw [div_le_iff₀ r0] at i2; linarith)
  have hcell := uCell_or (hc i im)
  generalize K.ui l m i = U at hu hcell
  -- the ends in `v'`
  have hv0 : In (u * u / (k : ℝ)) (K.v0 l U) := (in_sq hu).div (In.nat _)
  have hv1 : In (min (min (u * u) 1) √(u * db)) (K.v1 x.db U) := ((in_sq hu).min In.one).min (hu.mul hdb).sqrt
  have q0 : u * u / (k : ℝ) ≤ w := by rwa [← sq]
  have q1 : w ≤ min (min (u * u) 1) √(u * db) := le_min (le_min (by rwa [← sq]) w2) (le_sqrt_of_sq_le (w3.trans (mul_le_mul_of_nonneg_left hdd u0)))
  obtain ⟨c0, c1⟩ := hcell.resolve_left fun q => absurd (of_lt q hv1 hv0) (not_lt.2 (q0.trans q1))
  have hz := iz hu (in_hull hv0 hv1 (.inl q0) (.inr q1))
  generalize K.zr x.M l x.s U (K.hull (K.v0 l U) (K.v1 x.db U)) = Z at hz c0 c1
  -- the integrals
  have ha : s * u * R ^ 2 / 3 ≤ 3.8 := by
    have u3 : u ≤ 3.32 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
    have := mul_le_mul hsR u3 u0 (by norm_num)
    linarith
  have iJ := fun j (hj : j ≤ 4) => in_Ji (l := l) (i := j) R0 (mul_nonneg s0.le u0) ha (hs.mul hu) hms (by omega)
  have hJ : InJ R k (s * u) (K.j5 (K.c5 x.ms l) (Iv.mul x.s U)) := ⟨iJ 0 (by norm_num), iJ 1 (by norm_num), iJ 2 (by norm_num), iJ 3 (by norm_num), iJ 4 (by norm_num)⟩
  generalize K.j5 (K.c5 x.ms l) (Iv.mul x.s U) = J at hJ c0 c1
  -- the numbers
  have hf : In ((1 / 2) ^ (2 * l) * Erasure.aj k / s ^ 2) (K.fac x.s l) := by
    have : (1 / 2) ^ (2 * l) * Erasure.aj k / s ^ 2 = Erasure.aj (2 * l + 1) * (1 / ((4 ^ l : ℕ) : ℝ)) / (s * s) := by
      rw [pow_mul, ← sq]; push_cast; norm_num [div_pow]; ring
    rw [this]; exact ((in_aj l).mul (In.rat (by norm_num))).div (in_sq hs)
  have hb := in_bst x.M l
  have hg := in_gk hρ l
  have bg := of_lt hbg hb hg
  have f0 : 0 ≤ (1 / 2) ^ (2 * l) * Erasure.aj k / s ^ 2 := by
    have : 0 ≤ Erasure.aj (2 * l + 1) := by rw [Small.aj_dbl]; have := Small.dbl_pos l; positivity
    positivity
  have zk : Z.ok = true := four_ok (ok_and c0).1
  obtain ⟨z0, z1⟩ := hz zk
  have el := eL_le E1
  have eh := le_eH R0.le w00 w2 E2
  have A1 : ∀ v, eL R s ((2.27 * H * s) ^ 2) d k u v = eL R s ((2.27 * H * s) ^ 2) d k u 0 + (s * s / 12 - 8 / 1000 * (s * s)) * Ji R k 2 (s * u) * v := fun v => by unfold eL; ring
  have A2 : ∀ v, eH R s ((2.27 * H * s) ^ 2) k u v = eH R s ((2.27 * H * s) ^ 2) k u 0 +
      s * s / 12 * (Ji R k 2 (s * u) - (2.27 * H * s) ^ 2 * Ji R k 3 (s * u) / 40 - s * s * Ji R k 4 (s * u) / 24) * v := fun v => by unfold eH; ring
  have A3 : ∀ v, sx a b c e f g k s u v = sx a b c e f g k s u 0 + ((c : ℝ) / 10000000 - (e : ℝ) / 10000000 - (f : ℝ) / 10000000 * ((3 - 4 / (k : ℝ)) * u)) * v := fun v => by unfold sx; ring
  have co : ∀ {v : ℝ} {V : Iv}, In v V → K.corner x (K.fac x.s l) (K.bst x.M l) (K.gk x.ρ l) l [a, b, c, e, f, g] Δ U Z J V = true → ∀ y ∈ ({(Z.lo : ℝ) / N, (Z.hi : ℝ) / N} : Set ℝ),
      (1 / 2) ^ (2 * l) * Erasure.aj k / s ^ 2 * Copy.pk (Copy.bst 0.9 x.M k) (Copy.gk 0.91 ρ 40 k) (eL R s ((2.27 * H * s) ^ 2) d k u v) y - sx a b c e f g k s u v ≤ δ ∧
      (1 / 2) ^ (2 * l) * Erasure.aj k / s ^ 2 * Copy.pk (Copy.bst 0.9 x.M k) (Copy.gk 0.91 ρ 40 k) (eH R s ((2.27 * H * s) ^ 2) k u v) y - sx a b c e f g k s u v ≤ δ := fun {v V} hv hc y hy => by
    obtain ⟨g1, g2⟩ := ok_and hc
    have hq := in_sx (k := k) a b c e f g hs hu hv
    exact ⟨four_le g1 hf hq hb hg hδ (in_eL hJ hs hw2 hd hv) y hy, four_le g2 hf hq hb hg hδ (in_eH hJ hs hw2 hv) y hy⟩
  have C0 := co hv0 c0
  have C1 := co hv1 c1
  rw [A1] at el
  rw [A2] at eh
  have := box8 f0 (bst_nn _ _) bg q0 q1 el eh (z0 := (Z.lo : ℝ) / N) (z1 := (Z.hi : ℝ) / N) ((div_le_iff₀ N0).2 z0) ((le_div_iff₀ N0).2 z1) (δ := δ)
    (κ := sx a b c e f g k s u 0) (κ' := (c : ℝ) / 10000000 - (e : ℝ) / 10000000 - (f : ℝ) / 10000000 * ((3 - 4 / (k : ℝ)) * u)) fun v hv y hy => by
      rw [← A1, ← A2, ← A3]
      rcases hv with rfl | rfl
      · exact C0 y hy
      · exact C1 y hy
  rw [← A3] at this
  linarith

/-! ## A row -/

theorem cellSound : CellSound := by
  intro r n v s d side hR m D θ hθ l nx p L l1 lM n0 hL hbg hc S hS
  have s0 := D.s0
  unfold K.Row.side at side
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at side
  obtain ⟨⟨⟨a0, b1⟩, R0, H0, H1⟩, ⟨_, ρ0⟩, ⟨_, t1⟩, t2, hM⟩ := side
  have ia : In ((r.a : ℝ) / 10000) r.sa := .rat (by push_cast; rfl)
  have ib : In ((r.b : ℝ) / 10000) r.sb := .rat (by push_cast; rfl)
  have iR : In r.Rr r.Rv := .rat (by unfold K.Row.Rr; push_cast; rfl)
  have iH : In r.Hr r.Hv := .rat (by unfold K.Row.Hr; push_cast; rfl)
  have iρ : In r.ρr (.rat r.ρ 100) := .rat (by unfold K.Row.ρr; push_cast; rfl)
  have ie : In ((r.e : ℝ) / 1000) r.db := .rat (by push_cast; rfl)
  have ic : In (max ((r.c : ℝ) / 1000) (r.a / 10000)) (Iv.max (Iv.rat r.c 1000) r.sa) := In.max (.rat (by push_cast; rfl)) ia
  have R0' : 0 < r.Rr := div_pos (by exact_mod_cast R0) (by norm_num)
  have H0' : 0 < r.Hr := div_pos (by exact_mod_cast H0) (by norm_num)
  have R1 : r.Rr ≤ 10 := by unfold K.Row.Rr; have : (r.R : ℝ) ≤ 1000 := by exact_mod_cast hR
                            linarith
  have is : In s r.s := fun k => by
    obtain ⟨k1, k2⟩ := ok_and (a := r.sa.ok) (b := r.sb.ok) k
    exact ⟨(ia k1).1.trans (mul_le_mul_of_nonneg_right m.s0 N0.le), (mul_le_mul_of_nonneg_right m.s1 N0.le).trans (ib k2).2⟩
  have id : In d r.d := fun k => by
    obtain ⟨k1, k2⟩ := ok_and (a := (Iv.max (Iv.rat r.c 1000) r.sa).ok) (b := r.db.ok) k
    exact ⟨(ic k1).1.trans (mul_le_mul_of_nonneg_right (max_le m.d0 (m.s0.trans D.s_le_d)) N0.le), (mul_le_mul_of_nonneg_right m.d1 N0.le).trans (ie k2).2⟩
  have hsR : s * r.Rr ^ 2 ≤ 3.42 := by
    have h1 := of_le t1 (ib.mul (in_sq iR)) (In.rat (x := 3.42) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right m.s1 (sq_nonneg r.Rr)
    linarith [sq r.Rr]
  have i227 : In (2.27 : ℝ) (.rat 227 100) := .rat (by norm_num)
  have hwR : 2.27 * r.Hr * s * r.Rr ≤ 1.6 := by
    have h1 := of_le t2 (((i227.mul iH).mul ib).mul iR) (In.rat (x := 1.6) (by norm_num))
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m.s1 (by positivity)) R0'.le
  have e2 : In (r.Rr ^ 2 / 2) (Iv.div (K.sq r.Rv) (.nat 2)) := by rw [sq]; exact (in_sq iR).div (In.ofNat 2)
  have e3 := in_eB e2 (div_nonneg (sq_nonneg _) zero_le_two)
  have ec := in_k0.mul e3
  have R2 : r.Rr ^ 2 ≤ 120 := (pow_le_pow_left₀ R0'.le R1 2).trans (by norm_num)
  have ms : ∀ t ≤ 60, In (mm r.Rr t) (r.ctx.ms.getD t (.nat 0)) := fun t ht => by
    unfold K.Row.ctx; exact in_moms R0' R2 iR ec ht
  have w2 : In ((2.27 * r.Hr * s) ^ 2) r.ctx.w2 := by rw [sq]; exact in_sq ((i227.mul iH).mul is)
  exact cell D (x := r.ctx) is id ie m.d1 ms w2 iρ R0' H0' hsR hwR (show r.M ≤ 6 by omega) hθ l1 lM n0 hL hbg (In.rat (by push_cast; rfl)) hc S hS

end
end Every.Band.Grid
