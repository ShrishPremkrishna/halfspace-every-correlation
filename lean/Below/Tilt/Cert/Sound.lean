import Below.Tilt.Cert.Fn

/-! # The interval functions of Fn.lean enclose `gap` -/
namespace Every.Tilt.Cert
open Real Every.Band.Dual.Cert
noncomputable section

structure InR (p : Row ℝ) (P : Row Iv) : Prop where
  s : In p.s P.s
  c : In p.c P.c
  s2 : In p.s2 P.s2
  s3 : In p.s3 P.s3
  L : In p.L P.L
  v : In p.v P.v
  t0 : In p.t0 P.t0
  bl : In p.bl P.bl
  bu : In p.bu P.bu
  Xl : In p.Xl P.Xl
  Xu : In p.Xu P.Xu
  lw : In p.lw P.lw
  be : In p.be P.be
  ts : In p.ts P.ts
  R : In p.R P.R
  tau : In p.tau P.tau
  Q : In p.Q P.Q
  S : In p.S P.S
  k6 : In p.k6 P.k6
  c9 : In p.c9 P.c9
  pen : In p.pen P.pen

def rowR (s c r t β : ℝ) : Row ℝ :=
  { s := s, c := c, s2 := s ^ 2, s3 := s ^ 3, L := 1 + s / 2, v := √(1 + s / 2), t0 := √(1 + s / 2) / (2 * (1 + √(1 + s / 2)))
    bl := 1 - 3 * c * (1 + 2 * s) - 3 * c * s / 8, bu := 1 - 3 * c * (1 + 2 * s), Xl := 1 + 4 * s / 5, Xu := 1 + s
    lw := (1 + 4 * s / 5) * (1 - 3 * c * (1 + 2 * s) - 3 * c * s / 8) ^ 2 - 4 * c * (1 - 3 * c * (1 + 2 * s)) * s ^ 2, be := β, ts := t
    R := 26 / 100 - 15 / 100 * s, tau := √(r / (2 * (26 / 100 - 15 / 100 * s))), Q := 2 / 3 + r * s ^ 2, S := k0 * ((1 + s / 2) * (1 - 2 * c * √(1 + s / 2)))
    k6 := s * (1 + 6 * c * (1 + s / 2)) / (24 * ((1 + s / 2) * √(1 + s / 2))), c9 := 9 * c ^ 2 * (s ^ 2 * (1 + s)), pen := 3 * r * s / (2 * (2 / 3 + r * s ^ 2)) }

theorem in_row {s c r t β : ℝ} {S C R T : Iv} (hs : In s S) (hc : In c C) (hr : In r R) (ht : In t T) (h1 : 1 - 3 * c * (1 + 2 * s) - 3 * c * s / 8 ≤ β) (h2 : β ≤ 1 - 3 * c * (1 + 2 * s)) :
    InR (rowR s c r t β) (rowI S C R T) := by
  have hu : In (1 - 3 * c * (1 + 2 * s)) (rowI S C R T).bu := by unfold rowI; dsimp only; iv
  have hl : In (1 - 3 * c * (1 + 2 * s) - 3 * c * s / 8) (rowI S C R T).bl := by unfold rowI; dsimp only; iv
  constructor <;> unfold rowR <;> dsimp only
  case be =>
    intro k
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
    exact ⟨(hl a).1.trans (mul_le_mul_of_nonneg_right h1 N0.le), (mul_le_mul_of_nonneg_right h2 N0.le).trans (hu b).2⟩
  all_goals unfold rowI; dsimp only; iv [in_k0]

def fR (p : Row ℝ) (z : ℝ) : ℝ :=
  k0 * (p.L + p.c * (3 * p.L * (p.s * ((1 + z / 2) / 2)) - p.s2 * ((1 + z / 2) * (1 - 3 * (z / 2)) + 2 * (1 + z / 2) ^ 3 - 28 / 100 * (1 + z / 2) ^ 4) -
    2 * (p.L + p.s * ((1 + z / 2) / 2)) * √(p.L + p.s * ((1 + z / 2) / 2))))
def wR (z : ℝ) : ℝ := (1 + z / 2) ^ 2 / (1 + (z / 2) ^ 2)
def HR (z : ℝ) : ℝ := 4 - 3 * ((1 + z / 2) * (1 + 3 * (z / 2)) / (1 + (z / 2) ^ 2))
def DR (z : ℝ) : ℝ := ((3 - z / 2) * (1 + z / 2) / (1 + (z / 2) ^ 2)) ^ 2
def XR (p : Row ℝ) (z : ℝ) : ℝ := 1 + p.s / (1 + (z / 2) ^ 2)
def bR (p : Row ℝ) (z : ℝ) : ℝ := 1 - 3 * p.c * (1 + p.s * (2 + z / 2) / (1 + (z / 2) ^ 2))
def uR (p : Row ℝ) (z : ℝ) : ℝ :=
  exp (1 / 4) * (p.Xu * bR p z ^ 2 - p.s * (z / 2) ^ 2 / (1 + (z / 2) ^ 2) * p.bl ^ 2 - 2 * p.c * p.s2 * (wR z * HR z * p.be) + p.c9 * DR z +
    p.c ^ 2 * p.s3 * (wR z * z * (HR z * HR z - 9 * DR z)) + 24 * p.c ^ 2 * (XR p z ^ 3 - 3 * p.s2 * p.Xl * wR z ^ 2 + 2 * p.s3 * z * wR z ^ 3) - p.lw * z ^ 2 / 41)
def dR (p : Row ℝ) (z : ℝ) : ℝ :=
  p.t0 + p.c * p.s * ((1 + z / 2) / 2 * (3 * p.t0 - (1 + z / 2) / 2 * ((2 * √(p.L + p.s * ((1 + z / 2) / 2)) + p.v) / (√(p.L + p.s * ((1 + z / 2) / 2)) + p.v) ^ 2)) -
    ((1 + z / 2) * (1 - 3 * (z / 2)) + 2 * (1 + z / 2) ^ 3 - 28 / 100 * (1 + z / 2) ^ 4)) - p.k6 * max 0 ((1 + z / 2) * (3 * (z / 2) - 1))
def gR (p : Row ℝ) (z : ℝ) : ℝ := k0 * dR p z - p.ts - fR p z * p.pen - p.tau * (uR p z + p.R - (2 * fR p z * p.S - p.S ^ 2) / p.Q)

variable {p : Row ℝ} {P : Row Iv} {z : ℝ} {Z : Iv}
theorem in_f (h : InR p P) (hz : In z Z) : In (fR p z) (fI P Z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  unfold fR fI; dsimp only; iv [in_k0]
theorem in_d (h : InR p P) (hz : In z Z) : In (dR p z) (dI P Z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  unfold dR dI; dsimp only; iv
theorem in_u (h : InR p P) (hz : In z Z) : In (uR p z) (uI P Z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  unfold uR uI bR XR wR HR DR; dsimp only; iv
theorem in_g (h : InR p P) (hz : In z Z) : In (gR p z) (gI P Z) := by
  have hf := in_f h hz; have hd := in_d h hz; have hu := in_u h hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  unfold gR gI; iv [in_k0]

/-! ## The mirror is `gap` -/

theorem ms_eq (s z : ℝ) : ms s z = 1 + s / 2 + s * ((1 + z / 2) / 2) := by unfold ms Ls; ring
theorem f_eq (s c r t β z : ℝ) : fR (rowR s c r t β) z = k0 * fz c s z := by
  unfold fR rowR fz Ez; dsimp only; rw [ms_eq, Ls]; ring
theorem d_eq (s c r t β : ℝ) {z : ℝ} (hz : 0 ≤ z) : dR (rowR s c r t β) z = dz c s z := by
  have e : max 0 ((1 + z / 2) * (3 * (z / 2) - 1)) = (1 + z / 2) * max 0 (3 * (z / 2) - 1) := by
    have : 0 ≤ 1 + z / 2 := by linarith
    rcases le_total (3 * (z / 2) - 1) 0 with k | k
    · rw [max_eq_left k, max_eq_left (mul_nonpos_of_nonneg_of_nonpos this k), mul_zero]
    · rw [max_eq_right k, max_eq_right (mul_nonneg this k)]
  unfold dR rowR dz t0 Ez; dsimp only; rw [e, ms_eq, Ls]; ring
theorem u_eq (s c r t β z : ℝ) : uR (rowR s c r t β) z = uz c s β z := by
  have q : (1 + (z / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  have k : -(s * (z / 2) ^ 2 / (1 + (z / 2) ^ 2)) = Xs s z - (1 + s) := by unfold Xs; field_simp; ring
  have k1 : bR (rowR s c r t β) z = bz c s z := by unfold bR rowR bz; rfl
  have k2 : XR (rowR s c r t β) z = Xs s z := rfl
  have k3 : HR z = Hz z := by unfold HR Hz Ai; rfl
  have k4 : wR z = wi (z / 2) := rfl
  have k5 : DR z = Di (z / 2) := rfl
  unfold uR; rw [k1, k2, k3, k4, k5]; unfold rowR uz vz lw bl bu; dsimp only; rw [← k]; ring
theorem g_eq (s c r β : ℝ) {z : ℝ} (hz : 0 ≤ z) : gR (rowR s c r (ts1 c s) β) z = gap r (26 / 100 - 15 / 100 * s) c s β z := by
  unfold gR; rw [f_eq, d_eq _ _ _ _ _ hz, u_eq]; unfold rowR gap Qs Ls; dsimp only; ring

/-! ## The tests -/

theorem of_pos {x : ℝ} {I : Iv} (h : In x I) (g : pos I = true) : 0 < x := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 g
  have b := nn_iff.1 b
  change 0 ≤ I.lo - 1 at b
  have b : (1 : ℝ) ≤ I.lo := by exact_mod_cast (by omega : (1 : ℤ) ≤ I.lo)
  exact pos_of_mul_pos_left (by linarith [(h a).1] : 0 < x * N) N0.le

theorem in_cel {D i j : ℕ} {x : ℝ} (h : (i : ℝ) / D ≤ x) (h' : x ≤ (j : ℝ) / D) : In x (cel D i j) := fun _ => by
  have n := N0
  have a := mul_le_mul_of_nonneg_right h n.le
  have a' := mul_le_mul_of_nonneg_right h' n.le
  constructor
  · refine (ndiv_lo (i * N) D).trans (le_trans (le_of_eq ?_) a); push_cast; ring
  · refine (a'.trans (le_of_eq ?_)).trans (ndiv_hi (j * N) D); push_cast; ring

theorem of_runz (hp : InR p P) : ∀ (l : List ℕ) (h : ℕ), runz P h l = true → (h : ℝ) / 10000 ≤ z → z ≤ ((h :: l).getLast (by simp) : ℕ) / (10000 : ℝ) → l ≠ [] →
    0 < fR p z ∧ 0 < gR p z
  | [], _, _, _, _, hl => absurd rfl hl
  | k :: t, h, g, h1, h2, _ => by
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
    have cell : z ≤ (k : ℝ) / 10000 → 0 < fR p z ∧ 0 < gR p z := fun hk => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 g1
      have hz := in_cel (D := 10000) (by exact_mod_cast h1) (by exact_mod_cast hk)
      exact ⟨of_pos (in_f hp hz) a, of_pos (in_g hp hz) b⟩
    match t, g2, h2 with
    | [], _, h2 => exact cell (by simpa using h2)
    | k' :: t', g2, h2 =>
      rcases le_total z ((k : ℝ) / 10000) with hk | hk
      · exact cell hk
      · exact of_runz hp (k' :: t') k g2 hk (by simpa using h2) (by simp)

/-- The slope and the parameter `c` of the three ranges. -/
def rateR (k : ℕ) (s : ℝ) : ℝ := if k = 0 then 57 / 1000 else if k = 1 then 74 / 1000 - 14 / 100 * max 0 (s - 13 / 100) else 274 / 100000 / s ^ 2
def cR (k : ℕ) : ℝ := if k = 1 then 9 / 200 else 0

theorem in_rate {s : ℝ} {S : Iv} (hs : In s S) : ∀ k, In (rateR k s) (rateI k S)
  | 0 => by change In (rateR 0 s) (Iv.rat 57 1000); unfold rateR; simp only [ite_true]; iv
  | 1 => by
    change In (rateR 1 s) (Iv.sub (Iv.rat 74 1000) (Iv.mul (Iv.rat 14 100) (Iv.max (Iv.nat 0) (Iv.sub S (Iv.rat 13 100)))))
    unfold rateR; simp only [one_ne_zero, ite_false, ite_true]; iv
  | k + 2 => by
    change In (rateR (k + 2) s) (Iv.div (Iv.rat 274 100000) (Iv.pow S 2))
    have : rateR (k + 2) s = 274 / 100000 / s ^ 2 := by unfold rateR; simp
    rw [this]; iv
theorem in_c : ∀ k, In (cR k) (cI k)
  | 0 => by change In (cR 0) (Iv.nat 0); unfold cR; simpa using In.zero
  | 1 => by change In (cR 1) (Iv.rat 9 200); unfold cR; simp only [ite_true]; iv
  | k + 2 => by
    have : cR (k + 2) = 0 := by unfold cR; simp
    change In (cR (k + 2)) (Iv.nat 0); rw [this]; exact In.zero
theorem in_ts {s : ℝ} {S : Iv} (hs : In s S) : ∀ k, In (ts1 (cR k) s) (tsI k S)
  | 0 => by change In (ts1 (cR 0) s) (Iv.nat 0); unfold cR ts1; simpa using In.zero
  | 1 => by
    have e : ts1 (cR 1) s = 4 * √(9 / 200) * (7358 / 10000 + 16241 / 10000 * (9 / 200) + 13443 / 10000 * (9 / 200) ^ 2) * exp ((s / 2 - 1) / (2 * (9 / 200)) + s ^ 2 / (24 * (9 / 200) ^ 2)) / s := by
      have : cR 1 = 9 / 200 := by unfold cR; simp
      rw [this, ts1, ite_eq_right (by norm_num)]; norm_num
    rw [e]
    change In _ (Iv.div (Iv.mul (Iv.mul (Iv.mul (Iv.nat 4) (Iv.sqrt (Iv.rat 9 200))) (Iv.add (Iv.add (Iv.rat 7358 10000) (Iv.mul (Iv.rat 16241 10000) (Iv.rat 9 200))) (Iv.mul (Iv.rat 13443 10000) (Iv.pow (Iv.rat 9 200) 2))))
      (Iv.exp (Iv.add (Iv.div (Iv.sub (Iv.div S (Iv.nat 2)) (Iv.nat 1)) (Iv.mul (Iv.nat 2) (Iv.rat 9 200))) (Iv.div (Iv.pow S 2) (Iv.mul (Iv.nat 24) (Iv.pow (Iv.rat 9 200) 2)))))) S)
    iv
  | k + 2 => by
    change In (ts1 (cR (k + 2)) s) (Iv.nat 0); have : cR (k + 2) = 0 := by unfold cR; simp
    rw [this, ts1, ite_eq_left rfl]; exact In.zero

/-- What a row gives. -/
def Good (k : ℕ) (s : ℝ) : Prop := 0 ≤ bl (cR k) s ∧ 0 ≤ lw (cR k) s ∧ 0 ≤ k0 * (Ls s * (1 - 2 * cR k * √(Ls s))) ∧ (∀ z, 0 ≤ z → z ≤ 1 → 0 < fz (cR k) s z) ∧
  ∀ β, bl (cR k) s ≤ β → β ≤ bu (cR k) s → ∀ z, 0 ≤ z → z ≤ 1 → 0 < gap (rateR k s) (26 / 100 - 15 / 100 * s) (cR k) s β z

theorem of_row {k i j : ℕ} {l : List ℕ} (hl : l ≠ []) (hl2 : (0 :: l).getLast (by simp) = 10000) (g : row k i j l = true) {s : ℝ} (h : (i : ℝ) / 100000 ≤ s) (h' : s ≤ (j : ℝ) / 100000) : Good k s := by
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
  have hs := in_cel (D := 100000) (by exact_mod_cast h) (by exact_mod_cast h')
  have hP : ∀ β, bl (cR k) s ≤ β → β ≤ bu (cR k) s → InR (rowR s (cR k) (rateR k s) (ts1 (cR k) s) β) (rowOf k i j) := fun β h1 h2 => in_row hs (in_c k) (in_rate hs k) (in_ts hs k) h1 h2
  obtain ⟨p1, p2, p3⟩ : ((rowOf k i j).bl.ok && nn (rowOf k i j).bl.lo) = true ∧ ((rowOf k i j).lw.ok && nn (rowOf k i j).lw.lo) = true ∧ ((rowOf k i j).S.ok && nn (rowOf k i j).S.lo) = true := by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 g1
    obtain ⟨b, d⟩ := Bool.and_eq_true_iff.1 b
    exact ⟨a, b, d⟩
  have key := in_row (β := 1 - 3 * cR k * (1 + 2 * s)) hs (in_c k) (in_rate hs k) (in_ts hs k)
  have hbl : In (bl (cR k) s) (rowOf k i j).bl := by
    have hc := in_c k
    change In (1 - 3 * cR k * (1 + 2 * s) - 3 * cR k * s / 8) (rowI (cel 100000 i j) (cI k) (rateI k (cel 100000 i j)) (tsI k (cel 100000 i j))).bl
    unfold rowI; dsimp only; iv
  have b0 : 0 ≤ bl (cR k) s := hbl.lo_nn (Bool.and_eq_true_iff.1 p1).1 (Bool.and_eq_true_iff.1 p1).2
  have c0 : 0 ≤ cR k := by unfold cR; split_ifs <;> norm_num
  have s0 : 0 ≤ s := le_trans (by positivity) h
  have b1 : bl (cR k) s ≤ bu (cR k) s := by
    have : 0 ≤ 3 * cR k * s / 8 := by positivity
    unfold bl; linarith
  have h0 := hP _ b1 le_rfl
  have fin : ∀ β, bl (cR k) s ≤ β → β ≤ bu (cR k) s → ∀ z, 0 ≤ z → z ≤ 1 → 0 < k0 * fz (cR k) s z ∧ 0 < gap (rateR k s) (26 / 100 - 15 / 100 * s) (cR k) s β z := fun β h1 h2 z z0 z1 => by
    have q := of_runz (z := z) (hP β h1 h2) l 0 g2 (by simpa using z0) (by rw [hl2]; norm_num; exact z1) hl
    rwa [f_eq, g_eq _ _ _ _ z0] at q
  refine ⟨b0, h0.lw.lo_nn (Bool.and_eq_true_iff.1 p2).1 (Bool.and_eq_true_iff.1 p2).2, h0.S.lo_nn (Bool.and_eq_true_iff.1 p3).1 (Bool.and_eq_true_iff.1 p3).2, fun z z0 z1 => ?_, fun β h1 h2 z z0 z1 => (fin β h1 h2 z z0 z1).2⟩
  exact pos_of_mul_pos_right (fin _ b1 le_rfl z z0 z1).1 (sqrt_nonneg _)

/-- The lists of the cells of `z` end at one. -/
def ends (t : List (ℕ × List ℕ)) : Bool := t.all fun q => decide (q.2 ≠ [] ∧ (0 :: q.2).getLast (by simp) = 10000)
theorem of_runs {k : ℕ} : ∀ (t : List (ℕ × List ℕ)) (i : ℕ), t ≠ [] → ends t = true → runs k i t = true → ∀ {s : ℝ}, (i : ℝ) / 100000 ≤ s → s ≤ ((t.getLast? ).map Prod.fst |>.getD 0 : ℕ) / (100000 : ℝ) → Good k s
  | [], _, h, _, _, _, _, _ => absurd rfl h
  | (j, l) :: t, i, _, he, g, s, h1, h2 => by
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
    rw [ends, List.all_cons, Bool.and_eq_true_iff] at he
    obtain ⟨e1, e2⟩ := he
    have e1 := of_decide_eq_true e1
    match t, g2, h2, e2 with
    | [], _, h2, _ => exact of_row e1.1 e1.2 g1 h1 (by simpa using h2)
    | q :: t', g2, h2, e2 =>
      rcases le_total s ((j : ℝ) / 100000) with hk | hk
      · exact of_row e1.1 e1.2 g1 h1 hk
      · exact of_runs (q :: t') j (by simp) e2 g2 hk (by simpa [List.getLast?_cons_cons] using h2)
end
end Every.Tilt.Cert
