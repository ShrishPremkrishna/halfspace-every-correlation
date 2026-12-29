import Below.Grid.DegMeet
import Below.Grid.DegPt
import Below.Grid.Six

/-! # One degree: the bounds of the six moments on the intervals, the cost of a degree, the sum over the degrees -/
namespace Every.Band.Grid
open Real Finset Every.Band.Dual.Cert
open scoped Nat
noncomputable section

/-! ## The bounds of the moments -/
variable {s d : ℝ} {S D : Iv}

theorem in_two {x y z : ℝ} {I J : Iv} (h : In x I) (g : In y J) (h1 : x ≤ z) (h2 : z ≤ y) : In z (⟨I.lo, J.hi, and I.ok J.ok⟩ : Iv) := fun k => by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  exact ⟨(h k1).1.trans (mul_le_mul_of_nonneg_right h1 N0.le), (mul_le_mul_of_nonneg_right h2 N0.le).trans (g k2).2⟩
theorem in_box {x y z : ℝ} {I J : Iv} (h : In x I) (g : In y J) (h1 : x ≤ z) (h0 : 0 ≤ z) (h2 : z ≤ y) : In z (K.box I J) := fun k => by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  exact in_two (In.zero.max h) g (max_le h0 h1) h2 (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, k1⟩, k2⟩)

theorem in_av (hs : In s S) (hd : In d D) (j : ℕ) : In (av s d j) (K.av S D j) := by
  have e : av s d j = min 1 (1 - (j.choose 2 : ℕ) * (s * s) + ((2 * j.choose 3 : ℕ) : ℝ) * (s * (s * s) * d) + ((3 * j.choose 4 : ℕ) : ℝ) * (s * s * (s * s))) := by
    unfold av; congr 1; push_cast; ring
  rw [e]
  exact In.one.min (((In.one.sub ((In.nat _).mul (in_sq hs))).add ((In.nat _).mul ((hs.mul (in_sq hs)).mul hd))).add ((In.nat _).mul (in_sq (in_sq hs))))
theorem in_cU (hs : In s S) (hd : In d D) (j : ℕ) : In (cU s d (j + 3)) (K.cU S D (j + 3)) := by
  have e : cU s d (j + 3) = min (1 - (1 - (1 - s) ^ (j + 2)) * d) (av s d (j + 2) - ((j + 2 : ℕ) : ℝ) * s * d * max 0 ((1 - s) ^ (j + 1) - ((j + 1).choose 2 : ℕ) * (s * s))) := by
    unfold cU; rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega]; push_cast; ring_nf
  rw [e]
  have p := In.one.sub hs
  exact (In.one.sub ((In.one.sub (p.pow _)).mul hd)).min ((in_av hs hd _).sub ((((In.nat _).mul hs).mul hd).mul (In.zero.max ((p.pow _).sub ((In.nat _).mul (in_sq hs))))))

/-- The mean of the `i`-th function. -/
def mE {n : ℕ} (v : Fin n → ℝ) (s : ℝ) (k : ℕ) (i : Fin 6) : ℝ := Copy.Ek v k fun T => six k s (uS v s T) (wS v s T) i

section
variable {n : ℕ} {v : Fin n → ℝ} (h : Dir v s d) (hs : In s S) (hd : In d D) (j : ℕ)
include h hs hd
theorem in_b0 : In (mE v s (j + 3) 0) (K.b0 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 0
  refine in_box (In.one.sub ((In.nat _).mul (in_sq hs))) (in_av hs hd _) (le_trans (le_of_eq ?_) (m.1 (by decide))) (m.2.2 (by decide)) m.2.1
  change _ = 1 - ((j + 3).choose 2 : ℕ) * s ^ 2; rw [sq]
theorem in_b1 : In (mE v s (j + 3) 1) (K.b1 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 1
  have k := (In.nat (j + 3)).mul hs
  refine in_box (k.mul ((In.one.sub (((In.nat (j + 2)).mul hs).mul hd)).sub ((In.nat ((j + 2).choose 2)).mul (in_sq hs)))) (k.mul (in_cU hs hd j)) (le_trans (le_of_eq ?_) (m.1 (by decide))) (m.2.2 (by decide)) m.2.1
  change _ = ((j + 3 : ℕ) : ℝ) * s * (1 - (((j + 3 : ℕ) : ℝ) - 1) * s * d - ((j + 2).choose 2 : ℕ) * s ^ 2); push_cast; ring
theorem in_b2 : In (mE v s (j + 3) 2) (K.b2 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 2
  have k := ((In.nat (j + 3)).mul hs).mul hd
  refine in_box (k.mul ((In.one.sub ((In.nat (j + 2)).mul hs)).sub ((In.nat ((j + 2).choose 2)).mul (in_sq hs)))) (k.mul (in_cU hs hd j)) (le_trans (le_of_eq ?_) (m.1 (by decide))) (m.2.2 (by decide)) m.2.1
  change _ = ((j + 3 : ℕ) : ℝ) * s * d * (1 - (((j + 3 : ℕ) : ℝ) - 1) * s - ((j + 2).choose 2 : ℕ) * s ^ 2); push_cast; ring
theorem in_b3 : In (mE v s (j + 3) 3) (K.b3 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 3
  have k := (In.nat ((j + 3) * (j + 2))).mul (in_sq hs)
  refine in_box (k.mul (((In.one.sub hd).mul (In.one.sub ((In.nat ((j + 1).choose 2)).mul (in_sq hs)))).sub (((In.nat (2 * (j + 1))).mul hs).mul hd)))
    ((k.mul (In.one.sub (in_sq hd))).mul (in_av hs hd (j + 1))) (le_trans (le_of_eq ?_) (m.1 (by decide))) (m.2.2 (by decide)) (m.2.1.trans (le_of_eq ?_))
  · change _ = ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * s ^ 2 * ((1 - d) * (1 - ((j + 1).choose 2 : ℕ) * s ^ 2) - 2 * (((j + 3 : ℕ) : ℝ) - 2) * s * d); push_cast; ring
  · change ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * s ^ 2 * (1 - d ^ 2) * av s d (j + 1) = _; push_cast; ring
theorem le_b4 : Le (mE v s (j + 3) 4) (K.b4 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 4
  refine ⟨_, m.2.1.trans (le_of_eq ?_), ((In.nat ((j + 3) * (j + 2) * (j + 1))).mul (hs.mul (in_sq hs))).mul (in_av hs hd j)⟩
  change ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * (((j + 3 : ℕ) : ℝ) - 2) * s ^ 3 * av s d j = _; push_cast; ring
theorem in_b5 : In (mE v s (j + 3) 5) (K.b5 S D (j + 3)) := by
  have m := moments6 n v s d h (j + 3) (by omega) 5
  exact in_box In.zero (((In.nat (j + 3)).mul hs).mul (hd.sub hs)) (m.2.2 (by decide)) (m.2.2 (by decide)) m.2.1

/-- The cost of the multipliers. -/
theorem le_vcost {a b c e f g : ℤ} (hf : 0 ≤ f) : Le ((a : ℝ) / 10000000 * mE v s (j + 3) 0 + (b : ℝ) / 10000000 * mE v s (j + 3) 1 + (c : ℝ) / 10000000 * mE v s (j + 3) 2 +
    (e : ℝ) / 10000000 * mE v s (j + 3) 3 + (f : ℝ) / 10000000 * mE v s (j + 3) 4 + (g : ℝ) / 10000000 * mE v s (j + 3) 5) (K.vcost [a, b, c, e, f, g] S D (j + 3)) := by
  obtain ⟨x, hx, hi⟩ := le_b4 h hs hd j
  have f0 : (0 : ℝ) ≤ (f : ℝ) / 10000000 := div_nonneg (by exact_mod_cast hf) (by norm_num)
  exact ⟨_, by have := mul_le_mul_of_nonneg_left hx f0; gcongr, (((((in_int a).mul (in_b0 h hs hd j)).add ((in_int b).mul (in_b1 h hs hd j))).add ((in_int c).mul (in_b2 h hs hd j))).add
    ((in_int e).mul (in_b3 h hs hd j))).add ((in_int f).mul hi) |>.add ((in_int g).mul (in_b5 h hs hd j))⟩
end

/-! ## One degree -/

theorem Ek_mono {n : ℕ} (v : Fin n → ℝ) (k : ℕ) {F G : Finset (Fin n) → ℝ} (hFG : ∀ T, T.card = k → F T ≤ G T) : Copy.Ek v k F ≤ Copy.Ek v k G := by
  rw [Ek_EA, Ek_EA]; exact EA_mono bw_nn fun T _ hT => hFG T hT

theorem deg_le {n : ℕ} {v : Fin n → ℝ} (h : Dir v s d) (hs : In s S) (hd : In d D) {l : ℕ} (l1 : 1 ≤ l) {a b c e f g : ℤ} (hf : 0 ≤ f) (δ : ℕ) {t : ℝ} {P : Finset (Fin n) → ℝ}
    (hP : ∀ T : Finset (Fin n), T.card = 2 * l + 1 → t / s ^ 2 * P T ≤ (a : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 0 + (b : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 1 +
      (c : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 2 + (e : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 3 + (f : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 4 +
      (g : ℝ) / 10000000 * six (2 * l + 1 : ℕ) s (uS v s T) (wS v s T) 5 + (δ : ℝ) / 1000000000) :
    Le (t * Copy.Ek v (2 * l + 1) P / s ^ 2) (Iv.add (K.vcost [a, b, c, e, f, g] S D (2 * l + 1)) (.rat δ 1000000000)) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have ek : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
  rw [ek] at hP ⊢
  obtain ⟨x, hx, hi⟩ := le_vcost h hs hd (2 * j) (a := a) (b := b) (c := c) (e := e) (g := g) hf
  refine ⟨x + δ / 1000000000, ?_, hi.add (In.rat (by norm_num))⟩
  have one : mE v s (2 * j + 3) 0 ≤ 1 := (moments6 n v s d h (2 * j + 3) (by omega) 0).2.1.trans (min_le_left _ _)
  have m := Ek_mono v _ hP
  have e1 : (Copy.Ek v (2 * j + 3) fun T => t / s ^ 2 * P T) = t * Copy.Ek v (2 * j + 3) P / s ^ 2 := by
    simp only [Copy.Ek, mul_sum, sum_div]; exact sum_congr rfl fun T _ => by ring
  rw [e1] at m
  refine m.trans ?_
  have e2 : (δ : ℝ) / 1000000000 * mE v s (2 * j + 3) 0 ≤ δ / 1000000000 := mul_le_of_le_one_right (by positivity) one
  refine le_trans (le_of_eq ?_) (add_le_add hx e2)
  simp only [mE, Copy.Ek, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [show six (2 * j + 3 : ℕ) s (uS v s T) (wS v s T) 0 = 1 from rfl]; ring

/-! ## The sum over the degrees -/

theorem Le.add {x y : ℝ} {I J : Iv} : Le x I → Le y J → Le (x + y) (I.add J)
  | ⟨_, h, i⟩, ⟨_, g, j⟩ => ⟨_, add_le_add h g, i.add j⟩

/-- What the test says about the degree `l` with the entry `p`. -/
def PrOk (x : K.Ctx) (nx l : ℕ) (p : List ℤ × ℕ) : Prop :=
  K.lamOk p.1 = true ∧ K.lt (K.bst x.M l) (K.gk x.ρ l) = true ∧ ∀ i < cond (Nat.beq l 3) nx 24,
    K.uCell x (K.c5 x.ms l) (K.fac x.s l) (K.bst x.M l) (K.gk x.ρ l) l p.1 (.rat p.2 1000000000) (cond (Nat.beq l 3) nx 24) i = true
theorem pr_cons {x : K.Ctx} {nx l : ℕ} {p : List ℤ × ℕ} {t : List (List ℤ × ℕ)} (h : K.Row.prices x nx l (p :: t) = true) : PrOk x nx l p ∧ K.Row.prices x nx (l + 1) t = true := by
  obtain ⟨h1, h2⟩ := ok_and h
  obtain ⟨h3, h4⟩ := ok_and h1
  obtain ⟨h5, h6⟩ := ok_and h3
  exact ⟨⟨h5, h6, of_all h4⟩, h2⟩
theorem pr_len {x : K.Ctx} {nx : ℕ} : ∀ {t : List (List ℤ × ℕ)} {l : ℕ}, K.Row.prices x nx l t = true → l ≤ x.M
  | [], _, h => (Nat.eq_of_beq_eq_true h).le
  | _ :: _, l, h => (Nat.le_succ l).trans (pr_len (pr_cons h).2)
theorem pr_sum {r : K.Row} {x : K.Ctx} {nx : ℕ} {F : ℕ → ℝ} (hF : ∀ l p, 1 ≤ l → l < x.M → PrOk x nx l p → Le (F l) (Iv.add (K.vcost p.1 r.s r.d (2 * l + 1)) (.rat p.2 1000000000))) :
    ∀ (t : List (List ℤ × ℕ)) (l : ℕ), 1 ≤ l → K.Row.prices x nx l t = true → Le (∑ i ∈ Ico l x.M, F i) (r.costs l t)
  | [], l, _, h => by
    have : l = x.M := Nat.eq_of_beq_eq_true h
    rw [← this, Ico_self, sum_empty]; exact ⟨0, le_rfl, In.zero⟩
  | p :: t, l, l1, h => by
    obtain ⟨h1, h2⟩ := pr_cons h
    have hl : l < x.M := pr_len h2
    rw [sum_eq_sum_Ico_succ_bot hl]
    exact (hF l p l1 hl h1).add (pr_sum hF t (l + 1) (by omega) h2)
theorem pr_lt {x : K.Ctx} {nx : ℕ} : ∀ {t : List (List ℤ × ℕ)} {l : ℕ}, K.Row.prices x nx l t = true → ∀ i, l ≤ i → i < x.M → K.lt (K.bst x.M i) (K.gk x.ρ i) = true
  | [], l, h, i, h1, h2 => by have : l = x.M := Nat.eq_of_beq_eq_true h; omega
  | p :: t, l, h, i, h1, h2 => by
    obtain ⟨h3, h4⟩ := pr_cons h
    rcases h1.eq_or_lt with rfl | c
    · exact h3.2.1
    · exact pr_lt h4 i c h2

/-! ## A row -/

theorem in_rs {r : K.Row} (h : r.Mem s d) : In s r.s := in_two (In.rat (by norm_num)) (In.rat (by norm_num)) h.s0 h.s1
theorem in_rd {r : K.Row} (h : r.Mem s d) (hsd : s ≤ d) : In d r.d :=
  in_two ((In.rat (x := (r.c : ℝ) / 1000) (by norm_num)).max (In.rat (x := (r.a : ℝ) / 10000) (by norm_num))) (In.rat (by norm_num)) (max_le h.d0 (h.s0.trans hsd)) h.d1
theorem in_rdb (r : K.Row) : In ((r.e : ℝ) / 1000) r.db := In.rat (by norm_num)
theorem in_ρ (r : K.Row) : In r.ρr (.rat r.ρ 100) := In.rat (by unfold K.Row.ρr; norm_num)

theorem gk_pos {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) : 0 < Copy.gk 0.91 ρ 40 k := by unfold Copy.gk; positivity
/-- The first half of `DegSound`. -/
theorem bst_lt {r : K.Row} (hρ : 0 < r.ρ) (hp : K.Row.prices r.ctx r.nx 1 r.lam = true) (k : ℕ) (h3 : 3 ≤ k) (hk : k < 2 * r.M) : Copy.bst 0.9 r.M k < Copy.gk 0.91 r.ρr 40 k := by
  have ρ0 : 0 < r.ρr := by unfold K.Row.ρr; positivity
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · have : 2 * l ∉ Copy.Jn r.M := fun h => by
      simp only [Copy.Jn, mem_image] at h; obtain ⟨i, -, h⟩ := h; omega
    unfold Copy.bst; rw [ite_eq_right this]; exact gk_pos ρ0 _
  · exact of_lt (pr_lt hp l (by omega) (show l < r.M by omega)) (in_bst r.M l) (in_gk (in_ρ r) l)

theorem side_ρ {r : K.Row} (h : r.side = true) : 0 < r.ρ := of_decide_eq_true (by simpa only [Nat.blt_eq, decide_eq_true_eq] using (ok_and (ok_and (ok_and h).2).1).2)

/-- `DegSound` from the bound for one set. -/
theorem degSound_of (C : CellSound) : DegSound := by
  intro r n v s d hside hR hnx hm h hp
  refine ⟨bst_lt (side_ρ hside) hp, fun θ hθ => ?_⟩
  rw [sum_div]
  refine pr_sum (x := r.ctx) (nx := r.nx) (F := fun i => (1 / 2) ^ (2 * i) * Erasure.aj (2 * i + 1) * (Copy.Ek v (2 * i + 1) fun S =>
    Copy.pk (Copy.bst 0.9 r.M S.card) (Copy.gk 0.91 r.ρr 40 S.card) (Copy.Ev Erasure.Wide.km (LH r.Hr s) r.Rr v S - 1) (Copy.zP v r.M θ S)) / s ^ 2) (fun l p l1 hl hc => ?_) r.lam 1 le_rfl hp
  obtain ⟨L, m⟩ := p
  obtain ⟨c1, c2, c3⟩ := hc
  have m0 : 0 < cond (Nat.beq l 3) r.nx 24 := by cases Nat.beq l 3 <;> [exact (by norm_num : 0 < 24); exact hnx]
  have key := C r n v s d hside hR hm h θ hθ l _ m L l1 hl m0 c1 c2 c3
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨g', L⟩⟩⟩⟩⟩⟩⟩ <;> try exact absurd c1 Bool.false_ne_true
  refine deg_le h (in_rs hm) (in_rd hm h.s_le_d) l1 (nn_iff.1 c1) m fun T hT => ?_
  have := key T hT
  rw [Fin.sum_univ_six] at this
  rw [hT]; exact this

end
end Every.Band.Grid
