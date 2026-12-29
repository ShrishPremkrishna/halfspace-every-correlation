import Below.Grid.Data

/-! # The test of a row in pieces small enough for the kernel -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert
open Iv

/-- The cells `a ≤ i < a + m` of one degree. -/
def Row.cells (r : Row) (l : ℕ) (p : List ℤ × ℕ) (a m : ℕ) : Bool :=
  all m fun i => uCell r.ctx (c5 r.ctx.ms l) (fac r.ctx.s l) (bst r.ctx.M l) (gk r.ctx.ρ l) l p.1 (rat p.2 1000000000) (cond (Nat.beq l 3) r.nx 24) (Nat.add a i)
def Row.pre (r : Row) (l : ℕ) (p : List ℤ × ℕ) : Bool := and (lamOk p.1) (lt (bst r.ctx.M l) (gk r.ctx.ρ l))
abbrev I3 := Iv × Iv × Iv
def add3 (x y : I3) : I3 := (add x.1 y.1, add x.2.1 y.2.1, add x.2.2 y.2.2)
/-- The three sums over the bins `a ≤ i < a + m`. -/
def Row.blk (r : Row) (a m : ℕ) : I3 :=
  (sum (fun i => tJ r.Hv r.sb (div r.sb r.sa) r.N (Nat.add a i)) m, sum (fun i => tM r.Hv r.sb (div (mul (mul pi r.Hv) (sqrt r.sa)) (nat 2)) r.N (Nat.add a i)) m,
    sum (fun i => tT r.Hv r.sb (mul (mul r.Rv r.Hv) r.sa) r.N (Nat.add a i)) m)
/-- `main` from the three sums. -/
def Row.mainS (r : Row) (S : I3) : Bool :=
  (fun j m t => (fun c => and (and (le m (rat 27 100)) (le (rat 5 100) c)) (all (Nat.succ (Nat.div (Nat.sub r.b r.a) 3)) fun i =>
      goal r.M r.a r.b (add (add (add (mul c m) (mul (nat 40) (sq t))) (cond (Nat.beq r.M 4) (rat 382 100000) (rat 460 100000))) (r.costs 1 r.lam)) i))
    (div (mul (mul (nat 4) (rat r.ρ 100)) j) (mul (nat 64) (pow (rat 91 100) 7))))
  (div (mul (dz r.N) S.1) (mul pi (mul r.Hv r.sb)))
  (add (mul F.k0 (add (add (div (sq (mul (rat 227 100) r.Hv)) (nat 24)) (rat 1 12)) (mul (rat 105 1000) (mul r.sb r.db)))) (mul (div (mul (mul F.Ko r.Hv) (dz r.N)) r.sa) S.2.1))
  (mul (div (mul (mul (sqrt (nat 2)) F.Ko) (dz r.N)) r.sa) S.2.2)

theorem sum_split (f : ℕ → Iv) (a m : ℕ) : sum f (a + m) = add (sum f a) (sum (fun i => f (Nat.add a i)) m) := by
  induction m with
  | zero => change sum f a = add (sum f a) (nat 0); simp [add, nat]
  | succ m ih =>
    change add (sum f (a + m)) (f (a + m)) = add (sum f a) (add (sum (fun i => f (Nat.add a i)) m) (f (a + m)))
    rw [ih]; simp only [add, Iv.mk.injEq]; exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _, Bool.and_assoc _ _ _⟩
theorem blk_split (r : Row) (a m k : ℕ) : r.blk a (m + k) = add3 (r.blk a m) (r.blk (a + m) k) := by
  have e : ∀ i, Nat.add (a + m) i = Nat.add a (Nat.add m i) := fun i => Nat.add_assoc a m i
  simp only [Row.blk, add3, sum_split, e]
/-- Blocks of the length `m`, one after the other. -/
theorem blk_of (r : Row) (m : ℕ) : ∀ (L : List I3) (a : ℕ), (∀ j (h : j < L.length), r.blk (a + j * m) m = L[j]) → r.blk a (L.length * m) = L.foldr add3 (nat 0, nat 0, nat 0)
  | [], a, _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | x :: L, a, h => by
    have h0 := h 0 (by simp)
    have hr := blk_of r m L (a + m) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [show a + m + j * m = a + (j + 1) * m by ring]; simpa using this
    rw [List.length_cons, show (L.length + 1) * m = m + L.length * m by ring, blk_split, hr]
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [h0]; rfl
theorem main_of {r : Row} (m : ℕ) (L : List I3) (h : ∀ j (h : j < L.length), r.blk (j * m) m = L[j]) (hN : L.length * m = r.N) (hm : r.mainS (L.foldr add3 (nat 0, nat 0, nat 0)) = true) : r.main = true := by
  rw [← blk_of r m L 0 fun j hj => by rw [Nat.zero_add]; exact h j hj, hN] at hm
  have e : ∀ i, Nat.add 0 i = i := Nat.zero_add
  simp only [Row.blk, e] at hm
  exact hm

theorem all_iff (k : ℕ) (f : ℕ → Bool) : all k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [all]
  | succ k ih =>
    change (f k && all k f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h i hi => by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'; exacts [h.2 i h', h' ▸ h.1], fun h => ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩⟩

/-- All the cells from blocks of the length `m`. -/
theorem cells_of {r : Row} {l : ℕ} {p : List ℤ × ℕ} {m n : ℕ} (hm : 0 < m) (h : ∀ j, j * m < n → r.cells l p (j * m) m = true) {i : ℕ} (hi : i < n) :
    uCell r.ctx (c5 r.ctx.ms l) (fac r.ctx.s l) (bst r.ctx.M l) (gk r.ctx.ρ l) l p.1 (rat p.2 1000000000) (cond (Nat.beq l 3) r.nx 24) i = true := by
  have h1 := (all_iff _ _).1 (h (i / m) (lt_of_le_of_lt (Nat.div_mul_le_self i m) hi)) (i % m) (Nat.mod_lt i hm)
  have e : Nat.add (i / m * m) (i % m) = i := by change i / m * m + i % m = i; rw [Nat.mul_comm]; exact Nat.div_add_mod i m
  rwa [e] at h1

theorem prices_cons {r : Row} {l : ℕ} {p : List ℤ × ℕ} {t : List (List ℤ × ℕ)} (h : r.pre l p = true)
    (hc : ∀ i < cond (Nat.beq l 3) r.nx 24, uCell r.ctx (c5 r.ctx.ms l) (fac r.ctx.s l) (bst r.ctx.M l) (gk r.ctx.ρ l) l p.1 (rat p.2 1000000000) (cond (Nat.beq l 3) r.nx 24) i = true)
    (ht : Row.prices r.ctx r.nx (Nat.succ l) t = true) : Row.prices r.ctx r.nx l (p :: t) = true := by
  change (r.pre l p && all _ _ && _) = true
  rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨h, (all_iff _ _).2 hc⟩, ht⟩

/-- The blocks one by one, for the tables. -/
def Blks (r : Row) (m : ℕ) : ℕ → List I3 → Prop
  | _, [] => True
  | j, x :: L => r.blk (j * m) m = x ∧ Blks r m (j + 1) L
theorem blks_get {r : Row} {m : ℕ} : ∀ {L : List I3} {a : ℕ}, Blks r m a L → ∀ j (h : j < L.length), r.blk ((a + j) * m) m = L[j]
  | [], _, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, _, hb, 0, _ => hb.1
  | _ :: L, a, hb, j + 1, h => by
    have := blks_get hb.2 j (by simpa using h)
    rw [show a + (j + 1) = a + 1 + j by ring]; simpa using this
theorem main_blks {r : Row} (m : ℕ) (L : List I3) (h : Blks r m 0 L) (hN : L.length * m = r.N) (hm : r.mainS (L.foldr add3 (nat 0, nat 0, nat 0)) = true) : r.main = true :=
  main_of m L (fun j hj => by have := blks_get h j hj; rwa [Nat.zero_add] at this) hN hm
def Cls (r : Row) (l : ℕ) (p : List ℤ × ℕ) (m : ℕ) : ℕ → Prop
  | 0 => True
  | c + 1 => Cls r l p m c ∧ r.cells l p (c * m) m = true
theorem cls_get {r : Row} {l : ℕ} {p : List ℤ × ℕ} {m : ℕ} : ∀ {c : ℕ}, Cls r l p m c → ∀ j < c, r.cells l p (j * m) m = true
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, hc, j, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact cls_get hc.1 j h'
    · subst h'; exact hc.2
/-- One degree from its blocks. -/
theorem prices_cls {r : Row} {l : ℕ} {p : List ℤ × ℕ} {t : List (List ℤ × ℕ)} (m c : ℕ) (hm : 0 < m) (h : r.pre l p = true) (hc : Cls r l p m c) (hn : cond (Nat.beq l 3) r.nx 24 = c * m)
    (ht : Row.prices r.ctx r.nx (l + 1) t = true) : Row.prices r.ctx r.nx l (p :: t) = true :=
  prices_cons h (fun _ hi => cells_of hm (fun j hj => cls_get hc j (Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_eq hj hn))) hi) ht
theorem ok_of {r : Row} (h1 : r.side = true) (h2 : r.main = true) (h3 : Row.prices r.ctx r.nx 1 r.lam = true) : r.ok = true := by
  unfold Row.ok; rw [h1, h2, h3]; rfl
theorem prices_nil {r : Row} : Row.prices r.ctx r.nx r.M [] = true := Nat.beq_refl r.M

deriving instance DecidableEq for Every.Band.Dual.Cert.Iv
end Every.Band.Grid.K
