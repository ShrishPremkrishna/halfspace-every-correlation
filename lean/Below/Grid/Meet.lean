import Below.Grid.Fn
import Below.Grid.Interfaces

/-! # Where the parts of the finite list meet

`QuadSound` is the quadrature, `DegSound` the prices of the degrees, `GoalSound` the right side, `Covering` the region covered by the list `rows` of `Data.lean`.
`Le y I`: `y` is at most a number enclosed by `I`. If the flag of `I` is false it says nothing. -/
namespace Every.Band.Grid
open Every.Band.Dual.Cert
noncomputable section

def Le (y : ℝ) (I : Iv) : Prop := ∃ x, y ≤ x ∧ In x I

/-- The numbers of a row. -/
def K.Row.Hr (r : K.Row) : ℝ := r.H / 1000
def K.Row.Rr (r : K.Row) : ℝ := r.R / 100
def K.Row.ρr (r : K.Row) : ℝ := r.ρ / 100
/-- `(s, d)` is in the rectangle. -/
structure K.Row.Mem (r : K.Row) (s d : ℝ) : Prop where
  s0 : (r.a : ℝ) / 10000 ≤ s
  s1 : s ≤ (r.b : ℝ) / 10000
  d0 : (r.c : ℝ) / 1000 ≤ d
  d1 : d ≤ (r.e : ℝ) / 1000

/-- The quadrature. `side` gives `0 < a`, `b ≤ 1300`, `0 < R`, `0 < H ≤ 1000`, `0 < N` and the conditions on `s R²`, `w R`. -/
def QuadSound : Prop := ∀ (r : K.Row) (s d : ℝ), r.side = true → r.Mem s d → s ≤ d →
  Le (J0D r.Hr s) (K.JQ r.Hv r.sa r.sb r.N) ∧ Le (m0D r.Hr s d) (K.m0 r.Hv r.sa r.sb r.db r.N) ∧ Le (TtD r.Hr r.Rr s) (K.TQ r.Hv r.Rv r.sa r.sb r.N)

/-- The prices of all the degrees, divided by `B = s²`; the sum is the last term of `Copy.LevelsFromCopy` at `q = .9`, `l = .91`, `ν = 40`. -/
def DegSound : Prop := ∀ (r : K.Row) (n : ℕ) (v : Fin n → ℝ) (s d : ℝ), r.side = true → r.R ≤ 1000 → 0 < r.nx → r.Mem s d → Dir v s d → K.Row.prices r.ctx r.nx 1 r.lam = true →
  (∀ k, 3 ≤ k → k < 2 * r.M → Copy.bst 0.9 r.M k < Copy.gk 0.91 r.ρr 40 k) ∧ ∀ θ : ℕ → ℝ, (∀ j ∈ Copy.Jn r.M, 0 ≤ θ j ∧ θ j ≤ Copy.bst 0.9 r.M j) →
  Le ((∑ i ∈ Finset.Ico 1 r.M, (1 / 2) ^ (2 * i) * Erasure.aj (2 * i + 1) * Copy.Ek v (2 * i + 1) fun S =>
    Copy.pk (Copy.bst 0.9 r.M S.card) (Copy.gk 0.91 r.ρr 40 S.card) (Copy.Ev Erasure.Wide.km (LH r.Hr s) r.Rr v S - 1) (Copy.zP v r.M θ S)) / s ^ 2) (r.costs 1 r.lam)

/-- The right side. `n = 2 M`; `y` is the cost divided by `B = s²`. -/
def GoalSound : Prop := ∀ (M a b : ℕ) (cost : Iv) (s y : ℝ), M = 4 ∨ M = 5 ∨ M = 6 → 0 < a → a ≤ b → b ≤ 1300 → (a : ℝ) / 10000 ≤ s → s ≤ (b : ℝ) / 10000 → Le y cost →
  K.all (Nat.succ (Nat.div (Nat.sub b a) 3)) (K.goal M a b cost) = true →
  One.Rn 0.9 M (One.E9 s) + One.bet 0.9 M 7 * (y * s ^ 2) < 0.074 * s ^ 2

/-- The rectangles of a list cover the region; for `rows` of `Data.lean`. -/
def Covering (l : List K.Row) : Prop := ∀ s d : ℝ, 0.02 ≤ s → s ≤ 0.13 → s ≤ d → d ≤ 1 → ∃ r ∈ l, r.Mem s d

end
end Every.Band.Grid
