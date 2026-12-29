import Below.Grid.Meet

/-! # Where the two parts of one degree meet: `CellSound` is proved in DegCell and used in DegSum -/
namespace Every.Band.Grid
open Every.Band.Dual.Cert
noncomputable section

/-- The six multipliers of a row. -/
def lamr (L : List ℤ) (i : Fin 6) : ℝ := ((L.getD i 0 : ℤ) : ℝ) / 10000000

/-- The pointwise bound for one set of size `k = 2 l + 1`; the hypotheses are the parts of `K.Row.prices` for this degree, `m` the defect in the unit `10^-9`. -/
def CellSound : Prop := ∀ (r : K.Row) (n : ℕ) (v : Fin n → ℝ) (s d : ℝ), r.side = true → r.R ≤ 1000 → r.Mem s d → Dir v s d →
  ∀ θ : ℕ → ℝ, (∀ j ∈ Copy.Jn r.M, 0 ≤ θ j ∧ θ j ≤ Copy.bst 0.9 r.M j) →
  ∀ (l nx m : ℕ) (L : List ℤ), 1 ≤ l → l < r.M → 0 < nx → K.lamOk L = true → K.lt (K.bst r.M l) (K.gk r.ctx.ρ l) = true →
  (∀ i < nx, K.uCell r.ctx (K.c5 r.ctx.ms l) (K.fac r.ctx.s l) (K.bst r.M l) (K.gk r.ctx.ρ l) l L (.rat m 1000000000) nx i = true) →
  ∀ S : Finset (Fin n), S.card = 2 * l + 1 →
  (1 / 2) ^ (2 * l) * Erasure.aj (2 * l + 1) / s ^ 2 *
      Copy.pk (Copy.bst 0.9 r.M (2 * l + 1)) (Copy.gk 0.91 r.ρr 40 (2 * l + 1)) (Copy.Ev Erasure.Wide.km (LH r.Hr s) r.Rr v S - 1) (Copy.zP v r.M θ S) ≤
    ∑ i, lamr L i * six (2 * l + 1) s (uS v s S) (wS v s S) i + (m : ℝ) / 1000000000

end
end Every.Band.Grid
