import Band.Dual.Cert.Exp
import Band.Dual.Cert.Fns
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Every function of `Fns.lean` encloses its original: parameters and weights -/
namespace Every.Band.Dual.Cert
open Real
noncomputable section

/-- Follows the shape of the computation; the terms in brackets are tried first. -/
syntax "iv" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| iv) => `(tactic| iv [])
  | `(tactic| iv [$ts,*]) => `(tactic| repeat' first
      $[| with_reducible apply $(ts.getElems)]*
      | with_reducible assumption
      | with_reducible exact In.one
      | with_reducible exact In.zero
      | with_reducible exact In.odd _
      | with_reducible exact In.even _
      | with_reducible exact In.ofNat _
      | with_reducible exact In.nat _
      | with_reducible exact In.rat (by norm_num)
      | with_reducible apply In.add
      | with_reducible apply In.sub
      | with_reducible apply In.mul
      | with_reducible apply In.div
      | with_reducible apply In.pow
      | with_reducible apply In.sqrt
      | with_reducible apply In.exp
      | with_reducible apply In.mind
      | with_reducible apply In.min
      | with_reducible apply In.max)

theorem In.neg {x : ℝ} {I : Iv} (h : In x I) : In (-x) (F.neg I) := by have := In.zero.sub h; rwa [zero_sub] at this

variable {r z p L h D q s C a e A x : ℝ} {R Z P Lᵢ H Dᵢ Q S Cᵢ Aᵢ E X : Iv}

theorem in_Ko : In Ko F.Ko := fun _ => by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have e : Ko * N = 2 * N / π := by unfold Ko; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ pi_pos]; norm_num [F.Ko, N]; linarith
  · rw [div_le_iff₀ pi_pos]; norm_num [F.Ko, N]; linarith
theorem in_k0 : In k0 F.k0 := in_Ko.sqrt
theorem in_Yo : In Yo F.Yo := by unfold Yo F.Yo; iv
theorem in_pp (hr : In r R) : In (pp r) (F.pp R) := by unfold pp F.pp; iv
theorem in_dd (hr : In r R) : In (dd r) (F.dd R) := (in_pp hr).sqrt
theorem in_mm (hr : In r R) : In (mm r) (F.mm R) := In.one.div (in_pp hr)
theorem in_Dl (hr : In r R) : In (Dl r) (F.Dl R) := by unfold Dl F.Dl; iv
theorem in_et (hr : In r R) : In (et r) (F.et R) := by unfold et F.et; iv [in_pp]
theorem in_uz (hr : In r R) : In (uz r) (F.uz R) := by unfold uz F.uz; iv
theorem in_ud (hr : In r R) : In (ud r) (F.ud R) := by unfold ud F.ud; iv [in_pp]
theorem in_be (hr : In r R) : In (be r) (F.be R) := by unfold be F.be; iv [in_ud]

/-! ## Weights -/
structure InM (M : Mo) (T : F.Mo) : Prop where
  sg : ∀ {q Q}, In q Q → ∀ i, In (M.sg q i) (T.sg Q i)
  ng : ∀ {q Q}, In q Q → ∀ i, In (M.ng q i) (T.ng Q i)
  tl : ∀ {q Q s S}, In q Q → In s S → In (M.tl q s) (T.tl Q S)
  st : ∀ {C Cᵢ a A e E}, In C Cᵢ → In a A → In e E → In (M.st C a e) (T.st Cᵢ A E)
theorem InM.ab {M : Mo} {T : F.Mo} (h : InM M T) (hq : In q Q) (i : ℕ) : In (M.ab q i) (T.ab Q i) := (h.sg hq i).add ((In.ofNat 2).mul (h.ng hq i))
theorem InM.ps {M : Mo} {T : F.Mo} (h : InM M T) (hq : In q Q) (i : ℕ) : In (M.ps q i) (T.ps Q i) := (h.sg hq i).add (h.ng hq i)

theorem in_hj (hA : In A Aᵢ) : ∀ j, In (hj A j) (F.hj Aᵢ j)
  | 0 => by unfold hj F.hj; iv
  | 1 => by unfold hj F.hj; iv
  | j + 2 => by
    have k := in_hj hA j
    have c : In ((j : ℝ) + 1) (.nat (j + 1)) := by simpa using In.nat (j + 1)
    unfold hj F.hj; iv
theorem in_gj (hC : In C Cᵢ) (ha : In a X) (he : In e E) (hA : In A Aᵢ) (j : ℕ) : In (gj C a e A j) (F.gj Cᵢ X E Aᵢ j) := by
  unfold gj F.gj; iv [in_hj, in_Yo]
theorem in_sgP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) (hq : In q Q) (i : ℕ) : In (sgP z p L h q i) (F.sgP Z P Lᵢ H Q i) := by
  induction i with
  | zero =>
    unfold sgP
    change In _ (Iv.div _ _)
    iv [in_k0]
  | succ i ih =>
    change In _ (Iv.add (Iv.mul _ (F.sgP Z P Lᵢ H Q i)) _)
    unfold sgP; iv [in_k0]
theorem in_HP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) : In (HP z p L h) (F.HP Z P Lᵢ H) := by unfold HP F.HP; iv
theorem in_XP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) : In (XP z p L h) (F.XP Z P Lᵢ H) := by unfold XP F.XP; iv [in_HP]
theorem in_ngP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) (i : ℕ) : In (ngP z p L h q i) (F.ngP Z P Lᵢ H Q i) := by
  unfold ngP F.ngP; iv [in_Ko, in_HP, in_XP]
theorem in_tlP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) (hD : In D Dᵢ) (hq : In q Q) (hs : In s S) :
    In (tlP z p L h D q s) (F.tlP Z P Lᵢ H Dᵢ Q S) := by
  unfold tlP F.tlP; dsimp only; iv [in_Ko, in_Yo, In.neg]
theorem in_stP (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) (hD : In D Dᵢ) (hC : In C Cᵢ) (ha : In a X) (he : In e E) :
    In (stP z p L h D C a e) (F.stP Z P Lᵢ H Dᵢ Cᵢ X E) := by
  unfold stP F.stP; dsimp only; iv [in_Ko, in_k0, in_Yo, in_gj, In.neg]
theorem in_pair (hz : In z Z) (hp : In p P) (hL : In L Lᵢ) (hh : In h H) (hD : In D Dᵢ) : InM (pairM z p L h D) (F.pairM Z P Lᵢ H Dᵢ) :=
  ⟨in_sgP hz hp hL hh, fun {q Q} _ => in_ngP (q := q) (Q := Q) hz hp hL hh, in_tlP hz hp hL hh hD, in_stP hz hp hL hh hD⟩
theorem in_pA (hr : In r R) : InM (pA r) (F.pA R) := in_pair hr (in_pp hr) (by iv [in_dd]) (by iv) (in_Dl hr)
theorem in_pT (hr : In r R) : InM (pT r) (F.pT R) := in_pair (by iv) (in_pp hr) (by iv [in_be]) (by iv) (in_Dl hr)
theorem in_oneM (hz : In z Z) : InM (oneM z) (F.oneM Z) where
  sg hq i := by unfold oneM F.oneM; dsimp only; iv [in_k0]
  ng _ _ := In.zero
  tl hq hs := by unfold oneM F.oneM; dsimp only; iv [in_Ko, in_Yo, In.neg]
  st hC ha he := by unfold oneM F.oneM; dsimp only; iv [in_Ko, in_k0, in_Yo, in_gj, In.neg]
theorem in_oD (hr : In r R) : InM (oneM (dd r)) (F.oneM (F.dd R)) := in_oneM (in_dd hr)
end
end Every.Band.Dual.Cert
