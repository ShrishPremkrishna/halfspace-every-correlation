import Below.Copy.Interfaces
import Below.Copy.SecantSign
import Below.Copy.Damp
import Below.Copy.Extra
import Below.Copy.Predict

/-! # The statements of `Below/Copy/Interfaces.lean`, proved -/
namespace Every.Band.Copy

theorem secant : Secant := fun _ _ _ _ _ _ _ L C h0 h1 h2 h3 hf hN hq0 hq => secant_sign L C h0 h1 h2 h3 hf hN hq0 hq
theorem copySquare : CopySquare := fun _ hm _ _ hT hl hl1 _ v _ hf => copy_square hm hT hl hl1 v hf
theorem damping : Damping := fun _ _ hv t => ⟨mus_ge hv t, fun _ hM hB => mus_ge2 hv hM hB t⟩
theorem dampingD : DampingD := fun _ _ _ _ _ hv s0 s1 hB hD hh t => mus_ge3 hv s0 s1 hB hD hh t
theorem projections : Projections := fun _ _ hv _ hj S => coeff_Ph hv hj S
theorem levelSplit : LevelSplit := fun _ _ hv f _ hj => level_split f hv hj
theorem predictor : Predictor := fun _ v m T R S => ⟨V0_all m T R v S, fun hv t => prod_gauss hv S t⟩
theorem tailNorm : TailNorm := fun _ hm _ _ _ hT hR h0 h1 _ v => tail_norm hm hT hR h0 h1 v
theorem meanBound : MeanBound := fun _ hm _ _ _ hT hL hq _ _ hv hvL => EM_le hm hT hq hv hL hvL
theorem secantPick : SecantPick := fun _ _ _ _ _ _ L C h0 h1 h2 h3 hf hN hE hq => secant_pick L C h0 h1 h2 h3 hf hN hE hq
theorem rnSix : RnSix := Rn_six
theorem hermiteSum : HermiteSum := Ph_sum
theorem levelScal : LevelScal := fun _ _ hv f _ hj h3 => level_scal f hv hj h3
theorem levelsFromCopy : LevelsFromCopy := fun _ hm _ _ _ _ _ _ _ _ _ hT hl hl1 hq hρ hν hJ0 hg _ _ hv _ hf _ hθ e hM hJ hV =>
  levels_from_copy hm hT hl hl1 hv hf hq hθ hρ hν hJ0 hg e hM hJ hV

end Every.Band.Copy
