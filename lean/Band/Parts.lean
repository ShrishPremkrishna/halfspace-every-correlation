import Band.Dual.Join
import Band.Dual.Slope
import Band.Dual.Large
import Band.Dual.Norms.Pure
import Band.Dual.Norms.Mixed3
import Band.Dual.Signed.ScalarT
import Band.Dual.Signed.Collide
import Band.Dual.Cert.Tab
import Band.Fifteen.Cap2
import Band.Fifteen.Main
import Band.Seven.Join
import Band.Polar.Cert.Tab
import Band.Chi.Final

/-! # All parts together

From the level-one theorem alone: the caps and the final slope. With the pairings of the two-square step, the bound for 1/2 ≤ r ≤ 9/10. -/
namespace Every.Band

theorem cap2_of (h : LevelOne) : Cap2 := cap2 (fifteen mask h) (cap0 h) polarTab chiTab
theorem slope_all : Dual.SlopeD := Dual.slopeD polarTab chiTab
theorem owed_of (h : Dual.Signed) : Dual.Owed := ⟨Dual.Nrm.pure, Dual.Nrm.mixed, Dual.large, Dual.Sig.draws, h, Dual.Sig.scalar Dual.factors, Dual.arithmetic⟩
theorem bandBound_of (h : LevelOne) (hS : Dual.Signed) : BandBound := Dual.band_of h mask (cap2_of h) slope_all (owed_of hS)

end Every.Band
