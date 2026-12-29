import Band.Parts
import Band.Dual.Signed.Close

/-! # The bound for 1/2 ≤ r ≤ 9/10 from the level-one theorem alone -/
namespace Every.Band

theorem bandBound (h : LevelOne) : BandBound := bandBound_of h Dual.Sig.signed_closed

end Every.Band
