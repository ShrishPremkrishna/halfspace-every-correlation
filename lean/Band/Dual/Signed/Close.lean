import Band.Dual.Signed.Integrate
import Band.Dual.Signed.PointC
import Band.Dual.Signed.MarkFin
import Band.Dual.Norms.Factors2

/-! # `Signed`, without hypotheses -/
namespace Every.Band.Dual.Sig

theorem signed_closed : Signed := signed ptLow ptUp (ptMark factors) tailAll

end Every.Band.Dual.Sig
