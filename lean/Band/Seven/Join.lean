import Band.Seven.Main
import Band.Seven.Cap
import Band.Mask.Main
import Band.Mask.SmallMax

/-! # `Cap0` from the level-one theorem alone -/
namespace Every.Band
theorem cap0 (h : LevelOne) : Cap0 := cap0_of mask (seven_of h) h (smallMax h)
end Every.Band
