import Below.One.Final
import Below.One.Rest
import Below.Nine.Sparse
import Below.Nine.Shape
import Below.Tilt.Final
import Below.Small.Final
import Below.Grid.Top

/-! # The two ranges together: every part of the proof is put in, and only the theorems on the degrees one and three are hypotheses -/
namespace Every.One
open Real Every.Erasure Every.Band

/-- The remainder at one half. -/
theorem tiltBound : TiltBound := fun _ a ha hx => Tilt.tilt_bound a ha hx

/-- Every halfspace and every `0 < r ≤ 1/2`, from the level-one theorem and the degree-three theorem. -/
theorem halfBound (hL : LevelOne) (hC : LevelThree) : HalfBound :=
  half_of tiltBound six_small Nine.upperNine Nine.nineShape Nine.nineLarge Band.Small.smallTop Band.Grid.gridTop hL hC

/-- **Every halfspace and every `0 < r < 1`**, from the same two theorems. -/
theorem everyBound (hL : LevelOne) (hC : LevelThree) : EveryBound :=
  every_of_pieces tiltBound six_small Nine.upperNine Nine.nineShape Nine.nineLarge Band.Small.smallTop Band.Grid.gridTop hL hC

end Every.One
