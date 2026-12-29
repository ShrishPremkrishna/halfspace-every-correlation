import Band.Cells
import Band.Polar.Cert.Cell

/-! # The check of one line of `Band.Cells`: its three caps -/
namespace Band.Cert

/-- `√(c/10^5)` in units of `2^-40`, rounded up; `chk` tests it. -/
def sOf : ℕ → ℕ
  | 500 => 77747212800
  | 1000 => 109951162778
  | 480 => 76176400113
  | 400 => 69539221153
  | 1100 => 115317752388
  | 1500 => 134662122716
  | 2100 => 159334372350
  | 300 => 60222732078
  | 2400 => 170335608934
  | 450 => 73757482253
  | 245 => 54423048960
  | 2500 => 173848052881
  | 390 => 68664479147
  | 205 => 49782506267
  | 2600 => 177290922808
  | 330 => 63162134264
  | 165 => 44662373452
  | 280 => 58180686615
  | 130 => 39643455520
  | 250 => 54975581389
  | 110 => 36466675220
  | _ => 0
/-- `100 d`. -/
def dOf (u : ℕ) : ℕ := if u ≤ 710 then 1 else if u ≤ 800 then 2 else 5
def chkC (l u c R : ℕ) : Bool := chk l u c (sOf c) (dOf u) R
/-- Equal caps are checked once. -/
def chk3 (z : Every.Band.Cell) : Bool :=
  Nat.ble 500 z.l && Nat.ble z.u 900 && Nat.ble 1 z.c0 && Nat.ble z.c0 3000 && Nat.ble 1 z.c1 && Nat.ble z.c1 3000 && Nat.ble 1 z.c2 && Nat.ble z.c2 3000 &&
  chkC z.l z.u z.c0 z.R0 && (Nat.beq z.c1 z.c0 && Nat.beq z.R1 z.R0 || chkC z.l z.u z.c1 z.R1) &&
  (Nat.beq z.c2 z.c1 && Nat.beq z.R2 z.R1 || chkC z.l z.u z.c2 z.R2)
def part (a n : ℕ) : List Every.Band.Cell := (Every.Band.cells.drop a).take n
end Band.Cert
