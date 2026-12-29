import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 8 -/
theorem r8_s : r8.side = true := by decide +kernel
theorem r8_b0 : r8.blk 0 64 = (⟨279756204503350728608, 279756204503350743847, true⟩, ⟨4390351732, 4390352293, true⟩, ⟨178643250650475507, 178643250650475928, true⟩) := by decide +kernel
theorem r8_b1 : r8.blk 64 64 = (⟨6778137709746, 6778137709923, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩) := by decide +kernel
theorem r8_b2 : r8.blk 128 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r8_b3 : r8.blk 192 64 = (⟨3806, 3934, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r8_b4 : r8.blk 256 64 = (⟨1035412350512357, 1035412350512453, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r8_L : List I3 := [(⟨279756204503350728608, 279756204503350743847, true⟩, ⟨4390351732, 4390352293, true⟩, ⟨178643250650475507, 178643250650475928, true⟩), (⟨6778137709746, 6778137709923, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨3806, 3934, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨1035412350512357, 1035412350512453, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r8_m : r8.main = true := main_blks 64 r8_L ⟨r8_b0, r8_b1, r8_b2, r8_b3, r8_b4, trivial⟩ rfl (by decide +kernel)
def r8_p5 : List ℤ × ℕ := ([127, 3461, 0, 3240, 0, 0], 29)
theorem r8_d5 : r8.pre 5 r8_p5 = true := by decide +kernel
theorem r8_c5_0 : r8.cells 5 r8_p5 0 24 = true := by decide +kernel
def r8_p4 : List ℤ × ℕ := ([599, 19256, 0, 15687, 0, 0], 1)
theorem r8_d4 : r8.pre 4 r8_p4 = true := by decide +kernel
theorem r8_c4_0 : r8.cells 4 r8_p4 0 24 = true := by decide +kernel
def r8_p3 : List ℤ × ℕ := ([4044, 270904, 0, 244604, 0, 0], 177)
theorem r8_d3 : r8.pre 3 r8_p3 = true := by decide +kernel
theorem r8_c3_0 : r8.cells 3 r8_p3 0 16 = true := by decide +kernel
theorem r8_c3_1 : r8.cells 3 r8_p3 16 16 = true := by decide +kernel
theorem r8_c3_2 : r8.cells 3 r8_p3 32 16 = true := by decide +kernel
theorem r8_c3_3 : r8.cells 3 r8_p3 48 16 = true := by decide +kernel
def r8_p2 : List ℤ × ℕ := ([878, 0, -341, 0, 0, 0], 25)
theorem r8_d2 : r8.pre 2 r8_p2 = true := by decide +kernel
theorem r8_c2_0 : r8.cells 2 r8_p2 0 24 = true := by decide +kernel
def r8_p1 : List ℤ × ℕ := ([113, 2532, -669, 0, 0, 0], 1)
theorem r8_d1 : r8.pre 1 r8_p1 = true := by decide +kernel
theorem r8_c1_0 : r8.cells 1 r8_p1 0 24 = true := by decide +kernel
theorem r8_ok : r8.ok = true := ok_of r8_s r8_m (prices_cls 24 1 (by decide) r8_d1 ⟨trivial, r8_c1_0⟩ rfl (prices_cls 24 1 (by decide) r8_d2 ⟨trivial, r8_c2_0⟩ rfl (prices_cls 16 4 (by decide) r8_d3 ⟨⟨⟨⟨trivial, r8_c3_0⟩, r8_c3_1⟩, r8_c3_2⟩, r8_c3_3⟩ rfl (prices_cls 24 1 (by decide) r8_d4 ⟨trivial, r8_c4_0⟩ rfl (prices_cls 24 1 (by decide) r8_d5 ⟨trivial, r8_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 9 -/
theorem r9_s : r9.side = true := by decide +kernel
theorem r9_b0 : r9.blk 0 64 = (⟨445730157925586340367, 445730157925586359568, true⟩, ⟨81189649603, 81189649925, true⟩, ⟨83735073803765320, 83735073803765587, true⟩) := by decide +kernel
theorem r9_b1 : r9.blk 64 64 = (⟨235748537586613481, 235748537586613762, true⟩, ⟨0, 137, true⟩, ⟨87785, 87926, true⟩) := by decide +kernel
theorem r9_b2 : r9.blk 128 64 = (⟨2736105397523, 2736105397682, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r9_b3 : r9.blk 192 64 = (⟨42273052847595, 42273052847731, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r9_b4 : r9.blk 256 64 = (⟨487249308826050560, 487249308826050844, true⟩, ⟨269, 333, true⟩, ⟨19746439191, 19746439264, true⟩) := by decide +kernel
def r9_L : List I3 := [(⟨445730157925586340367, 445730157925586359568, true⟩, ⟨81189649603, 81189649925, true⟩, ⟨83735073803765320, 83735073803765587, true⟩), (⟨235748537586613481, 235748537586613762, true⟩, ⟨0, 137, true⟩, ⟨87785, 87926, true⟩), (⟨2736105397523, 2736105397682, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨42273052847595, 42273052847731, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨487249308826050560, 487249308826050844, true⟩, ⟨269, 333, true⟩, ⟨19746439191, 19746439264, true⟩)]
theorem r9_m : r9.main = true := main_blks 64 r9_L ⟨r9_b0, r9_b1, r9_b2, r9_b3, r9_b4, trivial⟩ rfl (by decide +kernel)
def r9_p5 : List ℤ × ℕ := ([-208, 1535, 1932, 0, 475, 3567], 933)
theorem r9_d5 : r9.pre 5 r9_p5 = true := by decide +kernel
theorem r9_c5_0 : r9.cells 5 r9_p5 0 24 = true := by decide +kernel
def r9_p4 : List ℤ × ℕ := ([-788, 8093, 2384, 0, 0, 25005], 334)
theorem r9_d4 : r9.pre 4 r9_p4 = true := by decide +kernel
theorem r9_c4_0 : r9.cells 4 r9_p4 0 24 = true := by decide +kernel
def r9_p3 : List ℤ × ℕ := ([2092, 0, 322989, 351294, 0, 110577], 406)
theorem r9_d3 : r9.pre 3 r9_p3 = true := by decide +kernel
theorem r9_c3_0 : r9.cells 3 r9_p3 0 16 = true := by decide +kernel
theorem r9_c3_1 : r9.cells 3 r9_p3 16 16 = true := by decide +kernel
theorem r9_c3_2 : r9.cells 3 r9_p3 32 16 = true := by decide +kernel
theorem r9_c3_3 : r9.cells 3 r9_p3 48 16 = true := by decide +kernel
def r9_p2 : List ℤ × ℕ := ([1103, 0, 0, 0, 0, 0], 43)
theorem r9_d2 : r9.pre 2 r9_p2 = true := by decide +kernel
theorem r9_c2_0 : r9.cells 2 r9_p2 0 24 = true := by decide +kernel
def r9_p1 : List ℤ × ℕ := ([93, 2575, 0, 0, 0, 0], 51)
theorem r9_d1 : r9.pre 1 r9_p1 = true := by decide +kernel
theorem r9_c1_0 : r9.cells 1 r9_p1 0 24 = true := by decide +kernel
theorem r9_ok : r9.ok = true := ok_of r9_s r9_m (prices_cls 24 1 (by decide) r9_d1 ⟨trivial, r9_c1_0⟩ rfl (prices_cls 24 1 (by decide) r9_d2 ⟨trivial, r9_c2_0⟩ rfl (prices_cls 16 4 (by decide) r9_d3 ⟨⟨⟨⟨trivial, r9_c3_0⟩, r9_c3_1⟩, r9_c3_2⟩, r9_c3_3⟩ rfl (prices_cls 24 1 (by decide) r9_d4 ⟨trivial, r9_c4_0⟩ rfl (prices_cls 24 1 (by decide) r9_d5 ⟨trivial, r9_c5_0⟩ rfl (prices_nil))))))

end Every.Band.Grid.K
