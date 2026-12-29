import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 6 -/
theorem r6_s : r6.side = true := by decide +kernel
theorem r6_b0 : r6.blk 0 64 = (⟨498749488168643894780, 498749488168643916580, true⟩, ⟨2899339, 2899628, true⟩, ⟨55070165006834892, 55070165006835174, true⟩) := by decide +kernel
theorem r6_b1 : r6.blk 64 64 = (⟨926696935559072556, 926696935559073040, true⟩, ⟨0, 303, true⟩, ⟨143871731, 143871945, true⟩) := by decide +kernel
theorem r6_b2 : r6.blk 128 64 = (⟨2591583545819, 2591583545997, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r6_b3 : r6.blk 192 64 = (⟨1950183, 1950358, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r6_b4 : r6.blk 256 64 = (⟨579, 746, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r6_b5 : r6.blk 320 64 = (⟨490041, 490183, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r6_b6 : r6.blk 384 64 = (⟨311452156970, 311452157089, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r6_b7 : r6.blk 448 64 = (⟨16395816342689871, 16395816342689970, true⟩, ⟨0, 64, true⟩, ⟨2893, 2959, true⟩) := by decide +kernel
def r6_L : List I3 := [(⟨498749488168643894780, 498749488168643916580, true⟩, ⟨2899339, 2899628, true⟩, ⟨55070165006834892, 55070165006835174, true⟩), (⟨926696935559072556, 926696935559073040, true⟩, ⟨0, 303, true⟩, ⟨143871731, 143871945, true⟩), (⟨2591583545819, 2591583545997, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨1950183, 1950358, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨579, 746, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨490041, 490183, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨311452156970, 311452157089, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨16395816342689871, 16395816342689970, true⟩, ⟨0, 64, true⟩, ⟨2893, 2959, true⟩)]
theorem r6_m : r6.main = true := main_blks 64 r6_L ⟨r6_b0, r6_b1, r6_b2, r6_b3, r6_b4, r6_b5, r6_b6, r6_b7, trivial⟩ rfl (by decide +kernel)
def r6_p5 : List ℤ × ℕ := ([-82, 1267, 115, 0, 0, 3486], 32)
theorem r6_d5 : r6.pre 5 r6_p5 = true := by decide +kernel
theorem r6_c5_0 : r6.cells 5 r6_p5 0 24 = true := by decide +kernel
def r6_p4 : List ℤ × ℕ := ([-129, 5473, 1298, 0, 0, 18216], 50)
theorem r6_d4 : r6.pre 4 r6_p4 = true := by decide +kernel
theorem r6_c4_0 : r6.cells 4 r6_p4 0 24 = true := by decide +kernel
def r6_p3 : List ℤ × ℕ := ([-6817, 92331, 0, 6795, 0, 375102], 5)
theorem r6_d3 : r6.pre 3 r6_p3 = true := by decide +kernel
theorem r6_c3_0 : r6.cells 3 r6_p3 0 16 = true := by decide +kernel
theorem r6_c3_1 : r6.cells 3 r6_p3 16 16 = true := by decide +kernel
theorem r6_c3_2 : r6.cells 3 r6_p3 32 16 = true := by decide +kernel
theorem r6_c3_3 : r6.cells 3 r6_p3 48 16 = true := by decide +kernel
def r6_p2 : List ℤ × ℕ := ([631, 0, 0, 0, 0, 0], 1)
theorem r6_d2 : r6.pre 2 r6_p2 = true := by decide +kernel
theorem r6_c2_0 : r6.cells 2 r6_p2 0 24 = true := by decide +kernel
def r6_p1 : List ℤ × ℕ := ([72, 1663, 0, 0, 0, 0], 29)
theorem r6_d1 : r6.pre 1 r6_p1 = true := by decide +kernel
theorem r6_c1_0 : r6.cells 1 r6_p1 0 24 = true := by decide +kernel
theorem r6_ok : r6.ok = true := ok_of r6_s r6_m (prices_cls 24 1 (by decide) r6_d1 ⟨trivial, r6_c1_0⟩ rfl (prices_cls 24 1 (by decide) r6_d2 ⟨trivial, r6_c2_0⟩ rfl (prices_cls 16 4 (by decide) r6_d3 ⟨⟨⟨⟨trivial, r6_c3_0⟩, r6_c3_1⟩, r6_c3_2⟩, r6_c3_3⟩ rfl (prices_cls 24 1 (by decide) r6_d4 ⟨trivial, r6_c4_0⟩ rfl (prices_cls 24 1 (by decide) r6_d5 ⟨trivial, r6_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 7 -/
theorem r7_s : r7.side = true := by decide +kernel
theorem r7_b0 : r7.blk 0 64 = (⟨388873550218840888082, 388873550218840901593, true⟩, ⟨4458547821, 4458548171, true⟩, ⟨152801777828454519, 152801777828454827, true⟩) := by decide +kernel
theorem r7_b1 : r7.blk 64 64 = (⟨20996976445969803, 20996976445969994, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩) := by decide +kernel
theorem r7_b2 : r7.blk 128 64 = (⟨3965436266, 3965436425, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r7_b3 : r7.blk 192 64 = (⟨217799740496, 217799740637, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r7_b4 : r7.blk 256 64 = (⟨106201934494200942, 106201934494201077, true⟩, ⟨0, 64, true⟩, ⟨43453197, 43453270, true⟩) := by decide +kernel
def r7_L : List I3 := [(⟨388873550218840888082, 388873550218840901593, true⟩, ⟨4458547821, 4458548171, true⟩, ⟨152801777828454519, 152801777828454827, true⟩), (⟨20996976445969803, 20996976445969994, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩), (⟨3965436266, 3965436425, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨217799740496, 217799740637, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨106201934494200942, 106201934494201077, true⟩, ⟨0, 64, true⟩, ⟨43453197, 43453270, true⟩)]
theorem r7_m : r7.main = true := main_blks 64 r7_L ⟨r7_b0, r7_b1, r7_b2, r7_b3, r7_b4, trivial⟩ rfl (by decide +kernel)
def r7_p5 : List ℤ × ℕ := ([-155, 1580, 525, 0, 46, 4512], 52)
theorem r7_d5 : r7.pre 5 r7_p5 = true := by decide +kernel
theorem r7_c5_0 : r7.cells 5 r7_p5 0 24 = true := by decide +kernel
def r7_p4 : List ℤ × ℕ := ([-300, 7276, 1925, 0, 0, 23437], 1)
theorem r7_d4 : r7.pre 4 r7_p4 = true := by decide +kernel
theorem r7_c4_0 : r7.cells 4 r7_p4 0 24 = true := by decide +kernel
def r7_p3 : List ℤ × ℕ := ([3375, 0, 348073, 375246, 0, 73110], 1)
theorem r7_d3 : r7.pre 3 r7_p3 = true := by decide +kernel
theorem r7_c3_0 : r7.cells 3 r7_p3 0 16 = true := by decide +kernel
theorem r7_c3_1 : r7.cells 3 r7_p3 16 16 = true := by decide +kernel
theorem r7_c3_2 : r7.cells 3 r7_p3 32 16 = true := by decide +kernel
theorem r7_c3_3 : r7.cells 3 r7_p3 48 16 = true := by decide +kernel
def r7_p2 : List ℤ × ℕ := ([980, 0, 0, 0, 0, 0], 27)
theorem r7_d2 : r7.pre 2 r7_p2 = true := by decide +kernel
theorem r7_c2_0 : r7.cells 2 r7_p2 0 24 = true := by decide +kernel
def r7_p1 : List ℤ × ℕ := ([101, 2307, 0, 0, 0, 0], 2)
theorem r7_d1 : r7.pre 1 r7_p1 = true := by decide +kernel
theorem r7_c1_0 : r7.cells 1 r7_p1 0 24 = true := by decide +kernel
theorem r7_ok : r7.ok = true := ok_of r7_s r7_m (prices_cls 24 1 (by decide) r7_d1 ⟨trivial, r7_c1_0⟩ rfl (prices_cls 24 1 (by decide) r7_d2 ⟨trivial, r7_c2_0⟩ rfl (prices_cls 16 4 (by decide) r7_d3 ⟨⟨⟨⟨trivial, r7_c3_0⟩, r7_c3_1⟩, r7_c3_2⟩, r7_c3_3⟩ rfl (prices_cls 24 1 (by decide) r7_d4 ⟨trivial, r7_c4_0⟩ rfl (prices_cls 24 1 (by decide) r7_d5 ⟨trivial, r7_c5_0⟩ rfl (prices_nil))))))

end Every.Band.Grid.K
