import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 16 -/
theorem r16_s : r16.side = true := by decide +kernel
theorem r16_b0 : r16.blk 0 64 = (⟨514113499195956383513, 514113499195956396337, true⟩, ⟨12735607367044, 12735607367385, true⟩, ⟨80625704677486891, 80625704677487079, true⟩) := by decide +kernel
theorem r16_b1 : r16.blk 64 64 = (⟨1895024791426164460, 1895024791426164882, true⟩, ⟨0, 137, true⟩, ⟨1699057761, 1699057932, true⟩) := by decide +kernel
theorem r16_b2 : r16.blk 128 64 = (⟨858979638087581, 858979638087745, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r16_b3 : r16.blk 192 64 = (⟨4486294514667577, 4486294514667718, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r16_b4 : r16.blk 256 64 = (⟨2127880554412666829, 2127880554412667298, true⟩, ⟨7708099, 7708166, true⟩, ⟨4588830438732, 4588830438814, true⟩) := by decide +kernel
def r16_L : List I3 := [(⟨514113499195956383513, 514113499195956396337, true⟩, ⟨12735607367044, 12735607367385, true⟩, ⟨80625704677486891, 80625704677487079, true⟩), (⟨1895024791426164460, 1895024791426164882, true⟩, ⟨0, 137, true⟩, ⟨1699057761, 1699057932, true⟩), (⟨858979638087581, 858979638087745, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨4486294514667577, 4486294514667718, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨2127880554412666829, 2127880554412667298, true⟩, ⟨7708099, 7708166, true⟩, ⟨4588830438732, 4588830438814, true⟩)]
theorem r16_m : r16.main = true := main_blks 64 r16_L ⟨r16_b0, r16_b1, r16_b2, r16_b3, r16_b4, trivial⟩ rfl (by decide +kernel)
def r16_p4 : List ℤ × ℕ := ([-1266, 6081, 11607, 1287, 2698, 14688], 4)
theorem r16_d4 : r16.pre 4 r16_p4 = true := by decide +kernel
theorem r16_c4_0 : r16.cells 4 r16_p4 0 24 = true := by decide +kernel
def r16_p3 : List ℤ × ℕ := ([-4847, 0, 290480, 157086, 45998, 143405], 65)
theorem r16_d3 : r16.pre 3 r16_p3 = true := by decide +kernel
theorem r16_c3_0 : r16.cells 3 r16_p3 0 16 = true := by decide +kernel
theorem r16_c3_1 : r16.cells 3 r16_p3 16 16 = true := by decide +kernel
theorem r16_c3_2 : r16.cells 3 r16_p3 32 16 = true := by decide +kernel
theorem r16_c3_3 : r16.cells 3 r16_p3 48 16 = true := by decide +kernel
def r16_p2 : List ℤ × ℕ := ([1496, -641, -366, 0, 77, 0], 52)
theorem r16_d2 : r16.pre 2 r16_p2 = true := by decide +kernel
theorem r16_c2_0 : r16.cells 2 r16_p2 0 24 = true := by decide +kernel
def r16_p1 : List ℤ × ℕ := ([96, 3246, 0, 0, 0, 0], 31)
theorem r16_d1 : r16.pre 1 r16_p1 = true := by decide +kernel
theorem r16_c1_0 : r16.cells 1 r16_p1 0 24 = true := by decide +kernel
theorem r16_ok : r16.ok = true := ok_of r16_s r16_m (prices_cls 24 1 (by decide) r16_d1 ⟨trivial, r16_c1_0⟩ rfl (prices_cls 24 1 (by decide) r16_d2 ⟨trivial, r16_c2_0⟩ rfl (prices_cls 16 4 (by decide) r16_d3 ⟨⟨⟨⟨trivial, r16_c3_0⟩, r16_c3_1⟩, r16_c3_2⟩, r16_c3_3⟩ rfl (prices_cls 24 1 (by decide) r16_d4 ⟨trivial, r16_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 17 -/
theorem r17_s : r17.side = true := by decide +kernel
theorem r17_b0 : r17.blk 0 64 = (⟨425304734938049612184, 425304734938049625139, true⟩, ⟨30560293521589, 30560293522073, true⟩, ⟨79369134985448993, 79369134985449251, true⟩) := by decide +kernel
theorem r17_b1 : r17.blk 64 64 = (⟨181813889775560428, 181813889775560656, true⟩, ⟨0, 137, true⟩, ⟨24327, 24465, true⟩) := by decide +kernel
theorem r17_b2 : r17.blk 128 64 = (⟨1363599632823, 1363599632987, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r17_b3 : r17.blk 192 64 = (⟨24093908181897, 24093908182038, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r17_b4 : r17.blk 256 64 = (⟨411707761554571073, 411707761554571287, true⟩, ⟨75, 140, true⟩, ⟨10262272975, 10262273049, true⟩) := by decide +kernel
def r17_L : List I3 := [(⟨425304734938049612184, 425304734938049625139, true⟩, ⟨30560293521589, 30560293522073, true⟩, ⟨79369134985448993, 79369134985449251, true⟩), (⟨181813889775560428, 181813889775560656, true⟩, ⟨0, 137, true⟩, ⟨24327, 24465, true⟩), (⟨1363599632823, 1363599632987, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨24093908181897, 24093908182038, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨411707761554571073, 411707761554571287, true⟩, ⟨75, 140, true⟩, ⟨10262272975, 10262273049, true⟩)]
theorem r17_m : r17.main = true := main_blks 64 r17_L ⟨r17_b0, r17_b1, r17_b2, r17_b3, r17_b4, trivial⟩ rfl (by decide +kernel)
def r17_p4 : List ℤ × ℕ := ([802, 15188, 0, 15523, 0, 0], 319)
theorem r17_d4 : r17.pre 4 r17_p4 = true := by decide +kernel
theorem r17_c4_0 : r17.cells 4 r17_p4 0 24 = true := by decide +kernel
def r17_p3 : List ℤ × ℕ := ([7712, 216769, 0, 239309, 0, 0], 1)
theorem r17_d3 : r17.pre 3 r17_p3 = true := by decide +kernel
theorem r17_c3_0 : r17.cells 3 r17_p3 0 16 = true := by decide +kernel
theorem r17_c3_1 : r17.cells 3 r17_p3 16 16 = true := by decide +kernel
theorem r17_c3_2 : r17.cells 3 r17_p3 32 16 = true := by decide +kernel
theorem r17_c3_3 : r17.cells 3 r17_p3 48 16 = true := by decide +kernel
def r17_p2 : List ℤ × ℕ := ([1409, 0, -894, 0, 0, 0], 48)
theorem r17_d2 : r17.pre 2 r17_p2 = true := by decide +kernel
theorem r17_c2_0 : r17.cells 2 r17_p2 0 24 = true := by decide +kernel
def r17_p1 : List ℤ × ℕ := ([97, 3636, -878, 0, 0, 0], 1)
theorem r17_d1 : r17.pre 1 r17_p1 = true := by decide +kernel
theorem r17_c1_0 : r17.cells 1 r17_p1 0 24 = true := by decide +kernel
theorem r17_ok : r17.ok = true := ok_of r17_s r17_m (prices_cls 24 1 (by decide) r17_d1 ⟨trivial, r17_c1_0⟩ rfl (prices_cls 24 1 (by decide) r17_d2 ⟨trivial, r17_c2_0⟩ rfl (prices_cls 16 4 (by decide) r17_d3 ⟨⟨⟨⟨trivial, r17_c3_0⟩, r17_c3_1⟩, r17_c3_2⟩, r17_c3_3⟩ rfl (prices_cls 24 1 (by decide) r17_d4 ⟨trivial, r17_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
