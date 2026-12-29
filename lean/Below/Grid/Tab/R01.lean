import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 2 -/
theorem r2_s : r2.side = true := by decide +kernel
theorem r2_b0 : r2.blk 0 64 = (⟨316143590039037938283, 316143590039037971162, true⟩, ⟨570536, 571362, true⟩, ⟨834670418551324131, 834670418551325538, true⟩) := by decide +kernel
theorem r2_b1 : r2.blk 64 64 = (⟨24092056543933, 24092056544114, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩) := by decide +kernel
theorem r2_b2 : r2.blk 128 64 = (⟨0, 128, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r2_b3 : r2.blk 192 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r2_b4 : r2.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r2_b5 : r2.blk 320 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r2_b6 : r2.blk 384 64 = (⟨0, 78, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r2_b7 : r2.blk 448 64 = (⟨40788930908, 40788930986, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r2_L : List I3 := [(⟨316143590039037938283, 316143590039037971162, true⟩, ⟨570536, 571362, true⟩, ⟨834670418551324131, 834670418551325538, true⟩), (⟨24092056543933, 24092056544114, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩), (⟨0, 128, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 78, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨40788930908, 40788930986, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r2_m : r2.main = true := main_blks 64 r2_L ⟨r2_b0, r2_b1, r2_b2, r2_b3, r2_b4, r2_b5, r2_b6, r2_b7, trivial⟩ rfl (by decide +kernel)
def r2_p5 : List ℤ × ℕ := ([89, 3874, 0, 3055, 0, 0], 59)
theorem r2_d5 : r2.pre 5 r2_p5 = true := by decide +kernel
theorem r2_c5_0 : r2.cells 5 r2_p5 0 24 = true := by decide +kernel
def r2_p4 : List ℤ × ℕ := ([444, 22104, 0, 15726, 0, 0], 157)
theorem r2_d4 : r2.pre 4 r2_p4 = true := by decide +kernel
theorem r2_c4_0 : r2.cells 4 r2_p4 0 24 = true := by decide +kernel
def r2_p3 : List ℤ × ℕ := ([2769, 365803, 0, 296084, 0, 0], 80)
theorem r2_d3 : r2.pre 3 r2_p3 = true := by decide +kernel
theorem r2_c3_0 : r2.cells 3 r2_p3 0 16 = true := by decide +kernel
theorem r2_c3_1 : r2.cells 3 r2_p3 16 16 = true := by decide +kernel
theorem r2_c3_2 : r2.cells 3 r2_p3 32 16 = true := by decide +kernel
theorem r2_c3_3 : r2.cells 3 r2_p3 48 16 = true := by decide +kernel
def r2_p2 : List ℤ × ℕ := ([731, 0, -240, 0, 0, 0], 29)
theorem r2_d2 : r2.pre 2 r2_p2 = true := by decide +kernel
theorem r2_c2_0 : r2.cells 2 r2_p2 0 24 = true := by decide +kernel
def r2_p1 : List ℤ × ℕ := ([115, 1981, -342, 0, 0, 0], 1)
theorem r2_d1 : r2.pre 1 r2_p1 = true := by decide +kernel
theorem r2_c1_0 : r2.cells 1 r2_p1 0 24 = true := by decide +kernel
theorem r2_ok : r2.ok = true := ok_of r2_s r2_m (prices_cls 24 1 (by decide) r2_d1 ⟨trivial, r2_c1_0⟩ rfl (prices_cls 24 1 (by decide) r2_d2 ⟨trivial, r2_c2_0⟩ rfl (prices_cls 16 4 (by decide) r2_d3 ⟨⟨⟨⟨trivial, r2_c3_0⟩, r2_c3_1⟩, r2_c3_2⟩, r2_c3_3⟩ rfl (prices_cls 24 1 (by decide) r2_d4 ⟨trivial, r2_c4_0⟩ rfl (prices_cls 24 1 (by decide) r2_d5 ⟨trivial, r2_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 3 -/
theorem r3_s : r3.side = true := by decide +kernel
theorem r3_b0 : r3.blk 0 64 = (⟨408771171243159895007, 408771171243159919615, true⟩, ⟨1030, 1339, true⟩, ⟨119906576959395478, 119906576959395912, true⟩) := by decide +kernel
theorem r3_b1 : r3.blk 64 64 = (⟨45867668451533109, 45867668451533326, true⟩, ⟨0, 303, true⟩, ⟨39, 207, true⟩) := by decide +kernel
theorem r3_b2 : r3.blk 128 64 = (⟨161162212, 161162388, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r3_b3 : r3.blk 192 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r3_b4 : r3.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r3_b5 : r3.blk 320 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r3_b6 : r3.blk 384 64 = (⟨10380202, 10380320, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r3_b7 : r3.blk 448 64 = (⟨381480536064134, 381480536064218, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r3_L : List I3 := [(⟨408771171243159895007, 408771171243159919615, true⟩, ⟨1030, 1339, true⟩, ⟨119906576959395478, 119906576959395912, true⟩), (⟨45867668451533109, 45867668451533326, true⟩, ⟨0, 303, true⟩, ⟨39, 207, true⟩), (⟨161162212, 161162388, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨10380202, 10380320, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨381480536064134, 381480536064218, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r3_m : r3.main = true := main_blks 64 r3_L ⟨r3_b0, r3_b1, r3_b2, r3_b3, r3_b4, r3_b5, r3_b6, r3_b7, trivial⟩ rfl (by decide +kernel)
def r3_p5 : List ℤ × ℕ := ([-19, 1009, 257, 0, 0, 3193], 137)
theorem r3_d5 : r3.pre 5 r3_p5 = true := by decide +kernel
theorem r3_c5_0 : r3.cells 5 r3_p5 0 24 = true := by decide +kernel
def r3_p4 : List ℤ × ℕ := ([40, 5223, 686, 0, 0, 17076], 1)
theorem r3_d4 : r3.pre 4 r3_p4 = true := by decide +kernel
theorem r3_c4_0 : r3.cells 4 r3_p4 0 24 = true := by decide +kernel
def r3_p3 : List ℤ × ℕ := ([-3253, 84415, 0, 6824, 0, 390306], 152)
theorem r3_d3 : r3.pre 3 r3_p3 = true := by decide +kernel
theorem r3_c3_0 : r3.cells 3 r3_p3 0 16 = true := by decide +kernel
theorem r3_c3_1 : r3.cells 3 r3_p3 16 16 = true := by decide +kernel
theorem r3_c3_2 : r3.cells 3 r3_p3 32 16 = true := by decide +kernel
theorem r3_c3_3 : r3.cells 3 r3_p3 48 16 = true := by decide +kernel
def r3_p2 : List ℤ × ℕ := ([514, 0, 0, 0, 0, 0], 1)
theorem r3_d2 : r3.pre 2 r3_p2 = true := by decide +kernel
theorem r3_c2_0 : r3.cells 2 r3_p2 0 24 = true := by decide +kernel
def r3_p1 : List ℤ × ℕ := ([70, 1399, 0, 0, 0, 0], 95)
theorem r3_d1 : r3.pre 1 r3_p1 = true := by decide +kernel
theorem r3_c1_0 : r3.cells 1 r3_p1 0 24 = true := by decide +kernel
theorem r3_ok : r3.ok = true := ok_of r3_s r3_m (prices_cls 24 1 (by decide) r3_d1 ⟨trivial, r3_c1_0⟩ rfl (prices_cls 24 1 (by decide) r3_d2 ⟨trivial, r3_c2_0⟩ rfl (prices_cls 16 4 (by decide) r3_d3 ⟨⟨⟨⟨trivial, r3_c3_0⟩, r3_c3_1⟩, r3_c3_2⟩, r3_c3_3⟩ rfl (prices_cls 24 1 (by decide) r3_d4 ⟨trivial, r3_c4_0⟩ rfl (prices_cls 24 1 (by decide) r3_d5 ⟨trivial, r3_c5_0⟩ rfl (prices_nil))))))

end Every.Band.Grid.K
