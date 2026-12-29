import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 18 -/
theorem r18_s : r18.side = true := by decide +kernel
theorem r18_b0 : r18.blk 0 64 = (⟨645403377550926870447, 645403377550926883107, true⟩, ⟨66135696115797, 66135696116006, true⟩, ⟨56416567018909315, 56416567018909417, true⟩) := by decide +kernel
theorem r18_b1 : r18.blk 64 64 = (⟨14644536799519607961, 14644536799519609048, true⟩, ⟨7319020, 7319208, true⟩, ⟨24058326209360, 24058326209579, true⟩) := by decide +kernel
theorem r18_b2 : r18.blk 128 64 = (⟨117140941531592110, 117140941531592294, true⟩, ⟨0, 64, true⟩, ⟨0, 68, true⟩) := by decide +kernel
theorem r18_b3 : r18.blk 192 64 = (⟨262350476185212231, 262350476185212413, true⟩, ⟨0, 64, true⟩, ⟨8398, 8477, true⟩) := by decide +kernel
theorem r18_b4 : r18.blk 256 64 = (⟨9042766331471826601, 9042766331471827636, true⟩, ⟨51729161613, 51729161682, true⟩, ⟨561316747153565, 561316747153669, true⟩) := by decide +kernel
def r18_L : List I3 := [(⟨645403377550926870447, 645403377550926883107, true⟩, ⟨66135696115797, 66135696116006, true⟩, ⟨56416567018909315, 56416567018909417, true⟩), (⟨14644536799519607961, 14644536799519609048, true⟩, ⟨7319020, 7319208, true⟩, ⟨24058326209360, 24058326209579, true⟩), (⟨117140941531592110, 117140941531592294, true⟩, ⟨0, 64, true⟩, ⟨0, 68, true⟩), (⟨262350476185212231, 262350476185212413, true⟩, ⟨0, 64, true⟩, ⟨8398, 8477, true⟩), (⟨9042766331471826601, 9042766331471827636, true⟩, ⟨51729161613, 51729161682, true⟩, ⟨561316747153565, 561316747153669, true⟩)]
theorem r18_m : r18.main = true := main_blks 64 r18_L ⟨r18_b0, r18_b1, r18_b2, r18_b3, r18_b4, trivial⟩ rfl (by decide +kernel)
def r18_p4 : List ℤ × ℕ := ([-361, 1335, 21552, 4606, 4898, 7175], 6565)
theorem r18_d4 : r18.pre 4 r18_p4 = true := by decide +kernel
theorem r18_c4_0 : r18.cells 4 r18_p4 0 24 = true := by decide +kernel
def r18_p3 : List ℤ × ℕ := ([-8047, 0, 343424, 161559, 72052, 156316], 30)
theorem r18_d3 : r18.pre 3 r18_p3 = true := by decide +kernel
theorem r18_c3_0 : r18.cells 3 r18_p3 0 16 = true := by decide +kernel
theorem r18_c3_1 : r18.cells 3 r18_p3 16 16 = true := by decide +kernel
theorem r18_c3_2 : r18.cells 3 r18_p3 32 16 = true := by decide +kernel
theorem r18_c3_3 : r18.cells 3 r18_p3 48 16 = true := by decide +kernel
def r18_p2 : List ℤ × ℕ := ([1632, 0, 0, 0, 0, 0], 1)
theorem r18_d2 : r18.pre 2 r18_p2 = true := by decide +kernel
theorem r18_c2_0 : r18.cells 2 r18_p2 0 24 = true := by decide +kernel
def r18_p1 : List ℤ × ℕ := ([58, 3571, 0, 0, 0, 0], 1)
theorem r18_d1 : r18.pre 1 r18_p1 = true := by decide +kernel
theorem r18_c1_0 : r18.cells 1 r18_p1 0 24 = true := by decide +kernel
theorem r18_ok : r18.ok = true := ok_of r18_s r18_m (prices_cls 24 1 (by decide) r18_d1 ⟨trivial, r18_c1_0⟩ rfl (prices_cls 24 1 (by decide) r18_d2 ⟨trivial, r18_c2_0⟩ rfl (prices_cls 16 4 (by decide) r18_d3 ⟨⟨⟨⟨trivial, r18_c3_0⟩, r18_c3_1⟩, r18_c3_2⟩, r18_c3_3⟩ rfl (prices_cls 24 1 (by decide) r18_d4 ⟨trivial, r18_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 19 -/
theorem r19_s : r19.side = true := by decide +kernel
theorem r19_b0 : r19.blk 0 64 = (⟨570986778928715979896, 570986778928715992503, true⟩, ⟨100138430293541, 100138430293858, true⟩, ⟨62158602321362750, 62158602321362902, true⟩) := by decide +kernel
theorem r19_b1 : r19.blk 64 64 = (⟨5866674394400928777, 5866674394400929488, true⟩, ⟨1553, 1707, true⟩, ⟨319987531684, 319987531877, true⟩) := by decide +kernel
theorem r19_b2 : r19.blk 128 64 = (⟨15499838134816711, 15499838134816870, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r19_b3 : r19.blk 192 64 = (⟨48471283860652670, 48471283860652818, true⟩, ⟨0, 64, true⟩, ⟨0, 65, true⟩) := by decide +kernel
theorem r19_b4 : r19.blk 256 64 = (⟨4844261423087880608, 4844261423087881336, true⟩, ⟨1354081682, 1354081751, true⟩, ⟨75441690443712, 75441690443809, true⟩) := by decide +kernel
def r19_L : List I3 := [(⟨570986778928715979896, 570986778928715992503, true⟩, ⟨100138430293541, 100138430293858, true⟩, ⟨62158602321362750, 62158602321362902, true⟩), (⟨5866674394400928777, 5866674394400929488, true⟩, ⟨1553, 1707, true⟩, ⟨319987531684, 319987531877, true⟩), (⟨15499838134816711, 15499838134816870, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨48471283860652670, 48471283860652818, true⟩, ⟨0, 64, true⟩, ⟨0, 65, true⟩), (⟨4844261423087880608, 4844261423087881336, true⟩, ⟨1354081682, 1354081751, true⟩, ⟨75441690443712, 75441690443809, true⟩)]
theorem r19_m : r19.main = true := main_blks 64 r19_L ⟨r19_b0, r19_b1, r19_b2, r19_b3, r19_b4, trivial⟩ rfl (by decide +kernel)
def r19_p4 : List ℤ × ℕ := ([0, 101, 24108, 7657, 4399, 4353], 42)
theorem r19_d4 : r19.pre 4 r19_p4 = true := by decide +kernel
theorem r19_c4_0 : r19.cells 4 r19_p4 0 24 = true := by decide +kernel
def r19_p3 : List ℤ × ℕ := ([-7347, 0, 281266, 145493, 49065, 137868], 50)
theorem r19_d3 : r19.pre 3 r19_p3 = true := by decide +kernel
theorem r19_c3_0 : r19.cells 3 r19_p3 0 16 = true := by decide +kernel
theorem r19_c3_1 : r19.cells 3 r19_p3 16 16 = true := by decide +kernel
theorem r19_c3_2 : r19.cells 3 r19_p3 32 16 = true := by decide +kernel
theorem r19_c3_3 : r19.cells 3 r19_p3 48 16 = true := by decide +kernel
def r19_p2 : List ℤ × ℕ := ([1553, 0, -639, 0, 0, 0], 1)
theorem r19_d2 : r19.pre 2 r19_p2 = true := by decide +kernel
theorem r19_c2_0 : r19.cells 2 r19_p2 0 24 = true := by decide +kernel
def r19_p1 : List ℤ × ℕ := ([72, 3570, 0, 0, 0, 0], 36)
theorem r19_d1 : r19.pre 1 r19_p1 = true := by decide +kernel
theorem r19_c1_0 : r19.cells 1 r19_p1 0 24 = true := by decide +kernel
theorem r19_ok : r19.ok = true := ok_of r19_s r19_m (prices_cls 24 1 (by decide) r19_d1 ⟨trivial, r19_c1_0⟩ rfl (prices_cls 24 1 (by decide) r19_d2 ⟨trivial, r19_c2_0⟩ rfl (prices_cls 16 4 (by decide) r19_d3 ⟨⟨⟨⟨trivial, r19_c3_0⟩, r19_c3_1⟩, r19_c3_2⟩, r19_c3_3⟩ rfl (prices_cls 24 1 (by decide) r19_d4 ⟨trivial, r19_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
