import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 24 -/
theorem r24_s : r24.side = true := by decide +kernel
theorem r24_b0 : r24.blk 0 64 = (⟨662644590491830371886, 662644590491830384209, true⟩, ⟨629766342457880, 629766342458107, true⟩, ⟨51425868876865505, 51425868876865596, true⟩) := by decide +kernel
theorem r24_b1 : r24.blk 64 64 = (⟨24102168449633639256, 24102168449633640766, true⟩, ⟨288120083, 288120290, true⟩, ⟨163837773436950, 163837773437169, true⟩) := by decide +kernel
theorem r24_b2 : r24.blk 128 64 = (⟨483792436644349090, 483792436644349316, true⟩, ⟨0, 64, true⟩, ⟨7181, 7296, true⟩) := by decide +kernel
theorem r24_b3 : r24.blk 192 64 = (⟨871547408569950450, 871547408569950699, true⟩, ⟨0, 64, true⟩, ⟨2661714, 2661825, true⟩) := by decide +kernel
theorem r24_b4 : r24.blk 256 64 = (⟨14446060530697435094, 14446060530697436431, true⟩, ⟨687067857866, 687067857938, true⟩, ⟨2389018579713843, 2389018579713941, true⟩) := by decide +kernel
def r24_L : List I3 := [(⟨662644590491830371886, 662644590491830384209, true⟩, ⟨629766342457880, 629766342458107, true⟩, ⟨51425868876865505, 51425868876865596, true⟩), (⟨24102168449633639256, 24102168449633640766, true⟩, ⟨288120083, 288120290, true⟩, ⟨163837773436950, 163837773437169, true⟩), (⟨483792436644349090, 483792436644349316, true⟩, ⟨0, 64, true⟩, ⟨7181, 7296, true⟩), (⟨871547408569950450, 871547408569950699, true⟩, ⟨0, 64, true⟩, ⟨2661714, 2661825, true⟩), (⟨14446060530697435094, 14446060530697436431, true⟩, ⟨687067857866, 687067857938, true⟩, ⟨2389018579713843, 2389018579713941, true⟩)]
theorem r24_m : r24.main = true := main_blks 64 r24_L ⟨r24_b0, r24_b1, r24_b2, r24_b3, r24_b4, trivial⟩ rfl (by decide +kernel)
def r24_p4 : List ℤ × ℕ := ([0, 0, 26134, 7977, 5787, 3425], 2766)
theorem r24_d4 : r24.pre 4 r24_p4 = true := by decide +kernel
theorem r24_c4_0 : r24.cells 4 r24_p4 0 24 = true := by decide +kernel
def r24_p3 : List ℤ × ℕ := ([-10306, 0, 271910, 143800, 56529, 107423], 334)
theorem r24_d3 : r24.pre 3 r24_p3 = true := by decide +kernel
theorem r24_c3_0 : r24.cells 3 r24_p3 0 16 = true := by decide +kernel
theorem r24_c3_1 : r24.cells 3 r24_p3 16 16 = true := by decide +kernel
theorem r24_c3_2 : r24.cells 3 r24_p3 32 16 = true := by decide +kernel
theorem r24_c3_3 : r24.cells 3 r24_p3 48 16 = true := by decide +kernel
def r24_p2 : List ℤ × ℕ := ([2083, -609, -720, 0, 0, 0], 1)
theorem r24_d2 : r24.pre 2 r24_p2 = true := by decide +kernel
theorem r24_c2_0 : r24.cells 2 r24_p2 0 24 = true := by decide +kernel
def r24_p1 : List ℤ × ℕ := ([43, 3835, 0, 0, 0, 0], 28)
theorem r24_d1 : r24.pre 1 r24_p1 = true := by decide +kernel
theorem r24_c1_0 : r24.cells 1 r24_p1 0 24 = true := by decide +kernel
theorem r24_ok : r24.ok = true := ok_of r24_s r24_m (prices_cls 24 1 (by decide) r24_d1 ⟨trivial, r24_c1_0⟩ rfl (prices_cls 24 1 (by decide) r24_d2 ⟨trivial, r24_c2_0⟩ rfl (prices_cls 16 4 (by decide) r24_d3 ⟨⟨⟨⟨trivial, r24_c3_0⟩, r24_c3_1⟩, r24_c3_2⟩, r24_c3_3⟩ rfl (prices_cls 24 1 (by decide) r24_d4 ⟨trivial, r24_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 25 -/
theorem r25_s : r25.side = true := by decide +kernel
theorem r25_b0 : r25.blk 0 64 = (⟨888996325249069098211, 888996325249069114939, true⟩, ⟨8786080860158143, 8786080860158307, true⟩, ⟨204782919606237551, 204782919606237596, true⟩) := by decide +kernel
theorem r25_b1 : r25.blk 64 64 = (⟨113953871703490077438, 113953871703490082593, true⟩, ⟨293402804896711, 293402804897290, true⟩, ⟨215281687642073781, 215281687642074113, true⟩) := by decide +kernel
theorem r25_b2 : r25.blk 128 64 = (⟨4152212813691453776, 4152212813691454351, true⟩, ⟨0, 124, true⟩, ⟨4196295299, 4196295501, true⟩) := by decide +kernel
theorem r25_b3 : r25.blk 192 64 = (⟨141231254001198737, 141231254001198927, true⟩, ⟨0, 64, true⟩, ⟨0, 71, true⟩) := by decide +kernel
theorem r25_b4 : r25.blk 256 64 = (⟨27383830360762327, 27383830360762491, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r25_b5 : r25.blk 320 64 = (⟨80289168057163582, 80289168057163739, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r25_b6 : r25.blk 384 64 = (⟨1326369835061875050, 1326369835061875363, true⟩, ⟨0, 64, true⟩, ⟨95840760, 95840862, true⟩) := by decide +kernel
theorem r25_b7 : r25.blk 448 64 = (⟨10372342228247349770, 10372342228247350995, true⟩, ⟨21228284209, 21228284277, true⟩, ⟨423333079189310, 423333079189398, true⟩) := by decide +kernel
def r25_L : List I3 := [(⟨888996325249069098211, 888996325249069114939, true⟩, ⟨8786080860158143, 8786080860158307, true⟩, ⟨204782919606237551, 204782919606237596, true⟩), (⟨113953871703490077438, 113953871703490082593, true⟩, ⟨293402804896711, 293402804897290, true⟩, ⟨215281687642073781, 215281687642074113, true⟩), (⟨4152212813691453776, 4152212813691454351, true⟩, ⟨0, 124, true⟩, ⟨4196295299, 4196295501, true⟩), (⟨141231254001198737, 141231254001198927, true⟩, ⟨0, 64, true⟩, ⟨0, 71, true⟩), (⟨27383830360762327, 27383830360762491, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨80289168057163582, 80289168057163739, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨1326369835061875050, 1326369835061875363, true⟩, ⟨0, 64, true⟩, ⟨95840760, 95840862, true⟩), (⟨10372342228247349770, 10372342228247350995, true⟩, ⟨21228284209, 21228284277, true⟩, ⟨423333079189310, 423333079189398, true⟩)]
theorem r25_m : r25.main = true := main_blks 64 r25_L ⟨r25_b0, r25_b1, r25_b2, r25_b3, r25_b4, r25_b5, r25_b6, r25_b7, trivial⟩ rfl (by decide +kernel)
def r25_p4 : List ℤ × ℕ := ([1972, 18121, 0, 25265, 0, 0], 336)
theorem r25_d4 : r25.pre 4 r25_p4 = true := by decide +kernel
theorem r25_c4_0 : r25.cells 4 r25_p4 0 24 = true := by decide +kernel
def r25_p3 : List ℤ × ℕ := ([16255, 196041, 0, 284400, 0, 0], 1)
theorem r25_d3 : r25.pre 3 r25_p3 = true := by decide +kernel
theorem r25_c3_0 : r25.cells 3 r25_p3 0 16 = true := by decide +kernel
theorem r25_c3_1 : r25.cells 3 r25_p3 16 16 = true := by decide +kernel
theorem r25_c3_2 : r25.cells 3 r25_p3 32 16 = true := by decide +kernel
theorem r25_c3_3 : r25.cells 3 r25_p3 48 16 = true := by decide +kernel
def r25_p2 : List ℤ × ℕ := ([3016, 0, -2165, 0, 0, 0], 28)
theorem r25_d2 : r25.pre 2 r25_p2 = true := by decide +kernel
theorem r25_c2_0 : r25.cells 2 r25_p2 0 24 = true := by decide +kernel
def r25_p1 : List ℤ × ℕ := ([111, 4930, 0, 0, 0, 0], 1)
theorem r25_d1 : r25.pre 1 r25_p1 = true := by decide +kernel
theorem r25_c1_0 : r25.cells 1 r25_p1 0 24 = true := by decide +kernel
theorem r25_ok : r25.ok = true := ok_of r25_s r25_m (prices_cls 24 1 (by decide) r25_d1 ⟨trivial, r25_c1_0⟩ rfl (prices_cls 24 1 (by decide) r25_d2 ⟨trivial, r25_c2_0⟩ rfl (prices_cls 16 4 (by decide) r25_d3 ⟨⟨⟨⟨trivial, r25_c3_0⟩, r25_c3_1⟩, r25_c3_2⟩, r25_c3_3⟩ rfl (prices_cls 24 1 (by decide) r25_d4 ⟨trivial, r25_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
