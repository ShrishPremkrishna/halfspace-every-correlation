import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 10 -/
theorem r10_s : r10.side = true := by decide +kernel
theorem r10_b0 : r10.blk 0 64 = (⟨321270826245306939491, 321270826245306953584, true⟩, ⟨123164198226, 123164198763, true⟩, ⟨152861942524994215, 152861942524994573, true⟩) := by decide +kernel
theorem r10_b1 : r10.blk 64 64 = (⟨612243894721050, 612243894721234, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩) := by decide +kernel
theorem r10_b2 : r10.blk 128 64 = (⟨242315, 242481, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r10_b3 : r10.blk 192 64 = (⟨88680018, 88680165, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r10_b4 : r10.blk 256 64 = (⟨13061430442760308, 13061430442760421, true⟩, ⟨0, 64, true⟩, ⟨5248, 5315, true⟩) := by decide +kernel
def r10_L : List I3 := [(⟨321270826245306939491, 321270826245306953584, true⟩, ⟨123164198226, 123164198763, true⟩, ⟨152861942524994215, 152861942524994573, true⟩), (⟨612243894721050, 612243894721234, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩), (⟨242315, 242481, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨88680018, 88680165, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨13061430442760308, 13061430442760421, true⟩, ⟨0, 64, true⟩, ⟨5248, 5315, true⟩)]
theorem r10_m : r10.main = true := main_blks 64 r10_L ⟨r10_b0, r10_b1, r10_b2, r10_b3, r10_b4, trivial⟩ rfl (by decide +kernel)
def r10_p5 : List ℤ × ℕ := ([158, 3437, 0, 3511, 0, 0], 21)
theorem r10_d5 : r10.pre 5 r10_p5 = true := by decide +kernel
theorem r10_c5_0 : r10.cells 5 r10_p5 0 24 = true := by decide +kernel
def r10_p4 : List ℤ × ℕ := ([723, 18887, 0, 16488, 0, 0], 114)
theorem r10_d4 : r10.pre 4 r10_p4 = true := by decide +kernel
theorem r10_c4_0 : r10.cells 4 r10_p4 0 24 = true := by decide +kernel
def r10_p3 : List ℤ × ℕ := ([5023, 251652, 0, 240476, 0, 0], 209)
theorem r10_d3 : r10.pre 3 r10_p3 = true := by decide +kernel
theorem r10_c3_0 : r10.cells 3 r10_p3 0 16 = true := by decide +kernel
theorem r10_c3_1 : r10.cells 3 r10_p3 16 16 = true := by decide +kernel
theorem r10_c3_2 : r10.cells 3 r10_p3 32 16 = true := by decide +kernel
theorem r10_c3_3 : r10.cells 3 r10_p3 48 16 = true := by decide +kernel
def r10_p2 : List ℤ × ℕ := ([1004, 0, -419, 0, 1, 0], 198)
theorem r10_d2 : r10.pre 2 r10_p2 = true := by decide +kernel
theorem r10_c2_0 : r10.cells 2 r10_p2 0 24 = true := by decide +kernel
def r10_p1 : List ℤ × ℕ := ([109, 2822, -736, 0, 0, 0], 1)
theorem r10_d1 : r10.pre 1 r10_p1 = true := by decide +kernel
theorem r10_c1_0 : r10.cells 1 r10_p1 0 24 = true := by decide +kernel
theorem r10_ok : r10.ok = true := ok_of r10_s r10_m (prices_cls 24 1 (by decide) r10_d1 ⟨trivial, r10_c1_0⟩ rfl (prices_cls 24 1 (by decide) r10_d2 ⟨trivial, r10_c2_0⟩ rfl (prices_cls 16 4 (by decide) r10_d3 ⟨⟨⟨⟨trivial, r10_c3_0⟩, r10_c3_1⟩, r10_c3_2⟩, r10_c3_3⟩ rfl (prices_cls 24 1 (by decide) r10_d4 ⟨trivial, r10_c4_0⟩ rfl (prices_cls 24 1 (by decide) r10_d5 ⟨trivial, r10_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 11 -/
theorem r11_s : r11.side = true := by decide +kernel
theorem r11_b0 : r11.blk 0 64 = (⟨464740915853210203115, 464740915853210215457, true⟩, ⟨71334842223, 71334842507, true⟩, ⟨35739064078176190, 35739064078176378, true⟩) := by decide +kernel
theorem r11_b1 : r11.blk 64 64 = (⟨663718698893532157, 663718698893532446, true⟩, ⟨0, 137, true⟩, ⟨13818039, 13818187, true⟩) := by decide +kernel
theorem r11_b2 : r11.blk 128 64 = (⟨43048075328319, 43048075328486, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r11_b3 : r11.blk 192 64 = (⟨392802679724813, 392802679724953, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r11_b4 : r11.blk 256 64 = (⟨967245031086454240, 967245031086454544, true⟩, ⟨37127, 37192, true⟩, ⟨265682017257, 265682017334, true⟩) := by decide +kernel
def r11_L : List I3 := [(⟨464740915853210203115, 464740915853210215457, true⟩, ⟨71334842223, 71334842507, true⟩, ⟨35739064078176190, 35739064078176378, true⟩), (⟨663718698893532157, 663718698893532446, true⟩, ⟨0, 137, true⟩, ⟨13818039, 13818187, true⟩), (⟨43048075328319, 43048075328486, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨392802679724813, 392802679724953, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨967245031086454240, 967245031086454544, true⟩, ⟨37127, 37192, true⟩, ⟨265682017257, 265682017334, true⟩)]
theorem r11_m : r11.main = true := main_blks 64 r11_L ⟨r11_b0, r11_b1, r11_b2, r11_b3, r11_b4, trivial⟩ rfl (by decide +kernel)
def r11_p4 : List ℤ × ℕ := ([-912, 5683, 4072, 0, 977, 14974], 24)
theorem r11_d4 : r11.pre 4 r11_p4 = true := by decide +kernel
theorem r11_c4_0 : r11.cells 4 r11_p4 0 24 = true := by decide +kernel
def r11_p3 : List ℤ × ℕ := ([-2775, 0, 292965, 165825, 46236, 131054], 475)
theorem r11_d3 : r11.pre 3 r11_p3 = true := by decide +kernel
theorem r11_c3_0 : r11.cells 3 r11_p3 0 16 = true := by decide +kernel
theorem r11_c3_1 : r11.cells 3 r11_p3 16 16 = true := by decide +kernel
theorem r11_c3_2 : r11.cells 3 r11_p3 32 16 = true := by decide +kernel
theorem r11_c3_3 : r11.cells 3 r11_p3 48 16 = true := by decide +kernel
def r11_p2 : List ℤ × ℕ := ([1081, -709, 0, 0, 115, 0], 66)
theorem r11_d2 : r11.pre 2 r11_p2 = true := by decide +kernel
theorem r11_c2_0 : r11.cells 2 r11_p2 0 24 = true := by decide +kernel
def r11_p1 : List ℤ × ℕ := ([72, 2308, 0, 0, 0, 0], 1)
theorem r11_d1 : r11.pre 1 r11_p1 = true := by decide +kernel
theorem r11_c1_0 : r11.cells 1 r11_p1 0 24 = true := by decide +kernel
theorem r11_ok : r11.ok = true := ok_of r11_s r11_m (prices_cls 24 1 (by decide) r11_d1 ⟨trivial, r11_c1_0⟩ rfl (prices_cls 24 1 (by decide) r11_d2 ⟨trivial, r11_c2_0⟩ rfl (prices_cls 16 4 (by decide) r11_d3 ⟨⟨⟨⟨trivial, r11_c3_0⟩, r11_c3_1⟩, r11_c3_2⟩, r11_c3_3⟩ rfl (prices_cls 24 1 (by decide) r11_d4 ⟨trivial, r11_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
