import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 4 -/
theorem r4_s : r4.side = true := by decide +kernel
theorem r4_b0 : r4.blk 0 64 = (⟨452758857813162760032, 452758857813162796856, true⟩, ⟨38974, 39253, true⟩, ⟨75616888801246837, 75616888801247229, true⟩) := by decide +kernel
theorem r4_b1 : r4.blk 64 64 = (⟨251019378003851218, 251019378003851625, true⟩, ⟨0, 303, true⟩, ⟨244934, 245126, true⟩) := by decide +kernel
theorem r4_b2 : r4.blk 128 64 = (⟨40257209450, 40257209625, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r4_b3 : r4.blk 192 64 = (⟨1134, 1278, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r4_b4 : r4.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r4_b5 : r4.blk 320 64 = (⟨210, 340, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r4_b6 : r4.blk 384 64 = (⟨3697083199, 3697083321, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r4_b7 : r4.blk 448 64 = (⟨3154970020285035, 3154970020285124, true⟩, ⟨0, 64, true⟩, ⟨0, 65, true⟩) := by decide +kernel
def r4_L : List I3 := [(⟨452758857813162760032, 452758857813162796856, true⟩, ⟨38974, 39253, true⟩, ⟨75616888801246837, 75616888801247229, true⟩), (⟨251019378003851218, 251019378003851625, true⟩, ⟨0, 303, true⟩, ⟨244934, 245126, true⟩), (⟨40257209450, 40257209625, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨1134, 1278, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨210, 340, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨3697083199, 3697083321, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨3154970020285035, 3154970020285124, true⟩, ⟨0, 64, true⟩, ⟨0, 65, true⟩)]
theorem r4_m : r4.main = true := main_blks 64 r4_L ⟨r4_b0, r4_b1, r4_b2, r4_b3, r4_b4, r4_b5, r4_b6, r4_b7, trivial⟩ rfl (by decide +kernel)
def r4_p5 : List ℤ × ℕ := ([-45, 1189, 68, 0, 0, 3301], 1)
theorem r4_d5 : r4.pre 5 r4_p5 = true := by decide +kernel
theorem r4_c5_0 : r4.cells 5 r4_p5 0 24 = true := by decide +kernel
def r4_p4 : List ℤ × ℕ := ([-29, 5296, 982, 0, 0, 17543], 181)
theorem r4_d4 : r4.pre 4 r4_p4 = true := by decide +kernel
theorem r4_c4_0 : r4.cells 4 r4_p4 0 24 = true := by decide +kernel
def r4_p3 : List ℤ × ℕ := ([-5054, 90659, 0, 6912, 0, 393542], 542)
theorem r4_d3 : r4.pre 3 r4_p3 = true := by decide +kernel
theorem r4_c3_0 : r4.cells 3 r4_p3 0 16 = true := by decide +kernel
theorem r4_c3_1 : r4.cells 3 r4_p3 16 16 = true := by decide +kernel
theorem r4_c3_2 : r4.cells 3 r4_p3 32 16 = true := by decide +kernel
theorem r4_c3_3 : r4.cells 3 r4_p3 48 16 = true := by decide +kernel
def r4_p2 : List ℤ × ℕ := ([569, 0, 0, 0, 0, 0], 19)
theorem r4_d2 : r4.pre 2 r4_p2 = true := by decide +kernel
theorem r4_c2_0 : r4.cells 2 r4_p2 0 24 = true := by decide +kernel
def r4_p1 : List ℤ × ℕ := ([72, 1518, 0, 0, 0, 0], 1)
theorem r4_d1 : r4.pre 1 r4_p1 = true := by decide +kernel
theorem r4_c1_0 : r4.cells 1 r4_p1 0 24 = true := by decide +kernel
theorem r4_ok : r4.ok = true := ok_of r4_s r4_m (prices_cls 24 1 (by decide) r4_d1 ⟨trivial, r4_c1_0⟩ rfl (prices_cls 24 1 (by decide) r4_d2 ⟨trivial, r4_c2_0⟩ rfl (prices_cls 16 4 (by decide) r4_d3 ⟨⟨⟨⟨trivial, r4_c3_0⟩, r4_c3_1⟩, r4_c3_2⟩, r4_c3_3⟩ rfl (prices_cls 24 1 (by decide) r4_d4 ⟨trivial, r4_c4_0⟩ rfl (prices_cls 24 1 (by decide) r4_d5 ⟨trivial, r4_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 5 -/
theorem r5_s : r5.side = true := by decide +kernel
theorem r5_b0 : r5.blk 0 64 = (⟨379077869158873212045, 379077869158873239599, true⟩, ⟨137871500, 137872240, true⟩, ⟨437805964051229857, 437805964051230625, true⟩) := by decide +kernel
theorem r5_b1 : r5.blk 64 64 = (⟨5921762436469693, 5921762436469888, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩) := by decide +kernel
theorem r5_b2 : r5.blk 128 64 = (⟨188007, 188156, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r5_b3 : r5.blk 192 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r5_b4 : r5.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r5_b5 : r5.blk 320 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r5_b6 : r5.blk 384 64 = (⟨7845, 7939, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r5_b7 : r5.blk 448 64 = (⟨31006579164055, 31006579164139, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r5_L : List I3 := [(⟨379077869158873212045, 379077869158873239599, true⟩, ⟨137871500, 137872240, true⟩, ⟨437805964051229857, 437805964051230625, true⟩), (⟨5921762436469693, 5921762436469888, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩), (⟨188007, 188156, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨7845, 7939, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨31006579164055, 31006579164139, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r5_m : r5.main = true := main_blks 64 r5_L ⟨r5_b0, r5_b1, r5_b2, r5_b3, r5_b4, r5_b5, r5_b6, r5_b7, trivial⟩ rfl (by decide +kernel)
def r5_p5 : List ℤ × ℕ := ([106, 3613, 0, 3106, 0, 0], 1)
theorem r5_d5 : r5.pre 5 r5_p5 = true := by decide +kernel
theorem r5_c5_0 : r5.cells 5 r5_p5 0 24 = true := by decide +kernel
def r5_p4 : List ℤ × ℕ := ([512, 20382, 0, 15520, 0, 0], 280)
theorem r5_d4 : r5.pre 4 r5_p4 = true := by decide +kernel
theorem r5_c4_0 : r5.cells 4 r5_p4 0 24 = true := by decide +kernel
def r5_p3 : List ℤ × ℕ := ([3448, 317183, 0, 271105, 0, 0], 284)
theorem r5_d3 : r5.pre 3 r5_p3 = true := by decide +kernel
theorem r5_c3_0 : r5.cells 3 r5_p3 0 16 = true := by decide +kernel
theorem r5_c3_1 : r5.cells 3 r5_p3 16 16 = true := by decide +kernel
theorem r5_c3_2 : r5.cells 3 r5_p3 32 16 = true := by decide +kernel
theorem r5_c3_3 : r5.cells 3 r5_p3 48 16 = true := by decide +kernel
def r5_p2 : List ℤ × ℕ := ([799, 0, -285, 0, 0, 0], 19)
theorem r5_d2 : r5.pre 2 r5_p2 = true := by decide +kernel
theorem r5_c2_0 : r5.cells 2 r5_p2 0 24 = true := by decide +kernel
def r5_p1 : List ℤ × ℕ := ([115, 2220, -397, 0, 0, 0], 45)
theorem r5_d1 : r5.pre 1 r5_p1 = true := by decide +kernel
theorem r5_c1_0 : r5.cells 1 r5_p1 0 24 = true := by decide +kernel
theorem r5_ok : r5.ok = true := ok_of r5_s r5_m (prices_cls 24 1 (by decide) r5_d1 ⟨trivial, r5_c1_0⟩ rfl (prices_cls 24 1 (by decide) r5_d2 ⟨trivial, r5_c2_0⟩ rfl (prices_cls 16 4 (by decide) r5_d3 ⟨⟨⟨⟨trivial, r5_c3_0⟩, r5_c3_1⟩, r5_c3_2⟩, r5_c3_3⟩ rfl (prices_cls 24 1 (by decide) r5_d4 ⟨trivial, r5_c4_0⟩ rfl (prices_cls 24 1 (by decide) r5_d5 ⟨trivial, r5_c5_0⟩ rfl (prices_nil))))))

end Every.Band.Grid.K
