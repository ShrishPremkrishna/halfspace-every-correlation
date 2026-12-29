import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 0 -/
theorem r0_s : r0.side = true := by decide +kernel
theorem r0_b0 : r0.blk 0 64 = (⟨364833090699434807976, 364833090699434834590, true⟩, ⟨0, 317, true⟩, ⟨108186583085094507, 108186583085094995, true⟩) := by decide +kernel
theorem r0_b1 : r0.blk 64 64 = (⟨4300103259660772, 4300103259660964, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩) := by decide +kernel
theorem r0_b2 : r0.blk 128 64 = (⟨64901, 65048, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r0_b3 : r0.blk 192 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r0_b4 : r0.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r0_b5 : r0.blk 320 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r0_b6 : r0.blk 384 64 = (⟨2525, 2614, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r0_b7 : r0.blk 448 64 = (⟨21000296006204, 21000296006288, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r0_L : List I3 := [(⟨364833090699434807976, 364833090699434834590, true⟩, ⟨0, 317, true⟩, ⟨108186583085094507, 108186583085094995, true⟩), (⟨4300103259660772, 4300103259660964, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩), (⟨64901, 65048, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨2525, 2614, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨21000296006204, 21000296006288, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r0_m : r0.main = true := main_blks 64 r0_L ⟨r0_b0, r0_b1, r0_b2, r0_b3, r0_b4, r0_b5, r0_b6, r0_b7, trivial⟩ rfl (by decide +kernel)
def r0_p5 : List ℤ × ℕ := ([-3, 989, 204, 0, 0, 3095], 1)
theorem r0_d5 : r0.pre 5 r0_p5 = true := by decide +kernel
theorem r0_c5_0 : r0.cells 5 r0_p5 0 24 = true := by decide +kernel
def r0_p4 : List ℤ × ℕ := ([75, 4977, 1075, 0, 0, 16763], 141)
theorem r0_d4 : r0.pre 4 r0_p4 = true := by decide +kernel
theorem r0_c4_0 : r0.cells 4 r0_p4 0 24 = true := by decide +kernel
def r0_p3 : List ℤ × ℕ := ([-2458, 95371, 14446, 0, 0, 500532], 164)
theorem r0_d3 : r0.pre 3 r0_p3 = true := by decide +kernel
theorem r0_c3_0 : r0.cells 3 r0_p3 0 16 = true := by decide +kernel
theorem r0_c3_1 : r0.cells 3 r0_p3 16 16 = true := by decide +kernel
theorem r0_c3_2 : r0.cells 3 r0_p3 32 16 = true := by decide +kernel
theorem r0_c3_3 : r0.cells 3 r0_p3 48 16 = true := by decide +kernel
def r0_p2 : List ℤ × ℕ := ([473, -8, 0, 0, 0, 0], 1)
theorem r0_d2 : r0.pre 2 r0_p2 = true := by decide +kernel
theorem r0_c2_0 : r0.cells 2 r0_p2 0 24 = true := by decide +kernel
def r0_p1 : List ℤ × ℕ := ([69, 1295, 0, 0, 0, 0], 1)
theorem r0_d1 : r0.pre 1 r0_p1 = true := by decide +kernel
theorem r0_c1_0 : r0.cells 1 r0_p1 0 24 = true := by decide +kernel
theorem r0_ok : r0.ok = true := ok_of r0_s r0_m (prices_cls 24 1 (by decide) r0_d1 ⟨trivial, r0_c1_0⟩ rfl (prices_cls 24 1 (by decide) r0_d2 ⟨trivial, r0_c2_0⟩ rfl (prices_cls 16 4 (by decide) r0_d3 ⟨⟨⟨⟨trivial, r0_c3_0⟩, r0_c3_1⟩, r0_c3_2⟩, r0_c3_3⟩ rfl (prices_cls 24 1 (by decide) r0_d4 ⟨trivial, r0_c4_0⟩ rfl (prices_cls 24 1 (by decide) r0_d5 ⟨trivial, r0_c5_0⟩ rfl (prices_nil))))))

/-! ## Row 1 -/
theorem r1_s : r1.side = true := by decide +kernel
theorem r1_b0 : r1.blk 0 64 = (⟨318173998757943960830, 318173998757943989557, true⟩, ⟨0, 492, true⟩, ⟨217526749311946387, 217526749311947066, true⟩) := by decide +kernel
theorem r1_b1 : r1.blk 64 64 = (⟨175048511289258, 175048511289447, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩) := by decide +kernel
theorem r1_b2 : r1.blk 128 64 = (⟨0, 129, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩) := by decide +kernel
theorem r1_b3 : r1.blk 192 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r1_b4 : r1.blk 256 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r1_b5 : r1.blk 320 64 = (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r1_b6 : r1.blk 384 64 = (⟨0, 78, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r1_b7 : r1.blk 448 64 = (⟨505420471921, 505420472011, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
def r1_L : List I3 := [(⟨318173998757943960830, 318173998757943989557, true⟩, ⟨0, 492, true⟩, ⟨217526749311946387, 217526749311947066, true⟩), (⟨175048511289258, 175048511289447, true⟩, ⟨0, 303, true⟩, ⟨0, 157, true⟩), (⟨0, 129, true⟩, ⟨0, 124, true⟩, ⟨0, 121, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 128, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨0, 78, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨505420471921, 505420472011, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩)]
theorem r1_m : r1.main = true := main_blks 64 r1_L ⟨r1_b0, r1_b1, r1_b2, r1_b3, r1_b4, r1_b5, r1_b6, r1_b7, trivial⟩ rfl (by decide +kernel)
def r1_p5 : List ℤ × ℕ := ([-4, 996, 208, 0, 0, 3095], 489)
theorem r1_d5 : r1.pre 5 r1_p5 = true := by decide +kernel
theorem r1_c5_0 : r1.cells 5 r1_p5 0 24 = true := by decide +kernel
def r1_p4 : List ℤ × ℕ := ([71, 5361, 373, 0, 0, 16902], 40)
theorem r1_d4 : r1.pre 4 r1_p4 = true := by decide +kernel
theorem r1_c4_0 : r1.cells 4 r1_p4 0 24 = true := by decide +kernel
def r1_p3 : List ℤ × ℕ := ([3027, 17525, 460868, 477872, 0, 7944], 1)
theorem r1_d3 : r1.pre 3 r1_p3 = true := by decide +kernel
theorem r1_c3_0 : r1.cells 3 r1_p3 0 16 = true := by decide +kernel
theorem r1_c3_1 : r1.cells 3 r1_p3 16 16 = true := by decide +kernel
theorem r1_c3_2 : r1.cells 3 r1_p3 32 16 = true := by decide +kernel
theorem r1_c3_3 : r1.cells 3 r1_p3 48 16 = true := by decide +kernel
def r1_p2 : List ℤ × ℕ := ([461, 0, -250, 0, 0, 0], 1)
theorem r1_d2 : r1.pre 2 r1_p2 = true := by decide +kernel
theorem r1_c2_0 : r1.cells 2 r1_p2 0 24 = true := by decide +kernel
def r1_p1 : List ℤ × ℕ := ([71, 1295, 0, 0, 0, 0], 1)
theorem r1_d1 : r1.pre 1 r1_p1 = true := by decide +kernel
theorem r1_c1_0 : r1.cells 1 r1_p1 0 24 = true := by decide +kernel
theorem r1_ok : r1.ok = true := ok_of r1_s r1_m (prices_cls 24 1 (by decide) r1_d1 ⟨trivial, r1_c1_0⟩ rfl (prices_cls 24 1 (by decide) r1_d2 ⟨trivial, r1_c2_0⟩ rfl (prices_cls 16 4 (by decide) r1_d3 ⟨⟨⟨⟨trivial, r1_c3_0⟩, r1_c3_1⟩, r1_c3_2⟩, r1_c3_3⟩ rfl (prices_cls 24 1 (by decide) r1_d4 ⟨trivial, r1_c4_0⟩ rfl (prices_cls 24 1 (by decide) r1_d5 ⟨trivial, r1_c5_0⟩ rfl (prices_nil))))))

end Every.Band.Grid.K
