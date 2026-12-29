import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 14 -/
theorem r14_s : r14.side = true := by decide +kernel
theorem r14_b0 : r14.blk 0 64 = (⟨499223138471729058273, 499223138471729070787, true⟩, ⟨208558181729, 208558181996, true⟩, ⟨29768411549487196, 29768411549487361, true⟩) := by decide +kernel
theorem r14_b1 : r14.blk 64 64 = (⟨1574451677543456097, 1574451677543456485, true⟩, ⟨0, 137, true⟩, ⟨871525076, 871525242, true⟩) := by decide +kernel
theorem r14_b2 : r14.blk 128 64 = (⟨416542492658362, 416542492658526, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r14_b3 : r14.blk 192 64 = (⟨2484917646420935, 2484917646421079, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r14_b4 : r14.blk 256 64 = (⟨1749770961681852497, 1749770961681852907, true⟩, ⟨2121365, 2121431, true⟩, ⟨2296576384190, 2296576384281, true⟩) := by decide +kernel
def r14_L : List I3 := [(⟨499223138471729058273, 499223138471729070787, true⟩, ⟨208558181729, 208558181996, true⟩, ⟨29768411549487196, 29768411549487361, true⟩), (⟨1574451677543456097, 1574451677543456485, true⟩, ⟨0, 137, true⟩, ⟨871525076, 871525242, true⟩), (⟨416542492658362, 416542492658526, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨2484917646420935, 2484917646421079, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨1749770961681852497, 1749770961681852907, true⟩, ⟨2121365, 2121431, true⟩, ⟨2296576384190, 2296576384281, true⟩)]
theorem r14_m : r14.main = true := main_blks 64 r14_L ⟨r14_b0, r14_b1, r14_b2, r14_b3, r14_b4, trivial⟩ rfl (by decide +kernel)
def r14_p4 : List ℤ × ℕ := ([-1044, 5750, 6006, 0, 1785, 13788], 629)
theorem r14_d4 : r14.pre 4 r14_p4 = true := by decide +kernel
theorem r14_c4_0 : r14.cells 4 r14_p4 0 24 = true := by decide +kernel
def r14_p3 : List ℤ × ℕ := ([-3945, 0, 301878, 161865, 52664, 134959], 78)
theorem r14_d3 : r14.pre 3 r14_p3 = true := by decide +kernel
theorem r14_c3_0 : r14.cells 3 r14_p3 0 16 = true := by decide +kernel
theorem r14_c3_1 : r14.cells 3 r14_p3 16 16 = true := by decide +kernel
theorem r14_c3_2 : r14.cells 3 r14_p3 32 16 = true := by decide +kernel
theorem r14_c3_3 : r14.cells 3 r14_p3 48 16 = true := by decide +kernel
def r14_p2 : List ℤ × ℕ := ([1178, -780, 0, 0, 131, 0], 11)
theorem r14_d2 : r14.pre 2 r14_p2 = true := by decide +kernel
theorem r14_c2_0 : r14.cells 2 r14_p2 0 24 = true := by decide +kernel
def r14_p1 : List ℤ × ℕ := ([65, 2483, 0, 0, 0, 0], 6)
theorem r14_d1 : r14.pre 1 r14_p1 = true := by decide +kernel
theorem r14_c1_0 : r14.cells 1 r14_p1 0 24 = true := by decide +kernel
theorem r14_ok : r14.ok = true := ok_of r14_s r14_m (prices_cls 24 1 (by decide) r14_d1 ⟨trivial, r14_c1_0⟩ rfl (prices_cls 24 1 (by decide) r14_d2 ⟨trivial, r14_c2_0⟩ rfl (prices_cls 16 4 (by decide) r14_d3 ⟨⟨⟨⟨trivial, r14_c3_0⟩, r14_c3_1⟩, r14_c3_2⟩, r14_c3_3⟩ rfl (prices_cls 24 1 (by decide) r14_d4 ⟨trivial, r14_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 15 -/
theorem r15_s : r15.side = true := by decide +kernel
theorem r15_b0 : r15.blk 0 64 = (⟨584115496731598716929, 584115496731598729718, true⟩, ⟨13645114250677, 13645114250934, true⟩, ⟨78950114515293559, 78950114515293704, true⟩) := by decide +kernel
theorem r15_b1 : r15.blk 64 64 = (⟨5748880826123010609, 5748880826123011288, true⟩, ⟨2101, 2255, true⟩, ⟨365182115480, 365182115672, true⟩) := by decide +kernel
theorem r15_b2 : r15.blk 128 64 = (⟨11582620530720816, 11582620530720979, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r15_b3 : r15.blk 192 64 = (⟨38078441479021041, 38078441479021191, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r15_b4 : r15.blk 256 64 = (⟨4444052565812281498, 4444052565812282185, true⟩, ⟨803409552, 803409622, true⟩, ⟨56732215830076, 56732215830178, true⟩) := by decide +kernel
def r15_L : List I3 := [(⟨584115496731598716929, 584115496731598729718, true⟩, ⟨13645114250677, 13645114250934, true⟩, ⟨78950114515293559, 78950114515293704, true⟩), (⟨5748880826123010609, 5748880826123011288, true⟩, ⟨2101, 2255, true⟩, ⟨365182115480, 365182115672, true⟩), (⟨11582620530720816, 11582620530720979, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨38078441479021041, 38078441479021191, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨4444052565812281498, 4444052565812282185, true⟩, ⟨803409552, 803409622, true⟩, ⟨56732215830076, 56732215830178, true⟩)]
theorem r15_m : r15.main = true := main_blks 64 r15_L ⟨r15_b0, r15_b1, r15_b2, r15_b3, r15_b4, trivial⟩ rfl (by decide +kernel)
def r15_p4 : List ℤ × ℕ := ([-1150, 5524, 11711, 1680, 3022, 13628], 8291)
theorem r15_d4 : r15.pre 4 r15_p4 = true := by decide +kernel
theorem r15_c4_0 : r15.cells 4 r15_p4 0 24 = true := by decide +kernel
def r15_p3 : List ℤ × ℕ := ([-5025, 0, 346661, 174404, 65167, 157610], 5330)
theorem r15_d3 : r15.pre 3 r15_p3 = true := by decide +kernel
theorem r15_c3_0 : r15.cells 3 r15_p3 0 16 = true := by decide +kernel
theorem r15_c3_1 : r15.cells 3 r15_p3 16 16 = true := by decide +kernel
theorem r15_c3_2 : r15.cells 3 r15_p3 32 16 = true := by decide +kernel
theorem r15_c3_3 : r15.cells 3 r15_p3 48 16 = true := by decide +kernel
def r15_p2 : List ℤ × ℕ := ([1449, -172, 0, 0, 0, 0], 2)
theorem r15_d2 : r15.pre 2 r15_p2 = true := by decide +kernel
theorem r15_c2_0 : r15.cells 2 r15_p2 0 24 = true := by decide +kernel
def r15_p1 : List ℤ × ℕ := ([84, 3246, 0, 0, 0, 0], 59)
theorem r15_d1 : r15.pre 1 r15_p1 = true := by decide +kernel
theorem r15_c1_0 : r15.cells 1 r15_p1 0 24 = true := by decide +kernel
theorem r15_ok : r15.ok = true := ok_of r15_s r15_m (prices_cls 24 1 (by decide) r15_d1 ⟨trivial, r15_c1_0⟩ rfl (prices_cls 24 1 (by decide) r15_d2 ⟨trivial, r15_c2_0⟩ rfl (prices_cls 16 4 (by decide) r15_d3 ⟨⟨⟨⟨trivial, r15_c3_0⟩, r15_c3_1⟩, r15_c3_2⟩, r15_c3_3⟩ rfl (prices_cls 24 1 (by decide) r15_d4 ⟨trivial, r15_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
