import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 30 -/
theorem r30_s : r30.side = true := by decide +kernel
theorem r30_b0 : r30.blk 0 64 = (⟨953746045258040160706, 953746045258040179380, true⟩, ⟨20312185381465394, 20312185381465459, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r30_b1 : r30.blk 64 64 = (⟨190183066954003031197, 190183066954003040575, true⟩, ⟨11466063074996152, 11466063074996741, true⟩, ⟨890415243397540177, 890415243397540605, true⟩) := by decide +kernel
theorem r30_b2 : r30.blk 128 64 = (⟨15787751282792274525, 15787751282792276354, true⟩, ⟨38753, 38928, true⟩, ⟨2335431532099, 2335431532299, true⟩) := by decide +kernel
theorem r30_b3 : r30.blk 192 64 = (⟨1292665355188327388, 1292665355188327774, true⟩, ⟨0, 64, true⟩, ⟨831940, 832097, true⟩) := by decide +kernel
theorem r30_b4 : r30.blk 256 64 = (⟨385969589360283393, 385969589360283627, true⟩, ⟨0, 64, true⟩, ⟨94, 204, true⟩) := by decide +kernel
theorem r30_b5 : r30.blk 320 64 = (⟨789126358549729602, 789126358549729894, true⟩, ⟨0, 64, true⟩, ⟨106119, 106239, true⟩) := by decide +kernel
theorem r30_b6 : r30.blk 384 64 = (⟨5591619582779819760, 5591619582779820696, true⟩, ⟨111, 177, true⟩, ⟨81057775535, 81057775634, true⟩) := by decide +kernel
theorem r30_b7 : r30.blk 448 64 = (⟨21023848835934915418, 21023848835934917618, true⟩, ⟨1792541994744, 1792541994823, true⟩, ⟨5061516239679083, 5061516239679178, true⟩) := by decide +kernel
def r30_L : List I3 := [(⟨953746045258040160706, 953746045258040179380, true⟩, ⟨20312185381465394, 20312185381465459, true⟩, ⟨0, 0, true⟩), (⟨190183066954003031197, 190183066954003040575, true⟩, ⟨11466063074996152, 11466063074996741, true⟩, ⟨890415243397540177, 890415243397540605, true⟩), (⟨15787751282792274525, 15787751282792276354, true⟩, ⟨38753, 38928, true⟩, ⟨2335431532099, 2335431532299, true⟩), (⟨1292665355188327388, 1292665355188327774, true⟩, ⟨0, 64, true⟩, ⟨831940, 832097, true⟩), (⟨385969589360283393, 385969589360283627, true⟩, ⟨0, 64, true⟩, ⟨94, 204, true⟩), (⟨789126358549729602, 789126358549729894, true⟩, ⟨0, 64, true⟩, ⟨106119, 106239, true⟩), (⟨5591619582779819760, 5591619582779820696, true⟩, ⟨111, 177, true⟩, ⟨81057775535, 81057775634, true⟩), (⟨21023848835934915418, 21023848835934917618, true⟩, ⟨1792541994744, 1792541994823, true⟩, ⟨5061516239679083, 5061516239679178, true⟩)]
theorem r30_m : r30.main = true := main_blks 64 r30_L ⟨r30_b0, r30_b1, r30_b2, r30_b3, r30_b4, r30_b5, r30_b6, r30_b7, trivial⟩ rfl (by decide +kernel)
def r30_p4 : List ℤ × ℕ := ([2652, 18491, 0, 29768, 0, 0], 1)
theorem r30_d4 : r30.pre 4 r30_p4 = true := by decide +kernel
theorem r30_c4_0 : r30.cells 4 r30_p4 0 24 = true := by decide +kernel
def r30_p3 : List ℤ × ℕ := ([19599, 168971, 0, 290642, 0, 0], 1)
theorem r30_d3 : r30.pre 3 r30_p3 = true := by decide +kernel
theorem r30_c3_0 : r30.cells 3 r30_p3 0 16 = true := by decide +kernel
theorem r30_c3_1 : r30.cells 3 r30_p3 16 16 = true := by decide +kernel
theorem r30_c3_2 : r30.cells 3 r30_p3 32 16 = true := by decide +kernel
theorem r30_c3_3 : r30.cells 3 r30_p3 48 16 = true := by decide +kernel
theorem r30_c3_4 : r30.cells 3 r30_p3 64 16 = true := by decide +kernel
def r30_p2 : List ℤ × ℕ := ([3681, 0, -1844, 0, 0, 0], 1)
theorem r30_d2 : r30.pre 2 r30_p2 = true := by decide +kernel
theorem r30_c2_0 : r30.cells 2 r30_p2 0 24 = true := by decide +kernel
def r30_p1 : List ℤ × ℕ := ([44, 5480, 0, 0, 0, 0], 11)
theorem r30_d1 : r30.pre 1 r30_p1 = true := by decide +kernel
theorem r30_c1_0 : r30.cells 1 r30_p1 0 24 = true := by decide +kernel
theorem r30_ok : r30.ok = true := ok_of r30_s r30_m (prices_cls 24 1 (by decide) r30_d1 ⟨trivial, r30_c1_0⟩ rfl (prices_cls 24 1 (by decide) r30_d2 ⟨trivial, r30_c2_0⟩ rfl (prices_cls 16 5 (by decide) r30_d3 ⟨⟨⟨⟨⟨trivial, r30_c3_0⟩, r30_c3_1⟩, r30_c3_2⟩, r30_c3_3⟩, r30_c3_4⟩ rfl (prices_cls 24 1 (by decide) r30_d4 ⟨trivial, r30_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 31 -/
theorem r31_s : r31.side = true := by decide +kernel
theorem r31_b0 : r31.blk 0 64 = (⟨1047339840744567748609, 1047339840744567763501, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r31_b1 : r31.blk 64 64 = (⟨399212815865060542366, 399212815865060549999, true⟩, ⟨10105263882955076, 10105263882955358, true⟩, ⟨301058033215790482, 301058033215790611, true⟩) := by decide +kernel
theorem r31_b2 : r31.blk 128 64 = (⟨89481328368710428303, 89481328368710431128, true⟩, ⟨222689799756, 222689799991, true⟩, ⟨7336791574309106, 7336791574309312, true⟩) := by decide +kernel
theorem r31_b3 : r31.blk 192 64 = (⟨21249713322797766040, 21249713322797767104, true⟩, ⟨6366, 6486, true⟩, ⟨1332376053397, 1332376053557, true⟩) := by decide +kernel
theorem r31_b4 : r31.blk 256 64 = (⟨10435093236653569753, 10435093236653570450, true⟩, ⟨0, 64, true⟩, ⟨12429100072, 12429100208, true⟩) := by decide +kernel
theorem r31_b5 : r31.blk 320 64 = (⟨14135282296075762715, 14135282296075763622, true⟩, ⟨343, 416, true⟩, ⟨278381337122, 278381337238, true⟩) := by decide +kernel
theorem r31_b6 : r31.blk 384 64 = (⟨36281595232089696131, 36281595232089698127, true⟩, ⟨1908622657, 1908622742, true⟩, ⟨446119063868582, 446119063868689, true⟩) := by decide +kernel
theorem r31_b7 : r31.blk 448 64 = (⟨53801880243342445063, 53801880243342447594, true⟩, ⟨637657565536371, 637657565536449, true⟩, ⟨154467924551404246, 154467924551404364, true⟩) := by decide +kernel
def r31_L : List I3 := [(⟨1047339840744567748609, 1047339840744567763501, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨399212815865060542366, 399212815865060549999, true⟩, ⟨10105263882955076, 10105263882955358, true⟩, ⟨301058033215790482, 301058033215790611, true⟩), (⟨89481328368710428303, 89481328368710431128, true⟩, ⟨222689799756, 222689799991, true⟩, ⟨7336791574309106, 7336791574309312, true⟩), (⟨21249713322797766040, 21249713322797767104, true⟩, ⟨6366, 6486, true⟩, ⟨1332376053397, 1332376053557, true⟩), (⟨10435093236653569753, 10435093236653570450, true⟩, ⟨0, 64, true⟩, ⟨12429100072, 12429100208, true⟩), (⟨14135282296075762715, 14135282296075763622, true⟩, ⟨343, 416, true⟩, ⟨278381337122, 278381337238, true⟩), (⟨36281595232089696131, 36281595232089698127, true⟩, ⟨1908622657, 1908622742, true⟩, ⟨446119063868582, 446119063868689, true⟩), (⟨53801880243342445063, 53801880243342447594, true⟩, ⟨637657565536371, 637657565536449, true⟩, ⟨154467924551404246, 154467924551404364, true⟩)]
theorem r31_m : r31.main = true := main_blks 64 r31_L ⟨r31_b0, r31_b1, r31_b2, r31_b3, r31_b4, r31_b5, r31_b6, r31_b7, trivial⟩ rfl (by decide +kernel)
def r31_p4 : List ℤ × ℕ := ([-278, 0, 31733, 1008, 7949, 13609], 6512)
theorem r31_d4 : r31.pre 4 r31_p4 = true := by decide +kernel
theorem r31_c4_0 : r31.cells 4 r31_p4 0 24 = true := by decide +kernel
def r31_p3 : List ℤ × ℕ := ([-23615, 0, 382843, 112325, 89293, 278419], 1)
theorem r31_d3 : r31.pre 3 r31_p3 = true := by decide +kernel
theorem r31_c3_0 : r31.cells 3 r31_p3 0 16 = true := by decide +kernel
theorem r31_c3_1 : r31.cells 3 r31_p3 16 16 = true := by decide +kernel
theorem r31_c3_2 : r31.cells 3 r31_p3 32 16 = true := by decide +kernel
theorem r31_c3_3 : r31.cells 3 r31_p3 48 16 = true := by decide +kernel
theorem r31_c3_4 : r31.cells 3 r31_p3 64 16 = true := by decide +kernel
def r31_p2 : List ℤ × ℕ := ([3774, -3445, 0, 0, 0, 1713], 115)
theorem r31_d2 : r31.pre 2 r31_p2 = true := by decide +kernel
theorem r31_c2_0 : r31.cells 2 r31_p2 0 24 = true := by decide +kernel
def r31_p1 : List ℤ × ℕ := ([67, 3953, 819, 0, 0, 0], 59)
theorem r31_d1 : r31.pre 1 r31_p1 = true := by decide +kernel
theorem r31_c1_0 : r31.cells 1 r31_p1 0 24 = true := by decide +kernel
theorem r31_ok : r31.ok = true := ok_of r31_s r31_m (prices_cls 24 1 (by decide) r31_d1 ⟨trivial, r31_c1_0⟩ rfl (prices_cls 24 1 (by decide) r31_d2 ⟨trivial, r31_c2_0⟩ rfl (prices_cls 16 5 (by decide) r31_d3 ⟨⟨⟨⟨⟨trivial, r31_c3_0⟩, r31_c3_1⟩, r31_c3_2⟩, r31_c3_3⟩, r31_c3_4⟩ rfl (prices_cls 24 1 (by decide) r31_d4 ⟨trivial, r31_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
