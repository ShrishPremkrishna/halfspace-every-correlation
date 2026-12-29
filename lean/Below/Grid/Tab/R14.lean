import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 28 -/
theorem r28_s : r28.side = true := by decide +kernel
theorem r28_b0 : r28.blk 0 64 = (⟨1026536093704371019449, 1026536093704371034328, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r28_b1 : r28.blk 64 64 = (⟨349024456587998455923, 349024456587998463213, true⟩, ⟨4869461874893886, 4869461874894202, true⟩, ⟨195169460748251564, 195169460748251703, true⟩) := by decide +kernel
theorem r28_b2 : r28.blk 128 64 = (⟨64328763597494710586, 64328763597494712965, true⟩, ⟨11938064964, 11938065193, true⟩, ⟨1597260988449450, 1597260988449655, true⟩) := by decide +kernel
theorem r28_b3 : r28.blk 192 64 = (⟨12565682930914884733, 12565682930914885525, true⟩, ⟨18, 97, true⟩, ⟨90415749192, 90415749361, true⟩) := by decide +kernel
theorem r28_b4 : r28.blk 256 64 = (⟨5644098669303279697, 5644098669303280202, true⟩, ⟨0, 64, true⟩, ⟨413421898, 413422032, true⟩) := by decide +kernel
theorem r28_b5 : r28.blk 320 64 = (⟨8228622211860045885, 8228622211860046553, true⟩, ⟨0, 64, true⟩, ⟨17122927660, 17122927778, true⟩) := by decide +kernel
theorem r28_b6 : r28.blk 384 64 = (⟨25422995459594573780, 25422995459594575391, true⟩, ⟨83990368, 83990442, true⟩, ⟨86916523253397, 86916523253502, true⟩) := by decide +kernel
theorem r28_b7 : r28.blk 448 64 = (⟨44927659289264178751, 44927659289264181124, true⟩, ⟨203442431156437, 203442431156515, true⟩, ⟨78183492058775382, 78183492058775487, true⟩) := by decide +kernel
def r28_L : List I3 := [(⟨1026536093704371019449, 1026536093704371034328, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨349024456587998455923, 349024456587998463213, true⟩, ⟨4869461874893886, 4869461874894202, true⟩, ⟨195169460748251564, 195169460748251703, true⟩), (⟨64328763597494710586, 64328763597494712965, true⟩, ⟨11938064964, 11938065193, true⟩, ⟨1597260988449450, 1597260988449655, true⟩), (⟨12565682930914884733, 12565682930914885525, true⟩, ⟨18, 97, true⟩, ⟨90415749192, 90415749361, true⟩), (⟨5644098669303279697, 5644098669303280202, true⟩, ⟨0, 64, true⟩, ⟨413421898, 413422032, true⟩), (⟨8228622211860045885, 8228622211860046553, true⟩, ⟨0, 64, true⟩, ⟨17122927660, 17122927778, true⟩), (⟨25422995459594573780, 25422995459594575391, true⟩, ⟨83990368, 83990442, true⟩, ⟨86916523253397, 86916523253502, true⟩), (⟨44927659289264178751, 44927659289264181124, true⟩, ⟨203442431156437, 203442431156515, true⟩, ⟨78183492058775382, 78183492058775487, true⟩)]
theorem r28_m : r28.main = true := main_blks 64 r28_L ⟨r28_b0, r28_b1, r28_b2, r28_b3, r28_b4, r28_b5, r28_b6, r28_b7, trivial⟩ rfl (by decide +kernel)
def r28_p4 : List ℤ × ℕ := ([-849, 0, 32312, 3336, 9366, 5054], 1)
theorem r28_d4 : r28.pre 4 r28_p4 = true := by decide +kernel
theorem r28_c4_0 : r28.cells 4 r28_p4 0 24 = true := by decide +kernel
def r28_p3 : List ℤ × ℕ := ([-22811, 0, 329172, 126877, 90165, 153520], 220)
theorem r28_d3 : r28.pre 3 r28_p3 = true := by decide +kernel
theorem r28_c3_0 : r28.cells 3 r28_p3 0 16 = true := by decide +kernel
theorem r28_c3_1 : r28.cells 3 r28_p3 16 16 = true := by decide +kernel
theorem r28_c3_2 : r28.cells 3 r28_p3 32 16 = true := by decide +kernel
theorem r28_c3_3 : r28.cells 3 r28_p3 48 16 = true := by decide +kernel
theorem r28_c3_4 : r28.cells 3 r28_p3 64 16 = true := by decide +kernel
def r28_p2 : List ℤ × ℕ := ([2875, -1648, 0, 0, 162, 0], 50)
theorem r28_d2 : r28.pre 2 r28_p2 = true := by decide +kernel
theorem r28_c2_0 : r28.cells 2 r28_p2 0 24 = true := by decide +kernel
def r28_p1 : List ℤ × ℕ := ([32, 4127, 0, 0, 0, 0], 1)
theorem r28_d1 : r28.pre 1 r28_p1 = true := by decide +kernel
theorem r28_c1_0 : r28.cells 1 r28_p1 0 24 = true := by decide +kernel
theorem r28_ok : r28.ok = true := ok_of r28_s r28_m (prices_cls 24 1 (by decide) r28_d1 ⟨trivial, r28_c1_0⟩ rfl (prices_cls 24 1 (by decide) r28_d2 ⟨trivial, r28_c2_0⟩ rfl (prices_cls 16 5 (by decide) r28_d3 ⟨⟨⟨⟨⟨trivial, r28_c3_0⟩, r28_c3_1⟩, r28_c3_2⟩, r28_c3_3⟩, r28_c3_4⟩ rfl (prices_cls 24 1 (by decide) r28_d4 ⟨trivial, r28_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 29 -/
theorem r29_s : r29.side = true := by decide +kernel
theorem r29_b0 : r29.blk 0 64 = (⟨973504088141134293549, 973504088141134308132, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r29_b1 : r29.blk 64 64 = (⟨259064366510627182024, 259064366510627188716, true⟩, ⟨5966312413005424, 5966312413005868, true⟩, ⟨187747036445030392, 187747036445030604, true⟩) := by decide +kernel
theorem r29_b2 : r29.blk 128 64 = (⟨35773197089432082845, 35773197089432084660, true⟩, ⟨35219987, 35220195, true⟩, ⟨81295716469616, 81295716469827, true⟩) := by decide +kernel
theorem r29_b3 : r29.blk 192 64 = (⟨5518909267015434852, 5518909267015435387, true⟩, ⟨0, 64, true⟩, ⟨1354897927, 1354898089, true⟩) := by decide +kernel
theorem r29_b4 : r29.blk 256 64 = (⟨2147404278052760114, 2147404278052760445, true⟩, ⟨0, 64, true⟩, ⟨1970341, 1970471, true⟩) := by decide +kernel
theorem r29_b5 : r29.blk 320 64 = (⟨3524888968766229054, 3524888968766229492, true⟩, ⟨0, 64, true⟩, ⟨221410252, 221410369, true⟩) := by decide +kernel
theorem r29_b6 : r29.blk 384 64 = (⟨14631107212143547839, 14631107212143549036, true⟩, ⟨639355, 639427, true⟩, ⟨6867202866709, 6867202866818, true⟩) := by decide +kernel
theorem r29_b7 : r29.blk 448 64 = (⟨34000528141322144001, 34000528141322146119, true⟩, ⟨35568626697190, 35568626697265, true⟩, ⟨28108724900734409, 28108724900734503, true⟩) := by decide +kernel
def r29_L : List I3 := [(⟨973504088141134293549, 973504088141134308132, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨259064366510627182024, 259064366510627188716, true⟩, ⟨5966312413005424, 5966312413005868, true⟩, ⟨187747036445030392, 187747036445030604, true⟩), (⟨35773197089432082845, 35773197089432084660, true⟩, ⟨35219987, 35220195, true⟩, ⟨81295716469616, 81295716469827, true⟩), (⟨5518909267015434852, 5518909267015435387, true⟩, ⟨0, 64, true⟩, ⟨1354897927, 1354898089, true⟩), (⟨2147404278052760114, 2147404278052760445, true⟩, ⟨0, 64, true⟩, ⟨1970341, 1970471, true⟩), (⟨3524888968766229054, 3524888968766229492, true⟩, ⟨0, 64, true⟩, ⟨221410252, 221410369, true⟩), (⟨14631107212143547839, 14631107212143549036, true⟩, ⟨639355, 639427, true⟩, ⟨6867202866709, 6867202866818, true⟩), (⟨34000528141322144001, 34000528141322146119, true⟩, ⟨35568626697190, 35568626697265, true⟩, ⟨28108724900734409, 28108724900734503, true⟩)]
theorem r29_m : r29.main = true := main_blks 64 r29_L ⟨r29_b0, r29_b1, r29_b2, r29_b3, r29_b4, r29_b5, r29_b6, r29_b7, trivial⟩ rfl (by decide +kernel)
def r29_p4 : List ℤ × ℕ := ([1422, 0, 27089, 9798, 7776, 0], 548)
theorem r29_d4 : r29.pre 4 r29_p4 = true := by decide +kernel
theorem r29_c4_0 : r29.cells 4 r29_p4 0 24 = true := by decide +kernel
def r29_p3 : List ℤ × ℕ := ([-13223, 0, 266962, 142171, 66762, 90973], 638)
theorem r29_d3 : r29.pre 3 r29_p3 = true := by decide +kernel
theorem r29_c3_0 : r29.cells 3 r29_p3 0 16 = true := by decide +kernel
theorem r29_c3_1 : r29.cells 3 r29_p3 16 16 = true := by decide +kernel
theorem r29_c3_2 : r29.cells 3 r29_p3 32 16 = true := by decide +kernel
theorem r29_c3_3 : r29.cells 3 r29_p3 48 16 = true := by decide +kernel
theorem r29_c3_4 : r29.cells 3 r29_p3 64 16 = true := by decide +kernel
def r29_p2 : List ℤ × ℕ := ([2691, -1120, -734, 0, 142, 0], 55)
theorem r29_d2 : r29.pre 2 r29_p2 = true := by decide +kernel
theorem r29_c2_0 : r29.cells 2 r29_p2 0 24 = true := by decide +kernel
def r29_p1 : List ℤ × ℕ := ([31, 4221, 0, 0, 0, 0], 1)
theorem r29_d1 : r29.pre 1 r29_p1 = true := by decide +kernel
theorem r29_c1_0 : r29.cells 1 r29_p1 0 24 = true := by decide +kernel
theorem r29_ok : r29.ok = true := ok_of r29_s r29_m (prices_cls 24 1 (by decide) r29_d1 ⟨trivial, r29_c1_0⟩ rfl (prices_cls 24 1 (by decide) r29_d2 ⟨trivial, r29_c2_0⟩ rfl (prices_cls 16 5 (by decide) r29_d3 ⟨⟨⟨⟨⟨trivial, r29_c3_0⟩, r29_c3_1⟩, r29_c3_2⟩, r29_c3_3⟩, r29_c3_4⟩ rfl (prices_cls 24 1 (by decide) r29_d4 ⟨trivial, r29_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
