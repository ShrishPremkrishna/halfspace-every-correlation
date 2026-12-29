import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 42 -/
theorem r42_s : r42.side = true := by decide +kernel
theorem r42_b0 : r42.blk 0 64 = (⟨988929025954035576690, 988929025954035592124, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r42_b1 : r42.blk 64 64 = (⟨318099309831352754681, 318099309831352764687, true⟩, ⟨33146542911746499, 33146542911746933, true⟩, ⟨625058350326859416, 625058350326859683, true⟩) := by decide +kernel
theorem r42_b2 : r42.blk 128 64 = (⟨60619769162850585062, 60619769162850588704, true⟩, ⟨5339608504, 5339608744, true⟩, ⟨1105222294797672, 1105222294797878, true⟩) := by decide +kernel
theorem r42_b3 : r42.blk 192 64 = (⟨11570732508091671477, 11570732508091672642, true⟩, ⟨3, 77, true⟩, ⟨59305024039, 59305024202, true⟩) := by decide +kernel
theorem r42_b4 : r42.blk 256 64 = (⟨5124026204405488158, 5124026204405488841, true⟩, ⟨0, 64, true⟩, ⟨242098765, 242098896, true⟩) := by decide +kernel
theorem r42_b5 : r42.blk 320 64 = (⟨7558299391622832259, 7558299391622833162, true⟩, ⟨0, 64, true⟩, ⟨11062752003, 11062752123, true⟩) := by decide +kernel
theorem r42_b6 : r42.blk 384 64 = (⟨24047142787476697750, 24047142787476699851, true⟩, ⟨51472716, 51472801, true⟩, ⟨67313515218144, 67313515218251, true⟩) := by decide +kernel
theorem r42_b7 : r42.blk 448 64 = (⟨43681040969577336211, 43681040969577339030, true⟩, ⟨170426405756015, 170426405756092, true⟩, ⟨70408063750204139, 70408063750204252, true⟩) := by decide +kernel
def r42_L : List I3 := [(⟨988929025954035576690, 988929025954035592124, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨318099309831352754681, 318099309831352764687, true⟩, ⟨33146542911746499, 33146542911746933, true⟩, ⟨625058350326859416, 625058350326859683, true⟩), (⟨60619769162850585062, 60619769162850588704, true⟩, ⟨5339608504, 5339608744, true⟩, ⟨1105222294797672, 1105222294797878, true⟩), (⟨11570732508091671477, 11570732508091672642, true⟩, ⟨3, 77, true⟩, ⟨59305024039, 59305024202, true⟩), (⟨5124026204405488158, 5124026204405488841, true⟩, ⟨0, 64, true⟩, ⟨242098765, 242098896, true⟩), (⟨7558299391622832259, 7558299391622833162, true⟩, ⟨0, 64, true⟩, ⟨11062752003, 11062752123, true⟩), (⟨24047142787476697750, 24047142787476699851, true⟩, ⟨51472716, 51472801, true⟩, ⟨67313515218144, 67313515218251, true⟩), (⟨43681040969577336211, 43681040969577339030, true⟩, ⟨170426405756015, 170426405756092, true⟩, ⟨70408063750204139, 70408063750204252, true⟩)]
theorem r42_m : r42.main = true := main_blks 64 r42_L ⟨r42_b0, r42_b1, r42_b2, r42_b3, r42_b4, r42_b5, r42_b6, r42_b7, trivial⟩ rfl (by decide +kernel)
def r42_p3 : List ℤ × ℕ := ([-11485, 0, 247897, 130432, 75347, 55400], 10)
theorem r42_d3 : r42.pre 3 r42_p3 = true := by decide +kernel
theorem r42_c3_0 : r42.cells 3 r42_p3 0 16 = true := by decide +kernel
theorem r42_c3_1 : r42.cells 3 r42_p3 16 16 = true := by decide +kernel
theorem r42_c3_2 : r42.cells 3 r42_p3 32 16 = true := by decide +kernel
theorem r42_c3_3 : r42.cells 3 r42_p3 48 16 = true := by decide +kernel
theorem r42_c3_4 : r42.cells 3 r42_p3 64 16 = true := by decide +kernel
def r42_p2 : List ℤ × ℕ := ([3079, -795, -1653, 0, 87, 0], 1)
theorem r42_d2 : r42.pre 2 r42_p2 = true := by decide +kernel
theorem r42_c2_0 : r42.cells 2 r42_p2 0 24 = true := by decide +kernel
def r42_p1 : List ℤ × ℕ := ([18, 4220, 0, 0, 0, 0], 1)
theorem r42_d1 : r42.pre 1 r42_p1 = true := by decide +kernel
theorem r42_c1_0 : r42.cells 1 r42_p1 0 24 = true := by decide +kernel
theorem r42_ok : r42.ok = true := ok_of r42_s r42_m (prices_cls 24 1 (by decide) r42_d1 ⟨trivial, r42_c1_0⟩ rfl (prices_cls 24 1 (by decide) r42_d2 ⟨trivial, r42_c2_0⟩ rfl (prices_cls 16 5 (by decide) r42_d3 ⟨⟨⟨⟨⟨trivial, r42_c3_0⟩, r42_c3_1⟩, r42_c3_2⟩, r42_c3_3⟩, r42_c3_4⟩ rfl (prices_nil))))

/-! ## Row 43 -/
theorem r43_s : r43.side = true := by decide +kernel
theorem r43_b0 : r43.blk 0 64 = (⟨1027529825261964262163, 1027529825261964276237, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r43_b1 : r43.blk 64 64 = (⟨430274780827430498971, 430274780827430506993, true⟩, ⟨18829807125166173, 18829807125166439, true⟩, ⟨423114530343007812, 423114530343007937, true⟩) := by decide +kernel
theorem r43_b2 : r43.blk 128 64 = (⟨112496341390152907590, 112496341390152910851, true⟩, ⟨1384124987764, 1384124987999, true⟩, ⟨19425101324185456, 19425101324185660, true⟩) := by decide +kernel
theorem r43_b3 : r43.blk 192 64 = (⟨34621075149066198242, 34621075149066199700, true⟩, ⟨489664, 489816, true⟩, ⟨13395135142966, 13395135143129, true⟩) := by decide +kernel
theorem r43_b4 : r43.blk 256 64 = (⟨21667945810558248033, 21667945810558249147, true⟩, ⟨549, 648, true⟩, ⟨701823765404, 701823765544, true⟩) := by decide +kernel
theorem r43_b5 : r43.blk 320 64 = (⟨27193389371043915099, 27193389371043916461, true⟩, ⟨254329, 254421, true⟩, ⟨8283739711883, 8283739712000, true⟩) := by decide +kernel
theorem r43_b6 : r43.blk 384 64 = (⟨55960942042983254817, 55960942042983257359, true⟩, ⟨84974843150, 84974843235, true⟩, ⟨3306167950091985, 3306167950092090, true⟩) := by decide +kernel
theorem r43_b7 : r43.blk 448 64 = (⟨67071962551425783341, 67071962551425786084, true⟩, ⟨2650696742121766, 2650696742121836, true⟩, ⟨365742556449859876, 365742556449860022, true⟩) := by decide +kernel
def r43_L : List I3 := [(⟨1027529825261964262163, 1027529825261964276237, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨430274780827430498971, 430274780827430506993, true⟩, ⟨18829807125166173, 18829807125166439, true⟩, ⟨423114530343007812, 423114530343007937, true⟩), (⟨112496341390152907590, 112496341390152910851, true⟩, ⟨1384124987764, 1384124987999, true⟩, ⟨19425101324185456, 19425101324185660, true⟩), (⟨34621075149066198242, 34621075149066199700, true⟩, ⟨489664, 489816, true⟩, ⟨13395135142966, 13395135143129, true⟩), (⟨21667945810558248033, 21667945810558249147, true⟩, ⟨549, 648, true⟩, ⟨701823765404, 701823765544, true⟩), (⟨27193389371043915099, 27193389371043916461, true⟩, ⟨254329, 254421, true⟩, ⟨8283739711883, 8283739712000, true⟩), (⟨55960942042983254817, 55960942042983257359, true⟩, ⟨84974843150, 84974843235, true⟩, ⟨3306167950091985, 3306167950092090, true⟩), (⟨67071962551425783341, 67071962551425786084, true⟩, ⟨2650696742121766, 2650696742121836, true⟩, ⟨365742556449859876, 365742556449860022, true⟩)]
theorem r43_m : r43.main = true := main_blks 64 r43_L ⟨r43_b0, r43_b1, r43_b2, r43_b3, r43_b4, r43_b5, r43_b6, r43_b7, trivial⟩ rfl (by decide +kernel)
def r43_p3 : List ℤ × ℕ := ([-33212, 0, 368906, 85404, 117866, 142223], 1)
theorem r43_d3 : r43.pre 3 r43_p3 = true := by decide +kernel
theorem r43_c3_0 : r43.cells 3 r43_p3 0 16 = true := by decide +kernel
theorem r43_c3_1 : r43.cells 3 r43_p3 16 16 = true := by decide +kernel
theorem r43_c3_2 : r43.cells 3 r43_p3 32 16 = true := by decide +kernel
theorem r43_c3_3 : r43.cells 3 r43_p3 48 16 = true := by decide +kernel
theorem r43_c3_4 : r43.cells 3 r43_p3 64 16 = true := by decide +kernel
def r43_p2 : List ℤ × ℕ := ([3482, -2344, 0, 0, 481, 0], 102)
theorem r43_d2 : r43.pre 2 r43_p2 = true := by decide +kernel
theorem r43_c2_0 : r43.cells 2 r43_p2 0 24 = true := by decide +kernel
def r43_p1 : List ℤ × ℕ := ([47, 3451, 830, 0, 0, 0], 45)
theorem r43_d1 : r43.pre 1 r43_p1 = true := by decide +kernel
theorem r43_c1_0 : r43.cells 1 r43_p1 0 24 = true := by decide +kernel
theorem r43_ok : r43.ok = true := ok_of r43_s r43_m (prices_cls 24 1 (by decide) r43_d1 ⟨trivial, r43_c1_0⟩ rfl (prices_cls 24 1 (by decide) r43_d2 ⟨trivial, r43_c2_0⟩ rfl (prices_cls 16 5 (by decide) r43_d3 ⟨⟨⟨⟨⟨trivial, r43_c3_0⟩, r43_c3_1⟩, r43_c3_2⟩, r43_c3_3⟩, r43_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
