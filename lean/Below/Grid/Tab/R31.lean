import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 62 -/
theorem r62_s : r62.side = true := by decide +kernel
theorem r62_b0 : r62.blk 0 64 = (⟨1057908948329387323299, 1057908948329387339316, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r62_b1 : r62.blk 64 64 = (⟨415024782914519888048, 415024782914519898978, true⟩, ⟨557845338726220415, 557845338726221412, true⟩, ⟨4320306686188888843, 4320306686188889526, true⟩) := by decide +kernel
theorem r62_b2 : r62.blk 128 64 = (⟨86087682873464528421, 86087682873464532720, true⟩, ⟨563195385901, 563195386356, true⟩, ⟨11193582390572742, 11193582390573031, true⟩) := by decide +kernel
theorem r62_b3 : r62.blk 192 64 = (⟨11192712554961344948, 11192712554961346001, true⟩, ⟨107, 258, true⟩, ⟨153922877549, 153922877770, true⟩) := by decide +kernel
theorem r62_b4 : r62.blk 256 64 = (⟨1400599288345866877, 1400599288345867205, true⟩, ⟨0, 86, true⟩, ⟨1090345, 1090524, true⟩) := by decide +kernel
theorem r62_b5 : r62.blk 320 64 = (⟨262497723806517363, 262497723806517569, true⟩, ⟨0, 64, true⟩, ⟨19, 109, true⟩) := by decide +kernel
theorem r62_b6 : r62.blk 384 64 = (⟨107519829396463254, 107519829396463429, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r62_b7 : r62.blk 448 64 = (⟨117128476456170238, 117128476456170409, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r62_b8 : r62.blk 512 64 = (⟨317030428157432379, 317030428157432573, true⟩, ⟨0, 64, true⟩, ⟨477, 572, true⟩) := by decide +kernel
theorem r62_b9 : r62.blk 576 64 = (⟨1542911427984728377, 1542911427984728718, true⟩, ⟨0, 64, true⟩, ⟨16371069, 16371172, true⟩) := by decide +kernel
theorem r62_b10 : r62.blk 640 64 = (⟨8008694359844054838, 8008694359844055840, true⟩, ⟨14730, 14801, true⟩, ⟨903511517611, 903511517708, true⟩) := by decide +kernel
theorem r62_b11 : r62.blk 704 64 = (⟨16433899854281236117, 16433899854281237675, true⟩, ⟨268523326471, 268523326548, true⟩, ⟨2081180041373693, 2081180041373776, true⟩) := by decide +kernel
def r62_L : List I3 := [(⟨1057908948329387323299, 1057908948329387339316, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨415024782914519888048, 415024782914519898978, true⟩, ⟨557845338726220415, 557845338726221412, true⟩, ⟨4320306686188888843, 4320306686188889526, true⟩), (⟨86087682873464528421, 86087682873464532720, true⟩, ⟨563195385901, 563195386356, true⟩, ⟨11193582390572742, 11193582390573031, true⟩), (⟨11192712554961344948, 11192712554961346001, true⟩, ⟨107, 258, true⟩, ⟨153922877549, 153922877770, true⟩), (⟨1400599288345866877, 1400599288345867205, true⟩, ⟨0, 86, true⟩, ⟨1090345, 1090524, true⟩), (⟨262497723806517363, 262497723806517569, true⟩, ⟨0, 64, true⟩, ⟨19, 109, true⟩), (⟨107519829396463254, 107519829396463429, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨117128476456170238, 117128476456170409, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨317030428157432379, 317030428157432573, true⟩, ⟨0, 64, true⟩, ⟨477, 572, true⟩), (⟨1542911427984728377, 1542911427984728718, true⟩, ⟨0, 64, true⟩, ⟨16371069, 16371172, true⟩), (⟨8008694359844054838, 8008694359844055840, true⟩, ⟨14730, 14801, true⟩, ⟨903511517611, 903511517708, true⟩), (⟨16433899854281236117, 16433899854281237675, true⟩, ⟨268523326471, 268523326548, true⟩, ⟨2081180041373693, 2081180041373776, true⟩)]
theorem r62_m : r62.main = true := main_blks 64 r62_L ⟨r62_b0, r62_b1, r62_b2, r62_b3, r62_b4, r62_b5, r62_b6, r62_b7, r62_b8, r62_b9, r62_b10, r62_b11, trivial⟩ rfl (by decide +kernel)
def r62_p3 : List ℤ × ℕ := ([24033, 115299, 0, 293983, 0, 0], 267)
theorem r62_d3 : r62.pre 3 r62_p3 = true := by decide +kernel
theorem r62_c3_0 : r62.cells 3 r62_p3 0 16 = true := by decide +kernel
theorem r62_c3_1 : r62.cells 3 r62_p3 16 16 = true := by decide +kernel
theorem r62_c3_2 : r62.cells 3 r62_p3 32 16 = true := by decide +kernel
theorem r62_c3_3 : r62.cells 3 r62_p3 48 16 = true := by decide +kernel
theorem r62_c3_4 : r62.cells 3 r62_p3 64 16 = true := by decide +kernel
theorem r62_c3_5 : r62.cells 3 r62_p3 80 16 = true := by decide +kernel
theorem r62_c3_6 : r62.cells 3 r62_p3 96 16 = true := by decide +kernel
theorem r62_c3_7 : r62.cells 3 r62_p3 112 16 = true := by decide +kernel
theorem r62_c3_8 : r62.cells 3 r62_p3 128 16 = true := by decide +kernel
def r62_p2 : List ℤ × ℕ := ([5271, 0, -4088, 0, 0, 0], 1)
theorem r62_d2 : r62.pre 2 r62_p2 = true := by decide +kernel
theorem r62_c2_0 : r62.cells 2 r62_p2 0 24 = true := by decide +kernel
def r62_p1 : List ℤ × ℕ := ([16, 7203, -3024, 0, 0, 0], 1)
theorem r62_d1 : r62.pre 1 r62_p1 = true := by decide +kernel
theorem r62_c1_0 : r62.cells 1 r62_p1 0 24 = true := by decide +kernel
theorem r62_ok : r62.ok = true := ok_of r62_s r62_m (prices_cls 24 1 (by decide) r62_d1 ⟨trivial, r62_c1_0⟩ rfl (prices_cls 24 1 (by decide) r62_d2 ⟨trivial, r62_c2_0⟩ rfl (prices_cls 16 9 (by decide) r62_d3 ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, r62_c3_0⟩, r62_c3_1⟩, r62_c3_2⟩, r62_c3_3⟩, r62_c3_4⟩, r62_c3_5⟩, r62_c3_6⟩, r62_c3_7⟩, r62_c3_8⟩ rfl (prices_nil))))

/-! ## Row 63 -/
theorem r63_s : r63.side = true := by decide +kernel
theorem r63_b0 : r63.blk 0 64 = (⟨1142547728118100698627, 1142547728118100712774, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r63_b1 : r63.blk 64 64 = (⟨838363927093576235960, 838363927093576248188, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r63_b2 : r63.blk 128 64 = (⟨485177136535469923076, 485177136535469930981, true⟩, ⟨89759531750263610, 89759531750263860, true⟩, ⟨951222236689594236, 951222236689594334, true⟩) := by decide +kernel
theorem r63_b3 : r63.blk 192 64 = (⟨246784925162986485009, 246784925162986490096, true⟩, ⟨689674646138056, 689674646138318, true⟩, ⟨603059392654556296, 603059392654556544, true⟩) := by decide +kernel
theorem r63_b4 : r63.blk 256 64 = (⟨124943364868135171061, 124943364868135174227, true⟩, ⟨271243378477, 271243378652, true⟩, ⟨12171774469742788, 12171774469742968, true⟩) := by decide +kernel
theorem r63_b5 : r63.blk 320 64 = (⟨71879937593024242748, 71879937593024244882, true⟩, ⟨379970774, 379970907, true⟩, ⟨502083036398714, 502083036398873, true⟩) := by decide +kernel
theorem r63_b6 : r63.blk 384 64 = (⟨52071958464841288426, 52071958464841290206, true⟩, ⟨8810958, 8811077, true⟩, ⟨86073463486716, 86073463486852, true⟩) := by decide +kernel
theorem r63_b7 : r63.blk 448 64 = (⟨49705634008519570612, 49705634008519572382, true⟩, ⟨12072682, 12072784, true⟩, ⟨93413764429381, 93413764429510, true⟩) := by decide +kernel
theorem r63_b8 : r63.blk 512 64 = (⟨60700034799860155289, 60700034799860157484, true⟩, ⟨703267106, 703267197, true⟩, ⟨565073036223671, 565073036223785, true⟩) := by decide +kernel
theorem r63_b9 : r63.blk 576 64 = (⟨84836313222532214502, 84836313222532217537, true⟩, ⟨348690755833, 348690755919, true⟩, ⟨10153847630040084, 10153847630040199, true⟩) := by decide +kernel
theorem r63_b10 : r63.blk 640 64 = (⟨109626408274168676188, 109626408274168679832, true⟩, ⟨250348251296960, 250348251297037, true⟩, ⟨220430804102250312, 220430804102250435, true⟩) := by decide +kernel
theorem r63_b11 : r63.blk 704 64 = (⟨72529034676023340282, 72529034676023342640, true⟩, ⟨21027185565501915, 21027185565501990, true⟩, ⟨1361088942881881578, 1361088942881881815, true⟩) := by decide +kernel
def r63_L : List I3 := [(⟨1142547728118100698627, 1142547728118100712774, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨838363927093576235960, 838363927093576248188, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨485177136535469923076, 485177136535469930981, true⟩, ⟨89759531750263610, 89759531750263860, true⟩, ⟨951222236689594236, 951222236689594334, true⟩), (⟨246784925162986485009, 246784925162986490096, true⟩, ⟨689674646138056, 689674646138318, true⟩, ⟨603059392654556296, 603059392654556544, true⟩), (⟨124943364868135171061, 124943364868135174227, true⟩, ⟨271243378477, 271243378652, true⟩, ⟨12171774469742788, 12171774469742968, true⟩), (⟨71879937593024242748, 71879937593024244882, true⟩, ⟨379970774, 379970907, true⟩, ⟨502083036398714, 502083036398873, true⟩), (⟨52071958464841288426, 52071958464841290206, true⟩, ⟨8810958, 8811077, true⟩, ⟨86073463486716, 86073463486852, true⟩), (⟨49705634008519570612, 49705634008519572382, true⟩, ⟨12072682, 12072784, true⟩, ⟨93413764429381, 93413764429510, true⟩), (⟨60700034799860155289, 60700034799860157484, true⟩, ⟨703267106, 703267197, true⟩, ⟨565073036223671, 565073036223785, true⟩), (⟨84836313222532214502, 84836313222532217537, true⟩, ⟨348690755833, 348690755919, true⟩, ⟨10153847630040084, 10153847630040199, true⟩), (⟨109626408274168676188, 109626408274168679832, true⟩, ⟨250348251296960, 250348251297037, true⟩, ⟨220430804102250312, 220430804102250435, true⟩), (⟨72529034676023340282, 72529034676023342640, true⟩, ⟨21027185565501915, 21027185565501990, true⟩, ⟨1361088942881881578, 1361088942881881815, true⟩)]
theorem r63_m : r63.main = true := main_blks 64 r63_L ⟨r63_b0, r63_b1, r63_b2, r63_b3, r63_b4, r63_b5, r63_b6, r63_b7, r63_b8, r63_b9, r63_b10, r63_b11, trivial⟩ rfl (by decide +kernel)
def r63_p3 : List ℤ × ℕ := ([-30858, 0, 458008, 0, 136926, 230261], 45)
theorem r63_d3 : r63.pre 3 r63_p3 = true := by decide +kernel
theorem r63_c3_0 : r63.cells 3 r63_p3 0 16 = true := by decide +kernel
theorem r63_c3_1 : r63.cells 3 r63_p3 16 16 = true := by decide +kernel
theorem r63_c3_2 : r63.cells 3 r63_p3 32 16 = true := by decide +kernel
theorem r63_c3_3 : r63.cells 3 r63_p3 48 16 = true := by decide +kernel
theorem r63_c3_4 : r63.cells 3 r63_p3 64 16 = true := by decide +kernel
theorem r63_c3_5 : r63.cells 3 r63_p3 80 16 = true := by decide +kernel
theorem r63_c3_6 : r63.cells 3 r63_p3 96 16 = true := by decide +kernel
def r63_p2 : List ℤ × ℕ := ([5114, -4540, 0, 0, 0, 2771], 18)
theorem r63_d2 : r63.pre 2 r63_p2 = true := by decide +kernel
theorem r63_c2_0 : r63.cells 2 r63_p2 0 24 = true := by decide +kernel
def r63_p1 : List ℤ × ℕ := ([160, 3289, 1068, 0, 0, 0], 17)
theorem r63_d1 : r63.pre 1 r63_p1 = true := by decide +kernel
theorem r63_c1_0 : r63.cells 1 r63_p1 0 24 = true := by decide +kernel
theorem r63_ok : r63.ok = true := ok_of r63_s r63_m (prices_cls 24 1 (by decide) r63_d1 ⟨trivial, r63_c1_0⟩ rfl (prices_cls 24 1 (by decide) r63_d2 ⟨trivial, r63_c2_0⟩ rfl (prices_cls 16 7 (by decide) r63_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r63_c3_0⟩, r63_c3_1⟩, r63_c3_2⟩, r63_c3_3⟩, r63_c3_4⟩, r63_c3_5⟩, r63_c3_6⟩ rfl (prices_nil))))

end Every.Band.Grid.K
