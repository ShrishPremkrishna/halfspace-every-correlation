import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 44 -/
theorem r44_s : r44.side = true := by decide +kernel
theorem r44_b0 : r44.blk 0 64 = (⟨1073967596911543994183, 1073967596911544008739, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r44_b1 : r44.blk 64 64 = (⟨508880233467320879911, 508880233467320889817, true⟩, ⟨33420225170174974, 33420225170175177, true⟩, ⟨668539033832492025, 668539033832492141, true⟩) := by decide +kernel
theorem r44_b2 : r44.blk 128 64 = (⟨160947787475560532219, 160947787475560537284, true⟩, ⟨39555323611623, 39555323611849, true⟩, ⟨111343628783969704, 111343628783969918, true⟩) := by decide +kernel
theorem r44_b3 : r44.blk 192 64 = (⟨53632972901335334458, 53632972901335336925, true⟩, ⟨66096157, 66096304, true⟩, ⟨156817156288622, 156817156288781, true⟩) := by decide +kernel
theorem r44_b4 : r44.blk 256 64 = (⟨30676155148486707865, 30676155148486709596, true⟩, ⟨29557, 29665, true⟩, ⟨4896766101187, 4896766101320, true⟩) := by decide +kernel
theorem r44_b5 : r44.blk 320 64 = (⟨36656241661711035949, 36656241661711037997, true⟩, ⟨5119216, 5119313, true⟩, ⟨39352276593290, 39352276593409, true⟩) := by decide +kernel
theorem r44_b6 : r44.blk 384 64 = (⟨68280250661030460686, 68280250661030464017, true⟩, ⟨485458901743, 485458901824, true⟩, ⟨8350584943896539, 8350584943896641, true⟩) := by decide +kernel
theorem r44_b7 : r44.blk 448 64 = (⟨74239072840265248744, 74239072840265251819, true⟩, ⟨5185822804354061, 5185822804354135, true⟩, ⟨551401286592493052, 551401286592493224, true⟩) := by decide +kernel
def r44_L : List I3 := [(⟨1073967596911543994183, 1073967596911544008739, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨508880233467320879911, 508880233467320889817, true⟩, ⟨33420225170174974, 33420225170175177, true⟩, ⟨668539033832492025, 668539033832492141, true⟩), (⟨160947787475560532219, 160947787475560537284, true⟩, ⟨39555323611623, 39555323611849, true⟩, ⟨111343628783969704, 111343628783969918, true⟩), (⟨53632972901335334458, 53632972901335336925, true⟩, ⟨66096157, 66096304, true⟩, ⟨156817156288622, 156817156288781, true⟩), (⟨30676155148486707865, 30676155148486709596, true⟩, ⟨29557, 29665, true⟩, ⟨4896766101187, 4896766101320, true⟩), (⟨36656241661711035949, 36656241661711037997, true⟩, ⟨5119216, 5119313, true⟩, ⟨39352276593290, 39352276593409, true⟩), (⟨68280250661030460686, 68280250661030464017, true⟩, ⟨485458901743, 485458901824, true⟩, ⟨8350584943896539, 8350584943896641, true⟩), (⟨74239072840265248744, 74239072840265251819, true⟩, ⟨5185822804354061, 5185822804354135, true⟩, ⟨551401286592493052, 551401286592493224, true⟩)]
theorem r44_m : r44.main = true := main_blks 64 r44_L ⟨r44_b0, r44_b1, r44_b2, r44_b3, r44_b4, r44_b5, r44_b6, r44_b7, trivial⟩ rfl (by decide +kernel)
def r44_p3 : List ℤ × ℕ := ([-28563, 0, 416854, 45097, 116154, 240957], 1)
theorem r44_d3 : r44.pre 3 r44_p3 = true := by decide +kernel
theorem r44_c3_0 : r44.cells 3 r44_p3 0 16 = true := by decide +kernel
theorem r44_c3_1 : r44.cells 3 r44_p3 16 16 = true := by decide +kernel
theorem r44_c3_2 : r44.cells 3 r44_p3 32 16 = true := by decide +kernel
theorem r44_c3_3 : r44.cells 3 r44_p3 48 16 = true := by decide +kernel
theorem r44_c3_4 : r44.cells 3 r44_p3 64 16 = true := by decide +kernel
theorem r44_c3_5 : r44.cells 3 r44_p3 80 16 = true := by decide +kernel
theorem r44_c3_6 : r44.cells 3 r44_p3 96 16 = true := by decide +kernel
def r44_p2 : List ℤ × ℕ := ([4532, -4009, 0, 0, 0, 2167], 69)
theorem r44_d2 : r44.pre 2 r44_p2 = true := by decide +kernel
theorem r44_c2_0 : r44.cells 2 r44_p2 0 24 = true := by decide +kernel
def r44_p1 : List ℤ × ℕ := ([25, 3840, 909, 0, 0, 0], 39)
theorem r44_d1 : r44.pre 1 r44_p1 = true := by decide +kernel
theorem r44_c1_0 : r44.cells 1 r44_p1 0 24 = true := by decide +kernel
theorem r44_ok : r44.ok = true := ok_of r44_s r44_m (prices_cls 24 1 (by decide) r44_d1 ⟨trivial, r44_c1_0⟩ rfl (prices_cls 24 1 (by decide) r44_d2 ⟨trivial, r44_c2_0⟩ rfl (prices_cls 16 7 (by decide) r44_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r44_c3_0⟩, r44_c3_1⟩, r44_c3_2⟩, r44_c3_3⟩, r44_c3_4⟩, r44_c3_5⟩, r44_c3_6⟩ rfl (prices_nil))))

/-! ## Row 45 -/
theorem r45_s : r45.side = true := by decide +kernel
theorem r45_b0 : r45.blk 0 64 = (⟨1033129945430798159435, 1033129945430798173375, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r45_b1 : r45.blk 64 64 = (⟨446436270208806849837, 446436270208806857721, true⟩, ⟨23227494053384868, 23227494053385130, true⟩, ⟨498860762777692833, 498860762777692954, true⟩) := by decide +kernel
theorem r45_b2 : r45.blk 128 64 = (⟨123043646011563619599, 123043646011563623011, true⟩, ⟨3050121205907, 3050121206146, true⟩, ⟨29425352665953334, 29425352665953539, true⟩) := by decide +kernel
theorem r45_b3 : r45.blk 192 64 = (⟨39853369166334188707, 39853369166334190313, true⟩, ⟨2003645, 2003791, true⟩, ⟨27798832934108, 27798832934270, true⟩) := by decide +kernel
theorem r45_b4 : r45.blk 256 64 = (⟨25385254352585017040, 25385254352585018271, true⟩, ⟨3395, 3505, true⟩, ⟨1691508456701, 1691508456839, true⟩) := by decide +kernel
theorem r45_b5 : r45.blk 320 64 = (⟨31237269015378740703, 31237269015378742196, true⟩, ⟨1023953, 1024049, true⟩, ⟨17062883022105, 17062883022213, true⟩) := by decide +kernel
theorem r45_b6 : r45.blk 384 64 = (⟨61370913013874868272, 61370913013874870919, true⟩, ⟨190656291248, 190656291326, true⟩, ⟨5077520292485251, 5077520292485358, true⟩) := by decide +kernel
theorem r45_b7 : r45.blk 448 64 = (⟨70303761158431811744, 70303761158431814435, true⟩, ⟨3612864195925048, 3612864195925118, true⟩, ⟨441883842323497512, 441883842323497671, true⟩) := by decide +kernel
def r45_L : List I3 := [(⟨1033129945430798159435, 1033129945430798173375, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨446436270208806849837, 446436270208806857721, true⟩, ⟨23227494053384868, 23227494053385130, true⟩, ⟨498860762777692833, 498860762777692954, true⟩), (⟨123043646011563619599, 123043646011563623011, true⟩, ⟨3050121205907, 3050121206146, true⟩, ⟨29425352665953334, 29425352665953539, true⟩), (⟨39853369166334188707, 39853369166334190313, true⟩, ⟨2003645, 2003791, true⟩, ⟨27798832934108, 27798832934270, true⟩), (⟨25385254352585017040, 25385254352585018271, true⟩, ⟨3395, 3505, true⟩, ⟨1691508456701, 1691508456839, true⟩), (⟨31237269015378740703, 31237269015378742196, true⟩, ⟨1023953, 1024049, true⟩, ⟨17062883022105, 17062883022213, true⟩), (⟨61370913013874868272, 61370913013874870919, true⟩, ⟨190656291248, 190656291326, true⟩, ⟨5077520292485251, 5077520292485358, true⟩), (⟨70303761158431811744, 70303761158431814435, true⟩, ⟨3612864195925048, 3612864195925118, true⟩, ⟨441883842323497512, 441883842323497671, true⟩)]
theorem r45_m : r45.main = true := main_blks 64 r45_L ⟨r45_b0, r45_b1, r45_b2, r45_b3, r45_b4, r45_b5, r45_b6, r45_b7, trivial⟩ rfl (by decide +kernel)
def r45_p3 : List ℤ × ℕ := ([-34935, 0, 365355, 80404, 115334, 153200], 1)
theorem r45_d3 : r45.pre 3 r45_p3 = true := by decide +kernel
theorem r45_c3_0 : r45.cells 3 r45_p3 0 16 = true := by decide +kernel
theorem r45_c3_1 : r45.cells 3 r45_p3 16 16 = true := by decide +kernel
theorem r45_c3_2 : r45.cells 3 r45_p3 32 16 = true := by decide +kernel
theorem r45_c3_3 : r45.cells 3 r45_p3 48 16 = true := by decide +kernel
theorem r45_c3_4 : r45.cells 3 r45_p3 64 16 = true := by decide +kernel
def r45_p2 : List ℤ × ℕ := ([3646, -2448, 0, 0, 505, 0], 1)
theorem r45_d2 : r45.pre 2 r45_p2 = true := by decide +kernel
theorem r45_c2_0 : r45.cells 2 r45_p2 0 24 = true := by decide +kernel
def r45_p1 : List ℤ × ℕ := ([33, 3530, 868, 0, 0, 0], 19)
theorem r45_d1 : r45.pre 1 r45_p1 = true := by decide +kernel
theorem r45_c1_0 : r45.cells 1 r45_p1 0 24 = true := by decide +kernel
theorem r45_ok : r45.ok = true := ok_of r45_s r45_m (prices_cls 24 1 (by decide) r45_d1 ⟨trivial, r45_c1_0⟩ rfl (prices_cls 24 1 (by decide) r45_d2 ⟨trivial, r45_c2_0⟩ rfl (prices_cls 16 5 (by decide) r45_d3 ⟨⟨⟨⟨⟨trivial, r45_c3_0⟩, r45_c3_1⟩, r45_c3_2⟩, r45_c3_3⟩, r45_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
