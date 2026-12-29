import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 34 -/
theorem r34_s : r34.side = true := by decide +kernel
theorem r34_b0 : r34.blk 0 64 = (⟨1051106584867462940007, 1051106584867462954629, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r34_b1 : r34.blk 64 64 = (⟨437393284662630156790, 437393284662630164674, true⟩, ⟨14542275746031929, 14542275746032180, true⟩, ⟨361922172625614410, 361922172625614526, true⟩) := by decide +kernel
theorem r34_b2 : r34.blk 128 64 = (⟨111789402387137211250, 111789402387137214496, true⟩, ⟨1591712442656, 1591712442899, true⟩, ⟨20532979179490789, 20532979179490991, true⟩) := by decide +kernel
theorem r34_b3 : r34.blk 192 64 = (⟨30225920129745933219, 30225920129745934529, true⟩, ⟨215018, 215165, true⟩, ⟨8139387259507, 8139387259669, true⟩) := by decide +kernel
theorem r34_b4 : r34.blk 256 64 = (⟨15741008169650993982, 15741008169650994857, true⟩, ⟨0, 70, true⟩, ⟨121241504420, 121241504557, true⟩) := by decide +kernel
theorem r34_b5 : r34.blk 320 64 = (⟨20316310079481671127, 20316310079481672247, true⟩, ⟨13627, 13716, true⟩, ⟨1820473426555, 1820473426676, true⟩) := by decide +kernel
theorem r34_b6 : r34.blk 384 64 = (⟨46114033920205857744, 46114033920205860015, true⟩, ⟨15606453178, 15606453256, true⟩, ⟨1348827307850020, 1348827307850127, true⟩) := by decide +kernel
theorem r34_b7 : r34.blk 448 64 = (⟨60776260854173414608, 60776260854173417175, true⟩, ⟨1395274930877980, 1395274930878053, true⟩, ⟨247641286694209758, 247641286694209888, true⟩) := by decide +kernel
def r34_L : List I3 := [(⟨1051106584867462940007, 1051106584867462954629, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨437393284662630156790, 437393284662630164674, true⟩, ⟨14542275746031929, 14542275746032180, true⟩, ⟨361922172625614410, 361922172625614526, true⟩), (⟨111789402387137211250, 111789402387137214496, true⟩, ⟨1591712442656, 1591712442899, true⟩, ⟨20532979179490789, 20532979179490991, true⟩), (⟨30225920129745933219, 30225920129745934529, true⟩, ⟨215018, 215165, true⟩, ⟨8139387259507, 8139387259669, true⟩), (⟨15741008169650993982, 15741008169650994857, true⟩, ⟨0, 70, true⟩, ⟨121241504420, 121241504557, true⟩), (⟨20316310079481671127, 20316310079481672247, true⟩, ⟨13627, 13716, true⟩, ⟨1820473426555, 1820473426676, true⟩), (⟨46114033920205857744, 46114033920205860015, true⟩, ⟨15606453178, 15606453256, true⟩, ⟨1348827307850020, 1348827307850127, true⟩), (⟨60776260854173414608, 60776260854173417175, true⟩, ⟨1395274930877980, 1395274930878053, true⟩, ⟨247641286694209758, 247641286694209888, true⟩)]
theorem r34_m : r34.main = true := main_blks 64 r34_L ⟨r34_b0, r34_b1, r34_b2, r34_b3, r34_b4, r34_b5, r34_b6, r34_b7, trivial⟩ rfl (by decide +kernel)
def r34_p3 : List ℤ × ℕ := ([-24409, 0, 377514, 83237, 95695, 251587], 74)
theorem r34_d3 : r34.pre 3 r34_p3 = true := by decide +kernel
theorem r34_c3_0 : r34.cells 3 r34_p3 0 16 = true := by decide +kernel
theorem r34_c3_1 : r34.cells 3 r34_p3 16 16 = true := by decide +kernel
theorem r34_c3_2 : r34.cells 3 r34_p3 32 16 = true := by decide +kernel
theorem r34_c3_3 : r34.cells 3 r34_p3 48 16 = true := by decide +kernel
theorem r34_c3_4 : r34.cells 3 r34_p3 64 16 = true := by decide +kernel
def r34_p2 : List ℤ × ℕ := ([4120, -4191, 0, 0, 0, 2860], 8)
theorem r34_d2 : r34.pre 2 r34_p2 = true := by decide +kernel
theorem r34_c2_0 : r34.cells 2 r34_p2 0 24 = true := by decide +kernel
def r34_p1 : List ℤ × ℕ := ([62, 3579, 848, 0, 0, 0], 1)
theorem r34_d1 : r34.pre 1 r34_p1 = true := by decide +kernel
theorem r34_c1_0 : r34.cells 1 r34_p1 0 24 = true := by decide +kernel
theorem r34_ok : r34.ok = true := ok_of r34_s r34_m (prices_cls 24 1 (by decide) r34_d1 ⟨trivial, r34_c1_0⟩ rfl (prices_cls 24 1 (by decide) r34_d2 ⟨trivial, r34_c2_0⟩ rfl (prices_cls 16 5 (by decide) r34_d3 ⟨⟨⟨⟨⟨trivial, r34_c3_0⟩, r34_c3_1⟩, r34_c3_2⟩, r34_c3_3⟩, r34_c3_4⟩ rfl (prices_nil))))

/-! ## Row 35 -/
theorem r35_s : r35.side = true := by decide +kernel
theorem r35_b0 : r35.blk 0 64 = (⟨1031234404341118836427, 1031234404341118850973, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r35_b1 : r35.blk 64 64 = (⟨393146992666448989735, 393146992666448997480, true⟩, ⟨13737905046169347, 13737905046169649, true⟩, ⟨410758653351936298, 410758653351936447, true⟩) := by decide +kernel
theorem r35_b2 : r35.blk 128 64 = (⟨90684803386488583004, 90684803386488585963, true⟩, ⟨202300424729, 202300424963, true⟩, ⟨7102946226225420, 7102946226225629, true⟩) := by decide +kernel
theorem r35_b3 : r35.blk 192 64 = (⟨24980886033880205639, 24980886033880206858, true⟩, ⟨17686, 17833, true⟩, ⟨2425255740858, 2425255741012, true⟩) := by decide +kernel
theorem r35_b4 : r35.blk 256 64 = (⟨14760201497706051176, 14760201497706052059, true⟩, ⟨0, 64, true⟩, ⟨84095745243, 84095745381, true⟩) := by decide +kernel
theorem r35_b5 : r35.blk 320 64 = (⟨19261009254229105848, 19261009254229106973, true⟩, ⟨7973, 8057, true⟩, ⟨1380548032079, 1380548032198, true⟩) := by decide +kernel
theorem r35_b6 : r35.blk 384 64 = (⟨44513192871629783732, 44513192871629785977, true⟩, ⟨11452870721, 11452870803, true⟩, ⟨1145631259649593, 1145631259649704, true⟩) := by decide +kernel
theorem r35_b7 : r35.blk 448 64 = (⟨59693524678547691745, 59693524678547694335, true⟩, ⟨1242278024328235, 1242278024328311, true⟩, ⟨230834855210160068, 230834855210160195, true⟩) := by decide +kernel
def r35_L : List I3 := [(⟨1031234404341118836427, 1031234404341118850973, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨393146992666448989735, 393146992666448997480, true⟩, ⟨13737905046169347, 13737905046169649, true⟩, ⟨410758653351936298, 410758653351936447, true⟩), (⟨90684803386488583004, 90684803386488585963, true⟩, ⟨202300424729, 202300424963, true⟩, ⟨7102946226225420, 7102946226225629, true⟩), (⟨24980886033880205639, 24980886033880206858, true⟩, ⟨17686, 17833, true⟩, ⟨2425255740858, 2425255741012, true⟩), (⟨14760201497706051176, 14760201497706052059, true⟩, ⟨0, 64, true⟩, ⟨84095745243, 84095745381, true⟩), (⟨19261009254229105848, 19261009254229106973, true⟩, ⟨7973, 8057, true⟩, ⟨1380548032079, 1380548032198, true⟩), (⟨44513192871629783732, 44513192871629785977, true⟩, ⟨11452870721, 11452870803, true⟩, ⟨1145631259649593, 1145631259649704, true⟩), (⟨59693524678547691745, 59693524678547694335, true⟩, ⟨1242278024328235, 1242278024328311, true⟩, ⟨230834855210160068, 230834855210160195, true⟩)]
theorem r35_m : r35.main = true := main_blks 64 r35_L ⟨r35_b0, r35_b1, r35_b2, r35_b3, r35_b4, r35_b5, r35_b6, r35_b7, trivial⟩ rfl (by decide +kernel)
def r35_p3 : List ℤ × ℕ := ([-25536, 0, 312012, 90320, 95951, 124245], 430)
theorem r35_d3 : r35.pre 3 r35_p3 = true := by decide +kernel
theorem r35_c3_0 : r35.cells 3 r35_p3 0 16 = true := by decide +kernel
theorem r35_c3_1 : r35.cells 3 r35_p3 16 16 = true := by decide +kernel
theorem r35_c3_2 : r35.cells 3 r35_p3 32 16 = true := by decide +kernel
theorem r35_c3_3 : r35.cells 3 r35_p3 48 16 = true := by decide +kernel
theorem r35_c3_4 : r35.cells 3 r35_p3 64 16 = true := by decide +kernel
def r35_p2 : List ℤ × ℕ := ([3323, -2178, 0, 0, 384, 0], 76)
theorem r35_d2 : r35.pre 2 r35_p2 = true := by decide +kernel
theorem r35_c2_0 : r35.cells 2 r35_p2 0 24 = true := by decide +kernel
def r35_p1 : List ℤ × ℕ := ([13, 4025, 0, 0, 0, 0], 58)
theorem r35_d1 : r35.pre 1 r35_p1 = true := by decide +kernel
theorem r35_c1_0 : r35.cells 1 r35_p1 0 24 = true := by decide +kernel
theorem r35_ok : r35.ok = true := ok_of r35_s r35_m (prices_cls 24 1 (by decide) r35_d1 ⟨trivial, r35_c1_0⟩ rfl (prices_cls 24 1 (by decide) r35_d2 ⟨trivial, r35_c2_0⟩ rfl (prices_cls 16 5 (by decide) r35_d3 ⟨⟨⟨⟨⟨trivial, r35_c3_0⟩, r35_c3_1⟩, r35_c3_2⟩, r35_c3_3⟩, r35_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
