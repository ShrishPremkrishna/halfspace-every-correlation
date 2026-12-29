import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 46 -/
theorem r46_s : r46.side = true := by decide +kernel
theorem r46_b0 : r46.blk 0 64 = (⟨1034031823291987123685, 1034031823291987139050, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r46_b1 : r46.blk 64 64 = (⟨412353908831324411786, 412353908831324421716, true⟩, ⟨45338311232634918, 45338311232635246, true⟩, ⟨765744435784377905, 765744435784378118, true⟩) := by decide +kernel
theorem r46_b2 : r46.blk 128 64 = (⟨108726370267896324145, 108726370267896328765, true⟩, ⟨764932712506, 764932712739, true⟩, ⟨14628931680394434, 14628931680394633, true⟩) := by decide +kernel
theorem r46_b3 : r46.blk 192 64 = (⟨33226939141107190616, 33226939141107192676, true⟩, ⟨552965, 553102, true⟩, ⟨13247848296924, 13247848297089, true⟩) := by decide +kernel
theorem r46_b4 : r46.blk 256 64 = (⟨17576508520164537047, 17576508520164538394, true⟩, ⟨15, 121, true⟩, ⟨223415303933, 223415304076, true⟩) := by decide +kernel
theorem r46_b5 : r46.blk 320 64 = (⟨22395500203784234526, 22395500203784236178, true⟩, ⟨36246, 36341, true⟩, ⟨3018751727152, 3018751727271, true⟩) := by decide +kernel
theorem r46_b6 : r46.blk 384 64 = (⟨49191350599718046839, 49191350599718049801, true⟩, ⟨27478160382, 27478160467, true⟩, ⟨1818599387577009, 1818599387577116, true⟩) := by decide +kernel
theorem r46_b7 : r46.blk 448 64 = (⟨62807904045331852906, 62807904045331855941, true⟩, ⟨1726711985923139, 1726711985923215, true⟩, ⟨281796264913196535, 281796264913196681, true⟩) := by decide +kernel
def r46_L : List I3 := [(⟨1034031823291987123685, 1034031823291987139050, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨412353908831324411786, 412353908831324421716, true⟩, ⟨45338311232634918, 45338311232635246, true⟩, ⟨765744435784377905, 765744435784378118, true⟩), (⟨108726370267896324145, 108726370267896328765, true⟩, ⟨764932712506, 764932712739, true⟩, ⟨14628931680394434, 14628931680394633, true⟩), (⟨33226939141107190616, 33226939141107192676, true⟩, ⟨552965, 553102, true⟩, ⟨13247848296924, 13247848297089, true⟩), (⟨17576508520164537047, 17576508520164538394, true⟩, ⟨15, 121, true⟩, ⟨223415303933, 223415304076, true⟩), (⟨22395500203784234526, 22395500203784236178, true⟩, ⟨36246, 36341, true⟩, ⟨3018751727152, 3018751727271, true⟩), (⟨49191350599718046839, 49191350599718049801, true⟩, ⟨27478160382, 27478160467, true⟩, ⟨1818599387577009, 1818599387577116, true⟩), (⟨62807904045331852906, 62807904045331855941, true⟩, ⟨1726711985923139, 1726711985923215, true⟩, ⟨281796264913196535, 281796264913196681, true⟩)]
theorem r46_m : r46.main = true := main_blks 64 r46_L ⟨r46_b0, r46_b1, r46_b2, r46_b3, r46_b4, r46_b5, r46_b6, r46_b7, trivial⟩ rfl (by decide +kernel)
def r46_p3 : List ℤ × ℕ := ([-31199, 0, 281013, 101692, 88355, 106879], 25)
theorem r46_d3 : r46.pre 3 r46_p3 = true := by decide +kernel
theorem r46_c3_0 : r46.cells 3 r46_p3 0 16 = true := by decide +kernel
theorem r46_c3_1 : r46.cells 3 r46_p3 16 16 = true := by decide +kernel
theorem r46_c3_2 : r46.cells 3 r46_p3 32 16 = true := by decide +kernel
theorem r46_c3_3 : r46.cells 3 r46_p3 48 16 = true := by decide +kernel
theorem r46_c3_4 : r46.cells 3 r46_p3 64 16 = true := by decide +kernel
theorem r46_c3_5 : r46.cells 3 r46_p3 80 16 = true := by decide +kernel
theorem r46_c3_6 : r46.cells 3 r46_p3 96 16 = true := by decide +kernel
def r46_p2 : List ℤ × ℕ := ([3513, -1212, -1639, 0, 202, 0], 112)
theorem r46_d2 : r46.pre 2 r46_p2 = true := by decide +kernel
theorem r46_c2_0 : r46.cells 2 r46_p2 0 24 = true := by decide +kernel
def r46_p1 : List ℤ × ℕ := ([0, 4324, 0, 0, 0, 0], 17)
theorem r46_d1 : r46.pre 1 r46_p1 = true := by decide +kernel
theorem r46_c1_0 : r46.cells 1 r46_p1 0 24 = true := by decide +kernel
theorem r46_ok : r46.ok = true := ok_of r46_s r46_m (prices_cls 24 1 (by decide) r46_d1 ⟨trivial, r46_c1_0⟩ rfl (prices_cls 24 1 (by decide) r46_d2 ⟨trivial, r46_c2_0⟩ rfl (prices_cls 16 7 (by decide) r46_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r46_c3_0⟩, r46_c3_1⟩, r46_c3_2⟩, r46_c3_3⟩, r46_c3_4⟩, r46_c3_5⟩, r46_c3_6⟩ rfl (prices_nil))))

/-! ## Row 47 -/
theorem r47_s : r47.side = true := by decide +kernel
theorem r47_b0 : r47.blk 0 64 = (⟨1004085357611728819857, 1004085357611728834052, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r47_b1 : r47.blk 64 64 = (⟨351918311238229361275, 351918311238229368870, true⟩, ⟨48697181185151252, 48697181185151672, true⟩, ⟨761003089385978722, 761003089385978949, true⟩) := by decide +kernel
theorem r47_b2 : r47.blk 128 64 = (⟨77431039195807753100, 77431039195807755878, true⟩, ⟨44374113808, 44374114040, true⟩, ⟨3348110631376144, 3348110631376350, true⟩) := by decide +kernel
theorem r47_b3 : r47.blk 192 64 = (⟨17183323441811002820, 17183323441811003812, true⟩, ⟨740, 841, true⟩, ⟨448560732146, 448560732310, true⟩) := by decide +kernel
theorem r47_b4 : r47.blk 256 64 = (⟨8141251692315493157, 8141251692315493785, true⟩, ⟨0, 64, true⟩, ⟨3142815085, 3142815223, true⟩) := by decide +kernel
theorem r47_b5 : r47.blk 320 64 = (⟨11358384221028191820, 11358384221028192640, true⟩, ⟨28, 97, true⟩, ⟨90029831961, 90029832078, true⟩) := by decide +kernel
theorem r47_b6 : r47.blk 384 64 = (⟨31413853841909128958, 31413853841909130810, true⟩, ⟨539262739, 539262824, true⟩, ⟨229874810551570, 229874810551686, true⟩) := by decide +kernel
theorem r47_b7 : r47.blk 448 64 = (⟨50009728389780429991, 50009728389780432456, true⟩, ⟨400484393724307, 400484393724381, true⟩, ⟨116940088460638859, 116940088460638977, true⟩) := by decide +kernel
def r47_L : List I3 := [(⟨1004085357611728819857, 1004085357611728834052, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨351918311238229361275, 351918311238229368870, true⟩, ⟨48697181185151252, 48697181185151672, true⟩, ⟨761003089385978722, 761003089385978949, true⟩), (⟨77431039195807753100, 77431039195807755878, true⟩, ⟨44374113808, 44374114040, true⟩, ⟨3348110631376144, 3348110631376350, true⟩), (⟨17183323441811002820, 17183323441811003812, true⟩, ⟨740, 841, true⟩, ⟨448560732146, 448560732310, true⟩), (⟨8141251692315493157, 8141251692315493785, true⟩, ⟨0, 64, true⟩, ⟨3142815085, 3142815223, true⟩), (⟨11358384221028191820, 11358384221028192640, true⟩, ⟨28, 97, true⟩, ⟨90029831961, 90029832078, true⟩), (⟨31413853841909128958, 31413853841909130810, true⟩, ⟨539262739, 539262824, true⟩, ⟨229874810551570, 229874810551686, true⟩), (⟨50009728389780429991, 50009728389780432456, true⟩, ⟨400484393724307, 400484393724381, true⟩, ⟨116940088460638859, 116940088460638977, true⟩)]
theorem r47_m : r47.main = true := main_blks 64 r47_L ⟨r47_b0, r47_b1, r47_b2, r47_b3, r47_b4, r47_b5, r47_b6, r47_b7, trivial⟩ rfl (by decide +kernel)
def r47_p3 : List ℤ × ℕ := ([-7067, 0, 233058, 137407, 79614, 42186], 549)
theorem r47_d3 : r47.pre 3 r47_p3 = true := by decide +kernel
theorem r47_c3_0 : r47.cells 3 r47_p3 0 16 = true := by decide +kernel
theorem r47_c3_1 : r47.cells 3 r47_p3 16 16 = true := by decide +kernel
theorem r47_c3_2 : r47.cells 3 r47_p3 32 16 = true := by decide +kernel
theorem r47_c3_3 : r47.cells 3 r47_p3 48 16 = true := by decide +kernel
theorem r47_c3_4 : r47.cells 3 r47_p3 64 16 = true := by decide +kernel
theorem r47_c3_5 : r47.cells 3 r47_p3 80 16 = true := by decide +kernel
theorem r47_c3_6 : r47.cells 3 r47_p3 96 16 = true := by decide +kernel
def r47_p2 : List ℤ × ℕ := ([3327, -681, -1805, 0, 0, 0], 77)
theorem r47_d2 : r47.pre 2 r47_p2 = true := by decide +kernel
theorem r47_c2_0 : r47.cells 2 r47_p2 0 24 = true := by decide +kernel
def r47_p1 : List ℤ × ℕ := ([0, 4383, 0, 0, 0, 0], 1)
theorem r47_d1 : r47.pre 1 r47_p1 = true := by decide +kernel
theorem r47_c1_0 : r47.cells 1 r47_p1 0 24 = true := by decide +kernel
theorem r47_ok : r47.ok = true := ok_of r47_s r47_m (prices_cls 24 1 (by decide) r47_d1 ⟨trivial, r47_c1_0⟩ rfl (prices_cls 24 1 (by decide) r47_d2 ⟨trivial, r47_c2_0⟩ rfl (prices_cls 16 7 (by decide) r47_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r47_c3_0⟩, r47_c3_1⟩, r47_c3_2⟩, r47_c3_3⟩, r47_c3_4⟩, r47_c3_5⟩, r47_c3_6⟩ rfl (prices_nil))))

end Every.Band.Grid.K
