import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 22 -/
theorem r22_s : r22.side = true := by decide +kernel
theorem r22_b0 : r22.blk 0 64 = (⟨627060788173197500227, 627060788173197512572, true⟩, ⟨268209093088248, 268209093088513, true⟩, ⟨55260481611939047, 55260481611939169, true⟩) := by decide +kernel
theorem r22_b1 : r22.blk 64 64 = (⟨13986995278968256866, 13986995278968257993, true⟩, ⟨3018862, 3019044, true⟩, ⟨15570129357089, 15570129357308, true⟩) := by decide +kernel
theorem r22_b2 : r22.blk 128 64 = (⟨133190798900680667, 133190798900680848, true⟩, ⟨0, 64, true⟩, ⟨2, 74, true⟩) := by decide +kernel
theorem r22_b3 : r22.blk 192 64 = (⟨292297333963128994, 292297333963129172, true⟩, ⟨0, 64, true⟩, ⟨14155, 14238, true⟩) := by decide +kernel
theorem r22_b4 : r22.blk 256 64 = (⟨9423904290737475020, 9423904290737476085, true⟩, ⟨65288057686, 65288057754, true⟩, ⟨638898232601377, 638898232601479, true⟩) := by decide +kernel
def r22_L : List I3 := [(⟨627060788173197500227, 627060788173197512572, true⟩, ⟨268209093088248, 268209093088513, true⟩, ⟨55260481611939047, 55260481611939169, true⟩), (⟨13986995278968256866, 13986995278968257993, true⟩, ⟨3018862, 3019044, true⟩, ⟨15570129357089, 15570129357308, true⟩), (⟨133190798900680667, 133190798900680848, true⟩, ⟨0, 64, true⟩, ⟨2, 74, true⟩), (⟨292297333963128994, 292297333963129172, true⟩, ⟨0, 64, true⟩, ⟨14155, 14238, true⟩), (⟨9423904290737475020, 9423904290737476085, true⟩, ⟨65288057686, 65288057754, true⟩, ⟨638898232601377, 638898232601479, true⟩)]
theorem r22_m : r22.main = true := main_blks 64 r22_L ⟨r22_b0, r22_b1, r22_b2, r22_b3, r22_b4, trivial⟩ rfl (by decide +kernel)
def r22_p4 : List ℤ × ℕ := ([0, 57, 25648, 8028, 5209, 3936], 2809)
theorem r22_d4 : r22.pre 4 r22_p4 = true := by decide +kernel
theorem r22_c4_0 : r22.cells 4 r22_p4 0 24 = true := by decide +kernel
def r22_p3 : List ℤ × ℕ := ([-9393, 0, 288238, 147795, 55667, 128273], 12)
theorem r22_d3 : r22.pre 3 r22_p3 = true := by decide +kernel
theorem r22_c3_0 : r22.cells 3 r22_p3 0 16 = true := by decide +kernel
theorem r22_c3_1 : r22.cells 3 r22_p3 16 16 = true := by decide +kernel
theorem r22_c3_2 : r22.cells 3 r22_p3 32 16 = true := by decide +kernel
theorem r22_c3_3 : r22.cells 3 r22_p3 48 16 = true := by decide +kernel
def r22_p2 : List ℤ × ℕ := ([1970, -570, -697, 0, 0, 0], 156)
theorem r22_d2 : r22.pre 2 r22_p2 = true := by decide +kernel
theorem r22_c2_0 : r22.cells 2 r22_p2 0 24 = true := by decide +kernel
def r22_p1 : List ℤ × ℕ := ([86, 3708, 0, 0, 0, 0], 1)
theorem r22_d1 : r22.pre 1 r22_p1 = true := by decide +kernel
theorem r22_c1_0 : r22.cells 1 r22_p1 0 24 = true := by decide +kernel
theorem r22_ok : r22.ok = true := ok_of r22_s r22_m (prices_cls 24 1 (by decide) r22_d1 ⟨trivial, r22_c1_0⟩ rfl (prices_cls 24 1 (by decide) r22_d2 ⟨trivial, r22_c2_0⟩ rfl (prices_cls 16 4 (by decide) r22_d3 ⟨⟨⟨⟨trivial, r22_c3_0⟩, r22_c3_1⟩, r22_c3_2⟩, r22_c3_3⟩ rfl (prices_cls 24 1 (by decide) r22_d4 ⟨trivial, r22_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 23 -/
theorem r23_s : r23.side = true := by decide +kernel
theorem r23_b0 : r23.blk 0 64 = (⟨737815358283941040180, 737815358283941055185, true⟩, ⟨652441486606894, 652441486607040, true⟩, ⟨35849184058954927, 35849184058954975, true⟩) := by decide +kernel
theorem r23_b1 : r23.blk 64 64 = (⟨46876475636009905752, 46876475636009908837, true⟩, ⟨104823769565, 104823769799, true⟩, ⟨3419549762960181, 3419549762960403, true⟩) := by decide +kernel
theorem r23_b2 : r23.blk 128 64 = (⟨1793924354958389032, 1793924354958389433, true⟩, ⟨0, 64, true⟩, ⟨5338980, 5339127, true⟩) := by decide +kernel
theorem r23_b3 : r23.blk 192 64 = (⟨2680780813887045747, 2680780813887046247, true⟩, ⟨0, 64, true⟩, ⟨544156080, 544156196, true⟩) := by decide +kernel
theorem r23_b4 : r23.blk 256 64 = (⟨22869454803792246901, 22869454803792249018, true⟩, ⟨7814397774964, 7814397775039, true⟩, ⟨9546092796251792, 9546092796251890, true⟩) := by decide +kernel
def r23_L : List I3 := [(⟨737815358283941040180, 737815358283941055185, true⟩, ⟨652441486606894, 652441486607040, true⟩, ⟨35849184058954927, 35849184058954975, true⟩), (⟨46876475636009905752, 46876475636009908837, true⟩, ⟨104823769565, 104823769799, true⟩, ⟨3419549762960181, 3419549762960403, true⟩), (⟨1793924354958389032, 1793924354958389433, true⟩, ⟨0, 64, true⟩, ⟨5338980, 5339127, true⟩), (⟨2680780813887045747, 2680780813887046247, true⟩, ⟨0, 64, true⟩, ⟨544156080, 544156196, true⟩), (⟨22869454803792246901, 22869454803792249018, true⟩, ⟨7814397774964, 7814397775039, true⟩, ⟨9546092796251792, 9546092796251890, true⟩)]
theorem r23_m : r23.main = true := main_blks 64 r23_L ⟨r23_b0, r23_b1, r23_b2, r23_b3, r23_b4, trivial⟩ rfl (by decide +kernel)
def r23_p4 : List ℤ × ℕ := ([-446, 0, 26645, 4595, 6808, 5532], 9)
theorem r23_d4 : r23.pre 4 r23_p4 = true := by decide +kernel
theorem r23_c4_0 : r23.cells 4 r23_p4 0 24 = true := by decide +kernel
def r23_p3 : List ℤ × ℕ := ([-14874, 0, 324737, 141977, 77455, 151764], 1)
theorem r23_d3 : r23.pre 3 r23_p3 = true := by decide +kernel
theorem r23_c3_0 : r23.cells 3 r23_p3 0 16 = true := by decide +kernel
theorem r23_c3_1 : r23.cells 3 r23_p3 16 16 = true := by decide +kernel
theorem r23_c3_2 : r23.cells 3 r23_p3 32 16 = true := by decide +kernel
theorem r23_c3_3 : r23.cells 3 r23_p3 48 16 = true := by decide +kernel
def r23_p2 : List ℤ × ℕ := ([2445, -1694, 0, 0, 392, 0], 19)
theorem r23_d2 : r23.pre 2 r23_p2 = true := by decide +kernel
theorem r23_c2_0 : r23.cells 2 r23_p2 0 24 = true := by decide +kernel
def r23_p1 : List ℤ × ℕ := ([21, 3841, 0, 0, 0, 0], 38)
theorem r23_d1 : r23.pre 1 r23_p1 = true := by decide +kernel
theorem r23_c1_0 : r23.cells 1 r23_p1 0 24 = true := by decide +kernel
theorem r23_ok : r23.ok = true := ok_of r23_s r23_m (prices_cls 24 1 (by decide) r23_d1 ⟨trivial, r23_c1_0⟩ rfl (prices_cls 24 1 (by decide) r23_d2 ⟨trivial, r23_c2_0⟩ rfl (prices_cls 16 4 (by decide) r23_d3 ⟨⟨⟨⟨trivial, r23_c3_0⟩, r23_c3_1⟩, r23_c3_2⟩, r23_c3_3⟩ rfl (prices_cls 24 1 (by decide) r23_d4 ⟨trivial, r23_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
