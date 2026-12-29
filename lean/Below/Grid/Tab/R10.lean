import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 20 -/
theorem r20_s : r20.side = true := by decide +kernel
theorem r20_b0 : r20.blk 0 64 = (⟨555282890699578524606, 555282890699578538133, true⟩, ⟨2845946108200682, 2845946108201170, true⟩, ⟨331391922077133942, 331391922077134181, true⟩) := by decide +kernel
theorem r20_b1 : r20.blk 64 64 = (⟨2843129547799726235, 2843129547799726748, true⟩, ⟨0, 137, true⟩, ⟨14117861067, 14117861246, true⟩) := by decide +kernel
theorem r20_b2 : r20.blk 128 64 = (⟨1926211321769731, 1926211321769900, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r20_b3 : r20.blk 192 64 = (⟨8689580746524615, 8689580746524757, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r20_b4 : r20.blk 256 64 = (⟨2658639678846738375, 2658639678846738908, true⟩, ⟨32546683, 32546749, true⟩, ⟨9966930257737, 9966930257821, true⟩) := by decide +kernel
def r20_L : List I3 := [(⟨555282890699578524606, 555282890699578538133, true⟩, ⟨2845946108200682, 2845946108201170, true⟩, ⟨331391922077133942, 331391922077134181, true⟩), (⟨2843129547799726235, 2843129547799726748, true⟩, ⟨0, 137, true⟩, ⟨14117861067, 14117861246, true⟩), (⟨1926211321769731, 1926211321769900, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨8689580746524615, 8689580746524757, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨2658639678846738375, 2658639678846738908, true⟩, ⟨32546683, 32546749, true⟩, ⟨9966930257737, 9966930257821, true⟩)]
theorem r20_m : r20.main = true := main_blks 64 r20_L ⟨r20_b0, r20_b1, r20_b2, r20_b3, r20_b4, trivial⟩ rfl (by decide +kernel)
def r20_p4 : List ℤ × ℕ := ([1565, 19592, 0, 23645, 0, 0], 359)
theorem r20_d4 : r20.pre 4 r20_p4 = true := by decide +kernel
theorem r20_c4_0 : r20.cells 4 r20_p4 0 24 = true := by decide +kernel
def r20_p3 : List ℤ × ℕ := ([13801, 238537, 0, 303601, 0, 0], 40)
theorem r20_d3 : r20.pre 3 r20_p3 = true := by decide +kernel
theorem r20_c3_0 : r20.cells 3 r20_p3 0 16 = true := by decide +kernel
theorem r20_c3_1 : r20.cells 3 r20_p3 16 16 = true := by decide +kernel
theorem r20_c3_2 : r20.cells 3 r20_p3 32 16 = true := by decide +kernel
theorem r20_c3_3 : r20.cells 3 r20_p3 48 16 = true := by decide +kernel
def r20_p2 : List ℤ × ℕ := ([2807, 0, -1853, 0, 0, 0], 60)
theorem r20_d2 : r20.pre 2 r20_p2 = true := by decide +kernel
theorem r20_c2_0 : r20.cells 2 r20_p2 0 24 = true := by decide +kernel
def r20_p1 : List ℤ × ℕ := ([162, 4999, 0, 0, 0, 0], 1)
theorem r20_d1 : r20.pre 1 r20_p1 = true := by decide +kernel
theorem r20_c1_0 : r20.cells 1 r20_p1 0 24 = true := by decide +kernel
theorem r20_ok : r20.ok = true := ok_of r20_s r20_m (prices_cls 24 1 (by decide) r20_d1 ⟨trivial, r20_c1_0⟩ rfl (prices_cls 24 1 (by decide) r20_d2 ⟨trivial, r20_c2_0⟩ rfl (prices_cls 16 4 (by decide) r20_d3 ⟨⟨⟨⟨trivial, r20_c3_0⟩, r20_c3_1⟩, r20_c3_2⟩, r20_c3_3⟩ rfl (prices_cls 24 1 (by decide) r20_d4 ⟨trivial, r20_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 21 -/
theorem r21_s : r21.side = true := by decide +kernel
theorem r21_b0 : r21.blk 0 64 = (⟨701895573076904625903, 701895573076904641182, true⟩, ⟨224617648998336, 224617648998511, true⟩, ⟨61350201853607384, 61350201853607469, true⟩) := by decide +kernel
theorem r21_b1 : r21.blk 64 64 = (⟨29594801704893907061, 29594801704893909562, true⟩, ⟨2591254844, 2591255062, true⟩, ⟨499684935040622, 499684935040842, true⟩) := by decide +kernel
theorem r21_b2 : r21.blk 128 64 = (⟨624282685562334773, 624282685562335046, true⟩, ⟨0, 64, true⟩, ⟨26050, 26199, true⟩) := by decide +kernel
theorem r21_b3 : r21.blk 192 64 = (⟨1083261354174157570, 1083261354174157906, true⟩, ⟨0, 64, true⟩, ⟨7489346, 7489461, true⟩) := by decide +kernel
theorem r21_b4 : r21.blk 256 64 = (⟨15763403991093416915, 15763403991093418680, true⟩, ⟨1098440215361, 1098440215431, true⟩, ⟨3114988442197324, 3114988442197416, true⟩) := by decide +kernel
def r21_L : List I3 := [(⟨701895573076904625903, 701895573076904641182, true⟩, ⟨224617648998336, 224617648998511, true⟩, ⟨61350201853607384, 61350201853607469, true⟩), (⟨29594801704893907061, 29594801704893909562, true⟩, ⟨2591254844, 2591255062, true⟩, ⟨499684935040622, 499684935040842, true⟩), (⟨624282685562334773, 624282685562335046, true⟩, ⟨0, 64, true⟩, ⟨26050, 26199, true⟩), (⟨1083261354174157570, 1083261354174157906, true⟩, ⟨0, 64, true⟩, ⟨7489346, 7489461, true⟩), (⟨15763403991093416915, 15763403991093418680, true⟩, ⟨1098440215361, 1098440215431, true⟩, ⟨3114988442197324, 3114988442197416, true⟩)]
theorem r21_m : r21.main = true := main_blks 64 r21_L ⟨r21_b0, r21_b1, r21_b2, r21_b3, r21_b4, trivial⟩ rfl (by decide +kernel)
def r21_p4 : List ℤ × ℕ := ([-183, 0, 25321, 5106, 5998, 6101], 1879)
theorem r21_d4 : r21.pre 4 r21_p4 = true := by decide +kernel
theorem r21_c4_0 : r21.cells 4 r21_p4 0 24 = true := by decide +kernel
def r21_p3 : List ℤ × ℕ := ([-11404, 0, 340535, 153788, 77204, 155684], 2)
theorem r21_d3 : r21.pre 3 r21_p3 = true := by decide +kernel
theorem r21_c3_0 : r21.cells 3 r21_p3 0 16 = true := by decide +kernel
theorem r21_c3_1 : r21.cells 3 r21_p3 16 16 = true := by decide +kernel
theorem r21_c3_2 : r21.cells 3 r21_p3 32 16 = true := by decide +kernel
theorem r21_c3_3 : r21.cells 3 r21_p3 48 16 = true := by decide +kernel
def r21_p2 : List ℤ × ℕ := ([2316, -1580, 0, 0, 319, 0], 1)
theorem r21_d2 : r21.pre 2 r21_p2 = true := by decide +kernel
theorem r21_c2_0 : r21.cells 2 r21_p2 0 24 = true := by decide +kernel
def r21_p1 : List ℤ × ℕ := ([67, 3710, 0, 0, 0, 0], 38)
theorem r21_d1 : r21.pre 1 r21_p1 = true := by decide +kernel
theorem r21_c1_0 : r21.cells 1 r21_p1 0 24 = true := by decide +kernel
theorem r21_ok : r21.ok = true := ok_of r21_s r21_m (prices_cls 24 1 (by decide) r21_d1 ⟨trivial, r21_c1_0⟩ rfl (prices_cls 24 1 (by decide) r21_d2 ⟨trivial, r21_c2_0⟩ rfl (prices_cls 16 4 (by decide) r21_d3 ⟨⟨⟨⟨trivial, r21_c3_0⟩, r21_c3_1⟩, r21_c3_2⟩, r21_c3_3⟩ rfl (prices_cls 24 1 (by decide) r21_d4 ⟨trivial, r21_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
