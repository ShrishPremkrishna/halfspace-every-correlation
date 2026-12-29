import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 38 -/
theorem r38_s : r38.side = true := by decide +kernel
theorem r38_b0 : r38.blk 0 64 = (⟨973997709910628241222, 973997709910628255977, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r38_b1 : r38.blk 64 64 = (⟨248556431038852895741, 248556431038852902613, true⟩, ⟨54287381681687005, 54287381681687585, true⟩, ⟨1032521303766766552, 1032521303766766890, true⟩) := by decide +kernel
theorem r38_b2 : r38.blk 128 64 = (⟨31026670301987205544, 31026670301987207249, true⟩, ⟨17605962, 17606166, true⟩, ⟨54579156192930, 54579156193135, true⟩) := by decide +kernel
theorem r38_b3 : r38.blk 192 64 = (⟨3888312623274792333, 3888312623274792787, true⟩, ⟨0, 64, true⟩, ⟨227296195, 227296360, true⟩) := by decide +kernel
theorem r38_b4 : r38.blk 256 64 = (⟨1421216671532685467, 1421216671532685753, true⟩, ⟨0, 64, true⟩, ⟨201243, 201379, true⟩) := by decide +kernel
theorem r38_b5 : r38.blk 320 64 = (⟨2456810823341790301, 2456810823341790674, true⟩, ⟨0, 64, true⟩, ⟨34949163, 34949275, true⟩) := by decide +kernel
theorem r38_b6 : r38.blk 384 64 = (⟨11583826516791606540, 11583826516791607583, true⟩, ⟨80380, 80449, true⟩, ⟨2345131180109, 2345131180206, true⟩) := by decide +kernel
theorem r38_b7 : r38.blk 448 64 = (⟨30238437697534804162, 30238437697534806224, true⟩, ⟨17149133454472, 17149133454545, true⟩, ⟨18419840771529029, 18419840771529125, true⟩) := by decide +kernel
def r38_L : List I3 := [(⟨973997709910628241222, 973997709910628255977, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨248556431038852895741, 248556431038852902613, true⟩, ⟨54287381681687005, 54287381681687585, true⟩, ⟨1032521303766766552, 1032521303766766890, true⟩), (⟨31026670301987205544, 31026670301987207249, true⟩, ⟨17605962, 17606166, true⟩, ⟨54579156192930, 54579156193135, true⟩), (⟨3888312623274792333, 3888312623274792787, true⟩, ⟨0, 64, true⟩, ⟨227296195, 227296360, true⟩), (⟨1421216671532685467, 1421216671532685753, true⟩, ⟨0, 64, true⟩, ⟨201243, 201379, true⟩), (⟨2456810823341790301, 2456810823341790674, true⟩, ⟨0, 64, true⟩, ⟨34949163, 34949275, true⟩), (⟨11583826516791606540, 11583826516791607583, true⟩, ⟨80380, 80449, true⟩, ⟨2345131180109, 2345131180206, true⟩), (⟨30238437697534804162, 30238437697534806224, true⟩, ⟨17149133454472, 17149133454545, true⟩, ⟨18419840771529029, 18419840771529125, true⟩)]
theorem r38_m : r38.main = true := main_blks 64 r38_L ⟨r38_b0, r38_b1, r38_b2, r38_b3, r38_b4, r38_b5, r38_b6, r38_b7, trivial⟩ rfl (by decide +kernel)
def r38_p3 : List ℤ × ℕ := ([20870, 146158, 0, 280855, 0, 0], 253)
theorem r38_d3 : r38.pre 3 r38_p3 = true := by decide +kernel
theorem r38_c3_0 : r38.cells 3 r38_p3 0 16 = true := by decide +kernel
theorem r38_c3_1 : r38.cells 3 r38_p3 16 16 = true := by decide +kernel
theorem r38_c3_2 : r38.cells 3 r38_p3 32 16 = true := by decide +kernel
theorem r38_c3_3 : r38.cells 3 r38_p3 48 16 = true := by decide +kernel
theorem r38_c3_4 : r38.cells 3 r38_p3 64 16 = true := by decide +kernel
def r38_p2 : List ℤ × ℕ := ([4335, 0, -4335, 0, 0, 0], 10)
theorem r38_d2 : r38.pre 2 r38_p2 = true := by decide +kernel
theorem r38_c2_0 : r38.cells 2 r38_p2 0 24 = true := by decide +kernel
def r38_p1 : List ℤ × ℕ := ([93, 4738, 0, 0, 0, 0], 36)
theorem r38_d1 : r38.pre 1 r38_p1 = true := by decide +kernel
theorem r38_c1_0 : r38.cells 1 r38_p1 0 24 = true := by decide +kernel
theorem r38_ok : r38.ok = true := ok_of r38_s r38_m (prices_cls 24 1 (by decide) r38_d1 ⟨trivial, r38_c1_0⟩ rfl (prices_cls 24 1 (by decide) r38_d2 ⟨trivial, r38_c2_0⟩ rfl (prices_cls 16 5 (by decide) r38_d3 ⟨⟨⟨⟨⟨trivial, r38_c3_0⟩, r38_c3_1⟩, r38_c3_2⟩, r38_c3_3⟩, r38_c3_4⟩ rfl (prices_nil))))

/-! ## Row 39 -/
theorem r39_s : r39.side = true := by decide +kernel
theorem r39_b0 : r39.blk 0 64 = (⟨1063260489760407390962, 1063260489760407405023, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r39_b1 : r39.blk 64 64 = (⟨473994590558434716319, 473994590558434724544, true⟩, ⟨20272982765696584, 20272982765696808, true⟩, ⟨537983137536628149, 537983137536628257, true⟩) := by decide +kernel
theorem r39_b2 : r39.blk 128 64 = (⟨135743070400725979867, 135743070400725983406, true⟩, ⟨8820564131731, 8820564131969, true⟩, ⟨50471321418086145, 50471321418086356, true⟩) := by decide +kernel
theorem r39_b3 : r39.blk 192 64 = (⟨41047097610996490591, 41047097610996492157, true⟩, ⟨4561649, 4561799, true⟩, ⟨39374243921132, 39374243921287, true⟩) := by decide +kernel
theorem r39_b4 : r39.blk 256 64 = (⟨22479476432072018487, 22479476432072019576, true⟩, ⟨908, 1016, true⟩, ⟨873741474151, 873741474285, true⟩) := by decide +kernel
theorem r39_b5 : r39.blk 320 64 = (⟨27837612696613580212, 27837612696613581580, true⟩, ⟨321741, 321835, true⟩, ⟨9358026509752, 9358026509873, true⟩) := by decide +kernel
theorem r39_b6 : r39.blk 384 64 = (⟨56839291318681920224, 56839291318681922775, true⟩, ⟨97390033802, 97390033887, true⟩, ⟨3554155073233544, 3554155073233650, true⟩) := by decide +kernel
theorem r39_b7 : r39.blk 448 64 = (⟨67606594875931680313, 67606594875931682979, true⟩, ⟨2792410608783181, 2792410608783263, true⟩, ⟨377547036119130498, 377547036119130645, true⟩) := by decide +kernel
def r39_L : List I3 := [(⟨1063260489760407390962, 1063260489760407405023, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨473994590558434716319, 473994590558434724544, true⟩, ⟨20272982765696584, 20272982765696808, true⟩, ⟨537983137536628149, 537983137536628257, true⟩), (⟨135743070400725979867, 135743070400725983406, true⟩, ⟨8820564131731, 8820564131969, true⟩, ⟨50471321418086145, 50471321418086356, true⟩), (⟨41047097610996490591, 41047097610996492157, true⟩, ⟨4561649, 4561799, true⟩, ⟨39374243921132, 39374243921287, true⟩), (⟨22479476432072018487, 22479476432072019576, true⟩, ⟨908, 1016, true⟩, ⟨873741474151, 873741474285, true⟩), (⟨27837612696613580212, 27837612696613581580, true⟩, ⟨321741, 321835, true⟩, ⟨9358026509752, 9358026509873, true⟩), (⟨56839291318681920224, 56839291318681922775, true⟩, ⟨97390033802, 97390033887, true⟩, ⟨3554155073233544, 3554155073233650, true⟩), (⟨67606594875931680313, 67606594875931682979, true⟩, ⟨2792410608783181, 2792410608783263, true⟩, ⟨377547036119130498, 377547036119130645, true⟩)]
theorem r39_m : r39.main = true := main_blks 64 r39_L ⟨r39_b0, r39_b1, r39_b2, r39_b3, r39_b4, r39_b5, r39_b6, r39_b7, trivial⟩ rfl (by decide +kernel)
def r39_p3 : List ℤ × ℕ := ([-26279, 0, 387798, 71384, 99914, 258609], 1)
theorem r39_d3 : r39.pre 3 r39_p3 = true := by decide +kernel
theorem r39_c3_0 : r39.cells 3 r39_p3 0 16 = true := by decide +kernel
theorem r39_c3_1 : r39.cells 3 r39_p3 16 16 = true := by decide +kernel
theorem r39_c3_2 : r39.cells 3 r39_p3 32 16 = true := by decide +kernel
theorem r39_c3_3 : r39.cells 3 r39_p3 48 16 = true := by decide +kernel
theorem r39_c3_4 : r39.cells 3 r39_p3 64 16 = true := by decide +kernel
def r39_p2 : List ℤ × ℕ := ([4486, -4603, 0, 0, 0, 3474], 1)
theorem r39_d2 : r39.pre 2 r39_p2 = true := by decide +kernel
theorem r39_c2_0 : r39.cells 2 r39_p2 0 24 = true := by decide +kernel
def r39_p1 : List ℤ × ℕ := ([56, 3684, 832, 0, 0, 0], 1)
theorem r39_d1 : r39.pre 1 r39_p1 = true := by decide +kernel
theorem r39_c1_0 : r39.cells 1 r39_p1 0 24 = true := by decide +kernel
theorem r39_ok : r39.ok = true := ok_of r39_s r39_m (prices_cls 24 1 (by decide) r39_d1 ⟨trivial, r39_c1_0⟩ rfl (prices_cls 24 1 (by decide) r39_d2 ⟨trivial, r39_c2_0⟩ rfl (prices_cls 16 5 (by decide) r39_d3 ⟨⟨⟨⟨⟨trivial, r39_c3_0⟩, r39_c3_1⟩, r39_c3_2⟩, r39_c3_3⟩, r39_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
