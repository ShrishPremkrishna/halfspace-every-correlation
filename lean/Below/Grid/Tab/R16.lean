import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 32 -/
theorem r32_s : r32.side = true := by decide +kernel
theorem r32_b0 : r32.blk 0 64 = (⟨1026676027924299713112, 1026676027924299727579, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r32_b1 : r32.blk 64 64 = (⟨357618173757125714976, 357618173757125722350, true⟩, ⟨10573190370623392, 10573190370623720, true⟩, ⟨315407898877673003, 315407898877673164, true⟩) := by decide +kernel
theorem r32_b2 : r32.blk 128 64 = (⟨71947120529086889803, 71947120529086892419, true⟩, ⟨25964240900, 25964241135, true⟩, ⟨2432466170050286, 2432466170050494, true⟩) := by decide +kernel
theorem r32_b3 : r32.blk 192 64 = (⟨17378024442973596309, 17378024442973597301, true⟩, ⟨437, 535, true⟩, ⟨371404791032, 371404791193, true⟩) := by decide +kernel
theorem r32_b4 : r32.blk 256 64 = (⟨9754184487284475038, 9754184487284475729, true⟩, ⟨0, 64, true⟩, ⟨8455903926, 8455904063, true⟩) := by decide +kernel
theorem r32_b5 : r32.blk 320 64 = (⟨13372129941764414432, 13372129941764415337, true⟩, ⟨190, 260, true⟩, ⟨208995747322, 208995747448, true⟩) := by decide +kernel
theorem r32_b6 : r32.blk 384 64 = (⟨34977899435026653045, 34977899435026655013, true⟩, ⟨1384664024, 1384664103, true⟩, ⟨376933322161851, 376933322161955, true⟩) := by decide +kernel
theorem r32_b7 : r32.blk 448 64 = (⟨52811677476237739231, 52811677476237741732, true⟩, ⟨566405389074338, 566405389074417, true⟩, ⟨143874148685361814, 143874148685361933, true⟩) := by decide +kernel
def r32_L : List I3 := [(⟨1026676027924299713112, 1026676027924299727579, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨357618173757125714976, 357618173757125722350, true⟩, ⟨10573190370623392, 10573190370623720, true⟩, ⟨315407898877673003, 315407898877673164, true⟩), (⟨71947120529086889803, 71947120529086892419, true⟩, ⟨25964240900, 25964241135, true⟩, ⟨2432466170050286, 2432466170050494, true⟩), (⟨17378024442973596309, 17378024442973597301, true⟩, ⟨437, 535, true⟩, ⟨371404791032, 371404791193, true⟩), (⟨9754184487284475038, 9754184487284475729, true⟩, ⟨0, 64, true⟩, ⟨8455903926, 8455904063, true⟩), (⟨13372129941764414432, 13372129941764415337, true⟩, ⟨190, 260, true⟩, ⟨208995747322, 208995747448, true⟩), (⟨34977899435026653045, 34977899435026655013, true⟩, ⟨1384664024, 1384664103, true⟩, ⟨376933322161851, 376933322161955, true⟩), (⟨52811677476237739231, 52811677476237741732, true⟩, ⟨566405389074338, 566405389074417, true⟩, ⟨143874148685361814, 143874148685361933, true⟩)]
theorem r32_m : r32.main = true := main_blks 64 r32_L ⟨r32_b0, r32_b1, r32_b2, r32_b3, r32_b4, r32_b5, r32_b6, r32_b7, trivial⟩ rfl (by decide +kernel)
def r32_p4 : List ℤ × ℕ := ([-987, 0, 35964, 2221, 11005, 4691], 64)
theorem r32_d4 : r32.pre 4 r32_p4 = true := by decide +kernel
theorem r32_c4_0 : r32.cells 4 r32_p4 0 24 = true := by decide +kernel
def r32_p3 : List ℤ × ℕ := ([-22764, 0, 302442, 100912, 87220, 135048], 497)
theorem r32_d3 : r32.pre 3 r32_p3 = true := by decide +kernel
theorem r32_c3_0 : r32.cells 3 r32_p3 0 16 = true := by decide +kernel
theorem r32_c3_1 : r32.cells 3 r32_p3 16 16 = true := by decide +kernel
theorem r32_c3_2 : r32.cells 3 r32_p3 32 16 = true := by decide +kernel
theorem r32_c3_3 : r32.cells 3 r32_p3 48 16 = true := by decide +kernel
theorem r32_c3_4 : r32.cells 3 r32_p3 64 16 = true := by decide +kernel
def r32_p2 : List ℤ × ℕ := ([2971, -1513, -1005, 0, 314, 0], 82)
theorem r32_d2 : r32.pre 2 r32_p2 = true := by decide +kernel
theorem r32_c2_0 : r32.cells 2 r32_p2 0 24 = true := by decide +kernel
def r32_p1 : List ℤ × ℕ := ([37, 4254, 218, 0, 0, 0], 30)
theorem r32_d1 : r32.pre 1 r32_p1 = true := by decide +kernel
theorem r32_c1_0 : r32.cells 1 r32_p1 0 24 = true := by decide +kernel
theorem r32_ok : r32.ok = true := ok_of r32_s r32_m (prices_cls 24 1 (by decide) r32_d1 ⟨trivial, r32_c1_0⟩ rfl (prices_cls 24 1 (by decide) r32_d2 ⟨trivial, r32_c2_0⟩ rfl (prices_cls 16 5 (by decide) r32_d3 ⟨⟨⟨⟨⟨trivial, r32_c3_0⟩, r32_c3_1⟩, r32_c3_2⟩, r32_c3_3⟩, r32_c3_4⟩ rfl (prices_cls 24 1 (by decide) r32_d4 ⟨trivial, r32_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 33 -/
theorem r33_s : r33.side = true := by decide +kernel
theorem r33_b0 : r33.blk 0 64 = (⟨999395799882848223070, 999395799882848237668, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r33_b1 : r33.blk 64 64 = (⟨308179294684226970387, 308179294684226977405, true⟩, ⟨11871740420209684, 11871740420210076, true⟩, ⟨333219793994631508, 333219793994631704, true⟩) := by decide +kernel
theorem r33_b2 : r33.blk 128 64 = (⟨54267139471260423393, 54267139471260425667, true⟩, ⟨1508944498, 1508944737, true⟩, ⟨568239886093572, 568239886093780, true⟩) := by decide +kernel
theorem r33_b3 : r33.blk 192 64 = (⟨10948634419321115351, 10948634419321116125, true⟩, ⟨0, 70, true⟩, ⟨44712326347, 44712326511, true⟩) := by decide +kernel
theorem r33_b4 : r33.blk 256 64 = (⟨4802566109101363350, 4802566109101363830, true⟩, ⟨0, 64, true⟩, ⟨169140774, 169140907, true⟩) := by decide +kernel
theorem r33_b5 : r33.blk 320 64 = (⟨7140027312782841649, 7140027312782842280, true⟩, ⟨0, 64, true⟩, ⟨8256994405, 8256994521, true⟩) := by decide +kernel
theorem r33_b6 : r33.blk 384 64 = (⟨23168017704125789355, 23168017704125790897, true⟩, ⟨37081089, 37081168, true⟩, ⟨56729400900282, 56729400900389, true⟩) := by decide +kernel
theorem r33_b7 : r33.blk 448 64 = (⟨42866350463211077199, 42866350463211079525, true⟩, ⟨151408388915123, 151408388915193, true⟩, ⟨65656042344473985, 65656042344474089, true⟩) := by decide +kernel
def r33_L : List I3 := [(⟨999395799882848223070, 999395799882848237668, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨308179294684226970387, 308179294684226977405, true⟩, ⟨11871740420209684, 11871740420210076, true⟩, ⟨333219793994631508, 333219793994631704, true⟩), (⟨54267139471260423393, 54267139471260425667, true⟩, ⟨1508944498, 1508944737, true⟩, ⟨568239886093572, 568239886093780, true⟩), (⟨10948634419321115351, 10948634419321116125, true⟩, ⟨0, 70, true⟩, ⟨44712326347, 44712326511, true⟩), (⟨4802566109101363350, 4802566109101363830, true⟩, ⟨0, 64, true⟩, ⟨169140774, 169140907, true⟩), (⟨7140027312782841649, 7140027312782842280, true⟩, ⟨0, 64, true⟩, ⟨8256994405, 8256994521, true⟩), (⟨23168017704125789355, 23168017704125790897, true⟩, ⟨37081089, 37081168, true⟩, ⟨56729400900282, 56729400900389, true⟩), (⟨42866350463211077199, 42866350463211079525, true⟩, ⟨151408388915123, 151408388915193, true⟩, ⟨65656042344473985, 65656042344474089, true⟩)]
theorem r33_m : r33.main = true := main_blks 64 r33_L ⟨r33_b0, r33_b1, r33_b2, r33_b3, r33_b4, r33_b5, r33_b6, r33_b7, trivial⟩ rfl (by decide +kernel)
def r33_p4 : List ℤ × ℕ := ([1636, 3570, 22419, 9773, 8605, 0], 218)
theorem r33_d4 : r33.pre 4 r33_p4 = true := by decide +kernel
theorem r33_c4_0 : r33.cells 4 r33_p4 0 24 = true := by decide +kernel
def r33_p3 : List ℤ × ℕ := ([-13146, 0, 273251, 144949, 74563, 82155], 28)
theorem r33_d3 : r33.pre 3 r33_p3 = true := by decide +kernel
theorem r33_c3_0 : r33.cells 3 r33_p3 0 16 = true := by decide +kernel
theorem r33_c3_1 : r33.cells 3 r33_p3 16 16 = true := by decide +kernel
theorem r33_c3_2 : r33.cells 3 r33_p3 32 16 = true := by decide +kernel
theorem r33_c3_3 : r33.cells 3 r33_p3 48 16 = true := by decide +kernel
theorem r33_c3_4 : r33.cells 3 r33_p3 64 16 = true := by decide +kernel
def r33_p2 : List ℤ × ℕ := ([2961, -1073, -1050, 0, 121, 0], 22)
theorem r33_d2 : r33.pre 2 r33_p2 = true := by decide +kernel
theorem r33_c2_0 : r33.cells 2 r33_p2 0 24 = true := by decide +kernel
def r33_p1 : List ℤ × ℕ := ([38, 4376, 0, 0, 0, 0], 1)
theorem r33_d1 : r33.pre 1 r33_p1 = true := by decide +kernel
theorem r33_c1_0 : r33.cells 1 r33_p1 0 24 = true := by decide +kernel
theorem r33_ok : r33.ok = true := ok_of r33_s r33_m (prices_cls 24 1 (by decide) r33_d1 ⟨trivial, r33_c1_0⟩ rfl (prices_cls 24 1 (by decide) r33_d2 ⟨trivial, r33_c2_0⟩ rfl (prices_cls 16 5 (by decide) r33_d3 ⟨⟨⟨⟨⟨trivial, r33_c3_0⟩, r33_c3_1⟩, r33_c3_2⟩, r33_c3_3⟩, r33_c3_4⟩ rfl (prices_cls 24 1 (by decide) r33_d4 ⟨trivial, r33_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
