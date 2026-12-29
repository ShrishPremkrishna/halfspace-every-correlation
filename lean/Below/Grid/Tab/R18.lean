import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 36 -/
theorem r36_s : r36.side = true := by decide +kernel
theorem r36_b0 : r36.blk 0 64 = (⟨1004766215289649713518, 1004766215289649727619, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r36_b1 : r36.blk 64 64 = (⟨340312427914246336131, 340312427914246343458, true⟩, ⟨17575398553532074, 17575398553532468, true⟩, ⟨403718312881455670, 403718312881455859, true⟩) := by decide +kernel
theorem r36_b2 : r36.blk 128 64 = (⟨69220219743267749788, 69220219743267752415, true⟩, ⟨13200843517, 13200843749, true⟩, ⟨1758285631076306, 1758285631076511, true⟩) := by decide +kernel
theorem r36_b3 : r36.blk 192 64 = (⟨16001423259731694972, 16001423259731695929, true⟩, ⟨350, 447, true⟩, ⟨311412688798, 311412688958, true⟩) := by decide +kernel
theorem r36_b4 : r36.blk 256 64 = (⟨7490172709508188474, 7490172709508189076, true⟩, ⟨0, 64, true⟩, ⟨1980840983, 1980841115, true⟩) := by decide +kernel
theorem r36_b5 : r36.blk 320 64 = (⟨10554667986902254015, 10554667986902254802, true⟩, ⟨10, 78, true⟩, ⟨61674842596, 61674842720, true⟩) := by decide +kernel
theorem r36_b6 : r36.blk 384 64 = (⟨29934133564640153989, 29934133564640155804, true⟩, ⟨353022182, 353022265, true⟩, ⟨184131477111472, 184131477111572, true⟩) := by decide +kernel
theorem r36_b7 : r36.blk 448 64 = (⟨48801494129411450679, 48801494129411453131, true⟩, ⟨342974812228682, 342974812228758, true⟩, ⟨106616351105726053, 106616351105726166, true⟩) := by decide +kernel
def r36_L : List I3 := [(⟨1004766215289649713518, 1004766215289649727619, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨340312427914246336131, 340312427914246343458, true⟩, ⟨17575398553532074, 17575398553532468, true⟩, ⟨403718312881455670, 403718312881455859, true⟩), (⟨69220219743267749788, 69220219743267752415, true⟩, ⟨13200843517, 13200843749, true⟩, ⟨1758285631076306, 1758285631076511, true⟩), (⟨16001423259731694972, 16001423259731695929, true⟩, ⟨350, 447, true⟩, ⟨311412688798, 311412688958, true⟩), (⟨7490172709508188474, 7490172709508189076, true⟩, ⟨0, 64, true⟩, ⟨1980840983, 1980841115, true⟩), (⟨10554667986902254015, 10554667986902254802, true⟩, ⟨10, 78, true⟩, ⟨61674842596, 61674842720, true⟩), (⟨29934133564640153989, 29934133564640155804, true⟩, ⟨353022182, 353022265, true⟩, ⟨184131477111472, 184131477111572, true⟩), (⟨48801494129411450679, 48801494129411453131, true⟩, ⟨342974812228682, 342974812228758, true⟩, ⟨106616351105726053, 106616351105726166, true⟩)]
theorem r36_m : r36.main = true := main_blks 64 r36_L ⟨r36_b0, r36_b1, r36_b2, r36_b3, r36_b4, r36_b5, r36_b6, r36_b7, trivial⟩ rfl (by decide +kernel)
def r36_p3 : List ℤ × ℕ := ([-25763, 0, 279035, 106765, 79615, 112579], 5069)
theorem r36_d3 : r36.pre 3 r36_p3 = true := by decide +kernel
theorem r36_c3_0 : r36.cells 3 r36_p3 0 16 = true := by decide +kernel
theorem r36_c3_1 : r36.cells 3 r36_p3 16 16 = true := by decide +kernel
theorem r36_c3_2 : r36.cells 3 r36_p3 32 16 = true := by decide +kernel
theorem r36_c3_3 : r36.cells 3 r36_p3 48 16 = true := by decide +kernel
theorem r36_c3_4 : r36.cells 3 r36_p3 64 16 = true := by decide +kernel
def r36_p2 : List ℤ × ℕ := ([2979, -1264, -1081, 0, 250, 0], 75)
theorem r36_d2 : r36.pre 2 r36_p2 = true := by decide +kernel
theorem r36_c2_0 : r36.cells 2 r36_p2 0 24 = true := by decide +kernel
def r36_p1 : List ℤ × ℕ := ([31, 4021, 0, 0, 0, 0], 50)
theorem r36_d1 : r36.pre 1 r36_p1 = true := by decide +kernel
theorem r36_c1_0 : r36.cells 1 r36_p1 0 24 = true := by decide +kernel
theorem r36_ok : r36.ok = true := ok_of r36_s r36_m (prices_cls 24 1 (by decide) r36_d1 ⟨trivial, r36_c1_0⟩ rfl (prices_cls 24 1 (by decide) r36_d2 ⟨trivial, r36_c2_0⟩ rfl (prices_cls 16 5 (by decide) r36_d3 ⟨⟨⟨⟨⟨trivial, r36_c3_0⟩, r36_c3_1⟩, r36_c3_2⟩, r36_c3_3⟩, r36_c3_4⟩ rfl (prices_nil))))

/-! ## Row 37 -/
theorem r37_s : r37.side = true := by decide +kernel
theorem r37_b0 : r37.blk 0 64 = (⟨971146851173827945332, 971146851173827959775, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r37_b1 : r37.blk 64 64 = (⟨282169585659495786603, 282169585659495793680, true⟩, ⟨20630004309765733, 20630004309766200, true⟩, ⟨420542580747009670, 420542580747009905, true⟩) := by decide +kernel
theorem r37_b2 : r37.blk 128 64 = (⟨45182058592382700393, 45182058592382702470, true⟩, ⟨428563620, 428563837, true⟩, ⟨294732020430141, 294732020430344, true⟩) := by decide +kernel
theorem r37_b3 : r37.blk 192 64 = (⟨7176781096032762435, 7176781096032763056, true⟩, ⟨0, 64, true⟩, ⟨5173679380, 5173679540, true⟩) := by decide +kernel
theorem r37_b4 : r37.blk 256 64 = (⟨2924947865217035863, 2924947865217036246, true⟩, ⟨0, 64, true⟩, ⟨10881404, 10881538, true⟩) := by decide +kernel
theorem r37_b5 : r37.blk 320 64 = (⟨4620710456333039127, 4620710456333039630, true⟩, ⟨0, 64, true⟩, ⟨885559817, 885559934, true⟩) := by decide +kernel
theorem r37_b6 : r37.blk 384 64 = (⟨17443144122986527567, 17443144122986528891, true⟩, ⟨3030671, 3030747, true⟩, ⟨15404287049080, 15404287049185, true⟩) := by decide +kernel
theorem r37_b7 : r37.blk 448 64 = (⟨37146119510226026395, 37146119510226028598, true⟩, ⟨61756677913402, 61756677913478, true⟩, ⟨38772719650195044, 38772719650195144, true⟩) := by decide +kernel
def r37_L : List I3 := [(⟨971146851173827945332, 971146851173827959775, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨282169585659495786603, 282169585659495793680, true⟩, ⟨20630004309765733, 20630004309766200, true⟩, ⟨420542580747009670, 420542580747009905, true⟩), (⟨45182058592382700393, 45182058592382702470, true⟩, ⟨428563620, 428563837, true⟩, ⟨294732020430141, 294732020430344, true⟩), (⟨7176781096032762435, 7176781096032763056, true⟩, ⟨0, 64, true⟩, ⟨5173679380, 5173679540, true⟩), (⟨2924947865217035863, 2924947865217036246, true⟩, ⟨0, 64, true⟩, ⟨10881404, 10881538, true⟩), (⟨4620710456333039127, 4620710456333039630, true⟩, ⟨0, 64, true⟩, ⟨885559817, 885559934, true⟩), (⟨17443144122986527567, 17443144122986528891, true⟩, ⟨3030671, 3030747, true⟩, ⟨15404287049080, 15404287049185, true⟩), (⟨37146119510226026395, 37146119510226028598, true⟩, ⟨61756677913402, 61756677913478, true⟩, ⟨38772719650195044, 38772719650195144, true⟩)]
theorem r37_m : r37.main = true := main_blks 64 r37_L ⟨r37_b0, r37_b1, r37_b2, r37_b3, r37_b4, r37_b5, r37_b6, r37_b7, trivial⟩ rfl (by decide +kernel)
def r37_p3 : List ℤ × ℕ := ([-11062, 0, 247271, 134788, 71044, 58216], 1)
theorem r37_d3 : r37.pre 3 r37_p3 = true := by decide +kernel
theorem r37_c3_0 : r37.cells 3 r37_p3 0 16 = true := by decide +kernel
theorem r37_c3_1 : r37.cells 3 r37_p3 16 16 = true := by decide +kernel
theorem r37_c3_2 : r37.cells 3 r37_p3 32 16 = true := by decide +kernel
theorem r37_c3_3 : r37.cells 3 r37_p3 48 16 = true := by decide +kernel
theorem r37_c3_4 : r37.cells 3 r37_p3 64 16 = true := by decide +kernel
def r37_p2 : List ℤ × ℕ := ([2934, -1191, -853, 0, 151, 0], 65)
theorem r37_d2 : r37.pre 2 r37_p2 = true := by decide +kernel
theorem r37_c2_0 : r37.cells 2 r37_p2 0 24 = true := by decide +kernel
def r37_p1 : List ℤ × ℕ := ([51, 4016, 0, 0, 0, 0], 1)
theorem r37_d1 : r37.pre 1 r37_p1 = true := by decide +kernel
theorem r37_c1_0 : r37.cells 1 r37_p1 0 24 = true := by decide +kernel
theorem r37_ok : r37.ok = true := ok_of r37_s r37_m (prices_cls 24 1 (by decide) r37_d1 ⟨trivial, r37_c1_0⟩ rfl (prices_cls 24 1 (by decide) r37_d2 ⟨trivial, r37_c2_0⟩ rfl (prices_cls 16 5 (by decide) r37_d3 ⟨⟨⟨⟨⟨trivial, r37_c3_0⟩, r37_c3_1⟩, r37_c3_2⟩, r37_c3_3⟩, r37_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
