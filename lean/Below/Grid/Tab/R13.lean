import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 26 -/
theorem r26_s : r26.side = true := by decide +kernel
theorem r26_b0 : r26.blk 0 64 = (⟨1004293525678842724253, 1004293525678842738770, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r26_b1 : r26.blk 64 64 = (⟨297879206143694094476, 297879206143694101440, true⟩, ⟨2128485707270963, 2128485707271313, true⟩, ⟨119499132408375484, 119499132408375645, true⟩) := by decide +kernel
theorem r26_b2 : r26.blk 128 64 = (⟨43440991528413100578, 43440991528413102501, true⟩, ⟨360487029, 360487248, true⟩, ⟨259930696855276, 259930696855485, true⟩) := by decide +kernel
theorem r26_b3 : r26.blk 192 64 = (⟨6695614302956257105, 6695614302956257673, true⟩, ⟨0, 64, true⟩, ⟨3630984050, 3630984212, true⟩) := by decide +kernel
theorem r26_b4 : r26.blk 256 64 = (⟨2695761160539478600, 2695761160539478962, true⟩, ⟨0, 64, true⟩, ⟨6929310, 6929447, true⟩) := by decide +kernel
theorem r26_b5 : r26.blk 320 64 = (⟨4301801193315674291, 4301801193315674755, true⟩, ⟨0, 64, true⟩, ⟨613901538, 613901656, true⟩) := by decide +kernel
theorem r26_b6 : r26.blk 384 64 = (⟨16650624842383443761, 16650624842383445032, true⟩, ⟨2008892, 2008962, true⟩, ⟨12441149270937, 12441149271045, true⟩) := by decide +kernel
theorem r26_b7 : r26.blk 448 64 = (⟨36286206075507119114, 36286206075507121290, true⟩, ⟨53357768861288, 53357768861365, true⟩, ⟨35599311712651272, 35599311712651369, true⟩) := by decide +kernel
def r26_L : List I3 := [(⟨1004293525678842724253, 1004293525678842738770, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨297879206143694094476, 297879206143694101440, true⟩, ⟨2128485707270963, 2128485707271313, true⟩, ⟨119499132408375484, 119499132408375645, true⟩), (⟨43440991528413100578, 43440991528413102501, true⟩, ⟨360487029, 360487248, true⟩, ⟨259930696855276, 259930696855485, true⟩), (⟨6695614302956257105, 6695614302956257673, true⟩, ⟨0, 64, true⟩, ⟨3630984050, 3630984212, true⟩), (⟨2695761160539478600, 2695761160539478962, true⟩, ⟨0, 64, true⟩, ⟨6929310, 6929447, true⟩), (⟨4301801193315674291, 4301801193315674755, true⟩, ⟨0, 64, true⟩, ⟨613901538, 613901656, true⟩), (⟨16650624842383443761, 16650624842383445032, true⟩, ⟨2008892, 2008962, true⟩, ⟨12441149270937, 12441149271045, true⟩), (⟨36286206075507119114, 36286206075507121290, true⟩, ⟨53357768861288, 53357768861365, true⟩, ⟨35599311712651272, 35599311712651369, true⟩)]
theorem r26_m : r26.main = true := main_blks 64 r26_L ⟨r26_b0, r26_b1, r26_b2, r26_b3, r26_b4, r26_b5, r26_b6, r26_b7, trivial⟩ rfl (by decide +kernel)
def r26_p4 : List ℤ × ℕ := ([-668, 0, 28991, 4238, 7922, 5497], 202)
theorem r26_d4 : r26.pre 4 r26_p4 = true := by decide +kernel
theorem r26_c4_0 : r26.cells 4 r26_p4 0 24 = true := by decide +kernel
def r26_p3 : List ℤ × ℕ := ([-18102, 0, 320752, 135210, 78049, 168752], 226)
theorem r26_d3 : r26.pre 3 r26_p3 = true := by decide +kernel
theorem r26_c3_0 : r26.cells 3 r26_p3 0 16 = true := by decide +kernel
theorem r26_c3_1 : r26.cells 3 r26_p3 16 16 = true := by decide +kernel
theorem r26_c3_2 : r26.cells 3 r26_p3 32 16 = true := by decide +kernel
theorem r26_c3_3 : r26.cells 3 r26_p3 48 16 = true := by decide +kernel
def r26_p2 : List ℤ × ℕ := ([2729, -1901, 0, 0, 453, 0], 40)
theorem r26_d2 : r26.pre 2 r26_p2 = true := by decide +kernel
theorem r26_c2_0 : r26.cells 2 r26_p2 0 24 = true := by decide +kernel
def r26_p1 : List ℤ × ℕ := ([26, 4007, 0, 0, 0, 0], 10)
theorem r26_d1 : r26.pre 1 r26_p1 = true := by decide +kernel
theorem r26_c1_0 : r26.cells 1 r26_p1 0 24 = true := by decide +kernel
theorem r26_ok : r26.ok = true := ok_of r26_s r26_m (prices_cls 24 1 (by decide) r26_d1 ⟨trivial, r26_c1_0⟩ rfl (prices_cls 24 1 (by decide) r26_d2 ⟨trivial, r26_c2_0⟩ rfl (prices_cls 16 4 (by decide) r26_d3 ⟨⟨⟨⟨trivial, r26_c3_0⟩, r26_c3_1⟩, r26_c3_2⟩, r26_c3_3⟩ rfl (prices_cls 24 1 (by decide) r26_d4 ⟨trivial, r26_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 27 -/
theorem r27_s : r27.side = true := by decide +kernel
theorem r27_b0 : r27.blk 0 64 = (⟨947542943024537831808, 947542943024537847057, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r27_b1 : r27.blk 64 64 = (⟨213704820830055699498, 213704820830055705730, true⟩, ⟨2184479493124949, 2184479493125414, true⟩, ⟨126972453878199709, 126972453878199936, true⟩) := by decide +kernel
theorem r27_b2 : r27.blk 128 64 = (⟨22294169653928881499, 22294169653928882909, true⟩, ⟨490768, 490966, true⟩, ⟨8961375100890, 8961375101096, true⟩) := by decide +kernel
theorem r27_b3 : r27.blk 192 64 = (⟨2548385267796663947, 2548385267796664327, true⟩, ⟨0, 64, true⟩, ⟨26403514, 26403678, true⟩) := by decide +kernel
theorem r27_b4 : r27.blk 256 64 = (⟨862778683734366296, 862778683734366544, true⟩, ⟨0, 64, true⟩, ⟨12723, 12859, true⟩) := by decide +kernel
theorem r27_b5 : r27.blk 320 64 = (⟨1589203104471818889, 1589203104471819189, true⟩, ⟨0, 64, true⟩, ⟨3776570, 3776692, true⟩) := by decide +kernel
theorem r27_b6 : r27.blk 384 64 = (⟨8750432734430749400, 8750432734430750276, true⟩, ⟨6581, 6650, true⟩, ⟨643601750111, 643601750217, true⟩) := by decide +kernel
theorem r27_b7 : r27.blk 448 64 = (⟨26277660156395901849, 26277660156395903749, true⟩, ⟨7169070735441, 7169070735516, true⟩, ⟨11153409234615725, 11153409234615821, true⟩) := by decide +kernel
def r27_L : List I3 := [(⟨947542943024537831808, 947542943024537847057, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨213704820830055699498, 213704820830055705730, true⟩, ⟨2184479493124949, 2184479493125414, true⟩, ⟨126972453878199709, 126972453878199936, true⟩), (⟨22294169653928881499, 22294169653928882909, true⟩, ⟨490768, 490966, true⟩, ⟨8961375100890, 8961375101096, true⟩), (⟨2548385267796663947, 2548385267796664327, true⟩, ⟨0, 64, true⟩, ⟨26403514, 26403678, true⟩), (⟨862778683734366296, 862778683734366544, true⟩, ⟨0, 64, true⟩, ⟨12723, 12859, true⟩), (⟨1589203104471818889, 1589203104471819189, true⟩, ⟨0, 64, true⟩, ⟨3776570, 3776692, true⟩), (⟨8750432734430749400, 8750432734430750276, true⟩, ⟨6581, 6650, true⟩, ⟨643601750111, 643601750217, true⟩), (⟨26277660156395901849, 26277660156395903749, true⟩, ⟨7169070735441, 7169070735516, true⟩, ⟨11153409234615725, 11153409234615821, true⟩)]
theorem r27_m : r27.main = true := main_blks 64 r27_L ⟨r27_b0, r27_b1, r27_b2, r27_b3, r27_b4, r27_b5, r27_b6, r27_b7, trivial⟩ rfl (by decide +kernel)
def r27_p4 : List ℤ × ℕ := ([0, 0, 27949, 8045, 6717, 3303], 1056)
theorem r27_d4 : r27.pre 4 r27_p4 = true := by decide +kernel
theorem r27_c4_0 : r27.cells 4 r27_p4 0 24 = true := by decide +kernel
def r27_p3 : List ℤ × ℕ := ([-11433, 0, 278459, 146053, 62973, 100506], 109)
theorem r27_d3 : r27.pre 3 r27_p3 = true := by decide +kernel
theorem r27_c3_0 : r27.cells 3 r27_p3 0 16 = true := by decide +kernel
theorem r27_c3_1 : r27.cells 3 r27_p3 16 16 = true := by decide +kernel
theorem r27_c3_2 : r27.cells 3 r27_p3 32 16 = true := by decide +kernel
theorem r27_c3_3 : r27.cells 3 r27_p3 48 16 = true := by decide +kernel
def r27_p2 : List ℤ × ℕ := ([2437, -997, -695, 0, 127, 0], 21)
theorem r27_d2 : r27.pre 2 r27_p2 = true := by decide +kernel
theorem r27_c2_0 : r27.cells 2 r27_p2 0 24 = true := by decide +kernel
def r27_p1 : List ℤ × ℕ := ([25, 4090, 0, 0, 0, 0], 33)
theorem r27_d1 : r27.pre 1 r27_p1 = true := by decide +kernel
theorem r27_c1_0 : r27.cells 1 r27_p1 0 24 = true := by decide +kernel
theorem r27_ok : r27.ok = true := ok_of r27_s r27_m (prices_cls 24 1 (by decide) r27_d1 ⟨trivial, r27_c1_0⟩ rfl (prices_cls 24 1 (by decide) r27_d2 ⟨trivial, r27_c2_0⟩ rfl (prices_cls 16 4 (by decide) r27_d3 ⟨⟨⟨⟨trivial, r27_c3_0⟩, r27_c3_1⟩, r27_c3_2⟩, r27_c3_3⟩ rfl (prices_cls 24 1 (by decide) r27_d4 ⟨trivial, r27_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
