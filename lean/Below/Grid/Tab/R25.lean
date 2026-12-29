import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 50 -/
theorem r50_s : r50.side = true := by decide +kernel
theorem r50_b0 : r50.blk 0 64 = (⟨1060639046939556142349, 1060639046939556156437, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r50_b1 : r50.blk 64 64 = (⟨525278640351750078121, 525278640351750088239, true⟩, ⟨34622188720621614, 34622188720621809, true⟩, ⟨528150818017172556, 528150818017172646, true⟩) := by decide +kernel
theorem r50_b2 : r50.blk 128 64 = (⟨173902020272895428450, 173902020272895433716, true⟩, ⟨78225063711906, 78225063712141, true⟩, ⟨159682686305329584, 159682686305329795, true⟩) := by decide +kernel
theorem r50_b3 : r50.blk 192 64 = (⟨60546345253338453567, 60546345253338456180, true⟩, ⟨222435433, 222435576, true⟩, ⟨293860091273972, 293860091274134, true⟩) := by decide +kernel
theorem r50_b4 : r50.blk 256 64 = (⟨35313338994646828257, 35313338994646830117, true⟩, ⟨140013, 140128, true⟩, ⟨10688485513314, 10688485513458, true⟩) := by decide +kernel
theorem r50_b5 : r50.blk 320 64 = (⟨41526129183619419133, 41526129183619421299, true⟩, ⟨17990030, 17990124, true⟩, ⟨75611619627120, 75611619627234, true⟩) := by decide +kernel
theorem r50_b6 : r50.blk 384 64 = (⟨74214472857044851271, 74214472857044854721, true⟩, ⟨1007962993099, 1007962993181, true⟩, ⟨12332842628354871, 12332842628354980, true⟩) := by decide +kernel
theorem r50_b7 : r50.blk 448 64 = (⟨77467574226816228349, 77467574226816231397, true⟩, ⟨6897056401968847, 6897056401968919, true⟩, ⟨656961570613863199, 656961570613863382, true⟩) := by decide +kernel
def r50_L : List I3 := [(⟨1060639046939556142349, 1060639046939556156437, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨525278640351750078121, 525278640351750088239, true⟩, ⟨34622188720621614, 34622188720621809, true⟩, ⟨528150818017172556, 528150818017172646, true⟩), (⟨173902020272895428450, 173902020272895433716, true⟩, ⟨78225063711906, 78225063712141, true⟩, ⟨159682686305329584, 159682686305329795, true⟩), (⟨60546345253338453567, 60546345253338456180, true⟩, ⟨222435433, 222435576, true⟩, ⟨293860091273972, 293860091274134, true⟩), (⟨35313338994646828257, 35313338994646830117, true⟩, ⟨140013, 140128, true⟩, ⟨10688485513314, 10688485513458, true⟩), (⟨41526129183619419133, 41526129183619421299, true⟩, ⟨17990030, 17990124, true⟩, ⟨75611619627120, 75611619627234, true⟩), (⟨74214472857044851271, 74214472857044854721, true⟩, ⟨1007962993099, 1007962993181, true⟩, ⟨12332842628354871, 12332842628354980, true⟩), (⟨77467574226816228349, 77467574226816231397, true⟩, ⟨6897056401968847, 6897056401968919, true⟩, ⟨656961570613863199, 656961570613863382, true⟩)]
theorem r50_m : r50.main = true := main_blks 64 r50_L ⟨r50_b0, r50_b1, r50_b2, r50_b3, r50_b4, r50_b5, r50_b6, r50_b7, trivial⟩ rfl (by decide +kernel)
def r50_p3 : List ℤ × ℕ := ([-30757, 0, 415809, 33195, 119225, 235656], 49)
theorem r50_d3 : r50.pre 3 r50_p3 = true := by decide +kernel
theorem r50_c3_0 : r50.cells 3 r50_p3 0 16 = true := by decide +kernel
theorem r50_c3_1 : r50.cells 3 r50_p3 16 16 = true := by decide +kernel
theorem r50_c3_2 : r50.cells 3 r50_p3 32 16 = true := by decide +kernel
theorem r50_c3_3 : r50.cells 3 r50_p3 48 16 = true := by decide +kernel
theorem r50_c3_4 : r50.cells 3 r50_p3 64 16 = true := by decide +kernel
theorem r50_c3_5 : r50.cells 3 r50_p3 80 16 = true := by decide +kernel
theorem r50_c3_6 : r50.cells 3 r50_p3 96 16 = true := by decide +kernel
def r50_p2 : List ℤ × ℕ := ([4394, -3999, 0, 0, 0, 2389], 1)
theorem r50_d2 : r50.pre 2 r50_p2 = true := by decide +kernel
theorem r50_c2_0 : r50.cells 2 r50_p2 0 24 = true := by decide +kernel
def r50_p1 : List ℤ × ℕ := ([0, 3643, 945, 0, 0, 0], 10)
theorem r50_d1 : r50.pre 1 r50_p1 = true := by decide +kernel
theorem r50_c1_0 : r50.cells 1 r50_p1 0 24 = true := by decide +kernel
theorem r50_ok : r50.ok = true := ok_of r50_s r50_m (prices_cls 24 1 (by decide) r50_d1 ⟨trivial, r50_c1_0⟩ rfl (prices_cls 24 1 (by decide) r50_d2 ⟨trivial, r50_c2_0⟩ rfl (prices_cls 16 7 (by decide) r50_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r50_c3_0⟩, r50_c3_1⟩, r50_c3_2⟩, r50_c3_3⟩, r50_c3_4⟩, r50_c3_5⟩, r50_c3_6⟩ rfl (prices_nil))))

/-! ## Row 51 -/
theorem r51_s : r51.side = true := by decide +kernel
theorem r51_b0 : r51.blk 0 64 = (⟨1044824858912014126996, 1044824858912014141537, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r51_b1 : r51.blk 64 64 = (⟨481329690142106250775, 481329690142106260449, true⟩, ⟨37567665130362482, 37567665130362729, true⟩, ⟨631584677217648978, 631584677217649113, true⟩) := by decide +kernel
theorem r51_b2 : r51.blk 128 64 = (⟨146997933842290963099, 146997933842290968032, true⟩, ⟨14884304819732, 14884304819970, true⟩, ⟨67729768810711797, 67729768810712016, true⟩) := by decide +kernel
theorem r51_b3 : r51.blk 192 64 = (⟨52070380873881156556, 52070380873881159090, true⟩, ⟨30647408, 30647557, true⟩, ⟨113536460703689, 113536460703849, true⟩) := by decide +kernel
theorem r51_b4 : r51.blk 256 64 = (⟨34649834012860817418, 34649834012860819387, true⟩, ⟨105934, 106041, true⟩, ⟨9473956716525, 9473956716659, true⟩) := by decide +kernel
theorem r51_b5 : r51.blk 320 64 = (⟨41422100507767361051, 41422100507767363326, true⟩, ⟨17540765, 17540850, true⟩, ⟨74624221402829, 74624221402944, true⟩) := by decide +kernel
theorem r51_b6 : r51.blk 384 64 = (⟨74090112652042680543, 74090112652042684114, true⟩, ⟨993246425324, 993246425407, true⟩, ⟨12236296277850881, 12236296277850996, true⟩) := by decide +kernel
theorem r51_b7 : r51.blk 448 64 = (⟨77401196195911745614, 77401196195911748697, true⟩, ⟨6857410015848664, 6857410015848740, true⟩, ⟨654636965038899888, 654636965038900067, true⟩) := by decide +kernel
def r51_L : List I3 := [(⟨1044824858912014126996, 1044824858912014141537, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨481329690142106250775, 481329690142106260449, true⟩, ⟨37567665130362482, 37567665130362729, true⟩, ⟨631584677217648978, 631584677217649113, true⟩), (⟨146997933842290963099, 146997933842290968032, true⟩, ⟨14884304819732, 14884304819970, true⟩, ⟨67729768810711797, 67729768810712016, true⟩), (⟨52070380873881156556, 52070380873881159090, true⟩, ⟨30647408, 30647557, true⟩, ⟨113536460703689, 113536460703849, true⟩), (⟨34649834012860817418, 34649834012860819387, true⟩, ⟨105934, 106041, true⟩, ⟨9473956716525, 9473956716659, true⟩), (⟨41422100507767361051, 41422100507767363326, true⟩, ⟨17540765, 17540850, true⟩, ⟨74624221402829, 74624221402944, true⟩), (⟨74090112652042680543, 74090112652042684114, true⟩, ⟨993246425324, 993246425407, true⟩, ⟨12236296277850881, 12236296277850996, true⟩), (⟨77401196195911745614, 77401196195911748697, true⟩, ⟨6857410015848664, 6857410015848740, true⟩, ⟨654636965038899888, 654636965038900067, true⟩)]
theorem r51_m : r51.main = true := main_blks 64 r51_L ⟨r51_b0, r51_b1, r51_b2, r51_b3, r51_b4, r51_b5, r51_b6, r51_b7, trivial⟩ rfl (by decide +kernel)
def r51_p3 : List ℤ × ℕ := ([-37653, 0, 383046, 61297, 129743, 140450], 1)
theorem r51_d3 : r51.pre 3 r51_p3 = true := by decide +kernel
theorem r51_c3_0 : r51.cells 3 r51_p3 0 16 = true := by decide +kernel
theorem r51_c3_1 : r51.cells 3 r51_p3 16 16 = true := by decide +kernel
theorem r51_c3_2 : r51.cells 3 r51_p3 32 16 = true := by decide +kernel
theorem r51_c3_3 : r51.cells 3 r51_p3 48 16 = true := by decide +kernel
theorem r51_c3_4 : r51.cells 3 r51_p3 64 16 = true := by decide +kernel
theorem r51_c3_5 : r51.cells 3 r51_p3 80 16 = true := by decide +kernel
theorem r51_c3_6 : r51.cells 3 r51_p3 96 16 = true := by decide +kernel
def r51_p2 : List ℤ × ℕ := ([3998, -2685, 0, 0, 553, 0], 144)
theorem r51_d2 : r51.pre 2 r51_p2 = true := by decide +kernel
theorem r51_c2_0 : r51.cells 2 r51_p2 0 24 = true := by decide +kernel
def r51_p1 : List ℤ × ℕ := ([3, 3687, 946, 0, 0, 0], 1)
theorem r51_d1 : r51.pre 1 r51_p1 = true := by decide +kernel
theorem r51_c1_0 : r51.cells 1 r51_p1 0 24 = true := by decide +kernel
theorem r51_ok : r51.ok = true := ok_of r51_s r51_m (prices_cls 24 1 (by decide) r51_d1 ⟨trivial, r51_c1_0⟩ rfl (prices_cls 24 1 (by decide) r51_d2 ⟨trivial, r51_c2_0⟩ rfl (prices_cls 16 7 (by decide) r51_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r51_c3_0⟩, r51_c3_1⟩, r51_c3_2⟩, r51_c3_3⟩, r51_c3_4⟩, r51_c3_5⟩, r51_c3_6⟩ rfl (prices_nil))))

end Every.Band.Grid.K
