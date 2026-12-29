import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 40 -/
theorem r40_s : r40.side = true := by decide +kernel
theorem r40_b0 : r40.blk 0 64 = (⟨1020317108978594149192, 1020317108978594163376, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r40_b1 : r40.blk 64 64 = (⟨410770746036640540853, 410770746036640548713, true⟩, ⟨13890364089721956, 13890364089722245, true⟩, ⟨336159109555436286, 336159109555436420, true⟩) := by decide +kernel
theorem r40_b2 : r40.blk 128 64 = (⟨100846885325690973632, 100846885325690976732, true⟩, ⟨519188260159, 519188260397, true⟩, ⟨11630421149962795, 11630421149963002, true⟩) := by decide +kernel
theorem r40_b3 : r40.blk 192 64 = (⟨29449851122927150531, 29449851122927151883, true⟩, ⟨92982, 93122, true⟩, ⟨5704986255131, 5704986255297, true⟩) := by decide +kernel
theorem r40_b4 : r40.blk 256 64 = (⟨17836397720939035116, 17836397720939036112, true⟩, ⟨19, 135, true⟩, ⟨240043187803, 240043187942, true⟩) := by decide +kernel
theorem r40_b5 : r40.blk 320 64 = (⟨22775585241058683756, 22775585241058684992, true⟩, ⟨42918, 43008, true⟩, ⟨3294512288989, 3294512289108, true⟩) := by decide +kernel
theorem r40_b6 : r40.blk 384 64 = (⟨49743690445615835439, 49743690445615837809, true⟩, ⟨30300464450, 30300464536, true⟩, ⟨1915078384645760, 1915078384645871, true⟩) := by decide +kernel
theorem r40_b7 : r40.blk 448 64 = (⟨63166005280806345460, 63166005280806348085, true⟩, ⟨1791694105907666, 1791694105907741, true⟩, ⟨288187441811197649, 288187441811197789, true⟩) := by decide +kernel
def r40_L : List I3 := [(⟨1020317108978594149192, 1020317108978594163376, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨410770746036640540853, 410770746036640548713, true⟩, ⟨13890364089721956, 13890364089722245, true⟩, ⟨336159109555436286, 336159109555436420, true⟩), (⟨100846885325690973632, 100846885325690976732, true⟩, ⟨519188260159, 519188260397, true⟩, ⟨11630421149962795, 11630421149963002, true⟩), (⟨29449851122927150531, 29449851122927151883, true⟩, ⟨92982, 93122, true⟩, ⟨5704986255131, 5704986255297, true⟩), (⟨17836397720939035116, 17836397720939036112, true⟩, ⟨19, 135, true⟩, ⟨240043187803, 240043187942, true⟩), (⟨22775585241058683756, 22775585241058684992, true⟩, ⟨42918, 43008, true⟩, ⟨3294512288989, 3294512289108, true⟩), (⟨49743690445615835439, 49743690445615837809, true⟩, ⟨30300464450, 30300464536, true⟩, ⟨1915078384645760, 1915078384645871, true⟩), (⟨63166005280806345460, 63166005280806348085, true⟩, ⟨1791694105907666, 1791694105907741, true⟩, ⟨288187441811197649, 288187441811197789, true⟩)]
theorem r40_m : r40.main = true := main_blks 64 r40_L ⟨r40_b0, r40_b1, r40_b2, r40_b3, r40_b4, r40_b5, r40_b6, r40_b7, trivial⟩ rfl (by decide +kernel)
def r40_p3 : List ℤ × ℕ := ([-31868, 0, 349642, 92005, 108303, 146708], 26)
theorem r40_d3 : r40.pre 3 r40_p3 = true := by decide +kernel
theorem r40_c3_0 : r40.cells 3 r40_p3 0 16 = true := by decide +kernel
theorem r40_c3_1 : r40.cells 3 r40_p3 16 16 = true := by decide +kernel
theorem r40_c3_2 : r40.cells 3 r40_p3 32 16 = true := by decide +kernel
theorem r40_c3_3 : r40.cells 3 r40_p3 48 16 = true := by decide +kernel
theorem r40_c3_4 : r40.cells 3 r40_p3 64 16 = true := by decide +kernel
def r40_p2 : List ℤ × ℕ := ([3296, -2218, 0, 0, 456, 0], 1)
theorem r40_d2 : r40.pre 2 r40_p2 = true := by decide +kernel
theorem r40_c2_0 : r40.cells 2 r40_p2 0 24 = true := by decide +kernel
def r40_p1 : List ℤ × ℕ := ([0, 3752, 210, 0, 0, 0], 12)
theorem r40_d1 : r40.pre 1 r40_p1 = true := by decide +kernel
theorem r40_c1_0 : r40.cells 1 r40_p1 0 24 = true := by decide +kernel
theorem r40_ok : r40.ok = true := ok_of r40_s r40_m (prices_cls 24 1 (by decide) r40_d1 ⟨trivial, r40_c1_0⟩ rfl (prices_cls 24 1 (by decide) r40_d2 ⟨trivial, r40_c2_0⟩ rfl (prices_cls 16 5 (by decide) r40_d3 ⟨⟨⟨⟨⟨trivial, r40_c3_0⟩, r40_c3_1⟩, r40_c3_2⟩, r40_c3_3⟩, r40_c3_4⟩ rfl (prices_nil))))

/-! ## Row 41 -/
theorem r41_s : r41.side = true := by decide +kernel
theorem r41_b0 : r41.blk 0 64 = (⟨1020574641505702700341, 1020574641505702715767, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r41_b1 : r41.blk 64 64 = (⟨377650063892182094772, 377650063892182104581, true⟩, ⟨23227085663432159, 23227085663432504, true⟩, ⟨537037521120359476, 537037521120359682, true⟩) := by decide +kernel
theorem r41_b2 : r41.blk 128 64 = (⟨88427850132855518188, 88427850132855522415, true⟩, ⟨119531024173, 119531024406, true⟩, ⟨5540166847267676, 5540166847267890, true⟩) := by decide +kernel
theorem r41_b3 : r41.blk 192 64 = (⟨23847541207046333952, 23847541207046335665, true⟩, ⟨20191, 20317, true⟩, ⟨2408005106921, 2408005107074, true⟩) := by decide +kernel
theorem r41_b4 : r41.blk 256 64 = (⟨11939287537730826161, 11939287537730827236, true⟩, ⟨0, 64, true⟩, ⟨26207635273, 26207635420, true⟩) := by decide +kernel
theorem r41_b5 : r41.blk 320 64 = (⟨15917592764542462764, 15917592764542464130, true⟩, ⟨1162, 1238, true⟩, ⟨514355139065, 514355139183, true⟩) := by decide +kernel
theorem r41_b6 : r41.blk 384 64 = (⟨39239884963845851616, 39239884963845854293, true⟩, ⟨3794355346, 3794355431, true⟩, ⟨640208116246563, 640208116246678, true⟩) := by decide +kernel
theorem r41_b7 : r41.blk 448 64 = (⟨55986997444987209190, 55986997444987212165, true⟩, ⟨822580909343118, 822580909343190, true⟩, ⟨180008966647079759, 180008966647079880, true⟩) := by decide +kernel
def r41_L : List I3 := [(⟨1020574641505702700341, 1020574641505702715767, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨377650063892182094772, 377650063892182104581, true⟩, ⟨23227085663432159, 23227085663432504, true⟩, ⟨537037521120359476, 537037521120359682, true⟩), (⟨88427850132855518188, 88427850132855522415, true⟩, ⟨119531024173, 119531024406, true⟩, ⟨5540166847267676, 5540166847267890, true⟩), (⟨23847541207046333952, 23847541207046335665, true⟩, ⟨20191, 20317, true⟩, ⟨2408005106921, 2408005107074, true⟩), (⟨11939287537730826161, 11939287537730827236, true⟩, ⟨0, 64, true⟩, ⟨26207635273, 26207635420, true⟩), (⟨15917592764542462764, 15917592764542464130, true⟩, ⟨1162, 1238, true⟩, ⟨514355139065, 514355139183, true⟩), (⟨39239884963845851616, 39239884963845854293, true⟩, ⟨3794355346, 3794355431, true⟩, ⟨640208116246563, 640208116246678, true⟩), (⟨55986997444987209190, 55986997444987212165, true⟩, ⟨822580909343118, 822580909343190, true⟩, ⟨180008966647079759, 180008966647079880, true⟩)]
theorem r41_m : r41.main = true := main_blks 64 r41_L ⟨r41_b0, r41_b1, r41_b2, r41_b3, r41_b4, r41_b5, r41_b6, r41_b7, trivial⟩ rfl (by decide +kernel)
def r41_p3 : List ℤ × ℕ := ([-29278, 0, 287419, 105133, 84439, 115792], 12598)
theorem r41_d3 : r41.pre 3 r41_p3 = true := by decide +kernel
theorem r41_c3_0 : r41.cells 3 r41_p3 0 16 = true := by decide +kernel
theorem r41_c3_1 : r41.cells 3 r41_p3 16 16 = true := by decide +kernel
theorem r41_c3_2 : r41.cells 3 r41_p3 32 16 = true := by decide +kernel
theorem r41_c3_3 : r41.cells 3 r41_p3 48 16 = true := by decide +kernel
theorem r41_c3_4 : r41.cells 3 r41_p3 64 16 = true := by decide +kernel
def r41_p2 : List ℤ × ℕ := ([3194, -1074, -1569, 0, 188, 0], 1)
theorem r41_d2 : r41.pre 2 r41_p2 = true := by decide +kernel
theorem r41_c2_0 : r41.cells 2 r41_p2 0 24 = true := by decide +kernel
def r41_p1 : List ℤ × ℕ := ([0, 4220, 0, 0, 0, 0], 1)
theorem r41_d1 : r41.pre 1 r41_p1 = true := by decide +kernel
theorem r41_c1_0 : r41.cells 1 r41_p1 0 24 = true := by decide +kernel
theorem r41_ok : r41.ok = true := ok_of r41_s r41_m (prices_cls 24 1 (by decide) r41_d1 ⟨trivial, r41_c1_0⟩ rfl (prices_cls 24 1 (by decide) r41_d2 ⟨trivial, r41_c2_0⟩ rfl (prices_cls 16 5 (by decide) r41_d3 ⟨⟨⟨⟨⟨trivial, r41_c3_0⟩, r41_c3_1⟩, r41_c3_2⟩, r41_c3_3⟩, r41_c3_4⟩ rfl (prices_nil))))

end Every.Band.Grid.K
