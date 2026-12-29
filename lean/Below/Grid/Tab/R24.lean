import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 48 -/
theorem r48_s : r48.side = true := by decide +kernel
theorem r48_b0 : r48.blk 0 64 = (⟨1143937202359760632020, 1143937202359760648933, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r48_b1 : r48.blk 64 64 = (⟨605741862000929211362, 605741862000929225500, true⟩, ⟨163188780092843558, 163188780092843905, true⟩, ⟨1698711960935783416, 1698711960935783656, true⟩) := by decide +kernel
theorem r48_b2 : r48.blk 128 64 = (⟨232513464579897575423, 232513464579897584109, true⟩, ⟨1852471002147816, 1852471002148276, true⟩, ⟨837173391968854804, 837173391968855200, true⟩) := by decide +kernel
theorem r48_b3 : r48.blk 192 64 = (⟨71197929806251108337, 71197929806251112572, true⟩, ⟨5457787281, 5457787534, true⟩, ⟨1291263147484507, 1291263147484729, true⟩) := by decide +kernel
theorem r48_b4 : r48.blk 256 64 = (⟨20805487673873993361, 20805487673873995150, true⟩, ⟨3960, 4087, true⟩, ⟨1111519946806, 1111519946990, true⟩) := by decide +kernel
theorem r48_b5 : r48.blk 320 64 = (⟨7741910241291592123, 7741910241291593030, true⟩, ⟨0, 64, true⟩, ⟨3028715737, 3028715900, true⟩) := by decide +kernel
theorem r48_b6 : r48.blk 384 64 = (⟨4503412735696913153, 4503412735696913792, true⟩, ⟨0, 64, true⟩, ⟨111665292, 111665434, true⟩) := by decide +kernel
theorem r48_b7 : r48.blk 448 64 = (⟨4522053083463367692, 4522053083463368338, true⟩, ⟨0, 64, true⟩, ⟨172917935, 172918058, true⟩) := by decide +kernel
theorem r48_b8 : r48.blk 512 64 = (⟨7506481636964773698, 7506481636964774619, true⟩, ⟨0, 64, true⟩, ⟨8223626057, 8223626175, true⟩) := by decide +kernel
theorem r48_b9 : r48.blk 576 64 = (⟨17063864823292830756, 17063864823292832447, true⟩, ⟨51786, 51866, true⟩, ⟨2836751548822, 2836751548929, true⟩) := by decide +kernel
theorem r48_b10 : r48.blk 640 64 = (⟨38179460473812096685, 38179460473812099661, true⟩, ⟨18515211878, 18515211959, true⟩, ⟨1367047487965773, 1367047487965871, true⟩) := by decide +kernel
theorem r48_b11 : r48.blk 704 64 = (⟨39851453846665515073, 39851453846665517601, true⟩, ⟨181853708988159, 181853708988236, true⟩, ⟨85416875659954843, 85416875659954955, true⟩) := by decide +kernel
def r48_L : List I3 := [(⟨1143937202359760632020, 1143937202359760648933, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨605741862000929211362, 605741862000929225500, true⟩, ⟨163188780092843558, 163188780092843905, true⟩, ⟨1698711960935783416, 1698711960935783656, true⟩), (⟨232513464579897575423, 232513464579897584109, true⟩, ⟨1852471002147816, 1852471002148276, true⟩, ⟨837173391968854804, 837173391968855200, true⟩), (⟨71197929806251108337, 71197929806251112572, true⟩, ⟨5457787281, 5457787534, true⟩, ⟨1291263147484507, 1291263147484729, true⟩), (⟨20805487673873993361, 20805487673873995150, true⟩, ⟨3960, 4087, true⟩, ⟨1111519946806, 1111519946990, true⟩), (⟨7741910241291592123, 7741910241291593030, true⟩, ⟨0, 64, true⟩, ⟨3028715737, 3028715900, true⟩), (⟨4503412735696913153, 4503412735696913792, true⟩, ⟨0, 64, true⟩, ⟨111665292, 111665434, true⟩), (⟨4522053083463367692, 4522053083463368338, true⟩, ⟨0, 64, true⟩, ⟨172917935, 172918058, true⟩), (⟨7506481636964773698, 7506481636964774619, true⟩, ⟨0, 64, true⟩, ⟨8223626057, 8223626175, true⟩), (⟨17063864823292830756, 17063864823292832447, true⟩, ⟨51786, 51866, true⟩, ⟨2836751548822, 2836751548929, true⟩), (⟨38179460473812096685, 38179460473812099661, true⟩, ⟨18515211878, 18515211959, true⟩, ⟨1367047487965773, 1367047487965871, true⟩), (⟨39851453846665515073, 39851453846665517601, true⟩, ⟨181853708988159, 181853708988236, true⟩, ⟨85416875659954843, 85416875659954955, true⟩)]
theorem r48_m : r48.main = true := main_blks 64 r48_L ⟨r48_b0, r48_b1, r48_b2, r48_b3, r48_b4, r48_b5, r48_b6, r48_b7, r48_b8, r48_b9, r48_b10, r48_b11, trivial⟩ rfl (by decide +kernel)
def r48_p3 : List ℤ × ℕ := ([24251, 130221, 0, 296009, 0, 0], 131)
theorem r48_d3 : r48.pre 3 r48_p3 = true := by decide +kernel
theorem r48_c3_0 : r48.cells 3 r48_p3 0 16 = true := by decide +kernel
theorem r48_c3_1 : r48.cells 3 r48_p3 16 16 = true := by decide +kernel
theorem r48_c3_2 : r48.cells 3 r48_p3 32 16 = true := by decide +kernel
theorem r48_c3_3 : r48.cells 3 r48_p3 48 16 = true := by decide +kernel
theorem r48_c3_4 : r48.cells 3 r48_p3 64 16 = true := by decide +kernel
theorem r48_c3_5 : r48.cells 3 r48_p3 80 16 = true := by decide +kernel
theorem r48_c3_6 : r48.cells 3 r48_p3 96 16 = true := by decide +kernel
def r48_p2 : List ℤ × ℕ := ([5110, 0, -4729, 0, 0, 0], 1)
theorem r48_d2 : r48.pre 2 r48_p2 = true := by decide +kernel
theorem r48_c2_0 : r48.cells 2 r48_p2 0 24 = true := by decide +kernel
def r48_p1 : List ℤ × ℕ := ([26, 5143, 0, 0, 0, 0], 1)
theorem r48_d1 : r48.pre 1 r48_p1 = true := by decide +kernel
theorem r48_c1_0 : r48.cells 1 r48_p1 0 24 = true := by decide +kernel
theorem r48_ok : r48.ok = true := ok_of r48_s r48_m (prices_cls 24 1 (by decide) r48_d1 ⟨trivial, r48_c1_0⟩ rfl (prices_cls 24 1 (by decide) r48_d2 ⟨trivial, r48_c2_0⟩ rfl (prices_cls 16 7 (by decide) r48_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r48_c3_0⟩, r48_c3_1⟩, r48_c3_2⟩, r48_c3_3⟩, r48_c3_4⟩, r48_c3_5⟩, r48_c3_6⟩ rfl (prices_nil))))

/-! ## Row 49 -/
theorem r49_s : r49.side = true := by decide +kernel
theorem r49_b0 : r49.blk 0 64 = (⟨1039289663024458585830, 1039289663024458599478, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩) := by decide +kernel
theorem r49_b1 : r49.blk 64 64 = (⟨464452957949326755139, 464452957949326763131, true⟩, ⟨30010143345502447, 30010143345502698, true⟩, ⟨534102177796822165, 534102177796822284, true⟩) := by decide +kernel
theorem r49_b2 : r49.blk 128 64 = (⟨135071096455654256495, 135071096455654260116, true⟩, ⟨7014925576467, 7014925576702, true⟩, ⟨45574019605587945, 45574019605588155, true⟩) := by decide +kernel
theorem r49_b3 : r49.blk 192 64 = (⟨45808517271146926903, 45808517271146928639, true⟩, ⟨8326388, 8326529, true⟩, ⟨57914316746569, 57914316746728, true⟩) := by decide +kernel
theorem r49_b4 : r49.blk 256 64 = (⟨29895172020452218814, 29895172020452220177, true⟩, ⟨20704, 20823, true⟩, ⟨4179521139383, 4179521139509, true⟩) := by decide +kernel
theorem r49_b5 : r49.blk 320 64 = (⟨36254696363782595289, 36254696363782596927, true⟩, ⟨4581869, 4581961, true⟩, ⟨37149478517272, 37149478517388, true⟩) := by decide +kernel
theorem r49_b6 : r49.blk 384 64 = (⟨67780049508707282767, 67780049508707285602, true⟩, ⟨455165568090, 455165568166, true⟩, ⟨8068650183923895, 8068650183924005, true⟩) := by decide +kernel
theorem r49_b7 : r49.blk 448 64 = (⟨73960099266015037372, 73960099266015040066, true⟩, ⟨5057604311921590, 5057604311921664, true⟩, ⟨542996744374152318, 542996744374152479, true⟩) := by decide +kernel
def r49_L : List I3 := [(⟨1039289663024458585830, 1039289663024458599478, true⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩), (⟨464452957949326755139, 464452957949326763131, true⟩, ⟨30010143345502447, 30010143345502698, true⟩, ⟨534102177796822165, 534102177796822284, true⟩), (⟨135071096455654256495, 135071096455654260116, true⟩, ⟨7014925576467, 7014925576702, true⟩, ⟨45574019605587945, 45574019605588155, true⟩), (⟨45808517271146926903, 45808517271146928639, true⟩, ⟨8326388, 8326529, true⟩, ⟨57914316746569, 57914316746728, true⟩), (⟨29895172020452218814, 29895172020452220177, true⟩, ⟨20704, 20823, true⟩, ⟨4179521139383, 4179521139509, true⟩), (⟨36254696363782595289, 36254696363782596927, true⟩, ⟨4581869, 4581961, true⟩, ⟨37149478517272, 37149478517388, true⟩), (⟨67780049508707282767, 67780049508707285602, true⟩, ⟨455165568090, 455165568166, true⟩, ⟨8068650183923895, 8068650183924005, true⟩), (⟨73960099266015037372, 73960099266015040066, true⟩, ⟨5057604311921590, 5057604311921664, true⟩, ⟨542996744374152318, 542996744374152479, true⟩)]
theorem r49_m : r49.main = true := main_blks 64 r49_L ⟨r49_b0, r49_b1, r49_b2, r49_b3, r49_b4, r49_b5, r49_b6, r49_b7, trivial⟩ rfl (by decide +kernel)
def r49_p3 : List ℤ × ℕ := ([-36197, 0, 364669, 67693, 120634, 144188], 89)
theorem r49_d3 : r49.pre 3 r49_p3 = true := by decide +kernel
theorem r49_c3_0 : r49.cells 3 r49_p3 0 16 = true := by decide +kernel
theorem r49_c3_1 : r49.cells 3 r49_p3 16 16 = true := by decide +kernel
theorem r49_c3_2 : r49.cells 3 r49_p3 32 16 = true := by decide +kernel
theorem r49_c3_3 : r49.cells 3 r49_p3 48 16 = true := by decide +kernel
theorem r49_c3_4 : r49.cells 3 r49_p3 64 16 = true := by decide +kernel
theorem r49_c3_5 : r49.cells 3 r49_p3 80 16 = true := by decide +kernel
theorem r49_c3_6 : r49.cells 3 r49_p3 96 16 = true := by decide +kernel
def r49_p2 : List ℤ × ℕ := ([3812, -2560, 0, 0, 528, 0], 42)
theorem r49_d2 : r49.pre 2 r49_p2 = true := by decide +kernel
theorem r49_c2_0 : r49.cells 2 r49_p2 0 24 = true := by decide +kernel
def r49_p1 : List ℤ × ℕ := ([17, 3609, 907, 0, 0, 0], 29)
theorem r49_d1 : r49.pre 1 r49_p1 = true := by decide +kernel
theorem r49_c1_0 : r49.cells 1 r49_p1 0 24 = true := by decide +kernel
theorem r49_ok : r49.ok = true := ok_of r49_s r49_m (prices_cls 24 1 (by decide) r49_d1 ⟨trivial, r49_c1_0⟩ rfl (prices_cls 24 1 (by decide) r49_d2 ⟨trivial, r49_c2_0⟩ rfl (prices_cls 16 7 (by decide) r49_d3 ⟨⟨⟨⟨⟨⟨⟨trivial, r49_c3_0⟩, r49_c3_1⟩, r49_c3_2⟩, r49_c3_3⟩, r49_c3_4⟩, r49_c3_5⟩, r49_c3_6⟩ rfl (prices_nil))))

end Every.Band.Grid.K
