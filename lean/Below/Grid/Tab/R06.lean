import Below.Grid.Split

/-! Rows of the certificate, checked by the kernel. -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert

/-! ## Row 12 -/
theorem r12_s : r12.side = true := by decide +kernel
theorem r12_b0 : r12.blk 0 64 = (⟨454811599322725755503, 454811599322725768459, true⟩, ⟨2169836444032, 2169836444413, true⟩, ⟨113293823890993860, 113293823890994107, true⟩) := by decide +kernel
theorem r12_b1 : r12.blk 64 64 = (⟨382719098183691572, 382719098183691836, true⟩, ⟨0, 137, true⟩, ⟨779603, 779751, true⟩) := by decide +kernel
theorem r12_b2 : r12.blk 128 64 = (⟨12386909794446, 12386909794613, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r12_b3 : r12.blk 192 64 = (⟨143253434515631, 143253434515772, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r12_b4 : r12.blk 256 64 = (⟨706594308789228256, 706594308789228523, true⟩, ⟨4023, 4088, true⟩, ⟨81879422262, 81879422340, true⟩) := by decide +kernel
def r12_L : List I3 := [(⟨454811599322725755503, 454811599322725768459, true⟩, ⟨2169836444032, 2169836444413, true⟩, ⟨113293823890993860, 113293823890994107, true⟩), (⟨382719098183691572, 382719098183691836, true⟩, ⟨0, 137, true⟩, ⟨779603, 779751, true⟩), (⟨12386909794446, 12386909794613, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨143253434515631, 143253434515772, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨706594308789228256, 706594308789228523, true⟩, ⟨4023, 4088, true⟩, ⟨81879422262, 81879422340, true⟩)]
theorem r12_m : r12.main = true := main_blks 64 r12_L ⟨r12_b0, r12_b1, r12_b2, r12_b3, r12_b4, trivial⟩ rfl (by decide +kernel)
def r12_p4 : List ℤ × ℕ := ([-911, 6689, 7515, 0, 1945, 16363], 17)
theorem r12_d4 : r12.pre 4 r12_p4 = true := by decide +kernel
theorem r12_c4_0 : r12.cells 4 r12_p4 0 24 = true := by decide +kernel
def r12_p3 : List ℤ × ℕ := ([-162, 0, 252969, 280268, 0, 106506], 1086)
theorem r12_d3 : r12.pre 3 r12_p3 = true := by decide +kernel
theorem r12_c3_0 : r12.cells 3 r12_p3 0 16 = true := by decide +kernel
theorem r12_c3_1 : r12.cells 3 r12_p3 16 16 = true := by decide +kernel
theorem r12_c3_2 : r12.cells 3 r12_p3 32 16 = true := by decide +kernel
theorem r12_c3_3 : r12.cells 3 r12_p3 48 16 = true := by decide +kernel
def r12_p2 : List ℤ × ℕ := ([1255, 0, -1041, 0, 0, 0], 34)
theorem r12_d2 : r12.pre 2 r12_p2 = true := by decide +kernel
theorem r12_c2_0 : r12.cells 2 r12_p2 0 24 = true := by decide +kernel
def r12_p1 : List ℤ × ℕ := ([114, 2934, 0, 0, 0, 0], 47)
theorem r12_d1 : r12.pre 1 r12_p1 = true := by decide +kernel
theorem r12_c1_0 : r12.cells 1 r12_p1 0 24 = true := by decide +kernel
theorem r12_ok : r12.ok = true := ok_of r12_s r12_m (prices_cls 24 1 (by decide) r12_d1 ⟨trivial, r12_c1_0⟩ rfl (prices_cls 24 1 (by decide) r12_d2 ⟨trivial, r12_c2_0⟩ rfl (prices_cls 16 4 (by decide) r12_d3 ⟨⟨⟨⟨trivial, r12_c3_0⟩, r12_c3_1⟩, r12_c3_2⟩, r12_c3_3⟩ rfl (prices_cls 24 1 (by decide) r12_d4 ⟨trivial, r12_c4_0⟩ rfl (prices_nil)))))

/-! ## Row 13 -/
theorem r13_s : r13.side = true := by decide +kernel
theorem r13_b0 : r13.blk 0 64 = (⟨374432957460864955659, 374432957460864976518, true⟩, ⟨2856772884669, 2856772885176, true⟩, ⟨99281063930322929, 99281063930323258, true⟩) := by decide +kernel
theorem r13_b1 : r13.blk 64 64 = (⟨17741022831338018, 17741022831338207, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩) := by decide +kernel
theorem r13_b2 : r13.blk 128 64 = (⟨2505409156, 2505409323, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r13_b3 : r13.blk 192 64 = (⟨150497468105, 150497468251, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩) := by decide +kernel
theorem r13_b4 : r13.blk 256 64 = (⟨95816537454285136, 95816537454285286, true⟩, ⟨0, 64, true⟩, ⟨28317013, 28317084, true⟩) := by decide +kernel
def r13_L : List I3 := [(⟨374432957460864955659, 374432957460864976518, true⟩, ⟨2856772884669, 2856772885176, true⟩, ⟨99281063930322929, 99281063930323258, true⟩), (⟨17741022831338018, 17741022831338207, true⟩, ⟨0, 137, true⟩, ⟨0, 116, true⟩), (⟨2505409156, 2505409323, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨150497468105, 150497468251, true⟩, ⟨0, 64, true⟩, ⟨0, 64, true⟩), (⟨95816537454285136, 95816537454285286, true⟩, ⟨0, 64, true⟩, ⟨28317013, 28317084, true⟩)]
theorem r13_m : r13.main = true := main_blks 64 r13_L ⟨r13_b0, r13_b1, r13_b2, r13_b3, r13_b4, trivial⟩ rfl (by decide +kernel)
def r13_p4 : List ℤ × ℕ := ([641, 15298, 0, 14385, 0, 0], 1)
theorem r13_d4 : r13.pre 4 r13_p4 = true := by decide +kernel
theorem r13_c4_0 : r13.cells 4 r13_p4 0 24 = true := by decide +kernel
def r13_p3 : List ℤ × ℕ := ([6379, 238192, 0, 244882, 0, 0], 115)
theorem r13_d3 : r13.pre 3 r13_p3 = true := by decide +kernel
theorem r13_c3_0 : r13.cells 3 r13_p3 0 16 = true := by decide +kernel
theorem r13_c3_1 : r13.cells 3 r13_p3 16 16 = true := by decide +kernel
theorem r13_c3_2 : r13.cells 3 r13_p3 32 16 = true := by decide +kernel
theorem r13_c3_3 : r13.cells 3 r13_p3 48 16 = true := by decide +kernel
def r13_p2 : List ℤ × ℕ := ([1243, 0, -753, 0, 0, 0], 64)
theorem r13_d2 : r13.pre 2 r13_p2 = true := by decide +kernel
theorem r13_c2_0 : r13.cells 2 r13_p2 0 24 = true := by decide +kernel
def r13_p1 : List ℤ × ℕ := ([112, 3304, -824, 0, 0, 0], 46)
theorem r13_d1 : r13.pre 1 r13_p1 = true := by decide +kernel
theorem r13_c1_0 : r13.cells 1 r13_p1 0 24 = true := by decide +kernel
theorem r13_ok : r13.ok = true := ok_of r13_s r13_m (prices_cls 24 1 (by decide) r13_d1 ⟨trivial, r13_c1_0⟩ rfl (prices_cls 24 1 (by decide) r13_d2 ⟨trivial, r13_c2_0⟩ rfl (prices_cls 16 4 (by decide) r13_d3 ⟨⟨⟨⟨trivial, r13_c3_0⟩, r13_c3_1⟩, r13_c3_2⟩, r13_c3_3⟩ rfl (prices_cls 24 1 (by decide) r13_d4 ⟨trivial, r13_c4_0⟩ rfl (prices_nil)))))

end Every.Band.Grid.K
