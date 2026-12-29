import Band.Polar.Cert.Sum
import Band.Polar.Cert.TabA
import Band.Polar.Cert.TabB
import Band.Polar.Cert.TabC
import Band.Polar.Cert.TabD
import Band.Polar.Cert.TabE
import Band.Polar.Cert.TabF
import Band.Polar.Cert.TabG

/-! # `PolarTab`: the inverse bound on the 81 cells at their three caps -/
noncomputable section
namespace Band.Cert
open Real Every.Band

lemma cells_eq : cells = part 0 20++part 20 10++part 30 10++part 40 10++part 50 10++part 60 10++part 70 11 := by rfl
lemma all_cells : ∀ z ∈ cells, chk3 z = true := by
  rw [cells_eq]
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with (((((h|h)|h)|h)|h)|h)|h
  · exact List.all_eq_true.mp tabA z h
  · exact List.all_eq_true.mp tabB z h
  · exact List.all_eq_true.mp tabC z h
  · exact List.all_eq_true.mp tabD z h
  · exact List.all_eq_true.mp tabE z h
  · exact List.all_eq_true.mp tabF z h
  · exact List.all_eq_true.mp tabG z h

lemma row_of {u : ℕ} (h9 : u ≤ 900) : ∃ ρ : ℚ, Row ρ ((dOf u:ℚ)/100) ∧ (u:ℚ)/1000 ≤ ρ := by
  have c (k : ℕ) (h : u ≤ k) : (u:ℚ) ≤ k := by exact_mod_cast h
  unfold dOf
  split
  · next h => exact ⟨71/100,by norm_num [Row,_root_.Band.PosTab.rows],by have := c _ h; push_cast at this; linarith⟩
  · split
    · next h => exact ⟨4/5,by norm_num [Row,_root_.Band.PosTab.rows],by have := c _ h; push_cast at this; linarith⟩
    · exact ⟨9/10,by norm_num [Row,_root_.Band.PosTab.rows],by have := c _ h9; push_cast at this; linarith⟩

/-- The two texts of the inverse norm. -/
lemma polar_text {r C R : ℝ} (h0 : 0 < r) (h : _root_.Band.Polar r C R) : Every.Band.Polar r C R := by
  intro n v hv hB
  have k := h v hv hB
  have e : (1-r^2)/r^2 = ell r := by unfold ell; field_simp
  have j : Jr r = JJ r := by unfold Jr JJ sig; ring
  rw [e,j] at k
  exact k

lemma chkC_polar {l u c R : ℕ} (h5 : 500 ≤ l) (h9 : u ≤ 900) (hc0 : 1 ≤ c) (hc : c ≤ 3000) (h : chkC l u c R = true) {r : ℝ}
    (hl : (l:ℝ)/1000 ≤ r) (hu : r ≤ (u:ℝ)/1000) : Every.Band.Polar r (c/10^5) (R/10^7) := by
  obtain ⟨ρ,row,hρ⟩ := row_of h9
  have : (500:ℝ) ≤ l := by exact_mod_cast h5
  exact polar_text (by linarith) (polar_cell row hρ h5 h9 hc0 hc h hl hu)
end Band.Cert

/-- **The inverse bound on every cell.** -/
theorem Every.Band.polarTab : Every.Band.PolarTab := by
  intro z hz r ⟨hl,hu⟩
  have h := _root_.Band.Cert.all_cells z hz
  simp only [_root_.Band.Cert.chk3,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5,h9⟩,a0⟩,a0'⟩,a1⟩,a1'⟩,a2⟩,a2'⟩,k0⟩,k1⟩,k2⟩ := h
  have p0 := _root_.Band.Cert.chkC_polar h5 h9 a0 a0' k0 hl hu
  have p1 : Every.Band.Polar r (z.c1/10^5) (z.R1/10^7) := by
    rcases k1 with ⟨e,e'⟩|k
    · rw [e,e']; exact p0
    · exact _root_.Band.Cert.chkC_polar h5 h9 a1 a1' k hl hu
  refine ⟨p0,p1,?_⟩
  rcases k2 with ⟨e,e'⟩|k
  · rw [e,e']; exact p1
  · exact _root_.Band.Cert.chkC_polar h5 h9 a2 a2' k hl hu
