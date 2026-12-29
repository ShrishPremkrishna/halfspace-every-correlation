import Band.Dual.Cert.TabL
import Band.Dual.Cert.TabH

/-! # `Arithmetic`: what is left is positive for `1/2 < r ≤ 9/10`. -/
namespace Every.Band.Dual

theorem arithmetic : Arithmetic := by
  intro w hw r _ hl hu
  simp only [drows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab0 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab1 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab2 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab3 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab4 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab5 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab6 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab7 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab8 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab9 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
  · exact Cert.of_run (by norm_num) (by norm_num) _ _ (by simp) Cert.tab10 (le_trans (by norm_num) hl) (hu.trans (by norm_num))
end Every.Band.Dual
