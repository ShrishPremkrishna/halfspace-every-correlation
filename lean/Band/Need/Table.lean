import Band.Need.Quad
import Band.Need.Product

/-! # The tilted moments that enter D, in closed form

Every integral is `2ρ c1` times a rational function of w = 1/ρ² = r². -/
noncomputable section
namespace Every.Need
open Real
variable {ρ : ℝ}

lemma gms {l : ℝ} (hl : 0 < l) : gm l 0 = 1 ∧ gm l 2 = 1/l ∧ gm l 4 = 3/l^2 ∧ gm l 6 = 15/l^3 ∧
    gm l 8 = 105/l^4 ∧ gm l 10 = 945/l^5 ∧ gm l 12 = 10395/l^6 := by
  have h0 := gm_zero hl
  have h2 := gm_step hl 0
  have h4 := gm_step hl 2
  have h6 := gm_step hl 4
  have h8 := gm_step hl 6
  have h10 := gm_step hl 8
  have h12 := gm_step hl 10
  norm_num at h2 h4 h6 h8 h10 h12
  rw [h0] at h2; rw [h2] at h4; rw [h4] at h6; rw [h6] at h8; rw [h8] at h10; rw [h10] at h12
  refine ⟨h0,?_,?_,?_,?_,?_,?_⟩
  · rw [h2]
  · rw [h4]; field_simp
  · rw [h6]; field_simp; norm_num
  · rw [h8]; field_simp; norm_num
  · rw [h10]; field_simp; norm_num
  · rw [h12]; field_simp; norm_num

lemma mom1 (l : ℝ) (j : ℕ) : mom l ρ 1 j = gm l (j+1)/ρ := by simp only [mom]
lemma mom2 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) : mom l ρ 2 j = (gm l j+gm l (j+2))/ρ^2 := by
  simp only [mom]; push_cast; field_simp; ring
lemma mom3 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) : mom l ρ 3 j = (3*gm l (j+1)+gm l (j+3))/ρ^3 := by
  simp only [mom]; push_cast; field_simp; ring
lemma mom4 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) :
    mom l ρ 4 j = (3*gm l j+6*gm l (j+2)+gm l (j+4))/ρ^4 := by
  simp only [mom]; push_cast; field_simp; ring
lemma mom5 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) :
    mom l ρ 5 j = (15*gm l (j+1)+10*gm l (j+3)+gm l (j+5))/ρ^5 := by
  simp only [mom]; push_cast; field_simp; ring
lemma moq1 (l : ℝ) (j : ℕ) : moq l ρ 1 j = gm l j/ρ := by simp only [moq]
lemma moq3 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) : moq l ρ 3 j = (3*gm l j+gm l (j+2))/ρ^3 := by
  simp only [moq,mom]; push_cast; field_simp; ring
lemma moq5 (hr : ρ ≠ 0) (l : ℝ) (j : ℕ) :
    moq l ρ 5 j = (15*gm l j+10*gm l (j+2)+gm l (j+4))/ρ^5 := by
  simp only [moq,mom]; push_cast; field_simp; ring

lemma wt_comm (ρ s t : ℝ) : wt ρ t s = wt ρ s t := by unfold wt; rw [add_comm]

lemma coshS (hr : 1 < ρ) {i : ℕ} (hi : Even i) (j : ℕ) :
    Has (fun s t => (s^i*t^j+t^i*s^j)*(cosh (ρ*s*t)*wt ρ s t)) (c1 ρ*(2*mom (ρ^2-1) ρ i j)) := by
  have h := cosh_block hr hi j
  refine ((h.add h.swap).congr fun s t _ _ => ?_).val (by ring)
  rw [wt_comm,show ρ*t*s = ρ*s*t by ring]; ring
lemma sinhS (hr : 1 < ρ) {i : ℕ} (hi : Odd i) (j : ℕ) :
    Has (fun s t => (s^i*t^j+t^i*s^j)*(sinh (ρ*s*t)*wt ρ s t)) (c1 ρ*(2*mom (ρ^2-1) ρ i j)) := by
  have h := sinh_block hr hi j
  refine ((h.add h.swap).congr fun s t _ _ => ?_).val (by ring)
  rw [wt_comm,show ρ*t*s = ρ*s*t by ring]; ring
lemma quotS (hr : 1 < ρ) {i : ℕ} (hi : Odd i) (j : ℕ) :
    Has (fun s t => (s^(i+1)*t^j+t^(i+1)*s^j)*(sinh (ρ*s*t)/(s*t)*wt ρ s t))
      (c1 ρ*(2*moq (ρ^2-1) ρ i j)) := by
  have h := quot_block hr hi j
  refine ((h.add h.swap).congr fun s t _ _ => ?_).val (by ring)
  rw [wt_comm,show ρ*t*s = ρ*s*t by ring,mul_comm t s]; ring

def F1 (w : ℝ) := w*(1-2*w)/12
def F6 (w : ℝ) := w*(15-4*w-24*w^2+16*w^3)/(90*(1-w))
def F3 (w : ℝ) := 12*w^3*(3*w+2)/(1-w)^3
def F44 (w : ℝ) := w^2*(4*w^2+4*w+27)/(48*(1-w)^2)
def F46 (w : ℝ) := 30*w^4*(17*w+4)/(1-w)^4
def F66 (w : ℝ) := 332640*w^6/(1-w)^6

lemma one_sub_w (hr : 1 < ρ) : 1-1/ρ^2 = (ρ^2-1)/ρ^2 := by
  have : ρ ≠ 0 := by linarith
  field_simp

theorem has_first (hr : 1 < ρ) :
    Has (fun s t => (o4 ρ s t*(cosh (ρ*s*t)/(s*t))-e4 ρ s t*(sinh (ρ*s*t)/(s*t)))*wt ρ s t)
      (2*ρ*c1 ρ*F1 (1/ρ^2)) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := (((coshS hr (i := 0) (by decide) 2).mul (ρ/3)).sub
    ((quotS hr (i := 3) (by decide) 0).mul (1/12))).sub
    ((quotS hr (i := 1) (by decide) 2).mul (ρ^2/4))
  refine (h.congr fun s t hs ht => ?_).val ?_
  · unfold e4 o4; field_simp; ring
  · rw [moq3 hr0,moq1,mom]
    norm_num only [g0,g2,g4]
    unfold F1
    have := hl.ne'
    field_simp; ring

theorem has_six (hr : 1 < ρ) :
    Has (fun s t => (o6 ρ s t*(cosh (ρ*s*t)/(s*t))-e6 ρ s t*(sinh (ρ*s*t)/(s*t)))*wt ρ s t)
      (2*ρ*c1 ρ*F6 (1/ρ^2)) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := ((((coshS hr (i := 0) (by decide) 4).mul (2*ρ/15)).add
    ((coshS hr (i := 2) (by decide) 2).mul (ρ*(1/9+ρ^2/3)/2))).sub
    ((quotS hr (i := 5) (by decide) 0).mul (1/45))).sub
    ((quotS hr (i := 1) (by decide) 4).mul (ρ^2/3))
  refine (h.congr fun s t hs ht => ?_).val ?_
  · unfold e6 o6; field_simp; ring
  · rw [moq5 hr0,moq1,mom2 hr0,mom]
    norm_num only [g0,g2,g4]
    unfold F6
    rw [one_sub_w hr]
    have := hl.ne'
    field_simp; ring

theorem has_three (hr : 1 < ρ) :
    Has (fun s t => (s^2+t^2)^3*(ρ*cosh (ρ*s*t))*wt ρ s t) (2*ρ*c1 ρ*F3 (1/ρ^2)) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := ((coshS hr (i := 0) (by decide) 6).mul ρ).add
    ((coshS hr (i := 2) (by decide) 4).mul (3*ρ))
  refine (h.congr fun s t hs ht => ?_).val ?_
  · ring
  · rw [mom2 hr0,mom]
    norm_num only [g0,g2,g4,g6]
    unfold F3
    rw [one_sub_w hr]
    have := hl.ne'
    field_simp; ring

theorem has_square (hr : 1 < ρ) :
    Has (fun s t => ((e4 ρ s t^2+o4 ρ s t^2)*(ρ*cosh (ρ*s*t))-
      2*(e4 ρ s t*o4 ρ s t)*(ρ*sinh (ρ*s*t)))*wt ρ s t) (4*(2*ρ*c1 ρ*F44 (1/ρ^2))/2) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := ((((coshS hr (i := 0) (by decide) 8).mul (ρ/144)).add
    ((coshS hr (i := 4) (by decide) 4).mul (ρ*(1/72+ρ^4/4+2*ρ^2/9)/2))).add
    ((coshS hr (i := 2) (by decide) 6).mul (ρ*(ρ^2/12+ρ^2/9)))).sub
    (((sinhS hr (i := 1) (by decide) 7).mul (ρ^2/18)).add
    ((sinhS hr (i := 3) (by decide) 5).mul (ρ^2/18+ρ^4/3)))
  refine (h.congr fun s t hs ht => ?_).val ?_
  · unfold e4 o4; ring
  · rw [mom1,mom2 hr0,mom3 hr0,mom4 hr0,mom]
    norm_num only [g0,g2,g4,g6,g8]
    unfold F44
    rw [one_sub_w hr]
    have := hl.ne'
    field_simp; ring

theorem has_cross (hr : 1 < ρ) :
    Has (fun s t => (e4 ρ s t*(s^2+t^2)^3*(ρ*cosh (ρ*s*t))-
      o4 ρ s t*(s^2+t^2)^3*(ρ*sinh (ρ*s*t)))*wt ρ s t) (2*ρ*c1 ρ*F46 (1/ρ^2)) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := ((((coshS hr (i := 0) (by decide) 10).mul (ρ/12)).add
    ((coshS hr (i := 2) (by decide) 8).mul (ρ*(1/4+ρ^2/2)))).add
    ((coshS hr (i := 4) (by decide) 6).mul (ρ*(1/3+3*ρ^2/2)))).sub
    ((((sinhS hr (i := 1) (by decide) 9).mul (ρ^2/3)).add
    ((sinhS hr (i := 3) (by decide) 7).mul (4*ρ^2/3))).add
    ((sinhS hr (i := 5) (by decide) 5).mul (ρ^2)))
  refine (h.congr fun s t hs ht => ?_).val ?_
  · unfold e4 o4; ring
  · rw [mom1,mom2 hr0,mom3 hr0,mom4 hr0,mom5 hr0,mom]
    norm_num only [g0,g2,g4,g6,g8,g10]
    unfold F46
    rw [one_sub_w hr]
    have := hl.ne'
    field_simp; ring

theorem has_twelve (hr : 1 < ρ) :
    Has (fun s t => 32*(s^12+t^12)*(ρ*cosh (ρ*s*t))*wt ρ s t) (2*ρ*c1 ρ*F66 (1/ρ^2)) := by
  have hr0 : ρ ≠ 0 := by linarith
  have hl : 0 < ρ^2-1 := by nlinarith
  obtain ⟨g0,g2,g4,g6,g8,g10,g12⟩ := gms hl
  have h := (coshS hr (i := 0) (by decide) 12).mul (32*ρ)
  refine (h.congr fun s t hs ht => ?_).val ?_
  · ring
  · rw [mom,g12]
    unfold F66
    rw [one_sub_w hr]
    have := hl.ne'
    field_simp; ring

end Every.Need
