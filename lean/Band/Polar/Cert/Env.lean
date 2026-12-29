import Band.Polar.Cert.Cell

/-! # The ingredients of a cell: each real quantity against its natural number -/
noncomputable section
namespace Band.Cert
open Real

variable {l u c i s : ℕ} {r q B D T a : ℝ}

lemma Up.sum3 {x y : ℝ} {a b : ℕ} (h : Up x a) (g : Up y b) : Up (x^3*y) (mu (cube a) b) := by
  rw [show x^3 = x*x*x by ring]; exact ((h.mul h).mul h).mul g
lemma Up.cube {x : ℝ} {a : ℕ} (h : Up x a) : Up (x^3) (cube a) := by
  rw [show x^3 = x*x*x by ring]; exact (h.mul h).mul h

lemma r_up (h0 : 0 ≤ r) (hu : r ≤ (u:ℝ)/1000) : Up r (rU u) := .rat h0 (by exact_mod_cast hu)
lemma w_up (h0 : 0 ≤ r) (hu : r ≤ (u:ℝ)/1000) : Up (r^2) (wU u) := by
  refine .rat (by positivity) ((pow_le_pow_left₀ h0 hu 2).trans_eq ?_); push_cast; ring
lemma w_lo (hl : (l:ℝ)/1000 ≤ r) : Lo (r^2) (wL l) := by
  refine (div_lo _ _).trans ?_
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) N0.le
  refine le_trans (le_of_eq ?_) this; push_cast; ring
lemma q_lo (h : 2*(i:ℝ)*128/(128*128+i*i) ≤ q) : Lo q (qL i) := by
  refine (div_lo _ _).trans ?_
  have := mul_le_mul_of_nonneg_right h N0.le
  refine le_trans (le_of_eq ?_) this; push_cast; ring
lemma q_up (h0 : 0 ≤ q) (h : q ≤ 2*((i:ℝ)+1)*128/(128*128+(i+1)*(i+1))) : Up q (qU i) := .rat h0 (by exact_mod_cast h)
lemma iq_up (hq : 0 < q) (h : 2*(i:ℝ)*128/(128*128+i*i) ≤ q) (hi : i ≠ 0) : Up (1/q) (iq i) := by
  have i0 : (0:ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  refine .rat (by positivity) ((one_div_le_one_div_of_le (by positivity) h).trans_eq ?_)
  rw [one_div_div]; push_cast; norm_num
lemma y_lo (hl : (l:ℝ)/1000 ≤ r) (h : Lo q (qL i)) : Lo (r*q) (yL l i) := by
  refine (div_lo _ _).trans ?_
  have := mul_le_mul hl h (Nat.cast_nonneg _) (le_trans (by positivity) hl)
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring)); push_cast; ring

/-- `x - y` and its absolute value from one-sided bounds. -/
lemma diff_up {x y : ℝ} {b b' : ℕ} (h : Up x b) (g : Lo y b') : (x-y)*N ≤ (b-b' : ℕ) := by
  have := sub_up b b'; unfold Lo at g; linarith [h.le]
lemma P_up {yl yu : ℕ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hw : Up (r^2) (wU u)) (hw' : Lo (r^2) (wL l)) (hy : Up (r*q) yu) (hy' : Lo (r*q) yl) :
    Up (Pq r q) (PU (wU u) (wL l) yl yu) := by
  have A : Up |r^2-r*q| (max (wU u-yl) (yu-wL l)) := by
    refine ⟨abs_nonneg _,?_⟩
    rw [← abs_of_pos N0,← abs_mul,abs_le']
    have a1 := diff_up hw hy'
    have a2 := diff_up hy hw'
    push_cast
    exact ⟨le_max_of_le_left (a1),le_max_of_le_right (by linarith)⟩
  have W : Up (1-r^2) (N-wL l) := ⟨by nlinarith,diff_up .one hw'⟩
  have e : Pq r q = |r^2-r*q| * |r^2-r*q|/3+(1-r^2)*(r*q*(r*q))/6 := by unfold Pq; rw [abs_mul_abs_self]; ring
  rw [e]; unfold PU
  exact ((A.mul A).ndiv (by norm_num)).add ((W.mul (hy.mul hy)).ndiv (by norm_num))
lemma V_up {yu : ℕ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hw' : Lo (r^2) (wL l)) (hy : Up (r*q) yu) : Up (Vq r q) (VU (wL l) yu) := by
  have W : Up (1-r^2) (N-wL l) := ⟨by nlinarith,diff_up .one hw'⟩
  have A : Up (max (r*q-r^2) 0) (yu-wL l) := by
    refine ⟨le_max_right _ _,?_⟩
    rw [max_mul_of_nonneg _ _ N0.le,zero_mul]; exact max_le (diff_up hy hw') (Nat.cast_nonneg _)
  have A' : Up (max (7*(r*q)-6*r^2) 0) (7*yu-6*wL l) := by
    refine ⟨le_max_right _ _,?_⟩
    rw [max_mul_of_nonneg _ _ N0.le,zero_mul]
    refine max_le (diff_up (hy.nmul (by norm_num)) ?_) (Nat.cast_nonneg _)
    unfold Lo at *; push_cast; linarith
  have e : Vq r q = 8*(max (r*q-r^2) 0*max (r*q-r^2) 0*max (r*q-r^2) 0)/45+(1-r^2)*(r*q*(r*q))*max (7*(r*q)-6*r^2) 0/45 := by
    unfold Vq; ring
  rw [e]; unfold VU
  exact ((((A.mul A).mul A).nmul (by norm_num)).ndiv (by norm_num)).add (((W.mul (hy.mul hy)).mul A').ndiv (by norm_num))
lemma H_up {w yu : ℕ} (hw : Up (r^2) w) (hy : Up (r*q) yu) : Up (Hq r q) (HU w yu) := by
  have e : Hq r q = 4*(r^2*r^2)/3+19*(r*q*(r*q))/20 := by unfold Hq; ring
  rw [e]; unfold HU
  exact (((hw.mul hw).nmul (by norm_num)).ndiv (by norm_num)).add (((hy.mul hy).nmul (by norm_num)).ndiv (by norm_num))
/-- `a = 1-w-(r-w)q` decreases in `r` and `q`. -/
lemma a_lo (h5 : 1/2 ≤ r) (hu : r ≤ (u:ℝ)/1000) (hu9 : u ≤ 900) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hq : Up q (qU i)) :
    Lo (1-r^2-(r-r^2)*q) (aL u i) := by
  have u9 : (u:ℝ) ≤ 900 := by exact_mod_cast hu9
  set v := (u:ℝ)/1000 with hv
  have v9 : v ≤ 0.9 := by rw [hv]; linarith
  have X : Up (r^2+(v-v^2)*q) (wU u+mu (du (u*(1000-u)*N) 1000000) (qU i)) := by
    refine (w_up (by linarith) hu).add (.mul (.rat (by nlinarith) (le_of_eq ?_)) hq)
    push_cast [Nat.cast_sub (hu9.trans (by norm_num) : u ≤ 1000)]; rw [hv]; ring
  have Y : Up (v^2+(v-v^2)*q) (wU u+mu (du (u*(1000-u)*N) 1000000) (qU i)) := by
    refine (w_up (by linarith) le_rfl).add (.mul (.rat (by nlinarith) (le_of_eq ?_)) hq)
    push_cast [Nat.cast_sub (hu9.trans (by norm_num) : u ≤ 1000)]; rw [hv]; ring
  have v5 : 0.5 ≤ v := by linarith
  have m : v^2+(v-v^2)*q ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-v^2 by nlinarith),mul_nonneg h0 (show 0 ≤ 1-v by linarith)]
  have := Lo.sub (b := N) (y := 1) (by simp) Y m
  have k : 1-(v^2+(v-v^2)*q) ≤ 1-r^2-(r-r^2)*q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (mul_nonneg (show 0 ≤ v+r by linarith) (sub_nonneg.mpr h1)) h0)]
  exact this.trans (mul_le_mul_of_nonneg_right k N0.le)
lemma inv_up {x : ℝ} {b : ℕ} (h : Lo x b) (hb : 0 < b) : Up (1/x) (du (N*N) b) := .inv h hb
lemma δ_up (hB : 0 < B) (hC : B ≤ (c:ℝ)/100000) (hD0 : 0 ≤ D) (hD : D ≤ √B*B) (hs : c*(N*N) ≤ s*s*100000) : Up (D/B) s := by
  have h1 : D/B ≤ √B := (div_le_iff₀ hB).mpr hD
  have h2 : √B*N ≤ s := by
    refine (pow_le_pow_iff_left₀ (by have := N0; positivity) (Nat.cast_nonneg _) two_ne_zero).mp ?_
    rw [mul_pow,sq_sqrt hB.le]
    have h3 : (c:ℝ)*(N*N) ≤ s*s*100000 := by exact_mod_cast hs
    have h4 := mul_le_mul_of_nonneg_right hC (show (0:ℝ) ≤ N*N by have := N0; positivity)
    linarith
  exact ⟨div_nonneg hD0 hB.le,(mul_le_mul_of_nonneg_right h1 N0.le).trans h2⟩
lemma m_up (k : ℕ) {f : ℕ} (hB : 0 < B) (hC : B ≤ (c:ℝ)/100000) (hf : k.factorial = 48*f) : Up (mR B k) (mU c (k+1) f) := by
  have h3 := pow_le_pow_left₀ hB.le hC 3
  refine .rat (by unfold mR; positivity) ?_
  unfold mR
  rw [hf,show (0.74:ℝ) = 37/50 by norm_num,div_pow]
  have h : B^3/48*(((48*f : ℕ):ℝ)/(37^(k+1)/50^(k+1))) = B^3*(f*50^(k+1)/37^(k+1)) := by push_cast; field_simp
  rw [h]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  push_cast; field_simp; norm_num; ring
end Band.Cert
