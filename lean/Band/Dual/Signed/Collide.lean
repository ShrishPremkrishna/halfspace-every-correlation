import Band.Dual.Interfaces
import Band.Dual.Signed.Draws
import Band.Dual.Signed.Series

/-! # Collisions: `DrawsA`, `DrawsD` -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
open scoped Nat
noncomputable section
variable {n : ℕ}

/-- A sum over the sets of odd size, by size. -/
theorem odd_sum {F : Finset (Fin n) → ℝ} (hF : ∀ S, ¬ Odd S.card → F S = 0) :
    HasSum (fun l : ℕ => ∑ S ∈ univ.powersetCard (2 * l + 1), F S) (∑ S, F S) := by
  have h : ∑ l ∈ range (n + 1), ∑ S ∈ univ.powersetCard (2 * l + 1), F S = ∑ S, F S := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := fun S : Finset (Fin n) => S.card / 2)
      (fun S _ => by have := card_le_univ S; rw [Fintype.card_fin] at this; simp only [mem_range]; omega)]
    refine sum_congr rfl fun l _ => ?_
    refine sum_subset (fun S hS => ?_) fun S hS h => hF S fun ho => h ?_
    · have := (mem_powersetCard.1 hS).2
      simp only [mem_filter, mem_univ, true_and]; omega
    · simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨k, hk⟩ := ho
      exact mem_powersetCard.2 ⟨subset_univ _, by omega⟩
  rw [← h]
  refine hasSum_sum_of_ne_finset_zero fun l hl => ?_
  rw [powersetCard_eq_empty.2, sum_empty]
  rw [card_univ, Fintype.card_fin]; simp only [mem_range] at hl; omega

theorem gsq (l : ℕ) : aj l * ((2 * l + 1)! : ℕ) = k0 ^ 2 * ((2 * l - 1)‼ : ℕ) ^ 2 := by
  have : (((2 * l + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [aj, k0_sq, Ko]; field_simp

theorem dfac_succ (l : ℕ) : (2 * (l + 1) - 1)‼ = (2 * l + 1) * (2 * l - 1)‼ := by
  rcases l with _ | l
  · rfl
  · exact Nat.doubleFactorial_add_two _

/-- The coefficients are those of `Erasure`. -/
theorem aj_era (l : ℕ) : Erasure.aj (2 * l + 1) = aj l := by
  induction l with
  | zero => rw [Erasure.aj_one, aj]; simp [Ko]
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, aj_step, ih, aj, aj, dfac_succ, show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring,
      Nat.factorial_succ (2 * l + 1 + 1), Nat.factorial_succ (2 * l + 1)]
    push_cast; field_simp; ring

theorem aj_pos (l : ℕ) : 0 ≤ aj l := aj_era l ▸ Erasure.aj_nonneg _

theorem ec_aj (l : ℕ) : ec l = (2 * l + 1) * aj l := by rw [ec, aj_era]

theorem Hr_odd {v : Fin n → ℝ} {S : Finset (Fin n)} {l : ℕ} (h : S ∈ univ.powersetCard (2 * l + 1)) :
    Hr v S = k0 * (-1) ^ l * ((2 * l - 1)‼ : ℕ) * ∏ i ∈ S, v i := by
  have h1 := (mem_powersetCard.1 h).2
  rw [Hr, h1, ite_eq_left ⟨l, rfl⟩, show (2 * l + 1 - 1) / 2 = l by omega, show 2 * l + 1 - 2 = 2 * l - 1 by omega]

theorem Hr_even {v : Fin n → ℝ} {S : Finset (Fin n)} (h : ¬ Odd S.card) : Hr v S = 0 := ite_eq_right h

abbrev sq2 (v : Fin n → ℝ) (i : Fin n) : ℝ := v i ^ 2

theorem Lz_sum (v : Fin n → ℝ) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasSum (fun l : ℕ => aj l * (z ^ 2) ^ l * (1 - QQ univ (sq2 v) (2 * l + 1))) (Lz z v) := by
  have a := odd_sum (F := fun S => z ^ (S.card - 1) * Hr v S ^ 2) fun S h => by rw [Hr_even h]; simp
  have j := aj_sum h0 h1
  simp only [aj_era] at j
  refine (j.sub a).congr_fun fun l => ?_
  have e : ∀ S ∈ univ.powersetCard (2 * l + 1), z ^ (S.card - 1) * Hr v S ^ 2 =
      (z ^ 2) ^ l * (aj l * ((2 * l + 1)! : ℕ)) * ∏ i ∈ S, sq2 v i := fun S hS => by
    rw [Hr_odd hS, (mem_powersetCard.1 hS).2, gsq, prod_pow, Nat.add_sub_cancel, pow_mul]
    have : ((-1 : ℝ) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (z ^ 2) ^ l * (k0 * ((2 * l - 1)‼ : ℕ) * ∏ i ∈ S, v i) ^ 2 * this
  rw [sum_congr rfl e, ← mul_sum, QQ]; ring

/-! ## The three sums of `Draws` -/

def s3 (z : ℝ) : ℝ := Ko * uz z * (3 * (z ^ 2 / (1 - z ^ 2)) ^ 2 + z ^ 2 / (1 - z ^ 2)) / 3
def s4 (z : ℝ) : ℝ := Ko * uz z * (15 * (z ^ 2 / (1 - z ^ 2)) ^ 3 + 9 * (z ^ 2 / (1 - z ^ 2)) ^ 2) / 8

theorem c_sums {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasSum (fun l : ℕ => aj l * (z ^ 2) ^ l * ((2 * l + 1) * (2 * l) / 2)) (cz z) ∧
    HasSum (fun l : ℕ => aj l * (z ^ 2) ^ l * ((2 * l + 1) * (2 * l) * (2 * l - 1) / 3)) (s3 z) ∧
    HasSum (fun l : ℕ => aj l * (z ^ 2) ^ l * ((2 * l + 1) * (2 * l) * (2 * l - 1) * (2 * l - 2) / 8)) (s4 z) := by
  have hz : z ^ 2 < 1 := by nlinarith
  obtain ⟨-, a, b, c⟩ := ec_sums (sq_nonneg z) hz
  have hs := sq_sqrt (show 0 ≤ 1 - z ^ 2 by linarith)
  have hs0 : √(1 - z ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := (a.div_const 2).congr_fun (g := fun l : ℕ => aj l * (z ^ 2) ^ l * ((2 * l + 1) * (2 * l) / 2)) fun l => by rw [ec_aj]; ring
    convert h using 1
    rw [cz, uz, Ko]
    generalize √(1 - z ^ 2) = q at hs hs0 ⊢
    rw [← hs]; field_simp
  · refine (b.div_const 3).congr_fun fun l => ?_
    rw [ec_aj]; ring
  · refine (c.div_const 8).congr_fun fun l => ?_
    rw [ec_aj]; ring

/-- What `1 - QQ` is short of the pairs. -/
def er (B D : ℝ) (l : ℕ) : ℝ := (2 * l + 1) * (2 * l) * (2 * l - 1) / 3 * D + (2 * l + 1) * (2 * l) * (2 * l - 1) * (2 * l - 2) / 8 * B ^ 2

theorem B4_eq (v : Fin n → ℝ) : ∑ i, sq2 v i ^ 2 = B4 v := by rw [B4]; exact sum_congr rfl fun i _ => by rw [sq2]; ring
theorem D6_eq (v : Fin n → ℝ) : ∑ i, sq2 v i ^ 3 = D6 v := by rw [D6]; exact sum_congr rfl fun i _ => by rw [sq2]; ring

theorem pair_bounds {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (l : ℕ) :
    (2 * l + 1) * (2 * l) / 2 * B4 v - er (B4 v) (D6 v) l ≤ 1 - QQ univ (sq2 v) (2 * l + 1) ∧
    1 - QQ univ (sq2 v) (2 * l + 1) ≤ (2 * l + 1) * (2 * l) / 2 * B4 v := by
  have a := QQ_ge (b := sq2 v) (fun i => sq_nonneg _) hv (2 * l + 1)
  have b := QQ_up (b := sq2 v) (fun i => sq_nonneg _) hv (2 * l + 1)
  rw [B4_eq] at a b; rw [D6_eq] at b
  rw [er]; push_cast at a b
  constructor
  · linear_combination b
  · linear_combination a

theorem er_nonneg {B D : ℝ} (hD : 0 ≤ D) (l : ℕ) : 0 ≤ er B D l := by
  rcases l with _ | l
  · simp [er]
  · rw [er]; push_cast
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    have e1 : (2 * ((l : ℝ) + 1) - 1) = 2 * l + 1 := by ring
    have e2 : (2 * ((l : ℝ) + 1) - 2) = 2 * l := by ring
    rw [e1, e2]; positivity

theorem D6_le {v : Fin n → ℝ} {C : ℝ} (hB : B4 v ≤ C) : D6 v ≤ √C * B4 v := by
  rw [D6, B4, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : v i ^ 2 ≤ √C := by
    refine le_sqrt_of_sq_le (le_trans ?_ hB)
    rw [← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
  have : v i ^ 6 = v i ^ 2 * v i ^ 4 := by ring
  rw [this]; exact mul_le_mul_of_nonneg_right h (by positivity)

theorem D6_nonneg (v : Fin n → ℝ) : 0 ≤ D6 v := sum_nonneg fun i _ => by positivity

/-! ## The parameters -/
variable {r C : ℝ}

theorem _root_.Every.Band.Dual.Dom.pp_pos (h : Dom r C) : 0 < pp r := by have := h.hi; unfold pp; linarith
theorem _root_.Every.Band.Dual.Dom.pp_lt (h : Dom r C) : pp r < 1 / 4 := by have := h.lo; unfold pp; linarith
theorem _root_.Every.Band.Dual.Dom.dd_pos (h : Dom r C) : 0 < dd r := sqrt_pos.2 h.pp_pos
theorem _root_.Every.Band.Dual.Dom.dd_sq (h : Dom r C) : dd r ^ 2 = pp r := sq_sqrt h.pp_pos.le
theorem _root_.Every.Band.Dual.Dom.dd_lt (h : Dom r C) : dd r < 1 := by nlinarith [h.dd_sq, h.pp_lt, h.dd_pos]
theorem _root_.Every.Band.Dual.Dom.ud_pos (h : Dom r C) : 0 < ud r := one_div_pos.2 (sqrt_pos.2 (by linarith [h.pp_lt]))
theorem _root_.Every.Band.Dual.Dom.be_pos (h : Dom r C) : 0 < be r := by have := h.ud_pos; unfold be; positivity
theorem _root_.Every.Band.Dual.Dom.uz_dd (h : Dom r C) : uz (dd r) = ud r := by rw [uz, ud, h.dd_sq]
theorem _root_.Every.Band.Dual.Dom.dd_uz (h : Dom r C) : dd r * uz r = ud r / 2 := by
  have h1 := h.pp_pos
  have h2 : 0 < 1 - pp r := by linarith [h.pp_lt]
  have e : √(1 - r ^ 2) = 2 * (√(pp r) * √(1 - pp r)) := by
    rw [← sqrt_mul h1.le, show 1 - r ^ 2 = 2 ^ 2 * (pp r * (1 - pp r)) by unfold pp; ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h3 := (sqrt_pos.2 h1).ne'
  have h4 := (sqrt_pos.2 h2).ne'
  rw [uz, ud, dd, e]; field_simp
theorem be_uz (r : ℝ) : be r * uz (1 / 2) = ud r / 2 := by
  have : √(3 / 4 : ℝ) ≠ 0 := by positivity
  rw [uz, be, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num]; field_simp

/-- `ρ ≤ 1`: `(p/r)² ≤ α β`. -/
theorem _root_.Every.Band.Dual.Dom.rho (h : Dom r C) : (pp r / r) ^ 2 ≤ dd r * be r := by
  have r0 : 0 < r := by linarith [h.lo]
  have p0 := h.pp_pos
  have p1 := h.pp_lt
  have hr : r = 1 - 2 * pp r := by unfold pp; ring
  refine (sq_le_sq₀ (by positivity) (mul_nonneg h.dd_pos.le h.be_pos.le)).1 ?_
  have e : (dd r * be r) ^ 2 = 3 / 16 * pp r / (1 - pp r) := by
    rw [mul_pow, h.dd_sq, be, ud, div_pow, mul_pow, div_pow, sq_sqrt (by linarith), sq_sqrt (by norm_num)]; field_simp; norm_num
  rw [e, ← pow_mul, div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  generalize pp r = p at *
  subst hr
  have k : 0 ≤ 3 * (1 - 2 * p) ^ 4 - 16 * p ^ 3 * (1 - p) := by
    have a : 1 / 16 ≤ (1 - 2 * p) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) (show (1 : ℝ) / 2 ≤ 1 - 2 * p by linarith) 4
      norm_num at this ⊢; exact this
    have b : p ^ 3 * (1 - p) ≤ 3 / 256 := by
      nlinarith [mul_nonneg p0.le (sub_nonneg.2 p1.le), mul_nonneg (mul_nonneg p0.le p0.le) (sub_nonneg.2 p1.le), mul_nonneg (pow_nonneg p0.le 3) (sub_nonneg.2 p1.le)]
    linarith
  nlinarith [mul_nonneg p0.le k]

/-- The coefficient of the error of `Draws` in the lower part. -/
def co (r : ℝ) (l : ℕ) : ℝ := dd r * (r ^ 2) ^ l + be r * ((1 / 2 : ℝ) ^ 2) ^ l - (dd r ^ 2) ^ l

theorem _root_.Every.Band.Dual.Dom.co_nonneg (h : Dom r C) (l : ℕ) : 0 ≤ co r (l + 1) := by
  have r0 : 0 < r := by linarith [h.lo]
  have p0 := h.pp_pos
  have a := h.dd_pos.le
  have b := h.be_pos.le
  rw [co, sub_nonneg, h.dd_sq]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have e : (pp r / r) ^ 2 * (4 * (r ^ 2) ^ (l + 1) * ((1 / 2 : ℝ) ^ 2) ^ (l + 1)) = (pp r * (r / 2) ^ l) ^ 2 := by
    rw [show (4 : ℝ) * (r ^ 2) ^ (l + 1) * ((1 / 2 : ℝ) ^ 2) ^ (l + 1) = r ^ 2 * ((r / 2) ^ l) ^ 2 by
      rw [mul_assoc, ← mul_pow, show r ^ 2 * (1 / 2 : ℝ) ^ 2 = (r / 2) ^ 2 by ring, ← pow_mul, ← pow_mul, show 2 * (l + 1) = 2 + l * 2 by ring, pow_add]; ring]
    field_simp
  have c := mul_le_mul_of_nonneg_right h.rho (show 0 ≤ 4 * (r ^ 2) ^ (l + 1) * ((1 / 2 : ℝ) ^ 2) ^ (l + 1) by positivity)
  rw [e] at c
  have d : (pp r ^ (l + 1)) ^ 2 ≤ (pp r * (r / 2) ^ l) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0.le (by linarith [h.pp_lt, h.lo]) l) p0.le
  nlinarith [sq_nonneg (dd r * (r ^ 2) ^ (l + 1) - be r * ((1 / 2 : ℝ) ^ 2) ^ (l + 1))]

theorem l4one_nonneg (h : Dom r C) {Z k : ℝ} (hZ : 0 ≤ Z) (hZ1 : Z < 1) (hk : 0 ≤ k) : 0 ≤ l4one r Z k := by
  have h1 := h.pp_pos.le
  have h2 : 0 < 1 - pp r := by linarith [h.pp_lt]
  have h3 : 0 < 1 - Z := by linarith
  have h4 := h.ud_pos.le
  unfold l4one Ko; positivity

theorem drawsA : DrawsA := by
  intro n v r C h hr hS
  have r0 : 0 < r := by linarith [h.lo]
  have r1 : r < 1 := by linarith [h.hi]
  have t0 : (0 : ℝ) < 1 / 2 := by norm_num
  have t1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨cd, dd3, d4⟩ := c_sums h.dd_pos h.dd_lt
  obtain ⟨cr, r3, r4⟩ := c_sums r0 r1
  obtain ⟨ct, t3, t4⟩ := c_sums t0 t1
  have L := (((Lz_sum v h.dd_pos h.dd_lt).sub ((Lz_sum v r0 r1).mul_left (dd r))).sub ((Lz_sum v t0 t1).mul_left (be r)))
  have R := ((((cd.sub (cr.mul_left (dd r))).sub (ct.mul_left (be r))).mul_right (B4 v)).add
    ((((r3.mul_left (dd r)).add (t3.mul_left (be r))).sub dd3).mul_right (D6 v))).add
    ((((r4.mul_left (dd r)).add (t4.mul_left (be r))).sub d4).mul_right (B4 v ^ 2))
  have key := hasSum_le (fun l => ?_) L R
  · refine key.trans ?_
    have hp : 1 - pp r ≠ 0 := by linarith [h.pp_lt]
    have hq : 1 - r ^ 2 ≠ 0 := by nlinarith
    have a3 : dd r * s3 r + be r * s3 (1 / 2) - s3 (dd r) = Dl r * l3 r := by
      have : dd r * s3 r + be r * s3 (1 / 2) - s3 (dd r) =
          Ko * ((dd r * uz r) * (3 * (r ^ 2 / (1 - r ^ 2)) ^ 2 + r ^ 2 / (1 - r ^ 2)) + (be r * uz (1 / 2)) * (3 * ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2) ^ 2)) ^ 2 + (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2))
            - uz (dd r) * (3 * (dd r ^ 2 / (1 - dd r ^ 2)) ^ 2 + dd r ^ 2 / (1 - dd r ^ 2))) / 3 := by unfold s3; ring
      rw [this, h.dd_uz, be_uz, h.uz_dd, h.dd_sq, l3, l3one, l3one]
      have hr : r = 1 - 2 * pp r := by unfold pp; ring
      have hD : Dl r = 1 - 4 * pp r := by unfold Dl pp; ring
      rw [hD]
      generalize pp r = p at *
      generalize ud r = u
      subst hr
      field_simp; ring
    have a4 : dd r * s4 r + be r * s4 (1 / 2) - s4 (dd r) = Dl r * l4 r := by
      have : dd r * s4 r + be r * s4 (1 / 2) - s4 (dd r) =
          Ko * ((dd r * uz r) * (15 * (r ^ 2 / (1 - r ^ 2)) ^ 3 + 9 * (r ^ 2 / (1 - r ^ 2)) ^ 2) + (be r * uz (1 / 2)) * (15 * ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2) ^ 2)) ^ 3 + 9 * ((1 / 2) ^ 2 / (1 - (1 / 2) ^ 2)) ^ 2)
            - uz (dd r) * (15 * (dd r ^ 2 / (1 - dd r ^ 2)) ^ 3 + 9 * (dd r ^ 2 / (1 - dd r ^ 2)) ^ 2)) / 8 := by unfold s4; ring
      rw [this, h.dd_uz, be_uz, h.uz_dd, h.dd_sq, l4, l4one, l4one]
      have hr : r = 1 - 2 * pp r := by unfold pp; ring
      have hD : Dl r = 1 - 4 * pp r := by unfold Dl pp; ring
      rw [hD]
      generalize pp r = p at *
      generalize ud r = u
      subst hr
      field_simp; ring
    rw [a3, a4]
    have l0 : 0 ≤ l4 r := add_nonneg (l4one_nonneg h (by positivity) (by nlinarith) (by linarith)) (l4one_nonneg h (by norm_num) (by norm_num) (by norm_num))
    have b2 : B4 v ^ 2 ≤ C * B4 v := by rw [sq]; exact mul_le_mul_of_nonneg_right hS.2 (B4_nonneg v)
    have := mul_le_mul_of_nonneg_left b2 (mul_nonneg (show 0 ≤ Dl r by unfold Dl; linarith [h.lo]) l0)
    linarith
  · have hp := (pair_bounds hS.1 l).1
    have hco : 0 ≤ co r l * (1 - QQ univ (sq2 v) (2 * l + 1) - ((2 * l + 1) * (2 * l) / 2 * B4 v - er (B4 v) (D6 v) l)) := by
      rcases l with _ | l
      · have := (pair_bounds hS.1 0).2
        simp only [er] at hp ⊢; norm_num at hp this ⊢
        have e : 1 - QQ univ (sq2 v) 1 = 0 := le_antisymm (by linarith) (by linarith)
        rw [e, mul_zero]
      · exact mul_nonneg (h.co_nonneg l) (sub_nonneg.2 hp)
    have := mul_nonneg (aj_pos l) hco
    rw [co, er] at this
    linear_combination this

theorem drawsD : DrawsD := by
  intro n v r C h hr hS
  have t0 : (0 : ℝ) < 1 / 2 := by norm_num
  have t1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨cd, -, -⟩ := c_sums h.dd_pos h.dd_lt
  obtain ⟨ct, t3, t4⟩ := c_sums t0 t1
  have B0 := B4_nonneg v
  have L := ((Lz_sum v h.dd_pos h.dd_lt).sub ((Lz_sum v t0 t1).mul_left (be r)))
  set c : ℕ → ℝ := fun l => if l < 3 then aj l * min (be r * (1 / 4) ^ l) (pp r ^ l) * mj C l * B4 v else 0 with hc
  have F : HasSum c (∑ l ∈ range 3, aj l * min (be r * (1 / 4) ^ l) (pp r ^ l) * mj C l * B4 v) := by
    have : ∑ l ∈ range 3, aj l * min (be r * (1 / 4) ^ l) (pp r ^ l) * mj C l * B4 v = ∑ l ∈ range 3, c l :=
      sum_congr rfl fun l hl => (ite_eq_left (mem_range.1 hl)).symm
    rw [this]
    exact hasSum_sum_of_ne_finset_zero fun l hl => ite_eq_right fun h => hl (mem_range.2 h)
  have R := (((cd.sub (ct.mul_left (be r))).mul_right (B4 v)).add
    (((t3.mul_left (be r * √C)).add (t4.mul_left (be r * C))).mul_right (B4 v))).sub F
  have key := hasSum_le (fun l => ?_) L R
  · refine key.trans (le_of_eq ?_)
    have e3 : be r * √C * s3 (1 / 2) + be r * C * s4 (1 / 2) =
        Ko * be r / √(3 / 4) * (√C * (1 / 3) * 2 / 3 + C * 3 * (1 / 3) ^ 2 * (3 + 5 / 3) / 8) := by
      rw [s3, s4, uz, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num]; ring
    rw [e3, lH, ← sum_mul]; ring
  · obtain ⟨p1, p2⟩ := pair_bounds hS.1 l
    have a0 := aj_pos l
    have b0 : 0 ≤ be r * (1 / 4) ^ l := mul_nonneg h.be_pos.le (by positivity)
    have e : er (B4 v) (D6 v) l ≤ mj C l * B4 v := by
      rcases l with _ | l
      · simp [er, mj]
      · have q1 := mul_le_mul_of_nonneg_left (D6_le hS.2) (show (0 : ℝ) ≤ (2 * (l + 1) + 1) * (2 * (l + 1)) * (2 * l + 1) / 3 by positivity)
        have q2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS.2 B0) (show (0 : ℝ) ≤ (2 * (l + 1) + 1) * (2 * (l + 1)) * (2 * l + 1) * (2 * l) / 8 by positivity)
        rw [er, mj]; push_cast; linear_combination q1 + q2
    have e0 := er_nonneg (B := B4 v) (D6_nonneg v) l
    have m : (pp r ^ l - be r * (1 / 4) ^ l) * (1 - QQ univ (sq2 v) (2 * l + 1) - (2 * l + 1) * (2 * l) / 2 * B4 v) ≤
        (be r * (1 / 4) ^ l - if l < 3 then min (be r * (1 / 4) ^ l) (pp r ^ l) else 0) * (mj C l * B4 v) := by
      have p0 : 0 ≤ pp r ^ l := pow_nonneg h.pp_pos.le l
      have w : 0 ≤ be r * (1 / 4) ^ l - (if l < 3 then min (be r * (1 / 4) ^ l) (pp r ^ l) else 0) := by
        split_ifs
        · linarith [min_le_left (be r * (1 / 4) ^ l) (pp r ^ l)]
        · linarith
      rcases le_total (be r * (1 / 4) ^ l) (pp r ^ l) with q | q
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (mul_nonneg w (e0.trans e))
      · have w1 : be r * (1 / 4) ^ l - pp r ^ l ≤ be r * (1 / 4) ^ l - (if l < 3 then min (be r * (1 / 4) ^ l) (pp r ^ l) else 0) := by
          split_ifs
          · linarith [min_le_right (be r * (1 / 4) ^ l) (pp r ^ l)]
          · linarith
        refine le_trans ?_ (mul_le_mul w1 e e0 w)
        nlinarith [mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 p1)]
    have := mul_le_mul_of_nonneg_left m a0
    have ec : c l = aj l * (if l < 3 then min (be r * (1 / 4) ^ l) (pp r ^ l) else 0) * mj C l * B4 v := by
      simp only [hc]; split_ifs <;> ring
    rw [ec, h.dd_sq, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    rw [mj] at this ⊢
    linear_combination this

theorem draws : Draws := ⟨drawsA, drawsD⟩

end
end Every.Band.Dual.Sig
