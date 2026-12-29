import Mathlib

/-! # Product laws and Gram matrices
The one-coordinate entries include all probability factors. -/
noncomputable section
namespace Every.Band.Tri
open Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

abbrev Vec (n : ℕ) (α : Type) := Fin n → α

def avg (p : γ → ℝ) (F : Vec n γ → ℝ) := ∑ t, (∏ i, p (t i)) * F t

def pair (K : α → β → ℝ) (f : Vec n α → ℝ) (g : Vec n β → ℝ) :=
  ∑ x, ∑ y, (∏ i, K (x i) (y i)) * f x * g y

lemma mass_one (p : γ → ℝ) (hp : ∑ i, p i = 1) :
    ∑ t : Vec n γ, ∏ i, p (t i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => p j)]
  simp [hp]

lemma avg_const (p : γ → ℝ) (hp : ∑ i, p i = 1) (r : ℝ) :
    avg (n := n) p (fun _ => r) = r := by
  rw [avg, ← sum_mul, mass_one p hp, one_mul]

lemma avg_add (p : γ → ℝ) (F G : Vec n γ → ℝ) :
    avg p (fun x => F x + G x) = avg p F + avg p G := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub (p : γ → ℝ) (F G : Vec n γ → ℝ) :
    avg p (fun x => F x - G x) = avg p F - avg p G := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_mono {p : γ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {F G : Vec n γ → ℝ} (h : ∀ t, F t ≤ G t) : avg p F ≤ avg p G :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (prod_nonneg fun _ _ => hp _)

lemma avg_neg (p : γ → ℝ) (F : Vec n γ → ℝ) :
    avg p (fun x => -F x) = -avg p F := by simp [avg, sum_neg_distrib]

/-- Push a product law onto two coordinatewise observables. -/
theorem push [DecidableEq α] [DecidableEq β]
    (p : γ → ℝ) (u : γ → α) (v : γ → β) (K : α → β → ℝ)
    (h : ∀ x y, (∑ t : γ, if u t = x ∧ v t = y then p t else 0) = K x y)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :
    avg p (fun t => f (u ∘ t) * g (v ∘ t)) = pair K f g := by
  let H := fun (t : Vec n γ) (x : Vec n α) (y : Vec n β) =>
    ∏ i, if u (t i) = x i ∧ v (t i) = y i then p (t i) else 0
  have entry (t : Vec n γ) (x : Vec n α) (y : Vec n β) :
      H t x y = if (u ∘ t) = x then (if (v ∘ t) = y then ∏ i, p (t i) else 0) else 0 := by
    by_cases h₁ : (u ∘ t) = x
    · subst x
      by_cases h₂ : (v ∘ t) = y
      · subst y; simp [H]
      · rw [ite_eq_left rfl, ite_eq_right h₂]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h₂
        exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h => hi h.2))
    · rw [ite_eq_right h₁]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h₁
      exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h => hi h.1))
  have marg (x : Vec n α) (y : Vec n β) : ∏ i, K (x i) (y i) = ∑ t, H t x y := by
    simp_rw [← h]
    exact Fintype.prod_sum (fun i t => if u t = x i ∧ v t = y i then p t else 0)
  unfold pair avg
  simp_rw [marg, sum_mul]
  conv_rhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm (f := fun x t => ∑ y, H t x y * f x * g y)]
  refine sum_congr rfl fun t _ => ?_
  simp [entry, ite_mul, mul_assoc]

/-- A common Gram representation survives taking independent products. -/
def gram (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ) (x : α) (y : β) :=
  ∑ j, w j * A x j * B y j

def coord (A : α → γ → ℝ) (f : Vec n α → ℝ) (t : Vec n γ) :=
  ∑ x, (∏ i, A (x i) (t i)) * f x

theorem factor (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :
    pair (gram w A B) f g =
      avg w (fun t => coord A f t * coord B g t) := by
  unfold pair gram avg coord
  simp_rw [Fintype.prod_sum, prod_mul_distrib, sum_mul]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-! ## The three vectors -/

/-- Row 0 is the zero letter, rows 1 and 2 are the positive and negative letters. -/
def lval : Fin 3 → ℝ := ![0,1,-1]
def flip : Fin 3 → Fin 3 := ![0,2,1]

def U : Fin 7 → Fin 3 := ![0, 0,0,1,1,2,2]
def V : Fin 7 → Fin 3 := ![0, 1,2,0,2,0,1]
def T : Fin 7 → Fin 3 := ![0, 2,1,2,0,1,0]

theorem three_bounds (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    -1 ≤ a*b + b*c + c*a := by
  have hp (x : ℝ) (h : |x| ≤ 1) : 0 ≤ 1+x ∧ 0 ≤ 1-x :=
    ⟨by linarith [(abs_le.mp h).1], sub_nonneg.mpr (abs_le.mp h).2⟩
  have p := mul_nonneg (mul_nonneg (hp a ha).1 (hp b hb).1) (hp c hc).1
  have m := mul_nonneg (mul_nonneg (hp a ha).2 (hp b hb).2) (hp c hc).2
  linarith only [p,m]

def weights (p : ℝ) : Fin 3 → ℝ := ![1,2*p,p*(1-2*p)/8]
def ternary (p : ℝ) (z : Fin 3) : Fin 3 → ℝ :=
  ![if z = 0 then 1-p else p/2, lval z / 4, if z = 0 then -2 else 1]
def law (p : ℝ) (j : Fin 7) : ℝ := if j = 0 then 1-3*p/2 else p/4
lemma weights_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (j) : 0 ≤ weights p j := by
  have h : 0 ≤ 1-2*p := by linarith
  fin_cases j <;> norm_num [weights] <;> positivity

lemma law_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (j) : 0 ≤ law p j := by
  unfold law; split <;> linarith

lemma law_sum (p : ℝ) : ∑ j, law p j = 1 := by
  norm_num [law, Fin.sum_univ_succ]; ring
def GoodEdge (p : ℝ) (u v : Fin 7 → Fin 3) : Prop :=
  ∀ x y, (∑ j, if u j = x ∧ flip (v j) = y then law p j else 0) =
    gram (weights p) (ternary p) (ternary p) x y

set_option maxHeartbeats 800000 in
lemma edges (p : ℝ) :
    GoodEdge p U V ∧ GoodEdge p V T ∧ GoodEdge p T U := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> fin_cases x <;> fin_cases y <;>
    norm_num [U,V,T,flip,law,gram,weights,ternary,lval,Fin.sum_univ_succ] <;> ring

lemma edge_mean (p : ℝ) (u v : Fin 7 → Fin 3) (h : GoodEdge p u v) {g : Vec n (Fin 3) → ℝ} (ho : ∀ t, g (flip ∘ t) = -g t) :
    avg (law p) (fun t => g (u ∘ t) * g (v ∘ t)) = -pair (gram (weights p) (ternary p) (ternary p)) g g := by
  have e := push (law p) u (flip ∘ v) _ h g g
  change avg _ (fun t => g (u ∘ t) * g (flip ∘ (v ∘ t))) = _ at e
  simp only [ho, mul_neg, avg_neg] at e
  linarith only [e]

theorem triangle {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) {g : Vec n (Fin 3) → ℝ} (ho : ∀ t, g (flip ∘ t) = -g t) (hb : ∀ t, |g t| ≤ 1) :
    avg (weights p) (fun t => coord (ternary p) g t ^ 2) ≤ 1/3 := by
  have h := avg_mono (law_nn hp hp') (fun t : Vec n (Fin 7) => three_bounds _ _ _ (hb (U ∘ t)) (hb (V ∘ t)) (hb (T ∘ t)))
  obtain ⟨e,f,k⟩ := edges p
  rw [avg_const _ (law_sum p), avg_add, avg_add, edge_mean _ _ _ e ho, edge_mean _ _ _ f ho, edge_mean _ _ _ k ho, factor] at h
  simp only [sq]; linarith

end Every.Band.Tri
