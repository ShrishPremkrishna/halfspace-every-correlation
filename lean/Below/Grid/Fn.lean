import Band.Dual.Cert.Fns

/-! # The checker of the rows, on the intervals of Band/Dual/Cert/Iv.lean (integers, unit `2^-64`)

One row is a rectangle in `s`, `d` with its numbers: `s ∈ [a, b] / 10^4`, `d ∈ [c, e] / 10^3`, `R / 100`, `H / 1000`, `ρ / 100`, the mesh in `u` for the degree seven,
the number of bins, and for every degree `3, 5, …` the six multipliers (unit `10^-7`) with the defect paid for (unit `10^-9`). -/
namespace Every.Band.Grid.K
open Every.Band.Dual.Cert
open Iv

/-- `m / 10^j` for an integer `m`. -/
def int (m : ℤ) (b : ℕ) : Iv := match m with
  | .ofNat a => rat a b
  | .negSucc a => sub (nat 0) (rat (Nat.succ a) b)
def hull (I J : Iv) : Iv := ⟨imin I.lo J.lo, imax I.hi J.hi, and I.ok J.ok⟩
def sq (I : Iv) : Iv := mul I I
/-- `x < y` for all `x` in `I`, `y` in `J`. -/
def lt (I J : Iv) : Bool := and (and I.ok J.ok) (nn (Int.sub (Int.sub J.lo I.hi) (.ofNat 1)))
def le (I J : Iv) : Bool := and (and I.ok J.ok) (nn (Int.sub J.lo I.hi))
def lop (I : Iv) : Iv := ⟨I.lo, I.lo, I.ok⟩
def hip (I : Iv) : Iv := ⟨I.hi, I.hi, I.ok⟩
/-- All `i < k`. -/
def all (k : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun j r => and (f j) r) k

/-! ## The integrals -/

def pi : Iv := div (nat 2) F.Ko
def zc : Iv := div (mul (nat 2) pi) (rat 227 100)
def zi (N i : ℕ) : Iv := div (mul zc (nat i)) (nat N)
/-- The polynomial above the multiplier. -/
def Pp (y : Iv) : Iv := add (rat 10011 10000) (mul y (add (rat 9814 10000) (mul y (add (int (-3976) 10000) (mul y (add (rat 12853 10000) (mul y (add (rat 7533 10000) (mul y
  (add (int (-14971) 10000) (mul y (rat 11637 10000))))))))))))
def kp (N i : ℕ) : Iv := (fun y => min (nat 1) (mul (sub (nat 1) y) (Pp y))) (rat i N)
/-- `sinc² √w` from below. -/
def sc (w : Iv) : Iv := sub (nat 1) (mul w (div (sub (nat 1) (mul w (div (sub (nat 1) (mul w (div (sub (nat 1) (mul w (div (sub (nat 1) (div w (nat 110))) (nat 72)))) (nat 42)))) (nat 20)))) (nat 6)))
def tst (w : Iv) : Bool := le w (rat 985 100)
def Sl (w : Iv) : Iv := cond (tst w) (sq (max (nat 0) (sc w))) (nat 0)
def mu (H sb : Iv) (N i : ℕ) : Iv :=
  mul (div (sq (zi N i)) (sq (mul H sb))) (max (Sl (sq (div (zi N (Nat.succ i)) H))) (mul (sub (nat 1) sb) (Sl (sq (zi N (Nat.succ i))))))
/-- `e^(-x)` from above, for `x ≥ 0`. -/
def eU (x : Iv) : Iv := (fun y => pow (inv (add (nat 1) (mul y (add (nat 1) (mul (div y (nat 2)) (add (nat 1) (mul (div y (nat 3)) (add (nat 1) (div y (nat 4)))))))))) 64) (div x (nat 64))
def tJ (H sb r : Iv) (N i : ℕ) : Iv := (fun x => mul (kp N i) (mul (eU x) (max (nat 1) (div r (add (nat 1) (mul (mul (nat 2) x) (sub r (nat 1)))))))) (mul (rat 45 1000) (mu H sb N i))
def tM (H sb c1 : Iv) (N i : ℕ) : Iv := cond (lt (zi N (Nat.succ i)) c1) (nat 0) (div (mul (kp N i) (eU (div (mu H sb N i) (nat 2)))) (sq (max (zi N i) c1)))
def tT (H sb c2 : Iv) (N i : ℕ) : Iv := cond (lt (zi N (Nat.succ i)) c2) (nat 0) (div (mul (kp N i) (eU (div (mu H sb N i) (nat 4)))) (max (zi N i) c2))
def dz (N : ℕ) : Iv := div zc (nat N)
def JQ (H sa sb : Iv) (N : ℕ) : Iv := div (mul (dz N) (sum (tJ H sb (div sb sa) N) N)) (mul pi (mul H sb))
def MQ (H sa sb : Iv) (N : ℕ) : Iv := mul (div (mul (mul F.Ko H) (dz N)) sa) (sum (tM H sb (div (mul (mul pi H) (sqrt sa)) (nat 2)) N) N)
def TQ (H R sa sb : Iv) (N : ℕ) : Iv := mul (div (mul (mul (sqrt (nat 2)) F.Ko) (dz N)) sa) (sum (tT H sb (mul (mul R H) sa) N) N)
def m0 (H sa sb db : Iv) (N : ℕ) : Iv :=
  add (mul F.k0 (add (add (div (sq (mul (rat 227 100) H)) (nat 24)) (rat 1 12)) (mul (rat 105 1000) (mul sb db)))) (MQ H sa sb N)

/-! ## Truncated moments of the Gaussian and the integrals `J_i'` -/

/-- `∑_{i < k} (-y)^i / i!`, by Horner's rule from the order `k`. -/
def ser (y : Iv) (k : ℕ) : ℕ → Iv := Nat.rec (nat 0) fun j r => sub (nat 1) (div (mul y r) (nat (Nat.sub k j)))
/-- `e^(-x)` from both sides. -/
def eB (x : Iv) : Iv := (fun y => pow (⟨(ser y 12 12).lo, (ser y 13 13).hi, and (ser y 12 12).ok (ser y 13 13).ok⟩ : Iv) 64) (div x (nat 64))
def dfac : ℕ → ℕ := Nat.rec 1 fun i r => Nat.mul r (Nat.succ (Nat.mul 2 (Nat.succ i)))
/-- `κ R^j e^(-R²/2) / j!!`, `j = 2 i + 1`. -/
def gt (R c : Iv) (i : ℕ) : Iv := div (mul c (pow R (Nat.succ (Nat.mul 2 i)))) (nat (dfac i))
/-- `m_1, m_3, …, m_121`, from the last one, which is at most `κ R^121 e^(-R²/2) / 119!!`. -/
def moms (R c : Iv) : List Iv := Nat.rec [hull (nat 0) (div (mul c (pow R 121)) (nat (dfac 59)))] (fun i r => add (r.headD (nat 0)) (gt R c (Nat.sub 59 i)) :: r) 60
/-- `k (k + 2) … ` (`j` factors), `k = 2 l + 1`. -/
def rise (l : ℕ) : ℕ → ℕ := Nat.rec 1 fun i r => Nat.mul r (Nat.succ (Nat.mul 2 (Nat.add l i)))
def fac3 : ℕ → ℕ := Nat.rec 1 fun i r => Nat.mul r (Nat.mul 3 (Nat.succ i))
/-- The coefficients of `J_i'` in `a` up to the order ten, `k = 2 l + 1`; the last one also pays for the rest of the series. -/
def cf (ms : List Iv) (l i j : ℕ) : Iv := mul (div (mul (ms.getD (Nat.add l (Nat.add i j)) (nat 0)) (nat (rise l (Nat.add i j)))) (nat (fac3 j))) (cond (Nat.beq j 10) (hull (nat 1) (rat 16 10)) (nat 1))
def cfs (ms : List Iv) (l i : ℕ) : List Iv := [cf ms l i 0, cf ms l i 1, cf ms l i 2, cf ms l i 3, cf ms l i 4, cf ms l i 5, cf ms l i 6, cf ms l i 7, cf ms l i 8, cf ms l i 9, cf ms l i 10]
def Jv (cs : List Iv) (a : Iv) : Iv := cs.foldr (fun c r => add c (mul a r)) (nat 0)
structure C5 where
  c0 : List Iv
  c1 : List Iv
  c2 : List Iv
  c3 : List Iv
  c4 : List Iv
structure J5 where
  j0 : Iv
  j1 : Iv
  j2 : Iv
  j3 : Iv
  j4 : Iv
def c5 (ms : List Iv) (l : ℕ) : C5 := ⟨cfs ms l 0, cfs ms l 1, cfs ms l 2, cfs ms l 3, cfs ms l 4⟩
def j5 (c : C5) (a : Iv) : J5 := ⟨Jv c.c0 a, Jv c.c1 a, Jv c.c2 a, Jv c.c3 a, Jv c.c4 a⟩

/-! ## The multipliers and the range of `z_S` -/

def bet (M j : ℕ) : Iv := sub (nat 1) (pow (rat 5 9) (Nat.sub (Nat.succ (Nat.mul 2 M)) j))
/-- `b*_j` at `j = 2 l + 1`. -/
def bst (M l : ℕ) : Iv := cond (and (Nat.ble 3 l) (Nat.blt l M)) (div (bet M (Nat.succ (Nat.mul 2 l))) (bet M 7)) (nat 0)
/-- `L_1 … L_4`. -/
def L1 (a : Iv) : Iv := div a (nat 3)
def L2 (s a : Iv) : Iv := add (mul (rat 1 12) (sq s)) (mul (rat 1 20) (mul a s))
def L3 (s a : Iv) : Iv := add (mul (rat 1 45) (mul s (sq s))) (mul (rat 1 252) (mul a (sq s)))
def L4 (s a : Iv) : Iv := add (mul (rat 11 3360) (sq (sq s))) (mul (rat 1 12960) (mul a (mul s (sq s))))
def e2 (s a : Iv) : Iv := div (add (sq (L1 a)) (mul (nat 2) (L2 s a))) (nat 2)
def e3 (s a : Iv) : Iv := div (add (add (mul (L1 a) (e2 s a)) (mul (mul (nat 2) (L2 s a)) (L1 a))) (mul (nat 3) (L3 s a))) (nat 3)
def e4 (s a : Iv) : Iv := div (add (add (add (mul (L1 a) (e3 s a)) (mul (mul (nat 2) (L2 s a)) (e2 s a))) (mul (mul (nat 3) (L3 s a)) (L1 a))) (mul (nat 4) (L4 s a))) (nat 4)
def pm (I : Iv) : Iv := hull (sub (nat 0) I) I
/-- `[0, b*] w c` with `w = (k (k + 2) …) / 4^i`. -/
def part (M l i : ℕ) (c : Iv) : Iv := cond (and (Nat.ble 3 (Nat.add l i)) (Nat.blt (Nat.add l i) M)) (mul (hull (nat 0) c) (mul (bst M (Nat.add l i)) (rat (rise l i) (Nat.pow 4 i)))) (nat 0)
def zr (M l : ℕ) (s u w : Iv) : Iv := (fun a B => add (add (add (part M l 1 (div a (nat 3))) (part M l 2 (sub (add (div (sq a) (nat 18)) (div (mul (nat 7) (mul B w)) (nat 90))) (div B (nat 12)))))
  (part M l 3 (pm (e3 s a)))) (part M l 4 (pm (e4 s a)))) (mul s u) (sq s)

/-! ## The price of one degree -/

def gk (ρ : Iv) (l : ℕ) : Iv := inv (add (div (nat 1) (mul ρ (div (pow (rat 182 100) (Nat.succ (Nat.mul 2 l))) (pow (rat 182 100) 7)))) (rat 1 40))
def pk (b g e z : Iv) : Iv := add (sub (mul b (sq e)) (mul (mul (nat 2) e) z)) (div (sq (sub (mul b e) z)) (sub g b))
/-- `G_k`. -/
def aj (l : ℕ) : Iv := div (mul F.Ko (nat (Nat.choose (Nat.mul 2 l) l))) (nat (Nat.mul (Nat.pow 4 l) (Nat.succ (Nat.mul 2 l))))
/-- The combination of the six functions, from the last one. -/
def six (lam : List ℤ) (k : ℕ) (s u w : Iv) : Iv := match lam with
  | [a, b, c, d, e, f] => add (add (add (add (add (int a 10000000) (mul (int b 10000000) u)) (mul (int c 10000000) w)) (mul (int d 10000000) (sub (sq u) w)))
      (mul (int e 10000000) (sub (mul (sub (nat 1) (rat 2 (Nat.mul k k))) (mul u (sq u))) (mul (sub (nat 3) (rat 4 k)) (mul u w))))) (mul (int f 10000000) (sq (sub u (mul (nat k) s))))
  | _ => nat 0
structure Ctx where
  s : Iv
  d : Iv
  db : Iv
  ms : List Iv
  w2 : Iv
  ρ : Iv
  M : ℕ
/-- The two bounds of `e_S`, affine in `v`. -/
def eLo (s d w2 : Iv) (J : J5) (v : Iv) : Iv := (fun B => sub (sub (sub (sub J.j0 (div (mul w2 J.j1) (nat 24)))
  (mul (add (div (mul B (sub (nat 1) v)) (nat 12)) (mul (rat 8 1000) (mul B v))) J.j2)) (mul (mul (rat 41 1000) (mul (mul s B) d)) J.j3)) (nat 1)) (sq s)
def eHi (s w2 : Iv) (J : J5) (v : Iv) : Iv := (fun B => sub (sub (sub J.j0 (div (mul w2 J.j1) (nat 40)))
  (mul (div (mul B (sub (nat 1) v)) (nat 12)) (sub (sub J.j2 (div (mul w2 J.j3) (nat 40))) (div (mul B J.j4) (nat 24))))) (nat 1)) (sq s)
def four (f q b g δ e z : Iv) : Bool := and (le (sub (mul f (pk b g e (lop z))) q) δ) (le (sub (mul f (pk b g e (hip z))) q) δ)
def corner (x : Ctx) (f b g : Iv) (l : ℕ) (lam : List ℤ) (δ u z : Iv) (J : J5) (v : Iv) : Bool :=
  (fun q => and (four f q b g δ (eLo x.s x.d x.w2 J v) z) (four f q b g δ (eHi x.s x.w2 J v) z)) (six lam (Nat.succ (Nat.mul 2 l)) x.s u v)
def v0 (l : ℕ) (u : Iv) : Iv := div (sq u) (nat (Nat.succ (Nat.mul 2 l)))
def v1 (db u : Iv) : Iv := min (min (sq u) (nat 1)) (sqrt (mul u db))
def ui (l nx i : ℕ) : Iv := (fun r => ⟨(div (mul r (nat i)) (nat nx)).lo, (div (mul r (nat (Nat.succ i))) (nat nx)).hi, and (div (mul r (nat i)) (nat nx)).ok (div (mul r (nat (Nat.succ i))) (nat nx)).ok⟩) (sqrt (nat (Nat.succ (Nat.mul 2 l))))
def uCell (x : Ctx) (C : C5) (f b g : Iv) (l : ℕ) (lam : List ℤ) (δ : Iv) (nx i : ℕ) : Bool :=
  (fun u => or (lt (v1 x.db u) (v0 l u)) ((fun z J => and (corner x f b g l lam δ u z J (v0 l u)) (corner x f b g l lam δ u z J (v1 x.db u)))
    (zr x.M l x.s u (hull (v0 l u) (v1 x.db u))) (j5 C (mul x.s u)))) (ui l nx i)
/-- `t^(k-1) G_k / B`. -/
def fac (s : Iv) (l : ℕ) : Iv := div (mul (aj l) (rat 1 (Nat.pow 4 l))) (sq s)

/-! ## The bounds of the moments -/

def av (s d : Iv) (j : ℕ) : Iv := min (nat 1) (add (add (sub (nat 1) (mul (nat (Nat.choose j 2)) (sq s))) (mul (nat (Nat.mul 2 (Nat.choose j 3))) (mul (mul s (sq s)) d))) (mul (nat (Nat.mul 3 (Nat.choose j 4))) (sq (sq s))))
def cU (s d : Iv) (k : ℕ) : Iv := min (sub (nat 1) (mul (sub (nat 1) (pow (sub (nat 1) s) (Nat.sub k 1))) d))
  (sub (av s d (Nat.sub k 1)) (mul (mul (mul (nat (Nat.sub k 1)) s) d) (max (nat 0) (sub (pow (sub (nat 1) s) (Nat.sub k 2)) (mul (nat (Nat.choose (Nat.sub k 2) 2)) (sq s))))))
def box (lo hi : Iv) : Iv := ⟨(max (nat 0) lo).lo, hi.hi, and lo.ok hi.ok⟩
def b0 (s d : Iv) (k : ℕ) : Iv := box (sub (nat 1) (mul (nat (Nat.choose k 2)) (sq s))) (av s d k)
def b1 (s d : Iv) (k : ℕ) : Iv := box (mul (mul (nat k) s) (sub (sub (nat 1) (mul (mul (nat (Nat.sub k 1)) s) d)) (mul (nat (Nat.choose (Nat.sub k 1) 2)) (sq s)))) (mul (mul (nat k) s) (cU s d k))
def b2 (s d : Iv) (k : ℕ) : Iv := box (mul (mul (mul (nat k) s) d) (sub (sub (nat 1) (mul (nat (Nat.sub k 1)) s)) (mul (nat (Nat.choose (Nat.sub k 1) 2)) (sq s)))) (mul (mul (mul (nat k) s) d) (cU s d k))
def b3 (s d : Iv) (k : ℕ) : Iv := box (mul (mul (nat (Nat.mul k (Nat.sub k 1))) (sq s)) (sub (mul (sub (nat 1) d) (sub (nat 1) (mul (nat (Nat.choose (Nat.sub k 2) 2)) (sq s)))) (mul (mul (nat (Nat.mul 2 (Nat.sub k 2))) s) d)))
  (mul (mul (mul (nat (Nat.mul k (Nat.sub k 1))) (sq s)) (sub (nat 1) (sq d))) (av s d (Nat.sub k 2)))
def b4 (s d : Iv) (k : ℕ) : Iv := mul (mul (nat (Nat.mul (Nat.mul k (Nat.sub k 1)) (Nat.sub k 2))) (mul s (sq s))) (av s d (Nat.sub k 3))
def b5 (s d : Iv) (k : ℕ) : Iv := box (nat 0) (mul (mul (nat k) s) (sub d s))
def vcost (lam : List ℤ) (s d : Iv) (k : ℕ) : Iv := match lam with
  | [a, b, c, e, f, g] => add (add (add (add (add (mul (int a 10000000) (b0 s d k)) (mul (int b 10000000) (b1 s d k))) (mul (int c 10000000) (b2 s d k))) (mul (int e 10000000) (b3 s d k)))
      (mul (int f 10000000) (b4 s d k))) (mul (int g 10000000) (b5 s d k))
  | _ => nat 0
def lamOk (lam : List ℤ) : Bool := match lam with
  | [_, _, _, _, f, _] => nn f
  | _ => false

/-! ## The right side -/

/-- `J_z` at `z = √(1/20)`. -/
def Jd : Iv := add (sum (fun i => mul (aj i) (rat 1 (Nat.pow 20 i))) 12) (hull (nat 0) (rat 1 1000000000000000))
def rt : Iv := sqrt (rat 1 20)
def y0 (s : Iv) : Iv := sub F.k0 (mul (rat 252 100) (sq s))
def hh (s : Iv) : Iv := mul (add (mul (sq s) F.k0) (sqrt (mul (mul s (sq s)) (sub F.Ko (sq (y0 s)))))) (nat 20)
def ww (s : Iv) : Iv := sub (mul (div F.k0 (nat 6)) (sub (sub (mul (nat 3) (y0 s)) (sqrt (add (nat 3) (mul (nat 17) (sq s))))) (mul (rat 105 100) (hh s))))
  (sqrt (mul (sub (nat 1) (sq (y0 s))) (add (rat 2 100) (mul (rat 1 400) (sub (nat 1) F.Ko)))))
def E9 (s : Iv) : Iv := mul (div (mul (nat 2) rt) (rat 9 10)) (sub (sub Jd (mul F.k0 (y0 s))) (div (ww s) (nat 20)))
def G9 : Iv := div (sub (nat 1) (mul (mul (nat 2) rt) Jd)) (rat 9 10)
/-- `R_n (.9, E)` without the part of `E`. -/
def rest (M : ℕ) : Iv := sub (mul (pow (rat 5 9) (Nat.mul 2 M)) (sub G9 (sum (fun i => mul (aj i) (pow (rat 81 100) i)) M))) (sub (rat 2 3) (sum (fun i => mul (aj i) (rat 1 (Nat.pow 4 i))) M))
def fee (M : ℕ) (s : Iv) : Iv := add (mul (pow (rat 5 9) (Nat.mul 2 M)) (E9 s)) (rest M)
/-- The cost against the right side for `s ∈ [i, i + 3] / 10^4`. -/
def goal (M a b : ℕ) (cost : Iv) (i : ℕ) : Bool :=
  (fun p q => and (le (nat 0) (fee M (rat q 10000))) (lt cost (div (sub (rat 74 1000) (div (fee M (rat q 10000)) (sq (rat p 10000)))) (bet M 7)))) (Nat.add a (Nat.mul 3 i)) (cond (Nat.ble (Nat.add a (Nat.mul 3 (Nat.succ i))) b) (Nat.add a (Nat.mul 3 (Nat.succ i))) b)

/-! ## A row -/
structure Row where
  M : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  R : ℕ
  H : ℕ
  ρ : ℕ
  nx : ℕ
  N : ℕ
  lam : List (List ℤ × ℕ)
namespace Row
def sa (r : Row) : Iv := rat r.a 10000
def sb (r : Row) : Iv := rat r.b 10000
def Hv (r : Row) : Iv := rat r.H 1000
def Rv (r : Row) : Iv := rat r.R 100
def s (r : Row) : Iv := ⟨r.sa.lo, r.sb.hi, and r.sa.ok r.sb.ok⟩
def db (r : Row) : Iv := rat r.e 1000
def d (r : Row) : Iv := ⟨(max (rat r.c 1000) r.sa).lo, r.db.hi, and (max (rat r.c 1000) r.sa).ok r.db.ok⟩
def ctx (r : Row) : Ctx := ⟨r.s, r.d, r.db, moms r.Rv (mul F.k0 (eB (div (sq r.Rv) (nat 2)))), sq (mul (mul (rat 227 100) r.Hv) r.s), rat r.ρ 100, r.M⟩
def side (r : Row) : Bool := and (and (and (Nat.blt 0 r.a) (Nat.ble r.b 1300)) (and (Nat.blt 0 r.R) (and (Nat.blt 0 r.H) (Nat.ble r.H 1000)))) (and (and (Nat.blt 0 r.N) (Nat.blt 0 r.ρ))
  (and (and (or (Nat.beq r.H 1000) (le (sub (nat 1) (lop r.d)) (mul (sq r.Hv) (sub (nat 1) r.sb)))) (le (mul r.sb (sq r.Rv)) (rat 342 100))) (and (le (mul (mul (mul (rat 227 100) r.Hv) r.sb) r.Rv) (rat 16 10))
    (or (and (Nat.beq r.M 6) (Nat.ble r.b 450)) (or (and (Nat.beq r.M 5) (Nat.ble r.b 1000)) (Nat.beq r.M 4))))))
def coef (r : Row) : Iv := div (mul (mul (nat 4) (rat r.ρ 100)) (JQ r.Hv r.sa r.sb r.N)) (mul (nat 64) (pow (rat 91 100) 7))
def base (r : Row) : Iv := add (add (mul r.coef (m0 r.Hv r.sa r.sb r.db r.N)) (mul (nat 40) (sq (TQ r.Hv r.Rv r.sa r.sb r.N)))) (cond (Nat.beq r.M 4) (rat 382 100000) (rat 460 100000))
def costs (r : Row) : ℕ → List (List ℤ × ℕ) → Iv
  | _, [] => nat 0
  | l, p :: t => add (add (vcost p.1 r.s r.d (Nat.succ (Nat.mul 2 l))) (rat p.2 1000000000)) (costs r (Nat.succ l) t)
def prices (x : Ctx) (nx : ℕ) : ℕ → List (List ℤ × ℕ) → Bool
  | l, [] => Nat.beq l x.M
  | l, p :: t => and (and (and (lamOk p.1) (lt (bst x.M l) (gk x.ρ l))) (all (cond (Nat.beq l 3) nx 24)
      (uCell x (c5 x.ms l) (fac x.s l) (bst x.M l) (gk x.ρ l) l p.1 (rat p.2 1000000000) (cond (Nat.beq l 3) nx 24)))) (prices x nx (Nat.succ l) t)
/-- `J_0`, the mean, the final inequality. -/
def main (r : Row) : Bool := and (and (le (m0 r.Hv r.sa r.sb r.db r.N) (rat 27 100)) (le (rat 5 100) r.coef)) (all (Nat.succ (Nat.div (Nat.sub r.b r.a) 3)) fun i => goal r.M r.a r.b (add r.base (r.costs 1 r.lam)) i)
def ok (r : Row) : Bool := and r.side (and r.main (prices r.ctx r.nx 1 r.lam))
end Row
end Every.Band.Grid.K
