import Band.Polar.Slope
import Band.Polar.Cert.Terms

/-! # The bound of `val` on one cell of `r` and one cell of the slope, as a natural number

`r ∈ [l,u]/1000`, `C = c/10^5`, `√C ≤ s/N`, `d = d100/100`, slope in `[i,i+1]/128`. -/
section
namespace Band.Cert
open Real

def rU (u : ℕ) : ℕ := du (u*N) 1000
def wU (u : ℕ) : ℕ := du (u*u*N) 1000000
def wL (l : ℕ) : ℕ := l*l*N/1000000
def qL (i : ℕ) : ℕ := 2*i*128*N/(128*128+i*i)
def qU (i : ℕ) : ℕ := du (2*(i+1)*128*N) (128*128+(i+1)*(i+1))
def yL (l i : ℕ) : ℕ := l*qL i/1000
def yU (u i : ℕ) : ℕ := mu (rU u) (qU i)
def iq (i : ℕ) : ℕ := du ((128*128+i*i)*N) (2*i*128)
def aL (u i : ℕ) : ℕ := N-(wU u+mu (du (u*(1000-u)*N) 1000000) (qU i))
def cU (c : ℕ) : ℕ := du (c*N) 100000
def eU (c : ℕ) : ℕ := expU (38480*N/c)
def mU (c k f : ℕ) : ℕ := du (c*c*c*f*50^k*N) (10^15*37^k)
def TU (c y : ℕ) : ℕ := du (140000*N*N) (c*(N+y))
def TL (c y : ℕ) : ℕ := 140000*N*N/(c*(N+y))
def PU (w wl yl yu : ℕ) : ℕ := du (mu (max (w-yl) (yu-wl)) (max (w-yl) (yu-wl))) 3+du (mu (N-wl) (mu yu yu)) 6
def VU (wl yu : ℕ) : ℕ := du (8*(mu (mu (yu-wl) (yu-wl)) (yu-wl))) 45+du (mu (mu (N-wl) (mu yu yu)) (7*yu-6*wl)) 45
def HU (w yu : ℕ) : ℕ := du (4*(mu w w)) 3+du (19*(mu yu yu)) 20
def cube (a : ℕ) : ℕ := mu (mu a a) a
def mn (i A B : ℕ) : ℕ := if i = 0 then B else min A B

/-- The sum of the terms from their ingredients. -/
def core (c i r w B δ d m7 m8 m9 P V H y2 σ j z κ f2 T t ea ez ia q Zh : ℕ) : ℕ :=
  t1U r P B y2 σ+t2U r δ (mu V (cube σ)+mu d (cube j)) (brU y2 B (mu j j))+
  mu δ (mn i (mu q (αU κ (mu V (cube z)+d) m8 (mu f2 T))) (2*(mu r (βU κ (mu V (cube z)+d) z m9 (mu (mu f2 T) T)))))+
  t4U r w B (mu j j) m7 f2+t5U r H δ B (cube j) m8 (mu f2 T)+
  mn i (mu q (mu (mu (du (10*Zh) 7) ea) ia)) (2*(mu r (mu (du (100000*ea) c) ia)))+
  mu P (mn i (mu q (mu (mu ez t) z+mu ez (mu z z)))
    (2*(mu r (mu (mu ez (mu t t)) z+2*(mu (mu ez t) (mu z z))+2*(mu ez (cube z))))))

def cellU (l u c s d100 i : ℕ) : ℕ :=
  core c i (rU u) (wU u) (cU c) s (du (d100*N) 100) (mU c 8 105) (mU c 9 840) (mU c 10 7560)
    (PU (wU u) (wL l) (yL l i) (yU u i)) (VU (wL l) (yU u i)) (HU (wU u) (yU u i)) (mu (yU u i) (yU u i))
    (du (N*N) (N-mu (yU u i) (yU u i))) (du (N*N) (N+yL l i)) (du (N*N) (N-yU u i))
    (VU (wL l) (yU u i)+mu (du (d100*N) 100) (cube (N-yL l i)))
    (mu (eU c) (mu (TU c (yL l i)) (TU c (yL l i)))) (TU c (yL l i)) (TL c (yU u i))
    (expU (aL u i*TL c (yU u i)/N)) (expU ((N-yU u i)*TL c (yU u i)/N)) (du (N*N) (aL u i)) (iq i) (N+yU u i)

/-- What the monotonicity in `B` needs. -/
def okU (u c i : ℕ) : Bool :=
  Nat.ble 1 (N-mu (yU u i) (yU u i)) && Nat.ble (2*N*N) ((N-yU u i)*TL c (yU u i)) && Nat.ble (N*N) (aL u i*TL c (yU u i))

/-- Outward: the sum over the slopes `i/128`, and the comparison with `R/10^7`. -/
def sumU (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumU f k+f k
def allU (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allU f k
def chk (l u c s d100 R : ℕ) : Bool :=
  Nat.ble (c*(N*N)) (s*s*100000) && allU (okU u c) 128 &&
  Nat.ble (4052850*sumU (fun i => du (cellU l u c s d100 i*128) (128*128+i*i)) 128) (R*N)
end Band.Cert
