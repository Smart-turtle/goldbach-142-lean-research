import Conjectures.Goldbach.TmShiftedTrialCore
/-
  Trial division on a whole unary block.  We include the blank to its left
  in the local tape.  Both polarities have a separate compositeness port.
  The finite tape and arithmetic interface is ShiftTrial by Alkaid910.
  J and K both start the trial and implement the wrap. K0 halts.
  The two polarities u and v and the marker j are independent.
-/
namespace TwinTrial
open ShiftTrial
structure Core (T : Table) (u j v : Bool) : Prop where
  a0 : T 0 u = some (true,true,0)
  a1 : T 0 (!u) = some (false,true,4)
  b0 : T 1 u = some (true,true,1)
  b1 : T 1 (!u) = some (true,true,15)
  c0 : T 15 v = some (false,true,15)
  c1 : T 15 (!v) = some (true,false,9)
  d0 : T 9 false = some (!v,false,6)
  e0 : T 4 v = some (true,true,12)
  e1 : T 4 (!v) = some (j,true,11)
  f0 : T 5 false = some (false,false,9)
  f1 : T 5 true = some (false,true,5)
  g0 : T 6 false = some (v,false,6)
  g1 : T 6 true = some (!u,false,7)
  h0 : T 7 false = some (u,false,8)
  h1 : T 7 true = some (u,false,7)
  i0 : T 8 false = some (false,true,0)
  i1 : T 8 true = some (false,true,1)
  j1 : T 9 true = some (true,true,10)
  k0 : T 10 false = none
  k1 : T 10 true = some (false,true,5)
  l0 : T 11 false = some (false,true,14)
  m0 : T 12 v = some (false,true,12)
  m1 : T 12 (!v) = some (false,true,5)
  o1 : T 14 true = some (false,true,9)

variable {T : Table} {u j v w : Bool}
lemma manyLeft {s : Q} {a b : Bool} (hs : T s a = some (b,false,s))
    (ho : s ≠ 14) (hc : s ≠ 2) (k : ℕ) (x : Bool) (l r : Bits) :
    P T (back s (seg a k (x :: l)) r) (s,l,x :: seg b k r) k := by
  induction k generalizing r with
  | zero => exact P.refl _
  | succ k ih =>
    have h := turn hs ho (fun e => False.elim (hc e)) (seg a k (x :: l)) r
      (by cases k <;> simp [seg])
    have h' := h.join (ih (b :: r))
    rw [push,Nat.add_comm 1 k] at h'
    exact h'

def tail (v : Bool) (b a : ℕ) := seg v b ((!v) :: O a [false])
def phase (u v : Bool) (t z b a : ℕ) : C :=
  back 8 (pre t) (seg u z ((!u) :: tail v b a))
def mid' (t z : ℕ) : Bits := true :: O z (false :: pre t)
def check' (v : Bool) (b a z : ℕ) : C := (4,false :: home z,tail v b a)
def level (u v : Bool) (n d : ℕ) := phase u v (n-d-1) 1 (d-1) 0

namespace Core
variable (h : Core T u j v)
include h
theorem scan (t z b a : ℕ) :
    P T (phase u v (t+1) z b a) (15,mid' t z,tail v b a) (z+2) := by
  have h₁ := P.right h.i1 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u) :: tail v b a))
  have h₂ := rightScan h.b0 (by decide) (by intro eq; exact absurd eq (by decide)) z (false :: pre t) ((!u) :: tail v b a)
  exact ((h₁.join h₂).join (P.right h.b1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)

theorem backTo (t z b a : ℕ) :
    P T (9,Z b (mid' t z),false::O a [false]) (phase u v t (z+1) b a)
      (b+z+3) := by
  have p := turn h.d0 (by decide) (by intro eq; exact absurd eq (by decide)) (Z b (mid' t z)) (O a [false]) (zl _ _)
  have p := p.join (manyLeft h.g0 (by decide) (by intro eq; exact absurd eq (by decide)) b true (O z (false :: pre t)) ((!v) :: O a [false]))
  have p := p.join (turn h.g1 (by decide) (by intro eq; exact absurd eq (by decide)) (O z (false :: pre t)) (tail v b a)
    (by cases z <;> simp [O,seg]))
  have p := p.join (manyLeft h.h1 (by decide) (by intro eq; exact absurd eq (by decide)) z false (pre t) ((!u)::tail v b a))
  exact (p.join (turn h.h0 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u)::tail v b a)) (pl t))).pad (by omega)

theorem finishF (t z b : ℕ) :
    P T (5,Z (b+1) (mid' t z),[false]) (phase u v t (z+1) b 0) (b+z+4) := by
  have p := P.left h.f0 (by decide) (by intro eq; exact absurd eq (by decide)) false (Z b (mid' t z)) []
  exact (p.join (h.backTo t z b 0)).pad (by omega)

theorem inc (t z b a : ℕ) :
    P T (phase u v (t+1) z (b+1) a) (phase u v t (z+1) b (a+1)) (2*z+2*b+7) := by
  have p := (h.scan t z (b+1) a).join (rightScan h.c0 (by decide) (by intro eq; exact absurd eq (by decide)) (b+1) (mid' t z) ((!v)::O a [false]))
  have q := P.left h.c1 (by decide) (by intro eq; exact absurd eq (by decide)) false (Z b (mid' t z)) (O a [false])
  exact ((p.join q).join (h.backTo t z b (a+1))).pad (by omega)

theorem wrap (t z a : ℕ) :
    P T (phase u v (t+1) z 0 a) (phase u v t (z+1) a 0) (2*z+2*a+9) := by
  have p := (h.scan t z 0 a).join (P.left h.c1 (by decide) (by intro eq; exact absurd eq (by decide)) true (O z (false::pre t)) (O a [false]))
  have p := p.join (P.right h.j1 (by decide) (by decide) _ _)
  have p := p.join (P.right h.k1 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by decide) a (false :: mid' t z) [false])
  rw [push] at p
  exact (p.join (h.finishF t z a)).pad (by omega)

theorem test (z b a : ℕ) : P T (phase u v 0 z b a) (check' v b a z) (z+2) := by
  have p := P.right h.i0 (by decide) (by intro eq; exact absurd eq (by decide)) [] (seg u z ((!u)::tail v b a))
  have p := p.join (rightScan h.a0 (by decide) (by intro eq; exact absurd eq (by decide)) z [false] ((!u)::tail v b a))
  exact (p.join (P.right h.a1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)

theorem reset (z b a : ℕ) :
    P T (check' v (b+1) a z) (phase u v z 1 (a+b) 0) (2*(a+b)+7) := by
  have p := P.right h.e0 (by decide) (by intro eq; exact absurd eq (by decide)) (false :: home z) (seg v b ((!v)::O a [false]))
  have p := p.join (rightScan h.m0 (by decide) (by intro eq; exact absurd eq (by decide)) b (mid' z 0) ((!v)::O a [false]))
  have p := p.join (P.right h.m1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by intro eq; exact absurd eq (by decide)) a (Z (b+1) (mid' z 0)) [false])
  rw [seg_add,← Nat.add_assoc] at p
  exact (p.join (h.finishF z 0 (a+b))).pad (by omega)

theorem count (d t z b a : ℕ) (hd : b+a+1 = d) :
    ∃ r s k, r+s+1 = d ∧ t+a = k*d+s ∧
      P T (phase u v t z b a) (check' v r s (z+t)) (t*(2*(z+t+d)+7)+(z+t+2)) := by
  induction t generalizing z b a with
  | zero =>
    refine ⟨b,a,0,hd,by simp,?_⟩
    simpa using h.test z b a
  | succ t ih =>
    rw [show z+t.succ = z+1+t by omega, Nat.succ_mul]
    cases b with
    | zero =>
      obtain ⟨r,s,k,h₁,h₂,p⟩ := ih (z+1) a 0 (by omega)
      refine ⟨r,s,k+1,h₁,?_,((h.wrap t z a).join p).pad (by omega)⟩
      rw [Nat.succ_mul]
      omega
    | succ b =>
      obtain ⟨r,s,k,h₁,h₂,p⟩ := ih (z+1) b (a+1) (by omega)
      exact ⟨r,s,k,h₁,by omega,((h.inc t z b a).join p).pad (by omega)⟩


theorem checkDivisor {n d : ℕ} (hd : 0 < d) (h2 : 1 ≤ n-d) :
    ∃ b a, b+a+1 = d ∧ (d ∣ n ↔ d ∣ a+1) ∧
      P T (level u v n d) (check' v b a (n-d)) (n*(2*n+7)+(n+2)) := by
  obtain ⟨b,a,k,h₁,h₂,p⟩ := h.count d (n-d-1) 1 (d-1) 0 (by omega)
  rw [show 1+(n-d-1) = n-d by omega] at p
  have bound := Nat.mul_le_mul (show n-d-1 ≤ n by omega)
    (show 2*(n-d+d)+7 ≤ 2*n+7 by omega)
  refine ⟨b,a,h₁,?_,p.pad (by omega)⟩
  have hm : d ∣ (k+1)*d := dvd_mul_left _ _
  rw [show n = (k+1)*d+(a+1) by rw [Nat.succ_mul]; omega, Nat.dvd_add_right hm]

end Core

def port (j : Bool) (n : ℕ) : C :=
  if n = 1 then (10,[true,false,false],[false])
  else if n.Prime then (14,false::j::false::home (n-1),[])
  else (11,j::false::home (n-divMax n),O (divMax n-1) [false])

def firstFull (n : ℕ) : C := (9,[false,false],O n [false])

namespace Core
variable (h : Core T u j v)
include h

theorem whenDivides {n d b a : ℕ} (hn : 3 ≤ n) (hd : d = divMax n)
    (hs : b+a+1 = d) (hm : d ∣ a+1) :
    P T (check' v b a (n-d)) (port j n) 2 := by
  obtain ⟨_,hl,_,_,hp⟩ := factors hn
  have hh := Nat.le_of_dvd (by omega : 0 < a+1) hm
  rw [port,ite_eq_right (by omega : n ≠ 1),show b=0 by omega]
  by_cases hpr : n.Prime
  · have hd1 := hp.mp hpr
    rw [ite_eq_left hpr,show a = 0 by omega,show d = 1 by omega]
    exact (P.right h.e1 (by decide) (by intro eq; exact absurd eq (by decide)) (false::home (n-1)) [false]).join
      (P.right h.l0 (by decide) (by decide) _ [])
  · rw [ite_eq_right hpr,show divMax n - 1 = a by omega,← hd]
    exact (P.right h.e1 (by decide) (by intro eq; exact absurd eq (by decide)) (false::home (n-d)) (O a [false])).pad (by decide)

theorem whenMiss {n d b a : ℕ} (_hl : 1 ≤ n-d) (hs : b+a+1 = d) (hm : ¬ d ∣ a+1) :
    P T (check' v b a (n-d)) (level u v n (d-1)) (2*d+8) := by
  unfold level
  rw [show n-(d-1)-1=n-d by omega]
  cases b with
  | zero => exact False.elim (hm (by rw [show d=a+1 by omega]))
  | succ b =>
    rw [show d-1-1 = a+b by omega]
    exact (h.reset (n-d) b a).pad (by omega)

def budget (n : ℕ) := n*(2*n+7)+(n+2)+(2*n+8)

theorem descend {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (lo : divMax n ≤ d) (hi : d+1 ≤ n) :
    P T (level u v n d) (port j n) (d*budget n) := by
  obtain ⟨hd,_,hdv,hmax,_⟩ := factors hn
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨b,a,hs,hm,p⟩ := h.checkDivisor (n:=n) (d:=d) (by omega) (by omega)
    rcases eq_or_lt_of_le lo with he|he
    · have hb := Nat.mul_le_mul_right (budget n) (show 1 ≤ d by omega)
      rw [one_mul] at hb
      exact (p.join (h.whenDivides hn he.symm hs (hm.mp (he ▸ hdv)))).pad
        (by apply le_trans _ hb; unfold budget; omega)
    · have miss := mt hm.mpr (hmax d he (by omega))
      have q := h.whenMiss (n:=n) (by omega) hs miss
      have r := ih (d-1) (by omega) (by omega) (by omega)
      have hb : d*budget n = (d-1)*budget n + budget n := by
        rw [← Nat.succ_mul, show (d-1).succ = d by omega]
      exact ((p.join q).join r).pad (by rw [hb]; unfold budget; omega)

end Core
namespace Core
variable (c : Core T true j true)
include c

/-- One leftward displacement of a hole, with a blank at the left end. -/
theorem shrink (a b : ℕ) :
    P T (7, pre (a+1), false :: O b [false,false,false])
      (7, pre a, false :: O (b+1) [false,false,false]) (2*b+11) := by
  have w := turn c.h0 (by decide) (by decide) (pre (a+1)) (O b [false,false,false]) (pl _)
  have w := w.join (P.right c.i1 (by decide) (by decide) _ _)
  have w := w.join (rightScan c.b0 (by decide) (by decide) (b+1) (false::pre a) [false,false,false])
  have w := w.join (P.right c.b1 (by decide) (by decide) _ _)
  have w := w.join (P.left c.c1 (by decide) (by decide) _ _ _)
  have w := w.join (P.right c.j1 (by decide) (by decide) _ _)
  have w := w.join (P.right c.k1 (by decide) (by decide) _ _)
  have w := w.join (P.left c.f0 (by decide) (by decide) _ _ _)
  have w := w.join (P.left c.d0 (by decide) (by decide) _ _ _)
  have w := w.join (P.left c.g1 (by decide) (by decide) _ _ _)
  have w := w.join (manyLeft c.h1 (by decide) (by decide) (b+1) false (pre a) [false,false,false])
  exact w.pad (by omega)

theorem absorb (a b : ℕ) :
    P T (7,pre a,false :: O b [false,false,false])
      (14,false :: j :: false :: home (a+b+1),[])
      (a*(a+2*b+10)+(a+b+6)) := by
  induction a generalizing b with
  | zero =>
    have w := P.left c.h0 (by decide) (by decide) false [] (O b [false,false,false])
    have w := w.join (P.right c.i0 (by decide) (by decide) _ _)
    have w := w.join (rightScan c.a0 (by decide) (by decide) (b+1) [false] [false,false,false])
    have w := w.join (P.right c.a1 (by decide) (by decide) _ _)
    have w := w.join (P.right c.e1 (by decide) (by decide) _ _)
    have w := w.join (P.right c.l0 (by decide) (by decide) _ _)
    rw [Nat.zero_add]
    exact w.pad (by omega)
  | succ a ih =>
    have w := (c.shrink a b).join (ih (b+1))
    rw [show a+1+b+1=a+(b+1)+1 by omega]
    exact w.pad (by apply le_of_eq; ring)
end Core
end TwinTrial
#print axioms TwinTrial.Core.shrink
#print axioms TwinTrial.Core.absorb
namespace TwinTrial
open ShiftTrial
variable {T : Table} {u j v : Bool}
def endsAt (j : Bool) (n k : ℕ) : C :=
  (11, j :: false :: home (n-k), O (k-1) [false])
def largest (n d k : ℕ) : Prop :=
  0 < k ∧ k ≤ d ∧ k ∣ n ∧ ∀ x, x ≤ d → x ∣ n → x ≤ k

namespace Core
variable (c : Core T u j v)
include c

theorem found {n d r s : ℕ} (rs : r+s+1=d) (ok : d ∣ s+1) :
    P T (check' v r s (n-d)) (endsAt j n d) 1 := by
  have le := Nat.le_of_dvd (by omega : 0 < s+1) ok
  rw [show r = 0 by omega,endsAt,show d-1=s by omega]
  exact P.right c.e1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _

theorem latest (n d : ℕ) (h : 0 < d) (h' : d < n) :
    ∃ k, largest n d k ∧ P T (level u v n d) (endsAt j n k) (d*budget n) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    obtain ⟨r,s,rs,eq,w⟩ := c.checkDivisor (n:=n) h (by omega)
    rw [Nat.succ_mul]
    by_cases hd : d+1 ∣ n
    · refine ⟨d+1,⟨h,le_rfl,hd,fun _ e _ => e⟩,?_⟩
      exact (w.join (c.found rs (eq.mp hd))).pad (by unfold budget; omega)
    · have pd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hd (one_dvd _))
      obtain ⟨k,⟨p,q,b,g⟩,w'⟩ := ih n pd (by omega)
      refine ⟨k,⟨p,by omega,b,?_⟩,?_⟩
      · intro x le hx
        exact g _ (lt_of_le_of_ne le (by rintro rfl; contradiction) |> Nat.le_of_lt_succ) hx
      · have z := c.whenMiss (n:=n) (by omega) rs (mt eq.mpr hd)
        exact ((w.join z).join w').pad (by unfold budget; omega)

theorem generic {d t z b a : ℕ} (hz : 0 < z) (hd : b+a+1=d) :
    let n := t+z+d
    ∃ k, (if d ∣ t+a+1 then k=d else largest n (d-1) k) ∧
      P T (phase u v t z b a) (endsAt j n k)
        (t*(2*(z+t+d)+7)+(z+t+2)+(2*d+8)+(d-1)*budget n) := by
  dsimp only
  obtain ⟨r,s,k,rs,div,w⟩ := c.count d t z b a hd
  have e : (d ∣ t+a+1) ↔ d ∣ s+1 := by
    rw [div,Nat.add_assoc,Nat.dvd_add_right (dvd_mul_left d k)]
  have w : P T (phase u v t z b a) (check' v r s (t+z+d-d)) (t*(2*(z+t+d)+7)+(z+t+2)) := by
    rw [show t+z+d-d=z+t by omega]; exact w
  by_cases h : d ∣ t+a+1
  · simp only [ite_eq_left h]
    exact ⟨d,rfl,(w.join (c.found rs (e.mp h))).pad (by omega)⟩
  · simp only [ite_eq_right h]
    have pd : 0 < d-1 := by
      by_contra! h0
      rw [show d=1 by omega] at h
      exact h (one_dvd _)
    obtain ⟨k',p,w'⟩ := c.latest (t+z+d) (d-1) pd (by omega)
    have q := c.whenMiss (n:=t+z+d) (by omega) rs (mt e.mpr h)
    exact ⟨k',p,((w.join q).join w').pad (by omega)⟩
end Core

def holes (a b c d : ℕ) : C :=
  (7,pre a,false :: O b (false :: O c (false :: O d [false])))

/-- The first three internal zeros and the next external zero determine
    an invocation of the very same trial loop, starting at an arbitrary phase. -/
theorem Core.reenter (h : Core T true j true) (a b c d : ℕ) :
    let m := c+d+1
    let n := a+(b+1)+m
    ∃ k t, (if m ∣ a+d+1 then k=m else largest n (m-1) k) ∧
      P T (holes a b c d) (endsAt j n k) t := by
  have w := turn h.h0 (by decide) (by decide) (pre a)
    (O b (false :: O c (false :: O d [false]))) (pl a)
  obtain ⟨k,hi,q⟩ := h.generic (t:=a) (z:=b+1) (b:=c) (a:=d) (d:=c+d+1) (by omega) rfl
  exact ⟨k,_,hi,w.join q⟩
end TwinTrial
#print axioms TwinTrial.Core.latest
#print axioms TwinTrial.Core.generic
#print axioms TwinTrial.Core.reenter
