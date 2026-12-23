import Conjectures.Goldbach.TmShiftedTrialCore

/- The quotient is stored with a bias of one. When the divisor falls
   from d+1 to d, we remove one unit of remainder and advance b times
   modulo d. An overflow contributes a unit to the next quotient and
   spends a free cell. The five run lengths b,c,k,r,x always have sum
   n+1. Inspired by DIV8's quotient loop, with a different recurrence. -/
namespace QuotientTrial
open ShiftTrial

inductive Inner : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | done {c k r x} : Inner 0 c k r x c k r x
  | ordinary {b c k r x z u v w} : Inner b (c+1) k (r+1) x z u v w →
      Inner (b+1) c (k+1) r x z u v w
  | carry {b c r x z u v w} : Inner b (c+2) r 0 x z u v w →
      Inner (b+1) c 0 r (x+1) z u v w

def Inv (n d b c k r x : ℕ) :=
  d = k+r+1 ∧ 2 ≤ b+c ∧ n+d = (b+c)*d+b+r ∧ n+1 = b+c+k+r+x

lemma space {n d b c k r x : ℕ} (h : Inv n d b c k r x) : b+r ≤ x := by
  obtain ⟨rfl,hc,he,hx⟩ := h
  have hh := Nat.mul_le_mul_right (k+r) hc
  rw [Nat.mul_add, Nat.mul_one] at he
  omega

lemma inner {n d b c k r x : ℕ} (h : Inv n d b c k r x) :
    ∃ z u v w : ℕ, Inner b c k r x z u v w ∧ Inv n d 0 z u v w := by
  induction b generalizing c k r x with
  | zero => exact ⟨c,k,r,x,.done,h⟩
  | succ b ih =>
    have hx := space h
    obtain ⟨hd,hc,he,hw⟩ := h
    cases k with
    | succ k =>
      have h : Inv n d b (c+1) k (r+1) x := by
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [show b+(c+1) = b+1+c by omega]
        omega
      obtain ⟨z,u,v,w,g,hh⟩ := ih h
      exact ⟨z,u,v,w,.ordinary g,hh⟩
    | zero =>
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      have h : Inv n d b (c+2) r 0 x := by
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [show b+(c+2) = (b+1+c)+1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨z,u,v,w,g,hh⟩ := ih h
      exact ⟨z,u,v,w,.carry g,hh⟩

inductive Sweep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | hit {b k x} : Sweep b k 0 x b k x
  | next {b k r x z u v w j a y} :
      Inner b 0 k r (x+1) z u v w → Sweep z u v w j a y →
      Sweep b k (r+1) x j a y

lemma smaller {n d b k r x : ℕ} (h : Inv n d 0 b k (r+1) x) :
    Inv n (d-1) b 0 k r (x+1) := by
  obtain ⟨hd,hc,he,hw⟩ := h
  simp only [Nat.zero_add, Nat.add_zero] at he
  have f : b*d = b*(d-1)+b := by
    calc
      b*d = b*((d-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  unfold Inv
  simp only [Nat.add_zero]
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma test {n d b k r x : ℕ} (h : Inv n d 0 b k r x) : d ∣ n ↔ r = 0 := by
  obtain ⟨hd,_,he,_⟩ := h
  simp only [Nat.zero_add,Nat.add_zero] at he
  have hf : d ∣ n ↔ d ∣ n+d := (Nat.dvd_add_left (dvd_refl d)).symm
  rw [hf,he,Nat.dvd_add_right (Nat.dvd_mul_left d b)]
  constructor
  · intro ha
    by_contra hc
    have := Nat.le_of_dvd (show 0 < r by omega) ha
    omega
  · rintro rfl
    exact dvd_zero _

lemma run {n d b k r x : ℕ} (h : Inv n d 0 b k r x) (lower : divMax n ≤ d)
    (dvd : divMax n ∣ n) :
    ∃ j a y, Sweep b k r x j a y ∧ Inv n (a+1) 0 j a 0 y ∧
       divMax n ≤ a+1 ∧ a+1 ≤ d ∧ a+1 ∣ n := by
  cases r with
  | zero =>
    have hd : d = k+1 := by have := h.1; omega
    subst d
    exact ⟨b,k,x,.hit,h,lower,le_rfl,(test h).mpr rfl⟩
  | succ r =>
    have ne : d ≠ divMax n := by
      rintro rfl
      have := (test h).mp dvd
      omega
    obtain ⟨z,u,v,w,hs,hv⟩ := inner (smaller h)
    obtain ⟨j,a,y,g,hi,l₁,l₂,l₃⟩ := run hv (by omega) dvd
    exact ⟨j,a,y,.next hs g,hi,l₁,by omega,l₃⟩
termination_by d
decreasing_by omega

theorem quotient_trial {n : ℕ} (hn : 3 ≤ n) :
    ∃ j a y, Sweep 2 (n-3) 1 1 j a y ∧ j+a+y = n+1 ∧
      a+1 ∣ n ∧ (n.Prime ↔ a = 0) ∧ (a = 0 → j = n+1 ∧ y = 0) := by
  have h : Inv n (n-1) 0 2 (n-3) 1 1 := by unfold Inv; omega
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := factors hn
  obtain ⟨j,a,y,sw,hi,lo,up,dv⟩ := run h (by omega) h₃
  obtain ⟨_,_,he,hw⟩ := hi
  refine ⟨j,a,y,sw,by omega,dv,⟨?_,?_⟩,?_⟩
  · intro hp
    have := hp.eq_one_or_self_of_dvd (a+1) dv
    omega
  · intro ha
    exact h₄.mpr (by omega)
  · rintro rfl
    simp only [Nat.zero_add,Nat.add_zero,Nat.mul_one] at he
    omega


/- Tape conventions as in ShiftTrial (Alkaid910). The five lengths
   in Inv have sum n+1. The word includes three extra ones. -/
structure Kernel (T : Table) : Prop where
  b0 : T 1 false = some (true,true,1)
  b1 : T 1 true = some (false,true,11)
  c0 : T 11 false = some (true,true,11)
  c1 : T 11 true = some (false,false,3)
  d0 : T 3 false = some (true,true,5)
  d1 : T 3 true = some (true,false,5)
  f0 : T 5 false = some (true,false,6)
  f1 : T 5 true = some (false,false,5)
  g0 : T 6 false = some (false,false,8)
  g1 : T 6 true = some (false,false,6)
  i1 : T 8 true = some (false,true,1)

variable {T : Table}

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

def paper (c k r x : ℕ) (s : Bits) :=
  Z c (true :: Z k (true :: Z r (true :: O x s)))

def point (b c k r x : ℕ) (s : Bits) : C :=
  back 8 (pre b) (paper c k r x s)

def mid (b c : ℕ) := false :: O c (false :: pre b)

namespace Kernel
variable (h : Kernel T)
include h

lemma fwd (b c k r x : ℕ) (s : Bits) :
    P T (point (b+1) c k r x s)
    (11,O k (mid b c),true :: Z r (true :: O x s)) (c+k+2) := by
  have p := P.right h.i1 (by decide) (by decide) (pre b) (paper c k r x s)
  have p := p.join (rightScan h.b0 (by decide) (by decide)
    c (false :: pre b) (true :: Z k (true :: Z r (true :: O x s))))
  have p := p.join (P.right h.b1 (by decide) (by decide) _ _)
  exact (p.join (rightScan h.c0 (by decide) (by decide) k (mid b c)
    (true :: Z r (true :: O x s)))).pad (by omega)

lemma leftward (b c : ℕ) (s : Bits) :
    P T (5,O c (false :: pre b),false :: s)
      (back 8 (pre b) (Z (c+1) (true :: s))) (c+2) := by
  have p := turn h.f0 (by decide) (by decide)
    (O c (false :: pre b)) s (by cases c <;> simp [O,seg])
  have p := p.join (manyLeft h.g1 (by decide) (by decide) c false (pre b) (true::s))
  exact (p.join (turn h.g0 (by decide) (by decide) (pre b) (Z c (true::s))
    (pl b))).pad (by omega)

lemma go (b c k r x : ℕ) (s : Bits) :
    P T (point (b+1) c (k+1) r x s)
      (point b (c+1) k (r+1) x s) (2*c+2*k+7) := by
  let tail := Z r (true :: O x s)
  have p := (h.fwd b c (k+1) r x s).join
    (P.left h.c1 (by decide) (by decide) true (O k (mid b c)) tail)
  have p := p.join (turn h.d1 (by decide) (by decide)
    (O k (mid b c)) (false :: tail) (by cases k <;> simp [O,seg,mid]))
  have p := p.join (manyLeft h.f1 (by decide) (by decide)
    k false (O c (false :: pre b)) (true :: false :: tail))
  exact (p.join (h.leftward b c (Z k (true :: false :: tail)))).pad (by omega)

lemma wrap (b c r x : ℕ) (s : Bits) :
    P T (point (b+1) c 0 r (x+1) s)
      (point b (c+2) r 0 x s) (2*c+7) := by
  have p := (h.fwd b c 0 r (x+1) s).join
    (P.left h.c1 (by decide) (by decide) false (O c (false :: pre b))
      (Z r (true :: O (x+1) s)))
  have p := p.join (P.right h.d0 (by decide) (by decide) _ _)
  exact (p.join (h.leftward b (c+1) (Z r (true :: O (x+1) s)))).pad (by omega)

theorem realize {b c k r x z u v w : ℕ} (witness : Inner b c k r x z u v w)
    (s : Bits) : ∃ t : ℕ, P T (point b c k r x s) (point 0 z u v w s) t := by
  induction witness with
  | done => exact ⟨_,P.refl _⟩
  | ordinary hw ih =>
    obtain ⟨t,g⟩ := ih
    exact ⟨_,(h.go _ _ _ _ _ s).join g⟩
  | carry hw ih =>
    obtain ⟨t,g⟩ := ih
    exact ⟨_,(h.wrap _ _ _ _ s).join g⟩
end Kernel
end QuotientTrial
#print axioms QuotientTrial.quotient_trial
#print axioms QuotientTrial.Kernel.realize

