import Conjectures.Goldbach.TmShiftedTrialCore

/- Ascending trial division by updating the quotient.
   Registers b,c count pending and finished units of the quotient.
   The quotient at a checkpoint is c+1. The five unary registers
   contain exactly n-1 units, also at initialization and at the exit.
   A candidate d is tested only while d ≤ the least prime factor. -/
namespace AscendingQuote
open ShiftTrial
structure Inv (n d b c r k x : ℕ) : Prop where
  low : 2 ≤ d
  high : d ≤ n.minFac
  width : d = k+r+1
  value : n+b = (b+c+1)*d+r
  size : n = b+c+r+k+x+1

inductive Trace : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | pass {c k x} : Trace 0 c 0 k x c 0 k x 0
  | single {r k x} : Trace 0 0 r k x 0 r k x 0
  | tick {b c r k x a u v w t} :
      Trace b (c+1) r (k+1) x a u v w t →
      Trace (b+1) c (r+1) k x a u v w (t+1)
  | wrap {b c k x a u v w t} :
      Trace b c k 0 (x+1) a u v w t →
      Trace (b+1) c 0 k x a u v w (t+1)
  | next {c r k x a u v w t} :
      Trace (c+1) 0 r (k+2) x a u v w t →
      Trace 0 (c+1) (r+1) k (x+1) a u v w (t+1)

variable {n d b c r k x : ℕ}
lemma tickInv (h : Inv n d (b+1) c (r+1) k x) : Inv n d b (c+1) r (k+1) x := by
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  rw [show b+1+c=b+(c+1) by omega] at hv
  exact ⟨hl,hg,by omega,by omega,by omega⟩

lemma wrapInv (h : Inv n d (b+1) c 0 k x) : Inv n d b c k 0 (x+1) := by
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  rw [show b+1+c+1=b+c+1+1 by omega,Nat.succ_mul] at hv
  exact ⟨hl,hg,by omega,by omega,by omega⟩

lemma divides (h : Inv n d 0 c r k x) : d ∣ n ↔ r = 0 := by
  have hv := h.value
  simp only [add_zero,zero_add] at hv
  rw [hv,Nat.dvd_add_right (Nat.dvd_mul_left _ _)]
  have hw := h.width
  exact ⟨fun e => Nat.eq_zero_of_dvd_of_lt e (by omega),fun e => e ▸ dvd_zero d⟩

lemma nextInv (h : Inv n d 0 (c+1) (r+1) k x) :
    1 ≤ x ∧ Inv n (d+1) (c+1) 0 r (k+2) (x-1) := by
  have hd : d ≠ n.minFac := by
    intro e
    have hh := Nat.minFac_dvd n
    rw [← e] at hh
    have := (divides h).mp hh
    omega
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  simp only [zero_add,add_zero] at hv hs
  have room := Nat.mul_le_mul_left c hl
  rw [Nat.succ_mul,Nat.succ_mul] at hv
  refine ⟨by omega,by omega,by omega,by omega,?_,by omega⟩
  rw [add_zero,Nat.mul_succ,Nat.succ_mul,Nat.succ_mul]
  omega

def cost (n d b : ℕ) := (n.minFac-d)*(n+1)+b

theorem finish {d b c r k x : ℕ} (h : Inv n d b c r k x) :
    ∃ a u v w t, Trace b c r k x a u v w t ∧
      Inv n (v+u+1) 0 a u v w ∧ (a=0 ∨ u=0) ∧ t ≤ cost n d b := by
  match b,c,r with
  | b+1,c,r+1 =>
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish (tickInv h)
    exact ⟨a,u,v,w,t+1,.tick g,j,e,by unfold cost at *;omega⟩
  | b+1,c,0 =>
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish (wrapInv h)
    exact ⟨a,u,v,w,t+1,.wrap g,j,e,by unfold cost at *;omega⟩
  | 0,0,r =>
    have eq := h.width
    exact ⟨0,r,k,x,0,.single,eq ▸ h,Or.inl rfl,Nat.zero_le _⟩
  | 0,c+1,0 =>
    have eq := h.width
    exact ⟨c+1,0,k,x,0,.pass,eq ▸ h,Or.inr rfl,Nat.zero_le _⟩
  | 0,c+1,r+1 =>
    obtain ⟨hx,h'⟩ := nextInv h
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish h'
    have gg := Trace.next g
    rw [Nat.sub_add_cancel hx] at gg
    refine ⟨a,u,v,w,t+1,gg,j,e,?_⟩
    have hg := h'.high
    have hn := h.size
    unfold cost at *
    rw [show n.minFac-d=n.minFac-(d+1)+1 by omega,Nat.succ_mul]
    omega
termination_by (n.minFac-d,b)
decreasing_by
  all_goals first | (apply Prod.Lex.right;omega) | (apply Prod.Lex.left; have := h'.high;omega)

lemma primeAt (h : Inv n d 0 c r k x) (e : c=0 ∨ r=0) :
    n.Prime ↔ c=0 := by
  have hd := h.low
  have hv := h.value
  have hw := h.width
  have hg := h.high
  simp only [add_zero,zero_add] at hv
  constructor
  · intro p
    rcases e with e|e
    · exact e
    have he := p.eq_one_or_self_of_dvd d ((divides h).mpr e)
    rw [Nat.succ_mul] at hv
    have mul := Nat.mul_le_mul_left c hd
    omega
  · rintro rfl
    rw [Nat.zero_add,one_mul] at hv
    by_contra np
    have hn : n ≠ 1 := by omega
    have hf := Nat.minFac_dvd n
    obtain ⟨l,hl⟩ := hf
    have neq : n ≠ n.minFac := fun he => np (by rw [he]; exact Nat.minFac_prime hn)
    have h₂ : 2 ≤ l := by
      by_contra! h₁
      rcases show l=0 ∨ l=1 by omega with h|h <;> rw [h] at hl <;> simp at hl <;> omega
    have := Nat.mul_le_mul_left n.minFac h₂
    omega

theorem run {n : ℕ} (hn : 2 ≤ n) :
    ∃ a u v w t, Trace (n-2) 0 0 1 0 a u v w t ∧
      n = a + u + v + w + 1 ∧
      n = (a+1)*(v+u+1)+u ∧
      (n.Prime ↔ a=0) ∧
      (¬n.Prime → u=0 ∧ v+1=n.minFac) ∧ t ≤ (n.minFac-2)*(n+1)+(n-2) := by
  have hz := Nat.minFac_prime (show n ≠ 1 by omega)
  have h : Inv n 2 (n-2) 0 0 1 0 := ⟨le_rfl,hz.two_le,rfl,by omega,by omega⟩
  obtain ⟨a,u,v,w,t,g,i,e,c⟩ := finish h
  have p := primeAt i e
  refine ⟨a,u,v,w,t,g,by simpa using i.size,by simpa using i.value,p,?_,c⟩
  intro h'
  have hu := e.resolve_left (mt p.mpr h')
  subst u
  have he := Nat.minFac_le_of_dvd i.low ((divides i).mpr rfl)
  exact ⟨rfl,by have := i.high;omega⟩

/- A fourteen-instruction implementation of the inner counter update.
   The exceptional first wrap at c=r=0 will be part of the reset.
   State C is numbered 15 in order to reuse the finite tape lemmas. -/
structure Clock (T : Table) : Prop where
  i1 : T 8 true = some (true,true,1)
  b0 : T 1 false = some (false,true,1)
  b1 : T 1 true = some (false,true,15)
  c0 : T 15 false = some (true,true,15)
  c1 : T 15 true = some (true,true,3)
  d0 : T 3 false = some (true,false,7)
  d1 : T 3 true = some (true,false,5)
  f0 : T 5 false = some (true,false,6)
  f1 : T 5 true = some (false,false,5)
  g0 : T 6 false = some (false,false,6)
  g1 : T 6 true = some (false,false,8)
  h1 : T 7 true = some (false,false,9)
  j0 : T 9 false = some (true,false,5)
  j1 : T 9 true = some (true,false,9)


def install (U : Table) : Table := fun s b =>
  match s.val with
  | 1  => if b then some (false,true,15) else some (false,true,1)
  | 15 => if b then some (true,true,3) else some (true,true,15)
  | 3  => if b then some (true,false,5) else some (true,false,7)
  | 5  => if b then some (false,false,5) else some (true,false,6)
  | 6  => if b then some (false,false,8) else some (false,false,6)
  | 7  => if b then some (false,false,9) else U s b
  | 8  => if b then some (true,true,1) else U s b
  | 9  => if b then some (true,false,9) else some (true,false,5)
  | _  => U s b

theorem installed (U : Table) : Clock (install U) := by
  constructor <;> rfl

variable {T : Table}
lemma manyLeft {s : Q} {a b : Bool} (hs : T s a = some (b,false,s))
    (ho : s ≠ 14) (hc : s ≠ 2) (k : ℕ) (y : Bool) (l t : Bits) :
    P T (back s (seg a k (y :: l)) t) (s,l,y :: seg b k t) k := by
  induction k generalizing t with
  | zero => exact P.refl _
  | succ k ih =>
    have h := turn hs ho (fun e => False.elim (hc e)) (seg a k (y :: l)) t
      (by cases k <;> simp [seg])
    have h' := h.join (ih (b :: t))
    rw [push,Nat.add_comm 1 k] at h'
    exact h'

def track (b c r k x : ℕ) : C :=
  back 8 (pre b) (Z c (true :: Z k (O (r+1) (false :: O x [false]))))
def middle (b c k : ℕ) := O (k+1) (Z (c+1) (pre (b+1)))
def seen (b c r k x : ℕ) : C := (3,middle b c k,O r (false :: O x [false]))

namespace Clock
variable (h : Clock T)
include h

lemma scan (b c r k x : ℕ) :
    P T (track (b+1) c r k x) (seen b c r k x) (c+k+3) := by
  have a := P.right h.i1 (by decide) (by intro e; exact absurd e (by decide)) (pre b)
    (Z c (true :: Z k (O (r+1) (false :: O x [false]))))
  have a := a.join (rightScan h.b0 (by decide) (by intro e; exact absurd e (by decide)) c
    (pre (b+1)) (true :: Z k (O (r+1) (false :: O x [false]))))
  have a := a.join (P.right h.b1 (by decide) (by intro e; exact absurd e (by decide)) _ _)
  have a := a.join (rightScan h.c0 (by decide) (by intro e; exact absurd e (by decide)) k
    (Z (c+1) (pre (b+1))) (O (r+1) (false :: O x [false])))
  exact (a.join (P.right h.c1 (by decide) (by intro e; exact absurd e (by decide)) _ _)).pad (by omega)

lemma last (b c : ℕ) (z : Bits) :
    P T (5,Z c (pre (b+1)),false :: z)
      (back 8 (pre b) (Z (c+1) (true :: z))) (c+2) := by
  have a := turn h.f0 (by decide) (by intro e; exact absurd e (by decide))
    (Z c (pre (b+1))) z (by cases c <;> simp [Z,pre,O,seg])
  have a := a.join (manyLeft h.g0 (by decide) (by decide) c true (pre b) _)
  exact (a.join (turn h.g1 (by decide) (by intro e; exact absurd e (by decide))
    (pre b) _ (by cases b <;> simp [pre,O,seg]))).pad (by omega)

theorem tick (b c r k x : ℕ) :
    P T (track (b+1) c (r+1) k x) (track b (c+1) r (k+1) x) (2*(c+k)+7) := by
  have a := (h.scan b c (r+1) k x).join (turn h.d1 (by decide) (by intro e; exact absurd e (by decide))
    (middle b c k) (O r (false :: O x [false])) (by simp [middle,O,seg]))
  have a := a.join (manyLeft h.f1 (by decide) (by decide) (k+1) false (Z c (pre (b+1))) _)
  exact (a.join (h.last b c (Z (k+1) (O (r+1) (false :: O x [false]))))).pad (by omega)

theorem wrap (b c k x : ℕ) :
    P T (track (b+1) (c+1) 0 k x) (track b (c+1) k 0 (x+1)) (2*(c+k)+9) := by
  have a := (h.scan b (c+1) 0 k x).join (turn h.d0 (by decide) (by intro e; exact absurd e (by decide))
    (middle b (c+1) k) (O x [false]) (by simp [middle,O,seg]))
  have a := a.join (turn h.h1 (by decide) (by intro e; exact absurd e (by decide))
    (O k (Z (c+2) (pre (b+1)))) (O (x+1) [false]) (by cases k <;> simp [O,Z,seg]))
  have a := a.join (manyLeft h.j1 (by decide) (by decide) k false (Z (c+1) (pre (b+1))) _)
  have a := a.join (turn h.j0 (by decide) (by intro e; exact absurd e (by decide))
    (Z (c+1) (pre (b+1))) _ (by simp [Z,seg]))
  exact (a.join (h.last b c (O (k+1) (false :: O (x+1) [false])))).pad (by omega)

theorem burst (b c r k x : ℕ) (ok : 1 ≤ c+r) :
    ∃ a u v y t, P T (track b c r k x) (track 0 a u v y) t ∧
      t ≤ b*(2*(b+c+k+r)+7) ∧ 1 ≤ a+u ∧
      ∀ n d, Inv n d b c r k (x+1) → Inv n d 0 a u v (y+1) := by
  induction b generalizing c r k x with
  | zero => exact ⟨c,r,k,x,0,.refl _,by simp,ok,fun _ _ h => h⟩
  | succ b ih =>
    match c,r with
    | 0,0 => omega
    | c,r+1 =>
      obtain ⟨a,u,v,y,t,p,m,l,g⟩ := ih (c+1) r (k+1) x (by omega)
      refine ⟨a,u,v,y,_,(h.tick b c r k x).join p,?_,l,fun n d e => g n d (tickInv e)⟩
      rw [Nat.succ_mul b,show b+1+c+k+(r+1) = b+(c+1)+(k+1)+r by omega]
      omega
    | c+1,0 =>
      obtain ⟨a,u,v,y,t,p,m,l,g⟩ := ih (c+1) k 0 (x+1) (by omega)
      refine ⟨a,u,v,y,_,(h.wrap b c k x).join p,?_,l,fun n d e => g n d (wrapInv e)⟩
      rw [Nat.succ_mul b]
      have hb := Nat.mul_le_mul_left b
        (show 2*(b+(c+1)+0+k)+7 ≤ 2*(b+1+(c+1)+k+0)+7 by omega)
      omega

end Clock

lemma lenSeg (a : Bool) (y : ℕ) (z : Bits) :
    (seg a y z).length = y + z.length := by
  induction y <;> simp [seg, *]; omega

lemma space (h : Inv n d b c r k (x+1)) : size (track b c r k x)=n+3 := by
  have j := h.size
  unfold track back size
  have lem : (pre b).tail.length = b := by simp [pre,lenO]
  simp only [lem,O,Z,lenSeg,List.length_cons,List.length_nil]
  omega

/-- From n ≥ 3 the first wrap is fused into initialization. -/
lemma start (v : ℕ) : Inv (v+3) 2 v 0 1 0 1 :=
  ⟨le_rfl,(Nat.minFac_prime (show v+3 ≠ 1 by omega)).two_le,rfl,by omega,by omega⟩

def nextTrack (c r k x : ℕ) : C :=
  if r=0 then track c 0 (k+2) 0 (x+1) else track (c+1) 0 r (k+2) x

lemma reserve (h : Inv n d 0 (c+1) (r+1) x k) : 2 ≤ k := by
  rcases h with ⟨hl,_,hw,hv,hs⟩
  simp only [zero_add,add_zero] at hv hs
  rw [Nat.succ_mul,Nat.succ_mul] at hv
  have hh := Nat.mul_le_mul_left c hl
  omega

/-- Contract for the missing outer action. Its r=0 branch carries out the
    first wrap at the new divisor instead of entering the inner loop there. -/
def Resets (T : Table) :=
  ∀ n d c r k x, Inv n d 0 (c+1) (r+1) k (x+2) →
    ∃ t, P T (track 0 (c+1) (r+1) k (x+1)) (nextTrack c r k x) t

def Done (T : Table) (n : ℕ) (z : C) :=
  ∃ a u v y t, P T z (track 0 a u v y) t ∧
    Inv n (v+u+1) 0 a u v (y+1) ∧
    (n.Prime ↔ a=0) ∧ (¬ n.Prime → u=0 ∧ v+1=n.minFac)
lemma Done.precede {z z' : C} {t : ℕ} (h : Done T n z') (v : P T z z' t) : Done T n z := by
  obtain ⟨a,u,w,y,_,g,j⟩ := h
  exact ⟨a,u,w,y,_,v.join g,j⟩

lemma terminal (h : Inv n d 0 c r k (x+1)) (e : c=0 ∨ r=0) :
    Done T n (track 0 c r k x) := by
  have p := primeAt h e
  have eq := h.width
  refine ⟨c,r,k,x,0,.refl _,eq ▸ h,p,?_⟩
  intro hn
  have hr := e.resolve_left (mt p.mpr hn)
  have hd := Nat.minFac_le_of_dvd h.low ((divides h).mpr hr)
  exact ⟨hr,by have := h.high;omega⟩

theorem cycle (m : Clock T) (j : Resets T) (s : ℕ) (e : n.minFac ≤ d+s)
    (h : Inv n d b c r k (x+1)) (pos : 1 ≤ c+r) :
    Done T n (track b c r k x) := by
  induction s generalizing d b c r k x
  case' succ s ih => have descend := @ih
  all_goals
    obtain ⟨a,u,v,y,t,g,_,_,hk⟩ := m.burst b c r k x pos
    apply Done.precede _ g
    have hp := hk n d h
    by_cases stop : a=0 ∨ u=0
    · exact terminal hp stop
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    have hy := reserve hp
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
    have hn := (nextInv hp).2
    have he := hn.high
    try omega
  · obtain ⟨w,rst⟩ := j n d a u v y hp
    apply Done.precede _ rst
    change Inv n (d+1) (a+1) 0 u (v+2) (y+1) at hn
    cases u with
    | zero =>
      exact descend (d:=d+1) (by omega) (wrapInv hn) (by omega)
    | succ u => exact descend (d:=d+1) (by omega) hn (by omega)

theorem runClock (m : Clock T) (j : Resets T) (v : ℕ) :
    Done T (v+3) (track v 0 1 0 0) :=
  cycle m j (v+3).minFac (by omega) (start v) (by omega)

theorem singleBlock (m : Clock T) (j : Resets T) (v : ℕ) (f : Tape) :
    ∃ a u k x t,
      ShiftTrial.run T (embed f (track v 0 1 0 0)) t =
        some (embed f (track 0 a u k x)) ∧
      ((v+3).Prime ↔ a=0) ∧ (¬(v+3).Prime → u=0 ∧ k+1=(v+3).minFac) := by
  obtain ⟨a,u,k,x,t,g,_,p,y⟩ := runClock m j v
  obtain ⟨s,_,he,_⟩ := g.realize f (n:=v+4) (by have := space (start v);omega)
  exact ⟨a,u,k,x,s,he,p,y⟩
end AscendingQuote
#print axioms AscendingQuote.run
#print axioms AscendingQuote.Clock.tick
#print axioms AscendingQuote.Clock.wrap
#print axioms AscendingQuote.Clock.burst
#print axioms AscendingQuote.singleBlock
#print axioms AscendingQuote.installed

