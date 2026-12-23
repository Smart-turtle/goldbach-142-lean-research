import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-
  Local research record for L-goldbach-tm-goldbach18-behavior-challenge.
  Lean 4.36.0. The final result is TwoWitnesses.separate.
  Two witnesses do not solve the original problem requiring a single table.
  The following seven modules are from Alkaid910's TmShiftedTrialCore.
  Kept in dependency order, with import and linter adjustments for 4.36.0.
  Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1db1ffc/lean/Conjectures/Goldbach/TmShiftedTrialCore
-/
/- The descending trial-division method is inspired by skayla2007 and
   cyanseek's TMFlexible.core_frame (discussion 9250). Here the tape is
   a bounded list zipper. A path records both a time budget and the
   restrictions on every source state, before any controller can run. -/
namespace ShiftTrial

abbrev Q := Fin 18
abbrev Bits := List Bool
abbrev Table := Q → Bool → Option (Bool × Bool × Q)
abbrev C := Q × Bits × Bits

structure Rules (T : Table) (w : Bool) : Prop where
  r0f : T 0 false = some (true,true,0)
  r0t : T 0 true = some (true,true,10)
  r1f : T 1 false = some (false,false,12)
  r1t : T 1 true = some (false,true,1)
  r2f : T 2 false = some (false,true,13)
  r3f : T 3 false = some (w,true,14)
  r3t : T 3 true = some (false,true,1)
  r4t : T 4 true = some (true,true,3)
  r5f : T 5 false = some (false,true,5)
  r5t : T 5 true = some (true,false,12)
  r6f : T 6 false = some (false,false,6)
  r6t : T 6 true = some (true,false,7)
  r7f : T 7 false = some (false,false,7)
  r7t : T 7 true = some (false,false,8)
  r8f : T 8 false = some (false,true,0)
  r8t : T 8 true = some (true,true,11)
  r9t : T 9 true = some (true,true,4)
  r10f : T 10 false = some (true,true,2)
  r10t : T 10 true = some (true,true,3)
  r11f : T 11 false = some (false,true,11)
  r11t : T 11 true = some (true,true,5)
  r12f : T 12 false = some (true,false,6)
  r12t : T 12 true = some (true,true,1)
  r13f : T 13 false = some (false,true,13)
  r13t : T 13 true = some (false,true,1)
  r14t : T 14 true = some (false,true,9)

inductive P (T : Table) : C → C → ℕ → Prop
  | refl (c) : P T c c 0
  | right {q s : Q} {a b : Bool} (h : T q a = some (b,true,s)) (u : q ≠ 14)
      (v : q = 2 → a = false) (l r : Bits) :
      P T (q,l,a::r) (s,b::l,r) 1
  | left {q s : Q} {a b : Bool} (h : T q a = some (b,false,s)) (u : q ≠ 14)
      (v : q = 2 → a = false) (x : Bool) (l r : Bits) :
      P T (q,x::l,a::r) (s,l,x::b::r) 1
  | join {c d e j k} : P T c d j → P T d e k → P T c e (j+k)
  | pad {c d j k} : P T c d j → j ≤ k → P T c d k

def seg (b : Bool) : ℕ → Bits → Bits
  | 0, l => l
  | k+1, l => b :: seg b k l

abbrev O := seg true
abbrev Z := seg false

lemma seg_add (a : Bool) (i j : ℕ) (l : Bits) :
    seg a i (seg a j l) = seg a (i+j) l := by
  induction i with
  | zero => simp [seg]
  | succ i ih => rw [Nat.succ_add,seg,seg,ih]

lemma push (a : Bool) (i : ℕ) (l : Bits) : seg a i (a::l) = seg a (i+1) l := by
  exact seg_add a i 1 l

variable {T : Table} {w : Bool}

lemma rightScan {q : Q} {a b : Bool} (h : T q a = some (b,true,q))
    (u : q ≠ 14) (v : q = 2 → a = false) (k : ℕ) (l r : Bits) :
    P T (q,l,seg a k r) (q,seg b k l,r) k := by
  induction k generalizing l with
  | zero => exact P.refl _
  | succ k ih =>
    have g := (P.right h u v l (seg a k r)).join (ih (b::l))
    rw [push,Nat.add_comm 1 k] at g
    exact g

lemma leftScan {q : Q} (h : T q false = some (false,false,q)) (u : q ≠ 14)
    (k : ℕ) (l r : Bits) (x : Bool) :
    P T (q,(Z k (x::l)).tail,(Z k (x::l)).headD false::r) (q,l,x::Z k r) k := by
  induction k generalizing r with
  | zero => exact P.refl _
  | succ k ih =>
    have g := (P.left h u (fun _ => rfl) ((Z k (x::l)).headD false) (Z k (x::l)).tail r).join (ih (false::r))
    rw [show Z k (false::r) = Z (k+1) r from push false k r,Nat.add_comm 1 k] at g
    have he : (Z k (x::l)).headD false :: (Z k (x::l)).tail = Z k (x::l) := by
      cases k <;> rfl
    rw [he] at g
    exact g

namespace Rules
variable (h : Rules T w)
include h

theorem R0F (l r : Bits) : P T (0,l,false::r) (0,true::l,r) 1 :=
  P.right h.r0f (by decide) (by decide) l r

theorem R0T (l r : Bits) : P T (0,l,true::r) (10,true::l,r) 1 :=
  P.right h.r0t (by decide) (by decide) l r

theorem R1F (x : Bool) (l r : Bits) : P T (1,x::l,false::r) (12,l,x::false::r) 1 :=
  P.left h.r1f (by decide) (by decide) x l r

theorem R1T (l r : Bits) : P T (1,l,true::r) (1,false::l,r) 1 :=
  P.right h.r1t (by decide) (by decide) l r

theorem R2F (l r : Bits) : P T (2,l,false::r) (13,false::l,r) 1 :=
  P.right h.r2f (by decide) (by decide) l r

theorem R3F (l r : Bits) : P T (3,l,false::r) (14,w::l,r) 1 :=
  P.right h.r3f (by decide) (by decide) l r

theorem R3T (l r : Bits) : P T (3,l,true::r) (1,false::l,r) 1 :=
  P.right h.r3t (by decide) (by decide) l r

theorem R4T (l r : Bits) : P T (4,l,true::r) (3,true::l,r) 1 :=
  P.right h.r4t (by decide) (by decide) l r

theorem R5F (l r : Bits) : P T (5,l,false::r) (5,false::l,r) 1 :=
  P.right h.r5f (by decide) (by decide) l r

theorem R5T (x : Bool) (l r : Bits) : P T (5,x::l,true::r) (12,l,x::true::r) 1 :=
  P.left h.r5t (by decide) (by decide) x l r

theorem R6F (x : Bool) (l r : Bits) : P T (6,x::l,false::r) (6,l,x::false::r) 1 :=
  P.left h.r6f (by decide) (by decide) x l r

theorem R6T (x : Bool) (l r : Bits) : P T (6,x::l,true::r) (7,l,x::true::r) 1 :=
  P.left h.r6t (by decide) (by decide) x l r

theorem R7F (x : Bool) (l r : Bits) : P T (7,x::l,false::r) (7,l,x::false::r) 1 :=
  P.left h.r7f (by decide) (by decide) x l r

theorem R7T (x : Bool) (l r : Bits) : P T (7,x::l,true::r) (8,l,x::false::r) 1 :=
  P.left h.r7t (by decide) (by decide) x l r

theorem R8F (l r : Bits) : P T (8,l,false::r) (0,false::l,r) 1 :=
  P.right h.r8f (by decide) (by decide) l r

theorem R8T (l r : Bits) : P T (8,l,true::r) (11,true::l,r) 1 :=
  P.right h.r8t (by decide) (by decide) l r

theorem R9T (l r : Bits) : P T (9,l,true::r) (4,true::l,r) 1 :=
  P.right h.r9t (by decide) (by decide) l r

theorem R10F (l r : Bits) : P T (10,l,false::r) (2,true::l,r) 1 :=
  P.right h.r10f (by decide) (by decide) l r

theorem R10T (l r : Bits) : P T (10,l,true::r) (3,true::l,r) 1 :=
  P.right h.r10t (by decide) (by decide) l r

theorem R11F (l r : Bits) : P T (11,l,false::r) (11,false::l,r) 1 :=
  P.right h.r11f (by decide) (by decide) l r

theorem R11T (l r : Bits) : P T (11,l,true::r) (5,true::l,r) 1 :=
  P.right h.r11t (by decide) (by decide) l r

theorem R12F (x : Bool) (l r : Bits) : P T (12,x::l,false::r) (6,l,x::true::r) 1 :=
  P.left h.r12f (by decide) (by decide) x l r

theorem R12T (l r : Bits) : P T (12,l,true::r) (1,true::l,r) 1 :=
  P.right h.r12t (by decide) (by decide) l r

theorem R13F (l r : Bits) : P T (13,l,false::r) (13,false::l,r) 1 :=
  P.right h.r13f (by decide) (by decide) l r

theorem R13T (l r : Bits) : P T (13,l,true::r) (1,false::l,r) 1 :=
  P.right h.r13t (by decide) (by decide) l r

end Rules
end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Steps
namespace ShiftTrial
variable {T : Table} {w : Bool}

def back (q : Q) (l r : Bits) : C := (q,l.tail,l.headD false :: r)
def pre (t : ℕ) := O t [false]
def tailB (b a : ℕ) := Z b (O (a+1) [false])
def pass (t z b a : ℕ) : C := back 8 (pre t) (Z z (true :: tailB b a))
def mid (t z : ℕ) := true :: Z z (true :: pre t)
def home (k : ℕ) := O k [false]

lemma zl (b : ℕ) (l : Bits) : Z b (true :: l) ≠ [] := by cases b <;> simp [Z,seg]
lemma pl (t : ℕ) : pre t ≠ [] := by cases t <;> simp [pre,O,seg]

theorem turn {q s : Q} {a b : Bool} (r0 : T q a = some (b,false,s))
    (u : q ≠ 14) (v : q = 2 → a = false) (l r : Bits) (hl : l ≠ []) :
    P T (q,l,a::r) (back s l (b::r)) 1 := by
  cases l with
  | nil => contradiction
  | cons x l => exact P.left r0 u v x l r

namespace Rules
variable (h : Rules T w)
include h

theorem rewind (t z b a : ℕ) :
    P T (12,Z b (mid t z),false :: O a [false]) (pass t (z+1) b a) (b+z+3) := by
  have p := (turn h.r12f (by decide) (by decide) (Z b (mid t z)) (O a [false])
    (zl b _)).join (leftScan h.r6f (by decide) b (Z z (true::pre t)) (O (a+1) [false]) true)
  have p := p.join (turn h.r6t (by decide) (by decide) (Z z (true :: pre t)) (tailB b a) (zl z _))
  have p := p.join (leftScan h.r7f (by decide) z (pre t) (true::tailB b a) true)
  exact (p.join (turn h.r7t (by decide) (by decide) (pre t)
    (Z z (true::tailB b a)) (pl t))).pad (by omega)

theorem atEnd (t z b : ℕ) :
    P T (1,Z (b+1) (mid t z),[false]) (pass t (z+1) b 0) (b+z+4) :=
  ((h.R1F false (Z b (mid t z)) []).join (h.rewind t z b 0)).pad (by omega)

theorem scan (t z b a : ℕ) :
    P T (pass (t+1) z b a) (5,mid t z,tailB b a) (z+2) := by
  let r := true::tailB b a
  have p := (h.R8T (pre t) (Z z r)).join
    (rightScan h.r11f (by decide) (by decide) z (true::pre t) r)
  exact (p.join (h.R11T _ _)).pad (by omega)

theorem advance (t z b a : ℕ) :
    P T (pass (t+1) z (b+1) a) (pass t (z+1) b (a+1)) (2*z+2*b+7) := by
  have p := (h.scan t z (b+1) a).join
    (rightScan h.r5f (by decide) (by decide) (b+1) (mid t z) (O (a+1) [false]))
  have p := p.join (h.R5T false (Z b (mid t z)) (O a [false]))
  exact (p.join (h.rewind t z b (a+1))).pad (by omega)

theorem wrap (t z a : ℕ) :
    P T (pass (t+1) z 0 a) (pass t (z+1) a 0) (2*z+2*a+9) := by
  have p := (h.scan t z 0 a).join (h.R5T true (Z z (true :: pre t)) (O a [false]))
  have p := p.join (h.R12T _ _)
  have p := p.join (rightScan h.r1t (by decide) (by decide) (a+1) (mid t z) [false])
  exact (p.join (h.atEnd t z a)).pad (by omega)

end Rules
end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Round
namespace ShiftTrial
variable {T : Table} {w : Bool}

def check (z b a : ℕ) : C := (10,home (z+1),tailB b a)
def enter (z d : ℕ) : C := (3,home (z+2),O d [false])
def cap (n : ℕ) := 6*(n+1)
def start (n d : ℕ) := pass (n-d-2) 1 (d-1) 0

namespace Rules
variable (h : Rules T w)
include h

theorem cycleP (n d t z b a : ℕ) (hd : d = b+a+1) (hn : t+z+d+1 = n) :
    ∃ i j : ℕ, d = i+j+1 ∧ (d ∣ t+a+2 ↔ d ∣ j+2) ∧
      P T (pass t z b a) (pass 0 (t+z) i j) (t*cap n) := by
  induction t generalizing z b a with
  | zero =>
    rw [zero_add,zero_add,zero_mul]
    exact ⟨b,a,hd,Iff.rfl,P.refl _⟩
  | succ t ih =>
    cases b with
    | zero =>
      obtain ⟨i,j,he,hm,p⟩ := ih (z+1) a 0 (by omega) (by omega)
      refine ⟨i,j,he,?_,?_⟩
      · rw [show t+1+a+2 = d+(t+0+2) by omega,Nat.dvd_add_right (dvd_refl _)]
        exact hm
      · rw [show t.succ + z = t+(z+1) by omega]
        exact ((h.wrap t z a).join p).pad (by rw [Nat.succ_mul t (cap n)]; unfold cap; omega)
    | succ b =>
      obtain ⟨i,j,he,hm,p⟩ := ih (z+1) b (a+1) (by omega) (by omega)
      refine ⟨i,j,he,?_,?_⟩
      · rwa [show t+1+a+2 = t+(a+1)+2 by omega]
      · rw [show t.succ + z = t+(z+1) by omega]
        exact ((h.advance t z b a).join p).pad (by rw [Nat.succ_mul t (cap n)]; unfold cap; omega)

theorem finish (z b a : ℕ) : P T (pass 0 z b a) (check z b a) (z+2) := by
  have p := (h.R8F [] (Z z (true::tailB b a))).join
    (rightScan h.r0f (by decide) (by decide) z [false] (true::tailB b a))
  exact (p.join (h.R0T _ _)).pad (by omega)

theorem next0 (z a : ℕ) : P T (enter z (a+1)) (pass z 1 a 0) (2*a+5) := by
  have p := (h.R3T (mid z 0) (O a [false])).join
    (rightScan h.r1t (by decide) (by decide) a (false::mid z 0) [false])
  rw [show seg false a (false :: mid z 0) = Z (a+1) (mid z 0) from push false a _] at p
  exact (p.join (h.atEnd z 0 a)).pad (by omega)

theorem nextLong (z b a : ℕ) :
    P T (check z (b+2) a) (pass z 1 (a+b+1) 0) (2*(a+b)+8) := by
  have p := (h.R10F (home (z+1)) (tailB (b+1) a)).join (h.R2F _ (tailB b a))
  have p := p.join (rightScan h.r13f (by decide) (by decide) b
    (false::mid z 0) (O (a+1) [false]))
  have p := p.join (h.R13T _ (O a [false]))
  have p := p.join (rightScan h.r1t (by decide) (by decide) a
    (false::Z b (false::mid z 0)) [false])
  have hz : seg false a (false::Z b (false::mid z 0)) = Z (a+b+1+1) (mid z 0) := by
    rw [show Z b (false :: mid z 0) = Z (b+1) (mid z 0) from push false b _]
    exact (seg_add false a (b+1+1) _).trans (by rw [show a+(b+1+1)=a+b+1+1 by omega])
  rw [hz] at p
  exact (p.join (h.atEnd z 0 (a+b+1))).pad (by omega)

theorem trial (n d : ℕ) (hd : 1 ≤ d) (hn : d+2 ≤ n) :
    ∃ b a : ℕ, d = b+a+1 ∧ (d ∣ n ↔ d ∣ a+2) ∧
      P T (start n d) (check (n-d-1) b a) ((n+1)*cap n) := by
  obtain ⟨b,a,he,hm,p⟩ := h.cycleP n d (n-d-2) 1 (d-1) 0 (by omega) (by omega)
  refine ⟨b,a,he,?_,?_⟩
  · rw [← hm]
    exact (show d ∣ n ↔ d ∣ d+(n-d-2+0+2) by rw [show d+(n-d-2+0+2) = n by omega]).trans
      (Nat.dvd_add_right (dvd_refl _))
  · rw [show n-d-2+1=n-d-1 by omega] at p
    exact (p.join (h.finish _ _ _)).pad (by
      rw [Nat.succ_mul]
      have hle := Nat.mul_le_mul_right (cap n) (show n-d-2 ≤ n by omega)
      unfold cap at *
      omega)

end Rules
end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Descent
namespace ShiftTrial
variable {T : Table} {w : Bool}

def divMax (n : ℕ) := n/n.minFac

theorem factors {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ divMax n ∧ divMax n+2 ≤ n ∧ divMax n ∣ n ∧
    (∀ d, divMax n < d → d < n → ¬d ∣ n) ∧ (n.Prime ↔ divMax n = 1) := by
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h1 : 1 ≤ divMax n := (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).2
    (by rw [one_mul]; exact Nat.minFac_le (by omega))
  have ht : divMax n * 2 ≤ n := (Nat.mul_le_mul_left (divMax n) h2).trans_eq
    (Nat.div_mul_cancel (Nat.minFac_dvd n))
  have hm : ∀ d, divMax n < d → d < n → ¬ d ∣ n := by
    intro d hd hd' hdv
    have hk : 2 ≤ n/d := by
      have he := Nat.div_mul_cancel hdv
      by_contra h
      have hle := Nat.mul_le_mul_right d (show n/d ≤ 1 by omega)
      omega
    have hmn := Nat.minFac_le_of_dvd hk (Nat.div_dvd_of_dvd hdv)
    have hh := Nat.div_le_div_left (a:=n) hmn (by omega)
    rw [Nat.div_div_self hdv (by omega)] at hh
    exact hd.not_ge hh
  refine ⟨h1,by omega,Nat.div_dvd_of_dvd (Nat.minFac_dvd _),hm,?_⟩
  constructor
  · intro hp
    unfold divMax
    rw [hp.minFac_eq,Nat.div_self (by omega)]
  · intro he
    exact Nat.prime_def_lt'.mpr ⟨by omega,fun d hd hd' => hm d (by omega) hd'⟩

def result (w : Bool) (n : ℕ) : C :=
  if n = 1 then (4,[true,false],[false])
  else if n.Prime then (14,w::home n,[])
  else (2,home (n-divMax n+1),O (divMax n-1) [false])

def cost (n : ℕ) := (n+2)*cap n

namespace Rules
variable (h : Rules T w)
include h

theorem onHit (n d z b a : ℕ) (hn : 3 ≤ n) (hz : z=n-d-1) (hd : d=divMax n)
    (he : d=b+a+1) (hm : d ∣ a+2) :
    P T (check z b a) (result w n) (cap n) := by
  obtain ⟨_,hu,_,_,hp⟩ := factors hn
  have hle := Nat.le_of_dvd (show 0 < a+2 by omega) hm
  unfold result
  rw [ite_eq_right (by omega : n ≠ 1),← hd]
  cases b with
  | zero =>
    have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_refl d)).mp
      (show d ∣ d+1 by rwa [show d+1=a+2 by omega])
    have h1 := Nat.eq_one_of_dvd_one hd1
    have ha : a=0 := by omega
    subst a
    rw [ite_eq_left (hp.mpr (by omega)),show n=z+2 by omega]
    exact ((h.R10T (home (z+1)) [false]).join (h.R3F _ _)).pad (by unfold cap; omega)
  | succ b =>
    have hb : b=0 := by omega
    subst b
    rw [ite_eq_right (show ¬n.Prime from fun ht => (by have := hp.mp ht; omega)),show n-d+1=z+2 by omega,show d-1=a+1 by omega]
    exact (h.R10F (home (z+1)) (O (a+1) [false])).pad (by unfold cap; omega)

theorem onMiss (n d z b a : ℕ) (hz : z=n-d-1) (hn : d ≤ n) (hd : 2 ≤ d)
    (he : d=b+a+1) (hm : ¬d ∣ a+2) :
    P T (check z b a) (start n (d-1)) (cap n) := by
  unfold start
  rw [show n-(d-1)-2=z by omega]
  match b with
  | 0 =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show d-1-1=a by omega]
      exact ((h.R10T (home (z+1)) (O (a+1) [false])).join (h.next0 z a)).pad (by
        unfold cap; omega)
  | 1 => exact (hm (by rw [show a+2=d by omega])).elim
  | b+2 =>
    rw [show d-1-1=a+b+1 by omega]
    exact (h.nextLong z b a).pad (by unfold cap; omega)

theorem descent (n : ℕ) (hn : 3 ≤ n) (d : ℕ) (hd : divMax n ≤ d) (hu : d+2 ≤ n) :
    P T (start n d) (result w n) (d*cost n) := by
  obtain ⟨hp,_,hv,hm,_⟩ := factors hn
  induction d with
  | zero => omega
  | succ d ih =>
    obtain ⟨b,a,he,hh,p⟩ := h.trial n (d+1) (by omega) hu
    rw [Nat.succ_mul]
    by_cases eq : d+1 = divMax n
    · have ph := h.onHit n (d+1) (n-(d+1)-1) b a hn rfl eq he (hh.mp (eq.symm ▸ hv))
      exact (p.join ph).pad (by
        have hc : (n+1)*cap n + cap n = cost n := (Nat.succ_mul (n+1) _).symm
        omega)
    · have ph := h.onMiss n (d+1) (n-(d+1)-1) b a rfl (by omega) (by omega) he
        (fun dv => hm (d+1) (by omega) (by omega) (hh.mpr dv))
      exact ((p.join ph).join (ih (by omega) (by omega))).pad (by
        have hc : (n+1)*cap n + cap n = cost n := (Nat.succ_mul (n+1) _).symm
        omega)

end Rules
end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Entry
namespace ShiftTrial
variable {T : Table} {w : Bool}

def first (n : ℕ) : C := (9,[false],O n [false])

theorem Rules.route (h : Rules T w) (n : ℕ) (hn : 1 ≤ n) :
    P T (first n) (result w n) (16*(n+1)^3-1) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [result,ite_eq_left rfl]
    exact (h.R9T [false] [false]).pad (by decide)
  | 2 =>
    rw [result,ite_eq_right (by decide : (2:ℕ) ≠ 1),ite_eq_left Nat.prime_two]
    exact (((h.R9T [false] [true,false]).join (h.R4T _ _)).join (h.R3F _ _)).pad (by decide)
  | a+3 =>
    obtain ⟨_,hu,_⟩ := factors (show 3 ≤ a+3 by omega)
    have p := (h.R9T [false] (O (a+2) [false])).join
      (h.R4T [true,false] (O (a+1) [false]))
    have p := p.join (h.next0 0 a)
    have g := h.descent (a+3) (by omega) (a+1) (by omega) (by omega)
    unfold start at g
    rw [show a+3-(a+1)-2=0 by omega,show a+1-1=a by omega] at g
    refine (p.join g).pad ?_
    apply Nat.le_sub_of_add_le
    unfold cost cap
    nlinarith [Nat.zero_le a, Nat.zero_le (a^2),Nat.zero_le (a^3)]

end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Realize
namespace ShiftTrial
variable {T : Table} {w : Bool}

abbrev Tape := ℤ → Bool
abbrev Config := Q × ℤ × Tape

def paint (f : Tape) : ℤ → Bits → ℤ → Bool
  | _, [], i => f i
  | s, b::l, i => if i=s then b else paint f (s+1) l i

lemma edit (f : Tape) (l r : Bits) (a b : Bool) (s i : ℤ) :
    paint f s (l ++ b::r) i =
    if i=s+l.length then b else paint f s (l ++ a::r) i := by
  induction l generalizing s with
  | nil => by_cases hi : i = s <;> simp [paint,hi]
  | cons x l ih =>
    simp only [List.cons_append,paint,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hi : i=s
    · rw [ite_eq_left hi,ite_eq_right (by omega : i ≠ s+((l.length:ℤ)+1)),ite_eq_left hi]
    · rw [ite_eq_right hi,ite_eq_right hi,ih,show s+1+l.length = s+((l.length:ℤ)+1) by omega]

lemma read (f : Tape) (l r : Bits) (a : Bool) :
    paint f 0 (l.reverse ++ a::r) l.length = a := by
  simpa using (edit f l.reverse r a a 0 l.length)

def embed (f : Tape) (c : C) : Config :=
  (c.1,c.2.1.length,paint f 0 (c.2.1.reverse ++ c.2.2))

def step (T : Table) (z : Config) : Option Config :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s, z.2.1 + (if r then 1 else -1 : ℤ),
      fun i => if i = z.2.1 then b else z.2.2 i)

theorem goR {q s : Q} {a b : Bool} (h : T q a = some (b,true,s))
    (f : Tape) (l r : Bits) :
    step T (embed f (q,l,a::r)) = some (embed f (s,b::l,r)) := by
  simp only [step,embed,read,h,Option.map_some,List.length_cons,Nat.cast_add,Nat.cast_one,
    List.reverse_cons,List.append_assoc,List.singleton_append,ite_true]
  have e : paint f 0 (l.reverse ++ b::r) =
      fun i => if i=(l.length:ℤ) then b else paint f 0 (l.reverse ++ a::r) i := by
    funext i
    simpa only [List.length_reverse,zero_add] using edit f l.reverse r a b 0 i
  rw [e]; rfl

theorem goL {q s : Q} {a b : Bool} (h : T q a = some (b,false,s))
    (f : Tape) (x : Bool) (l r : Bits) :
    step T (embed f (q,x::l,a::r)) = some (embed f (s,l,x::b::r)) := by
  simp only [step,embed,read,h,Option.map_some, Bool.false_eq_true, ite_false]
  have e : paint f 0 (l.reverse ++ x::b::r) =
      fun i => if i=((x::l).length:ℤ) then b else paint f 0 ((x::l).reverse ++ a::r) i := by
    funext i
    have he := edit f (x::l).reverse r a b 0 i
    rw [List.length_reverse,zero_add] at he
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using he
  rw [e,show ((x::l).length:ℤ) + -1 = l.length by simp]; rfl

def run (T : Table) (c : Config) (t : ℕ) :=
    Nat.rec (motive := fun _ => Option Config) (some c) (fun _ z => z.bind (step T)) t

theorem addRun {x y : Config} {t : ℕ} (h : run T x t = some y) (j : ℕ) :
    run T x (t+j) = run T y j := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (fun z : Option Config => z.bind (step T)) ih

def safe (n : ℕ) (z : Config) : Prop :=
  0 ≤ z.2.1 ∧ z.2.1 ≤ (n:ℤ)+1 ∧
  (z.1=2 → z.2.2 z.2.1=false) ∧ z.1 ≠ 14

def Travel (T : Table) (n : ℕ) (x y : Config) (k : ℕ) : Prop :=
  ∃ t ≤ k, run T x t = some y ∧
    ∀ j, j < t → ∃ z, run T x j = some z ∧ safe n z

lemma Travel.one {x y : Config} {n : ℕ} (h : step T x = some y) (hs : safe n x) :
    Travel T n x y 1 := by
  refine ⟨1,le_rfl,h,fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact ⟨x,rfl,hs⟩

lemma Travel.append {n a b : ℕ} {x y z : Config}
    (p : Travel T n x y a) (q : Travel T n y z b) :
    Travel T n x z (a+b) := by
  obtain ⟨j,hj,he,hp⟩ := p
  obtain ⟨k,hk,hf,hq⟩ := q
  refine ⟨j+k,by omega,(addRun he k).trans hf,fun i hi => ?_⟩
  by_cases hl : i < j
  · exact hp i hl
  obtain ⟨v,hv,hh⟩ := hq (i-j) (by omega)
  exact ⟨v,by rw [← Nat.add_sub_of_le (le_of_not_gt hl),addRun he]; exact hv,hh⟩

def size (c : C) := c.2.1.length + c.2.2.length

theorem P.length {c d : C} {k : ℕ} (p : P T c d k) : size c = size d := by
  induction p with
  | refl => rfl
  | right | left => simp [size]; omega
  | join _ _ h g => exact h.trans g
  | pad _ _ h => exact h

theorem P.realize {c d : C} {n k : ℕ} (p : P T c d k) (f : Tape) (hs : size c=n+2) :
    Travel T n (embed f c) (embed f d) k := by
  induction p with
  | refl c => exact ⟨0,le_rfl,rfl,by intro j hj; omega⟩
  | right h u v l r =>
    apply Travel.one (goR h f l r)
    simp only [size,List.length_cons] at hs
    simp only [safe,embed,read]
    exact ⟨by omega,by omega,v,u⟩
  | left h u v x l r =>
    apply Travel.one (goL h f x l r)
    simp only [size,List.length_cons] at hs
    simp only [safe,embed,read]
    exact ⟨by omega,by simp; omega,v,u⟩
  | join p _ ih jh => exact (ih hs).append (jh (p.length.symm.trans hs))
  | pad _ h ih =>
    obtain ⟨t,ht,hh⟩ := ih hs
    exact ⟨t,ht.trans h,hh⟩

end ShiftTrial

-- Conjectures.Goldbach.TmShiftedTrialCore.Tape
namespace ShiftTrial
variable {T : Table} {w : Bool}

lemma lenO (k : ℕ) : (O k [false]).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

lemma revO (k : ℕ) (r : Bits) :
    (O k [false]).reverse ++ r = false::O k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    change (true::O k [false]).reverse ++ r = _
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih]
    exact congrArg (List.cons false) (push true k r)

lemma fillO (f : Tape) (k : ℕ) (r : Bits) (s i : ℤ) :
    paint f s (O k r) i =
    if s ≤ i ∧ i < s+k then true else paint f (s+k) r i := by
  induction k generalizing s with
  | zero => simp [O,seg]
  | succ k ih =>
    change paint f s (true::O k r) i = _
    rw [paint,ih, Nat.cast_succ,show s+1+(k:ℤ)=s+((k:ℤ)+1) by omega]
    split_ifs <;> first | rfl | omega

def outQ (n : ℕ) : Q := if n=1 then 4 else if n.Prime then 14 else 2
def outH (n : ℕ) : ℕ := if n=1 then 2 else if n.Prime then n+2 else n-divMax n+2
def outF (w : Bool) (n : ℕ) (f : Tape) : Tape :=
  fun i => if i=0 then false else if n.Prime ∧ i=(n:ℤ)+1 then w else f i

lemma showResult (w : Bool) (n : ℕ) (f : Tape) (hn : 1 ≤ n) :
    embed f (result w n) = (outQ n,(outH n:ℤ),
      paint f 0 (false::O n [if n.Prime then w else false])) := by
  by_cases h1 : n=1
  · subst n
    rfl
  unfold result outQ outH
  rw [ite_eq_right h1,ite_eq_right h1,ite_eq_right h1]
  by_cases hp : n.Prime
  · simp only [ite_eq_left hp,embed,home,List.length_cons,lenO,List.reverse_cons,
      revO,List.append_nil]
  · have hn3 : 3 ≤ n := by
      have h2 : n ≠ 2 := fun he => hp (he.symm ▸ Nat.prime_two)
      omega
    obtain ⟨hl,hu,_⟩ := factors hn3
    simp only [ite_eq_right hp,embed,home,lenO,revO]
    have he : O (n-divMax n+1) (O (divMax n-1) [false]) = O n [false] :=
      (seg_add true _ _ _).trans (by rw [show n-divMax n+1+(divMax n-1)=n by omega])
    rw [he]

lemma tapeStart (f : Tape) (n : ℕ) (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true)
    (hz : f ((n:ℤ)+1) = false) : embed f (14,[],O (n+1) [false]) = (14,0,f) := by
  change (14,(0:ℤ),paint f 0 (O (n+1) [false])) = ((14,0,f) : Config)
  have he : paint f 0 (O (n+1) [false]) = f := by
    funext i
    rw [fillO,Nat.cast_succ,zero_add,paint,paint]
    split
    · exact (hf i (by omega) (by omega)).symm
    · split
      · subst i; exact hz.symm
      · rfl
  rw [he]

lemma tapeEnd (w : Bool) (f : Tape) (n : ℕ) (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true)
    (hz : f ((n:ℤ)+1) = false) (hn : 1 ≤ n) :
    embed f (result w n) = (outQ n,(outH n:ℤ),outF w n f) := by
  rw [showResult w n f hn]
  have he : paint f 0 (false::O n [if n.Prime then w else false]) = outF w n f := by
    funext i
    unfold outF
    rw [paint,fillO,paint,paint]
    by_cases h0 : i=0
    · rw [ite_eq_left h0,ite_eq_left h0]
    rw [ite_eq_right h0,ite_eq_right h0]
    by_cases h1 : i=(n:ℤ)+1
    · subst i
      rw [ite_eq_right (by omega : ¬ ((0:ℤ)+1 ≤ (n:ℤ)+1 ∧ (n:ℤ)+1 < 0+1+n)),
          ite_eq_left (by omega : (n:ℤ)+1 = 0+1+n),hz]
      simp
    rw [ite_eq_right (show ¬(n.Prime ∧ i=(n:ℤ)+1) from fun g => h1 g.2)]
    split
    · exact (hf i (by omega) (by omega)).symm
    · rw [ite_eq_right (by omega : i ≠ (0:ℤ)+1+n)]
  rw [he]

end ShiftTrial

-- End of the shared ShiftTrial library.
/- Two separately quantified witnesses for subgoals of the 18-state challenge.
  Both machines use exactly the same entry, halt, and blank-start labels.
  No claim is made for the conjunction of all goals on a single witness. -/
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

theorem startF (n : ℕ) :
    P T (10,[true,false,false],O (n+1) [false])
      (5,false::mid' 0 0,O n [false]) 5 := by
  exact (P.right h.k1 (by decide) (by decide) _ _).pad (by decide)

theorem start (n : ℕ) :
    P T (firstFull (n+2)) (phase u v 0 1 n 0) (2*n+10) := by
  have p := P.right h.j1 (by decide) (by decide) [false,false] (O (n+1) [false])
  have p := p.join (h.startF n)
  have p := p.join (rightScan h.f1 (by decide) (by decide) n (false::mid' 0 0) [false])
  rw [push] at p
  exact (p.join (h.finishF 0 0 n)).pad (by omega)

theorem route (n : ℕ) (hn : 1 ≤ n) :
    P T (firstFull n) (port j n) ((n+1)*budget n) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [port,ite_eq_left rfl]
    exact (P.right h.j1 (by decide) (by decide) [false,false] [false]).pad (by decide)
  | 2 =>
    rw [port,ite_eq_right (by decide : (2:ℕ) ≠ 1),ite_eq_left Nat.prime_two]
    have p := (h.start 0).join (h.test 1 0 0)
    have p := p.join (P.right h.e1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)
    exact (p.join (P.right h.l0 (by decide) (by decide) _ _)).pad (by decide)
  | n+3 =>
    have p := h.start (n+1)
    have hd := (factors (by omega : 3 ≤ n+3)).2.1
    have q := h.descend (n:=n+3) (by omega) (n+2) (by omega) (by omega)
    rw [level,show n+3-(n+2)-1=0 by omega,show n+2-1=n+1 by omega] at q
    exact (p.join q).pad (by
      rw [show n+3+1=n+2+2 by omega, Nat.add_mul (n+2) 2]
      unfold budget
      omega)

theorem execute (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hl : f 0 = false) (hf : ∀ i : ℤ, 1 ≤ i → i ≤ (n:ℤ)+1 → f i = true) (hz : f ((n:ℤ)+2) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*budget n ∧
      run T (14,1,f) t = some (embed f (port j n)) := by
  have hinit : embed f (14,[false],O (n+1) [false]) = (14,1,f) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint f 0 (false :: O (n+1) [false]) i = _
    simp only [paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm |
      rw [show i=0 by omega,hl] | rw [show i=(n:ℤ)+2 by omega,hz]
  have p : run T (14,1,f) 1 = some (embed f (firstFull n)) := by
    have e := goR h.o1 f [false] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl,hinit] at e
    exact e
  have sz : size (firstFull n) = (n+1)+2 := by
    simp only [size,firstFull,lenO,List.length_cons,List.length_nil]; omega
  obtain ⟨k,hk,he,_⟩ := (h.route n hn).realize f sz
  exact ⟨1+k,by omega,by omega,(addRun p k).trans he⟩
end Core

def site (n : ℕ) : Q := if n = 1 then 10 else if n.Prime then 14 else 11
def tapeOut (n : ℕ) (j : Bool) (f : Tape) : Tape := fun i =>
  if n = 1 then (if i = 0 then false else f i)
  else if i = (n:ℤ)-divMax n then false
  else if i = (n:ℤ)-divMax n+1 then j else f i

lemma appendRun (k : ℕ) (l r : Bits) : O k l ++ r = O k (l ++ r) := by
  induction k <;> simp_all [O,seg]

def padTape (f : Tape) : Tape := fun i => f (i-1)

theorem readout (n : ℕ) (f : Tape) (hn : 1 ≤ n) (hl : f (-1) = false)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    embed (padTape f) (port j n) = (site n,(outH n : ℤ)+1,padTape (tapeOut n j f)) := by
  by_cases h1 : n = 1
  · subst n
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint (padTape f) 0 [false,false,true,false] i = _
    simp only [paint,tapeOut,ite_true,padTape]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i-1 = (↑(1:ℕ):ℤ)+1 by omega, hz] | rw [show i-1 = -1 by omega,hl]
  by_cases hp : n.Prime
  · have hn' : n-1+1 = n := by omega
    have hd : divMax n = 1 := by simp [divMax,hp.minFac_eq, Nat.div_self hp.pos]
    simp only [port,site,outH,ite_eq_right h1,ite_eq_left hp, embed,home,
      List.length_cons,lenO,List.reverse_cons,List.append_nil,revO,hn']
    refine Prod.ext rfl (Prod.ext (by push_cast; omega) ?_)
    funext i
    simp only [List.cons_append,List.nil_append,appendRun,tapeOut,ite_eq_right h1,paint,fillO,padTape]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i-1 = (n:ℤ)+1 by omega,hz] | rw [show i-1 = -1 by omega,hl]
  · have hn' : 3 ≤ n := by
      by_contra! ha
      exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
    have hrel := factors hn'
    have hbin := hrel.1
    have hhigh := hrel.2.1
    simp only [port,site,outH,ite_eq_right h1,ite_eq_right hp,embed,home,List.length_cons,
      lenO,List.reverse_cons,revO]
    refine Prod.ext rfl (Prod.ext (by push_cast; omega) ?_)
    funext i
    simp only [List.cons_append,List.nil_append,appendRun,tapeOut,ite_eq_right h1,paint,fillO,padTape]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i-1 = (n:ℤ)+1 by omega,hz] | rw [show i-1 = -1 by omega,hl]

abbrev Relative := Q × Tape
def localStep (T : Table) (x : Relative) : Option Relative :=
  (T x.1 (x.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s, fun i => if i+d=0 then b else x.2 (i+d))
def localRun (T : Table) (x : Relative) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option Relative) (some x)
    (fun _ z => z.bind (localStep T)) n
def focus (x : Config) : Relative := (x.1,fun i => x.2.2 (i+x.2.1))

theorem focusStep (T : Table) (x : Config) :
    (step T x).map focus = localStep T (focus x) := by
  rcases x with ⟨s,m,f⟩
  simp only [step,localStep,focus,zero_add,Option.map_map,Function.comp_def]
  cases e : T s (f m) with
  | none => rfl
  | some v =>
    rcases v with ⟨b,r,q⟩
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext i
    rw [show i+(m+(if r then 1 else -1))=i+(if r then 1 else -1)+m by omega]
    simp

theorem focusRun (T : Table) (x : Config) (k : ℕ) :
    (run T x k).map focus = localRun T (focus x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((run T x k).bind _).map focus = (localRun T (focus x) k).bind _
    rw [← ih]
    cases run T x k with
    | none => rfl
    | some y => exact focusStep T y

theorem Core.solveBlock (h : Core T u j v) (n : ℕ) (f : Tape) (hn : 1 ≤ n) (hl : f (-1) = false)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*Core.budget n ∧
      localRun T (14,f) t =
        some (site n,fun i => tapeOut n j f (i+outH n)) := by
  obtain ⟨t,ht,hb,he⟩ := h.execute n (padTape f) hn hl
    (fun i hi hu => hf (i-1) (by omega) (by omega)) (by
      change f ((n:ℤ)+2-1) = false
      rw [show (n:ℤ)+2-1=n+1 by omega,hz])
  rw [readout n f hn hl hf hz] at he
  have hs := focusRun T (14,1,padTape f) t
  rw [he] at hs
  simp only [focus,padTape,add_sub_cancel_right,Option.map_some,
    show ∀ i k : ℤ, i+(k+1)-1=i+k by intros; omega] at hs
  exact ⟨t,ht,hb,hs.symm⟩

def goes (T : Table) (x y : Relative) := ∃ t : ℕ, 0 < t ∧ localRun T x t = some y

lemma goes.trans {x y z : Relative} (a : goes T x y) (b : goes T y z) : goes T x z := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,_,et⟩ := b
  have e : ∀ k, localRun T x (s+k) = localRun T y k := by
    intro k
    induction k with
    | zero => exact es
    | succ k ih => exact congrArg (fun m => Option.bind m (localStep T)) ih
  exact ⟨s+t,by omega,(e t).trans et⟩

def pairTape (p q : ℕ) : Tape :=
  fun i => decide ((0 ≤ i ∧ i ≤ p) ∨ ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+q+2))
def pair (p q : ℕ) : Relative := (14,pairTape p q)
def halt (n : ℕ) : Relative :=
  (10,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))
def afterBlock (n : ℕ) (j : Bool) (f : Tape) : Relative :=
  (site n,fun i => tapeOut n j f (i+outH n))

theorem Core.left (h : Core T u j v) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    goes T (pair p q) (afterBlock p j (pairTape p q)) := by
  obtain ⟨t,ht,_,e⟩ := h.solveBlock p (pairTape p q) hp (by simp [pairTape];omega)
    (fun i hi hl => by simp [pairTape,hi,hl]) (by simp [pairTape])
  exact ⟨t,ht,e⟩

theorem Core.unit (h : Core T u j v) (q : ℕ) :
    goes T (pair 1 q) (halt (q+1)) := by
  have hj : afterBlock 1 j (pairTape 1 q) = halt (q+1) := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [halt,afterBlock,outH,tapeOut,pairTape]
    omega
  rw [← hj]
  exact h.left le_rfl q

theorem Core.stop (h : Core T u j v) (m : ℕ) : localStep T (halt m) = none := by
  simp [localStep,halt,h.k0]

def secondTape (p q : ℕ) (j : Bool) : Tape :=
  (afterBlock p j (pairTape p q)).2

theorem Core.two (h : Core T u j v) {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    goes T (pair p q) (afterBlock q j (secondTape p q j)) := by
  have p2 := hp.two_le
  have he : afterBlock p j (pairTape p q) = (14,secondTape p q j) := by
    simp only [secondTape,afterBlock,site,ite_eq_right hp.ne_one,ite_eq_left hp]
  have l := h.left (by omega : 1 ≤ p) q
  rw [he] at l
  have hd' : divMax p = 1 := by simp [divMax,hp.minFac_eq, Nat.div_self hp.pos]
  have front : ∀ i : ℤ, 0 ≤ i → i ≤ q → secondTape p q j i = true := by
    intro i hi hu
    simp [secondTape,afterBlock,outH,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  have empty : secondTape p q j (q+1) = false := by
    simp [secondTape,afterBlock,outH,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  have last : secondTape p q j (-1) = false := by
    have hd : divMax p = 1 := by simp [divMax,hp.minFac_eq, Nat.div_self hp.pos]
    simp [secondTape,afterBlock,outH,tapeOut,hp,hp.ne_one,pairTape,hd]
    split_ifs <;> omega
  obtain ⟨t,ht,_,e⟩ := h.solveBlock q (secondTape p q j) (by omega) last front empty
  exact l.trans ⟨t,ht,e⟩

/-- Twelve positions with no restrictions, including five entire states.
    2, 3, 13, 16, 17 are free. So are 11 on one and 14 on zero. -/
def install (u j v : Bool) (base : Table) : Table := fun s b =>
  match s.val with
  | 0 => if b = u then some (true,true,0) else some (false,true,4)
  | 1 => if b = u then some (true,true,1) else some (true,true,15)
  | 4 => if b = v then some (true,true,12) else some (j,true,11)
  | 5 => if b then some (false,true,5) else some (false,false,9)
  | 6 => if b then some (!u,false,7) else some (v,false,6)
  | 7 => if b then some (u,false,7) else some (u,false,8)
  | 8 => if b then some (false,true,1) else some (false,true,0)
  | 9 => if b then some (true,true,10) else some (!v,false,6)
  | 10 => if b then some (false,true,5) else none
  | 11 => if b then base s b else some (false,true,14)
  | 12 => if b = v then some (false,true,12) else some (false,true,5)
  | 14 => if b then some (false,true,9) else base s b
  | 15 => if b = v then some (false,true,15) else some (true,false,9)
  | _ => base s b

theorem installed (base : Table) (u j v : Bool) : Core (install u j v base) u j v := by
  constructor <;> first | rfl | cases u <;> rfl | cases v <;> rfl

structure Finishes (T : Table) (j : Bool) (start : Q) : Prop where
  init : goes T (start,fun _ => false) (pair 2 2)
  left : ∀ p q, 2 ≤ p → 2 ≤ q → ¬p.Prime →
    goes T (afterBlock p j (pairTape p q)) (pair (p-1) (q+1))
  right : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → ¬q.Prime →
    goes T (afterBlock q j (secondTape p q j)) (pair (p-1) (q+1))
  both : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → q.Prime →
    goes T (afterBlock q j (secondTape p q j)) (pair (p+q) 2)

theorem assemble {start : Q} (c : Core T u j v) (r : Finishes T j start) :
    goes T (start,fun _ => false) (pair 2 2) ∧
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → goes T (pair p q) (pair (p+q) 2)) ∧
      (¬(p.Prime ∧ q.Prime) → goes T (pair p q) (pair (p-1) (q+1)))) ∧
    (∀ q, 2 ≤ q → goes T (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep T (halt n) = none) := by
  refine ⟨r.init,?_,fun q _ => c.unit q,c.stop⟩
  intro p q hp hq
  constructor
  · rintro ⟨u₁,u₂⟩
    exact (c.two u₁ hq).trans (r.both p q hp hq u₁ u₂)
  · intro hn
    by_cases h : p.Prime
    · exact (c.two h hq).trans (r.right p q hp hq h (fun k => hn ⟨h,k⟩))
    · exact (c.left (by omega : 1 ≤ p) q).trans (r.left p q hp hq h)
def atH (s : Q) (z : ℤ) (f : Tape) : Relative := (s, fun i => f (i+z))
def ink (f : Tape) (z : ℤ) (b : Bool) : Tape := fun i => if i=z then b else f i
def moves (T : Table) (x y : Relative) := x = y ∨ goes T x y
variable {T : Table} {x y z : Relative} {s t : Q} {a b r : Bool} {i k : ℤ} {f g : Tape}
theorem goes.more (p : goes T x y) (q : moves T y z) : goes T x z := by
  rcases q with rfl|q
  exact p
  exact p.trans q
theorem write (hs : T s a = some (b,r,t)) (hi : f i = a)
    (hg : ink f i b = g) :
    goes T (atH s i f) (atH t (i + (if r then 1 else -1)) g) := by
  subst g
  refine ⟨1,by decide,?_⟩
  change localStep _ _ = _
  simp only [localStep,atH,zero_add,hi,hs,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  funext d
  simp only [ink]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem read (hs : T s a = some (a,r,t)) (hi : f i = a) :
    goes T (atH s i f) (atH t (i + (if r then 1 else -1)) f) := by
  apply write hs hi
  funext d
  by_cases hd : d = i <;> simp [ink,hd,hi]
theorem sweepL {i : ℤ} (hs : T s a = some (a,false,s)) (h : k ≤ i)
    (ha : ∀ d, d ≤ i → k < d → f d = a) :
    moves T (atH s i f) (atH s k f) := by
  by_cases e : i = k
  · exact .inl (by rw [e])
  have he := sweepL (i:=i+ -1) hs (by omega : k ≤ i+ -1) (fun d hd => ha d (by omega))
  exact .inr ((read hs (ha i le_rfl (by omega))).more he)
termination_by (i-k).toNat
decreasing_by omega


/- The blank is the degenerate two-prime return with both surviving
   runs of length zero. All positions are absolute until the final step. -/
def raw (a b : ℤ) : Tape :=
  fun i => decide (0 ≤ i ∧ i < a ∨ a+3 ≤ i ∧ i < b)
def staged (a b : ℤ) : Tape :=
  fun i => decide (0 ≤ i ∧ i < a ∨ a+3 ≤ i ∧ i < b ∨ b+1 ≤ i ∧ i ≤ b+3)
def joined (b : ℤ) : Tape :=
  fun i => decide (0 ≤ i ∧ i < b ∨ b+1 ≤ i ∧ i ≤ b+3)
structure ReturnV (T : Table) : Prop where
  o0 : T 14 false = some (true,false,13)
  n0 : T 13 false = some (false,false,17)
  n1 : T 13 true = some (false,true,3)
  r0 : T 17 false = some (true,false,2)
  r1 : T 17 true = some (false,false,3)
  c0 : T 2 false = some (true,true,13)
  c1 : T 2 true = some (true,false,2)
  d0 : T 3 false = some (true,false,16)
  d1 : T 3 true = some (true,false,3)
  q0 : T 16 false = some (true,false,17)
  q1 : T 16 true = some (false,true,14)
namespace ReturnV
variable (c : ReturnV T)
include c

theorem suffix (a b : ℤ) (ha : 0 ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 14 (b+3) (raw a b)) (atH 3 (b-1) (staged a b)) := by
  have h := write c.o0 (by simp [raw]; omega : raw a b (b+3) = false) rfl
  have h := h.trans (read c.n0 (by simp [ink,raw]; omega))
  have h := h.trans (write c.r0 (by simp [ink,raw]; omega) rfl)
  have h := h.trans (write c.c0 (by simp [ink,raw]; omega) rfl)
  have h := h.trans (write c.n1 (by simp [ink]) rfl)
  have h := h.trans (write c.d0 (by simp [ink,raw]; omega) rfl)
  have h := h.trans (write c.q0 (by simp [ink]) rfl)
  have h := h.trans (write c.r1 (by simp [ink]) (g:=staged a b)
    (by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [ink,raw,staged,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> simp <;> omega))
  convert h using 2
  congr 1; simp; omega

theorem centerV (a b : ℤ) (ha : 0 ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 3 (a+2) (staged a b)) (atH 2 (a-1) (joined b)) := by
  have h := write c.d0 (by simp [staged]; omega : staged a b (a+2) = false) rfl
  have h := h.trans (write c.q0 (by simp [ink,staged]; omega) rfl)
  have h := h.trans (write c.r0 (by simp [ink,staged]; omega) (g:=joined b)
    (by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [ink,staged,joined,Bool.false_eq_true,ite_false]
      split_ifs <;> simp <;> omega))
  convert h using 2
  congr 1; simp; omega

theorem finishV (b : ℤ) (hb : 3 ≤ b) :
    goes T (atH 2 (-1) (joined b)) (atH 14 0 (joined b)) := by
  have h := write c.c0 (by simp [joined]; omega : joined b (-1) = false) rfl
  have h := h.trans (write c.n1 (by simp [ink,joined]; omega) rfl)
  have h := h.trans (read c.d1 (by simp [ink,joined]; omega))
  have h := h.trans (write c.d0 (by simp [ink]) rfl)
  have h := h.trans (write c.q1 (by simp [ink]) (g:=joined b)
    (by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [ink,joined,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> simp <;> omega))
  convert h using 2
  congr 1

theorem bothRuns (a b : ℤ) (ha : 0 ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 14 (b+3) (raw a b)) (atH 14 0 (joined b)) := by
  have h := c.suffix a b ha hb
  have h := h.more (sweepL c.d1 (k:=a+2) (by omega)
    (fun d hd hk => by simp [staged]; omega))
  have h := h.trans (c.centerV a b ha hb)
  have h := h.more (sweepL c.c1 (k:= -1) (by omega)
    (fun d hd hk => by simp [joined]; omega))
  exact h.trans (c.finishV b (by omega))

theorem init : goes T (14,fun _ => false) (pair 2 2) := by
  have h := c.bothRuns 0 3 le_rfl le_rfl
  have e : raw 0 3 = (fun _ => false) := by
    funext i
    simp [raw]
  have f : atH 14 0 (joined 3) = pair 2 2 := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [atH,pair,pairTape,joined]
    omega
  rw [e,f] at h
  exact h

theorem both {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    goes T (afterBlock q false (secondTape p q false)) (pair (p+q) 2) := by
  have p2 := hp.two_le
  have q2 := hq.two_le
  have dp : divMax p = 1 := by simp [divMax,hp.minFac_eq,Nat.div_self hp.pos]
  have dq : divMax q = 1 := by simp [divMax,hq.minFac_eq,Nat.div_self hq.pos]
  have h := c.bothRuns ((p:ℤ)-1) ((p:ℤ)+q+1) (by omega) (by omega)
  convert h using 1
  · apply Prod.ext
    · simp [afterBlock,site,hq,hq.ne_one,atH]
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [afterBlock,secondTape,pairTape,outH,tapeOut,raw,atH,hp,hp.ne_one,hq,hq.ne_one,dp,dq]
    omega
  · apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [atH,pair,pairTape,joined]
    omega
end ReturnV

def vbase (alt : Option (Bool × Bool × Q)) : Table := fun s b =>
  match s.val with
  | 2 => if b then some (true,false,2) else some (true,true,13)
  | 3 => if b then some (true,false,3) else some (true,false,16)
  | 11 => alt
  | 13 => if b then some (false,true,3) else some (false,false,17)
  | 14 => some (true,false,13)
  | 16 => if b then some (false,true,14) else some (true,false,17)
  | 17 => if b then some (false,false,3) else some (true,false,2)
  | _ => none
def vtable (u v : Bool) (alt : Option (Bool × Bool × Q)) :=
  install u false v (vbase alt)

theorem vFamily (u v : Bool) (alt : Option (Bool × Bool × Q)) :
    let M := vtable u v alt
    goes M (14,fun _ => false) (pair 2 2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → goes M (pair p q) (pair (p+q) 2)) ∧
    (∀ q, goes M (pair 1 q) (halt (q+1))) ∧
    ∀ n, localStep M (halt n) = none := by
  have c : ReturnV (vtable u v alt) := by constructor <;> rfl
  have a := installed (vbase alt) u false v
  exact ⟨c.init, fun _ _ hp hq => (a.two hp hq.two_le).trans (c.both hp hq),
    a.unit,a.stop⟩


end TwinTrial
/- 
The arithmetic and finite tape interface are due to ShiftTrial (Alkaid910).
This machine counts the remainder by moving a single hole in a block of ones.
The numeric labels 2 and 15 have been exchanged relative to the search table.
The entry is 14, the halt is 4, and the composite exit reads 0 in state 15.
-/
namespace SingleHole
open ShiftTrial
structure Core (T : Table) (u j w : Bool) : Prop where
  a0 : T 0 u = some (true,true,0)
  a1 : T 0 (!u) = some (true,true,10)
  b0 : T 1 u = some (false,true,1)
  b1 : T 1 (!u) = some (j,true,5)
  c1 : T 15 true = some (!j,true,13)
  d0 : T 3 false = some (w,true,14)
  d1 : T 3 true = some (!j,true,12)
  e0 : T 4 false = none
  e1 : T 4 true = some (j,true,3)
  f0 : T 5 false = some (true,false,11)
  f1 : T 5 true = some (!j,true,5)
  g0 : T 6 j = some (!u,false,7)
  g1 : T 6 (!j) = some (true,false,6)
  h0 : T 7 false = some (u,false,7)
  h1 : T 7 true = some (u,false,8)
  i0 : T 8 false = some (false,true,0)
  i1 : T 8 true = some (true,true,1)
  j1 : T 9 true = some (true,true,4)
  k0 : T 10 false = some (j,true,3)
  k1 : T 10 true = some (j,true,15)
  l0 : T 11 j = some (j,true,12)
  l1 : T 11 (!j) = some (false,false,6)
  m0 : T 12 false = some (false,false,11)
  m1 : T 12 true = some (!j,true,12)
  n0 : T 13 false = some (!j,true,12)
  n1 : T 13 true = some (!j,true,13)
  o1 : T 14 true = some (false,true,9)

variable {T : Table} {u j w : Bool}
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

def tail (b a : ℕ) := O b (false :: O a [false])
def phase (u : Bool) (t z b a : ℕ) : C :=
  back 8 (pre t) (seg u z ((!u) :: tail b a))
def mid' (j : Bool) (t z : ℕ) : Bits := j :: Z z (true :: pre t)
def check' (b a z : ℕ) : C := (10,home (z+1),tail b a)
def level (u : Bool) (n d : ℕ) := phase u (n-d-2) 1 (d-1) 0

namespace Core
variable (h : Core T u j w)
include h
theorem scan (t z b a : ℕ) :
    P T (phase u (t+1) z b a) (5,mid' j t z,tail b a) (z+2) := by
  have h₁ := P.right h.i1 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u) :: tail b a))
  have h₂ := rightScan h.b0 (by decide) (by intro eq; exact absurd eq (by decide)) z (true :: pre t) ((!u) :: tail b a)
  exact ((h₁.join h₂).join (P.right h.b1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)

theorem backTo (t z b a : ℕ) :
    P T (11,seg (!j) b (mid' j t z),(!j)::O a [false]) (phase u t (z+1) b a)
      (b+z+3) := by
  have p := turn h.l1 (by decide) (by intro eq; exact absurd eq (by decide)) (seg (!j) b (mid' j t z)) (O a [false])
    (by cases b <;> simp [seg,mid'])
  have p := p.join (manyLeft h.g1 (by decide) (by intro eq; exact absurd eq (by decide)) b j (Z z (true :: pre t))
    (false :: O a [false]))
  have p := p.join (turn h.g0 (by decide) (by intro eq; exact absurd eq (by decide)) (Z z (true :: pre t)) (tail b a) (zl z _))
  have p := p.join (manyLeft h.h0 (by decide) (by intro eq; exact absurd eq (by decide)) z true (pre t) ((!u)::tail b a))
  exact (p.join (turn h.h1 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u)::tail b a)) (pl t))).pad
    (by omega)

theorem finishM (t z b : ℕ) :
    P T (12,seg (!j) (b+1) (mid' j t z),[false]) (phase u t (z+1) b 0)
      (b+z+4) := by
  have p := P.left h.m0 (by decide) (by decide) (!j) (seg (!j) b (mid' j t z)) []
  exact (p.join (h.backTo t z b 0)).pad (by omega)

theorem inc (t z b a : ℕ) :
    P T (phase u (t+1) z (b+1) a) (phase u t (z+1) b (a+1)) (2*z+2*b+7) := by
  have p := (h.scan t z (b+1) a).join
    (rightScan h.f1 (by decide) (by decide) (b+1) (mid' j t z) (false::O a [false]))
  have q := P.left h.f0 (by decide) (by decide) (!j) (seg (!j) b (mid' j t z)) (O a [false])
  exact ((p.join q).join (h.backTo t z b (a+1))).pad (by omega)

theorem wrap (t z a : ℕ) :
    P T (phase u (t+1) z 0 a) (phase u t (z+1) a 0) (2*z+2*a+9) := by
  have p := (h.scan t z 0 a).join
    (P.left h.f0 (by decide) (by decide) j (Z z (true::pre t)) (O a [false]))
  have p := p.join (P.right h.l0 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)
  have p := p.join (rightScan h.m1 (by decide) (by decide) (a+1) (mid' j t z) [false])
  exact (p.join (h.finishM t z a)).pad (by omega)

theorem test (z b a : ℕ) : P T (phase u 0 z b a) (check' b a z) (z+2) := by
  have p := P.right h.i0 (by decide) (by decide) [] (seg u z ((!u)::tail b a))
  have p := p.join (rightScan h.a0 (by decide) (by intro eq; exact absurd eq (by decide))
    z [false] ((!u)::tail b a))
  exact (p.join (P.right h.a1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)

theorem short (z a : ℕ) :
    P T (3,mid' j z 0,O (a+1) [false]) (phase u z 1 a 0) (2*a+5) := by
  have p := (P.right h.d1 (by decide) (by decide) (mid' j z 0) (O a [false])).join
    (rightScan h.m1 (by decide) (by decide) a ((!j)::mid' j z 0) [false])
  rw [push] at p
  exact (p.join (h.finishM z 0 a)).pad (by omega)

theorem long (z b a : ℕ) :
    P T (check' (b+2) a z) (phase u z 1 (a+b+1) 0) (2*(a+b)+8) := by
  have p := (P.right h.k1 (by decide) (by decide) (home (z+1)) (tail (b+1) a)).join
    (P.right h.c1 (by decide) (by decide) _ (tail b a))
  have p := p.join (rightScan h.n1 (by decide) (by decide) b
    ((!j)::mid' j z 0) (false :: O a [false]))
  have p := p.join (P.right h.n0 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.m1 (by decide) (by decide) a
    ((!j)::seg (!j) b ((!j)::mid' j z 0)) [false])
  rw [push, push, seg_add, show a+1+(b+1) = a+b+1+1 by omega] at p
  exact (p.join (h.finishM z 0 (a+b+1))).pad (by omega)

-- Counting moves a hole and keeps a witness to the number of wraps.
theorem count (d t z b a : ℕ) (hd : b+a+1 = d) :
    ∃ r s k, r+s+1 = d ∧ t+a = k*d+s ∧
      P T (phase u t z b a) (check' r s (z+t)) (t*(2*(z+t+d)+7)+(z+t+2)) := by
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

theorem checkDivisor {n d : ℕ} (hd : 0 < d) (h2 : 2 ≤ n-d) :
    ∃ b a, b+a+1 = d ∧ (d ∣ n ↔ d ∣ a+2) ∧
      P T (level u n d) (check' b a (n-d-1)) (n*(2*n+7)+(n+2)) := by
  obtain ⟨b,a,k,h₁,h₂,p⟩ := h.count d (n-d-2) 1 (d-1) 0 (by omega)
  rw [show 1+(n-d-2) = n-d-1 by omega] at p
  have bound := Nat.mul_le_mul (show n-d-2 ≤ n by omega)
    (show 2*(n-d-1+d)+7 ≤ 2*n+7 by omega)
  refine ⟨b,a,h₁,?_,p.pad (by omega)⟩
  have hm : d ∣ (k+1)*d := dvd_mul_left _ _
  rw [show n = (k+1)*d+(a+2) by rw [Nat.succ_mul]; omega, Nat.dvd_add_right hm]

end Core

def port (j w : Bool) (n : ℕ) : C :=
  if n = 1 then (4,[true,false],[false])
  else if n.Prime then (14,w::j::home (n-1),[])
  else (15,j::home (n-divMax n),false::O (divMax n-2) [false])

namespace Core
variable (h : Core T u j w)
include h

theorem whenDivides {n d b a : ℕ} (hn : 3 ≤ n) (hd : d = divMax n)
    (hs : b+a+1 = d) (hm : d ∣ a+2) :
    P T (check' b a (n-d-1)) (port j w n) 2 := by
  obtain ⟨_,hl,_,_,hp⟩ := factors hn
  have hh := Nat.le_of_dvd (by omega : 0 < a+2) hm
  have hz : n-d-1+1 = n-d := by omega
  simp only [check', port, ite_eq_right (by omega : n ≠ 1), hz]
  by_cases hpr : n.Prime
  · have hd1 := hp.mp hpr
    rw [ite_eq_left hpr,show b = 0 by omega,show a = 0 by omega,show d = 1 by omega]
    exact (P.right h.k0 (by decide) (by decide) (home (n-1)) [false]).join
      (P.right h.d0 (by decide) (by decide) _ [])
  · have ne := mt hp.mpr hpr
    have hb : b ≠ 0 := by
      intro he
      have ht : d ∣ d+1 := by rwa [show d+1 = a+2 by omega]
      have hd1 := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_refl d)).mp ht)
      omega
    rw [ite_eq_right hpr,show b=1 by omega,show divMax n - 2 = a by omega, ← hd]
    exact (P.right h.k1 (by decide) (by decide) (home (n-d)) (false::O a [false])).pad
      (by decide)

theorem whenMiss {n d b a : ℕ} (_hl : 2 ≤ n-d) (hs : b+a+1 = d) (hm : ¬ d ∣ a+2) :
    P T (check' b a (n-d-1)) (level u n (d-1)) (2*d+8) := by
  unfold level
  rw [show n-(d-1)-2=n-d-1 by omega]
  match b,a with
  | 0,0 => exact False.elim (hm (by rw [show d=1 by omega]; exact one_dvd _))
  | 0,a+1 =>
    rw [show d-1-1 = a by omega]
    have p := P.right h.k0 (by decide) (by decide) (home (n-d-1+1)) (O (a+1) [false])
    exact (p.join (h.short (n-d-1) a)).pad (by omega)
  | 1,a => exact False.elim (hm (by rw [show d=a+2 by omega]))
  | b+2,a =>
    rw [show d-1-1 = a+b+1 by omega]
    exact (h.long (n-d-1) b a).pad (by omega)

def budget (n : ℕ) := n*(2*n+7)+(n+2)+(2*n+8)

theorem descend {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (lo : divMax n ≤ d) (hi : d+2 ≤ n) :
    P T (level u n d) (port j w n) (d*budget n) := by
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

theorem route (n : ℕ) (hn : 1 ≤ n) :
    P T (first n) (port j w n) ((n+1)*budget n) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [port,ite_eq_left rfl]
    exact (P.right h.j1 (by decide) (by decide) [false] [false]).pad (by decide)
  | 2 =>
    rw [port,ite_eq_right (by decide : (2:ℕ) ≠ 1),ite_eq_left Nat.prime_two]
    have p := P.right h.j1 (by decide) (by decide) [false] [true,false]
    have p := p.join (P.right h.e1 (by decide) (by decide) _ _)
    exact (p.join (P.right h.d0 (by decide) (by decide) _ _)).pad (by decide)
  | n+3 =>
    have p := P.right h.j1 (by decide) (by decide) [false] (O (n+2) [false])
    have p := p.join (P.right h.e1 (by decide) (by decide) _ (O (n+1) [false]))
    have p := p.join (h.short 0 n)
    have hd := (factors (by omega : 3 ≤ n+3)).2.1
    have q := h.descend (n:=n+3) (by omega) (n+1) (by omega) (by omega)
    rw [level,show n+3-(n+1)-2=0 by omega,show n+1-1=n by omega] at q
    exact (p.join q).pad (by
      rw [show n+3+1=n+1+3 by omega, Nat.add_mul (n+1) 3]
      unfold budget
      omega)

theorem execute (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*budget n ∧
      run T (14,0,f) t = some (embed f (port j w n)) := by
  have p : run T (14,0,f) 1 = some (embed f (first n)) := by
    have e := goR h.o1 f [] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl, tapeStart f n hf hz] at e
    exact e
  have sz : size (first n) = n+2 := by simp only [size,first,lenO,List.length_cons,List.length_nil]; omega
  obtain ⟨k,hk,he,_⟩ := (h.route n hn).realize f sz
  exact ⟨1+k,by omega,by omega,(addRun p k).trans he⟩
end Core

def site (n : ℕ) : Q := if n = 1 then 4 else if n.Prime then 14 else 15
def tapeOut (n : ℕ) (j w : Bool) (f : Tape) : Tape := fun i =>
  if i = 0 then false else
  if n = 1 then f i else
  if n.Prime then
    if i = n then j else if i = (n : ℤ)+1 then w else f i
  else
    if i = (n:ℤ)-divMax n+1 then j else if i = (n:ℤ)-divMax n+2 then false else f i

lemma appendRun (k : ℕ) (l r : Bits) : O k l ++ r = O k (l ++ r) := by
  induction k <;> simp_all [O,seg]

theorem readout (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    embed f (port j w n) = (site n,(outH n : ℤ),tapeOut n j w f) := by
  by_cases h1 : n = 1
  · subst n
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    funext i
    change paint f 0 [false,true,false] i = _
    simp only [paint,tapeOut,ite_true]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm |
      rw [show i = (↑(1:ℕ):ℤ)+1 by omega, hz]
  by_cases hp : n.Prime
  · have hn' : n-1+1 = n := by omega
    simp only [port,site,outH,ite_eq_right h1,ite_eq_left hp, embed,home,
      List.length_cons,lenO,List.reverse_cons,
      List.append_nil,revO,hn']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp only [List.cons_append, List.nil_append, appendRun,tapeOut,ite_eq_right h1,ite_eq_left hp,paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm
  · have hn' : 3 ≤ n := by
      by_contra! ha
      exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
    have hrel := factors hn'
    have hbin : 2 ≤ divMax n := by
      have hh := mt hrel.2.2.2.2.mpr hp
      have := hrel.1
      omega
    have hhigh := hrel.2.1
    simp only [port,site,outH,ite_eq_right h1,ite_eq_right hp,embed,home,List.length_cons,
      lenO,List.reverse_cons,revO]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp only [List.cons_append, List.nil_append, appendRun,tapeOut,ite_eq_right h1,ite_eq_right hp,paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm |
      rw [show i = (n:ℤ)+1 by omega, hz]

abbrev Relative := Q × Tape
def localStep (T : Table) (x : Relative) : Option Relative :=
  (T x.1 (x.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s, fun i => if i+d=0 then b else x.2 (i+d))
def localRun (T : Table) (x : Relative) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option Relative) (some x)
    (fun _ z => z.bind (localStep T)) n
def focus (x : Config) : Relative := (x.1,fun i => x.2.2 (i+x.2.1))

theorem focusStep (T : Table) (x : Config) :
    (step T x).map focus = localStep T (focus x) := by
  rcases x with ⟨s,m,f⟩
  simp only [step,localStep,focus,zero_add,Option.map_map,Function.comp_def]
  cases e : T s (f m) with
  | none => rfl
  | some v =>
    rcases v with ⟨b,r,q⟩
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext i
    rw [show i+(m+(if r then 1 else -1))=i+(if r then 1 else -1)+m by omega]
    simp

theorem focusRun (T : Table) (x : Config) (k : ℕ) :
    (run T x k).map focus = localRun T (focus x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((run T x k).bind _).map focus = (localRun T (focus x) k).bind _
    rw [← ih]
    cases run T x k with
    | none => rfl
    | some y => exact focusStep T y

theorem Core.solveBlock (h : Core T u j w) (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*Core.budget n ∧
      localRun T (14,f) t =
        some (site n,fun i => tapeOut n j w f (i+outH n)) := by
  obtain ⟨t,ht,hb,he⟩ := h.execute n f hn hf hz
  rw [readout n f hn hf hz] at he
  have hs := focusRun T (14,0,f) t
  rw [he] at hs
  simp only [focus,add_zero,Option.map_some] at hs
  exact ⟨t,ht,hb,hs.symm⟩

def goes (T : Table) (x y : Relative) := ∃ t : ℕ, 0 < t ∧ localRun T x t = some y

lemma goes.trans {x y z : Relative} (a : goes T x y) (b : goes T y z) : goes T x z := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,_,et⟩ := b
  have e : ∀ k, localRun T x (s+k) = localRun T y k := by
    intro k
    induction k with
    | zero => exact es
    | succ k ih => exact congrArg (fun m => Option.bind m (localStep T)) ih
  exact ⟨s+t,by omega,(e t).trans et⟩

def pairTape (p q : ℕ) : Tape :=
  fun i => decide ((0 ≤ i ∧ i ≤ p) ∨ ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+q+2))
def pair (p q : ℕ) : Relative := (14,pairTape p q)
def halt (n : ℕ) : Relative :=
  (4,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))
def afterBlock (n : ℕ) (j w : Bool) (f : Tape) : Relative :=
  (site n,fun i => tapeOut n j w f (i+outH n))

theorem Core.left (h : Core T u j w) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    goes T (pair p q) (afterBlock p j w (pairTape p q)) := by
  obtain ⟨t,ht,_,e⟩ := h.solveBlock p (pairTape p q) hp
    (fun i hi hl => by simp [pairTape,hi,hl]) (by simp [pairTape])
  exact ⟨t,ht,e⟩

theorem Core.unit (h : Core T u j w) (q : ℕ) :
    goes T (pair 1 q) (halt (q+1)) := by
  have hj : afterBlock 1 j w (pairTape 1 q) = halt (q+1) := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [halt,afterBlock,outH,tapeOut,pairTape]
    omega
  rw [← hj]
  exact h.left le_rfl q

theorem Core.stop (h : Core T u j w) (m : ℕ) : localStep T (halt m) = none := by
  simp [localStep,halt,h.e0]

def secondTape (p q : ℕ) (j w : Bool) : Tape :=
  (afterBlock p j w (pairTape p q)).2

theorem Core.two (h : Core T u j w) {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    goes T (pair p q) (afterBlock q j w (secondTape p q j w)) := by
  have p2 := hp.two_le
  have he : afterBlock p j w (pairTape p q) = (14,secondTape p q j w) := by
    simp only [secondTape,afterBlock,site,ite_eq_right hp.ne_one,ite_eq_left hp]
  have l := h.left (by omega : 1 ≤ p) q
  rw [he] at l
  have front : ∀ i : ℤ, 0 ≤ i → i ≤ q → secondTape p q j w i = true := by
    intro i hi hu
    simp [secondTape,afterBlock,outH,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  have empty : secondTape p q j w (q+1) = false := by
    simp [secondTape,afterBlock,outH,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  obtain ⟨t,ht,_,e⟩ := h.solveBlock q (secondTape p q j w) (by omega) front empty
  exact l.trans ⟨t,ht,e⟩

/-- Nine instructions remain open. They may call any previously specified transition. -/
def install (u j w : Bool) (base : Table) : Table := fun s b =>
  match s.val with
  | 0 => if b = u then some (true,true,0) else some (true,true,10)
  | 1 => if b = u then some (false,true,1) else some (j,true,5)
  | 3 => if b then some (!j,true,12) else some (w,true,14)
  | 4 => if b then some (j,true,3) else none
  | 5 => if b then some (!j,true,5) else some (true,false,11)
  | 6 => if b = j then some (!u,false,7) else some (true,false,6)
  | 7 => if b then some (u,false,8) else some (u,false,7)
  | 8 => if b then some (true,true,1) else some (false,true,0)
  | 9 => if b then some (true,true,4) else base s b
  | 10 => if b then some (j,true,15) else some (j,true,3)
  | 11 => if b = j then some (j,true,12) else some (false,false,6)
  | 12 => if b then some (!j,true,12) else some (false,false,11)
  | 13 => if b then some (!j,true,13) else some (!j,true,12)
  | 14 => if b then some (false,true,9) else base s b
  | 15 => if b then some (!j,true,13) else base s b
  | _ => base s b

theorem installed (base : Table) (u j w : Bool) : Core (install u j w base) u j w := by
  constructor <;> first | rfl | cases u <;> cases j <;> rfl

structure Finishes (T : Table) (j w : Bool) (start : Q) : Prop where
  init : goes T (start,fun _ => false) (pair 2 2)
  left : ∀ p q, 2 ≤ p → 2 ≤ q → ¬p.Prime →
    goes T (afterBlock p j w (pairTape p q)) (pair (p-1) (q+1))
  right : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → ¬q.Prime →
    goes T (afterBlock q j w (secondTape p q j w)) (pair (p-1) (q+1))
  both : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → q.Prime →
    goes T (afterBlock q j w (secondTape p q j w)) (pair (p+q) 2)

theorem assemble {start : Q} (c : Core T u j w) (r : Finishes T j w start) :
    goes T (start,fun _ => false) (pair 2 2) ∧
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → goes T (pair p q) (pair (p+q) 2)) ∧
      (¬(p.Prime ∧ q.Prime) → goes T (pair p q) (pair (p-1) (q+1)))) ∧
    (∀ q, 2 ≤ q → goes T (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep T (halt n) = none) := by
  refine ⟨r.init,?_,fun q _ => c.unit q,c.stop⟩
  intro p q hp hq
  constructor
  · rintro ⟨u₁,u₂⟩
    exact (c.two u₁ hq).trans (r.both p q hp hq u₁ u₂)
  · intro hn
    by_cases h : p.Prime
    · exact (c.two h hq).trans (r.right p q hp hq h (fun k => hn ⟨h,k⟩))
    · exact (c.left (by omega : 1 ≤ p) q).trans (r.left p q hp hq h)
end SingleHole

namespace SingleHole
open ShiftTrial
def atH (s : Q) (z : ℤ) (f : Tape) : Relative := (s, fun i => f (i+z))
def ink (f : Tape) (z : ℤ) (b : Bool) : Tape := fun i => if i=z then b else f i
def moves (T : Table) (x y : Relative) := x = y ∨ goes T x y
variable {T : Table} {x y z : Relative} {s t : Q} {a b r : Bool} {i k : ℤ} {f g : Tape}
theorem goes.more (p : goes T x y) (q : moves T y z) : goes T x z := by
  rcases q with rfl|q
  exact p
  exact p.trans q
theorem write (hs : T s a = some (b,r,t)) (hi : f i = a)
    (hg : ink f i b = g) :
    goes T (atH s i f) (atH t (i + (if r then 1 else -1)) g) := by
  subst g
  refine ⟨1,by decide,?_⟩
  change localStep _ _ = _
  simp only [localStep,atH,zero_add,hi,hs,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  funext d
  simp only [ink]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem read (hs : T s a = some (a,r,t)) (hi : f i = a) :
    goes T (atH s i f) (atH t (i + (if r then 1 else -1)) f) := by
  apply write hs hi
  funext d
  by_cases hd : d = i <;> simp [ink,hd,hi]
theorem sweepR {i : ℤ} (hs : T s a = some (a,true,s)) (h : i ≤ k)
    (ha : ∀ d, i ≤ d → d < k → f d = a) :
    moves T (atH s i f) (atH s k f) := by
  by_cases e : i = k
  · exact .inl (by rw [e])
  have he := sweepR (i:=i+1) hs (by omega : i+1 ≤ k) (fun d hd => ha d (by omega))
  exact .inr ((read hs (ha i le_rfl (by omega))).more he)
termination_by (k-i).toNat
decreasing_by omega
theorem sweepL {i : ℤ} (hs : T s a = some (a,false,s)) (h : k ≤ i)
    (ha : ∀ d, d ≤ i → k < d → f d = a) :
    moves T (atH s i f) (atH s k f) := by
  by_cases e : i = k
  · exact .inl (by rw [e])
  have he := sweepL (i:=i+ -1) hs (by omega : k ≤ i+ -1) (fun d hd => ha d (by omega))
  exact .inr ((read hs (ha i le_rfl (by omega))).more he)
termination_by (i-k).toNat
decreasing_by omega


def zone (a b : ℤ) : Tape :=
  fun i => decide (1 ≤ i ∧ i ≤ a ∨ a+2 ≤ i ∧ i ≤ b)

structure Return (T : Table) : Prop where
  c0 : T 15 false = some (true,true,2)
  p1 : T 2 true = some (true,true,2)
  p0 : T 2 false = some (true,true,16)
  q1 : T 16 true = some (false,true,2)
  q0 : T 16 false = some (false,false,17)
  r1 : T 17 true = some (true,false,17)
  r0 : T 17 false = some (false,false,14)
  j0 : T 9 false = some (true,false,16)
  o0 : T 14 false = some (false,true,14)
  o1 : T 14 true = some (false,true,9)

namespace Return
variable (h : Return T)
include h

theorem exit (a b : ℤ) (ha : 1 ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 2 (b+1) (zone (a+1) b)) (atH 14 1 (zone a (b+1))) := by
  have p := write h.p0 (by simp [zone]; omega : zone (a+1) b (b+1) = false)
    (g:=zone (a+1) (b+1)) (by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [zone,ink]; omega)
  have p := p.trans (read h.q0 (by simp [zone]; omega))
  simp only [Bool.false_eq_true, ite_false, ite_true] at p
  have p := p.more (sweepL h.r1 (k:=a+2) (by omega)
    (fun d hl hr => by simp [zone]; omega))
  have p := p.trans (read h.r0 (by simp [zone]))
  simp only [Bool.false_eq_true, ite_false] at p
  have p := p.trans (write h.o1 (by simp [zone]; omega) (g:=ink (zone (a+1) (b+1)) (a+1) false)
    (by congr 1; omega))
  simp only [ite_true] at p
  have p := p.trans (write h.j0 (by simp [ink,zone]) (g:=zone a (b+1))
    (by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [ink,zone]
      split_ifs <;> simp <;> omega))
  have p := p.trans (read h.q0 (by simp [zone]))
  simp only [Bool.false_eq_true, ite_false] at p
  have p := p.more (sweepL h.r1 (k:=0) (by omega)
    (fun d hl hr => by simp [zone]; omega))
  have p := p.trans (read h.r0 (by simp [zone]; omega))
  simp only [Bool.false_eq_true, ite_false] at p
  exact p.more (sweepR h.o0 (by omega) (by intro d hl hr; simp [zone]; omega))


theorem fillHole (i : ℤ) (hf : f i = true) :
    goes T (atH 15 i (ink f i false)) (atH 2 (i+1) f) := by
  apply write h.c0 (by simp [ink])
  funext d
  by_cases hd : d = i <;> simp [ink,hd,hf]

theorem rhs (a b i : ℤ) (ha : 1 ≤ a) (hi : a+3 ≤ i) (hb : i ≤ b) :
    goes T (atH 15 i (ink (zone (a+1) b) i false)) (atH 14 1 (zone a (b+1))) := by
  have p := h.fillHole i (by simp [zone]; omega : zone (a+1) b i = true)
  have p := p.more (sweepR h.p1 (k:=b+1) (by omega) (fun d hl hr => by simp [zone]; omega))
  exact p.trans (h.exit a b ha (by omega))

theorem lhs (a b i : ℤ) (ha : 1 ≤ a) (hi : 1 ≤ i) (hl : i ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 15 i (ink (zone a b) i false)) (atH 14 1 (zone a (b+1))) := by
  have p := h.fillHole i (by simp [zone]; omega : zone a b i = true)
  have p := p.more (sweepR h.p1 (k:=a+1) (by omega) (fun d hl hr => by simp [zone]; omega))
  have p := p.trans (write h.p0 (by simp [zone]) (g:=ink (zone a b) (a+1) true) rfl)
  have p := p.trans (write h.q1 (by simp [ink,zone]; omega) (g:=zone (a+1) b)
    (by
      funext d
      apply Bool.eq_iff_iff.mpr
      simp only [ink,zone,ite_true]
      split_ifs <;> simp <;> omega))
  simp only [ite_true] at p
  have p := p.more (sweepR h.p1 (k:=b+1) (by omega) (fun d h₁ h₂ => by simp [zone]; omega))
  exact p.trans (h.exit a b ha hb)
end Return

lemma target {p q : ℕ} (hp : 2 ≤ p) :
    atH 14 1 (zone p ((p:ℤ)+q+2+1)) = pair (p-1) (q+1) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [atH,zone,pair,pairTape,decide_eq_true_eq]
  omega

lemma limits {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    2 ≤ divMax n ∧ divMax n+2 ≤ n := by
  have h3 : 3 ≤ n := by
    by_contra! hi
    exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
  obtain ⟨h1,h2,_,_,he⟩ := factors h3
  have := mt he.mpr hp
  omega


lemma leftPort {p q : ℕ} (hp : 2 ≤ p) (hn : ¬p.Prime) :
    afterBlock p true true (pairTape p q) =
    atH 15 (outH p) (ink (zone p ((p:ℤ)+q+2)) (outH p) false) := by
  obtain ⟨h₂,hh⟩ := limits hp hn
  have h1 : p ≠ 1 := by omega
  simp only [afterBlock,atH,site,ite_eq_right hn,ite_eq_right h1,Prod.mk.injEq,true_and]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [tapeOut,ite_eq_right hn,ite_eq_right h1,pairTape,ink,zone,outH]
  split_ifs <;> simp <;> omega

lemma rightPort {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hn : ¬q.Prime) :
    afterBlock q true true (secondTape p q true true) =
    atH 15 ((p:ℤ)+2+outH q) (ink (zone ((p:ℤ)+1) ((p:ℤ)+q+2)) ((p:ℤ)+2+outH q) false) := by
  obtain ⟨h₂,hh⟩ := limits hq hn
  have p2 := hp.two_le
  have h1 : q ≠ 1 := by omega
  simp only [afterBlock,atH,site,ite_eq_right hn,ite_eq_right h1,Prod.mk.injEq,true_and]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [secondTape,afterBlock,tapeOut,ite_eq_right hn,ite_eq_right h1,
    ite_eq_left hp,ite_eq_right hp.ne_one,pairTape,ink,zone,outH]
  split_ifs <;> simp <;> omega


theorem noJointPrime {u : Bool} (c : Core T u true true) (r : Return T)
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : ¬(p.Prime ∧ q.Prime)) :
    goes T (pair p q) (pair (p-1) (q+1)) := by
  rw [← target hp]
  by_cases h : p.Prime
  · have h' : ¬q.Prime := fun v => hn ⟨h,v⟩
    have m := c.two h hq
    rw [rightPort h hq h'] at m
    obtain ⟨hh,hd⟩ := limits hq h'
    have he : outH q = q-divMax q+2 := by simp [outH,h',show q ≠ 1 by omega]
    exact m.trans (r.rhs _ _ _ (by omega) (by omega) (by omega))
  · have m := c.left (by omega : 1 ≤ p) q
    rw [leftPort hp h] at m
    obtain ⟨hh,hd⟩ := limits hp h
    have he : outH p = p-divMax p+2 := by simp [outH,h,show p ≠ 1 by omega]
    exact m.trans (r.lhs _ _ _ (by omega) (by omega) (by omega) (by omega))

/-- The return pattern is adapted from skayla2007's S5.
    Neither the double-prime reset nor a blank start is supplied by this table. -/
def control : Table := fun s b => match s.val with
  | 2 => some (true,true, if b then 2 else 16)
  | 9 => some (true,false,16)
  | 14 => some (false,true,14)
  | 15 => some (true,true,2)
  | 16 => if b then some (false,true,2) else some (false,false,17)
  | 17 => some (b,false,if b then 17 else 14)
  | _ => none
def trial18 (u : Bool) := install u true true control
lemma works (u : Bool) : Return (trial18 u) := by
  constructor <;> rfl
theorem partial18 (u : Bool) :
    (∀ p q, 2 ≤ p → 2 ≤ q → ¬(p.Prime ∧ q.Prime) →
      goes (trial18 u) (pair p q) (pair (p-1) (q+1))) ∧
    (∀ q, goes (trial18 u) (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep (trial18 u) (halt n) = none) := by
  have c : Core (trial18 u) u true true := installed _ _ _ _
  exact ⟨fun _ _ => noJointPrime c (works u), c.unit, c.stop⟩
end SingleHole

namespace TwoWitnesses
abbrev Config := fun k : ℕ => Fin k × (ℤ → Bool)
abbrev Move := fun k : ℕ => Bool × Bool × Fin k
abbrev Row := fun k : ℕ => Option (Move k) × Option (Move k)
abbrev Machine := fun k : ℕ => Fin k → Row k
def step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
def run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
def blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
def pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
def output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
def reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d


open TwinTrial (Relative localStep localRun goes)
abbrev ST := ShiftTrial.Table
abbrev State := ShiftTrial.Q
def flipQ (s : Bool) (i : State) : State :=
  if i = 14 then 0 else if i = 0 then 14 else
  if s && i == 4 then 10 else if s && i == 10 then 4 else i

theorem twice : ∀ s i, flipQ s (flipQ s i) = i := by decide

def convert (s : Bool) (x : Relative) : Config 18 := (flipQ s x.1,x.2)
def table (s : Bool) (T : ST) : Machine 18 := fun i =>
  let t := fun b => (T (flipQ s i) b).map (fun (w,r,k) => (w,r,flipQ s k))
  (t false,t true)
theorem one (s : Bool) (T : ST) (x : Relative) :
    step (table s T) (convert s x) = (localStep T x).map (convert s) := by
  simp only [step,table,convert,twice,localStep]
  cases hb : x.2 0 <;> simp [Option.map_map,Function.comp_def,convert]
theorem many (s : Bool) (T : ST) (x : Relative) (k : ℕ) :
    run (table s T) (convert s x) k = (localRun T x k).map (convert s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (run _ _ k).bind _ = ((localRun _ _ k).bind _).map _
    rw [ih]
    cases localRun T x k with
    | none => rfl
    | some y => exact one s T y

theorem applyRun (s : Bool) {T : ST} {x y : Relative} (h : goes T x y) :
    reaches (table s T) (convert s x) (convert s y) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,by rw [many,he]; rfl⟩


def A : Machine 18 := table false (TwinTrial.vtable false false none)
def B : Machine 18 := table true (SingleHole.trial18 false)

def Ending (M : Machine 18) : Prop :=
  (∀ q : ℕ, 2 ≤ q → reaches M (pair 0 1 q) (output 10 (q+1))) ∧
  ∀ n : ℕ, step M (output 10 n) = none

def Starts (M : Machine 18) : Prop :=
  reaches M (blank 0) (pair 0 2 2)

def PrimeUpdate (M : Machine 18) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → p.Prime ∧ q.Prime →
    reaches M (pair 0 p q) (pair 0 (p+q) 2)

def OtherUpdate (M : Machine 18) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ (p.Prime ∧ q.Prime) →
    reaches M (pair 0 p q) (pair 0 (p-1) (q+1))

theorem first : Starts A ∧ PrimeUpdate A ∧ Ending A := by
  obtain ⟨boot,prime,unit,stop⟩ := TwinTrial.vFamily false false none
  refine ⟨applyRun false boot,fun p q _ _ h => applyRun false (prime p q h.1 h.2),
    fun q _ => applyRun false (unit q),?_⟩
  intro n
  have h := one false (TwinTrial.vtable false false none) (TwinTrial.halt n)
  rw [stop] at h
  exact h

theorem second : OtherUpdate B ∧ Ending B := by
  obtain ⟨upd,unit,stop⟩ := SingleHole.partial18 false
  refine ⟨?_,?_,?_⟩
  · intro p q hp hq h
    exact applyRun true (T := SingleHole.trial18 false)
      (x := SingleHole.pair p q) (y := SingleHole.pair (p-1) (q+1)) (upd p q hp hq h)
  · intro q _
    exact applyRun true (T := SingleHole.trial18 false)
      (x := SingleHole.pair 1 q) (y := SingleHole.halt (q+1)) (unit q)
  · intro n
    have h := one true (SingleHole.trial18 false) (SingleHole.halt n)
    have hh : localStep (SingleHole.trial18 false) (SingleHole.halt n) = none := stop n
    rw [hh] at h
    exact h

theorem noStartB : ¬ Starts B := by
  have fixed : ∀ t : ℕ, run B (blank 0) t = some (blank 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (run B (blank 0) t).bind (step B) = _
      rw [ih]
      change some ((0 : Fin 18), fun i : ℤ => if i + 1 = 0 then false else false) = _
      simp [blank]
  rintro ⟨t,_,ht⟩
  rw [fixed] at ht
  have h := congrArg (fun x : Config 18 => x.2 0) (Option.some.inj ht)
  simp [blank,pair] at h

theorem advance {M : Machine 18} {a b : Config 18} {i : ℕ}
    (h : run M a i = some b) (j : ℕ) : run M a (i+j) = run M b j := by
  induction j with
  | zero => exact h
  | succ _ ih => exact congrArg (fun x => Option.bind x (step M)) ih

theorem chain {M : Machine 18} {a b c : Config 18}
    (h : reaches M a b) (g : reaches M b c) : reaches M a c := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,_,ej⟩ := g
  exact ⟨i+j,by omega,(advance ei j).trans ej⟩

theorem terminal {M : Machine 18} {a b c : Config 18} {i j : ℕ}
    (h : run M a i = some b) (g : run M a j = some c)
    (hb : step M b = none) : j ≤ i := by
  by_contra! hl
  have aux : ∀ t : ℕ, run M a (i+(t+1)) = none := by
    intro t
    induction t with
    | zero =>
      change (run M a i).bind (step M) = none
      rw [h]
      exact hb
    | succ t ih =>
      change (run M a (i+(t+1))).bind (step M) = none
      rw [ih]
      rfl
  rw [show j = i+(j-i-1+1) by omega,aux] at g
  contradiction

/-- For every choice of counter polarities, leaving the composite port undefined
    forces different terminal tapes on (4,2) and (6,2). The expected update
    through (3,3) would put both terminal tapes on a single deterministic run. -/
theorem obstruction (u v : Bool) :
    ¬ reaches (table false (TwinTrial.vtable u v none)) (pair 0 4 2) (pair 0 3 3) := by
  let T := TwinTrial.vtable u v none
  let M := table false T
  let exitAt := fun p => convert false (TwinTrial.afterBlock p false (TwinTrial.pairTape p 2))
  have h : TwinTrial.Core T u false v := TwinTrial.installed _ _ _ _
  have d4 : reaches M (pair 0 4 2) (exitAt 4) := applyRun false (h.left (by decide : 1 ≤ 4) 2)
  have d6 : reaches M (pair 0 6 2) (exitAt 6) := applyRun false (h.left (by decide : 1 ≤ 6) 2)
  have d3 : reaches M (pair 0 3 3) (pair 0 6 2) :=
    applyRun false ((TwinTrial.vFamily u v none).2.1 3 3 (by decide) (by decide))
  have s4 : step M (exitAt 4) = none := by rfl
  have s6 : step M (exitAt 6) = none := by rfl
  intro step43
  obtain ⟨i,_,hi⟩ := d4
  obtain ⟨j,_,hj⟩ := chain step43 (chain d3 d6)
  have eq := Nat.le_antisymm (terminal hj hi s6) (terminal hi hj s4)
  subst j
  have e := congrArg (fun x : Config 18 => x.2 1) (Option.some.inj (hi.symm.trans hj))
  change false = true at e
  contradiction

theorem noOtherA : ¬ OtherUpdate A := by
  intro h
  exact obstruction false false (h 4 2 (by decide) (by decide) (by decide))

theorem separate :
    ∃ M N : Machine 18, M ≠ N ∧ (0 : Fin 18) ≠ 10 ∧ Starts M ∧
      PrimeUpdate M ∧ Ending M ∧ OtherUpdate N ∧ Ending N ∧ ¬ OtherUpdate M ∧ ¬ Starts N := by
  refine ⟨A,B,?_,by decide,first.1,first.2.1,first.2.2,second.1,second.2,noOtherA,noStartB⟩
  intro h
  exact noStartB (h ▸ first.1)

#print axioms first
#print axioms second
#print axioms noStartB
#print axioms obstruction
#print axioms noOtherA
#print axioms separate
end TwoWitnesses
