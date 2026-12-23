import Conjectures.Goldbach.TmShiftedTrialCore

/- Ascending trial division. The finite tape and path interface is due to Alkaid910.
   A residue is a run of zeros, whose length is the residue itself.
   The same instruction in state 9 handles the beginning of the input and the
   end of every unsuccessful trial. State 15 reads a blank only for n = 1. -/
namespace AscRuns
open ShiftTrial
structure Core (T : Table) (w : Bool) : Prop where
  a0 : T 0 false = some (true,false,0)
  a1 : T 0 true = some (true,false,10)
  b0 : T 1 false = some (true,true,1)
  b1 : T 1 true = some (true,true,7)
  c0 : T 15 false = none
  c1 : T 15 true = some (false,true,3)
  d0 : T 3 false = some (w,true,14)
  d1 : T 3 true = some (true,true,8)
  e0 : T 4 false = some (false,false,4)
  e1 : T 4 true = some (true,true,9)
  f0 : T 5 false = some (false,false,5)
  f1 : T 5 true = some (false,false,12)
  g0 : T 6 false = some (false,true,6)
  g1 : T 6 true = some (true,true,7)
  h0 : T 7 false = some (false,true,7)
  h1 : T 7 true = some (false,true,8)
  i0 : T 8 false = some (false,false,0)
  i1 : T 8 true = some (true,false,11)
  j0 : T 9 false = some (true,true,9)
  j1 : T 9 true = some (true,true,15)
  k0 : T 10 false = some (true,false,4)
  l0 : T 11 false = some (false,false,11)
  l1 : T 11 true = some (true,false,5)
  m0 : T 12 false = some (false,true,1)
  m1 : T 12 true = some (true,true,6)
  o1 : T 14 true = some (false,true,9)

variable {T : Table} {w : Bool}

/-- The divisor is a+r+1. The head sees the first of t unprocessed ones,
    or the final blank. -/
def track (a r : ℕ) := Z r (pre (a+1))
def phase (a r z t : ℕ) : C :=
  (8,Z z (true :: track a r),O t [false])
def inspectR (a r z : ℕ) := back 10 (track a r) (O (z+1) [false])
def resume (d z : ℕ) : C := (15,pre d,O (z+1) [false])
def level (d t : ℕ) := phase (d-2) 1 0 t

namespace Core
variable (h : Core T w)
include h

theorem out (a r z t : ℕ) :
    P T (phase a r z (t+1))
      (back 12 (pre a) (Z (r+1) (true :: Z z (O (t+1) [false]))))
      (z+r+3) := by
  have p := turn h.i1 (by decide) (by decide) (Z z (true::track a r))
    (O t [false]) (zl _ _)
  have p := p.join (leftScan h.l0 (by decide) z (track a r) (O (t+1) [false]) true)
  have p := p.join (turn h.l1 (by decide) (by decide) (track a r)
    (Z z (O (t+1) [false])) (zl r _))
  have p := p.join (leftScan h.f0 (by decide) r (pre a)
    (true :: Z z (O (t+1) [false])) true)
  have p := p.join (turn h.f1 (by decide) (by decide) (pre a)
    (Z r (true :: Z z (O (t+1) [false]))) (pl _))
  exact p.pad (by omega)

theorem finishH (a r z t : ℕ) :
    P T (7,true :: track a r,Z z (O (t+1) [false]))
      (phase a r (z+1) t) (z+1) := by
  have p := rightScan h.h0 (by decide) (by decide) z (true::track a r) (O (t+1) [false])
  exact p.join (P.right h.h1 (by decide) (by decide) _ _)

theorem advance (a r z t : ℕ) :
    P T (phase (a+1) r z (t+1)) (phase a (r+1) (z+1) t)
      (2*(z+r)+7) := by
  have p := (h.out (a+1) r z t).join (P.right h.m1 (by decide) (by decide)
    (pre a) (Z (r+1) (true :: Z z (O (t+1) [false]))))
  have p := p.join (rightScan h.g0 (by decide) (by decide) (r+1) (pre (a+1))
    (true :: Z z (O (t+1) [false])))
  have p := p.join (P.right h.g1 (by decide) (by decide) _ _)
  exact (p.join (h.finishH a (r+1) z t)).pad (by omega)

theorem rollover (r z t : ℕ) :
    P T (phase 0 r z (t+1)) (phase r 0 (z+1) t)
      (2*(z+r)+7) := by
  have p := (h.out 0 r z t).join (P.right h.m0 (by decide) (by decide)
    [] (Z (r+1) (true :: Z z (O (t+1) [false]))))
  have p := p.join (rightScan h.b0 (by decide) (by decide) (r+1) [false]
    (true :: Z z (O (t+1) [false])))
  have p := p.join (P.right h.b1 (by decide) (by decide) _ _)
  exact (p.join (h.finishH r 0 z t)).pad (by omega)

theorem endScan (k : ℕ) (l r : Bits) :
    P T (back 0 (Z k (true :: l)) r) (0,l,true :: O k r) k := by
  induction k generalizing r with
  | zero => exact P.refl _
  | succ k ih =>
    have p := turn h.a0 (by decide) (by decide) (Z k (true :: l)) r (zl _ _)
    have p := p.join (ih (true::r))
    unfold O at p
    rw [push, Nat.add_comm 1 k] at p
    exact p

theorem inspect (a r z : ℕ) :
    P T (phase a r z 0) (inspectR a r z) (z+2) := by
  have p := turn h.i0 (by decide) (by decide) (Z z (true :: track a r)) [] (zl _ _)
  have p := p.join (h.endScan z (track a r) [false])
  exact (p.join (turn h.a1 (by decide) (by decide) (track a r) (O z [false])
    (zl _ _))).pad (by omega)

theorem miss (a r z : ℕ) :
    P T (inspectR a (r+1) z) (resume (a+r+2) z) (2*r+3) := by
  have p := turn h.k0 (by decide) (by decide) (track a r) (O (z+1) [false]) (zl r _)
  have p := p.join (leftScan h.e0 (by decide) r (pre a) (O (z+2) [false]) true)
  have p := p.join (P.right h.e1 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.j0 (by decide) (by decide) r (pre (a+1)) (O (z+2) [false]))
  have p := p.join (P.right h.j1 (by decide) (by decide) (O r (pre (a+1))) (O (z+1) [false]))
  unfold pre O at p
  rw [seg_add,show r+(a+1)=a+r+1 by omega] at p
  exact p.pad (by omega)


theorem count {d : ℕ} (a r z t : ℕ) (hs : a+r+1=d) :
    ∃ i j k u, i+j+1=d ∧ r+t=k*d+j ∧
      P T (phase a r z t) (inspectR i j (z+t)) u := by
  induction t generalizing a r z with
  | zero => exact ⟨a,r,0,z+2,hs,by simp,h.inspect a r z⟩
  | succ t ih =>
    cases a with
    | zero =>
      obtain ⟨i,j,k,u,hd,he,hp⟩ := ih r 0 (z+1) (by omega)
      rw [show z+1+t=z+(t+1) by omega] at hp
      refine ⟨i,j,k+1,_,hd,?_,(h.rollover r z t).join hp⟩
      rw [Nat.succ_mul]
      omega
    | succ a =>
      obtain ⟨i,j,k,u,hd,he,hp⟩ := ih a (r+1) (z+1) (by omega)
      rw [show z+1+t=z+(t+1) by omega] at hp
      exact ⟨i,j,k,_,hd,by omega,(h.advance a r z t).join hp⟩

theorem proceed (d t : ℕ) (hd : 1 ≤ d) :
    P T (resume d (t+1)) (level (d+1) t) 2 := by
  have p := (P.right h.c1 (by decide) (by decide) (pre d) (O (t+1) [false])).join
    (P.right h.d1 (by decide) (by decide) _ _)
  unfold level phase track
  rw [show d+1-2+1=d by omega]
  exact p

def yes (w : Bool) (n : ℕ) : C := (14,w :: false :: pre (n-1),[])
def no (n d : ℕ) : C := back 10 (pre d) (O (n-d) [false])
def dest (w : Bool) (n : ℕ) := if n.Prime then yes w n else no n n.minFac

theorem emit (d : ℕ) : P T (resume d 0) (yes w (d+1)) 2 := by
  exact (P.right h.c1 (by decide) (by decide) (pre d) [false]).join
    (P.right h.d0 (by decide) (by decide) _ _)

theorem ascend (n d t : ℕ) (hn : n=d+t+1) (hd : 1 ≤ d) (hm : d<n.minFac) :
    ∃ u, P T (resume d t) (dest w n) u := by
  induction t generalizing d with
  | zero =>
    have he := Nat.minFac_le (n:=n) (by omega)
    have hp : n.Prime := Nat.prime_def_minFac.mpr ⟨by omega,by omega⟩
    rw [dest,ite_eq_left hp,show n=d+1 by omega]
    exact ⟨_,h.emit d⟩
  | succ t ih =>
    obtain ⟨i,j,k,u,hs,he,hp⟩ := h.count (d:=d+1) (d+1-2) 1 0 t (by omega)
    rw [Nat.zero_add] at hp
    have p := (h.proceed d t hd).join hp
    have eqn : n = (k+1)*(d+1)+j := by rw [Nat.succ_mul]; omega
    cases j with
    | zero =>
      have dv : d+1 ∣ n := ⟨k+1,by rw [Nat.mul_comm]; omega⟩
      have hg := Nat.minFac_le_of_dvd (show 2 ≤ d+1 by omega) dv
      have q : ¬n.Prime := fun hn' => by
        have := (Nat.prime_def_minFac.mp hn').2
        omega
      rw [dest,ite_eq_right q,show n.minFac=d+1 by omega,no,show n-(d+1)=t+1 by omega]
      rw [show i=d by omega] at p
      exact ⟨_,p⟩
    | succ j =>
      have lt : d+1 < n.minFac := by
        by_contra bad
        have dv : d+1 ∣ n := by rw [show d+1=n.minFac by omega]; exact Nat.minFac_dvd _
        rw [eqn] at dv
        have dd : d+1 ∣ j+1 := (Nat.dvd_add_iff_right (dvd_mul_left (d+1) (k+1))).mpr dv
        have := Nat.le_of_dvd (Nat.succ_pos _) dd
        omega
      have path := p.join (h.miss i j t)
      rw [show i+j+2=d+1 by omega] at path
      obtain ⟨_,v⟩ := ih (d+1) (by omega) (by omega) lt
      exact ⟨_,path.join v⟩

theorem route (n : ℕ) (hn : 2 ≤ n) :
    ∃ u, P T (first n) (dest w n) u := by
  have p := P.right h.j1 (by decide) (by decide) [false] (O (n-1) [false])
  obtain ⟨_,q⟩ := h.ascend n 1 (n-2) (by omega) (by omega)
    (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  rw [show n-1=n-2+1 by omega] at p
  rw [show first n = (9,[false],O (n-2+1+1) [false]) by unfold first; congr 3; omega]
  exact ⟨_,p.join q⟩

theorem unit : P T (first 1) (15,[true,false],[false]) 1 := by
  exact P.right h.j1 (by decide) (by decide) _ _
end Core


def port (w : Bool) (n : ℕ) : C :=
  if n=1 then (15,[true,false],[false]) else Core.dest w n

def state (n : ℕ) : Q := if n=1 then 15 else if n.Prime then 14 else 10
def head (n : ℕ) := if n=1 then 2 else if n.Prime then n+2 else n.minFac
def tape (w : Bool) (n : ℕ) (f : Tape) : Tape := fun i =>
  if i=0 then false else if n.Prime ∧ i=n then false
  else if n.Prime ∧ i=(n:ℤ)+1 then w else f i

theorem bits (w : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (port w n).2.1.reverse ++ (port w n).2.2 =
      if n.Prime then false :: O (n-1) [false,w] else false :: O n [false] := by
  by_cases h : n=1
  · subst n
    simp only [Nat.not_prime_one,ite_false]
    rfl
  unfold port Core.dest
  rw [ite_eq_right h]
  by_cases p : n.Prime
  · rw [ite_eq_left p,ite_eq_left p]
    change (w :: false :: O (n-1) [false]).reverse ++ [] = _
    rw [List.reverse_cons,List.reverse_cons,List.append_nil,List.append_assoc]
    exact revO (n-1) [false,w]
  · rw [ite_eq_right p,ite_eq_right p]
    have hd := Nat.minFac_pos n
    have hl := Nat.minFac_le hn
    generalize n.minFac = d at hd hl ⊢
    cases d with
    | zero => omega
    | succ d =>
      change (O d [false]).reverse ++ (true :: O (n-(d+1)) [false]) = _
      rw [revO]
      change false :: O d (O (n-(d+1)+1) [false]) = _
      unfold O
      rw [seg_add,show d+(n-(d+1)+1)=n by omega]

theorem headPos (w : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (port w n).2.1.length = head n := by
  by_cases h : n=1
  · subst n; rfl
  unfold port Core.dest head
  rw [ite_eq_right h,ite_eq_right h]
  split_ifs
  · change (w :: false :: O (n-1) [false]).length = _
    simp only [List.length_cons,lenO]; omega
  · have hd := Nat.minFac_pos n
    generalize n.minFac = d at hd ⊢
    cases d with
    | zero => omega
    | succ d => exact lenO d


theorem readout (w : Bool) (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f ((n:ℤ)+1) = false) :
    embed f (port w n) = (state n,(head n : ℤ),tape w n f) := by
  unfold embed
  rw [bits w n hn,headPos w n hn]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · unfold state port Core.dest
    split_ifs <;> rfl
  funext i
  by_cases hp : n.Prime
  · rw [ite_eq_left hp]
    simp only [paint,fillO,tape,hp,true_and,Nat.cast_sub hn,Nat.cast_one]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm
  · rw [ite_eq_right hp]
    simp only [paint,fillO,tape,hp,false_and,ite_false]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i=(n:ℤ)+1 by omega,hz]

theorem Core.execute (h : Core T w) (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f ((n:ℤ)+1) = false) :
    ∃ t, 0 < t ∧ run T (14,0,f) t = some (state n,(head n : ℤ),tape w n f) ∧
      ∀ j, 0 < j → j < t → ∃ z, run T (14,0,f) j = some z ∧ safe n z := by
  have hinit : embed f (14,[],O (n+1) [false]) = (14,0,f) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint f 0 (O (n+1) [false]) i = _
    simp only [fillO,paint]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i=(n:ℤ)+1 by omega,hz]
  have p : run T (14,0,f) 1 = some (embed f (first n)) := by
    have e := goR h.o1 f [] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl,hinit] at e
    exact e
  have sz : size (first n) = n+2 := by
    simp only [size,first,lenO,List.length_cons,List.length_nil]; omega
  have ht : ∃ u, P T (first n) (port w n) u := by
    by_cases e : n=1
    · subst n; exact ⟨1,h.unit⟩
    · rw [port,ite_eq_right e]
      exact h.route n (by omega)
  obtain ⟨u,hu⟩ := ht
  obtain ⟨k,_,e,b⟩ := hu.realize f sz
  rw [readout w n f hn hf hz] at e
  refine ⟨1+k,by omega,(addRun p k).trans e,?_⟩
  intro j hj jk
  obtain ⟨z,he,hs⟩ := b (j-1) (by omega)
  refine ⟨z,?_,hs⟩
  rw [show j=1+(j-1) by omega]
  exact (addRun p _).trans he


/-- The ten remaining cells are K1, O0, and the full rows 2, 13, 16, 17. -/
def install (w : Bool) (X : Table) : Table := fun q b =>
  match q, b with
  | 0 , false => some (true,false,0)
  | 0 , true => some (true,false,10)
  | 1 , false => some (true,true,1)
  | 1 , true => some (true,true,7)
  | 15 , false => none
  | 15 , true => some (false,true,3)
  | 3 , false => some (w,true,14)
  | 3 , true => some (true,true,8)
  | 4 , false => some (false,false,4)
  | 4 , true => some (true,true,9)
  | 5 , false => some (false,false,5)
  | 5 , true => some (false,false,12)
  | 6 , false => some (false,true,6)
  | 6 , true => some (true,true,7)
  | 7 , false => some (false,true,7)
  | 7 , true => some (false,true,8)
  | 8 , false => some (false,false,0)
  | 8 , true => some (true,false,11)
  | 9 , false => some (true,true,9)
  | 9 , true => some (true,true,15)
  | 10 , false => some (true,false,4)
  | 11 , false => some (false,false,11)
  | 11 , true => some (true,false,5)
  | 12 , false => some (false,true,1)
  | 12 , true => some (true,true,6)
  | 14 , true => some (false,true,9)
  | _, _ => X q b

theorem installed (w : Bool) (X : Table) : Core (install w X) w := by
  constructor <;> rfl

#print axioms Core.execute
#print axioms installed
end AscRuns
