import Conjectures.Goldbach.TmShiftedTrialCore
/-
    Two return states signal whether the last tick wrapped.
    The finite tape interface and arithmetic lemmas are by Alkaid910.
    In the search alphabet A through R, state C is relabelled as 15
    and state P as 2 to match the restrictions of ShiftTrial.P.
-/
namespace WrapFlag
open ShiftTrial
structure Core (T : Table) : Prop where
  a0 : T 0 false = some (true,true,0)
  a1 : T 0 true = some (false,true,4)
  b0 : T 1 false = some (true,true,1)
  b1 : T 1 true = some (true,true,5)
  c0 : T 15 false = some (false,false,8)
  c1 : T 15 true = some (false,false,15)
  d0 : T 3 false = some (false,false,9)
  d1 : T 3 true = some (false,false,3)
  e0 : T 4 false = some (false,true,4)
  e1 : T 4 true = some (true,false,10)
  f0 : T 5 false = some (false,true,5)
  f1 : T 5 true = some (false,true,6)
  g0 : T 6 false = some (false,false,11)
  g1 : T 6 true = some (true,false,7)
  h0 : T 7 false = some (false,false,7)
  h1 : T 7 true = some (true,false,15)
  i0 : T 8 false = some (false,true,0)
  i1 : T 8 true = some (false,true,1)
  j1 : T 9 true = some (false,true,1)
  k0 : T 10 false = some (true,false,10)
  k1 : T 10 true = some (true,true,8)
  l0 : T 11 false = some (true,false,11)
  l1 : T 11 true = some (true,false,3)
  m1 : T 12 true = some (true,true,13)
  n0 : T 13 false = none
  n1 : T 13 true = some (true,false,1)
  o1 : T 14 true = some (false,true,12)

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


def flag (r : ℕ) : Q := if r=0 then 9 else 8
def word (z r a : ℕ) := Z z (true :: Z r (O (a+1) [false]))
def ph (s : Q) (t z r a : ℕ) : C := back s (pre t) (word z r a)
def fromB (t z r a : ℕ) : C := (1,false :: pre t,word z r a)
def level (n d : ℕ) := fromB (n-d-1) 0 0 (d-1)
def mid (t z : ℕ) := O (z+1) (false :: pre t)
def report (n : ℕ) : C := (9, [], false :: Z (n-divMax n) (O (divMax n+1) [false]))

namespace Core
variable (h : Core T)
include h

theorem prelude (t z r a : ℕ) :
    P T (ph (flag r) (t+1) z r a) (fromB t z r a) 1 := by
  cases r with
  | zero => exact P.right h.j1 (by decide) (by intro e; exact absurd e (by decide)) _ _
  | succ r => exact P.right h.i1 (by decide) (by intro e; exact absurd e (by decide)) _ _

theorem scan (t z r a : ℕ) :
    P T (fromB t z r a) (6,Z (r+1) (mid t z),O a [false]) (z+r+2) := by
  have p := rightScan h.b0 (by decide) (by intro e; exact absurd e (by decide)) z
    (false :: pre t) (true :: Z r (O (a+1) [false]))
  have p := p.join (P.right h.b1 (by decide) (by intro e; exact absurd e (by decide)) _ _)
  have p := p.join (rightScan h.f0 (by decide) (by intro e; exact absurd e (by decide))
    r (mid t z) (O (a+1) [false]))
  exact (p.join (P.right h.f1 (by decide) (by intro e; exact absurd e (by decide)) _ _)).pad (by omega)

theorem carry (t z r : ℕ) :
    P T (fromB t z r 0) (ph 9 t (z+1) 0 r) (2*(z+r)+6) := by
  have p := (h.scan t z r 0).join (turn h.g0 (by decide) (by intro e; exact absurd e (by decide))
    (Z (r+1) (mid t z)) [] (by simp [Z,seg]))
  have p := p.join (manyLeft h.l0 (by decide) (by intro e; exact absurd e (by decide))
    (r+1) true (O z (false :: pre t)) [false])
  have p := p.join (turn h.l1 (by decide) (by intro e; exact absurd e (by decide))
    (O z (false::pre t)) (O (r+1) [false]) (by cases z <;> simp [O,seg]))
  have p := p.join (manyLeft h.d1 (by decide) (by intro e; exact absurd e (by decide))
    z false (pre t) (true :: O (r+1) [false]))
  exact (p.join (turn h.d0 (by decide) (by intro e; exact absurd e (by decide))
    (pre t) (word z 0 r) (pl t))).pad (by omega)


theorem tick (t z r a : ℕ) :
    P T (fromB t z r (a+1)) (ph 8 t (z+1) (r+1) a) (2*(z+r)+6) := by
  have p := (h.scan t z r (a+1)).join (turn h.g1 (by decide) (by intro e; exact absurd e (by decide))
    (Z (r+1) (mid t z)) (O a [false]) (by simp [Z,seg]))
  have p := p.join (manyLeft h.h0 (by decide) (by intro e; exact absurd e (by decide))
    (r+1) true (O z (false :: pre t)) (O (a+1) [false]))
  have p := p.join (turn h.h1 (by decide) (by intro e; exact absurd e (by decide))
    (O z (false::pre t)) (Z (r+1) (O (a+1) [false])) (by cases z <;> simp [O,seg]))
  have p := p.join (manyLeft h.c1 (by decide) (by intro e; exact absurd e (by decide))
    z false (pre t) (true :: Z (r+1) (O (a+1) [false])))
  exact (p.join (turn h.c0 (by decide) (by intro e; exact absurd e (by decide))
    (pre t) (word z (r+1) a) (pl t))).pad (by omega)

theorem reset (z r a : ℕ) (hz : 1 ≤ z) :
    P T (ph 8 0 z (r+1) a) (ph 8 (z+1) 0 0 (r+a)) (z+2*r+7) := by
  have p := P.right h.i0 (by decide) (by decide) [] (word z (r+1) a)
  have p := p.join (rightScan h.a0 (by decide) (by intro e; exact absurd e (by decide))
    z [false] (true::Z (r+1) (O (a+1) [false])))
  have p := p.join (P.right h.a1 (by decide) (by intro e; exact absurd e (by decide)) _ _)
  have p := p.join (rightScan h.e0 (by decide) (by intro e; exact absurd e (by decide))
    (r+1) (false::pre z) (O (a+1) [false]))
  rw [push] at p
  have p := p.join (turn h.e1 (by decide) (by intro e; exact absurd e (by decide))
    (Z (r+2) (pre z)) (O a [false]) (by simp [Z,seg]))
  cases z with
  | zero => omega
  | succ z =>
    have p := p.join (manyLeft h.k0 (by decide) (by intro e; exact absurd e (by decide))
      (r+2) true (pre z) (O (a+1) [false]))
    have p := p.join (P.right h.k1 (by decide) (by intro e; exact absurd e (by decide)) _ _)
    rw [seg_add, show r+2+(a+1)=r+a+1+2 by omega] at p
    exact p.pad (by omega)


theorem stepTick (t z r a : ℕ) :
    ∃ q r' a', r'+a'=r+a ∧ r+1=q*(r+a+1)+r' ∧
      P T (fromB t z r a) (ph (flag r') t (z+1) r' a') (2*(z+r)+6) := by
  match a with
  | 0 => exact ⟨1,0,r,by omega, by simp, h.carry t z r⟩
  | a+1 => exact ⟨0,r+1,a,by omega,by simp,h.tick t z r a⟩

theorem count (d t z r a : ℕ) (he : r+a+1=d) :
    ∃ q s b, s+b+1=d ∧ t+1+r=q*d+s ∧
      P T (fromB t z r a) (ph (flag s) 0 (z+t+1) s b) ((t+1)*(2*(z+t+d)+7)) := by
  induction t generalizing z r a with
  | zero =>
    obtain ⟨q,s,b,h₁,h₂,p⟩ := h.stepTick 0 z r a
    rw [he] at h₂
    refine ⟨q,s,b,by omega,by omega,p.pad ?_⟩
    rw [Nat.zero_add,one_mul]
    omega
  | succ t ih =>
    obtain ⟨q,s,b,h₁,h₂,p⟩ := h.stepTick (t+1) z r a
    obtain ⟨j,v,w,h₃,h₄,u⟩ := ih (z+1) s b (by omega)
    rw [he] at h₂
    rw [show z+t.succ=z+1+t by omega,Nat.succ_mul]
    refine ⟨q+j,v,w,h₃,by rw [Nat.add_mul]; omega,?_⟩
    exact ((p.join (h.prelude t (z+1) s b)).join u).pad (by omega)

theorem checkDivisor {n d : ℕ} (hd : 1 ≤ d) (hl : d < n) :
    ∃ r a, r+a+1=d ∧ (d ∣ n ↔ r=0) ∧
      P T (level n d) (ph (flag r) 0 (n-d) r a) (n*(2*n+7)) := by
  obtain ⟨q,r,a,he,hm,p⟩ := h.count d (n-d-1) 0 0 (d-1) (by omega)
  rw [show 0+(n-d-1)+1=n-d by omega] at p
  have bound := Nat.mul_le_mul (show n-d-1+1 ≤ n by omega)
    (show 2*(0+(n-d-1)+d)+7 ≤ 2*n+7 by omega)
  refine ⟨r,a,he,?_,p.pad bound⟩
  have hu : d ∣ (q+1)*d := dvd_mul_left _ _
  rw [show n=(q+1)*d+r by rw [Nat.succ_mul]; omega, Nat.dvd_add_right hu]
  constructor
  · intro f
    by_contra! ne
    have := Nat.le_of_dvd (by omega : 0<r) f
    omega
  · intro hr
    rw [hr]
    exact dvd_zero _

def allowance (n : ℕ) := n*(2*n+7)+(3*n+8)

theorem descend {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (lo : divMax n ≤ d) (hi : d<n) :
    P T (level n d) (report n) (d*allowance n) := by
  obtain ⟨hd,_,hdv,hmax,_⟩ := factors hn
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨r,a,hs,hm,p⟩ := h.checkDivisor (n:=n) (d:=d) (by omega) hi
    rcases eq_or_lt_of_le lo with he|he
    · subst he
      have h0 := hm.mp hdv
      have ha : a+1 = divMax n := by omega
      subst r
      have hb := Nat.mul_le_mul_right (allowance n) hd
      rw [one_mul] at hb
      have ew : ph (flag 0) 0 (n-divMax n) 0 a = report n := by
        change (9, [], false :: Z (n-divMax n) (true :: O (a+1) [false])) = _
        rw [ha]
        rfl
      rw [ew] at p
      exact p.pad (by apply le_trans _ hb; unfold allowance; omega)
    · have miss := mt hm.mpr (hmax d he hi)
      cases r with
      | zero => contradiction
      | succ r =>
        have f := h.reset (n-d) r a (by omega)
        rw [show n-d+1=n-(d-1) by omega,show r+a=d-1-1 by omega] at f
        have f' : P T (ph 8 (n-(d-1)) 0 0 (d-1-1)) (level n (d-1)) 1 := by
          unfold level
          rw [← show n-(d-1)-1+1=n-(d-1) by omega] -- normalize left portion
          exact P.right h.i1 (by decide) (by intro e; exact absurd e (by decide)) _ _
        have q := ih (d-1) (by omega) (by omega) (by omega)
        have hb : d*allowance n = (d-1)*allowance n + allowance n := by
          rw [← Nat.succ_mul, show (d-1).succ = d by omega]
        exact (((p.join f).join f').join q).pad (by rw [hb]; unfold allowance; omega)

def initial (n : ℕ) : C := (12, [false,false], O n [false])
def port (n : ℕ) : C :=
  if n=1 then (13, [true,false,false], [false]) else report n

theorem beginTrial (m : ℕ) :
    P T (initial (m+2)) (level (m+2) (m+1)) 2 := by
  have p := P.right h.m1 (by decide) (by intro e; exact absurd e (by decide)) [false,false] (O (m+1) [false])
  have p := p.join (P.left h.n1 (by decide) (by intro e; exact absurd e (by decide)) true [false,false] (O m [false]))
  unfold level
  rw [show m+2-(m+1)-1=0 by omega, show m+1-1=m by omega]
  exact p

theorem route (n : ℕ) (hn : 1 ≤ n) :
    P T (initial n) (port n) (n*allowance n+2) := by
  match n with
  | 0 => omega
  | 1 =>
    exact (P.right h.m1 (by decide) (by intro e; exact absurd e (by decide)) [false,false] [false]).pad (by omega)
  | 2 =>
    obtain ⟨r,a,hs,_,p⟩ := h.checkDivisor (n:=2) (d:=1) (by decide) (by decide)
    rw [show r=0 by omega,show a=0 by omega] at p
    have hv : divMax 2 = 1 := by decide
    have eq : ph (flag 0) 0 (2-1) 0 0 = port 2 := by
      simp only [port,ite_eq_right (by decide : (2:ℕ) ≠ 1),report,hv]
      rfl
    rw [eq] at p
    exact ((h.beginTrial 0).join p).pad (by decide)
  | n+3 =>
    have hd := (factors (show 3 ≤ n+3 by omega)).2.1
    have q := h.descend (n:=n+3) (by omega) (n+2) (by omega) (by omega)
    rw [port,ite_eq_right (by omega : n+3 ≠ 1),Nat.succ_mul]
    exact ((h.beginTrial (n+1)).join q).pad (by omega)

theorem execute (n : ℕ) (f : Tape) (hn : 1 ≤ n) :
    ∃ t, 0 < t ∧ t ≤ 1+(n*allowance n + 2) ∧
      run T (embed f (14,[false],O (n+1) [false])) t = some (embed f (port n)) := by
  have p : run T (embed f (14,[false],O (n+1) [false])) 1 = some (embed f (initial n)) :=
    goR h.o1 f [false] (O n [false])
  have sz : size (initial n) = (n+1)+2 := by
    simp only [size,initial,lenO,List.length_cons,List.length_nil]
    omega
  obtain ⟨k,hk,he,_⟩ := (h.route n hn).realize f sz
  exact ⟨1+k,by omega,by omega,(addRun p k).trans he⟩
end Core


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


lemma fillZ (f : Tape) (k : ℕ) (r : Bits) (s i : ℤ) :
    paint f s (Z k r) i =
    if s ≤ i ∧ i < s+k then false else paint f (s+k) r i := by
  induction k generalizing s with
  | zero => simp [Z,seg]; omega
  | succ k ih =>
    change paint f s (false::Z k r) i = _
    rw [paint,ih, Nat.cast_succ,show s+1+(k:ℤ)=s+((k:ℤ)+1) by omega]
    split_ifs <;> first | rfl | omega

def outcome (n : ℕ) (f : Tape) : Relative :=
  if n=1 then (13,fun i => if i = -2 then false else f (i+2)) else
    (9,fun i => if 0 ≤ i ∧ i ≤ (n:ℤ)-divMax n then false else f (i-1))

theorem Core.solveBlock (h : Core T) (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hl : f (-1) = false) (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true)
    (hz : f (n+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n*Core.allowance n + 2) ∧
      localRun T (14,f) t = some (outcome n f) := by
  let g : Tape := fun i => f (i-1)
  have init : focus (embed g (14,[false],O (n+1) [false])) = (14,f) := by
    apply Prod.ext
    · rfl
    funext i
    simp only [g,focus,embed,List.reverse_singleton,List.singleton_append,List.length_singleton,
      Nat.cast_one,paint,fillO,Nat.cast_add,zero_add,add_sub_cancel_right]
    split_ifs
    · rw [show i = -1 by omega,hl]
    · exact (hf i (by omega) (by omega)).symm
    · rw [show i = n+1 by omega,hz]
    · rfl
  have res : focus (embed g (Core.port n)) = outcome n f := by
    have hd : divMax n ≤ n := Nat.div_le_self _ _
    unfold outcome Core.port
    split_ifs with en
    · subst n
      apply Prod.ext
      · rfl
      funext i
      simp only [focus,embed,g,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.length_cons,List.length_nil,Nat.cast_add,
        Nat.cast_one,zero_add,paint]
      rw [show i+(1+1+1)-1=i+2 by omega]
      split_ifs <;> first | rfl | omega |
        (rw [show i+2 = -1 by omega,hl]) |
        (rw [show i+2 = ((1:ℕ):ℤ)+1 by omega,hz]) |
        exact (hf (i+2) (by omega) (by omega)).symm
    · apply Prod.ext
      · rfl
      funext i
      simp only [focus,embed,g,report,List.reverse_nil,List.nil_append,List.length_nil,
        Nat.cast_zero,paint,fillZ,fillO,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd,add_zero,zero_add]
      split_ifs <;> first | rfl | omega |
        (rw [show i-1 = n+1 by omega,hz]) |
        exact (hf _ (by omega) (by omega)).symm
  obtain ⟨t,ht,hb,he⟩ := h.execute n g hn
  have hs := focusRun T (embed g (14,[false],O (n+1) [false])) t
  rw [he,init,Option.map_some,res] at hs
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
  (13,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))

theorem Core.left (h : Core T) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    goes T (pair p q) (outcome p (pairTape p q)) := by
  obtain ⟨t,ht,_,e⟩ := h.solveBlock p (pairTape p q) hp
    (by simp [pairTape]; omega) (fun i hi hl => by simp [pairTape,hi,hl]) (by simp [pairTape])
  exact ⟨t,ht,e⟩

theorem Core.unit (h : Core T) (q : ℕ) :
    goes T (pair 1 q) (halt (q+1)) := by
  have hj : outcome 1 (pairTape 1 q) = halt (q+1) := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [halt,outcome,pairTape]
    omega
  rw [← hj]
  exact h.left le_rfl q

theorem Core.stop (h : Core T) (m : ℕ) : localStep T (halt m) = none := by
  simp [localStep,halt,h.n0]


/-- The table keeps J0, M0, O0 and the rows numbered 2, 16 and 17 free. -/
def install (base : Table) : Table := fun s b =>
  match s.val with
  | 0 => if b then some (false,true,4) else some (true,true,0)
  | 1 => if b then some (true,true,5) else some (true,true,1)
  | 15 => if b then some (false,false,15) else some (false,false,8)
  | 3 => if b then some (false,false,3) else some (false,false,9)
  | 4 => if b then some (true,false,10) else some (false,true,4)
  | 5 => if b then some (false,true,6) else some (false,true,5)
  | 6 => if b then some (true,false,7) else some (false,false,11)
  | 7 => if b then some (true,false,15) else some (false,false,7)
  | 8 => if b then some (false,true,1) else some (false,true,0)
  | 9 => if b then some (false,true,1) else base s b
  | 10 => if b then some (true,true,8) else some (true,false,10)
  | 11 => if b then some (true,false,3) else some (true,false,11)
  | 12 => if b then some (true,true,13) else base s b
  | 13 => if b then some (true,false,1) else none
  | 14 => if b then some (false,true,12) else base s b
  | _ => base s b

theorem installed (base : Table) : Core (install base) := by
  constructor <;> rfl

structure Finishes (T : Table) (start : Q) : Prop where
  init : goes T (start,fun _ => false) (pair 2 2)
  hit : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime ∧ q.Prime →
    goes T (outcome p (pairTape p q)) (pair (p+q) 2)
  miss : ∀ p q, 2 ≤ p → 2 ≤ q → ¬(p.Prime ∧ q.Prime) →
    goes T (outcome p (pairTape p q)) (pair (p-1) (q+1))

theorem assemble {start : Q} (c : Core T) (r : Finishes T start) :
    goes T (start,fun _ => false) (pair 2 2) ∧
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → goes T (pair p q) (pair (p+q) 2)) ∧
      (¬(p.Prime ∧ q.Prime) → goes T (pair p q) (pair (p-1) (q+1)))) ∧
    (∀ q, 2 ≤ q → goes T (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep T (halt n) = none) := by
  refine ⟨r.init,?_,fun q _ => c.unit q,c.stop⟩
  intro p q hp hq
  have l := c.left (by omega : 1 ≤ p) q
  exact ⟨fun e => l.trans (r.hit p q hp hq e),fun e => l.trans (r.miss p q hp hq e)⟩

end WrapFlag
#print axioms WrapFlag.installed
#print axioms WrapFlag.Core.solveBlock
#print axioms WrapFlag.Core.unit
#print axioms WrapFlag.assemble
namespace SmallTM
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


open WrapFlag (Relative localStep localRun goes)
abbrev ST := ShiftTrial.Table
abbrev State := ShiftTrial.Q
def flipQ (s i : State) : State := if i=s then 0 else if i=0 then s else i
theorem twice (s i : State) : flipQ s (flipQ s i) = i := by
  unfold flipQ
  split_ifs <;> grind
def convert (s : State) (x : Relative) : Config 18 := (flipQ s x.1,x.2)
def table (s : State) (T : ST) : Machine 18 := fun i =>
  let t := fun b => (T (flipQ s i) b).map (fun (w,r,k) => (w,r,flipQ s k))
  (t false,t true)
theorem one (s : State) (T : ST) (x : Relative) :
    step (table s T) (convert s x) = (localStep T x).map (convert s) := by
  simp only [step,table,convert,twice,localStep]
  cases hb : x.2 0 <;> simp [Option.map_map,Function.comp_def,convert]
theorem many (s : State) (T : ST) (x : Relative) (k : ℕ) :
    run (table s T) (convert s x) k = (localRun T x k).map (convert s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (run _ _ k).bind _ = ((localRun _ _ k).bind _).map _
    rw [ih]
    cases localRun T x k with
    | none => rfl
    | some y => exact one s T y

theorem applyRun (s : State) {T : ST} {x y : Relative} (h : goes T x y) :
    reaches (table s T) (convert s x) (convert s y) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,by rw [many,he]; rfl⟩

theorem fromTable {T : ST} {s : State}
    (b : goes T (s,fun _ => false) (WrapFlag.pair 2 2))
    (h : ∀ p q, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → goes T (WrapFlag.pair p q) (WrapFlag.pair (p+q) 2)) ∧
      (¬(Nat.Prime p ∧ Nat.Prime q) → goes T (WrapFlag.pair p q) (WrapFlag.pair (p-1) (q+1))))
    (u : ∀ q, 2 ≤ q → goes T (WrapFlag.pair 1 q) (WrapFlag.halt (q+1)))
    (e : ∀ n, localStep T (WrapFlag.halt n) = none) : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d
let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
∃ (M : Machine 18) (entry stop : Fin 18),
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none) := by
  refine ⟨table s T,flipQ s 14,flipQ s 13,?_,?_,?_,?_,?_⟩
  · intro eq
    have h' := congrArg (flipQ s) eq
    rw [twice,twice] at h'
    exact absurd h' (by decide)
  · have h' := applyRun s b
    have init : convert s (s,fun _ => false) = blank 0 := by
      simp [convert,flipQ,blank]
    rw [init] at h'
    exact h'
  · intro p q hp hq
    exact ⟨fun v => applyRun s ((h p q hp hq).1 v),fun v => applyRun s ((h p q hp hq).2 v)⟩
  · exact fun q hq => applyRun s (u q hq)
  · intro n
    have h' := one s T (WrapFlag.halt n)
    rw [e] at h'
    exact h'

theorem package {T : ST} {s : State}
    (a : WrapFlag.Core T) (b : WrapFlag.Finishes T s) :
    (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d
let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
∃ (M : Machine 18) (entry stop : Fin 18),
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := WrapFlag.assemble a b
  exact fromTable h₁ h₂ h₃ h₄
end SmallTM
#print axioms SmallTM.fromTable
#print axioms SmallTM.package

