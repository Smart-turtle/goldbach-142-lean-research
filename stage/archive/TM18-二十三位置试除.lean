import Conjectures.Goldbach.TmShiftedTrialCore
/-
  Trial division with a shared start and rewind.  The start state, 13,
  is also the state that restores an erased interval.  The start always
  sees a one after the rewind, while the prefix stays available to the
  next test.  We use the tape primitives of ShiftTrial by Alkaid910.
-/
namespace RelayTrial
open ShiftTrial
structure Core (T : Table) (u j v : Bool) : Prop where
  a0 : T 0 u = some (true,true,0)
  a1 : T 0 (!u) = some (true,true,4)
  b0 : T 1 u = some (true,true,1)
  b1 : T 1 (!u) = some (true,true,15)
  c0 : T 15 v = some (false,true,15)
  c1 : T 15 (!v) = some (true,false,9)
  d0 : T 9 false = some (!v,false,6)
  e0 : T 4 v = some (false,true,4)
  e1 : T 4 (!v) = some (j,false,11)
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
  l0 : T 11 false = some (j,!j,13)
  o0 : T 13 false = some (true,false,13)
  o1 : T 13 true = some (false,true,9)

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
def check' (v : Bool) (b a z : ℕ) : C := (4,true :: home z,tail v b a)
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

theorem rewind (z b : ℕ) (r : Bits) :
    P T (11,Z b (true :: home z),false :: j :: r)
      (13,home z,true :: O (b+2) r) (b+3) := by
  cases j with
  | false =>
    have p := P.right h.l0 (by decide) (by decide) (Z b (true :: home z)) (false :: r)
    have q := manyLeft h.o0 (by decide) (by decide) (b+2) true (home z) r
    exact (p.join q).pad (by omega)
  | true =>
    have p := turn h.l0 (by decide) (by decide) (Z b (true :: home z)) (true :: r)
      (by cases b <;> simp [Z,seg])
    have q := manyLeft h.o0 (by decide) (by decide) b true (home z) (true :: true :: r)
    rw [push,push] at q
    exact (p.join q).pad (by omega)

theorem reset (z b a : ℕ) :
    P T (check' v (b+1) a z) (phase u v z 1 (a+b) 0) (4*(a+b)+12) := by
  have p := rightScan h.e0 (by decide) (by intro eq; exact absurd eq (by decide))
    (b+1) (true :: home z) ((!v) :: O a [false])
  have p := p.join (P.left h.e1 (by decide) (by intro eq; exact absurd eq (by decide))
    false (Z b (true :: home z)) (O a [false]))
  have p := p.join (h.rewind z b (O a [false]))
  rw [show O (b+2) (O a [false]) = O (a+b+2) [false] by unfold O; rw [seg_add,show b+2+a = a+b+2 by omega]] at p
  have p := p.join (P.right h.o1 (by decide) (by decide) (home z) (O (a+b+2) [false]))
  have p := p.join (P.right h.j1 (by decide) (by decide) _ _)
  have p := p.join (P.right h.k1 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by decide) (a+b) (false :: mid' z 0) [false])
  rw [push] at p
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
  else (11,home (n-divMax n),true :: j :: O (divMax n-1) [false])

def firstFull (n : ℕ) : C := (9,[false,false],O n [false])

namespace Core
variable (h : Core T u j v)
include h

theorem whenDivides {n d b a : ℕ} (hn : 3 ≤ n) (hd : d = divMax n)
    (hs : b+a+1 = d) (hm : d ∣ a+1) :
    P T (check' v b a (n-d)) (port j n) 2 := by
  have hh := Nat.le_of_dvd (by omega : 0 < a+1) hm
  rw [port,ite_eq_right (by omega : n ≠ 1),show b=0 by omega,← hd,show d-1=a by omega]
  exact (P.left h.e1 (by decide) (by intro eq; exact absurd eq (by decide))
    true (home (n-d)) (O a [false])).pad (by decide)

theorem whenMiss {n d b a : ℕ} (_hl : 1 ≤ n-d) (hs : b+a+1 = d) (hm : ¬ d ∣ a+1) :
    P T (check' v b a (n-d)) (level u v n (d-1)) (4*d+8) := by
  unfold level
  rw [show n-(d-1)-1=n-d by omega]
  cases b with
  | zero => exact False.elim (hm (by rw [show d=a+1 by omega]))
  | succ b =>
    rw [show d-1-1 = a+b by omega]
    exact (h.reset (n-d) b a).pad (by omega)

def budget (n : ℕ) := n*(2*n+7)+(n+2)+(4*n+8)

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
    rw [port,ite_eq_right (by decide : (2:ℕ) ≠ 1),
      show divMax 2 = 1 by simp [divMax,Nat.prime_two.minFac_eq]]
    have p := (h.start 0).join (h.test 1 0 0)
    exact (p.join (P.left h.e1 (by decide) (by intro eq; exact absurd eq (by decide))
      true (home 1) [false])).pad (by decide)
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
      run T (13,1,f) t = some (embed f (port j n)) := by
  have hinit : embed f (13,[false],O (n+1) [false]) = (13,1,f) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint f 0 (false :: O (n+1) [false]) i = _
    simp only [paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm |
      rw [show i=0 by omega,hl] | rw [show i=(n:ℤ)+2 by omega,hz]
  have p : run T (13,1,f) 1 = some (embed f (firstFull n)) := by
    have e := goR h.o1 f [false] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl,hinit] at e
    exact e
  have sz : size (firstFull n) = (n+1)+2 := by
    simp only [size,firstFull,lenO,List.length_cons,List.length_nil]; omega
  obtain ⟨k,hk,he,_⟩ := (h.route n hn).realize f sz
  exact ⟨1+k,by omega,by omega,(addRun p k).trans he⟩
end Core

def headAt (n : ℕ) := if n=1 then 2 else n-divMax n
def site (n : ℕ) : Q := if n = 1 then 10 else 11
def tapeOut (n : ℕ) (j : Bool) (f : Tape) : Tape := fun i =>
  if n = 1 then (if i = 0 then false else f i)
  else if i = (n:ℤ)-divMax n+1 then j else f i

lemma appendRun (k : ℕ) (l r : Bits) : O k l ++ r = O k (l ++ r) := by
  induction k <;> simp_all [O,seg]

def padTape (f : Tape) : Tape := fun i => f (i-1)

theorem readout (n : ℕ) (f : Tape) (hn : 1 ≤ n) (hl : f (-1) = false)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    embed (padTape f) (port j n) = (site n,(headAt n : ℤ)+1,padTape (tapeOut n j f)) := by
  by_cases h1 : n = 1
  · subst n
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint (padTape f) 0 [false,false,true,false] i = _
    simp only [paint,tapeOut,ite_true,padTape]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i-1 = (↑(1:ℕ):ℤ)+1 by omega, hz] | rw [show i-1 = -1 by omega,hl]
  have hd : 1 ≤ divMax n ∧ divMax n ≤ n := by
    by_cases hp : n.Prime
    · have e : divMax n = 1 := by simp [divMax,hp.minFac_eq, Nat.div_self hp.pos]
      omega
    · have h3 : 3 ≤ n := by
        by_contra! ha
        exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
      obtain ⟨h,h',_⟩ := factors h3
      omega
  simp only [port,site,headAt,ite_eq_right h1,embed,home,lenO,revO]
  refine Prod.ext rfl (Prod.ext (by push_cast; omega) ?_)
  funext i
  simp only [tapeOut,ite_eq_right h1,paint,fillO,padTape]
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
      localRun T (13,f) t =
        some (site n,fun i => tapeOut n j f (i+headAt n)) := by
  obtain ⟨t,ht,hb,he⟩ := h.execute n (padTape f) hn hl
    (fun i hi hu => hf (i-1) (by omega) (by omega)) (by
      change f ((n:ℤ)+2-1) = false
      rw [show (n:ℤ)+2-1=n+1 by omega,hz])
  rw [readout n f hn hl hf hz] at he
  have hs := focusRun T (13,1,padTape f) t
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
def pair (p q : ℕ) : Relative := (13,pairTape p q)
def halt (n : ℕ) : Relative :=
  (10,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))
def afterBlock (n : ℕ) (j : Bool) (f : Tape) : Relative :=
  (site n,fun i => tapeOut n j f (i+headAt n))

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
    simp [halt,afterBlock,headAt,tapeOut,pairTape]
    omega
  rw [← hj]
  exact h.left le_rfl q

theorem Core.stop (h : Core T u j v) (m : ℕ) : localStep T (halt m) = none := by
  simp [localStep,halt,h.k0]

def install (u j v : Bool) (base : Table) : Table := fun s b =>
  match s.val with
  | 0 => if b = u then some (true,true,0) else some (true,true,4)
  | 1 => if b = u then some (true,true,1) else some (true,true,15)
  | 4 => if b = v then some (false,true,4) else some (j,false,11)
  | 5 => if b then some (false,true,5) else some (false,false,9)
  | 6 => if b then some (!u,false,7) else some (v,false,6)
  | 7 => if b then some (u,false,7) else some (u,false,8)
  | 8 => if b then some (false,true,1) else some (false,true,0)
  | 9 => if b then some (true,true,10) else some (!v,false,6)
  | 10 => if b then some (false,true,5) else none
  | 11 => if b then base s b else some (j,!j,13)
  | 13 => if b then some (false,true,9) else some (true,false,13)
  | 15 => if b = v then some (false,true,15) else some (true,false,9)
  | _ => base s b

theorem installed (base : Table) (u j v : Bool) : Core (install u j v base) u j v := by
  constructor <;> first | rfl | cases u <;> rfl | cases v <;> rfl


theorem Core.intact (h : Core T u true v) {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    goes T (pair p q) (11,fun i => pairTape p q (i+(↑(p-divMax p : ℕ):ℤ))) := by
  have hm : 1 ≤ divMax p ∧ divMax p ≤ p := by
    by_cases h3 : p ≥ 3
    · obtain ⟨a,b,_⟩ := factors h3
      omega
    · rw [show p=2 by omega]
      simp [divMax,Nat.prime_two.minFac_eq]
  have a := h.left (by omega : 1 ≤ p) q
  have e : afterBlock p true (pairTape p q) =
      (11, fun i => pairTape p q (i+(↑(p-divMax p : ℕ):ℤ))) := by
    have eqt : tapeOut p true (pairTape p q) = pairTape p q := by
      funext i
      unfold tapeOut
      rw [ite_eq_right (by omega : p ≠ 1)]
      split
      · symm
        simp only [pairTape,decide_eq_true_eq]
        omega
      · rfl
    simp only [afterBlock,site,headAt,eqt,ite_eq_right (by omega : p ≠ 1)]
  rwa [e] at a

end RelayTrial
#print axioms RelayTrial.Core.solveBlock
#print axioms RelayTrial.Core.rewind
#print axioms RelayTrial.Core.reset
#print axioms RelayTrial.Core.intact
#print axioms RelayTrial.Core.unit
#print axioms RelayTrial.Core.stop
#print axioms RelayTrial.installed
