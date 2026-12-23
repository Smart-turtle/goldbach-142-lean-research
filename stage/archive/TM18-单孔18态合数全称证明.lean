import Conjectures.Goldbach.TmShiftedTrialCore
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
#print axioms SingleHole.partial18

