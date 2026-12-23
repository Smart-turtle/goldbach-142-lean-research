import Conjectures.Goldbach.TmShiftedTrialCore
/-
  Store the restored suffix as ones during the backward return.
  A single instruction N1 starts the initial scan and erases the wrap bit.
  In the search convention N and C are interchanged.
  The tape interface is ShiftTrial by Alkaid910.
-/
namespace MirrorTrial
open ShiftTrial
structure Core (T : Table) (u j v : Bool) : Prop where
  a0 : T 0 u = some (true,true,0)
  a1 : T 0 (!u) = some (false,true,4)
  b0 : T 1 u = some (true,true,1)
  b1 : T 1 (!u) = some (false,true,15)
  c0 : T 15 v = some (true,true,15)
  c1 : T 15 (!v) = some (true,false,9)
  d0 : T 9 true = some (!v,false,6)
  e0 : T 4 v = some (false,true,12)
  e1 : T 4 (!v) = some (j,true,11)
  f0 : T 5 false = some (false,false,9)
  f1 : T 5 true = some (true,true,5)
  g0 : T 6 true = some (v,false,6)
  g1 : T 6 false = some (!u,false,7)
  h0 : T 7 false = some (u,false,8)
  h1 : T 7 true = some (u,false,7)
  i0 : T 8 false = some (false,true,0)
  i1 : T 8 true = some (false,true,1)
  j1 : T 9 false = some (true,true,10)
  k0 : T 10 false = none
  k1 : T 10 true = some (true,false,13)
  l0 : T 11 false = some (false,true,14)
  m0 : T 12 v = some (true,true,12)
  m1 : T 12 (!v) = some (true,true,5)
  n1 : T 13 true = some (false,true,5)
  o1 : T 14 true = some (false,true,13)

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
def mid' (t z : ℕ) : Bits := false :: O z (false :: pre t)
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
    P T (9,O b (mid' t z),true::O a [false]) (phase u v t (z+1) b a)
      (b+z+3) := by
  have p := turn h.d0 (by decide) (by intro eq; exact absurd eq (by decide)) (O b (mid' t z)) (O a [false]) (by cases b <;> simp [O,seg,mid'])
  have p := p.join (manyLeft h.g0 (by decide) (by intro eq; exact absurd eq (by decide)) b false (O z (false :: pre t)) ((!v) :: O a [false]))
  have p := p.join (turn h.g1 (by decide) (by intro eq; exact absurd eq (by decide)) (O z (false :: pre t)) (tail v b a)
    (by cases z <;> simp [O,seg]))
  have p := p.join (manyLeft h.h1 (by decide) (by intro eq; exact absurd eq (by decide)) z false (pre t) ((!u)::tail v b a))
  exact (p.join (turn h.h0 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u)::tail v b a)) (pl t))).pad (by omega)

theorem finishF (t z b : ℕ) :
    P T (5,O (b+1) (mid' t z),[false]) (phase u v t (z+1) b 0) (b+z+4) := by
  have p := P.left h.f0 (by decide) (by intro eq; exact absurd eq (by decide)) true (O b (mid' t z)) []
  exact (p.join (h.backTo t z b 0)).pad (by omega)

theorem inc (t z b a : ℕ) :
    P T (phase u v (t+1) z (b+1) a) (phase u v t (z+1) b (a+1)) (2*z+2*b+7) := by
  have p := (h.scan t z (b+1) a).join (rightScan h.c0 (by decide) (by intro eq; exact absurd eq (by decide)) (b+1) (mid' t z) ((!v)::O a [false]))
  have q := P.left h.c1 (by decide) (by intro eq; exact absurd eq (by decide)) true (O b (mid' t z)) (O a [false])
  exact ((p.join q).join (h.backTo t z b (a+1))).pad (by omega)

theorem wrap (t z a : ℕ) :
    P T (phase u v (t+1) z 0 a) (phase u v t (z+1) a 0) (2*z+2*a+11) := by
  have p := (h.scan t z 0 a).join (P.left h.c1 (by decide) (by intro eq; exact absurd eq (by decide)) false (O z (false::pre t)) (O a [false]))
  have p := p.join (P.right h.j1 (by decide) (by decide) _ _)
  have p := p.join (P.left h.k1 (by decide) (by decide) true (O z (false::pre t)) (O a [false]))
  have p := p.join (P.right h.n1 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by decide) (a+1) (mid' t z) [false])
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
  have p := p.join (rightScan h.f1 (by decide) (by intro eq; exact absurd eq (by decide)) a (O (b+1) (mid' z 0)) [false])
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

def firstFull (n : ℕ) : C := (13,[false,false],O n [false])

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

theorem start (n : ℕ) :
    P T (firstFull (n+2)) (phase u v 0 1 n 0) (2*n+10) := by
  have p := P.right h.n1 (by decide) (by decide) [false,false] (O (n+1) [false])
  have p := p.join (rightScan h.f1 (by decide) (by decide) (n+1) (mid' 0 0) [false])
  exact (p.join (h.finishF 0 0 n)).pad (by omega)

theorem route (n : ℕ) (hn : 1 ≤ n) :
    P T (firstFull n) (port j n) ((n+1)*budget n) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [port,ite_eq_left rfl]
    have p := P.right h.n1 (by decide) (by decide) [false,false] [false]
    have p := p.join (P.left h.f0 (by decide) (by intro e; exact absurd e (by decide)) false [false,false] [])
    exact (p.join (P.right h.j1 (by decide) (by decide) _ _)).pad (by decide)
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
  | 1 => if b = u then some (true,true,1) else some (false,true,15)
  | 4 => if b = v then some (false,true,12) else some (j,true,11)
  | 5 => if b then some (true,true,5) else some (false,false,9)
  | 6 => if b then some (v,false,6) else some (!u,false,7)
  | 7 => if b then some (u,false,7) else some (u,false,8)
  | 8 => if b then some (false,true,1) else some (false,true,0)
  | 9 => if b then some (!v,false,6) else some (true,true,10)
  | 10 => if b then some (true,false,13) else none
  | 11 => if b then base s b else some (false,true,14)
  | 12 => if b = v then some (true,true,12) else some (true,true,5)
  | 13 => if b then some (false,true,5) else base s b
  | 14 => if b then some (false,true,13) else base s b
  | 15 => if b = v then some (true,true,15) else some (true,false,9)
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
end MirrorTrial
namespace SmallMirror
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


open MirrorTrial (Relative localStep localRun goes)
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
    (b : goes T (s,fun _ => false) (MirrorTrial.pair 2 2))
    (h : ∀ p q, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → goes T (MirrorTrial.pair p q) (MirrorTrial.pair (p+q) 2)) ∧
      (¬(Nat.Prime p ∧ Nat.Prime q) → goes T (MirrorTrial.pair p q) (MirrorTrial.pair (p-1) (q+1))))
    (u : ∀ q, 2 ≤ q → goes T (MirrorTrial.pair 1 q) (MirrorTrial.halt (q+1)))
    (e : ∀ n, localStep T (MirrorTrial.halt n) = none) : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
  refine ⟨table s T,flipQ s 14,flipQ s 10,?_,?_,?_,?_,?_⟩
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
    have h' := one s T (MirrorTrial.halt n)
    rw [e] at h'
    exact h'

theorem package {T : ST} {s : State} {u j v : Bool}
    (a : MirrorTrial.Core T u j v) (b : MirrorTrial.Finishes T j s) :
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
  obtain ⟨h₁,h₂,h₃,h₄⟩ := MirrorTrial.assemble a b
  exact fromTable h₁ h₂ h₃ h₄
end SmallMirror
#print axioms SmallMirror.fromTable
#print axioms SmallMirror.package

#print axioms MirrorTrial.installed
#print axioms MirrorTrial.Core.solveBlock
#print axioms MirrorTrial.Core.two


#print axioms MirrorTrial.Core.wrap
#print axioms MirrorTrial.Core.unit
#print axioms MirrorTrial.Core.descend

namespace MirrorTrial
private def encodeMirror (x : Option (Bool × Bool × Fin 18)) : Nat :=
  match x with
  | none => 72
  | some (b,r,i) => 4*i.val + (if r then 2 else 0) + (if b then 1 else 0)
private def marks (u j v b : Bool) := (List.finRange 18).flatMap fun q =>
  [false,true].map fun a => encodeMirror (install u j v (fun _ _ => if b then some (false,false,0) else none) q a)
example : marks false false false false = [3, 18, 7, 62, 72, 72, 72, 72, 50, 46, 36, 23, 29, 24, 32, 28, 2, 6, 43, 25, 72, 53, 58, 72, 51, 23, 72, 22, 72, 54, 63, 37, 72, 72, 72, 72] := by decide
example : marks false false false true = [3, 18, 7, 62, 0, 0, 0, 0, 50, 46, 36, 23, 29, 24, 32, 28, 2, 6, 43, 25, 72, 53, 58, 0, 51, 23, 0, 22, 0, 54, 63, 37, 0, 0, 0, 0] := by decide
example : marks false false true false = [3, 18, 7, 62, 72, 72, 72, 72, 46, 50, 36, 23, 29, 25, 32, 28, 2, 6, 43, 24, 72, 53, 58, 72, 23, 51, 72, 22, 72, 54, 37, 63, 72, 72, 72, 72] := by decide
example : marks false false true true = [3, 18, 7, 62, 0, 0, 0, 0, 46, 50, 36, 23, 29, 25, 32, 28, 2, 6, 43, 24, 72, 53, 58, 0, 23, 51, 0, 22, 0, 54, 37, 63, 0, 0, 0, 0] := by decide
example : marks true false false false = [18, 3, 62, 7, 72, 72, 72, 72, 50, 46, 36, 23, 28, 24, 33, 29, 2, 6, 43, 25, 72, 53, 58, 72, 51, 23, 72, 22, 72, 54, 63, 37, 72, 72, 72, 72] := by decide
example : marks true false false true = [18, 3, 62, 7, 0, 0, 0, 0, 50, 46, 36, 23, 28, 24, 33, 29, 2, 6, 43, 25, 72, 53, 58, 0, 51, 23, 0, 22, 0, 54, 63, 37, 0, 0, 0, 0] := by decide
example : marks true false true false = [18, 3, 62, 7, 72, 72, 72, 72, 46, 50, 36, 23, 28, 25, 33, 29, 2, 6, 43, 24, 72, 53, 58, 72, 23, 51, 72, 22, 72, 54, 37, 63, 72, 72, 72, 72] := by decide
example : marks true false true true = [18, 3, 62, 7, 0, 0, 0, 0, 46, 50, 36, 23, 28, 25, 33, 29, 2, 6, 43, 24, 72, 53, 58, 0, 23, 51, 0, 22, 0, 54, 37, 63, 0, 0, 0, 0] := by decide
example : marks false true false false = [3, 18, 7, 62, 72, 72, 72, 72, 50, 47, 36, 23, 29, 24, 32, 28, 2, 6, 43, 25, 72, 53, 58, 72, 51, 23, 72, 22, 72, 54, 63, 37, 72, 72, 72, 72] := by decide
example : marks false true false true = [3, 18, 7, 62, 0, 0, 0, 0, 50, 47, 36, 23, 29, 24, 32, 28, 2, 6, 43, 25, 72, 53, 58, 0, 51, 23, 0, 22, 0, 54, 63, 37, 0, 0, 0, 0] := by decide
example : marks false true true false = [3, 18, 7, 62, 72, 72, 72, 72, 47, 50, 36, 23, 29, 25, 32, 28, 2, 6, 43, 24, 72, 53, 58, 72, 23, 51, 72, 22, 72, 54, 37, 63, 72, 72, 72, 72] := by decide
example : marks false true true true = [3, 18, 7, 62, 0, 0, 0, 0, 47, 50, 36, 23, 29, 25, 32, 28, 2, 6, 43, 24, 72, 53, 58, 0, 23, 51, 0, 22, 0, 54, 37, 63, 0, 0, 0, 0] := by decide
example : marks true true false false = [18, 3, 62, 7, 72, 72, 72, 72, 50, 47, 36, 23, 28, 24, 33, 29, 2, 6, 43, 25, 72, 53, 58, 72, 51, 23, 72, 22, 72, 54, 63, 37, 72, 72, 72, 72] := by decide
example : marks true true false true = [18, 3, 62, 7, 0, 0, 0, 0, 50, 47, 36, 23, 28, 24, 33, 29, 2, 6, 43, 25, 72, 53, 58, 0, 51, 23, 0, 22, 0, 54, 63, 37, 0, 0, 0, 0] := by decide
example : marks true true true false = [18, 3, 62, 7, 72, 72, 72, 72, 47, 50, 36, 23, 28, 25, 33, 29, 2, 6, 43, 24, 72, 53, 58, 72, 23, 51, 72, 22, 72, 54, 37, 63, 72, 72, 72, 72] := by decide
example : marks true true true true = [18, 3, 62, 7, 0, 0, 0, 0, 47, 50, 36, 23, 28, 25, 33, 29, 2, 6, 43, 24, 72, 53, 58, 0, 23, 51, 0, 22, 0, 54, 37, 63, 0, 0, 0, 0] := by decide
end MirrorTrial
