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


lemma limits {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    2 ≤ divMax n ∧ divMax n+2 ≤ n := by
  have h3 : 3 ≤ n := by
    by_contra! hi
    exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
  obtain ⟨h1,h2,_,_,he⟩ := factors h3
  have := mt he.mpr hp
  omega


/- Two left passes restore an arbitrary trial hole. The following blank
   is either the boundary or a separator next to an earlier trial hole. -/
def strip (a b : ℤ) : Tape := fun i => decide (0 ≤ i ∧ i ≤ b ∧ i ≠ a)
lemma lowered {p q : ℕ} (hp : 2 ≤ p) :
    atH 14 0 (strip p ((p:ℤ)+q+2)) = pair (p-1) (q+1) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [atH,strip,pair,pairTape,decide_eq_true_eq]
  omega

lemma fromLeft {p q : ℕ} (hp : 2 ≤ p) (hn : ¬ p.Prime) :
    afterBlock p true (pairTape p q) =
      atH 11 ((p:ℤ)-divMax p+2) (ink (strip ((p:ℤ)+1) ((p:ℤ)+q+2)) ((p:ℤ)-divMax p) false) := by
  obtain ⟨h₁,h₂⟩ := limits hp hn
  have he : p ≠ 1 := by omega
  refine Prod.ext (by simp [afterBlock,site,hn,he,atH]) ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [afterBlock,tapeOut,outH,ite_eq_right he,ite_eq_right hn,atH,strip,ink,pairTape]
  split_ifs <;> simp <;> omega

lemma fromRight {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hn : ¬ q.Prime) :
    afterBlock q true (secondTape p q true) =
      atH 11 ((p:ℤ)+2+q-divMax q+2)
        (ink (ink (strip ((p:ℤ)+1) ((p:ℤ)+q+2)) ((p:ℤ)-1) false) ((p:ℤ)+2+q-divMax q) false) := by
  obtain ⟨h₁,h₂⟩ := limits hq hn
  have he : q ≠ 1 := by omega
  have p2 := hp.two_le
  have dp : divMax p = 1 := by simp [divMax,hp.minFac_eq,Nat.div_self hp.pos]
  refine Prod.ext (by simp [afterBlock,site,hn,he,atH]) ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [secondTape,afterBlock,tapeOut,outH,ite_eq_right he,ite_eq_right hn,ite_eq_left hp,
    ite_eq_right hp.ne_one,dp,atH,strip,ink,pairTape]
  split_ifs <;> simp <;> omega

/- The same control program starts on a blank, joins two primes and
   shifts the separator after a composite first block. -/
structure Bridge (T : Table) : Prop where
  c0 : T 2 false = some (false,false,13)
  c1 : T 2 true = some (true,false,2)
  d0 : T 3 false = some (true,true,2)
  d1 : T 3 true = some (true,false,3)
  e0 : T 4 false = some (true,true,11)
  l0 : T 11 false = some (false,true,14)
  l1 : T 11 true = some (false,true,16)
  n0 : T 13 false = some (false,true,11)
  n1 : T 13 true = some (true,true,3)
  o0 : T 14 false = some (true,false,16)
  q0 : T 16 false = some (true,true,17)
  q1 : T 16 true = some (true,false,4)
  r0 : T 17 false = some (false,false,3)
  r1 : T 17 true = some (true,false,17)
theorem restore (i : ℤ) (h : f i = true) :
    ink (ink f i false) i true = f := by
  funext d
  by_cases e : d = i <;> simp [ink,e,h]
namespace Bridge
variable (c : Bridge T)
include c
theorem leave (h : f (-1) = false) (h' : f (-2) = false) :
    goes T (atH 2 (-1) f) (atH 14 0 f) := by
  have v := read c.c0 h
  have v := v.trans (read c.n0 h')
  exact v.trans (read c.l0 h)

theorem refill (i k : ℤ) (hk : k ≤ i) (hf : f i = true)
    (h : ∀ d, k < d → d ≤ i+1 → f d = true) :
    goes T (atH 3 i (ink f i false)) (atH 2 k f) := by
  have v := write c.d0 (show ink f i false i = false by simp [ink]) (restore i hf)
  exact v.more (sweepL c.c1 (k:=k) (by simp;omega) fun d hh hd =>
    h d hd (by simpa using hh))

theorem cover (i x k : ℤ) (hx : i ≤ x) (hk : k ≤ i)
    (h : ∀ d, k < d → d ≤ max x (i+1) → f d = true) (hf : f i = true) :
    goes T (atH 3 x (ink f i false)) (atH 2 k f) := by
  have v := sweepL c.d1 (f:=ink f i false) hx
    (fun d hd hi => by simp [ink,hi.ne',h d (by omega) (by omega)])
  have w := c.refill i k hk hf (fun d h₁ h₂ => h d h₁ (by omega))
  rcases v with e|v
  · rwa [e]
  exact v.trans w

theorem second (i k : ℤ) (hk : k ≤ i-1)
    (h : ∀ d, k < d → d ≤ i+1 → f d = true) (h' : f (i-1) = true) :
    goes T (atH 2 i (ink f i false)) (atH 2 k f) := by
  have v := read c.c0 (show ink f i false i = false by simp [ink])
  have v := v.trans (read c.n1 (by simp [ink,show i+ -1 = i-1 by omega,h']))
  simp only [ite_true,Bool.false_eq_true,ite_false,show i+ -1+1=i by omega] at v
  exact v.trans (c.refill i k (by omega) (h i (by omega) (by omega)) h)

theorem slide (i j : ℤ) (h : i ≤ j) (hf : ∀ d, i ≤ d → d ≤ j → f d = true) :
    moves T (atH 11 i f) (atH 11 j f) := by
  by_cases he : i = j
  · exact .inl (by rw [he])
  have v := write c.l1 (hf i le_rfl h) rfl
  have v := v.trans (read c.q1 (by simp [ink,hf (i+1) (by omega) (by omega)]))
  simp only [ite_true,Bool.false_eq_true,ite_false,show i+1+ -1=i by omega] at v
  have v := v.trans (write c.e0 (by simp [ink]) (restore i (hf i le_rfl h)))
  exact .inr (v.more (slide (i+1) j (by omega) (fun d h₁ h₂ => hf d (by omega) h₂)))
termination_by (j-i).toNat
decreasing_by omega

end Bridge
namespace Bridge
variable (c : Bridge T)
include c

theorem returnGap (i j : ℤ) (hi : 0 ≤ i) (hj : i+2 ≤ j)
    (hz : f (-1) = false) (hz' : f (-2) = false)
    (h : ∀ d, 0 ≤ d → d < j → f d = true) (h0 : f j = false) :
    goes T (atH 17 j (ink f i false)) (atH 14 0 f) := by
  have p := read c.r0 (f:=ink f i false) (i:=j) (by simp [ink,show j ≠ i by omega,h0])
  simp only [Bool.false_eq_true,ite_false] at p
  have p := p.trans (c.cover i (j+ -1) (-1) (by omega) (by omega) (by
    intro d he hu
    exact h d (by omega) (by omega)) (h i hi (by omega)))
  exact p.trans (c.leave hz hz')

theorem leftComp (a b i : ℤ) (hi : 0 ≤ i) (ha : i+2 ≤ a) (hb : a+2 ≤ b) :
    goes T (atH 11 (i+2) (ink (strip (a+1) b) i false)) (atH 14 0 (strip a b)) := by
  have p := c.slide (f:=ink (strip (a+1) b) i false) (i+2) a ha
    (fun d h h' => by simp [ink,strip,show d ≠ i by omega];omega)
  have v := write c.l1 (f:=ink (strip (a+1) b) i false) (i:=a)
    (by simp [ink,strip,show a ≠ i by omega];omega) rfl
  have v := v.trans (write c.q0 (by simp [ink,strip,show a+1 ≠ i by omega])
    (g:=ink (strip a b) i false) (by
      funext d
      apply Bool.eq_iff_iff.mpr
      simp only [ink,strip,ite_true]
      split_ifs <;> simp <;> omega))
  simp only [ite_true] at v
  have v := v.more (sweepL c.r1 (k:=a) (by omega)
    (fun d h h' => by simp [ink,strip,h'.ne',show d ≠ i by omega];omega))
  have v := v.trans (c.returnGap i a hi ha (by simp [strip]) (by simp [strip])
    (fun d h h' => by simp [strip]; omega) (by simp [strip]))
  rcases p with e|p
  · rwa [e]
  exact p.trans v

theorem lower (h : Core T u true true) {p q : ℕ}
    (hp : 2 ≤ p) (hn : ¬p.Prime) :
    goes T (pair p q) (pair (p-1) (q+1)) := by
  have v := h.left (by omega : 1 ≤ p) q
  rw [fromLeft hp hn] at v
  rw [← lowered hp]
  obtain ⟨h₁,h₂⟩ := limits hp hn
  exact v.trans (c.leftComp _ _ _ (by omega) (by omega) (by omega))

theorem suffix (b : ℤ) (_h₀ : f b = false)
    (h₁ : f (b+1) = true) (h₂ : f (b+2) = true) (h₃ : f (b+3) = true) :
    goes T (atH 14 (b+3) (ink (ink f (b+2) false) (b+3) false)) (atH 17 b f) := by
  have v := write c.o0 (f:=ink (ink f (b+2) false) (b+3) false) (i:=b+3)
    (by simp [ink]) (restore (b+3) (by simp [ink,h₃]))
  simp only [Bool.false_eq_true,ite_false,show b+3+ -1=b+2 by omega] at v
  have v := v.trans (write c.q0 (by simp [ink]) (restore (b+2) h₂))
  exact v.more (sweepL c.r1 (by simp;omega) (fun d h h' => by
    simp only [ite_true] at h
    rcases (show d=b+1 ∨ d=b+2 ∨ d=b+3 by omega) with e|e|e
    · exact e.symm ▸ h₁
    · exact e.symm ▸ h₂
    · exact e.symm ▸ h₃))

end Bridge
namespace Bridge
variable (c : Bridge T)
include c

theorem primePath (a b : ℤ) (ha : 2 ≤ a) (hb : a+3 ≤ b) :
    goes T (atH 14 (b+3)
      (ink (ink (ink (ink (strip b (b+3)) (a-1) false) (a+1) false)
        (b+2) false) (b+3) false)) (atH 14 0 (strip b (b+3))) := by
  have h := c.suffix (f:=ink (ink (strip b (b+3)) (a-1) false) (a+1) false) b
    (by simp [ink,strip]) (by simp [ink,strip];omega)
    (by simp [ink,strip];omega) (by simp [ink,strip];omega)
  have h := h.trans (read c.r0 (by simp [ink,strip]))
  simp only [Bool.false_eq_true,ite_false] at h
  have h := h.trans (c.cover (a+1) (b+ -1) (a-1) (by omega) (by omega)
    (fun d h₁ h₂ => by simp [ink,strip];omega) (by simp [ink,strip];omega))
  have h := h.trans (c.second (a-1) (-1) (by omega)
    (fun d h₁ h₂ => by simp [strip];omega) (by simp [strip];omega))
  exact h.trans (c.leave (by simp [strip]) (by simp [strip]))

theorem raise (z : Core T u true true) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    goes T (pair p q) (pair (p+q) 2) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have dp : divMax p = 1 := by simp [divMax,hp.minFac_eq,Nat.div_self hp.pos]
  have dq : divMax q = 1 := by simp [divMax,hq.minFac_eq,Nat.div_self hq.pos]
  refine (z.two hp hq2).trans ?_
  have h := c.primePath p ((p:ℤ)+q+1) (by omega) (by omega)
  convert h using 1
  · refine Prod.ext (by simp [afterBlock,site,hq,hq.ne_one,atH]) ?_
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [afterBlock,secondTape,pairTape,outH,tapeOut,ink,strip,atH,hp,hp.ne_one,hq,hq.ne_one,dp,dq]
    omega
  · refine Prod.ext rfl ?_
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [atH,pair,pairTape,strip]
    omega

end Bridge
def run4 : Tape := fun i => decide (0 ≤ i ∧ i ≤ 3)
namespace Bridge
variable (c : Bridge T)
include c

theorem start4 : goes T (14,fun _ => false) (14,run4) := by
  let f := ink (ink run4 1 false) 0 false
  have h := write c.o0 (f:=fun _ => false) (i:=3) rfl rfl
  have h := h.trans (write c.q0 (by decide) (g:=f) (by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [ink,run4,f]
    omega))
  have h := h.more (sweepL c.r1 (k:=1) (by decide) (fun d hl hu => by
    simp only [ite_true,Bool.false_eq_true,ite_false] at hl
    simp [f,ink,run4]
    omega))
  have h := h.trans (read c.r0 (by decide))
  have h := h.trans (write c.d0 (by decide) (g:=ink run4 1 false)
    (restore 0 (by decide)))
  have h := h.trans (c.second 1 (-1) (by omega)
    (fun d h₁ h₂ => by simp [run4];omega) (by decide))
  have h := h.trans (c.leave (by decide) (by decide))
  convert h using 1
  · refine Prod.ext rfl ?_
    funext i
    rfl
  · refine Prod.ext rfl ?_
    funext i
    simp [atH]

theorem init (h : Core T u true true) : goes T (14,fun _ => false) (pair 2 2) := by
  obtain ⟨t,ht,_,hr⟩ := h.solveBlock 3 run4 (by decide) (by decide)
    (fun i hi hu => by simp [run4];omega) (by decide)
  have hp : (3:ℕ).Prime := by decide
  have hd : divMax 3 = 1 := by simp [divMax,hp.minFac_eq]
  have v : goes T (14,run4) (afterBlock 3 true run4) := ⟨t,ht,hr⟩
  have w := c.suffix (f:=ink (strip 3 6) 0 false) 3 (by decide) (by decide) (by decide) (by decide)
  have w := w.trans (c.returnGap 0 3 (by decide) (by decide) (by decide) (by decide)
    (fun d h₁ h₂ => by simp [strip];omega) (by decide))
  refine (c.start4.trans v).trans ?_
  convert w using 1
  · refine Prod.ext (by simp [afterBlock,site,hp,atH]) ?_
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [afterBlock,tapeOut,outH,run4,hp,hd,atH,ink,strip]
    omega
  · refine Prod.ext rfl ?_
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [atH,pair,pairTape,strip]
    omega
end Bridge

def bridgeTable : Table := fun s b =>
  match s.val with
  | 2 => if b then some (true,false,2) else some (false,false,13)
  | 3 => if b then some (true,false,3) else some (true,true,2)
  | 11 => some (false,true,16)
  | 13 => if b then some (true,true,3) else some (false,true,11)
  | 14 => some (true,false,16)
  | 16 => if b then some (true,false,4) else some (true,true,17)
  | 17 => if b then some (true,false,17) else some (false,false,3)
  | _ => none
def machineE (u : Bool) := install u true true bridgeTable

theorem threePaths (u : Bool) :
    let M := machineE u
    goes M (14,fun _ => false) (pair 2 2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → goes M (pair p q) (pair (p+q) 2)) ∧
    (∀ p q : ℕ, 2 ≤ p → ¬p.Prime → goes M (pair p q) (pair (p-1) (q+1))) ∧
    (∀ q : ℕ, goes M (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep M (halt n) = none) := by
  have b : Bridge (machineE u) := by constructor <;> rfl
  have c : Core (machineE u) u true true := installed _ _ _ _
  exact ⟨b.init c,fun _ _ => b.raise c,fun _ _ => b.lower c,c.unit,c.stop⟩
def solid (n : ℤ) : Tape := fun i => decide (0 ≤ i ∧ i ≤ n)
def solidIn (n : ℤ) := atH 14 0 (solid n)

namespace Bridge
variable (c : Bridge T)
include c
theorem reachesEnd (a i k : ℤ) (hi : i+2 ≤ a) (hk : k ≤ i-1)
    (hf : ∀ d, k < d → d ≤ a+1 → f d = true)
    (hr : f (a+2) = false) (hb : f (i-1) = true) :
    goes T (atH 11 (i+2) (ink (ink f i false) (a+1) false)) (atH 2 k f) := by
  let b := ink f i false
  let g := ink b (a+1) false
  have hx : ∀ d, i+2 ≤ d → d ≤ a → g d = true := by
    intro d h₁ h₂
    simp [g,b,ink,show d ≠ i by omega,show d ≠ a+1 by omega,hf d (by omega) (by omega)]
  have v := write c.l1 (hx a hi le_rfl) rfl
  have v := v.trans (write c.q0 (by simp [g,ink]) (g:=ink b a false) (by
    funext d
    by_cases e : d = a+1
    · subst d
      simp [ink,b,show a+1 ≠ i by omega,hf (a+1) (by omega) (by omega)]
    · simp [ink,e,g]))
  simp only [ite_true,show a+1+1=a+2 by omega] at v
  have v := v.trans (read c.r0 (by simp [ink,b,hr,show a+2 ≠ i by omega]))
  simp only [Bool.false_eq_true,ite_false,show a+2+ -1=a+1 by omega] at v
  have v := v.trans (c.cover a (a+1) i (by omega) (by omega)
    (fun d hl hu => by simp [b,ink,hl.ne',hf d (by omega) (by omega)])
    (by simp [b,ink,show a ≠ i by omega,hf a (by omega) (by omega)]))
  have v := v.trans (c.second i k hk (fun d h₁ h₂ => hf d h₁ (by omega)) hb)
  rcases c.slide (i+2) a hi hx with e|s
  · change goes T (atH 11 (i+2) g) _
    rwa [e]
  exact s.trans v

theorem flatten (p a i : ℤ) (hp : 2 ≤ p) (hi : p+3 ≤ i) (ha : i+2 ≤ a) :
    goes T (atH 11 (i+2)
      (ink (ink (ink (ink (solid (a+1)) (p-1) false) (p+1) false) i false) (a+1) false))
      (solidIn (a+1)) := by
  have v := c.reachesEnd (f:=ink (ink (solid (a+1)) (p-1) false) (p+1) false) a i (p+1) ha
    (by omega) (fun d hl hu => by simp [ink,solid];omega) (by simp [ink,solid])
    (by simp [ink,solid];omega)
  have v := v.trans (c.second (p+1) (p-1) (by omega)
    (fun d hl hu => by simp [ink,solid];omega) (by simp [ink,solid];omega))
  have v := v.trans (c.second (p-1) (-1) (by omega)
    (fun d hl hu => by simp [solid];omega) (by simp [solid];omega))
  exact v.trans (c.leave (by simp [solid]) (by simp [solid]))

theorem rightComposite (z : Core T u true true) {p q : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hn : ¬ q.Prime) :
    goes T (pair p q) (solidIn ((p:ℤ)+q+3)) := by
  obtain ⟨h₁,h₂⟩ := limits hq hn
  have hp2 := hp.two_le
  have dp : divMax p = 1 := by simp [divMax,hp.minFac_eq,Nat.div_self hp.pos]
  refine (z.two hp hq).trans ?_
  have v := c.flatten p ((p:ℤ)+q+2) ((p:ℤ)+q+2-divMax q) (by omega) (by omega) (by omega)
  convert v using 1
  · refine Prod.ext (by simp [afterBlock,site,hn,show q ≠ 1 by omega,atH]) ?_
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [afterBlock,secondTape,pairTape,outH,tapeOut,ink,solid,atH,hp,hp.ne_one,hn,show q ≠ 1 by omega,dp]
    omega
  · rw [show (p:ℤ)+q+2+1=(p:ℤ)+q+3 by omega]

theorem enlarge (z : Core T u true true) {n : ℕ} (hn : 2 ≤ n) (hx : ¬ n.Prime) :
    goes T (solidIn n) (solidIn ((n:ℤ)+1)) := by
  obtain ⟨h₁,h₂⟩ := limits hn hx
  obtain ⟨t,ht,_,hr⟩ := z.solveBlock n (solid n) (by omega) (by simp [solid])
    (fun i hi hu => by simp [solid,hi,hu]) (by simp [solid])
  have e : solidIn n = (14,solid n) := by simp [solidIn,atH]
  have w : goes T (solidIn n) (afterBlock n true (solid n)) := by
    rw [e]
    exact ⟨t,ht,hr⟩
  refine w.trans ?_
  have v := c.reachesEnd (f:=solid ((n:ℤ)+1)) n ((n:ℤ)-divMax n) (-1)
    (by omega) (by omega) (fun d hl hu => by simp [solid];omega)
    (by simp [solid]) (by simp [solid];omega)
  have v := v.trans (c.leave (by simp [solid]) (by simp [solid]))
  convert v using 1
  refine Prod.ext (by simp [afterBlock,site,hx,show n ≠ 1 by omega,atH]) ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [afterBlock,outH,tapeOut,ink,solid,atH,hx,show n ≠ 1 by omega]
  omega
  rfl
end Bridge

theorem runRest {m : ℕ} (h : localRun T x m = some y) (t : ℕ) :
    localRun T x (m+t) = localRun T y t := by
  induction t with
  | zero => exact h
  | succ t ih => exact congrArg (fun a => Option.bind a (localStep T)) ih

theorem afterHalt (h : localStep T y = none) (t : ℕ) :
    localRun T y (t+1) = none := by
  induction t with
  | zero => exact h
  | succ t ih => exact congrArg (fun a => Option.bind a (localStep T)) ih

theorem haltTail (e : goes T x y) (h : localStep T z = none) (f : goes T x z) :
    ∃ t, localRun T y t = some z := by
  obtain ⟨a,_,ea⟩ := e
  obtain ⟨b,_,eb⟩ := f
  by_cases hb : a ≤ b
  · exact ⟨b-a,by rw [← runRest ea,Nat.add_sub_of_le hb,eb]⟩
  have w := runRest eb (a-b-1+1)
  rw [show b+(a-b-1+1) = a by omega,ea,afterHalt h] at w
  contradiction

theorem haltedUnique {u v : Relative} (hu : localStep T u = none) (hv : localStep T v = none)
    {s t : ℕ} (hs : localRun T x s = some u) (ht : localRun T x t = some v) :
    u = v := by
  rcases lt_trichotomy s t with h|h|h
  · have e := runRest hs (t-s-1+1)
    rw [show s+(t-s-1+1)=t by omega, ht,afterHalt hu] at e
    contradiction
  · subst t
    exact Option.some.inj (hs.symm.trans ht)
  · have e := runRest ht (s-t-1+1)
    rw [show t+(s-t-1+1)=s by omega,hs,afterHalt hv] at e
    contradiction

theorem clash {a b y h k : Relative}
    (ha : goes T a y) (hb : goes T b y)
    (hh : localStep T h = none) (hk : localStep T k = none)
    (ea : goes T a h) (eb : goes T b k) : h = k := by
  obtain ⟨n,hn⟩ := haltTail ha hh ea
  obtain ⟨m,hm⟩ := haltTail hb hk eb
  exact haltedUnique hh hk hn hm

theorem forcedDistinct (h : Core T u true true) {q r : ℕ} (hq : q ≠ r)
    (a : goes T (pair 2 q) (pair 1 (q+1))) (b : goes T (pair 2 r) (pair 1 (r+1)))
    (ax : goes T (pair 2 q) x) (bx : goes T (pair 2 r) x) : False := by
  have e := clash ax bx (h.stop (q+1+1)) (h.stop (r+1+1))
    (a.trans (h.unit _)) (b.trans (h.unit _))
  have l := congrArg (fun c : Relative => c.2 (q+1+1)) e
  have m := congrArg (fun c : Relative => c.2 (r+1+1)) e
  replace l := Bool.eq_iff_iff.mp l
  replace m := Bool.eq_iff_iff.mp m
  simp [halt] at l m
  omega

theorem cannotFixRight (h : Core T u true true) (c : Bridge T) :
    ¬ (goes T (pair 2 4) (pair 1 5) ∧ goes T (pair 2 6) (pair 1 7)) := by
  have h₄ : goes T (pair 2 4) (solidIn 9) := c.rightComposite h (by decide) (by decide) (by decide)
  have h₆ : goes T (pair 2 6) (solidIn 11) := c.rightComposite h (by decide) (by decide) (by decide)
  have a : goes T (solidIn 9) (solidIn 10) := c.enlarge h (n:=9) (by decide) (by decide)
  have b : goes T (solidIn 10) (solidIn 11) := c.enlarge h (n:=10) (by decide) (by decide)
  rintro ⟨p,q⟩
  exact forcedDistinct h (q:=4) (r:=6) (by decide) p q ((h₄.trans a).trans b) h₆

theorem excludedE (u : Bool) :
    ¬ (goes (machineE u) (pair 2 4) (pair 1 5) ∧ goes (machineE u) (pair 2 6) (pair 1 7)) := by
  exact cannotFixRight (installed _ _ _ _) (by constructor <;> rfl)

#print axioms Bridge.rightComposite
#print axioms forcedDistinct
#print axioms excludedE

end TwinTrial
