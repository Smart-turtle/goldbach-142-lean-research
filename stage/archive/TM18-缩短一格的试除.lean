import Conjectures.Goldbach.TmShiftedTrialCore
/-
  A shorter trial uses the erased first cell as its left guard.
  The phase contains n cells and the divisibility test reads one bit later.
  The local path representation and factors are from ShiftTrial by Alkaid910.
-/
namespace ShortTrial
open ShiftTrial
structure Core (T : Table) (u j v : Bool) : Prop where
  a0 : T 0 u = some (true,true,0)
  a1 : T 0 (!u) = some (true,true,4)
  b0 : T 1 u = some (false,true,1)
  b1 : T 1 (!u) = some (true,true,15)
  c0 : T 15 v = some (false,true,15)
  c1 : T 15 (!v) = some (true,false,9)
  d0 : T 9 false = some (!v,false,6)
  e0 : T 4 v = some (true,true,16)
  e1 : T 4 (!v) = some (true,true,10)
  f0 : T 5 false = some (false,false,9)
  f1 : T 5 true = some (false,true,5)
  g0 : T 6 false = some (v,false,6)
  g1 : T 6 true = some (!u,false,7)
  h0 : T 7 true = some (u,false,8)
  h1 : T 7 false = some (u,false,7)
  i0 : T 8 false = some (false,true,0)
  i1 : T 8 true = some (true,true,1)
  j1 : T 9 true = some (true,true,10)
  k0 : T 10 false = some (j,true,14)
  k1 : T 10 true = some (false,true,5)
  l0 : T 11 false = none
  l1 : T 11 true = some (true,true,10)
  m0 : T 12 v = some (false,true,12)
  m1 : T 12 (!v) = some (false,true,5)
  n1 : T 13 true = some (true,true,11)
  o1 : T 14 true = some (false,true,13)
  qv : T 16 v = some (false,true,12)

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
def mid' (t z : ℕ) : Bits := true :: Z z (true :: pre t)
def check' (v : Bool) (b a z : ℕ) : C := (4,true :: home z,tail v b a)
def level (u v : Bool) (n d : ℕ) := phase u v (n-d-2) 1 (d-1) 0

namespace Core
variable (h : Core T u j v)
include h
theorem scan (t z b a : ℕ) :
    P T (phase u v (t+1) z b a) (15,mid' t z,tail v b a) (z+2) := by
  have h₁ := P.right h.i1 (by decide) (by intro eq; exact absurd eq (by decide)) (pre t) (seg u z ((!u) :: tail v b a))
  have h₂ := rightScan h.b0 (by decide) (by intro eq; exact absurd eq (by decide)) z (true :: pre t) ((!u) :: tail v b a)
  exact ((h₁.join h₂).join (P.right h.b1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)

theorem backTo (t z b a : ℕ) :
    P T (9,Z b (mid' t z),false::O a [false]) (phase u v t (z+1) b a)
      (b+z+3) := by
  have p := turn h.d0 (by decide) (by intro eq; exact absurd eq (by decide)) (Z b (mid' t z)) (O a [false]) (zl _ _)
  have p := p.join (manyLeft h.g0 (by decide) (by intro eq; exact absurd eq (by decide)) b true (Z z (true :: pre t)) ((!v) :: O a [false]))
  have p := p.join (turn h.g1 (by decide) (by intro eq; exact absurd eq (by decide)) (Z z (true :: pre t)) (tail v b a)
    (by cases z <;> simp [Z,seg]))
  have p := p.join (manyLeft h.h1 (by decide) (by intro eq; exact absurd eq (by decide)) z true (pre t) ((!u)::tail v b a))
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
  have p := (h.scan t z 0 a).join (P.left h.c1 (by decide) (by intro eq; exact absurd eq (by decide)) true (Z z (true::pre t)) (O a [false]))
  have p := p.join (P.right h.j1 (by decide) (by decide) _ _)
  have p := p.join (P.right h.k1 (by decide) (by decide) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by decide) a (false :: mid' t z) [false])
  rw [push] at p
  exact (p.join (h.finishF t z a)).pad (by omega)

theorem test (z b a : ℕ) : P T (phase u v 0 z b a) (check' v b a z) (z+2) := by
  have p := P.right h.i0 (by decide) (by intro eq; exact absurd eq (by decide)) [] (seg u z ((!u)::tail v b a))
  have p := p.join (rightScan h.a0 (by decide) (by intro eq; exact absurd eq (by decide)) z [false] ((!u)::tail v b a))
  exact (p.join (P.right h.a1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by omega)


theorem resetLong (z b a : ℕ) :
    P T (check' v (b+2) a z) (phase u v z 1 (a+b+1) 0) (2*(a+b)+9) := by
  have p := P.right h.e0 (by decide) (by intro eq; exact absurd eq (by decide)) (true :: home z) (seg v (b+1) ((!v)::O a [false]))
  have p := p.join (P.right h.qv (by decide) (by intro eq; exact absurd eq (by decide)) _ (seg v b ((!v)::O a [false])))
  have p := p.join (rightScan h.m0 (by decide) (by intro eq; exact absurd eq (by decide)) b (false :: mid' z 0) ((!v)::O a [false]))
  have p := p.join (P.right h.m1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)
  have p := p.join (rightScan h.f1 (by decide) (by intro eq; exact absurd eq (by decide)) a (Z (b+1) (false :: mid' z 0)) [false])
  rw [seg_add,← Nat.add_assoc,push] at p
  exact (p.join (h.finishF z 0 (a+b+1))).pad (by omega)

theorem resetShort (z a : ℕ) :
    P T (check' v 0 (a+1) z) (phase u v z 1 a 0) (2*a+7) := by
  have p := P.right h.e1 (by decide) (by intro eq; exact absurd eq (by decide)) (true :: home z) (O (a+1) [false])
  have p := p.join (P.right h.k1 (by decide) (by intro eq; exact absurd eq (by decide)) _ (O a [false]))
  have p := p.join (rightScan h.f1 (by decide) (by intro eq; exact absurd eq (by decide)) a (false :: mid' z 0) [false])
  rw [push] at p
  exact (p.join (h.finishF z 0 a)).pad (by omega)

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



theorem checkDivisor {n d : ℕ} (hd : 0 < d) (h2 : 2 ≤ n-d) :
    ∃ b a, b+a+1 = d ∧ (d ∣ n ↔ d ∣ a+2) ∧
      P T (level u v n d) (check' v b a (n-d-1)) (n*(2*n+7)+(n+2)) := by
  obtain ⟨b,a,k,h₁,h₂,p⟩ := h.count d (n-d-2) 1 (d-1) 0 (by omega)
  rw [show 1+(n-d-2) = n-d-1 by omega] at p
  have bound := Nat.mul_le_mul (show n-d-2 ≤ n by omega)
    (show 2*(n-d-1+d)+7 ≤ 2*n+7 by omega)
  refine ⟨b,a,h₁,?_,p.pad (by omega)⟩
  have hm : d ∣ (k+1)*d := dvd_mul_left _ _
  rw [show n = (k+1)*d+(a+2) by rw [Nat.succ_mul]; omega, Nat.dvd_add_right hm]

end Core

def port (j v : Bool) (n : ℕ) : C :=
  if n = 1 then (11,[true,false],[false])
  else if n.Prime then (14,j::home n,[])
  else (16,home (n-divMax n+1),(!v)::O (divMax n-2) [false])

def firstFull (n : ℕ) : C := (13,[false],O n [false])

namespace Core
variable (h : Core T u j v)
include h

theorem whenDivides {n d b a : ℕ} (hn : 3 ≤ n) (hd : d = divMax n)
    (hs : b+a+1 = d) (hm : d ∣ a+2) :
    P T (check' v b a (n-d-1)) (port j v n) 2 := by
  obtain ⟨_,hl,_,_,hp⟩ := factors hn
  have hh := Nat.le_of_dvd (by omega : 0 < a+2) hm
  rw [port,ite_eq_right (by omega : n ≠ 1)]
  by_cases hpr : n.Prime
  · have hd1 := hp.mp hpr
    rw [ite_eq_left hpr,show b = 0 by omega,show a = 0 by omega,show d = 1 by omega]
    have p := P.right h.e1 (by decide) (by intro eq; exact absurd eq (by decide)) (true::home (n-1-1)) [false]
    have p := p.join (P.right h.k0 (by decide) (by intro eq; exact absurd eq (by decide)) _ [])
    rw [show n-1-1 = n-2 by omega] at p
    have e : home n = true :: true :: home (n-2) := by
      conv => lhs; rw [show n=n-2+2 by omega]
      rfl
    rw [e,show n-1-1=n-2 by omega]
    exact p
  · have hne : divMax n ≠ 1 := mt hp.mpr hpr
    have hb : b = 1 := by
      by_contra h
      rw [show a+2 = d+1 by omega,Nat.dvd_add_right (dvd_refl d)] at hm
      exact hne (hd ▸ Nat.eq_one_of_dvd_one hm)
    rw [ite_eq_right hpr,show divMax n-2=a by omega,← hd,hb]
    have e : home (n-d+1) = true :: true :: home (n-d-1) := by
      rw [show n-d+1=n-d-1+2 by omega]
      rfl
    rw [e]
    exact (P.right h.e0 (by decide) (by intro eq; exact absurd eq (by decide)) (true::home (n-d-1)) ((!v)::O a [false])).pad (by decide)

theorem whenMiss {n d b a : ℕ} (_hl : 2 ≤ n-d) (hs : b+a+1 = d) (hm : ¬ d ∣ a+2) :
    P T (check' v b a (n-d-1)) (level u v n (d-1)) (2*d+8) := by
  unfold level
  rw [show n-(d-1)-2=n-d-1 by omega]
  match b with
  | 0 =>
    cases a with
    | zero => exact False.elim (hm (by rw [show d=1 by omega]; exact one_dvd _))
    | succ a =>
      rw [show d-1-1=a by omega]
      exact (h.resetShort (n-d-1) a).pad (by omega)
  | 1 => exact False.elim (hm (by rw [show a+2=d by omega]))
  | b+2 =>
    rw [show d-1-1 = a+b+1 by omega]
    exact (h.resetLong (n-d-1) b a).pad (by omega)

def budget (n : ℕ) := n*(2*n+7)+(n+2)+(2*n+8)

theorem descend {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (lo : divMax n ≤ d) (hi : d+2 ≤ n) :
    P T (level u v n d) (port j v n) (d*budget n) := by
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
    P T (firstFull (n+3)) (phase u v 0 1 n 0) (2*n+10) := by
  have p := P.right h.n1 (by decide) (by intro eq; exact absurd eq (by decide)) [false] (O (n+2) [false])
  have p := p.join (P.right h.l1 (by decide) (by intro eq; exact absurd eq (by decide)) _ (O (n+1) [false]))
  have p := p.join (P.right h.k1 (by decide) (by intro eq; exact absurd eq (by decide)) _ (O n [false]))
  have p := p.join (rightScan h.f1 (by decide) (by intro eq; exact absurd eq (by decide)) n (false::mid' 0 0) [false])
  rw [push] at p
  exact (p.join (h.finishF 0 0 n)).pad (by omega)

theorem route (n : ℕ) (hn : 1 ≤ n) :
    P T (firstFull n) (port j v n) ((n+1)*budget n) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [port,ite_eq_left rfl]
    exact (P.right h.n1 (by decide) (by intro eq; exact absurd eq (by decide)) [false] [false]).pad (by decide)
  | 2 =>
    rw [port,ite_eq_right (by decide : (2:ℕ) ≠ 1),ite_eq_left Nat.prime_two]
    have p := P.right h.n1 (by decide) (by intro eq; exact absurd eq (by decide)) [false] [true,false]
    have p := p.join (P.right h.l1 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)
    exact (p.join (P.right h.k0 (by decide) (by intro eq; exact absurd eq (by decide)) _ _)).pad (by decide)
  | n+3 =>
    have p := h.start n
    have hd := (factors (by omega : 3 ≤ n+3)).2.1
    have q := h.descend (n:=n+3) (by omega) (n+1) (by omega) (by omega)
    rw [level,show n+3-(n+1)-2=0 by omega,show n+1-1=n by omega] at q
    exact (p.join q).pad (by
      rw [show n+3+1=n+1+3 by omega, Nat.add_mul (n+1) 3]
      unfold budget
      omega)

theorem execute (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ (n:ℤ) → f i = true) (hz : f ((n:ℤ)+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*budget n ∧
      run T (14,0,f) t = some (embed f (port j v n)) := by
  have hinit : embed f (14,[],O (n+1) [false]) = (14,0,f) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp only [embed,List.reverse_nil,List.nil_append,fillO,paint]
    split_ifs <;> first | rfl | omega | exact (hf i (by omega) (by omega)).symm |
      rw [show i=(n:ℤ)+1 by omega,hz]
  have p : run T (14,0,f) 1 = some (embed f (firstFull n)) := by
    have e := goR h.o1 f [] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl,hinit] at e
    exact e
  have sz : size (firstFull n) = n+2 := by
    simp only [size,firstFull,lenO,List.length_cons,List.length_nil]
    omega
  obtain ⟨k,hk,he,_⟩ := (h.route n hn).realize f sz
  exact ⟨1+k,by omega,by omega,(addRun p k).trans he⟩
end Core


def site (n : ℕ) : Q := if n = 1 then 11 else if n.Prime then 14 else 16
def addr (n : ℕ) : ℤ :=
  if n = 1 then 2 else if n.Prime then (n:ℤ)+2 else (n:ℤ)-divMax n+2
def tapeOut (n : ℕ) (j v : Bool) (f : Tape) : Tape := fun i =>
  if i = 0 then false
  else if n = 1 then f i
  else if n.Prime then (if i=(n:ℤ)+1 then j else f i)
  else if i=(n:ℤ)-divMax n+2 then !v else f i

theorem readout (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    embed f (port j v n) = (site n,addr n,tapeOut n j v f) := by
  by_cases h1 : n = 1
  · subst n
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change paint f 0 [false,true,false] i = _
    simp only [paint,tapeOut,ite_true]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i = (↑(1:ℕ):ℤ)+1 by omega,hz]
  by_cases hp : n.Prime
  · simp only [port,site,addr,ite_eq_right h1,ite_eq_left hp,embed,home,
      List.length_cons,lenO,List.reverse_cons,List.append_nil,revO]
    refine Prod.ext rfl (Prod.ext (by push_cast; omega) ?_)
    funext i
    simp only [tapeOut,ite_eq_right h1,ite_eq_left hp,paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm
  · have hn' : 3 ≤ n := by
      by_contra! ha
      exact hp ((show (2:ℕ) = n by omega) ▸ Nat.prime_two)
    obtain ⟨hbin,hhigh,_,_,he⟩ := factors hn'
    have hd : divMax n ≠ 1 := mt he.mpr hp
    simp only [port,site,addr,ite_eq_right h1,ite_eq_right hp,embed,home,lenO,revO]
    refine Prod.ext rfl (Prod.ext (by push_cast; omega) ?_)
    funext i
    simp only [tapeOut,ite_eq_right h1,ite_eq_right hp,paint,fillO]
    split_ifs <;> first | rfl | omega | exact (hf _ (by omega) (by omega)).symm |
      rw [show i=(n:ℤ)+1 by omega,hz]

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


theorem Core.solveBlock (h : Core T u j v) (n : ℕ) (f : Tape) (hn : 1 ≤ n)
    (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true) (hz : f (n+1) = false) :
    ∃ t, 0 < t ∧ t ≤ 1+(n+1)*Core.budget n ∧
      localRun T (14,f) t = some (site n,fun i => tapeOut n j v f (i+addr n)) := by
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
  (11,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))

def afterBlock (n : ℕ) (j v : Bool) (f : Tape) : Relative :=
  (site n,fun i => tapeOut n j v f (i+addr n))

theorem Core.left (h : Core T u j v) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    goes T (pair p q) (afterBlock p j v (pairTape p q)) := by
  obtain ⟨t,ht,_,e⟩ := h.solveBlock p (pairTape p q) hp
    (fun i hi hl => by simp [pairTape,hi,hl]) (by simp [pairTape])
  exact ⟨t,ht,e⟩

theorem Core.unit (h : Core T u j v) (q : ℕ) :
    goes T (pair 1 q) (halt (q+1)) := by
  have hj : afterBlock 1 j v (pairTape 1 q) = halt (q+1) := by
    apply Prod.ext
    · rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [halt,afterBlock,addr,tapeOut,pairTape]
    omega
  rw [← hj]
  exact h.left le_rfl q

theorem Core.stop (h : Core T u j v) (m : ℕ) : localStep T (halt m) = none := by
  simp [localStep,halt,h.l0]

def secondTape (p q : ℕ) (j v : Bool) : Tape :=
  (afterBlock p j v (pairTape p q)).2

theorem Core.two (h : Core T u j v) {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    goes T (pair p q) (afterBlock q j v (secondTape p q j v)) := by
  have p2 := hp.two_le
  have he : afterBlock p j v (pairTape p q) = (14,secondTape p q j v) := by
    simp only [secondTape,afterBlock,site,ite_eq_right hp.ne_one,ite_eq_left hp]
  have l := h.left (by omega : 1 ≤ p) q
  rw [he] at l
  have front : ∀ i : ℤ, 0 ≤ i → i ≤ q → secondTape p q j v i = true := by
    intro i hi hu
    simp [secondTape,afterBlock,addr,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  have empty : secondTape p q j v (q+1) = false := by
    simp [secondTape,afterBlock,addr,tapeOut,hp,hp.ne_one,pairTape]
    split_ifs <;> omega
  obtain ⟨t,ht,_,e⟩ := h.solveBlock q (secondTape p q j v) (by omega) front empty
  exact l.trans ⟨t,ht,e⟩

def install (u j v : Bool) (base : Table) : Table := fun s b =>
  match s.val with
  | 0 => if b = u then some (true,true,0) else some (true,true,4)
  | 1 => if b = u then some (false,true,1) else some (true,true,15)
  | 4 => if b = v then some (true,true,16) else some (true,true,10)
  | 5 => if b then some (false,true,5) else some (false,false,9)
  | 6 => if b then some (!u,false,7) else some (v,false,6)
  | 7 => if b then some (u,false,8) else some (u,false,7)
  | 8 => if b then some (true,true,1) else some (false,true,0)
  | 9 => if b then some (true,true,10) else some (!v,false,6)
  | 10 => if b then some (false,true,5) else some (j,true,14)
  | 11 => if b then some (true,true,10) else none
  | 12 => if b = v then some (false,true,12) else some (false,true,5)
  | 13 => if b then some (true,true,11) else base s b
  | 14 => if b then some (false,true,13) else base s b
  | 15 => if b = v then some (false,true,15) else some (true,false,9)
  | 16 => if b = v then some (false,true,12) else base s b
  | _ => base s b

theorem installed (base : Table) (u j v : Bool) : Core (install u j v base) u j v := by
  constructor <;> first | rfl | cases u <;> rfl | cases v <;> rfl

structure Finishes (T : Table) (j v : Bool) (start : Q) : Prop where
  init : goes T (start,fun _ => false) (pair 2 2)
  left : ∀ p q, 2 ≤ p → 2 ≤ q → ¬p.Prime →
    goes T (afterBlock p j v (pairTape p q)) (pair (p-1) (q+1))
  right : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → ¬q.Prime →
    goes T (afterBlock q j v (secondTape p q j v)) (pair (p-1) (q+1))
  both : ∀ p q, 2 ≤ p → 2 ≤ q → p.Prime → q.Prime →
    goes T (afterBlock q j v (secondTape p q j v)) (pair (p+q) 2)

theorem assemble {start : Q} (c : Core T u j v) (r : Finishes T j v start) :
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
end ShortTrial
namespace ShortTM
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


open ShortTrial (Relative localStep localRun goes)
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
    (b : goes T (s,fun _ => false) (ShortTrial.pair 2 2))
    (h : ∀ p q, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → goes T (ShortTrial.pair p q) (ShortTrial.pair (p+q) 2)) ∧
      (¬(Nat.Prime p ∧ Nat.Prime q) → goes T (ShortTrial.pair p q) (ShortTrial.pair (p-1) (q+1))))
    (u : ∀ q, 2 ≤ q → goes T (ShortTrial.pair 1 q) (ShortTrial.halt (q+1)))
    (e : ∀ n, localStep T (ShortTrial.halt n) = none) : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
  refine ⟨table s T,flipQ s 14,flipQ s 11,?_,?_,?_,?_,?_⟩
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
    have h' := one s T (ShortTrial.halt n)
    rw [e] at h'
    exact h'

theorem package {T : ST} {s : State} {u j v : Bool}
    (a : ShortTrial.Core T u j v) (b : ShortTrial.Finishes T j v s) :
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
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ShortTrial.assemble a b
  exact fromTable h₁ h₂ h₃ h₄
end ShortTM
#print axioms ShortTM.fromTable
#print axioms ShortTM.package

#print axioms ShortTrial.installed
#print axioms ShortTrial.Core.solveBlock
#print axioms ShortTrial.Core.two


#print axioms ShortTrial.Core.execute
#print axioms ShortTrial.Core.unit
#print axioms ShortTrial.Core.stop

namespace ShortTrial
private def encodeShort (x : Option (Bool × Bool × Fin 18)) : Nat :=
  match x with
  | none => 72
  | some (b,r,i) => 4*i.val + (if r then 2 else 0) + (if b then 1 else 0)
private def marks (u j v b : Bool) := (List.finRange 18).flatMap fun q =>
  [false,true].map fun a => encodeShort (install u j v (fun _ _ => if b then some (false,false,0) else none) q a)
example : marks false false false true = [3, 19, 6, 63, 0, 0, 0, 0, 67, 43, 36, 22, 24, 29, 28, 32, 2, 7, 25, 43, 58, 22, 72, 43, 50, 22, 0, 47, 0, 54, 62, 37, 50, 0, 0, 0] := by decide
example : marks false false false false = [3, 19, 6, 63, 72, 72, 72, 72, 67, 43, 36, 22, 24, 29, 28, 32, 2, 7, 25, 43, 58, 22, 72, 43, 50, 22, 72, 47, 72, 54, 62, 37, 50, 72, 72, 72] := by decide
example : marks false false true true = [3, 19, 6, 63, 0, 0, 0, 0, 43, 67, 36, 22, 25, 29, 28, 32, 2, 7, 24, 43, 58, 22, 72, 43, 22, 50, 0, 47, 0, 54, 37, 62, 0, 50, 0, 0] := by decide
example : marks false false true false = [3, 19, 6, 63, 72, 72, 72, 72, 43, 67, 36, 22, 25, 29, 28, 32, 2, 7, 24, 43, 58, 22, 72, 43, 22, 50, 72, 47, 72, 54, 37, 62, 72, 50, 72, 72] := by decide
example : marks false true false true = [3, 19, 6, 63, 0, 0, 0, 0, 67, 43, 36, 22, 24, 29, 28, 32, 2, 7, 25, 43, 59, 22, 72, 43, 50, 22, 0, 47, 0, 54, 62, 37, 50, 0, 0, 0] := by decide
example : marks false true false false = [3, 19, 6, 63, 72, 72, 72, 72, 67, 43, 36, 22, 24, 29, 28, 32, 2, 7, 25, 43, 59, 22, 72, 43, 50, 22, 72, 47, 72, 54, 62, 37, 50, 72, 72, 72] := by decide
example : marks false true true true = [3, 19, 6, 63, 0, 0, 0, 0, 43, 67, 36, 22, 25, 29, 28, 32, 2, 7, 24, 43, 59, 22, 72, 43, 22, 50, 0, 47, 0, 54, 37, 62, 0, 50, 0, 0] := by decide
example : marks false true true false = [3, 19, 6, 63, 72, 72, 72, 72, 43, 67, 36, 22, 25, 29, 28, 32, 2, 7, 24, 43, 59, 22, 72, 43, 22, 50, 72, 47, 72, 54, 37, 62, 72, 50, 72, 72] := by decide
example : marks true false false true = [19, 3, 63, 6, 0, 0, 0, 0, 67, 43, 36, 22, 24, 28, 29, 33, 2, 7, 25, 43, 58, 22, 72, 43, 50, 22, 0, 47, 0, 54, 62, 37, 50, 0, 0, 0] := by decide
example : marks true false false false = [19, 3, 63, 6, 72, 72, 72, 72, 67, 43, 36, 22, 24, 28, 29, 33, 2, 7, 25, 43, 58, 22, 72, 43, 50, 22, 72, 47, 72, 54, 62, 37, 50, 72, 72, 72] := by decide
example : marks true false true true = [19, 3, 63, 6, 0, 0, 0, 0, 43, 67, 36, 22, 25, 28, 29, 33, 2, 7, 24, 43, 58, 22, 72, 43, 22, 50, 0, 47, 0, 54, 37, 62, 0, 50, 0, 0] := by decide
example : marks true false true false = [19, 3, 63, 6, 72, 72, 72, 72, 43, 67, 36, 22, 25, 28, 29, 33, 2, 7, 24, 43, 58, 22, 72, 43, 22, 50, 72, 47, 72, 54, 37, 62, 72, 50, 72, 72] := by decide
example : marks true true false true = [19, 3, 63, 6, 0, 0, 0, 0, 67, 43, 36, 22, 24, 28, 29, 33, 2, 7, 25, 43, 59, 22, 72, 43, 50, 22, 0, 47, 0, 54, 62, 37, 50, 0, 0, 0] := by decide
example : marks true true false false = [19, 3, 63, 6, 72, 72, 72, 72, 67, 43, 36, 22, 24, 28, 29, 33, 2, 7, 25, 43, 59, 22, 72, 43, 50, 22, 72, 47, 72, 54, 62, 37, 50, 72, 72, 72] := by decide
example : marks true true true true = [19, 3, 63, 6, 0, 0, 0, 0, 43, 67, 36, 22, 25, 28, 29, 33, 2, 7, 24, 43, 59, 22, 72, 43, 22, 50, 0, 47, 0, 54, 37, 62, 0, 50, 0, 0] := by decide
example : marks true true true false = [19, 3, 63, 6, 72, 72, 72, 72, 43, 67, 36, 22, 25, 28, 29, 33, 2, 7, 24, 43, 59, 22, 72, 43, 22, 50, 72, 47, 72, 54, 37, 62, 72, 50, 72, 72] := by decide
end ShortTrial
