import Conjectures.Goldbach.TmShiftedTrialCore

/- The relative-head version of the machine and a partial transfer table.
   ShiftTrial supplies the types of the state, tape and table.
   Nothing is assumed about the remaining entries of the table. -/
namespace AscCtrl
open ShiftTrial
abbrev Relative := Q × Tape
def localStep (T : Table) (x : Relative) : Option Relative :=
  (T x.1 (x.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s, fun i => if i+d=0 then b else x.2 (i+d))
def localRun (T : Table) (x : Relative) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option Relative) (some x)
    (fun _ z => z.bind (localStep T)) n

variable {T : Table}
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
  (2,fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n:ℤ))))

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


structure Rules (T : Table) : Prop where
  a0 : T 0 false = some (true,false,10)
  a1 : T 0 true = some (true,false,0)
  c0 : T 2 false = none
  c1 : T 2 true = some (true,true,3)
  d0 : T 3 false = some (false,true,14)
  d1 : T 3 true = some (false,false,4)
  e0 : T 4 false = some (true,true,15)
  j0 : T 9 false = some (true,false,16)
  j1 : T 9 true = some (true,true,2)
  k0 : T 10 false = some (true,true,15)
  n0 : T 13 false = some (false,false,0)
  n1 : T 13 true = some (false,false,14)
  o0 : T 14 false = some (true,true,9)
  o1 : T 14 true = some (false,true,9)
  p0 : T 15 false = some (true,true,16)
  p1 : T 15 true = some (true,true,15)
  q0 : T 16 false = some (false,false,17)
  q1 : T 16 true = some (true,false,13)
  r0 : T 17 false = some (false,true,3)
  r1 : T 17 true = some (true,false,17)
lemma again {j : ℤ} (hs : T s a = some (b,r,t)) (hi : f i = a)
    (hd : i + (if r then 1 else -1) = j) :
    goes T (atH s i f) (atH t j (ink f i b)) := by
  subst j
  exact write hs hi rfl

lemma look {j : ℤ} (hs : T s a = some (a,r,t)) (hi : f i = a)
    (hd : i + (if r then 1 else -1) = j) :
    goes T (atH s i f) (atH t j f) := by
  subst j
  exact read hs hi

lemma moves.follow (p : moves T x y) (q : goes T y z) : goes T x z := by
  rcases p with rfl|p
  exact q
  exact p.trans q

def gap (i : ℤ) (f : Tape) := ink (ink f i true) (i-1) false
def span1 (f : Tape) (a b : ℤ) := ∀ d, a ≤ d → d ≤ b → f d = true

namespace Rules
variable (c : Rules T)
include c

/-- The right scanner moves an isolated separator one cell left. -/
theorem shift (i : ℤ) (l : f (i-1) = true) (z : f i = false) (h : f (i+1) = true) :
    goes T (atH 15 i f) (atH 17 (i-2) (gap i f)) := by
  have u := again c.p0 z (j:=i+1) rfl
  have u := u.trans (look c.q1 (by simp [ink,h]) (j:=i) (by simp))
  have u := u.trans (again c.n1 (by simp [ink]) (j:=i-1) (by simp; omega))
  have u := u.trans (again c.o1 (by simp [ink,l]) (j:=i) (by simp))
  have u := u.trans (again c.j0 (by simp [ink]) (j:=i-1) (by simp; omega))
  have u := u.trans (look c.q0 (by simp [ink]) (j:=i-2) (by simp; omega))
  convert u using 2
  funext d
  simp only [gap,ink]
  split_ifs <;> first | rfl | omega

/-- A blank followed by at least two ones survives a left pass. -/
theorem bridge (i : ℤ) (z : f i = false) (h : f (i+1) = true) (g : f (i+2) = true) :
    goes T (atH 17 i f) (atH 17 (i-1) f) := by
  have u := look c.r0 z (j:=i+1) rfl
  have u := u.trans (again c.d1 h (j:=i) (by simp))
  have u := u.trans (again c.e0 (by simp [ink,z]) (j:=i+1) rfl)
  have u := u.trans (c.shift (i+1) (by simp [ink]) (by simp [ink]) (by
    rw [show i+1+1 = i+2 by omega]; simp [ink,g]))
  rw [show i+1-2=i-1 by omega] at u
  convert u using 2
  funext d
  simp only [gap,ink]
  split_ifs <;> first | rfl | omega | (subst d; simp_all)

/-- The right scanner extends a run if the next two cells are blank. -/
theorem extend (i : ℤ) (z : f i = false) (h : f (i+1) = false) :
    goes T (atH 15 i f) (atH 17 i (ink f i true)) := by
  have u := again c.p0 z (j:=i+1) rfl
  exact u.trans (look c.q0 (by simp [ink,h]) (by simp))

theorem single (i : ℤ) (z : f i = false) (h : f (i+1) = true) (g : f (i+2) = false) :
    goes T (atH 17 i f) (atH 17 (i+1) (ink f i true)) := by
  have u := look c.r0 z (j:=i+1) rfl
  have u := u.trans (again c.d1 h (j:=i) (by simp))
  have u := u.trans (again c.e0 (by simp [ink,z]) (j:=i+1) rfl)
  have u := u.trans (c.extend (i+1) (by simp [ink]) (by
    rw [show i+1+1 = i+2 by omega]; simp [ink,g]))
  convert u using 2
  funext d
  simp only [ink]
  split_ifs <;> first | rfl | omega | (subst d; simp_all)

theorem edge (i : ℤ) (z : f i = false) (h : f (i+1) = false) :
    goes T (atH 17 i f) (atH 14 (i+2) f) := by
  exact (look c.r0 z (j:=i+1) rfl).trans (look c.d0 h (by simp; omega))
theorem home (a j : ℤ) (h : a-1 ≤ j) (ha : f (a-1) = false)
    (hb : f (a-2) = false) (hn : f a = true) (ht : f (a+1) = true)
    (hs : span1 f a j) : goes T (atH 17 j f) (atH 14 a f) := by
  have u := sweepL c.r1 h (fun d hd h' => hs d (by omega) hd)
  have u := u.follow (c.bridge (a-1) ha (by simpa) (by rwa [show a-1+2=a+1 by omega]))
  rw [show a-1-1=a-2 by omega] at u
  have u := u.trans (c.edge (a-2) hb (by rwa [show a-2+1=a-1 by omega]))
  rwa [show a-2+2=a by omega] at u

/-- K repairs a trial mark, then P traverses its suffix. -/
theorem repair (i j : ℤ) (h : i < j) (hh : span1 f i (j-1)) :
    goes T (atH 10 i (ink f i false)) (atH 15 j f) := by
  have u := write c.k0 (f:=ink f i false) (i:=i) (g:=f) (by simp [ink]) (by
    funext d
    by_cases a : d = i
    · simp [a,ink,hh i le_rfl (by omega)]
    · simp [a,ink])
  exact u.more (sweepR c.p1 (by simp; omega) (fun d h₁ h₂ =>
    hh d (by simp at h₁; omega) (by omega)))

def lane (a b z : ℤ) : Tape := fun j => decide (a ≤ j ∧ j ≤ z ∧ j ≠ b)

/-- The separator moves and the head returns to the left. -/
theorem toLeft (a b z : ℤ) (h : a+3 ≤ b) (k : b < z) :
    goes T (atH 15 b (lane a b z)) (atH 14 a (lane a (b-1) z)) := by
  have u := c.shift b (f:=lane a b z) (by simp [lane]; omega)
    (by simp [lane]) (by simp [lane]; omega)
  have v : gap b (lane a b z) = lane a (b-1) z := by
    funext d
    simp only [gap,ink,lane]
    split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;>
      constructor <;> intro <;> first | exact True.intro | contradiction | omega
  rw [v] at u
  refine u.trans (c.home _ _ (by omega) ?_ ?_ ?_ ?_ ?_)
  all_goals simp [lane,span1]
  all_goals (intros; omega)

theorem lcomp (a i b z : ℤ) (h : a+3 ≤ b) (k : b < z) (l : a ≤ i) (r : i < b) :
    goes T (atH 10 i (ink (lane a b z) i false)) (atH 14 a (lane a (b-1) z)) := by
  refine (c.repair i b r ?_).trans (c.toLeft a b z h k)
  intro d hd he
  simp [lane]; omega

theorem rcomp (a i b z : ℤ) (h : a+2 ≤ b) (k : b+2 ≤ z) (l : b < i) (r : i ≤ z) :
    goes T (atH 10 i (ink (lane a b z) i false)) (atH 14 a (lane a b (z+1))) := by
  have u := c.repair (f:=lane a b z) i (z+1) (by omega)
    (by intro d hd he; simp [lane]; omega)
  have u := u.trans (c.extend _ (by simp [lane]) (by simp [lane]; omega))
  have v : ink (lane a b z) (z+1) true = lane a b (z+1) := by
    funext d
    simp only [ink,lane]
    split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;>
      constructor <;> intro <;> first | exact True.intro | omega
  rw [v] at u
  have u := u.more (sweepL c.r1 (k:=b) (by omega) (by intro d hd he; simp [lane]; omega))
  have u := u.trans (c.bridge b (by simp [lane]) (by simp [lane]; omega) (by simp [lane]; omega))
  refine u.trans (c.home _ _ (by omega) ?_ ?_ ?_ ?_ ?_)
  all_goals simp [lane,span1]
  all_goals (intros; omega)

def open2 (a b z : ℤ) : Tape := ink (lane a b z) (b+1) false

/-- In particular, a=b is permitted. That endpoint is used by the blank run. -/
theorem primes (a b z : ℤ) (h : a ≤ b) (k : b+2 ≤ z) :
    goes T (atH 14 (z+2) (open2 a b z)) (atH 14 a (lane a z (z+3))) := by
  have u := again (i:=z+2) (f:=open2 a b z) c.o0
    (by simp [open2,ink,lane]) (j:=z+3) (by simp; omega)
  have u := u.trans (again c.j0 (by simp [open2,ink,lane]) (j:=z+2) (by simp; omega))
  have u := u.trans (look c.q1 (by simp [ink]) (j:=z+1) (by simp; omega))
  have u := u.trans (look c.n0 (by simp [ink,open2,lane]) (j:=z) (by simp))
  have u := u.more (sweepL c.a1 (k:=b+1) (by omega) (by
    intro d hx hy
    simp only [ink,open2,lane]
    split_ifs <;> first | rfl | omega | (simp; omega)))
  have u := u.trans (again c.a0 (by
    simp only [ink,open2]; split_ifs <;> first | rfl | omega) (j:=b) (by simp))
  have eq : ink (ink (ink (open2 a b z) (z+2) true) (z+3) true) (b+1) true =
      ink (lane a (z+1) (z+3)) b false := by
    funext d
    simp only [ink,open2,lane]
    split_ifs <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> first | exact True.intro | contradiction | omega)
  rw [eq] at u
  have v := u.trans (c.lcomp a b (z+1) (z+3) (by omega) (by omega) h (by omega))
  rwa [show z+1-1=z by omega] at v

/-- Two ordinary data paths give the entire empty-tape startup. -/
theorem blank : goes T (0,fun _ => false) (pair 2 2) := by
  let t : Tape := fun _ => false
  have u := again (i:=0) (f:=t) c.a0 rfl (j:=-1) (by decide)
  have u := u.trans (again c.k0 (by simp [ink,t]) (j:=0) (by decide))
  have u := u.trans (look c.p1 (by simp [ink]) (j:=1) (by decide))
  have u := u.trans (c.extend 1 (by decide +kernel) (by decide +kernel))
  have u := u.trans (c.home (-1) 1 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d h k; simp only [ink,t]; split_ifs <;> first | rfl | omega))
  have u := u.trans (again c.o1 (by decide +kernel) (j:=0) (by decide))
  have u := u.trans (look c.j1 (by decide +kernel) (j:=1) (by decide))
  have u := u.trans (look c.c1 (by decide +kernel) (j:=2) (by decide))
  have u := u.trans (look c.d0 (by decide +kernel) (j:=3) (by decide))
  have v : ink (ink (ink (ink t 0 true) (-1) true) 1 true) (-1) false =
      open2 (-2) (-2) 1 := by
    funext d; simp only [open2,ink,lane,t]
    split_ifs <;> first | rfl | omega | (simp; omega)
  rw [v] at u
  have u := u.trans (c.primes (-2) (-2) 1 le_rfl (by decide))
  have e : atH 14 (-2) (lane (-2) 1 (1+3)) = pair 2 2 := by
    unfold pair atH
    simp only [Prod.mk.injEq, true_and]
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [lane,pairTape]
    omega
  rw [e] at u
  simpa [atH,t] using u

theorem unitInput (q : ℕ) : goes T (pair 1 q) (halt (q+1)) := by
  have u := again (i:=0) (f:=pairTape 1 q) c.o1 (by simp [pairTape]) (j:=1) (by decide)
  have u := u.trans (look c.j1 (by simp [ink,pairTape]) (j:=2) (by decide))
  have h : atH 2 2 (ink (pairTape 1 q) 0 false) = halt (q+1) := by
    unfold atH halt
    simp only [Prod.mk.injEq, true_and]
    funext d
    simp only [pairTape,ink]
    split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  rwa [h,show atH 14 0 (pairTape 1 q) = pair 1 q by simp [pair,atH]] at u

theorem halted (n : ℕ) : localStep T (halt n) = none := by
  simp [localStep,halt,c.c0]


/-- The counting module may choose its own mark anywhere in the failed block. -/
def Trials (T : Table) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    let z := (p:ℤ)+q+2
    let b := (p:ℤ)+1
    (p.Prime ∧ q.Prime →
      goes T (pair p q) (atH 14 (z+2) (open2 1 b z))) ∧
    (¬p.Prime → ∃ i : ℤ, 0 ≤ i ∧ i < b ∧
      goes T (pair p q) (atH 10 i (ink (lane 0 b z) i false))) ∧
    (p.Prime → ¬q.Prime → ∃ i : ℤ, b < i ∧ i ≤ z ∧
      goes T (pair p q) (atH 10 i (ink (lane 1 b z) i false)))

omit c in
theorem normal (a b z : ℤ) (p q : ℕ) (hb : b=a+p+1) (hz : z=b+q+1) :
    atH 14 a (lane a b z) = pair p q := by
  simp only [atH,pair,Prod.mk.injEq,true_and]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [lane,pairTape,decide_eq_true_eq]
  constructor <;> intro <;> omega

theorem package (trial : Trials T) :
    goes T (0,fun _ => false) (pair 2 2) ∧
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → goes T (pair p q) (pair (p+q) 2)) ∧
      (¬(p.Prime ∧ q.Prime) → goes T (pair p q) (pair (p-1) (q+1)))) ∧
    (∀ q, 2 ≤ q → goes T (pair 1 q) (halt (q+1))) ∧
    (∀ n, localStep T (halt n) = none) := by
  refine ⟨c.blank,?_,fun q _ => c.unitInput q,c.halted⟩
  intro p q hp hq
  obtain ⟨u,l,r⟩ := trial p q hp hq
  let b := (p:ℤ)+1
  let z := (p:ℤ)+q+2
  constructor
  · intro pos
    have w := (u pos).trans (c.primes 1 b z (by dsimp [b]; omega) (by dsimp [z,b]; omega))
    rwa [normal 1 z (z+3) (p+q) 2 (by dsimp [z]; omega) (by omega)] at w
  · intro neg
    by_cases e : p.Prime
    · obtain ⟨i,h₁,h₂,f⟩ := r e (fun s => neg ⟨e,s⟩)
      have w := f.trans (c.rcomp 1 i b z (by dsimp [b]; omega) (by dsimp [b,z]; omega) h₁ h₂)
      rwa [normal 1 b (z+1) (p-1) (q+1) (by dsimp [b]; omega) (by dsimp [z,b]; omega)] at w
    · obtain ⟨i,h₁,h₂,f⟩ := l e
      have w := f.trans (c.lcomp 0 i b z (by dsimp [b]; omega) (by dsimp [b,z]; omega) h₁ h₂)
      rwa [normal 0 (b-1) z (p-1) (q+1) (by dsimp [b]; omega) (by dsimp [z,b]; omega)] at w


end Rules
end AscCtrl
#print axioms AscCtrl.Rules.shift
#print axioms AscCtrl.Rules.bridge
#print axioms AscCtrl.Rules.single
#print axioms AscCtrl.Rules.edge
#print axioms AscCtrl.Rules.lcomp
#print axioms AscCtrl.Rules.rcomp
#print axioms AscCtrl.Rules.primes
#print axioms AscCtrl.Rules.blank
#print axioms AscCtrl.Rules.unitInput
#print axioms AscCtrl.Rules.package
