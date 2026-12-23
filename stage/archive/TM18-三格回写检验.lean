import Conjectures.Goldbach.TmShiftedTrialCore

/- The relative-head version of the machine and a partial transfer table.
   ShiftTrial supplies the types of the state, tape and table.
   Nothing is assumed about the remaining entries of the table. -/
namespace BoxControl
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

/-- The end head can be outside of the three cells. A read from an
    unspecified cell makes the check fail, even if the outside tape is blank. -/
abbrev Word := Option Bool × Option Bool × Option Bool
abbrev Window := Q × ℤ × Word
def get (w : Word) (i : ℤ) : Option Bool :=
  if i=0 then w.1 else if i=1 then w.2.1 else if i=2 then w.2.2 else none
def put (w : Word) (i : ℤ) (b : Bool) : Word :=
  if i=0 then (some b,w.2) else if i=1 then (w.1,some b,w.2.2)
  else (w.1,w.2.1,some b)
def applyWord (f : Tape) (a : ℤ) (w : Word) : Tape :=
  fun j => (get w (j-a)).getD (f j)

def next (T : Table) (x : Window) : Option Window := do
  let u ← get x.2.2 x.2.1
  let y ← T x.1 u
  return (y.2.2,x.2.1+(if y.2.1 then 1 else -1),put x.2.2 x.2.1 y.1)
def test (T : Table) : ℕ → Window → Option Window
  | 0, x => some x
  | n+1, x => (next T x).bind (test T n)
def embed (f : Tape) (a : ℤ) (x : Window) : Relative :=
  atH x.1 (a+x.2.1) (applyWord f a x.2.2)
lemma put_ok {w : Word} {a : ℤ} (e : get w i = some b) (v : Bool) :
    ink (applyWord f a w) (a+i) v = applyWord f a (put w i v) := by
  funext j
  have u : i = 0 ∨ i = 1 ∨ i = 2 := by
    by_contra! h
    simp [get,h.1,h.2.1,h.2.2] at e
  rcases u with rfl|rfl|rfl <;>
    simp [ink,applyWord,get,put] <;> split_ifs <;> first | rfl | omega

lemma local_ok {x y : Window} {a : ℤ} (e : next T x = some y) :
    goes T (embed f a x) (embed f a y) := by
  rcases x with ⟨q,i,w⟩
  cases d : get w i with
  | none => simp [next,d] at e
  | some b =>
    cases h : T q b with
    | none => simp [next,d,h] at e
    | some m =>
      obtain ⟨v,r,s⟩ := m
      simp [next,d,h] at e
      subst y
      have eq : applyWord f a w (a+i) = b := by simp [applyWord,d]
      unfold embed
      have u := write h eq (put_ok d v)
      simpa only [add_assoc] using u

theorem lift {x y : Window} {a : ℤ} {n : ℕ} (hn : 0 < n) (e : test T n x = some y) :
    goes T (embed f a x) (embed f a y) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [test] at e
    cases d : next T x with
    | none => simp [d] at e
    | some z =>
      rw [d,Option.bind_some] at e
      have u : goes T (embed f a x) (embed f a z) := local_ok d
      cases n with
      | zero => simp [test] at e; subst y; exact u
      | succ n => exact u.trans (ih (by omega) e)

def two (x y : Bool) : Word := (some x,some y,none)
def three (x y z : Bool) : Word := (some x,some y,some z)
lemma two_read {a : ℤ} {x y : Bool} (u : f a = x) (v : f (a+1) = y) :
    applyWord f a (two x y) = f := by
  funext j
  simp [applyWord,get,two]
  split_ifs <;> first | rfl | omega | exact u.symm.trans (congrArg f (by omega)) | exact v.symm.trans (congrArg f (by omega))
lemma three_read {a : ℤ} {x y z : Bool} (u : f a = x) (v : f (a+1) = y) (w : f (a+2) = z) :
    applyWord f a (three x y z) = f := by
  funext j
  simp [applyWord,get,three]
  split_ifs <;> first | rfl | omega | exact u.symm.trans (congrArg f (by omega)) | exact v.symm.trans (congrArg f (by omega)) | exact w.symm.trans (congrArg f (by omega))

def accepts (T : Table) (x y : Window) := ∃ n, 0 < n ∧ test T n x = some y
structure Rules (T : Table) : Prop where
  a0 : T 0 false = some (true,false,10)
  a1 : T 0 true = some (true,false,0)
  c0 : T 2 false = none
  c1 : T 2 true = some (true,true,3)
  d0 : T 3 false = some (false,true,14)
  j1 : T 9 true = some (true,true,2)
  k0 : T 10 false = some (true,true,15)
  o1 : T 14 true = some (false,true,9)
  p1 : T 15 true = some (true,true,15)
  r1 : T 17 true = some (true,false,17)
  slide : accepts T (15,1,three true false true) (17,-1,three false true true)
  grow : accepts T (15,0,two false false) (17,0,two true false)
  walk : accepts T (17,0,three false true true) (17,-1,three false true true)
  enter : accepts T (17,0,two false false) (14,2,two false false)
  expand : accepts T (14,1,three false false false) (0,-1,three false true true)
namespace Rules
variable (c : Rules T)
include c

theorem shift (i : ℤ) (l : f (i-1) = true) (z : f i = false) (h : f (i+1) = true) :
    goes T (atH 15 i f) (atH 17 (i-2) (gap i f)) := by
  obtain ⟨_,p,e⟩ := c.slide
  have u := lift (f:=f) (a:=i-1) p e
  have v : applyWord f (i-1) (three false true true) = gap i f := by
    funext j
    simp only [applyWord,three,get,ink,gap]
    split_ifs <;> first | rfl | omega | (rw [show j=i+1 by omega,h]; rfl)
  have m : applyWord f (i-1) (three true false true) = f :=
    three_read l (by simpa using z) (by rw [show i-1+2=i+1 by omega]; exact h)
  simpa only [embed,m,
    v,sub_add_cancel,show i-1+ -1=i-2 by omega] using u

theorem bridge (i : ℤ) (z : f i = false) (h : f (i+1) = true) (g : f (i+2) = true) :
    goes T (atH 17 i f) (atH 17 (i-1) f) := by
  obtain ⟨_,p,e⟩ := c.walk
  simpa only [embed,three_read z h g,add_zero,show i + -1=i-1 by omega] using lift (f:=f) (a:=i) p e
theorem extend (i : ℤ) (z : f i = false) (h : f (i+1) = false) :
    goes T (atH 15 i f) (atH 17 i (ink f i true)) := by
  obtain ⟨_,p,e⟩ := c.grow
  have v : applyWord f i (two true false) = ink f i true := by
    funext j
    simp only [applyWord,two,get,ink]
    split_ifs <;> first | rfl | omega | (rw [show j=i+1 by omega,h]; rfl)
  simpa only [embed,two_read z h,v,add_zero] using lift (f:=f) (a:=i) p e
theorem edge (i : ℤ) (z : f i = false) (h : f (i+1) = false) :
    goes T (atH 17 i f) (atH 14 (i+2) f) := by
  obtain ⟨_,p,e⟩ := c.enter
  simpa only [embed,two_read z h,add_zero] using lift (f:=f) (a:=i) p e
theorem append (i : ℤ) (z : f (i+1) = false) (h : f (i+2) = false) (g : f (i+3) = false) :
    goes T (atH 14 (i+2) f) (atH 0 i (ink (ink f (i+2) true) (i+3) true)) := by
  obtain ⟨_,p,e⟩ := c.expand
  have v : applyWord f (i+1) (three false true true) = ink (ink f (i+2) true) (i+3) true := by
    funext j
    simp only [applyWord,get,three,ink]
    split_ifs <;> first | rfl | omega | (rw [show j=i+1 by omega,z]; rfl)
  have m : applyWord f (i+1) (three false false false) = f :=
    three_read z (by rwa [show i+1+1=i+2 by omega]) (by rwa [show i+1+2=i+3 by omega])
  simpa only [embed,m,v,show i+1+1=i+2 by omega,show i+1+ -1=i by omega] using lift (f:=f) (a:=i+1) p e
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
  have u := c.append (f:=open2 a b z) z
    (by simp [open2,ink,lane]) (by simp [open2,ink,lane]) (by simp [open2,ink,lane])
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
end BoxControl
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


open BoxControl (Relative localStep localRun goes)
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
    (b : goes T (s,fun _ => false) (BoxControl.pair 2 2))
    (h : ∀ p q, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → goes T (BoxControl.pair p q) (BoxControl.pair (p+q) 2)) ∧
      (¬(Nat.Prime p ∧ Nat.Prime q) → goes T (BoxControl.pair p q) (BoxControl.pair (p-1) (q+1))))
    (u : ∀ q, 2 ≤ q → goes T (BoxControl.pair 1 q) (BoxControl.halt (q+1)))
    (e : ∀ n, localStep T (BoxControl.halt n) = none) : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
  refine ⟨table s T,flipQ s 14,flipQ s 2,?_,?_,?_,?_,?_⟩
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
    have h' := one s T (BoxControl.halt n)
    rw [e] at h'
    exact h'

theorem compile {T : ST} (c : BoxControl.Rules T) (a : BoxControl.Rules.Trials T) :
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
  obtain ⟨b,h,u,e⟩ := c.package a
  exact fromTable b h u e
end SmallTM

#print axioms BoxControl.lift
#print axioms BoxControl.Rules.package
#print axioms SmallTM.compile
namespace BoxControl
open ShiftTrial
/-- Two concrete implementations. Only the controller slots are fixed. -/
def install (b : Bool) (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (b,false,4)
  | 4, false => if b then some (false,false,17) else some (true,true,15)
  | 9, false => some (true,false,16)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 13, false => some (false,false,0)
  | 13, true => some (false,false,14)
  | 14, false => some (true,true,9)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,16)
  | 15, true => some (true,true,15)
  | 16, false => some (false,false,17)
  | 16, true => some (true,false,13)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked (b : Bool) (t : Table) : Rules (install b t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · cases b
    · exact ⟨9,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
end BoxControl
#print axioms BoxControl.checked


namespace SmallControllers
open ShiftTrial BoxControl
def table0 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,0)
  | 1, true => some (false,false,17)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (false,false,10)
  | 4, false => some (false,false,17)
  | 4, true => some (true,false,10)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 10, true => some (true,false,1)
  | 14, false => some (true,true,0)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,4)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked0 (t : Table) : BoxControl.Rules (table0 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨7,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked0

def table1 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,17)
  | 1, true => some (true,false,4)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (true,false,1)
  | 4, false => some (false,false,0)
  | 4, true => some (false,false,14)
  | 9, false => some (true,false,1)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 14, false => some (true,true,9)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked1 (t : Table) : BoxControl.Rules (table1 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked1

def table2 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,17)
  | 1, true => some (true,false,4)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (false,false,10)
  | 4, false => some (false,false,0)
  | 4, true => some (false,false,14)
  | 9, false => some (true,false,1)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 14, false => some (true,true,9)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked2 (t : Table) : BoxControl.Rules (table2 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨9,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked2

def table3 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,17)
  | 1, true => some (true,false,10)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (true,false,1)
  | 4, false => some (false,false,0)
  | 4, true => some (false,true,3)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 10, true => some (true,false,4)
  | 14, false => some (true,true,0)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked3 (t : Table) : BoxControl.Rules (table3 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked3

def table4 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,17)
  | 1, true => some (true,false,10)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (true,false,1)
  | 4, false => some (false,false,0)
  | 4, true => some (false,false,17)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 10, true => some (true,false,4)
  | 14, false => some (true,true,0)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked4 (t : Table) : BoxControl.Rules (table4 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked4

def table5 (t : Table) : Table := fun q x =>
  match q.val, x with
  | 0, false => some (true,false,10)
  | 0, true => some (true,false,0)
  | 1, false => some (false,false,17)
  | 1, true => some (true,false,10)
  | 2, false => none
  | 2, true => some (true,true,3)
  | 3, false => some (false,true,14)
  | 3, true => some (true,false,1)
  | 4, false => some (false,false,0)
  | 4, true => some (false,true,17)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 10, true => some (true,false,4)
  | 14, false => some (true,true,0)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x
theorem checked5 (t : Table) : BoxControl.Rules (table5 t) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
#print axioms checked5

end SmallControllers
