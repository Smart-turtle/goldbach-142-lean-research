import Conjectures.Goldbach.TmShiftedTrialCore

/- A time bound for two requests made of the very same binary table.
   Absolute coordinates are used only to state the requested head positions.
   The transition in step is the head-relative transition of the challenge. -/
namespace LimitedPair
open ShiftTrial

def setAt (a : Tape) (x : ℤ) (b : Bool) : Tape :=
  fun j => if j = x then b else a j
def view (q : Q) (x : ℤ) (a : Tape) : Q × Tape := (q, fun i => a (i + x))
def step (T : Table) (u : Q × Tape) : Option (Q × Tape) :=
  (T u.1 (u.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s, fun i => if i+d=0 then b else u.2 (i+d))
def run (T : Table) (u : Q × Tape) : ℕ → Option (Q × Tape) :=
  Nat.rec (motive := fun _ => Option (Q × Tape)) (some u)
    (fun _ v => v.bind (step T))

def Walk (T : Table) : ℕ → Q → ℤ → Tape → Q → ℤ → Tape → Prop
  | 0, q, x, a, q', y, b => q = q' ∧ x = y ∧ a = b
  | t+1, q, x, a, q', y, b =>
    ∃ w r s, T q (a x) = some (w,r,s) ∧
      Walk T t s (x + if r then 1 else -1) (setAt a x w) q' y b

variable {T : Table} {x y i c : ℤ} {t u : ℕ} {q p r : Q} {a b f g : Tape}

lemma run_succ (T : Table) (s : Q × Tape) (n : ℕ) :
    run T s (n+1) = (step T s).bind (fun h => run T h n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change (run T s (n+1)).bind (step T) = _
    rw [ih]
    cases step T s <;> rfl

theorem Walk.run_eq (h : Walk T t q x a p y f) :
    run T (view q x a) t = some (view p y f) := by
  induction t generalizing q x a with
  | zero =>
    rw [Walk] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  | succ t ih =>
    rw [Walk] at h
    obtain ⟨w,d,s,e,k⟩ := h
    have hh : step T (view q x a) =
        some (view s (x + if d then 1 else -1) (setAt a x w)) := by
      simp only [step,view,zero_add,e,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
      funext j
      simp only [setAt]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    rw [run_succ,hh]
    exact ih k

lemma Walk.bound (h : Walk T t q x a p y f) : x ≤ y+t ∧ y ≤ x+t := by
  induction t generalizing q x a with
  | zero => rw [Walk] at h; omega
  | succ t ih =>
    rw [Walk] at h
    obtain ⟨w,d,s,_,k⟩ := h
    have := ih k
    split_ifs at this <;> omega

lemma Walk.untouched (h : Walk T t q x a p y f)
    (hi : x + y + t < 2*i) : a i = f i := by
  induction t generalizing q x a with
  | zero => rw [Walk] at h; rw [h.2.2]
  | succ t ih =>
    have hx := h.bound
    rw [Walk] at h
    obtain ⟨w,d,s,_,k⟩ := h
    have hh := ih k (by split_ifs <;> omega)
    simpa [setAt,show i ≠ x by omega] using hh

theorem ordered (h : Walk T t q x a p y f) (k : Walk T u q x b r y g)
    (le : t ≤ u) (agree : ∀ j, j < c → a j = b j)
    (far : x+y+t < 2*c) (inside : i < c)
    (late : 2*y+u < 2*i+t) : f i = g i := by
  induction t generalizing u q x a b with
  | zero =>
    rw [Walk] at h
    obtain ⟨_,rfl,rfl⟩ := h
    exact (agree i inside).trans (k.untouched (by omega))
  | succ t ih =>
    have bd := h.bound
    cases u with
    | zero => omega
    | succ u =>
      rw [Walk] at h k
      obtain ⟨w,d,s,h₁,h₂⟩ := h
      obtain ⟨w',d',s',k₁,k₂⟩ := k
      rw [agree x (by omega), k₁] at h₁
      cases h₁
      apply ih h₂ k₂ (by omega) _ _ (by omega)
      · intro j hj
        simp only [setAt,agree j hj]
      · split_ifs <;> omega

theorem same_cell (h : Walk T t q x a p y f) (k : Walk T u q x b r y g)
    (agree : ∀ j, j < c → a j = b j) (inside : i < c) {B : ℕ}
    (ht : t ≤ B) (hu : u ≤ B)
    (far : x+y+B < 2*c) (late : 3*y+B < 2*i+x) : f i = g i := by
  have := h.bound
  have := k.bound
  rcases le_total t u with le|le
  · exact ordered h k le agree (by omega) inside (by omega)
  · exact (ordered k h le (fun j hj => (agree j hj).symm) (by omega) inside (by omega)).symm

def bits (n : ℕ) : Tape := fun j => if 0 ≤ j then n.testBit j.toNat else false

def blocked (a b f g : ℕ) : Prop :=
  ∀ (M : Table) (q p r : Q) (t u : ℕ), t ≤ 23 → u ≤ 23 →
    Walk M t q 26 (bits a) p 13 (bits f) →
    Walk M u q 26 (bits b) r 13 (bits g) → False

theorem byBit {a b f g : ℕ} (i : ℤ) (hi : i = 20 ∨ i = 21)
    (inc : ∀ j : Fin 33, a.testBit j.val = b.testBit j.val)
    (out : bits f i ≠ bits g i) : blocked a b f g := by
  intro M q p r t u ht hu h k
  apply out
  apply same_cell (c:=33) h k _ (by omega) ht hu (by omega) (by omega)
  intro j hj
  by_cases hj0 : 0 ≤ j
  · simp only [bits,ite_eq_left hj0]
    exact inc ⟨j.toNat,by omega⟩
  · simp [bits,hj0]

theorem four :
    blocked 562949946080256 128841677824 562949951323136 128849017856 ∧
    blocked 281474969369600 128841677824 281474975661056 128849017856 ∧
    blocked 562949948177408 128843774976 562949951323136 128849017856 ∧
    blocked 281474971466752 128843774976 281474975661056 128849017856 :=
  ⟨byBit 21 (by decide) (by decide) (by decide),
   byBit 20 (by decide) (by decide) (by decide),
   byBit 21 (by decide) (by decide) (by decide),
   byBit 20 (by decide) (by decide) (by decide)⟩

#print axioms Walk.run_eq
#print axioms same_cell
#print axioms four
end LimitedPair
