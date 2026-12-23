import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bits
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

variable {k : ℕ} {M : Machine k} {e f h : Fin k}

theorem pair_exit (he : (M e).2 = some (false,true,f))
    (hf : (M f).2 = some (true,true,h)) (q : ℕ) :
    reaches M (pair e 1 q) (output h (q+1)) := by
  refine ⟨2, by decide, ?_⟩
  change (step M (pair e 1 q)).bind (step M) = _
  simp [step,pair,output,he,hf]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem stop_rule (hh : (M h).1 = none) (n : ℕ) :
    step M (output h n) = none := by
  simp [step,output,hh]


def Laws (M : Machine k) (e h : Fin k) :=
  (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (p.Prime ∧ q.Prime → reaches M (pair e p q) (pair e (p+q) 2)) ∧
    (¬(p.Prime ∧ q.Prime) → reaches M (pair e p q) (pair e (p-1) (q+1)))) ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair e 1 q) (output h (q+1))) ∧
  (∀ n : ℕ, step M (output h n) = none)

lemma run_add (M : Machine k) (a : Config k) (s t : ℕ) :
    run M a (s+t) = (run M a s).bind (fun b => run M b t) := by
  induction t with
  | zero =>
    change run M a s = (run M a s).bind Option.some
    simp
  | succ t ih =>
    change (run M a (s+t)).bind (step M) =
      (run M a s).bind (fun b => (run M b t).bind (step M))
    rw [ih, Option.bind_assoc]

lemma thenReach {x y z : Config k}
    (xy : reaches M x y) (yz : reaches M y z) : reaches M x z := by
  obtain ⟨s, hs, es⟩ := xy
  obtain ⟨t, ht, et⟩ := yz
  exact ⟨s+t, by omega, by rw [run_add, es, Option.bind_some]; exact et⟩

def Jump (M : Machine k) (e : Fin k) (p q : ℕ) :=
  reaches M (pair e p q) (pair e (p+q) 2)

def Back (M : Machine k) (e : Fin k) (p q : ℕ) :=
  reaches M (pair e p q) (pair e (p-1) (q+1))

def Rules (M : Machine k) (e : Fin k) :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (p.Prime ∧ q.Prime → Jump M e p q) ∧
    (¬ (p.Prime ∧ q.Prime) → Back M e p q)

def Local (M : Machine k) (e : Fin k) :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → Back M e p q ∨ Jump M e p q

def NonPrime (M : Machine k) (e : Fin k) :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ (p.Prime ∧ q.Prime) → Back M e p q

def Cover (M : Machine k) (e : Fin k) :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a ≤ p ∧ a+b = p+q ∧ Jump M e a b

lemma propagate (loc : Local M e) {a b : ℕ} (ha : 2 ≤ a)
    (j : Jump M e a b) (p q : ℕ) (le : a ≤ p) (hq : 2 ≤ q)
    (he : a+b = p+q) : Jump M e p q := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases hh : a = p+1
    · have h : b = q := by omega
      subst a b
      exact j
    rcases loc (p+1) q (by omega) hq with d | h
    · have h := ih (q+1) (by omega) (by omega) (by omega)
      unfold Jump at h ⊢
      rw [show p + (q+1) = p+1+q by omega] at h
      exact thenReach d h
    exact h

theorem coverage_iff : Rules M e ↔ Local M e ∧ NonPrime M e ∧ Cover M e := by
  constructor
  · intro r
    refine ⟨?_, fun p q hp hq => (r p q hp hq).2, ?_⟩
    · intro p q hp hq
      by_cases h : p.Prime ∧ q.Prime
      · exact .inr ((r p q hp hq).1 h)
      exact .inl ((r p q hp hq).2 h)
    · intro p q hp hq
      exact ⟨p, q, hp.two_le, hq.two_le, le_rfl, rfl,
        (r p q hp.two_le hq.two_le).1 ⟨hp,hq⟩⟩
  rintro ⟨loc, bad, cov⟩ p q hp hq
  refine ⟨?_, bad p q hp hq⟩
  rintro ⟨u,v⟩
  obtain ⟨a,b,ha,_,le,he,j⟩ := cov p q u v
  exact propagate loc ha j p q le hq he

def Ordered (M : Machine k) (e : Fin k) :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → Jump M e p q

theorem ordered_iff : Rules M e ↔ Local M e ∧ NonPrime M e ∧ Ordered M e := by
  constructor
  · intro r
    obtain ⟨l,b,_⟩ := coverage_iff.mp r
    exact ⟨l,b,fun p q hp hq _ => (r p q hp.two_le hq.two_le).1 ⟨hp,hq⟩⟩
  rintro ⟨l,b,j⟩
  refine coverage_iff.mpr ⟨l,b,?_⟩
  intro p q hp hq
  rcases Nat.le_total p q with h | h
  · exact ⟨p,q,hp.two_le,hq.two_le,le_rfl,rfl,j p q hp hq h⟩
  exact ⟨q,p,hq.two_le,hp.two_le,h,Nat.add_comm _ _,j q p hq hp h⟩

theorem ordered_package (T : Machine 18) (entry halt : Fin 18)
    (ne : entry ≠ halt) (boot : reaches T (blank 0) (pair entry 2 2))
    (loc : Local T entry) (bad : NonPrime T entry) (ord : Ordered T entry)
    (exit : ∀ q : ℕ, 2 ≤ q → reaches T (pair entry 1 q) (output halt (q+1)))
    (halted : ∀ n : ℕ, step T (output halt n) = none) :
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
  exact ⟨T,entry,halt,ne,boot,ordered_iff.mpr ⟨loc,bad,ord⟩,exit,halted⟩
end SmallTM
#print axioms SmallTM.coverage_iff
#print axioms SmallTM.ordered_iff
#print axioms SmallTM.ordered_package

