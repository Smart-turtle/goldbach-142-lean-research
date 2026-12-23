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

lemma after_stop {d : Config k} (hd : step M d = none) (s : ℕ) :
    run M d (s+1) = none := by
  rw [Nat.add_comm, run_add]
  have he : run M d 1 = none := hd
  rw [he]
  rfl

lemma concat {a b c : Config k} (hab : reaches M a b) (hbc : reaches M b c) :
    reaches M a c := by
  obtain ⟨s,hp,hs⟩ := hab
  obtain ⟨t,_,ht⟩ := hbc
  exact ⟨s+t, by omega, by rw [run_add,hs]; exact ht⟩

lemma remaining {a b d : Config k} {s t : ℕ} (hs : run M a s = some d)
    (hd : step M d = none) (ht : run M a t = some b) :
    t ≤ s ∧ run M b (s-t) = some d := by
  have hl : t ≤ s := by
    by_contra! hlt
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ t by omega)
    rw [hu, Nat.add_assoc, run_add, hs, Option.bind_some, Nat.add_comm 1,
      after_stop hd] at ht
    contradiction
  have h := hs
  rw [show s=t+(s-t) by omega, run_add, ht] at h
  exact ⟨hl,h⟩

abbrev Packed (k : ℕ) := Fin k × ℕ × ℕ

def unpack (x : Packed k) : Config k :=
  (x.1, fun i => match i with
    | .ofNat j => x.2.2.testBit j
    | .negSucc j => x.2.1.testBit j)

def shift (x : Packed k) (m : Move k) : Packed k :=
  let l := x.2.1
  let r := x.2.2
  if m.2.1 then (m.2.2, Nat.bit m.1 l, r / 2)
  else (m.2.2, l / 2, Nat.bit (l.testBit 0) (Nat.bit m.1 (r / 2)))

def codePair (e : Fin k) (p q : ℕ) : Packed k :=
  (e, 0, (2^(p+1)-1) ||| ((2^(q+1)-1) <<< (p+2)))

theorem unpack_pair (p q : ℕ) : unpack (codePair e p q) = pair e p q := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  cases i <;> simp [unpack, codePair, pair, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_or] <;> omega

lemma unpack_shift (x : Packed k) (m : Move k) :
    unpack (shift x m) = (m.2.2, fun i : ℤ =>
        let j := i + (if m.2.1 then (1 : ℤ) else -1)
        if j = 0 then m.1 else (unpack x).2 j) := by
  rcases x with ⟨q,l,r⟩
  rcases m with ⟨w,b,s⟩
  cases b <;> apply Prod.ext
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      match j with
      | 0 => exact Nat.testBit_bit_zero _ _
      | 1 => exact (Nat.testBit_bit_succ _ _ _).trans (Nat.testBit_bit_zero _ _)
      | j+2 =>
        have hj : Int.ofNat (j+2) + (-1) = Int.ofNat (j+1) := by
          change ((j+2 : ℕ) : ℤ) - 1 = ((j+1 : ℕ) : ℤ)
          omega
        have ne : Int.ofNat (j+1) ≠ 0 := by
          change ((j+1 : ℕ) : ℤ) ≠ 0
          omega
        change (Nat.bit (l.testBit 0) (Nat.bit w (r / 2))).testBit (j+2) =
          (if Int.ofNat (j+2) + (-1) = 0 then w else (unpack (k:=k) (q,l,r)).2 (Int.ofNat (j+2) + (-1)))
        rw [hj, ite_eq_right ne, Nat.testBit_bit_succ, Nat.testBit_bit_succ]
        exact (Nat.testBit_succ r j).symm
    | negSucc j =>
      have hj : Int.negSucc j + (-1) = Int.negSucc (j+1) := by omega
      simp [unpack, shift, hj, Nat.testBit_succ]
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      exact (Nat.testBit_succ r j).symm
    | negSucc j =>
      match j with
      | 0 => exact Nat.testBit_bit_zero _ _
      | j+1 =>
        have hj : Int.negSucc (j+1) + 1 = Int.negSucc j := by omega
        simp [unpack, shift, hj, Nat.testBit_bit_succ]
def readCell (M : Machine k) (s : Fin k) (v : Bool) :=
  if v then (M s).2 else (M s).1

def Extends (M base : Machine k) : Prop :=
  ∀ (s : Fin k) (v : Bool) (u : Move k), readCell base s v = some u → readCell M s v = some u

def tinyStep (base : Machine k) (x : Packed k) : Option (Packed k) :=
  (readCell base x.1 (x.2.2.testBit 0)).map (shift x)

def trace (base : Machine k) (x : Packed k) (n : ℕ) : Option (Packed k) :=
  Nat.rec (motive := fun _ => Option (Packed k)) (some x)
    (fun _ prev => prev.bind (tinyStep base)) n

lemma step_ext {base : Machine k} (he : Extends M base) {x y : Packed k}
    (h : tinyStep base x = some y) : step M (unpack x) = some (unpack y) := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  have h' := he _ _ _ hd
  change (readCell M x.1 (x.2.2.testBit 0)).map _ = _
  rw [h', Option.map_some, unpack_shift]

theorem trace_ext {base : Machine k} (he : Extends M base) {x y : Packed k} {n : ℕ}
    (ht : trace base x n = some y) : run M (unpack x) n = some (unpack y) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at ht
    cases ht
    rfl
  | succ n ih =>
    change (trace base x n).bind _ = _ at ht
    change (run M (unpack x) n).bind _ = _
    cases hv : trace base x n with
    | none => rw [hv] at ht; contradiction
    | some w =>
      rw [hv] at ht
      rw [ih hv]
      exact step_ext he ht



-- This condition does not rule out other entry visits on the way to a successor.
def NoMark (M : Machine k) (c : Config k) : Prop :=
  ∀ t, ∃ d, run M c t = some d ∧ d.2 0 = false

theorem live_pair (H : Laws M e h) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {c : Config k} {t : ℕ} (hr : run M (pair e p q) t = some c)
    (hn : NoMark M c) : False := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    rcases eq_or_lt_of_le hp with h1|h2
    · subst p
      obtain ⟨u,_,hu⟩ := H.2.1 q hq
      have ht := remaining hu (H.2.2 _) hr
      obtain ⟨d,hd,_⟩ := hn (u-t+1)
      rw [run_add, ht.2] at hd
      change step M (output h (q+1)) = some d at hd
      rw [H.2.2 _] at hd
      contradiction
    have go : ∀ a b, 1 ≤ a → 2 ≤ b →
        reaches M (pair e p q) (pair e a b) → False := by
      rintro a b ha hb ⟨s,hpos,hs⟩
      by_cases hts : t ≤ s
      · obtain ⟨d,hd,hm⟩ := hn (s-t)
        have eq : run M (pair e p q) (t+(s-t)) = some d := by
          rw [run_add, hr]
          exact hd
        rw [Nat.add_sub_of_le hts, hs] at eq
        have hh := Option.some.inj eq
        subst d
        simp [pair] at hm
      · have eq : run M (pair e p q) (s+(t-s)) = some c := by
          rw [Nat.add_sub_of_le (by omega : s ≤ t)]
          exact hr
        rw [run_add,hs] at eq
        exact ih (t-s) (by omega) ha hb eq
    by_cases hpq : p.Prime ∧ q.Prime
    · exact go (p+q) 2 (by omega) le_rfl ((H.1 p q h2 hq).1 hpq)
    · exact go (p-1) (q+1) (by omega) (by omega) ((H.1 p q h2 hq).2 hpq)

def GoesRight (M : Machine k) (S : Fin k → Prop) :=
  ∀ s, S s → ∃ w u, (M s).1 = some (w,true,u) ∧ S u

lemma drift_forever {S : Fin k → Prop} (hs : GoesRight M S)
    {z : Fin k} (hz : S z) (l : ℕ) : NoMark M (unpack (z,l,0)) := by
  intro t
  induction t generalizing z l with
  | zero =>
    refine ⟨unpack (z,l,0),rfl,?_⟩
    simp [unpack]
  | succ t ih =>
    obtain ⟨w,u,hu,hS⟩ := hs z hz
    have hs' : step M (unpack (z,l,0)) = some (unpack (u,Nat.bit w l,0)) := by
      apply step_ext (base := M) (fun _ _ _ h => h)
      simp [tinyStep,readCell,hu,shift]
    obtain ⟨d,hd,hm⟩ := ih hS (Nat.bit w l)
    refine ⟨d,?_,hm⟩
    rw [Nat.add_comm,run_add]
    have h1 : run M (unpack (z,l,0)) 1 = some (unpack (u,Nat.bit w l,0)) := hs'
    rw [h1]
    exact hd

theorem guard_right {S : Fin k → Prop} {base : Machine k} (he : Extends M base)
    (hs : GoesRight base S) {z : Fin k} (hz : S z)
    {p q n l : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ht : trace base (codePair e p q) n = some (z,l,0)) : ¬ Laws M e h := by
  have hsm : GoesRight M S := by
    intro s h'
    obtain ⟨w,u,hu,hS⟩ := hs s h'
    exact ⟨w,u,he s false _ hu,hS⟩
  have hr := trace_ext he ht
  rw [unpack_pair] at hr
  exact fun H => live_pair H hp hq hr (drift_forever hsm hz l)

-- Only the 14 transitions visited by the prefix and rightwards loop are fixed.
def sweep14 (i : Fin 18) : Row 18 :=
  match i.val with
  | 1 => (none, some (false, false, 5))
  | 2 => (some (false, false, 1), some (true, true, 4))
  | 3 => (some (false, false, 2), none)
  | 4 => (none, some (false, true, 3))
  | 5 => (some (true, false, 6), none)
  | 6 => (some (false, true, 7), none)
  | 7 => (some (false, true, 8), some (true, true, 7))
  | 8 => (some (false, false, 12), none)
  | 12 => (some (true, true, 14), none)
  | 13 => (some (false, true, 14), none)
  | 14 => (some (true, true, 13), some (false, true, 2))
  | _ => (none, none)

theorem sweep14_excluded (T : Machine 18) (hT : Extends T sweep14) (stop : Fin 18) :
    ¬ Laws T 14 stop := by
  have tr : trace sweep14 (codePair 14 2 2) 26 = some (14,59,0) := by decide
  have hs : GoesRight sweep14 (fun s => s = 14 ∨ s = 13) := by
    rintro _ (rfl|rfl)
    · exact ⟨true,13,rfl,Or.inr rfl⟩
    · exact ⟨false,14,rfl,Or.inl rfl⟩
  exact guard_right hT hs (Or.inl rfl) (by decide) (by decide) tr

-- Five cells of the shifted S5 template, numbering A = 0 through R = 17.
def sweep5 (i : Fin 18) : Row 18 :=
  match i.val with
  | 3 => (some (true, true, 14), none)
  | 4 => (none, some (true, true, 3))
  | 9 => (none, some (true, true, 4))
  | 14 => (some (false, true, 14), some (false, true, 9))
  | _ => (none, none)

theorem sweep5_excluded (T : Machine 18) (hT : Extends T sweep5) (stop : Fin 18) :
    ¬ Laws T 14 stop := by
  have tr : trace sweep5 (codePair 14 2 2) 8 = some (14,119,0) := by decide
  have hs : GoesRight sweep5 (fun s => s = 14) := by
    rintro _ rfl
    exact ⟨false,14,rfl,rfl⟩
  exact guard_right hT hs rfl (by decide) (by decide) tr

end SmallTM
#print axioms SmallTM.live_pair
#print axioms SmallTM.sweep5_excluded
#print axioms SmallTM.sweep14_excluded
