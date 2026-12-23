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

lemma output_unique {i j : ℕ} (he : output h i = output h j) : i = j := by
  have hi := congrArg (fun a : Config k => a.2 (i:ℤ)) he
  have hj := congrArg (fun a : Config k => a.2 (j:ℤ)) he
  simp [output] at hi hj
  omega

theorem halt_index (H : Laws M e h) {p q t j : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ht : run M (pair e p q) t = some (output h j)) :
    p+q ≤ j ∧ (p+q) % 2 = j % 2 := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    rcases eq_or_lt_of_le hp with he|he
    · subst p
      obtain ⟨u,_,hu⟩ := H.2.1 _ hq
      obtain ⟨_,hrem⟩ := remaining ht (H.2.2 _) hu
      cases hf : t-u with
      | zero =>
        rw [hf] at hrem
        have he : output h (q+1) = output h j := Option.some.inj hrem
        have := output_unique he
        omega
      | succ r =>
        rw [hf,after_stop (H.2.2 _)] at hrem
        contradiction
    obtain ⟨h1,h2⟩ := H.1 p q he hq
    by_cases hpr : p.Prime ∧ q.Prime
    · obtain ⟨u,hu,hr⟩ := h1 hpr
      obtain ⟨_,hrem⟩ := remaining ht (H.2.2 _) hr
      have hw := ih (t-u) (by omega) (p := p+q) (q := 2) (by omega) le_rfl hrem
      omega
    · obtain ⟨u,hu,hr⟩ := h2 hpr
      obtain ⟨_,hrem⟩ := remaining ht (H.2.2 _) hr
      have hw := ih (t-u) (by omega) (p := p-1) (q := q+1) (by omega) (by omega) hrem
      omega

lemma terminate_below (H : Laws M e h) {S : ℕ} (hS : ¬ (S-2).Prime)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hs : p+q ≤ S) (ho : (S-(p+q)) % 2 = 0)
    (hodd : (p+q) % 2 = 1) : ∃ j, reaches M (pair e p q) (output h j) := by
  induction hg : S-(p+q) using Nat.strong_induction_on generalizing p q with
  | ind g ih =>
    induction p using Nat.strong_induction_on generalizing q with
    | ind p ip =>
      rcases eq_or_lt_of_le hp with he|he
      · subst p
        exact ⟨_, H.2.1 _ hq⟩
      obtain ⟨h1,h2⟩ := H.1 p q he hq
      by_cases hpr : p.Prime ∧ q.Prime
      · have hl : p+q < S := by
          by_contra! hx
          rcases hpr.1.eq_two_or_odd with hp2|hp2
          · exact hS ((show q = S-2 by omega) ▸ hpr.2)
          rcases hpr.2.eq_two_or_odd with hq2|hq2
          · exact hS ((show p = S-2 by omega) ▸ hpr.1)
          omega
        obtain ⟨j,hj⟩ := ih (S-(p+q+2)) (by omega) (p := p+q) (q := 2)
          (by omega) le_rfl (by omega) (by omega) (by omega) rfl
        exact ⟨j,concat (h1 hpr) hj⟩
      · obtain ⟨j,hj⟩ := ip (p-1) (by omega) (q := q+1) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨j,concat (h2 hpr) hj⟩

lemma odd_terminates (H : Laws M e h) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ho : (p+q) % 2 = 1) : ∃ j, reaches M (pair e p q) (output h j) := by
  apply terminate_below H (S := 6*(p+q)+5) _ hp hq (by omega) (by omega) ho
  intro hpr
  have hd : 3 ∣ 6*(p+q)+5-2 := by omega
  rw [Nat.dvd_prime hpr] at hd
  omega

theorem no_parity_collision (H : Laws M e h) {p q a b s t : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (ho : (p+q) % 2 = 1) (he : (a+b) % 2 = 0)
    {c : Config k} (hu : run M (pair e p q) s = some c)
    (hv : run M (pair e a b) t = some c) : False := by
  obtain ⟨j,u,_,hfin⟩ := odd_terminates H hp hq ho
  obtain ⟨_,hrem⟩ := remaining hfin (H.2.2 _) hu
  have h' : run M (pair e a b) (t+(u-s)) = some (output h j) := by
    rw [run_add,hv]
    exact hrem
  have h1 := halt_index H hp hq hfin
  have h2 := halt_index H ha hb h'
  omega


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

theorem packed_collision {base : Machine k} (he : Extends M base)
    {p q a b s t : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (ho : (p+q) % 2 = 1) (hev : (a+b) % 2 = 0)
    {y : Packed k}
    (hu : trace base (codePair e p q) s = some y)
    (hv : trace base (codePair e a b) t = some y) : ¬ Laws M e h := by
  have u := trace_ext he hu
  have v := trace_ext he hv
  rw [unpack_pair] at u v
  exact fun hL => no_parity_collision hL hp hq ha hb ho hev u v
-- Transition labels follow the mirrored CM convention A=0, ..., R=17.
-- The 32 assigned cells coincide with a relabelling of Restoring.T
-- from the research notes in CGandGameEngineLearner/goldbach-proofs PR 10349.
-- The other four cells are left completely unrestricted by Extends.
def partial32 (i : Fin 18) : Row 18 :=
  match i.val with
  | 0 => (some (false, false, 1), some (true, true, 12))
  | 1 => (some (true, false, 1), some (false, false, 2))
  | 2 => (some (true, false, 3), some (true, false, 2))
  | 3 => (some (false, true, 7), some (false, true, 4))
  | 4 => (some (true, true, 5), some (true, true, 4))
  | 5 => (some (true, false, 0), some (false, true, 5))
  | 6 => (some (false, false, 0), some (false, true, 6))
  | 7 => (some (false, true, 8), some (true, true, 7))
  | 8 => (some (true, true, 13), some (true, true, 9))
  | 9 => (some (false, true, 6), some (false, true, 9))
  | 10 => (some (false, false, 16), some (false, true, 0))
  | 11 => (none, some (true, true, 11))
  | 12 => (none, some (false, true, 6))
  | 13 => (some (false, true, 10), some (false, false, 15))
  | 14 => (some (true, false, 13), some (true, false, 14))
  | 15 => (some (true, false, 16), some (true, false, 15))
  | 16 => (some (true, false, 14), some (true, false, 11))
  | _ => (none, none)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma odd_trace : trace partial32 (codePair 10 7 2) 334 = some (11,63,118) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma even_trace : trace partial32 (codePair 10 8 2) 174 = some (11,63,118) := by
  decide +kernel

theorem no_completion32 (T : Machine 18) (hT : Extends T partial32) (stop : Fin 18) :
    ¬ Laws T 10 stop :=
  packed_collision hT (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) odd_trace even_trace


end SmallTM
#print axioms SmallTM.no_completion32
