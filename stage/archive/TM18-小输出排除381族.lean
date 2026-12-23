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

theorem no_small_exit (H : Laws M e h) {p q r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : 2 ≤ r) (hs : r ≤ p+q)
    (ht : run M (pair e p q) t = some (pair e 1 r)) : False := by
  obtain ⟨s,_,h₁⟩ := H.2.1 _ hr
  have ended : run M (pair e p q) (t+s) = some (output h (r+1)) := by
    rw [run_add, ht, Option.bind_some]
    exact h₁
  obtain ⟨n,_,hn⟩ := (H.1 p q hp.two_le hq.two_le).1 ⟨hp,hq⟩
  obtain ⟨_,rest⟩ := remaining ended (H.2.2 _) hn
  have hh := (halt_index H (by omega) (by decide) rest).1
  omega

theorem excluded (base : Machine k) (he : Extends M base) {p q r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : 2 ≤ r) (hs : r ≤ p+q)
    (ht : trace base (codePair e p q) t = some (codePair e 1 r)) :
    ¬ Laws M e h := by
  intro H
  have a := trace_ext he ht
  rw [unpack_pair,unpack_pair] at a
  exact no_small_exit H hp hq hr hs a

-- Each seven-bit field is 4 * state + 2 * right + write.
-- A field above 71 leaves the transition completely unrestricted.
def field (c i : ℕ) : Option (Move 18) :=
  let v := (c >>> (7*i)) % 128
  if h : v < 72 then
    some (v.testBit 0,v.testBit 1,⟨v/4, by omega⟩)
  else none

def expand (c : ℕ) (i : Fin 18) : Row 18 :=
  (field c (2*i.val), field c (2*i.val+1))

def follows (p : ℕ × ℕ) : Bool :=
  decide (trace (expand p.1) (codePair 14 2 7) p.2 = some (codePair 14 1 8))

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

def part0 : List (ℕ × ℕ) := [
  (0x229140e7f1937f52aa07ffffd3bf1707fffffffffffffdab18ae87fffffffff,67),
  (0x229140e7f1937f52abffffffd3bf1707fffffffffffffda858ae87ff81fffff,67),
  (0x229140e7f1937ffffe07f5a513bf1707fffffffffffeabfb15ee87fffffffff,63),
  (0x229140e7f1937ffffffff5a513bf1707ffffffe07ffeabf995ee87fffffffff,63),
  (0x229140e7f1937ffffffff5a513bf1707fffffffffffeabf855ee87ff81fffff,63),
  (0x229140e7f1937f04aa07ffffd3bf1707fffffffffffffdab18ae87fffffc0a9,69),
  (0x229140e7f1937f04abffffffd3bf1707fffffffffffffda858ae87ff81fc0a9,69),
  (0x229140e7f1937ffffffab5a553bf1707ffffffffff28cff855ce87ff81fffff,61),
  (0x229140e7f1937f81fffff5a553bf17056fffe8cf7f53fffb530e87fffffffff,63),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8cf7f53fffb130e87fffffffff,63),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8ffff53fcf3120e87fffffffff,63),
  (0x229140e7f1937ffffff825a553bf1707ffffffffff28cff855ce87ff81fffa9,63)]
lemma part0Checked : part0.all follows = true := by decide +kernel

def part12 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffff9a5a553bf1707ffffffffa928cff855ce87ff81fffff,63),
  (0x229140e7f1937ffffffff5a553bf17056fffe8cf7f53fff8530e87ff81fffff,63),
  (0x229140e7f1937ffffffff5a553bf17056fffe8ffff53fcf0520e87ff81fffff,63),
  (0x229140e7f1937f81fffff5a553bf17056fffe8cf7f28affb530e87fffffffff,63),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8cf7f28affb130e87fffffffff,63),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8ffff28acf3120e87fffffffff,63),
  (0x229140e7f1937ffffffff5a553bf17056fffe8cf7f28aff8530e87ff81fffff,63),
  (0x229140e7f1937ffffffff5a553bf17056fffe8ffff28acf0520e87ff81fffff,63),
  (0x229140e7f1937f81fffbd5a553bf17056fffe8cf7f28cffb530e87fffffffff,65),
  (0x229140e7f1937f81fffbf5a553bf17056fffe8cf7f28cffb530e87fffffffff,63),
  (0x229140e7f1937f81fffff5a553bf17056fffe8cf7f05fffb530e87fffffc0a9,65),
  (0x229140e7f1937f81fffff5a553bf17056fffe8cf7f280bfb530e87fffffffa9,65)]
lemma part12Checked : part12.all follows = true := by decide +kernel

def part24 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffe07f5a553bf17056fffe8cf7f05fffb130e87fffffc0a9,65),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8cf7f280bfb130e87fffffffa9,65),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8ffff05fcf3120e87fffffc0a9,65),
  (0x229140e7f1937ffffe07f5a553bf17056fffe8ffff2808f3120e87fffffffa9,65),
  (0x229140e7f1937ffffff9a5a553bf1707ffffffff8228cff855ce87ff81fc0a9,65),
  (0x229140e7f1937ffffffbd5a553bf17056fffe8cf7f28cff8530e87ff81fffff,65),
  (0x229140e7f1937ffffffbd5a553bf17056fffe8ffff28ccf0520e87ff81fffff,65),
  (0x229140e7f1937ffffffbf5a553bf17056fffe8cf7f28cff8530e87ff81fffff,63),
  (0x229140e7f1937ffffffbf5a553bf17056fffe8ffff28ccf0520e87ff81fffff,63),
  (0x229140e7f1937ffffffff5a553bf17056fffe8cf7f05fff8530e87ff81fc0a9,65),
  (0x229140e7f1937ffffffff5a553bf17056fffe8cf7f280bf8530e87ff81fffa9,65),
  (0x229140e7f1937ffffffff5a553bf17056fffe8ffff05fcf0520e87ff81fc0a9,65)]
lemma part24Checked : part24.all follows = true := by decide +kernel

def part36 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffffff5a553bf17056fffe8ffff2808f0520e87ff81fffa9,65),
  (0x229140e7f1937ffffff9a5a553bf17056fffe8d4ff28ccf0520e87ff81fffff,65),
  (0x229140e7f1937f6a14d7f81fd3bf1705afffe8cd9efffda2d20e87ff52cbfff,69),
  (0x229140e7f1937f6a14d7ffffd3bf1705afffe8cd9e81fda1520e87ff52cbfff,69),
  (0x229140e7f1937f808559a6e553bf170567ffe8cf7f28cffb530e87fffffffff,73),
  (0x229140e7f1937f81fff9a5a553bf17056ff028cf7f28cffb530e87fffffffa9,67),
  (0x229140e7f1937f81fffff5a553bf17056003e8ffff3c5bfb528e87fffffc0a9,113),
  (0x229140e7f1937f81fffff5a653bf17056003e8cf1afffffb530e87fffffc0a9,113),
  (0x229140e7f1937ffffd59a0e553bf170567ffe8cf7f28cff8530e87ff8087fff,73),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff3c5bfb128e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a653bf17056003e8cf1afffffb130e87fffffc0a9,113),
  (0x229140e7f1937ffffff9a5a553bf17056ff028cf7f28cff8530e87ff81fffa9,67)]
lemma part36Checked : part36.all follows = true := by decide +kernel

def part48 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffffff5a553bf17056003e8ffff3c5bf8528e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a653bf17056003e8cf1afffff8530e87ff81fc0a9,113),
  (0x229140e7f1937f808411a6e553bf170567ffe8cf7f28cffb530e87fffffffa9,75),
  (0x229140e7f1937f81fcb7f5a553bf17056003e8ffff3ccffb528e87fffffc0a9,101),
  (0x229140e7f1937f81fcf1a5ac53bf17056003e8cf7ffffffb530e87fffffc0a9,113),
  (0x229140e7f1937f81fd71a5ac53bf17056003e8cf7ffffffb530e87fffffc0a9,117),
  (0x229140e7f1937f81fd89a5ac53bf17056003e8cf7ffffffb530e87fffffc0a9,115),
  (0x229140e7f1937f81fd89a5acd3bf17056003e8cf7ffffffb530e87fffffc0a9,123),
  (0x229140e7f1937f81fff9a33fd3bf1705600fe8cf1428cffb530e87fffffc0a9,89),
  (0x229140e7f1937f81fff9a5a553bf17056ff068cf7f28cffb530e87fffffc0a9,69),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf7f2a6bfb530e87fffffc0a9,115),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf7f3c5bfb530e87fffffc0a9,113)]
lemma part48Checked : part48.all follows = true := by decide +kernel

def part60 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fffff5a553bf17056003e8cf7f3c6bfb528e87fffffc0a9,113),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf7f3c6bfb530e87fffffc0a9,113),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf7f5c6bfb530e87fffffc0a9,117),
  (0x229140e7f1937ffffc11a0e553bf170567ffe8cf7f28cff8530e87ff8087fa9,75),
  (0x229140e7f1937ffffcb1a5a553bf170567f3e8cf2928cff8530e87ff81fffff,83),
  (0x229140e7f1937ffffcb7f5a553bf17056003e8ffff3ccff8528e87ff81fc0a9,101),
  (0x229140e7f1937ffffcf1a5ac53bf17056003e8cf7ffffff8530e87ff81fc0a9,113),
  (0x229140e7f1937ffffcf1a5ac53bf17056003e8cf7ffffff8560e87ff81fc0a9,113),
  (0x229140e7f1937ffffd59a0e553bf170567ffe8cf7f28ccf0520e87ff8087fff,73),
  (0x229140e7f1937ffffd59a5a553bf170567f0e8cf7f28cff8530e87ff8087fff,69),
  (0x229140e7f1937ffffd71a5ac53bf17056003e8cf7ffffff8530e87ff81fc0a9,117),
  (0x229140e7f1937ffffd89a5ac53bf17056003e8cf7ffffff8530e87ff81fc0a9,115)]
lemma part60Checked : part60.all follows = true := by decide +kernel

def part72 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffd89a5acd3bf17056003e8cf7ffffff8530e87ff81fc0a9,123),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f2a6bfb130e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f3c5bfb130e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f3c6bfb128e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f3c6bfb130e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f5c6bfb130e87fffffc0a9,117),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff2a48f3120e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff3c48f3120e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff3c58f3120e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff5c48f3120e87fffffc0a9,117),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff8e48f3120e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8ffff8e58f3120e87fffffc0a9,121)]
lemma part72Checked : part72.all follows = true := by decide +kernel

def part84 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffe07f5a653bf17056003e8cf12fffcf3120e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a653bf17056003e8cf1afffcf3120e87fffffc0a9,113),
  (0x229140e7f1937ffffff9a33fd3bf1705600fe8cf1428cff8530e87ff81fc0a9,89),
  (0x229140e7f1937ffffff9a5a553bf17056ff028cf7f28ccf0520e87ff81fffa9,67),
  (0x229140e7f1937ffffff9a5a553bf17056ff068cf7f28cff8530e87ff81fc0a9,69),
  (0x229140e7f1937ffffff9a5a553bf17056fffe8c17f28ccf0520e87ff81fc0a9,67),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f2a6bf8530e87ff81fc0a9,115),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f3c5bf8530e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f3c6bf8528e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f3c6bf8530e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f5c6bf8530e87ff81fc0a9,117),
  (0x229140e7f1937ffffffff5a553bf17056003e8ffff2a48f0520e87ff81fc0a9,115)]
lemma part84Checked : part84.all follows = true := by decide +kernel

def part96 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffffff5a553bf17056003e8ffff3c48f0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a553bf17056003e8ffff3c58f0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a553bf17056003e8ffff5c48f0520e87ff81fc0a9,117),
  (0x229140e7f1937ffffffff5a653bf17056003e8cf12fffcf0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffffff5a653bf17056003e8cf1afffcf0520e87ff81fc0a9,113),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff2a30f3120e87fffffc0a9,123),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff3c30f3120e87fffffc0a9,119),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff5c30f3120e87fffffc0a9,125),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff7230f3120e87fffffc0a9,121),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff7248f3120e87fffffc0a9,115),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff7258f3120e87fffffc0a9,121),
  (0x229140e7f19312fffe07f5a553bf17056003e8ffff8e30f3120e87fffffc0a9,121)]
lemma part96Checked : part96.all follows = true := by decide +kernel

def part108 : List (ℕ × ℕ) := [
  (0x229140e7f19312fffe07f5a653bf17056003e8cf0cfffcf3120e87fffffc0a9,119),
  (0x229140e7f19312fffffff5a553bf17056003e8ffff2a30f0520e87ff81fc0a9,123),
  (0x229140e7f19312fffffff5a553bf17056003e8ffff3c30f0520e87ff81fc0a9,119),
  (0x229140e7f19312fffffff5a553bf17056003e8ffff5c30f0520e87ff81fc0a9,125),
  (0x229140e7f19312fffffff5a653bf17056003e8cf0cfffcf0520e87ff81fc0a9,119),
  (0x229140e7f1937f2ffe07f5a553bf17056003e8ffff3c59ab120e87fffffc0a9,115),
  (0x229140e7f1937f685c29a81fd3bf1707ffffe04f1bfecdaad20e87ff08cbfa9,81),
  (0x229140e7f1937f6a14d7f81fd3bf1705afffe8cd9efffda2d20e87ff04c80a9,71),
  (0x229140e7f1937f6a14d7ffffd3bf1705afffe8cd9e81fda1520e87ff04c80a9,71),
  (0x229140e7f1937f81fc09a5a553bf170567f5c8cf7f28cffb530e87fffffc0a9,71),
  (0x229140e7f1937f81fc29a5a553bf170567f5c8cf7f28cffb530e87ff03fffa9,71),
  (0x229140e7f1937f81fc29a5ac53bf17056003e8cf7ffffffb530e87fffe680a9,115)]
lemma part108Checked : part108.all follows = true := by decide +kernel

def part120 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc2ff5a553bf17056003e8ffff3ccffb528e87ff2dfc0a9,119),
  (0x229140e7f1937f81fca1a5ac53bf17056003e8cf7ffecffb530e87fffffc0a9,107),
  (0x229140e7f1937f81fcb7f5a553bf17056003e8cf7f3ccffb530e87fffffc0a9,101),
  (0x229140e7f1937f81fcd335a553bf1705600fe8cf7f28cffb530e87fffffc0a9,87),
  (0x229140e7f1937f81fcd7f5a553bf17056003e8cf7f2acffb530e87fffffc0a9,95),
  (0x229140e7f1937f81fcd7f5a553bf17056003e8cf7f3ccffb528e87fffffc0a9,101),
  (0x229140e7f1937f81fcd7f5a553bf17056003e8cf7f3ccffb530e87fffffc0a9,101),
  (0x229140e7f1937f81fcd7f5a553bf17056003e8cf7f5ccffb530e87fffffc0a9,97),
  (0x229140e7f1937f81fff9a5a513bf1705600fe8cf1428cffb530e87fffffc0a9,89),
  (0x229140e7f1937f81fff9a5a513bf1705600fe8cf2e28cffb530e87fffffc0a9,91),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f625bfb530e87fffffc0a9,121),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f626bfb530e87fffffc0a9,115)]
lemma part120Checked : part120.all follows = true := by decide +kernel

def part132 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fff9a5a553bf170567f0e8cf7f28cffb530e87fffe040a9,69),
  (0x229140e7f1937f81fff9a5a553bf170567f368cf0128cffb530e87fffffc0a9,69),
  (0x229140e7f1937f81fff9a5a653bf17056003e8cf04fffffb530e87fffec80a9,119),
  (0x229140e7f1937f81fffff5a553bf17056003c8cf1b286ffb530e87fffffc0a9,87),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf15286bfb530e87fffffc0a9,117),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf1e286bfb530e87fffffc0a9,115),
  (0x229140e7f1937f81fffff5a553bf17056003e8cf2e286bfb530e87fffffc0a9,119),
  (0x229140e7f1937ffe07f9a5a553bf170567f6e8cf7f28cff8530e87ff81fc0a9,69),
  (0x229140e7f1937ffffc09a5a553bf170567f5c8cf7f28cff8530e87ff81fc0a9,71),
  (0x229140e7f1937ffffc11a0e553bf170567ffe8cf7f28ccf0520e87ff8087fa9,75),
  (0x229140e7f1937ffffc11a5a553bf170567f0e8cf7f28cff8530e87ff8087fa9,71),
  (0x229140e7f1937ffffc97f5a553bf17056003e8ffff2accf0520e87ff81fc0a9,95)]
lemma part132Checked : part132.all follows = true := by decide +kernel

def part144 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffc97f5a553bf17056003e8ffff3cccf0520e87ff81fc0a9,101),
  (0x229140e7f1937ffffca1a5ac53bf17056003e8cf7ffecff8530e87ff81fc0a9,107),
  (0x229140e7f1937ffffcb7f5a553bf17056003e8cf7f3ccff8530e87ff81fc0a9,101),
  (0x229140e7f1937ffffcb7f5a553bf17056003e8ffff3cccf0520e87ff81fc0a9,101),
  (0x229140e7f1937ffffcd335a553bf1705600fe8cf7f28cff8530e87ff81fc0a9,87),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f2acff8530e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f3ccff8528e87ff81fc0a9,101),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f3ccff8530e87ff81fc0a9,101),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f5ccff8530e87ff81fc0a9,97),
  (0x229140e7f1937ffffcf1a5ac53bf17056003e8cf7ffffcf0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffd71a5ac53bf17056003e8cf7ffffcf0520e87ff81fc0a9,117),
  (0x229140e7f1937ffffd89a5ac53bf17056003e8cf7ffffcf0520e87ff81fc0a9,115)]
lemma part144Checked : part144.all follows = true := by decide +kernel

def part156 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffd89a5acd3bf17056003e8cf7ffffcf0520e87ff81fc0a9,123),
  (0x229140e7f1937ffffe07f5a553bf17056003c8cf1b286ffb130e87fffffc0a9,87),
  (0x229140e7f1937ffffe07f5a553bf17056003c8cf1b286ffb138e87fffffc0a9,87),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf15286bfb130e87fffffc0a9,117),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf1e286bfb130e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf2e286bfb130e87fffffc0a9,119),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f2a68f3120e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f3c68f3120e87fffffc0a9,113),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f5c68f3120e87fffffc0a9,117),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf7f8e68f3120e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf1705600fe8c91b286cf3120e87fffffc0a9,87),
  (0x229140e7f1937ffffe39a5ac53bf17056003e8cf7ffffcf0520e87ff81fc0a9,115)]
lemma part156Checked : part156.all follows = true := by decide +kernel

def part168 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffff9a33fd3bf1705600fe8cf1428ccf0520e87ff81fc0a9,89),
  (0x229140e7f1937ffffff9a5a513bf1705600fe8cf1428cff8530e87ff81fc0a9,89),
  (0x229140e7f1937ffffff9a5a513bf1705600fe8cf2e28cff8530e87ff81fc0a9,91),
  (0x229140e7f1937ffffff9a5a553bf17056003e8cf7f625bf8530e87ff81fc0a9,121),
  (0x229140e7f1937ffffff9a5a553bf17056003e8cf7f626bf8530e87ff81fc0a9,115),
  (0x229140e7f1937ffffff9a5a553bf170567f368cf0128cff8530e87ff81fc0a9,69),
  (0x229140e7f1937ffffff9a5a553bf17056ff068cf7f28ccf0520e87ff81fc0a9,69),
  (0x229140e7f1937ffffffff5a553bf17056003c8cf1b286ff8530e87ff81fc0a9,87),
  (0x229140e7f1937ffffffff5a553bf17056003c8cf1b286ff8538e87ff81fc0a9,87),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf15286bf8530e87ff81fc0a9,117),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf1e286bf8530e87ff81fc0a9,115),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf2e286bf8530e87ff81fc0a9,119)]
lemma part168Checked : part168.all follows = true := by decide +kernel

def part180 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f2a68f0520e87ff81fc0a9,115),
  (0x229140e7f1937ffffffff5a553bf17056003e8cf7f3c68f0520e87ff81fc0a9,113),
  (0x229140e7f19312fffdc9a5ac53bf17056003e8cf7ffffcf0520e87ff81fc0a9,115),
  (0x229140e7f19312fffe07f5a553bf17056003e8cf7f7268f3120e87fffffc0a9,115),
  (0x229140e7f1937f2ffe07f5a553bf17056003e8cf7f3c69ab120e87fffffc0a9,115),
  (0x229140e7f1937f81fc2ff5a553bf17056003e8cf7f2acffb530e87ff35fc0a9,123),
  (0x229140e7f1937f81fc2ff5a553bf17056003e8cf7f3ccffb528e87ff35fc0a9,119),
  (0x229140e7f1937f81fc2ff5a553bf17056003e8cf7f3ccffb530e87ff2dfc0a9,119),
  (0x229140e7f1937f81fc2ff5a553bf17056003e8cf7f3ccffb530e87ff35fc0a9,119),
  (0x229140e7f1937f81fc2ff5a553bf17056003e8cf7f5ccffb530e87ff35fc0a9,125),
  (0x229140e7f1937f81fcb1a5a553bf17056003e8cf7f62cffb530e87fffffc0a9,109),
  (0x229140e7f1937f81fcd1a5a553bf17056003e8cf7f62cffb530e87fffffc0a9,103)]
lemma part180Checked : part180.all follows = true := by decide +kernel

def part192 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fcd1a5a553bf17056005a8cf7f28cffb530e87fffffc0a9,91),
  (0x229140e7f1937f81fcd315a553bf17056003e8cf7f28cffb530e87fffffc0a9,105),
  (0x229140e7f1937f81fdc1a5a553bf17056003e8cf7f3ccffb528e87fffffc0a9,119),
  (0x229140e7f1937f81fff9a5a513bf17056003e8cf1e28cffb530e87fffffc0a9,95),
  (0x229140e7f1937f81fff9a5a513bf17056003e8cf3128cffb530e87fffffc0a9,97),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf31286bfb530e87fffffc0a9,117),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f2a13fb530e87fffec80a9,123),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f3c13fb528e87fffec80a9,119),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f3c13fb530e87fffec80a9,119),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f5c13fb530e87fffec80a9,125),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf7f6213fb530e87fffec80a9,121),
  (0x229140e7f1937f81fff9a5a553bf1705600628cf1b286ffb530e87fffffc0a9,95)]
lemma part192Checked : part192.all follows = true := by decide +kernel

def part204 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fff9a5a653bf17056003e8cf1628cffb530e87fffffc0a9,107),
  (0x229140e7f1937ffffca1a5ac53bf17056003e8cf7ffeccf0520e87ff81fc0a9,107),
  (0x229140e7f1937ffffcb1a5a553bf17056003e8cf7f62cff8530e87ff81fc0a9,109),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf7f62cff8530e87ff81fc0a9,103),
  (0x229140e7f1937ffffcd1a5a553bf17056005a8cf7f28cff8530e87ff81fc0a9,91),
  (0x229140e7f1937ffffcd315a553bf17056003e8cf7f28cff8530e87ff81fc0a9,105),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f2accf0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd7f5a553bf17056003e8cf7f3cccf0520e87ff81fc0a9,101),
  (0x229140e7f1937ffffdc1a5a553bf17056003e8cf7f3ccff8528e87ff81fc0a9,119),
  (0x229140e7f1937ffffe07f5a553bf17056003c8cf1b286cf3120e87fffffc0a9,87),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf152868f3120e87fffffc0a9,117)]
lemma part204Checked : part204.all follows = true := by decide +kernel

def part216 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf1e2868f3120e87fffffc0a9,115),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf2e2868f3120e87fffffc0a9,119),
  (0x229140e7f1937ffffe07f5a553bf17056003e8cf472868f3120e87fffffc0a9,117),
  (0x229140e7f1937ffffff9a5a513bf17056003e8cf1e28cff8530e87ff81fc0a9,95),
  (0x229140e7f1937ffffff9a5a513bf17056003e8cf3128cff8530e87ff81fc0a9,97),
  (0x229140e7f1937ffffff9a5a513bf1705600fe8cf1428ccf0520e87ff81fc0a9,89),
  (0x229140e7f1937ffffff9a5a513bf1705600fe8cf2e28ccf0520e87ff81fc0a9,91),
  (0x229140e7f1937ffffff9a5a553bf17056003e8cf31286bf8530e87ff81fc0a9,117),
  (0x229140e7f1937ffffff9a5a553bf1705600628cf1b286ff8530e87ff81fc0a9,95),
  (0x229140e7f1937ffffff9a5a553bf170567f368cf0128cce8520e87ff81fc0a9,71),
  (0x229140e7f1937ffffff9a5a553bf170567f3e04f2328ccd0520e87ff81fc0a9,69),
  (0x229140e7f1937ffffff9a5a653bf17056003e8cf1628cff8530e87ff81fc0a9,107)]
lemma part216Checked : part216.all follows = true := by decide +kernel

def part228 : List (ℕ × ℕ) := [
  (0x229140e7f19312fffe07f5a553bf17056003e8cf392868f3120e87fffffc0a9,117),
  (0x229140e7f19312fffe07f5a553bf1705600728cf1b286cf3120e87fffffc0a9,95),
  (0x229140e7f1937f29fe07f5a553bf17056003e8cf1b2a69ab120e87fffffc0a9,119),
  (0x229140e7f1937f29fe07f5a553bf17056003e8cf1b3c69ab120e87fffffc0a9,117),
  (0x229140e7f1937f29fe07f5a553bf17056003e8cf1b5c69ab120e87fffffc0a9,121),
  (0x229140e7f1937f2dfda9a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,107),
  (0x229140e7f1937f35fda9a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,113),
  (0x229140e7f1937f3dfcd1a5a553bf17056003e8cf7f28cff8568e87ff81fc0a9,95),
  (0x229140e7f1937f3dfdb1a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,95),
  (0x229140e7f1937f3dfdb1a5a553bf17056003e8cf7f28cff8568e87ff81fc0a9,95),
  (0x229140e7f1937f63fdb1a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,101),
  (0x229140e7f1937f67fda1a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,101)]
lemma part228Checked : part228.all follows = true := by decide +kernel

def part240 : List (ℕ × ℕ) := [
  (0x229140e7f1937f685c29a81fd3bf17040fffe8cf1bfecdaad20e87ff08c80a9,85),
  (0x229140e7f1937f81fc2855a553bf17056003e8cf7f28cffb530e87ff35fc0a9,123),
  (0x229140e7f1937f81fc2875a553bf17056003e8cf7f28cffb530e87ff35fc0a9,105),
  (0x229140e7f1937f81fc2965a553bf17056003e8ffff3ccffb528e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f3ccffb528e87ff1dfc0a9,113),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f62cffb530e87ff2dfc0a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f62cffb530e87ff35fc0a9,121),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f66cffb530e87ff29fc0a9,121),
  (0x229140e7f1937f81fc29a5a553bf17056005a8cf7f28cffb530e87ff2dfc0a9,107),
  (0x229140e7f1937f81fc29a5a653bf17056003e8cf33fffffb530e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5ac53bf17056003e8cf7f28cffb530e87fffe580a9,109),
  (0x229140e7f1937f81fc2b35a553bf17056003e8cf7f28cffb530e87ff35fc0a9,115)]
lemma part240Checked : part240.all follows = true := by decide +kernel

def part252 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc31a5a553bf17056003e8cf7f28cffb508e87ff3dfc0a9,95),
  (0x229140e7f1937f81fc91a5a553bf17056003e8cf7f28ccf3520e87fffffc0a9,95),
  (0x229140e7f1937f81fcd125a513bf17056003e8ff9e2accf3520e87fffffc0a9,95),
  (0x229140e7f1937f81fcd1a5a553bf17056003e8cf7f28ccf3520e87fffffc0a9,95),
  (0x229140e7f1937f81fcd1a5a553bf17056003e8cf7f28cffb508e87ff3dfc0a9,95),
  (0x229140e7f1937f81fcd305a513bf17056003e8ff9e2accf3520e87fffffc0a9,113),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf152813fb530e87fffec80a9,127),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf1e2813fb530e87fffec80a9,123),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf2e2813fb530e87fffec80a9,129),
  (0x229140e7f1937f81fff9a5a553bf17056003e8cf312813fb530e87fffec80a9,125),
  (0x229140e7f1937ffffc31a5a553bf17056003e8cf1f28cff8530e87ff81fc0a9,113),
  (0x229140e7f1937ffffc81a5a553bf17056003e8cf7f28cd98530e87ff81fc0a9,101)]
lemma part252Checked : part252.all follows = true := by decide +kernel

def part264 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffc89a5a553bf17056003e8cf7f28ccb0530e87ff81fc0a9,107),
  (0x229140e7f1937ffffc89a5a553bf17056003e8cf7f28ccd0530e87ff81fc0a9,113),
  (0x229140e7f1937ffffc91a5a553bf17056003e8cf7f28ccf0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffc91a5a553bf17056003e8cf7f28ccf0530e87ff81fc0a9,95),
  (0x229140e7f1937ffffc91a5a553bf17056003e8cf7f28cd88530e87ff81fc0a9,101),
  (0x229140e7f1937ffffcd125a513bf17056003e8ff9e2accf0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf2328cff8560e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf7f28ccd8588e87ff81fc0a9,97),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf7f28ccf0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd305a513bf17056003e8ff9e2accf0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffdc1a5a553bf17056003e8cf3328cff8530e87ff81fc0a9,113),
  (0x229140e7f1937ffffe29a5a553bf17056003e8cf7f28ccb0530e87ff81fc0a9,125)]
lemma part264Checked : part264.all follows = true := by decide +kernel

def part276 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffe39a5a553bf17056003e8cf7f28ccd0530e87ff81fc0a9,101),
  (0x229140e7f1937ffffff9a5a513bf17056003e8cf1e28ccf0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffff9a5a513bf17056003e8cf3128ccf0520e87ff81fc0a9,97),
  (0x229140e7f1937ffffff9a5a513bf17056003e8cf4728ccf0520e87ff81fc0a9,97),
  (0x229140e7f1937ffffff9a5a653bf17056003e8cf1628ccf0520e87ff81fc0a9,107),
  (0x229140e7f19312fffff9a5a513bf17056003e8cf3928ccf0520e87ff81fc0a9,97),
  (0x229140e7f1937f2dfc89a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,125),
  (0x229140e7f1937f2dfe39a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,113),
  (0x229140e7f1937f35fc99a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,101),
  (0x229140e7f1937f35fe39a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,119),
  (0x229140e7f1937f37fcd1a5a553bf17056003e8cf7f28cda8520e87ff81fc0a9,97),
  (0x229140e7f1937f37fcd305a513bf17056003e8ff9e2acda0520e87ff81fc0a9,115)]
lemma part276Checked : part276.all follows = true := by decide +kernel

def part288 : List (ℕ × ℕ) := [
  (0x229140e7f1937f6859a9a5a553bf17056003e8cf7f28cff8530e87ff81fc0a9,125),
  (0x229140e7f1937f685c29a81fd3bf1705180fe8cf1bfecdaad20e87ff08c80a9,99),
  (0x229140e7f1937f81fc2965a553bf17056003e8cf7f3ccffb530e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2328cffb508e87ff35fc0a9,113),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f281bfb530e87ff08cc0a9,105),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f28ccf3520e87ff25fc0a9,113),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f28ccf3520e87ff2dfc0a9,107),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f28ccf3520e87ff35fc0a9,113),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f2acffb530e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f3ccffb528e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f3ccffb530e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f5ccffb530e87ff08c80a9,133)]
lemma part288Checked : part288.all follows = true := by decide +kernel

def part300 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f62cffb530e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a5d3bf17056003e8cf7f2acffb530e87ff08c80a9,139),
  (0x229140e7f1937f81fcd045a513bf17056003e8ff9e2accf3520e87ff35fc0a9,113),
  (0x229140e7f1937f81fcd055a553bf17056003e8cf7f28cffb530e87ff08c80a9,109),
  (0x229140e7f1937f81fcd305a513bf17056003e8cd9e2accc3520e87fffffc0a9,115),
  (0x229140e7f1937ffe6891a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,101),
  (0x229140e7f1937ffffc89a5a553bf17056003e8cf2328ccd0520e87ff81fc0a9,113),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf1828ccd8520e87ff81fc0a9,97),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf1b28cd80588e87ff81fc0a9,99),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf2328ccd0520e87ff81fc0a9,95),
  (0x229140e7f1937ffffcd1a5a553bf17056003e8cf4428ccd8520e87ff81fc0a9,99),
  (0x229140e7f1937ffffcd305a513bf17056003e8cd9e2accc0520e87ff81fc0a9,115)]
lemma part300Checked : part300.all follows = true := by decide +kernel

def part312 : List (ℕ × ℕ) := [
  (0x229140e7f1937ffffe39a5a553bf17056003e8cf2328ccd0520e87ff81fc0a9,101),
  (0x229140e7f1937f61fcd1a5a553bf17056003e8cf1b28cda8520e87ff81fc0a9,99),
  (0x229140e7f1937f6810f1a5ac53bf17056003e8cf1b81fda9520e87fffec80a9,119),
  (0x229140e7f1937f681171a5ac53bf17056003e8cf1b81fda9520e87fffec80a9,123),
  (0x229140e7f1937f681189a5ac53bf17056003e8cf1b81fda9520e87fffec80a9,121),
  (0x229140e7f1937f681189a5acd3bf17056003e8cf1b81fda9520e87fffec80a9,129),
  (0x229140e7f1937f6811a9a5ac53bf17056003e8cf1b81fda9520e87fffec80a9,123),
  (0x229140e7f1937f681239a5ac53bf17056003e8cf1b81fda9520e87fffec80a9,125),
  (0x229140e7f1937f685a39a5a553bf17056003e8cf7f28cda8530e87ff81fc0a9,131),
  (0x229140e7f1937f685c29a81fd3bf1704e003e8cf1bfecdaad20e87ff08c80a9,113),
  (0x229140e7f1937f81fc29a2a553bf17056003e8cf2d28cffb530e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a513bf17056003e8cf1528cffb530e87ff08c80a9,117)]
lemma part312Checked : part312.all follows = true := by decide +kernel

def part324 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc29a5a553bf1705600328cf1428cffb530e87ff08c80a9,151),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf0432cffb530e87ff08c80a9,129),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf141ccffb530e87ff08c80a9,139),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1460cffb530e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1560cffb530e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf164acffb530e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1a32cffb530e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1a4acffb530e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1e60cffb530e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1f0ecffb530e87ff08c80a9,129),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2328cffb508e87ff08580a9,129),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2d0ecffb530e87ff08c80a9,137)]
lemma part324Checked : part324.all follows = true := by decide +kernel

def part336 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2e30cffb530e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2e60cffb530e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2e82cffb530e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2f0ecffb530e87ff08c80a9,139),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf3160cffb530e87ff08c80a9,129),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf324acffb530e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf3332cffb530e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f24ccfb530e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f24cd6b530e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f24cd7b530e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f26cccb530e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f28ccf3520e87ff08580a9,125)]
lemma part336Checked : part336.all follows = true := by decide +kernel

def part348 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f2accf3520e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f3cccf3520e87ff08c80a9,125),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f5cccf3520e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f62ccf3520e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f8eccab530e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f8eccf3520e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f8eccf3530e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f8ecd73530e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf7f8ecd8b530e87ff08c80a9,129),
  (0x229140e7f1937f81fc29b5a553bf17056003c8cf1b28cffb530e87ff08c80a9,117),
  (0x229140e7f1937f81fc39a5a553bf17056003e8cf1b3ccffb528e87ff08c80a9,113),
  (0x229140e7f1937f81fc39a5a553bf17056003e8cf1b3ccffb530e87ff08c80a9,113)]
lemma part348Checked : part348.all follows = true := by decide +kernel

def part360 : List (ℕ × ℕ) := [
  (0x229140e7f1937f81fcd045a513bf17056003e8cd9e2accc3520e87ff35fc0a9,115),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f18ccfb530e87ff08c80a9,127),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f18cd6b530e87ff08c80a9,135),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f18cd7b530e87ff08c80a9,137),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f72ccab530e87ff08c80a9,133),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f72ccf3530e87ff08c80a9,127),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f72cd73530e87ff08c80a9,135),
  (0x229140e7f1931281fc29a5a553bf17056003e8cf7f72cd8b530e87ff08c80a9,129),
  (0x229140e7f1937f686891a5a553bf17056003e8cf1b28cda8520e87ff81fc0a9,105),
  (0x229140e7f1937f6868d1a5a553bf17056003e8cf1b28cda8520e87ff81fc0a9,99),
  (0x229140e7f1937f6a68d125a513bf17056003e8cd9e2acda0520e87ff81fc0a9,105),
  (0x229140e7f1937f6a68d305a513bf17056003e8cd9e2acda0520e87ff81fc0a9,117)]
lemma part360Checked : part360.all follows = true := by decide +kernel

def part372 : List (ℕ × ℕ) := [
  (0x229140e7f1937f808429a5a553bf17056003e8cf7f24ccbb530e87ff08c80a9,159),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1428ccf3520e87ff08c80a9,131),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1528ccf3520e87ff08c80a9,133),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf1e28ccf3520e87ff08c80a9,127),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf2e28ccf3520e87ff08c80a9,135),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf3128ccf3520e87ff08c80a9,129),
  (0x229140e7f1937f81fc29a5a553bf17056003e8cf4728ccf3520e87ff08c80a9,129),
  (0x229140e7f1937f81fcd045a513bf17056003e8ca9e2accf3520e87ff0ac80a9,131),
  (0x229140e7f1937f81fcd045a513bf17056003e8d79e2accf3520e87ff0ac80a9,137)]
lemma part372Checked : part372.all follows = true := by decide +kernel

def certificates : List (ℕ × ℕ) := part0 ++ part12 ++ part24 ++ part36 ++ part48 ++ part60 ++ part72 ++ part84 ++ part96 ++ part108 ++ part120 ++ part132 ++ part144 ++ part156 ++ part168 ++ part180 ++ part192 ++ part204 ++ part216 ++ part228 ++ part240 ++ part252 ++ part264 ++ part276 ++ part288 ++ part300 ++ part312 ++ part324 ++ part336 ++ part348 ++ part360 ++ part372
theorem check_all : certificates.all follows = true := by
  simp [certificates, List.all_append, part0Checked, part12Checked, part24Checked, part36Checked, part48Checked, part60Checked, part72Checked, part84Checked, part96Checked, part108Checked, part120Checked, part132Checked, part144Checked, part156Checked, part168Checked, part180Checked, part192Checked, part204Checked, part216Checked, part228Checked, part240Checked, part252Checked, part264Checked, part276Checked, part288Checked, part300Checked, part312Checked, part324Checked, part336Checked, part348Checked, part360Checked, part372Checked]

theorem excluded_family (T : Machine 18) (halt : Fin 18) (n t : ℕ)
    (hin : (n,t) ∈ certificates) (ext : Extends T (expand n)) :
    ¬ Laws T 14 halt := by
  have a := List.all_eq_true.mp check_all (n,t) hin
  unfold follows at a
  exact excluded (expand n) ext (p:=2) (q:=7) (r:=8) (t:=t)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true a)

end SmallTM
#print axioms SmallTM.no_small_exit
#print axioms SmallTM.excluded_family
