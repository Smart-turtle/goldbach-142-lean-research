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

/-- The deterministic chain of odd totals. -/
inductive EndAt : ℕ → ℕ → Prop where
  | done (n : ℕ) (hc : ¬(n-2).Prime) : EndAt n n
  | next (n r : ℕ) (hp : (n-2).Prime) (tail : EndAt (n+2) r) : EndAt n r

lemma prime_pair_odd {p q : ℕ} (odd : (p+q)%2 = 1)
    (hp : p.Prime) (hq : q.Prime) : (p+q-2).Prime := by
  rcases hp.eq_two_or_odd with e | a
  · rwa [show p+q-2 = q by omega]
  rcases hq.eq_two_or_odd with e | b
  · rwa [show p+q-2 = p by omega]
  omega

lemma distant {n : ℕ} (h : 5 ≤ n) :
    ∃ s : ℕ, s ≤ 3 ∧ ¬ (n+2*s-2).Prime := by
  have h3 : ∃ s : ℕ, s ≤ 3 ∧ 3 < n+2*s-2 ∧ 3 ∣ (n+2*s-2) := by
    by_cases a : 3 ∣ n
    · exact ⟨1, by decide, by omega, by omega⟩
    by_cases b : 3 ∣ n+2
    · exact ⟨2, by decide, by omega, by omega⟩
    exact ⟨3, by decide, by omega, by omega⟩
  obtain ⟨s,hs,hlt,hd⟩ := h3
  refine ⟨s,hs,?_⟩
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 hd
  omega

lemma chain_from {n s : ℕ} (h : ¬ (n+2*s-2).Prime) :
    ∃ r, n ≤ r ∧ r ≤ n+2*s ∧ EndAt n r := by
  induction s generalizing n with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at *
    exact ⟨n, le_rfl, le_rfl, .done n h⟩
  | succ s ih =>
    by_cases a : (n-2).Prime
    · obtain ⟨r,l,u,t⟩ := ih (n := n+2) (by
        rwa [show n+2+2*s-2 = n+2*(s+1)-2 by omega])
      exact ⟨r,by omega,by omega,.next n r a t⟩
    exact ⟨n,le_rfl,by omega,.done n a⟩

lemma noJumpOdd (H : Laws M e h) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2=1) (hc : ¬(p+q-2).Prime) :
    reaches M (pair e p q) (output h (p+q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases z : p = 0
    · subst p
      rw [show 0+1+q=q+1 by omega]
      exact H.2.1 q hq
    have t := (H.1 (p+1) q (by omega) hq).2
      (fun a => hc (prime_pair_odd odd a.1 a.2))
    have a : p+1+q = p+(q+1) := by omega
    rw [a] at hc ⊢
    exact concat t (ih (by omega) (by omega) (by omega) hc)

lemma yesJumpOdd (H : Laws M e h) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (prime : (p+q-2).Prime) :
    reaches M (pair e p q) (pair e (p+q) 2) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases z : (p+1).Prime ∧ q.Prime
    · exact (H.1 _ _ hp hq).1 z
    have zp : 2 ≤ p := by
      by_contra! v
      have a : p+1=2 := by omega
      rw [a,show 2+q-2=q by omega] at prime
      exact z ⟨a.symm ▸ Nat.prime_two,prime⟩
    have t := (H.1 _ _ hp hq).2 z
    rw [show p+1+q=p+(q+1) by omega] at prime ⊢
    exact concat t (ih zp (by omega) prime)


theorem chain_reaches (H : Laws M e h) {n r : ℕ} (a : EndAt n r)
    (odd : n%2 = 1) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (eq : n=p+q) :
    reaches M (pair e p q) (output h r) := by
  induction a generalizing p q with
  | done n hn =>
    subst n
    exact noJumpOdd H (by omega) hq odd hn
  | next n r prime _ ih =>
    subst n
    exact concat (yesJumpOdd H hp hq prime)
      (ih (by omega) (by omega) (by decide) rfl)

theorem odd_total (H : Laws M e h) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2 = 1) :
    ∃ r, p+q ≤ r ∧ r ≤ p+q+6 ∧ EndAt (p+q) r ∧
      reaches M (pair e p q) (output h r) := by
  obtain ⟨s,hs,ha⟩ := distant (n:=p+q) (by omega)
  obtain ⟨r,l,u,a⟩ := chain_from ha
  exact ⟨r,l,by omega,a,chain_reaches H a odd hp hq rfl⟩

/-- Every configuration reachable on an odd input is itself terminating. -/
theorem odd_tail (H : Laws M e h) {p q t : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2 = 1) {c : Config k} (hc : run M (pair e p q) t = some c) :
    ∃ r u, p+q ≤ r ∧ r ≤ p+q+6 ∧ EndAt (p+q) r ∧
      run M c u = some (output h r) := by
  obtain ⟨r,l,b,a,s,_,hs⟩ := odd_total H hp hq odd
  exact ⟨r,s-t,l,b,a,(remaining hs (H.2.2 r) hc).2⟩

def Closed (M : Machine k) (S : Fin k → Prop) :=
  ∀ q, S q → ∀ a : Bool, ∃ m, (if a then (M q).2 else (M q).1) = some (m : Move k)
    ∧ S m.2.2

lemma trapped {S : Fin k → Prop} (a : Closed M S) {c : Config k} (b : S c.1)
    (t : ℕ) : ∃ d, run M c t = some d ∧ S d.1 := by
  induction t with
  | zero => exact ⟨c,rfl,b⟩
  | succ t ih =>
    obtain ⟨d,hd,z⟩ := ih
    obtain ⟨⟨w,r,q⟩,eq,hq⟩ := a _ z (d.2 0)
    change ∃ x, (run M c t).bind (step M) = some x ∧ _
    rw [hd,Option.bind_some]
    simp [step,eq,hq]

theorem odd_excludes_closed (H : Laws M e h) {p q t : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2 = 1) {c : Config k} (hc : run M (pair e p q) t = some c)
    {S : Fin k → Prop} (a : Closed M S) : ¬ S c.1 := by
  intro b
  obtain ⟨r,u,_,_,_,eq⟩ := odd_tail H hp hq odd hc
  obtain ⟨d,hd,_⟩ := trapped a b (u+1)
  change (run M c u).bind (step M) = some d at hd
  rw [eq,Option.bind_some,H.2.2] at hd
  contradiction


lemma halt_unique {c d f : Config k} {s t : ℕ} (hd : run M c s = some d)
    (hf : run M c t = some f) (d0 : step M d = none) (f0 : step M f = none) :
    s = t ∧ d=f := by
  have e := Nat.le_antisymm (remaining hf f0 hd).1 (remaining hd d0 hf).1
  subst t
  exact ⟨rfl,Option.some.inj (hd.symm.trans hf)⟩

theorem odd_no_cycle (H : Laws M e h) {p q s t : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2 = 1) {c : Config k}
    (a : run M (pair e p q) s = some c) (b : run M (pair e p q) t = some c) :
    s=t := by
  obtain ⟨r,u,_,_,_,eq⟩ := odd_tail H hp hq odd a
  have a' : run M (pair e p q) (s+u) = some (output h r) := by
    rw [run_add,a,Option.bind_some,eq]
  have b' : run M (pair e p q) (t+u) = some (output h r) := by
    rw [run_add,b,Option.bind_some,eq]
  exact Nat.add_right_cancel (halt_unique a' b' (H.2.2 r) (H.2.2 r)).1

lemma output_inj {r s : ℕ} (a : output h r = output h s) : r = s := by
  have f := congrArg Prod.snd a
  have u := congrFun f (r : ℤ)
  have v := congrFun f (s : ℤ)
  simp [output] at u v
  omega

theorem odd_overlap (H : Laws M e h) {p q p' q' s t : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (odd : (p+q)%2 = 1)
    (hp' : 2 ≤ p') (hq' : 2 ≤ q') (odd' : (p'+q')%2 = 1) {c : Config k}
    (a : run M (pair e p q) s = some c) (b : run M (pair e p' q') t = some c) :
    ∃ r, p+q ≤ r ∧ r ≤ p+q+6 ∧ p'+q' ≤ r ∧ r ≤ p'+q'+6 ∧
      EndAt (p+q) r ∧ EndAt (p'+q') r := by
  obtain ⟨r,u,l,m,ar,eq⟩ := odd_tail H hp hq odd a
  obtain ⟨r',u',l',m',ar',eq'⟩ := odd_tail H hp' hq' odd' b
  have e' := output_inj (halt_unique eq eq' (H.2.2 r) (H.2.2 r')).2
  subst r'
  exact ⟨r,l,m,l',m',ar,ar'⟩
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


end SmallTM

namespace SmallControllers
open SmallTM
abbrev Table := Fin 18 → Bool → Option (Move 18)
def rows (u : Table) : Machine 18 := fun i => (u i false,u i true)

lemma replay {u : Table} {p q a b n : ℕ}
    (z : trace (rows u) (codePair 14 p q) n = some (codePair 14 a b)) :
    run (rows u) (pair 14 p q) n = some (pair 14 a b) := by
  have v := trace_ext (M:=rows u) (fun _ _ _ h => h) z
  rwa [unpack_pair,unpack_pair] at v

theorem tooShort {u : Table} {n : ℕ}
    (z : trace (rows u) (codePair 14 2 3) n = some (codePair 14 1 2)) :
    ¬ Laws (rows u) 14 2 := by
  intro h
  obtain ⟨s,_,hs⟩ := h.2.1 2 le_rfl
  have v : run (rows u) (pair 14 2 3) (n+s) = some (output 2 3) := by
    rw [run_add,replay z,Option.bind_some]
    exact hs
  obtain ⟨r,l,_,_,t,_,w⟩ := odd_total h (p:=2) (q:=3) le_rfl (by decide) (by decide)
  have := output_inj (halt_unique v w (h.2.2 _) (h.2.2 _)).2
  omega

theorem tooLong {u : Table} {n : ℕ}
    (z : trace (rows u) (codePair 14 9 2) n = some (codePair 14 11 2)) :
    ¬ Laws (rows u) 14 2 := by
  intro h
  obtain ⟨s,_,hs⟩ := noJumpOdd h (p:=9) (q:=2) (by decide) le_rfl (by decide) (by decide)
  obtain ⟨r,l,_,_,t,_,w⟩ := odd_total h (p:=11) (q:=2) (by decide) le_rfl (by decide)
  have v : run (rows u) (pair 14 9 2) (n+t) = some (output 2 r) := by
    rw [run_add,replay z,Option.bind_some,w]
  have := output_inj (halt_unique hs v (h.2.2 _) (h.2.2 _)).2
  omega

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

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
theorem excluded1 (t : Table) : ¬ Laws (rows (table1 t)) 14 2 := by
  apply tooLong (n:=30)
  rfl
#print axioms excluded1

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
theorem excluded3 (t : Table) : ¬ Laws (rows (table3 t)) 14 2 := by
  apply tooShort (n:=18)
  rfl
#print axioms excluded3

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
theorem excluded4 (t : Table) : ¬ Laws (rows (table4 t)) 14 2 := by
  apply tooShort (n:=16)
  rfl
#print axioms excluded4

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
theorem excluded5 (t : Table) : ¬ Laws (rows (table5 t)) 14 2 := by
  apply tooShort (n:=20)
  rfl
#print axioms excluded5

end SmallControllers
