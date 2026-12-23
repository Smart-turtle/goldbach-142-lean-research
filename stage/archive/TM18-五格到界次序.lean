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


end SmallTM

namespace Gate
open SmallTM
abbrev Table := Fin 18 → Bool → Option (Move 18)
def rows (u : Table) : Machine 18 := fun i => (u i false,u i true)
def edge (w q : ℕ) : Packed 18 := (8,w,2*(2^(q+1)-1))
variable {M : Machine 18} {w : ℕ}
def Seen (M : Machine 18) (w : ℕ) : Prop := ∀ q : ℕ, 2 ≤ q →
  ∃ s : ℕ, run M (pair 14 3 q) s = some (unpack (edge w q))

lemma join {q n : ℕ} {y : Packed 18}
    (g : Seen M w) (hq : 2 ≤ q) (a : trace M (edge w q) n = some y) :
    ∃ s, run M (pair 14 3 q) s = some (unpack y) := by
  obtain ⟨s,b⟩ := g q hq
  exact ⟨s+n,by rw [run_add,b,Option.bind_some]
                exact trace_ext (M:=M) (fun _ _ _ z => z) a⟩

lemma collide8 {n p q : ℕ} (H : Laws M 14 2) (g : Seen M w)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (bad : ¬(p+q ≤ 11 ∧ (p+q)%2 = 1))
    (a : trace M (edge w 8) n = some (codePair 14 p q)) : False := by
  obtain ⟨s,b⟩ := join g (by decide) a
  rw [unpack_pair] at b
  obtain ⟨t,_,c⟩ := noJumpOdd H (p:=3) (q:=8) (by decide) (by decide)
    (by decide) (by decide)
  exact bad (halt_index H hp hq (remaining c (H.2.2 _) b).2)

lemma collide1 {n : ℕ} (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 8) n = some (codePair 14 1 8)) : False := by
  obtain ⟨s,b⟩ := join g (by decide) a
  rw [unpack_pair] at b
  obtain ⟨t,_,c⟩ := noJumpOdd H (p:=3) (q:=8) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨r,_,d⟩ := H.2.1 8 (by decide)
  have f := (remaining c (H.2.2 _) b).2
  have := output_unique (halt_unique f d (H.2.2 _) (H.2.2 _)).2
  omega

lemma collide3 {n : ℕ} (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 3) n = some (codePair 14 2 4)) : False := by
  obtain ⟨s,b⟩ := join g (by decide) a
  rw [unpack_pair] at b
  obtain ⟨i,_,u⟩ := (H.1 2 4 le_rfl (by decide)).2 (by decide)
  obtain ⟨j,_,v⟩ := H.2.1 5 (by decide)
  have c : run M (pair 14 3 3) (s+i+j) = some (output 2 6) := by
    rw [run_add,run_add,b,Option.bind_some,u,Option.bind_some]
    exact v
  obtain ⟨t,_,d⟩ := (H.1 3 3 (by decide) (by decide)).1 (by decide)
  have := halt_index H (p:=6) (q:=2) (by decide) le_rfl (remaining c (H.2.2 _) d).2
  omega

lemma collide2 {n : ℕ} (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 2) n = some (codePair 14 6 2)) : False := by
  obtain ⟨s,b⟩ := join g le_rfl a
  rw [unpack_pair] at b
  obtain ⟨r,_,_,_,t,_,c⟩ := odd_total H (p:=3) (q:=2) (by decide) le_rfl (by decide)
  have h := halt_index H (p:=3) (q:=2) (by decide) le_rfl c
  have h' := halt_index H (p:=6) (q:=2) (by decide) le_rfl (remaining c (H.2.2 _) b).2
  omega

lemma wrongStop {n : ℕ} {y : Packed 18} (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 8) n = some y)
    (hs : step M (unpack y) = none) (i : ℤ)
    (hi : (unpack y).2 i ≠ (output (k:=18) 2 11).2 i) : False := by
  obtain ⟨s,b⟩ := join g (by decide) a
  obtain ⟨t,_,c⟩ := noJumpOdd H (p:=3) (q:=8) (by decide) (by decide)
    (by decide) (by decide)
  exact hi (congrArg (fun x => x.2 i) (halt_unique b c hs (H.2.2 _)).2)

lemma same8 (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 8) 8 = some (codePair 14 3 8)) : False := by
  obtain ⟨s,b⟩ := g 8 (by decide)
  have r := trace_ext (M:=M) (fun _ _ _ z => z) a
  rw [unpack_pair] at r
  have c : run M (pair 14 3 8) (s+8) = some (pair 14 3 8) := by
    rw [run_add,b,Option.bind_some,r]
  have h0 : run M (pair 14 3 8) 0 = some (pair 14 3 8) := rfl
  have := odd_no_cycle H (by decide) (by decide) (by decide) c h0
  omega

lemma stop2 {n : ℕ} {y : Packed 18} (H : Laws M 14 2) (g : Seen M w)
    (a : trace M (edge w 2) n = some y)
    (hs : step M (unpack y) = none)
    (h5 : (unpack y).2 8 ≠ (output (k:=18) 2 5).2 8)
    (h7 : (unpack y).2 7 ≠ (output (k:=18) 2 7).2 7)
    (h9 : (unpack y).2 7 ≠ (output (k:=18) 2 9).2 7)
    (h11 : (unpack y).2 7 ≠ (output (k:=18) 2 11).2 7) : False := by
  obtain ⟨s,b⟩ := join g le_rfl a
  obtain ⟨r,l,u,_,t,_,c⟩ := odd_total H (p:=3) (q:=2) (by decide) le_rfl (by decide)
  have hn := halt_index H (p:=3) (q:=2) (by decide) le_rfl c
  have d := congrArg (fun x => x.2 7) (halt_unique b c hs (H.2.2 _)).2
  have hr : r=5 ∨ r=7 ∨ r=9 ∨ r=11 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact h5 (congrArg (fun x => x.2 8) (halt_unique b c hs (H.2.2 _)).2)
  · exact h7 d
  · exact h9 d
  · exact h11 d

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def gate0 (t : Table) : Table := fun q x =>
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
  | 8, false => some (false,false,0)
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

lemma exclude0_0 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 0) : False := by
  exact collide8 H g (n:=25) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_1 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 1) : False := by
  exact collide8 H g (n:=21) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_2 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 2) : False := by
  exact wrongStop H g (n:=30) (y:=(2,1,16366)) rfl rfl (4) (by decide)
lemma exclude0_3 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 3) : False := by
  exact collide3 H g (n:=24) rfl
lemma exclude0_4 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 4) : False := by
  exact collide8 H g (n:=19) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_5 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 5) : False := by
  exact wrongStop H g (n:=31) (y:=(2,1,32734)) rfl rfl (5) (by decide)
lemma exclude0_6 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 6) : False := by
  exact collide1 H g (n:=6) rfl
lemma exclude0_7 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 7) : False := by
  exact collide8 H g (n:=27) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_8 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 8) : False := by
  exact collide3 H g (n:=26) rfl
lemma exclude0_9 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 9) : False := by
  exact collide3 H g (n:=22) rfl
lemma exclude0_10 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 10) : False := by
  exact wrongStop H g (n:=26) (y:=(2,1,16366)) rfl rfl (4) (by decide)
lemma exclude0_11 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 11) : False := by
  exact wrongStop H g (n:=32) (y:=(2,1,65470)) rfl rfl (6) (by decide)
lemma exclude0_12 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 12) : False := by
  exact collide3 H g (n:=20) rfl
lemma exclude0_13 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 13) : False := by
  exact collide8 H g (n:=7) (p:=2) (q:=8) (by decide) (by decide) (by decide) rfl
lemma exclude0_14 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 14) : False := by
  exact wrongStop H g (n:=23) (y:=(2,1,8182)) rfl rfl (3) (by decide)
lemma exclude0_15 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 15) : False := by
  exact collide8 H g (n:=30) (p:=4) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_16 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 16) : False := by
  exact wrongStop H g (n:=42) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude0_17 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 17) : False := by
  exact wrongStop H g (n:=38) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude0_18 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 18) : False := by
  exact wrongStop H g (n:=33) (y:=(2,1,130926)) rfl rfl (4) (by decide)
lemma exclude0_19 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 19) : False := by
  exact collide8 H g (n:=25) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_20 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 20) : False := by
  exact wrongStop H g (n:=36) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude0_21 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 21) : False := by
  exact wrongStop H g (n:=27) (y:=(2,1,32734)) rfl rfl (5) (by decide)
lemma exclude0_22 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 22) : False := by
  exact wrongStop H g (n:=8) (y:=(2,17,1022)) rfl rfl (-5) (by decide)
lemma exclude0_23 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 23) : False := by
  exact wrongStop H g (n:=33) (y:=(2,1,130942)) rfl rfl (7) (by decide)
lemma exclude0_24 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 24) : False := by
  exact collide8 H g (n:=27) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_25 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 25) : False := by
  exact collide8 H g (n:=23) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_27 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 27) : False := by
  exact same8 H g rfl
lemma exclude0_28 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 28) : False := by
  exact collide8 H g (n:=21) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude0_29 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 29) : False := by
  exact wrongStop H g (n:=24) (y:=(2,1,16366)) rfl rfl (4) (by decide)
lemma exclude0_30 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 30) : False := by
  exact wrongStop H g (n:=17) (y:=(2,1,8182)) rfl rfl (3) (by decide)
lemma exclude0_31 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (g : Seen (rows (gate0 t)) 31) : False := by
  exact collide8 H g (n:=33) (p:=5) (q:=9) (by decide) (by decide) (by decide) rfl

theorem necessary0 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (hw : w < 32)
    (g : Seen (rows (gate0 t)) w) : w = 26 := by
  have e0 : w ≠ 0 := fun h => exclude0_0 t H (h ▸ g)
  have e1 : w ≠ 1 := fun h => exclude0_1 t H (h ▸ g)
  have e2 : w ≠ 2 := fun h => exclude0_2 t H (h ▸ g)
  have e3 : w ≠ 3 := fun h => exclude0_3 t H (h ▸ g)
  have e4 : w ≠ 4 := fun h => exclude0_4 t H (h ▸ g)
  have e5 : w ≠ 5 := fun h => exclude0_5 t H (h ▸ g)
  have e6 : w ≠ 6 := fun h => exclude0_6 t H (h ▸ g)
  have e7 : w ≠ 7 := fun h => exclude0_7 t H (h ▸ g)
  have e8 : w ≠ 8 := fun h => exclude0_8 t H (h ▸ g)
  have e9 : w ≠ 9 := fun h => exclude0_9 t H (h ▸ g)
  have e10 : w ≠ 10 := fun h => exclude0_10 t H (h ▸ g)
  have e11 : w ≠ 11 := fun h => exclude0_11 t H (h ▸ g)
  have e12 : w ≠ 12 := fun h => exclude0_12 t H (h ▸ g)
  have e13 : w ≠ 13 := fun h => exclude0_13 t H (h ▸ g)
  have e14 : w ≠ 14 := fun h => exclude0_14 t H (h ▸ g)
  have e15 : w ≠ 15 := fun h => exclude0_15 t H (h ▸ g)
  have e16 : w ≠ 16 := fun h => exclude0_16 t H (h ▸ g)
  have e17 : w ≠ 17 := fun h => exclude0_17 t H (h ▸ g)
  have e18 : w ≠ 18 := fun h => exclude0_18 t H (h ▸ g)
  have e19 : w ≠ 19 := fun h => exclude0_19 t H (h ▸ g)
  have e20 : w ≠ 20 := fun h => exclude0_20 t H (h ▸ g)
  have e21 : w ≠ 21 := fun h => exclude0_21 t H (h ▸ g)
  have e22 : w ≠ 22 := fun h => exclude0_22 t H (h ▸ g)
  have e23 : w ≠ 23 := fun h => exclude0_23 t H (h ▸ g)
  have e24 : w ≠ 24 := fun h => exclude0_24 t H (h ▸ g)
  have e25 : w ≠ 25 := fun h => exclude0_25 t H (h ▸ g)
  have e27 : w ≠ 27 := fun h => exclude0_27 t H (h ▸ g)
  have e28 : w ≠ 28 := fun h => exclude0_28 t H (h ▸ g)
  have e29 : w ≠ 29 := fun h => exclude0_29 t H (h ▸ g)
  have e30 : w ≠ 30 := fun h => exclude0_30 t H (h ▸ g)
  have e31 : w ≠ 31 := fun h => exclude0_31 t H (h ▸ g)
  omega
#print axioms necessary0

def gate1 (t : Table) : Table := fun q x =>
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
  | 8, false => some (false,false,0)
  | 9, false => some (true,false,1)
  | 9, true => some (true,true,2)
  | 10, false => some (true,true,15)
  | 10, true => some (true,true,13)
  | 13, true => some (true,true,2)
  | 14, false => some (true,true,9)
  | 14, true => some (false,true,9)
  | 15, false => some (true,true,1)
  | 15, true => some (true,true,15)
  | 17, false => some (false,true,3)
  | 17, true => some (true,false,17)
  | _, _ => t q x

lemma exclude1_0 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 0) : False := by
  exact collide8 H g (n:=29) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_1 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 1) : False := by
  exact collide8 H g (n:=25) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_2 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 2) : False := by
  exact wrongStop H g (n:=4) (y:=(2,3,1022)) rfl rfl (-2) (by decide)
lemma exclude1_3 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 3) : False := by
  exact collide3 H g (n:=28) rfl
lemma exclude1_4 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 4) : False := by
  exact collide8 H g (n:=23) (p:=1) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_6 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 6) : False := by
  exact wrongStop H g (n:=4) (y:=(2,7,1022)) rfl rfl (-3) (by decide)
lemma exclude1_7 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 7) : False := by
  exact collide8 H g (n:=31) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_8 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 8) : False := by
  exact collide3 H g (n:=30) rfl
lemma exclude1_9 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 9) : False := by
  exact collide3 H g (n:=26) rfl
lemma exclude1_10 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 10) : False := by
  exact wrongStop H g (n:=4) (y:=(2,11,1022)) rfl rfl (-4) (by decide)
lemma exclude1_12 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 12) : False := by
  exact collide3 H g (n:=24) rfl
lemma exclude1_13 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 13) : False := by
  exact collide2 H g (n:=46) rfl
lemma exclude1_14 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 14) : False := by
  exact wrongStop H g (n:=4) (y:=(2,15,1022)) rfl rfl (-4) (by decide)
lemma exclude1_15 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 15) : False := by
  exact collide8 H g (n:=34) (p:=4) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_16 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 16) : False := by
  exact wrongStop H g (n:=48) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude1_17 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 17) : False := by
  exact wrongStop H g (n:=44) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude1_18 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 18) : False := by
  exact wrongStop H g (n:=4) (y:=(2,19,1022)) rfl rfl (-5) (by decide)
lemma exclude1_19 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 19) : False := by
  exact collide8 H g (n:=29) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_20 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 20) : False := by
  exact wrongStop H g (n:=42) (y:=(2,1,16374)) rfl rfl (3) (by decide)
lemma exclude1_21 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 21) : False := by
  exact stop2 H g (n:=64) (y:=(2,1,1918)) rfl rfl (by decide) (by decide) (by decide) (by decide)
lemma exclude1_22 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 22) : False := by
  exact wrongStop H g (n:=4) (y:=(2,23,1022)) rfl rfl (-5) (by decide)
lemma exclude1_24 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 24) : False := by
  exact collide8 H g (n:=31) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_25 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 25) : False := by
  exact collide8 H g (n:=27) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_26 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 26) : False := by
  exact wrongStop H g (n:=4) (y:=(2,27,1022)) rfl rfl (-5) (by decide)
lemma exclude1_28 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 28) : False := by
  exact collide8 H g (n:=25) (p:=3) (q:=9) (by decide) (by decide) (by decide) rfl
lemma exclude1_30 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 30) : False := by
  exact wrongStop H g (n:=4) (y:=(2,31,1022)) rfl rfl (-5) (by decide)
lemma exclude1_31 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (g : Seen (rows (gate1 t)) 31) : False := by
  exact collide8 H g (n:=37) (p:=5) (q:=9) (by decide) (by decide) (by decide) rfl

theorem necessary1 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (hw : w < 32)
    (g : Seen (rows (gate1 t)) w) : w = 5 ∨ w = 11 ∨ w = 23 ∨ w = 27 ∨ w = 29 := by
  have e0 : w ≠ 0 := fun h => exclude1_0 t H (h ▸ g)
  have e1 : w ≠ 1 := fun h => exclude1_1 t H (h ▸ g)
  have e2 : w ≠ 2 := fun h => exclude1_2 t H (h ▸ g)
  have e3 : w ≠ 3 := fun h => exclude1_3 t H (h ▸ g)
  have e4 : w ≠ 4 := fun h => exclude1_4 t H (h ▸ g)
  have e6 : w ≠ 6 := fun h => exclude1_6 t H (h ▸ g)
  have e7 : w ≠ 7 := fun h => exclude1_7 t H (h ▸ g)
  have e8 : w ≠ 8 := fun h => exclude1_8 t H (h ▸ g)
  have e9 : w ≠ 9 := fun h => exclude1_9 t H (h ▸ g)
  have e10 : w ≠ 10 := fun h => exclude1_10 t H (h ▸ g)
  have e12 : w ≠ 12 := fun h => exclude1_12 t H (h ▸ g)
  have e13 : w ≠ 13 := fun h => exclude1_13 t H (h ▸ g)
  have e14 : w ≠ 14 := fun h => exclude1_14 t H (h ▸ g)
  have e15 : w ≠ 15 := fun h => exclude1_15 t H (h ▸ g)
  have e16 : w ≠ 16 := fun h => exclude1_16 t H (h ▸ g)
  have e17 : w ≠ 17 := fun h => exclude1_17 t H (h ▸ g)
  have e18 : w ≠ 18 := fun h => exclude1_18 t H (h ▸ g)
  have e19 : w ≠ 19 := fun h => exclude1_19 t H (h ▸ g)
  have e20 : w ≠ 20 := fun h => exclude1_20 t H (h ▸ g)
  have e21 : w ≠ 21 := fun h => exclude1_21 t H (h ▸ g)
  have e22 : w ≠ 22 := fun h => exclude1_22 t H (h ▸ g)
  have e24 : w ≠ 24 := fun h => exclude1_24 t H (h ▸ g)
  have e25 : w ≠ 25 := fun h => exclude1_25 t H (h ▸ g)
  have e26 : w ≠ 26 := fun h => exclude1_26 t H (h ▸ g)
  have e28 : w ≠ 28 := fun h => exclude1_28 t H (h ▸ g)
  have e30 : w ≠ 30 := fun h => exclude1_30 t H (h ▸ g)
  have e31 : w ≠ 31 := fun h => exclude1_31 t H (h ▸ g)
  omega
#print axioms necessary1
/-- h counts displacements from the first cell. The right block has not been read. -/
def jump (b : Bool) : ℤ := if b then 1 else -1
def writeAt (x : Config 18) (a d : Bool) (s : Fin 18) : Config 18 :=
  (s,fun i => if i+jump d = 0 then a else x.2 (i+jump d))
inductive Before (M : Machine 18) : Config 18 → ℤ → Config 18 → ℕ → Prop
  | start (x) : Before M x 0 x 0
  | add {x y h n a d s} (r : Before M x h y n) (l : h < 4)
      (u : readCell M y.1 (y.2 0) = some (a,d,s)) :
      Before M x (h+jump d) (writeAt y a d s) (n+1)

def overlay (x : Config 18) (h : ℤ) (f : ℤ → Bool) : Config 18 :=
  (x.1,fun i => if i+h < 4 then x.2 i else f (i+h))

lemma overlay_run {x y h n} (r : Before M x h y n) (f : ℤ → Bool) :
    run M (overlay x 0 f) n = some (overlay y h f) := by
  induction r with
  | start => rfl
  | @add y h n a d s r l u ih =>
    rw [run_add,ih,Option.bind_some]
    change (readCell M (overlay y h f).1 ((overlay y h f).2 0)).map
      (fun m => writeAt (overlay y h f) m.1 m.2.1 m.2.2) = _
    have z : readCell M (overlay y h f).1 ((overlay y h f).2 0) = some (a,d,s) := by
      simpa [overlay,l] using u
    rw [z, Option.map_some]
    congr 1
    refine Prod.ext rfl ?_
    funext i
    change (if i+jump d=0 then a else if i+jump d+h<4 then y.2 (i+jump d)
      else f (i+jump d+h)) = (if i+(h+jump d)<4 then
      (if i+jump d=0 then a else y.2 (i+jump d)) else f (i+(h+jump d)))
    rw [show i+jump d+h = i+(h+jump d) by omega]
    split_ifs <;> first | rfl | omega

def suffix (q : ℕ) (i : ℤ) := decide (5 ≤ i ∧ i ≤ (q:ℤ)+5)

lemma overlay_pair (q u : ℕ) :
    overlay (pair (k:=18) 14 3 u) 0 (suffix q) = pair 14 3 q := by
  refine Prod.ext rfl ?_
  funext i
  simp [overlay,pair,suffix]
  split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

lemma overlay_edge {y : Config 18} (hy : y.1=8)
    (left : ∀ j, y.2 (Int.negSucc j) = w.testBit j) (q : ℕ) :
    overlay y 4 (suffix q) = unpack (edge w q) := by
  refine Prod.ext hy ?_
  funext i
  cases i with
  | negSucc j => simp [overlay,unpack,edge,left,show Int.negSucc j + 4 < 4 by omega]
  | ofNat j =>
    have v : 2*(2^(q+1)-1) = Nat.bit false (2^(q+1)-1) := by simp [Nat.bit]
    cases j with
    | zero =>
      change (if Int.ofNat 0 + 4 < 4 then y.2 (Int.ofNat 0) else suffix q (Int.ofNat 0 + 4)) =
        (2*(2^(q+1)-1)).testBit 0
      rw [v, Nat.testBit_bit_zero]
      simp [suffix]
    | succ j =>
      change (if Int.ofNat (j+1) + 4 < 4 then y.2 (Int.ofNat (j+1)) else
        suffix q (Int.ofNat (j+1) + 4)) = (2*(2^(q+1)-1)).testBit (j+1)
      rw [v, Nat.testBit_bit_succ, Nat.testBit_two_pow_sub_one]
      apply Bool.eq_iff_iff.mpr
      rw [show Int.ofNat (j+1) = (j:ℤ)+1 from rfl]
      rw [ite_eq_right (show ¬ (j:ℤ)+1 + 4 < 4 by omega)]
      simp only [suffix,decide_eq_true_eq]
      omega

def read5 (y : Config 18) :=
  Nat.bit (y.2 (-1)) (Nat.bit (y.2 (-2)) (Nat.bit (y.2 (-3)) (Nat.bit (y.2 (-4)) (Nat.bit (y.2 (-5)) 0))))

lemma read5_lt (y : Config 18) : read5 y < 32 := by
  unfold read5
  cases y.2 (-1) <;> cases y.2 (-2) <;> cases y.2 (-3) <;> cases y.2 (-4) <;> cases y.2 (-5) <;> decide

lemma read5_ok {y : Config 18} (blankLeft : ∀ i : ℤ, i < -5 → y.2 i = false) :
    ∀ j, y.2 (Int.negSucc j) = (read5 y).testBit j := by
  intro j
  match j with
  | 0 => exact (Nat.testBit_bit_zero _ _).symm
  | 1 => simp [read5,Nat.testBit_bit_succ]
  | 2 => simp [read5,Nat.testBit_bit_succ]
  | 3 => simp [read5,Nat.testBit_bit_succ]
  | 4 => simp [read5,Nat.testBit_bit_succ]
  | j+5 =>
    rw [blankLeft _ (by omega)]
    simp [read5,Nat.testBit_bit_succ]

lemma seen_of_before {q n : ℕ} {y : Config 18}
    (r : Before M (pair 14 3 q) 4 y n) (hy : y.1 = 8)
    (b : ∀ i : ℤ, i < -5 → y.2 i = false) : Seen M (read5 y) := by
  intro u _
  have z := overlay_run r (suffix u)
  rw [overlay_pair, overlay_edge hy (read5_ok b)] at z
  exact ⟨n,z⟩

theorem firstWithScratch (t : Table) (H : Laws (rows (gate1 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Before (rows (gate1 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) (b : ∀ i : ℤ, i < -5 → y.2 i = false) :
    read5 y = 5 ∨ read5 y = 11 ∨ read5 y = 23 ∨ read5 y = 27 ∨ read5 y = 29 :=
  necessary1 t H (read5_lt y) (seen_of_before r hy b)

#print axioms firstWithScratch
inductive Bounded (M : Machine 18) : Config 18 → ℤ → Config 18 → ℕ → Prop
  | start (x) : Bounded M x 0 x 0
  | add {x y h n a d s} (r : Bounded M x h y n) (l : -1 ≤ h ∧ h < 4)
      (u : readCell M y.1 (y.2 0) = some (a,d,s)) :
      Bounded M x (h+jump d) (writeAt y a d s) (n+1)

def boxed (x : Config 18) (h : ℤ) (f : ℤ → Bool) : Config 18 :=
  (x.1,fun i => if -1 ≤ i+h ∧ i+h < 4 then x.2 i else f (i+h))

lemma boxed_run {x y h n} (r : Bounded M x h y n) (f : ℤ → Bool) :
    run M (boxed x 0 f) n = some (boxed y h f) := by
  induction r with
  | start => rfl
  | @add y h n a d s r l u ih =>
    rw [run_add,ih,Option.bind_some]
    change (readCell M (boxed y h f).1 ((boxed y h f).2 0)).map
      (fun m => writeAt (boxed y h f) m.1 m.2.1 m.2.2) = _
    have z : readCell M (boxed y h f).1 ((boxed y h f).2 0) = some (a,d,s) := by
      simpa [boxed,l.1,l.2] using u
    rw [z, Option.map_some]
    congr 1
    refine Prod.ext rfl ?_
    funext i
    change (if i+jump d=0 then a else if -1 ≤ i+jump d+h ∧ i+jump d+h<4 then y.2 (i+jump d)
      else f (i+jump d+h)) = (if -1 ≤ i+(h+jump d) ∧ i+(h+jump d)<4 then
      (if i+jump d=0 then a else y.2 (i+jump d)) else f (i+(h+jump d)))
    rw [show i+jump d+h = i+(h+jump d) by omega]
    split_ifs <;> first | rfl | omega


def twoLeft (i : ℤ) : Bool := decide (i = -3 ∨ i = -2)
lemma boxed_pair (q u : ℕ) :
    boxed (pair (k:=18) 14 3 u) 0 (suffix q) = pair 14 3 q := by
  refine Prod.ext rfl ?_
  funext i
  simp [boxed,pair,suffix]
  split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

lemma boxed_second (u : ℕ) :
    boxed (pair (k:=18) 14 3 u) 0 twoLeft = unpack (k:=18) (14,6,15) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j+3 =>
      have h : (6:ℕ).testBit (j+3) = false := by
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        change (0:ℕ).testBit j = false
        simp
      change (if -1 ≤ Int.negSucc (j+3) + 0 ∧ Int.negSucc (j+3) + 0 < 4 then (pair (k:=18) 14 3 u).2 (Int.negSucc (j+3)) else twoLeft (Int.negSucc (j+3)+0)) = (6:ℕ).testBit (j+3)
      rw [h, ite_eq_right (by omega)]
      simp only [twoLeft,decide_eq_false_iff_not]
      omega
  | ofNat j =>
    have z : Int.ofNat j = (j:ℤ) := rfl
    change (if -1 ≤ (j:ℤ)+0 ∧ (j:ℤ)+0 < 4 then (pair (k:=18) 14 3 u).2 j
      else twoLeft ((j:ℤ)+0)) = (2^4-1:ℕ).testBit j
    rw [Nat.testBit_two_pow_sub_one]
    clear z
    simp [pair,twoLeft]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

lemma boxed_seen {q n : ℕ} {y : Config 18}
    (r : Bounded M (pair 14 3 q) 4 y n) (hy : y.1 = 8) : Seen M (read5 y) := by
  intro u _
  let v := boxed y 4 (suffix u)
  have a : read5 v = read5 y := by rfl
  have b : ∀ i : ℤ, i < -5 → v.2 i = false := by
    intro i hi
    change (if -1 ≤ i+4 ∧ i+4 < 4 then y.2 i else suffix u (i+4)) = false
    rw [ite_eq_right (by omega)]
    simp [suffix]; omega
  have p : overlay v 4 (suffix u) = v := by
    refine Prod.ext rfl ?_
    funext i
    simp only [overlay,v,boxed]
    split_ifs <;> first | rfl | omega
  have z := boxed_run r (suffix u)
  rw [boxed_pair] at z
  have e := overlay_edge (y:=v) hy (read5_ok b) u
  rw [p,a] at e
  exact ⟨n,z.trans (congrArg some e)⟩

lemma boxed_end {y : Config 18} (hy : y.1 = 8) (h : read5 y = 26) :
    boxed y 4 twoLeft = unpack (k:=18) (8,122,0) := by
  refine Prod.ext hy ?_
  funext i
  cases i with
  | ofNat j =>
    change (if -1 ≤ (j:ℤ)+4 ∧ (j:ℤ)+4 < 4 then y.2 j else twoLeft ((j:ℤ)+4)) = (0:ℕ).testBit j
    rw [ite_eq_right (by omega)]
    simp [twoLeft]
    omega
  | negSucc j =>
    have a := congrArg (fun z : ℕ => z.testBit j) h
    match j with
    | 0 =>
      change y.2 (-1) = (26:ℕ).testBit 0
      simpa [read5] using a
    | 1 =>
      change y.2 (-2) = (26:ℕ).testBit 1
      simpa [read5,Nat.testBit_bit_succ] using a
    | 2 =>
      change y.2 (-3) = (26:ℕ).testBit 2
      simpa [read5,Nat.testBit_bit_succ] using a
    | 3 =>
      change y.2 (-4) = (26:ℕ).testBit 3
      simpa [read5,Nat.testBit_bit_succ] using a
    | 4 =>
      change y.2 (-5) = (26:ℕ).testBit 4
      simpa [read5,Nat.testBit_bit_succ] using a
    | 5 => rfl
    | 6 => rfl
    | j+7 =>
      have f : (122:ℕ).testBit (j+7) = false := by
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        change (0:ℕ).testBit j = false
        simp
      change (if -1 ≤ Int.negSucc (j+7) + 4 ∧ Int.negSucc (j+7) + 4 < 4 then y.2 (Int.negSucc (j+7)) else twoLeft (Int.negSucc (j+7)+4)) = (122:ℕ).testBit (j+7)
      rw [f, ite_eq_right (by omega)]
      simp only [twoLeft,decide_eq_false_iff_not]
      omega

theorem impossibleBounded (t : Table) (H : Laws (rows (gate0 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Bounded (rows (gate0 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) : False := by
  have h := necessary0 t H (read5_lt y) (boxed_seen r hy)
  have z := boxed_run r twoLeft
  rw [boxed_second,boxed_end hy h] at z
  let M := rows (gate0 t)
  have init : trace M (codePair 14 2 3) 4 = some (14,6,15) := rfl
  have done : trace M (8,122,0) 33 = some (codePair 14 4 2) := rfl
  have p := trace_ext (M:=M) (fun _ _ _ a => a) init
  have v := trace_ext (M:=M) (fun _ _ _ a => a) done
  rw [unpack_pair] at p v
  have f : run M (pair 14 2 3) (4+n+33) = some (pair 14 4 2) := by
    rw [run_add,run_add,p,Option.bind_some]
    exact (congrArg (fun x => Option.bind x (fun c => run M c 33)) z).trans v
  obtain ⟨s,_,_,_,j,_,hs⟩ := odd_total H (p:=2) (q:=3) le_rfl (by decide) (by decide)
  have e := halt_index H (p:=2) (q:=3) (by decide) (by decide) hs
  have e' := halt_index H (p:=4) (q:=2) (by decide) le_rfl (remaining hs (H.2.2 _) f).2
  omega

#print axioms impossibleBounded

/-- A prefix that respects the window cannot have already produced (5,2).
    Even its leftmost head position has no 1 nine cells to the right. -/
lemma noEarly {q n : ℕ} {y : Config 18} {h : ℤ}
    (r : Bounded M (pair 14 3 q) h y n) {i : ℕ} (hi : i < n) :
    run M (pair 14 3 2) i ≠ some (pair 14 5 2) := by
  induction r with
  | start => omega
  | @add z g k a d s u l _ ih =>
    by_cases b : i < k
    · exact ih b
    have ik : i = k := by omega
    have e := boxed_run u (suffix 2)
    rw [boxed_pair] at e
    intro eq
    rw [ik,e] at eq
    have f := congrArg (fun x : Config 18 => x.2 9) (Option.some.inj eq)
    change (if -1 ≤ 9+g ∧ 9+g < 4 then z.2 9 else suffix 2 (9+g)) = true at f
    rw [ite_eq_right (by omega)] at f
    simp [suffix] at f
    omega

def couldBeFive (x : Packed 18) : Bool :=
  x.1 == 14 && x.2.2.testBit 9 && !(x.2.2.testBit 6) && x.2.2.testBit 0

lemma mustBeFlagged {x : Packed 18} (a : unpack x = pair 14 5 2) :
    couldBeFive x = true := by
  have e : x.1 = 14 := congrArg Prod.fst a
  have v : x.2.2.testBit 9 = true := congrArg (fun y => y.2 9) a
  have w : x.2.2.testBit 6 = false := congrArg (fun y => y.2 6) a
  have t : x.2.2.testBit 0 = true := congrArg (fun y => y.2 0) a
  simp [couldBeFive,e,v,w,t]

def clearFive (m : Machine 18) : ℕ → Packed 18 → Bool
  | 0, _ => true
  | n+1, x => !couldBeFive x && (match tinyStep m x with
    | none => false
    | some z => clearFive m n z)

lemma clearFive_ok {x : Packed 18} {n : ℕ} (c : clearFive M n x = true)
    {i : ℕ} (hi : i < n) : run M (unpack x) i ≠ some (pair 14 5 2) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [clearFive,Bool.and_eq_true] at c
    cases i with
    | zero =>
      intro u
      have z := mustBeFlagged (Option.some.inj u)
      have := c.1
      simp [z] at this
    | succ i =>
      obtain ⟨_,d⟩ := c
      cases r : tinyStep M x with
      | none => simp [r] at d
      | some y =>
        have s : run M (unpack x) 1 = some (unpack y) :=
          step_ext (M:=M) (fun _ _ _ t => t) r
        rw [Nat.add_comm,run_add,s,Option.bind_some]
        exact ih (x:=y) (by simpa [r] using d) (by omega)

set_option maxRecDepth 8000 in
theorem noSkip (t : Table) (H : Laws (rows (gate1 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Bounded (rows (gate1 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) : read5 y ≠ 29 := by
  intro bad
  let M := rows (gate1 t)
  let v := boxed y 4 (suffix 2)
  have a : read5 v = 29 := bad
  have b : ∀ i : ℤ, i < -5 → v.2 i = false := by
    intro i hi
    change (if -1 ≤ i+4 ∧ i+4 < 4 then y.2 i else suffix 2 (i+4)) = false
    rw [ite_eq_right (by omega)]
    simp [suffix]; omega
  have p : overlay v 4 (suffix 2) = v := by
    refine Prod.ext rfl ?_
    funext i
    simp only [overlay,v,boxed]
    split_ifs <;> first | rfl | omega
  have z := boxed_run r (suffix 2)
  rw [boxed_pair] at z
  have e := overlay_edge (y:=v) hy (read5_ok b) 2
  rw [p,a] at e
  have cut : run M (pair 14 3 2) n = some (unpack (edge 29 2)) :=
    z.trans (congrArg some e)
  have last : trace M (edge 29 2) 47 = some (codePair 14 7 2) := rfl
  have reach := trace_ext (M:=M) (fun _ _ _ u => u) last
  rw [unpack_pair] at reach
  have through : run M (pair 14 3 2) (n+47) = some (pair 14 7 2) := by
    rw [run_add,cut,Option.bind_some,reach]
  obtain ⟨i,_,u⟩ := (H.1 3 2 (by decide) le_rfl).1 (by decide)
  obtain ⟨j,hj,w⟩ := (H.1 5 2 (by decide) le_rfl).1 (by decide)
  have next : run M (pair 14 3 2) (i+j) = some (pair 14 7 2) := by
    rw [run_add,u,Option.bind_some]
    exact w
  have k := odd_no_cycle H (p:=3) (q:=2) (by decide) le_rfl (by decide) through next
  have l : n ≤ i := by
    by_contra! g
    exact noEarly r g u
  have f : clearFive M 47 (edge 29 2) = true := rfl
  apply clearFive_ok f (i:=i-n) (by omega)
  have u' : run M (pair 14 3 2) i = some (pair 14 5 2) := u
  rw [show i=n+(i-n) by omega,run_add,cut,Option.bind_some] at u'
  exact u'

theorem fourCodes (t : Table) (H : Laws (rows (gate1 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Bounded (rows (gate1 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) :
    read5 y = 5 ∨ read5 y = 11 ∨ read5 y = 23 ∨ read5 y = 27 := by
  have f := necessary1 t H (read5_lt y) (boxed_seen r hy)
  have n29 := noSkip t H r hy
  omega

#print axioms noSkip
#print axioms fourCodes
end Gate
