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

theorem necessary0 (t : Table) (H : Laws (rows (gate0 t)) 14 2) (hw : w < 16)
    (g : Seen (rows (gate0 t)) w) : False := by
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

theorem necessary1 (t : Table) (H : Laws (rows (gate1 t)) 14 2) (hw : w < 16)
    (g : Seen (rows (gate1 t)) w) : w = 5 ∨ w = 11 := by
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

def read4 (y : Config 18) :=
  Nat.bit (y.2 (-1)) (Nat.bit (y.2 (-2)) (Nat.bit (y.2 (-3)) (Nat.bit (y.2 (-4)) 0)))

lemma read4_lt (y : Config 18) : read4 y < 16 := by
  unfold read4
  cases y.2 (-1) <;> cases y.2 (-2) <;> cases y.2 (-3) <;> cases y.2 (-4) <;> decide

lemma read4_ok {y : Config 18} (blankLeft : ∀ i : ℤ, i < -4 → y.2 i = false) :
    ∀ j, y.2 (Int.negSucc j) = (read4 y).testBit j := by
  intro j
  match j with
  | 0 => exact (Nat.testBit_bit_zero _ _).symm
  | 1 => simp [read4,Nat.testBit_bit_succ]
  | 2 => simp [read4,Nat.testBit_bit_succ]
  | 3 => simp [read4,Nat.testBit_bit_succ]
  | j+4 =>
    rw [blankLeft _ (by omega)]
    simp [read4,Nat.testBit_bit_succ]

lemma seen_of_before {q n : ℕ} {y : Config 18}
    (r : Before M (pair 14 3 q) 4 y n) (hy : y.1 = 8)
    (b : ∀ i : ℤ, i < -4 → y.2 i = false) : Seen M (read4 y) := by
  intro u _
  have z := overlay_run r (suffix u)
  rw [overlay_pair, overlay_edge hy (read4_ok b)] at z
  exact ⟨n,z⟩

theorem noFirst (t : Table) (H : Laws (rows (gate0 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Before (rows (gate0 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) (b : ∀ i : ℤ, i < -4 → y.2 i = false) : False :=
  necessary0 t H (read4_lt y) (seen_of_before r hy b)

theorem firstTwo (t : Table) (H : Laws (rows (gate1 t)) 14 2)
    {q n : ℕ} {y : Config 18} (r : Before (rows (gate1 t)) (pair 14 3 q) 4 y n)
    (hy : y.1 = 8) (b : ∀ i : ℤ, i < -4 → y.2 i = false) :
    read4 y = 5 ∨ read4 y = 11 :=
  necessary1 t H (read4_lt y) (seen_of_before r hy b)

#print axioms noFirst
#print axioms firstTwo

end Gate
