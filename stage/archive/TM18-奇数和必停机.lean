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
end SmallTM
#print axioms SmallTM.odd_total
#print axioms SmallTM.odd_no_cycle
#print axioms SmallTM.odd_excludes_closed
#print axioms SmallTM.odd_overlap

