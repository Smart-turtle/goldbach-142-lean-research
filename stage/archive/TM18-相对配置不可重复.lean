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



/-- A bounded number of applications of the mathematical rule.
The bound in this definition counts pairs, not machine steps. -/
def reduced : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, q => (p,q)
  | r+1, p, q =>
    if p = 1 then (p,q)
    else if p.Prime ∧ q.Prime then reduced r (p+q) 2
    else reduced r (p-1) (q+1)

def floorSum (z : ℕ × ℕ) := z.1 + z.2

theorem reduced_run (H : Laws M e h) (r : ℕ) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    1 ≤ (reduced r p q).1 ∧ 2 ≤ (reduced r p q).2 ∧
    ∃ u, run M (pair e p q) u = some (pair e (reduced r p q).1 (reduced r p q).2) := by
  induction r generalizing p q with
  | zero => exact ⟨hp,hq,0,rfl⟩
  | succ r ih =>
    rw [reduced]
    split
    · exact ⟨hp,hq,0,rfl⟩
    next hne =>
      have hp2 : 2 ≤ p := by omega
      split
      next hpr =>
        obtain ⟨t,_,ht⟩ := (H.1 _ _ hp2 hq).1 hpr
        obtain ⟨a,b,u,hu⟩ := ih (p:=p+q) (q:=2) (by omega) le_rfl
        exact ⟨a,b,t+u,by rw [run_add,ht,Option.bind_some,hu]⟩
      next hpr =>
        obtain ⟨t,_,ht⟩ := (H.1 _ _ hp2 hq).2 hpr
        obtain ⟨a,b,u,hu⟩ := ih (p:=p-1) (q:=q+1) (by omega) (by omega)
        exact ⟨a,b,t+u,by rw [run_add,ht,Option.bind_some,hu]⟩

theorem refined_halt (H : Laws M e h) (r : ℕ) {p q t j : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ht : run M (pair e p q) t = some (output h j)) :
    floorSum (reduced r p q) ≤ j := by
  obtain ⟨a,b,u,hu⟩ := reduced_run H r hp hq
  exact (halt_index H a b (remaining ht (H.2.2 j) hu).2).1

theorem reduced_exit (H : Laws M e h) (r : ℕ) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hd : (reduced r p q).1 = 1) :
    reaches M (pair e p q) (output h (floorSum (reduced r p q))) := by
  obtain ⟨_,b,u,hu⟩ := reduced_run H r hp hq
  obtain ⟨v,hv,hf⟩ := H.2.1 _ b
  rw [hd] at hu
  refine ⟨u+v,by omega,?_⟩
  rw [run_add,hu,Option.bind_some,floorSum,hd,Nat.add_comm 1,hf]

/-- A collision forces a common terminating output whenever the first
input is known to terminate. This includes inputs with an even total. -/
theorem no_lower_collision (H : Laws M e h) {p q a b s t r v : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hd : (reduced r p q).1 = 1)
    (hlt : floorSum (reduced r p q) < floorSum (reduced v a b))
    {c : Config k} (hu : run M (pair e p q) s = some c)
    (hv : run M (pair e a b) t = some c) : False := by
  obtain ⟨n,_,hn⟩ := reduced_exit H r hp hq hd
  have ht := (remaining hn (H.2.2 _) hu).2
  have hx : run M (pair e a b) (t+(n-s)) =
      some (output h (floorSum (reduced r p q))) := by
    rw [run_add,hv,Option.bind_some,ht]
  exact Nat.not_le_of_lt hlt (refined_halt H v ha hb hx)

theorem no_merge_24_22 (H : Laws M e h) {s t : ℕ} {c : Config k}
    (a : run M (pair e 2 4) s = some c)
    (b : run M (pair e 2 2) t = some c) : False :=
  no_lower_collision (r:=1) (v:=3) H (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a b


/-- At a fixed sum, either a pair of primes is used or a terminal
configuration is reached. No Goldbach hypothesis is needed. -/
theorem higher_or_stop (H : Laws M e h) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    reaches M (pair e p q) (pair e (p+q) 2) ∨
    ∃ n, reaches M (pair e p q) (output h n) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases u : p = 1
    · subst p
      exact .inr ⟨q+1, H.2.1 _ hq⟩
    have hp' : 2 ≤ p := by omega
    by_cases pr : p.Prime ∧ q.Prime
    · exact .inl ((H.1 _ _ hp' hq).1 pr)
    have r := (H.1 _ _ hp' hq).2 pr
    rcases ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) with a | ⟨n,b⟩
    · rw [show p-1+(q+1) = p+q by omega] at a
      exact .inl (concat r a)
    · exact .inr ⟨n,concat r b⟩

theorem large_or_stop (H : Laws M e h) (b : ℕ) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (∃ a, b+1 ≤ a ∧ reaches M (pair e p q) (pair e a 2)) ∨
    ∃ n, reaches M (pair e p q) (output h n) := by
  induction b generalizing p q with
  | zero =>
    rcases higher_or_stop H hp hq with r|r
    · exact .inl ⟨p+q,by omega,r⟩
    · exact .inr r
  | succ b ih =>
    rcases ih hp hq with ⟨a,ha,r⟩ | r
    · rcases higher_or_stop H (show 1 ≤ a by omega) (show 2 ≤ 2 by omega) with t | ⟨n,t⟩
      · exact .inl ⟨a+2,by omega,concat r t⟩
      · exact .inr ⟨n,concat r t⟩
    · exact .inr r

lemma finite_right {p q t : ℕ} {c : Config k}
    (hr : run M (pair e p q) t = some c) (i : ℤ) (hi : ↑p + ↑q + 2 + ↑t < i) :
    c.2 i = false := by
  induction t generalizing c i with
  | zero =>
    change some (pair e p q) = _ at hr
    cases hr
    simp [pair]
    omega
  | succ t ih =>
    change (run M (pair e p q) t).bind (step M) = _ at hr
    cases hx : run M (pair e p q) t with
    | none => rw [hx] at hr; contradiction
    | some d =>
      rw [hx,Option.bind_some] at hr
      unfold step at hr
      dsimp only at hr
      cases hz : (if d.2 0 then (M d.1).2 else (M d.1).1) with
      | none => rw [hz] at hr; contradiction
      | some val =>
        obtain ⟨b,r,w⟩ := val
        rw [hz,Option.map_some] at hr
        cases hr
        cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true]
        · rw [ite_eq_right (by omega)]
          exact ih hx _ (by omega)
        · rw [ite_eq_right (by omega)]
          exact ih hx _ (by omega)

theorem short_prefix {x c : Config k} {s t : ℕ}
    (hx : run M x s = some c) (hy : run M x t = some c) (hlt : s < t)
    (j : ℕ) : ∃ i, i < t ∧ run M x j = run M x i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < t
    · exact ⟨j,h,rfl⟩
    obtain ⟨i,hi,he⟩ := ih (s+(j-t)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [← he,show j = t+(j-t) by omega,run_add,hy]
    rw [show t+(j-t)-t = j-t by omega,run_add,hx]

theorem no_cycle (H : Laws M e h) {p q s t : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {c : Config k} (hs : run M (pair e p q) s = some c)
    (ht : run M (pair e p q) t = some c) (lt : s < t) : False := by
  rcases large_or_stop H (p+q+3+t) hp hq with ⟨a,ha,j,_,hj⟩ | ⟨n,j,_,hj⟩
  · obtain ⟨i,hi,he⟩ := short_prefix hs ht lt j
    rw [he] at hj
    have z := finite_right hj a (by omega)
    simp [pair] at z
  · have hb := (remaining hj (H.2.2 _) ht).1
    obtain ⟨i,hi,he⟩ := short_prefix hs ht lt (j+1)
    rw [run_add,hj,Option.bind_some] at he
    change step M (output h n) = _ at he
    rw [H.2.2 _] at he
    rw [show t = i + (t-i) by omega,run_add,←he] at ht
    contradiction

theorem forbidden_join (H : Laws M e h) {p q s t : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {c target next : Config k}
    (hs : run M (pair e p q) s = some c) (ht : run M next t = some c)
    (early : ∀ i, i ≤ s → run M (pair e p q) i ≠ some target)
    (force : reaches M (pair e p q) target) (later : ∃ j, run M target j = some next) :
    False := by
  obtain ⟨a,_,ha⟩ := force
  have hlt : s < a := Nat.lt_of_not_ge (fun v => early a v ha)
  obtain ⟨b,hb⟩ := later
  have hc : run M (pair e p q) (a+(b+t)) = some c := by
    rw [run_add,ha,Option.bind_some,run_add,hb,Option.bind_some,ht]
  exact no_cycle H hp hq hs hc (by omega)

end SmallTM
#print axioms SmallTM.higher_or_stop
#print axioms SmallTM.large_or_stop
#print axioms SmallTM.finite_right
#print axioms SmallTM.short_prefix
#print axioms SmallTM.no_cycle
#print axioms SmallTM.forbidden_join
