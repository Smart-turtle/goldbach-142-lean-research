import Conjectures.Goldbach.TmShiftedTrialCore

/- A two-step descent for the 18-state search. Every divisor tested has
   the parity of the input. For even inputs at least 4, the final candidate
   2 is enough. For odd inputs the largest proper divisor has odd parity.
   The input 2 uses the separate immediate exit. -/
namespace StrideTwo
open ShiftTrial

inductive Walk (n : ℕ) : ℕ → ℕ → Prop where
  | hit {d} : d ∣ n → Walk n d d
  | back {d t} : 2 < d → ¬ d ∣ n → Walk n (d-2) t → Walk n d t

def floorDiv (n : ℕ) := if n % 2 = 0 then 2 else divMax n

lemma floorFacts {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ floorDiv n ∧ floorDiv n + 2 ≤ n ∧ floorDiv n ∣ n ∧
    floorDiv n % 2 = n % 2 ∧ (n.Prime ↔ floorDiv n = 1) := by
  obtain ⟨h1,h2,h3,_,h5⟩ := factors hn
  unfold floorDiv
  split
  · rename_i he
    have h := Nat.dvd_of_mod_eq_zero he
    have hnp : ¬ n.Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 h with x | x <;> omega
    exact ⟨by omega, by omega, h, by omega, by simp [hnp]⟩
  · rename_i he
    have ho : divMax n % 2 ≠ 0 := by
      intro h
      exact he (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) h3))
    exact ⟨h1,h2,h3,by omega,h5⟩

lemma find {n d : ℕ} (hn : 3 ≤ n) (hd : floorDiv n ≤ d) (he : d % 2 = n % 2) :
    ∃ t, Walk n d t ∧ floorDiv n ≤ t ∧ t ≤ d ∧ t ∣ n := by
  by_cases h : d ∣ n
  · exact ⟨d,.hit h,hd,le_rfl,h⟩
  obtain ⟨h1,_,h3,h4,_⟩ := floorFacts hn
  have hnq : d ≠ floorDiv n := by rintro rfl; exact h h3
  obtain ⟨t,w,h₁,h₂,h₃⟩ := find (d:=d-2) hn (by omega) (by omega)
  exact ⟨t,.back (by omega) h w,h₁,by omega,h₃⟩
termination_by d
decreasing_by omega

theorem trial {n : ℕ} (hn : 3 ≤ n) :
    ∃ t, Walk n (n-2) t ∧ 1 ≤ t ∧ t+2 ≤ n ∧ t ∣ n ∧ (n.Prime ↔ t = 1) := by
  obtain ⟨h1,h2,_,_,h5⟩ := floorFacts hn
  obtain ⟨t,w,h₁,h₂,h₃⟩ := find (d:=n-2) hn (by omega) (by omega)
  refine ⟨t,w,by omega,by omega,h₃,?_,fun ht => h5.mpr (by omega)⟩
  intro hp
  exact (hp.eq_one_or_self_of_dvd t h₃).resolve_right (by omega)

theorem unique {n d a b : ℕ} (h : Walk n d a) (h' : Walk n d b) : a = b := by
  induction h with
  | hit hx =>
    cases h' with
    | hit => rfl
    | back _ h => exact False.elim (h hx)
  | back _ hx _ ih =>
    cases h' with
    | hit h => exact False.elim (hx h)
    | back _ _ hr => exact ih hr

theorem account {n d t : ℕ} (h : Walk n d t) :
    ∃ k, d = t + k * 2 ∧ ∀ i, i < k → ¬ (d - i * 2) ∣ n := by
  induction h with
  | hit _ => exact ⟨0,by omega,by intro i hi; omega⟩
  | @back d t hd h _ ih =>
    obtain ⟨k, hk, hn⟩ := ih
    refine ⟨k+1,by omega,?_⟩
    intro i hi
    cases i with
    | zero => simpa using h
    | succ j =>
      rw [show d-(j+1)*2 = d-2-j*2 by omega]
      exact hn j (by omega)

theorem primeCost {n t : ℕ} (hp : n.Prime) (h : Walk n (n-2) t) (hn : 3 ≤ n) :
    t = 1 ∧ ∃ k, n-2 = k*2 + 1 ∧ ∀ i, i < k → ¬ (n-2-i*2) ∣ n := by
  obtain ⟨j,x,_,_,_,ht⟩ := trial hn
  have e := (unique h x).trans (ht.mp hp)
  obtain ⟨k,hk,hf⟩ := account h
  exact ⟨e,k,by omega,hf⟩

theorem atTwo {t : ℕ} (ht : 2 ∣ t) (hn : 2 < t) :
    Walk t 2 2 ∧ ¬t.Prime := by
  refine ⟨.hit ht,?_⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 ht with h | h <;> omega

lemma testMark {d b a : ℕ} (hd : d = b+a+1) :
    d ∣ a+2 ↔ (b=0 ∧ d=1) ∨ b=1 := by
  constructor
  · intro h
    have hle := Nat.le_of_dvd (show 0 < a+2 by omega) h
    by_cases h0 : b=0
    · have h1 : d ∣ 1 := (Nat.dvd_add_right (dvd_refl d)).mp
        (show d ∣ d+1 by rwa [show d+1=a+2 by omega])
      exact .inl ⟨h0, Nat.eq_one_of_dvd_one h1⟩
    · exact .inr (by omega)
  · rintro (⟨_,rfl⟩ | h)
    · exact one_dvd _
    · rw [show a+2=d by omega]

end StrideTwo
#print axioms StrideTwo.trial
#print axioms StrideTwo.unique
#print axioms StrideTwo.primeCost
#print axioms StrideTwo.testMark
