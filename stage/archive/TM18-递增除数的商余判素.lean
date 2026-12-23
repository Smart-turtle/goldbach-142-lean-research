import Conjectures.Goldbach.TmShiftedTrialCore

/- Ascending trial division by updating the quotient.
   Registers b,c count pending and finished units of the quotient.
   The quotient at a checkpoint is c+1. The five unary registers
   contain exactly n-1 units, also at initialization and at the exit.
   A candidate d is tested only while d ≤ the least prime factor. -/
namespace AscendingQuote
structure Inv (n d b c r k x : ℕ) : Prop where
  low : 2 ≤ d
  high : d ≤ n.minFac
  width : d = k+r+1
  value : n+b = (b+c+1)*d+r
  size : n = b+c+r+k+x+1

inductive Trace : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | pass {c k x} : Trace 0 c 0 k x c 0 k x 0
  | single {r k x} : Trace 0 0 r k x 0 r k x 0
  | tick {b c r k x a u v w t} :
      Trace b (c+1) r (k+1) x a u v w t →
      Trace (b+1) c (r+1) k x a u v w (t+1)
  | wrap {b c k x a u v w t} :
      Trace b c k 0 (x+1) a u v w t →
      Trace (b+1) c 0 k x a u v w (t+1)
  | next {c r k x a u v w t} :
      Trace (c+1) 0 r (k+2) x a u v w t →
      Trace 0 (c+1) (r+1) k (x+1) a u v w (t+1)

variable {n d b c r k x : ℕ}
lemma tickInv (h : Inv n d (b+1) c (r+1) k x) : Inv n d b (c+1) r (k+1) x := by
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  rw [show b+1+c=b+(c+1) by omega] at hv
  exact ⟨hl,hg,by omega,by omega,by omega⟩

lemma wrapInv (h : Inv n d (b+1) c 0 k x) : Inv n d b c k 0 (x+1) := by
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  rw [show b+1+c+1=b+c+1+1 by omega,Nat.succ_mul] at hv
  exact ⟨hl,hg,by omega,by omega,by omega⟩

lemma divides (h : Inv n d 0 c r k x) : d ∣ n ↔ r = 0 := by
  have hv := h.value
  simp only [add_zero,zero_add] at hv
  rw [hv,Nat.dvd_add_right (Nat.dvd_mul_left _ _)]
  have hw := h.width
  exact ⟨fun e => Nat.eq_zero_of_dvd_of_lt e (by omega),fun e => e ▸ dvd_zero d⟩

lemma nextInv (h : Inv n d 0 (c+1) (r+1) k x) :
    1 ≤ x ∧ Inv n (d+1) (c+1) 0 r (k+2) (x-1) := by
  have hd : d ≠ n.minFac := by
    intro e
    have hh := Nat.minFac_dvd n
    rw [← e] at hh
    have := (divides h).mp hh
    omega
  rcases h with ⟨hl,hg,hw,hv,hs⟩
  simp only [zero_add,add_zero] at hv hs
  have room := Nat.mul_le_mul_left c hl
  rw [Nat.succ_mul,Nat.succ_mul] at hv
  refine ⟨by omega,by omega,by omega,by omega,?_,by omega⟩
  rw [add_zero,Nat.mul_succ,Nat.succ_mul,Nat.succ_mul]
  omega

def cost (n d b : ℕ) := (n.minFac-d)*(n+1)+b

theorem finish {d b c r k x : ℕ} (h : Inv n d b c r k x) :
    ∃ a u v w t, Trace b c r k x a u v w t ∧
      Inv n (v+u+1) 0 a u v w ∧ (a=0 ∨ u=0) ∧ t ≤ cost n d b := by
  match b,c,r with
  | b+1,c,r+1 =>
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish (tickInv h)
    exact ⟨a,u,v,w,t+1,.tick g,j,e,by unfold cost at *;omega⟩
  | b+1,c,0 =>
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish (wrapInv h)
    exact ⟨a,u,v,w,t+1,.wrap g,j,e,by unfold cost at *;omega⟩
  | 0,0,r =>
    have eq := h.width
    exact ⟨0,r,k,x,0,.single,eq ▸ h,Or.inl rfl,Nat.zero_le _⟩
  | 0,c+1,0 =>
    have eq := h.width
    exact ⟨c+1,0,k,x,0,.pass,eq ▸ h,Or.inr rfl,Nat.zero_le _⟩
  | 0,c+1,r+1 =>
    obtain ⟨hx,h'⟩ := nextInv h
    obtain ⟨a,u,v,w,t,g,j,e,hb⟩ := finish h'
    have gg := Trace.next g
    rw [Nat.sub_add_cancel hx] at gg
    refine ⟨a,u,v,w,t+1,gg,j,e,?_⟩
    have hg := h'.high
    have hn := h.size
    unfold cost at *
    rw [show n.minFac-d=n.minFac-(d+1)+1 by omega,Nat.succ_mul]
    omega
termination_by (n.minFac-d,b)
decreasing_by
  all_goals first | (apply Prod.Lex.right;omega) | (apply Prod.Lex.left; have := h'.high;omega)

lemma primeAt (h : Inv n d 0 c r k x) (e : c=0 ∨ r=0) :
    n.Prime ↔ c=0 := by
  have hd := h.low
  have hv := h.value
  have hw := h.width
  have hg := h.high
  simp only [add_zero,zero_add] at hv
  constructor
  · intro p
    rcases e with e|e
    · exact e
    have he := p.eq_one_or_self_of_dvd d ((divides h).mpr e)
    rw [Nat.succ_mul] at hv
    have mul := Nat.mul_le_mul_left c hd
    omega
  · rintro rfl
    rw [Nat.zero_add,one_mul] at hv
    by_contra np
    have hn : n ≠ 1 := by omega
    have hf := Nat.minFac_dvd n
    obtain ⟨l,hl⟩ := hf
    have neq : n ≠ n.minFac := fun he => np (by rw [he]; exact Nat.minFac_prime hn)
    have h₂ : 2 ≤ l := by
      by_contra! h₁
      rcases show l=0 ∨ l=1 by omega with h|h <;> rw [h] at hl <;> simp at hl <;> omega
    have := Nat.mul_le_mul_left n.minFac h₂
    omega

theorem run {n : ℕ} (hn : 2 ≤ n) :
    ∃ a u v w t, Trace (n-2) 0 0 1 0 a u v w t ∧
      n = a + u + v + w + 1 ∧
      n = (a+1)*(v+u+1)+u ∧
      (n.Prime ↔ a=0) ∧
      (¬n.Prime → u=0 ∧ v+1=n.minFac) ∧ t ≤ (n.minFac-2)*(n+1)+(n-2) := by
  have hz := Nat.minFac_prime (show n ≠ 1 by omega)
  have h : Inv n 2 (n-2) 0 0 1 0 := ⟨le_rfl,hz.two_le,rfl,by omega,by omega⟩
  obtain ⟨a,u,v,w,t,g,i,e,c⟩ := finish h
  have p := primeAt i e
  refine ⟨a,u,v,w,t,g,by simpa using i.size,by simpa using i.value,p,?_,c⟩
  intro h'
  have hu := e.resolve_left (mt p.mpr h')
  subst u
  have he := Nat.minFac_le_of_dvd i.low ((divides i).mpr rfl)
  exact ⟨rfl,by have := i.high;omega⟩
end AscendingQuote
#print axioms AscendingQuote.run

