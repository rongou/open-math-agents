import OMAReductions.R_oeis_a188571_R1
import Mathlib

-- Step oeis-a188571.R1.H1: hypothesis H1 of reduction oeis-a188571.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a188571


namespace OMA.AuxStep

open OMA.S_oeis_a188571

abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def state (p n : ℕ) : V p :=
  let v := quadPow n
  (v.1, v.2.1, v.2.2.1, v.2.2.2)

def step {p : ℕ} (v : V p) : V p :=
  (v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + v.2.1 + 3 * v.2.2.2,
    v.1 + v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + v.2.2.2)

lemma next (p n : ℕ) : state p (n+1) = step (state p n) := by
  simp [state, quadPow, quadStep, step]

lemma inj {p : ℕ} [Fact p.Prime] (h : (2 : ZMod p) ≠ 0) :
    Function.Injective (step (p := p)) := by
  have hf : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h h
  rintro ⟨a,b,c,d⟩ ⟨w,x,y,z⟩ he
  simp only [step, Prod.mk.injEq] at he ⊢
  obtain ⟨e,f,g,k⟩ := he
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hf
  · linear_combination 2 * e + 2 * f - 6 * k
  · linear_combination e + 2 * f - 3 * g
  · linear_combination -2 * f + 2 * g + 2 * k
  · linear_combination -e + g + 2 * k

lemma cancel {p : ℕ} (hi : Function.Injective (step (p := p))) (d m : ℕ)
    (he : state p m = state p (d+m)) : state p 0 = state p d := by
  induction m with
  | zero => exact he
  | succ m ih =>
    rw [← Nat.add_assoc, next, next] at he
    exact ih (hi he)

end OMA.AuxStep

open OMA.AuxStep OMA.S_oeis_a188571

theorem OMA.solution : OMA.R_oeis_a188571_R1.H1 := by
  intro p hp N
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : (2 : ZMod p) = 0
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    refine ⟨N+2, by omega, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (state 2 (N+2)).2.1 = 0
    rw [next, next]
    generalize state 2 N = v
    rcases v with ⟨a,b,c,d⟩
    simp only [step]
    linear_combination (a + 3*b + 3*c + 3*d) * h
  · obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => state p (i * (N+1)))
    suffices ∀ i j : ℕ, i < j → state p (i * (N+1)) = state p (j * (N+1)) →
        ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n by
      rcases hij.lt_or_gt with lt | gt
      · exact this i j lt he
      · exact this j i gt he.symm
    intro i j lt eq
    have le := Nat.mul_le_mul_right (N+1) lt
    rw [Nat.succ_mul] at le
    let d := j * (N+1) - i * (N+1)
    have ret := cancel (inj h) d (i * (N+1)) (by
      rw [show d + i * (N+1) = j * (N+1) by unfold d; omega]
      exact eq)
    refine ⟨d, by unfold d; omega, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (state p d).2.1 = 0
    rw [← ret]
    simp [state, quadPow]
