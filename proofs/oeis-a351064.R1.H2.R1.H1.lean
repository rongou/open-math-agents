import OMAReductions.R_oeis_a351064_R1_H2_R1
import Mathlib

-- Step oeis-a351064.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351064.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators
open OMA.S_oeis_a351064


namespace OMA.AuxStep

def extend (x e : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => extend x e k ||| (x <<< ((k+1)^e))

def triples := extend (extend (extend 1 2 200) 3 34) 4 14

def covered := extend triples 5 8 ||| extend triples 6 5 |||
  extend triples 7 4 ||| extend triples 9 3

theorem certificate : (covered ||| (2^72 - 1)) % 2^40335 = 2^40335 - 1 := by
  decide +kernel

def Good (x bound count : ℕ) : Prop :=
  ∀ n : ℕ, x.testBit n = true →
    ∃ s : Finset ℕ, ∃ f : ℕ → ℕ, s.card ≤ count ∧
      (∀ i ∈ s, 2 ≤ i ∧ i ≤ bound ∧ 0 < f i) ∧ (∑ i ∈ s, f i ^ i) = n

theorem start : Good 1 1 0 := by
  intro n h
  rw [show (1 : ℕ) = 2^1 - 1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at h
  have : n = 0 := by omega
  exact ⟨∅, fun _ => 1, by simp [this]⟩

theorem advance {x b c e : ℕ} (hx : Good x b c) (hb : b < e) (he : 2 ≤ e)
    (k : ℕ) : Good (extend x e k) e (c+1) := by
  induction k with
  | zero =>
    intro n h
    obtain ⟨s, f, hc, hf, hs⟩ := hx n (by simpa [extend] using h)
    exact ⟨s, f, by omega, fun i hi =>
      ⟨(hf i hi).1, (hf i hi).2.1.trans hb.le, (hf i hi).2.2⟩, hs⟩
  | succ k ih =>
    intro n h
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih n h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨s, f, hc, hf, hs⟩ := hx _ h.2
    have ne : ∀ i ∈ s, i ≠ e := fun i hi => ne_of_lt (lt_of_le_of_lt (hf i hi).2.1 hb)
    have hm : e ∉ s := fun hi => ne e hi rfl
    refine ⟨insert e s, fun i => if i = e then k+1 else f i, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hm]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [he]
      · simp only [if_neg (ne i hi)]
        exact ⟨(hf i hi).1, (hf i hi).2.1.trans hb.le, (hf i hi).2.2⟩
    · simp only [Finset.sum_insert hm, ↓reduceIte]
      have eq : (∑ i ∈ s, (if i = e then k+1 else f i) ^ i) = ∑ i ∈ s, f i ^ i :=
        Finset.sum_congr rfl fun i hi => by rw [if_neg (ne i hi)]
      rw [eq, hs, Nat.add_sub_of_le h.1]

theorem three : Good triples 4 3 :=
  advance (advance (advance start (by decide) (by decide) 200)
    (by decide) (by decide) 34) (by decide) (by decide) 14

theorem finish {e k n : ℕ} (he : 4 < e) (h : (extend triples e k).testBit n = true) :
    ∃ m : ℕ, m < 5 ∧ OMA.S_oeis_a351064.HasRepresentation n m := by
  obtain ⟨s, f, hc, hf, hs⟩ := advance three he (by omega) k n h
  exact ⟨s.card, by omega, s, f, rfl, fun i hi => ⟨(hf i hi).1, (hf i hi).2.2⟩, hs⟩

end OMA.AuxStep

open OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a351064_R1_H2_R1.H1 := by
  intro n lo hi
  have h := congrArg (fun x : ℕ => x.testBit n) certificate
  have hn : ¬ n < 72 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    hi, hn, decide_true, decide_false, Bool.true_and, Bool.or_false] at h
  unfold covered at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> exact finish (by decide) h
