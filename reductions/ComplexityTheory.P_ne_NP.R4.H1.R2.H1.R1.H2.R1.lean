import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1
import Mathlib

-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1

open Turing BitstringEncoding

/-- Distinct balanced primes occur with inverse cubic probability or more. -/
def H1 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  ∀ n k : ℕ, 40 ≤ n → 2^(n+k) ≤ n^3 *
        (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          a.Prime ∧ b.Prime ∧ a ≠ b)
          (fun _ => Classical.propDecidable _) Finset.univ).card

/-- Conditional on distinct primes, a polynomial-time algorithm misses
the numerical product on an inverse polynomial fraction of trials.
Any output whose operands multiply correctly counts as a success. -/
def H2 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let f := fun (bs : List Bool) =>
    let (a,b) := operands bs
    bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode (a*b)) ++ [false]
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ c : ℕ, ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    ∃ N : ℕ, ∀ n ≥ N,
        (@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          a.Prime ∧ b.Prime ∧ a ≠ b)
          (fun _ => Classical.propDecidable _) Finset.univ).card ≤
        n^c * (@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          let y := f bs
          let out := operands (invert (n,y,List.ofFn z.2))
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a*b)
          (fun _ => Classical.propDecidable _) Finset.univ).card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1.H2 := by
  classical
  intro dense hard
  obtain ⟨c, h⟩ := hard
  refine ⟨3+c, ?_⟩
  intro invert coins timed
  obtain ⟨N, bound⟩ := h invert coins timed
  refine ⟨max 40 N, ?_⟩
  intro n hn
  have dn := dense n (coins.eval n) (by omega)
  have bn := bound n (by omega)
  have hn' : 0 < n := by omega
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm _ ((n : ℚ) ^ _)]
  norm_cast
  rw [pow_add n 3 c, mul_assoc]
  refine dn.trans (Nat.mul_le_mul_left _ (bn.trans (Nat.mul_le_mul_left _ ?_)))
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  obtain ⟨mem, ha, hb, ne, fail⟩ := hz
  refine ⟨mem, ha, hb, ne, ?_⟩
  intro same
  apply fail
  have peel : ∀ (x y u v : List Bool),
      bitEncode x ++ false :: u = bitEncode y ++ false :: v → u = v := by
    intro x
    induction x with
    | nil =>
      intro y u v h
      cases y with
      | nil => exact (List.cons.inj h).2
      | cons => exact False.elim (Bool.false_ne_true (List.cons.inj h).1)
    | cons a xs ih =>
      intro y u v h
      cases y with
      | nil => exact False.elim (Bool.false_ne_true (List.cons.inj h).1.symm)
      | cons b ys =>
        exact ih ys u v (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
  have recover : ∀ (x y : List Bool) (a b : ℕ),
      bitEncode x ++ false :: bitEncode (bitEncode a) ++ [false] =
      bitEncode y ++ false :: bitEncode (bitEncode b) ++ [false] → a = b := by
    intro x y a b eq
    simp only [List.append_assoc, List.cons_append] at eq
    exact bitEncode_injective (bitEncode_injective (List.append_cancel_right (peel x y _ _ eq)))
  exact recover _ _ _ _ same

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1
