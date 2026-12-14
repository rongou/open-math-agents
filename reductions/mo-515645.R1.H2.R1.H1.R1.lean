import OMAReductions.R_mo_515645_R1_H2_R1

/-!
The closed rank inequalities select exactly two of the 595 pairs with 0 ≤ k < n ≤ 34.
Each hypothesis below is one concrete rational feasibility problem. The finite certificate
computes the ranks from Stirling numbers of the second kind in the Lean kernel.
-/

open Finset
namespace OMA.R_mo_515645_R1_H2_R1_H1_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem residualRanks : ∀ (i j : Fin 35),
    let n := i.val
    let k := j.val
    k < n → 11*k+2 < 8*n →
    (k+1).factorial * Nat.stirlingSecond n (k+1) ≤ k.factorial * Nat.stirlingSecond n k →
    (n = 21 ∧ k = 15) ∨ (n = 32 ∧ k = 23) := by
  decide +kernel

open scoped Classical in
def H1 : Prop :=
  let n : ℕ := 21
  let k : ℕ := 15
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

open scoped Classical in
def H2 : Prop :=
  let n : ℕ := 32
  let k : ℕ := 23
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

theorem main : H1 → H2 → OMA.R_mo_515645_R1_H2_R1.H1 := by
  intro first second n k hkn hsize hcut hn
  have remaining := residualRanks ⟨n, by omega⟩ ⟨k, by omega⟩ hkn hcut hsize
  change (n = 21 ∧ k = 15) ∨ (n = 32 ∧ k = 23) at remaining
  rcases remaining with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact first
  · exact second

end OMA.R_mo_515645_R1_H2_R1_H1_R1
