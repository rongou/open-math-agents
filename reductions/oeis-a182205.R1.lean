import OMAStatements.S_oeis_a182205

/-! # Forward and backward residue frequencies for the amusical permutation -/

namespace OMA.R_oeis_a182205_R1

open OMA.S_oeis_a182205
open scoped BigOperators

-- Eventually at least 5/12 of the forward orbit terms are even.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 5 * n ≤
    12 * (∑ i ∈ Finset.range n, if a i % 2 = 0 then 1 else 0)

-- Eventually at most 2/5 of the inverse orbit terms are divisible by 3.
def H2 : Prop :=
  let h := fun x : ℕ =>
    if x % 3 = 0 then 2 * (x / 3)
    else if x % 3 = 1 then 4 * (x / 3) + 1
    else 4 * (x / 3) + 3
  ∃ N : ℕ, ∀ n ≥ N,
    5 * (∑ i ∈ Finset.range n, if (h^[i] 40) % 3 = 0 then 1 else 0) ≤ 2 * n

private lemma inverse :
    Function.LeftInverse (fun x : ℕ =>
      if x % 3 = 0 then 2 * (x / 3)
      else if x % 3 = 1 then 4 * (x / 3) + 1
      else 4 * (x / 3) + 3) g := by
  intro x
  unfold g
  dsimp only
  split_ifs <;> omega

private lemma image_mod_three (x : ℕ) : g x % 3 = 0 ↔ x % 2 = 0 := by
  unfold g
  split_ifs <;> omega

-- At a return time the two traversals cover the same cycle in opposite orders.
private lemma counts_at_return {h : ℕ → ℕ} (hinv : Function.LeftInverse h g)
    {n : ℕ} (hr : a n = 40) :
    (∑ i ∈ Finset.range n, if a i % 2 = 0 then 1 else 0) =
      (∑ i ∈ Finset.range n, if (h^[i] 40) % 3 = 0 then 1 else 0) := by
  symm
  rw [← Finset.sum_range_reflect (fun i => if (h^[i] 40) % 3 = 0 then 1 else 0) n]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < n := Finset.mem_range.mp hi
  have hreturn : g^[n-1-i] (g (a i)) = 40 := by
    rw [← hr]
    unfold a
    rw [← Function.iterate_succ_apply' g i 40, ← Function.iterate_add_apply]
    rw [show n-1-i+(i+1) = n by omega]
  have himage : h^[n-1-i] 40 = g (a i) := by
    rw [← hreturn]
    exact hinv.iterate _ _
  simp only [himage, image_mod_three]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182205.main := by
  rintro ⟨Nf, hf⟩ ⟨Nb, hb⟩ i j hij
  wlog horder : i ≤ j generalizing i j with ih
  · exact (ih j i hij.symm (by omega)).symm
  by_contra hne
  let p := j - i
  have hp : 0 < p := by dsimp [p]; omega
  have hreturn : g^[p] 40 = 40 := by
    apply inverse.injective.iterate i
    rw [← Function.iterate_add_apply, show i+p = j by dsimp [p]; omega]
    exact hij.symm
  let n := p * (Nf + Nb + 1)
  have hlarge : Nf + Nb + 1 ≤ n := Nat.le_mul_of_pos_left _ hp
  have hn : a n = 40 := by
    unfold a n
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hreturn _
  have eq := counts_at_return inverse hn
  have lower := hf n (by omega)
  have upper := hb n (by omega)
  rw [eq] at lower
  omega

end OMA.R_oeis_a182205_R1
