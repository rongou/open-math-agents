import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! A bounded multiplier transfers smooth inputs into the required residue class. -/

open Finset Nat

private lemma multiplier_exists {M n i : ℕ} (hM : 0 < M) (hc : n.Coprime M) :
    ∃ d, 0 < d ∧ d ≤ M ∧ M ∣ n * d + (i + 1) := by
  let a := n + (i + 1)
  have ha : a ≤ M * a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ M by omega)
  obtain ⟨m, hm, he⟩ := Nat.exists_mul_mod_eq_of_coprime (M * a - a) hc (by omega)
  refine ⟨m + 1, by omega, by omega, ?_⟩
  have h : (n * m + a) % M = 0 := by
    calc
      _ = ((M * a - a) + a) % M := Nat.ModEq.add_right a he
      _ = 0 := by simp [Nat.sub_add_cancel ha]
  apply Nat.dvd_of_mod_eq_zero
  simpa [a, Nat.mul_add, Nat.add_assoc] using h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2.H2 := by
  classical
  intro M k s hM hs
  refine ⟨max (M ^ s) (2 * (k + 1)), ?_⟩
  intro T hT i hi A hA
  let S := (range T).filter fun t =>
    M * (t + 1) - 1 - i ∈ smoothNumbers (nthRoot s T + 1)
  have hroot : M ≤ nthRoot s T := (Nat.le_nthRoot_iff (by omega)).2 (by omega)
  have witnesses (n : A) :
      ∃ p ∈ Icc 1 M ×ˢ S, n.val * p.1 + (i + 1) = M * (p.2 + 1) := by
    obtain ⟨hn, hc, hsm⟩ := hA n n.property
    obtain ⟨d, hd, hdM, q, hq⟩ := multiplier_exists (i := i) hM hc
    have hsum : n.val + (i + 1) ≤ T := by omega
    have hbound : n.val * d + (i + 1) ≤ M * T := calc
      _ ≤ n.val * M + M * (i + 1) := Nat.add_le_add (Nat.mul_le_mul_left _ hdM)
        (by simpa using Nat.mul_le_mul_right (i + 1) (show 1 ≤ M by omega))
      _ = M * (n.val + (i + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsum
    have hqT : q ≤ T := by
      rw [hq] at hbound
      exact Nat.le_of_mul_le_mul_left hbound hM
    cases q with
    | zero => simp at hq
    | succ t =>
      refine ⟨(d, t), mem_product.mpr ⟨mem_Icc.mpr ⟨hd, hdM⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩, hq⟩
      have he : M * (t + 1) - 1 - i = n.val * d := by omega
      rw [he]
      exact mul_mem_smoothNumbers hsm (mem_smoothNumbers_of_lt hd (by omega))
  choose f hf he using witnesses
  have hinj : Function.Injective f := by
    intro n m h
    have hd := (mem_Icc.mp (mem_product.mp (hf m)).1).1
    have hn := he n
    rw [h, ← he m] at hn
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hcard := Fintype.card_le_of_injective
    (fun n : A => (⟨f n, hf n⟩ : ↥(Icc 1 M ×ˢ S)))
    (fun n m h => hinj (congrArg Subtype.val h))
  simpa [S] using hcard
