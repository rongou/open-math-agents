import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1

/-- Counting admissible residues in complete base-p blocks, allowing a final
incomplete block. Each digit above the units place has at most ceil(p/2)
choices, hence at most three quarters of all choices. -/
def H1 : Prop :=
  ∀ k p N : ℕ, p.Prime → 2 * k < p → p ≤ N → ∀ S : Finset ℕ,
    (∀ n ∈ S, n < N ∧ k < n ∧ (∃ i ≤ k, p ∣ n - i) ∧
      ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
    (S.card : ℝ) ≤ N * (2 * (k + 1 : ℝ)) *
      ((3 / 4 : ℝ) ^ (Nat.log p N - 1) / p)

/-- Uniform weighted reciprocal-prime tail. Grouping primes by the value of
log base p of N gives prime harmonic sums over root intervals, with a
geometrically decaying weight in the interval index. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ u T : ℕ, 1 ≤ u ∧ ∀ N ≥ T, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ^ u ≤ N) →
    (C : ℝ) * (∑ p ∈ P, (3 / 4 : ℝ) ^ (Nat.log p N - 1) / p) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2.H2 := by
  classical
  intro count tail k D
  obtain ⟨u, T, hu, ht⟩ := tail (D * (2 * (k + 1)))
  refine ⟨u, T, fun N hN B hb => ?_⟩
  choose p hp using fun n : B => (hb n n.property).2.2
  let P := Finset.univ.image p
  let S := fun q => (Finset.univ : Finset B).filter fun n => p n = q
  have memP : ∀ q ∈ P, q.Prime ∧ q ^ u ≤ N ∧ 2 * k < q := by
    intro q hq
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hp n).1, (hp n).2.2.1.trans (hb n n.property).1.le, (hp n).2.1⟩
  have each : ∀ q ∈ P, ((S q).card : ℝ) ≤ N * (2 * (k + 1 : ℝ)) *
      ((3 / 4 : ℝ) ^ (Nat.log q N - 1) / q) := by
    intro q hq
    have h := memP q hq
    have he := count k q N h.1 h.2.2 ((Nat.le_self_pow (by omega : u ≠ 0) q).trans h.2.1)
      ((S q).map (Function.Embedding.subtype _))
    rw [Finset.card_map] at he
    apply he
    intro n hn
    obtain ⟨b, hmem, rfl⟩ := Finset.mem_map.mp hn
    have eq := (Finset.mem_filter.mp hmem).2
    obtain ⟨i, hi, hd, hm⟩ := (hp b).2.2.2
    subst q
    exact ⟨(hb b b.property).1, (hb b b.property).2.1, ⟨i, hi, hd⟩, hm⟩
  have split : ∑ q ∈ P, (S q).card = B.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset B) P p
    rw [Finset.filter_true_of_mem (fun n hn => Finset.mem_image_of_mem p hn)] at h
    simpa [S] using h
  have hs := Finset.sum_le_sum each
  rw [← Nat.cast_sum, split, ← Finset.mul_sum] at hs
  have hw := ht N hN P fun q hq => ⟨(memP q hq).1, (memP q hq).2.1⟩
  push_cast at hw
  have bound := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  have total := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  exact_mod_cast (show (D : ℝ) * B.card ≤ N by linarith only [bound, total])

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1
