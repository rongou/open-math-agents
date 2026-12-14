import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2_H1_R1

/-! If every `a + i d`, `i < k`, lies in the `k`-AP-free set `A`, these `k` points cannot be distinct
(they would form a `k`-term progression in `A`), so `e • d = 0` for some `1 ≤ e < k`. In the cyclic
group `ZMod (2 * 2 ^ j)` each equation `e • d = 0` has at most `e < k` solutions
(`IsAddCyclic.card_nsmul_eq_zero_le`), so at most `k ^ 2` differences `d` qualify, each with at most
`2 * 2 ^ j` starting points `a`. -/

open Real Filter

namespace OMA.ProverW31

theorem zord : ∀ k j : ℕ, 11 ≤ k → ∀ A : Finset (ZMod (2 * 2 ^ j)),
    (A : Set (ZMod (2 * 2 ^ j))).IsAPOfLengthFree k →
    (Finset.univ.filter (fun p : ZMod (2 * 2 ^ j) × ZMod (2 * 2 ^ j) =>
      ∀ i : Fin k, p.1 + i.val • p.2 ∈ A)).card ≤ (2 * 2 ^ j) * k ^ 2 := by
  intro k j hk A hA
  have hsub : (Finset.univ.filter (fun p : ZMod (2 * 2 ^ j) × ZMod (2 * 2 ^ j) =>
      ∀ i : Fin k, p.1 + i.val • p.2 ∈ A)) ⊆
      (Finset.univ : Finset (ZMod (2 * 2 ^ j))) ×ˢ
        ((Finset.Ico 1 k).biUnion (fun e =>
          Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0))) := by
    rintro ⟨a, d⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hdD
    have hinj : Set.InjOn (fun i : ℕ => a + i • d) (Finset.range k : Set ℕ) := by
      intro i hi i' hi' heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
      simp only at heq
      by_contra hne
      apply hdD
      rw [Finset.mem_biUnion]
      rw [nsmul_eq_mul, nsmul_eq_mul] at heq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨i' - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [nsmul_eq_mul, Nat.cast_sub hlt.le]
        linear_combination -heq
      · refine ⟨i - i', Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [nsmul_eq_mul, Nat.cast_sub hlt.le]
        linear_combination heq
    set t : Set (ZMod (2 * 2 ^ j)) :=
      {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} with ht
    have htF : t = ↑((Finset.range k).image (fun i : ℕ => a + i • d)) := by
      ext x
      simp only [ht, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, Nat.cast_lt, exists_prop]
    have hsubA : t ⊆ ↑A := by
      rw [htF]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hp.2 ⟨i, hi⟩
    have hap : t.IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_, rfl⟩
      show Set.encard t = _
      rw [htF, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj,
        Finset.card_range]
    have h1 := hA t hsubA hap
    have h2 : (k : ℕ∞) ≤ (1 : ℕ) := by exact_mod_cast h1
    have := Nat.cast_le.mp h2
    omega
  have hD : ((Finset.Ico 1 k).biUnion (fun e =>
      Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0))).card ≤ k ^ 2 := by
    calc _ ≤ ∑ e ∈ Finset.Ico 1 k,
          (Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Finset.Ico 1 k, k := by
          apply Finset.sum_le_sum
          intro e he
          have he' := Finset.mem_Ico.mp he
          have hc := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (2 * 2 ^ j)) (n := e)
            (by omega)
          have : (Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0)).card ≤ e := by
            convert hc
          omega
      _ = (k - 1) * k := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  calc _ ≤ ((Finset.univ : Finset (ZMod (2 * 2 ^ j))) ×ˢ
        ((Finset.Ico 1 k).biUnion (fun e =>
          Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0)))).card :=
        Finset.card_le_card hsub
    _ = (2 * 2 ^ j) * ((Finset.Ico 1 k).biUnion (fun e =>
          Finset.univ.filter (fun d : ZMod (2 * 2 ^ j) => e • d = 0))).card := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]
    _ ≤ (2 * 2 ^ j) * k ^ 2 := Nat.mul_le_mul_left _ hD

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2_H1_R1.H2 := OMA.ProverW31.zord
