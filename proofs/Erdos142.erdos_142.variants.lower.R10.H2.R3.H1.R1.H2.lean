import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R10.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R10.H2.R3.H1.R1
-- Credit: @MatEE404
-- H2 := a q-colouring of [1, N] with no monochromatic k-term progression has N <= r k N * q.
-- Proof: each colour class is free of k-term progressions (a progression inside it has nonzero
-- difference because it has k >= 3 elements, so the hypothesis gives two colours in it), hence has
-- at most r k N elements; the q classes partition [1, N].

open Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1.H2 := by
  classical
  intro k N q hk c hc
  let Sj : Fin q → Finset ℕ := fun j => (Finset.Icc 1 N).filter (fun x => c x = j)
  have hfree : ∀ j, ((Sj j : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro j t ht hap
    exfalso
    obtain ⟨a, d, hcard, hset⟩ := hap
    have hmem : ∀ n : ℕ, n < k → a + n * d ∈ t := by
      intro n hn
      rw [hset]
      exact ⟨n, by exact_mod_cast hn, by rw [smul_eq_mul]⟩
    have hin : ∀ n : ℕ, n < k → a + n * d ∈ Sj j := fun n hn => ht (hmem n hn)
    have hd : d ≠ 0 := by
      rintro rfl
      have ht1 : t = {a} := by
        rw [hset]
        ext x
        simp only [smul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, _, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      have h1 : t.encard = (k : ℕ∞) := hcard
      rw [ht1, Set.encard_singleton] at h1
      have : k = 1 := by exact_mod_cast h1.symm
      omega
    have ha := hin 0 (by omega)
    have hl := hin (k - 1) (by omega)
    simp only [Sj, Finset.mem_filter, Finset.mem_Icc, zero_mul, add_zero] at ha hl
    obtain ⟨i, hi, hci⟩ := hc a d ha.1.1 (Nat.pos_of_ne_zero hd) hl.1.2
    have hii := hin i hi
    simp only [Sj, Finset.mem_filter] at hii
    exact hci (hii.2.trans ha.2.symm)
  have hle : ∀ j, (Sj j).card ≤ r k N := by
    intro j
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro m ⟨S, hS, -, rfl⟩
      exact (Finset.card_le_card hS).trans (by simp)
    · exact ⟨Sj j, Finset.filter_subset _ _, hfree j, rfl⟩
  have hsum : (Finset.Icc 1 N).card = ∑ j : Fin q, (Sj j).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
  have hN : (Finset.Icc 1 N).card = N := by simp
  calc N = ∑ j : Fin q, (Sj j).card := by rw [← hN, hsum]
    _ ≤ ∑ _j : Fin q, r k N := Finset.sum_le_sum fun j _ => hle j
    _ = r k N * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm]
