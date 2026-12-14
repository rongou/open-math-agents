import OMAReductions.R_wp_sunflower_conjecture_R2

-- Proof of step wp-sunflower-conjecture.R2.H1 (Erdős–Rado Sunflower Lemma)
-- Credit: @bigdegenenergy

/-!
# Proof of the Erdős–Rado Sunflower Lemma (`H1`)

We prove by induction on the uniformity `k` that any `k`-uniform family `F` of subsets of `Fin n`
with `k! * (r - 1) ^ k < F.card` contains an `r`-sunflower.
-/

private lemma erdos_rado_sunflower (r n : ℕ) :
    ∀ k : ℕ, ∀ F : Finset (Finset (Fin n)),
      (∀ A ∈ F, A.card = k) → k.factorial * (r - 1) ^ k < F.card →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y := by
  intro k
  induction k with
  | zero =>
    intro F hunif hcard
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (hunif A hA)
    have hle : F.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    simp at hcard
    omega
  | succ k ih =>
    intro F hunif hcard
    let S : Finset (Finset (Finset (Fin n))) :=
      F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    have hS_nonempty : S.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), ?_⟩⟩
      intro A hA
      exact False.elim (Finset.notMem_empty A hA)
    obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S Finset.card hS_nonempty
    have hMF : M ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hMS).1
    have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hMS).2
    by_cases hMr : r ≤ M.card
    · obtain ⟨G, hGM, hGr⟩ := Finset.exists_subset_card_eq hMr
      refine ⟨G, Finset.Subset.trans hGM hMF, hGr, ∅, ?_⟩
      intro A hA B hB hne
      exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj A (hGM hA) B (hGM hB) hne)
    · have hMlt : M.card ≤ r - 1 := by omega
      let U : Finset (Fin n) := M.biUnion id
      have hUcard : U.card ≤ (r - 1) * (k + 1) := by
        calc U.card
            ≤ ∑ A ∈ M, (id A).card := Finset.card_biUnion_le
          _ = ∑ _A ∈ M, (k + 1) := Finset.sum_congr rfl (fun A hA => hunif A (hMF hA))
          _ = M.card * (k + 1) := by simp
          _ ≤ (r - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hMlt
      have hinter : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
        intro A hA
        by_contra hnone
        push Not at hnone
        have hAnotM : A ∉ M := by
          intro hAM
          have hApos : 0 < A.card := by rw [hunif A hA]; omega
          obtain ⟨x, hxA⟩ := Finset.card_pos.mp hApos
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩
          exact hnone x hxU hxA
        have hAdisjM : ∀ B ∈ M, Disjoint A B := by
          intro B hBM
          rw [Finset.disjoint_left]
          intro x hxA hxB
          exact hnone x (Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩) hxA
        have hM'S : insert A M ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hMF), ?_⟩
          intro X hX Y hY hne
          rcases Finset.mem_insert.mp hX with rfl | hXM <;>
            rcases Finset.mem_insert.mp hY with rfl | hYM
          · exact False.elim (hne rfl)
          · exact hAdisjM Y hYM
          · exact (hAdisjM X hXM).symm
          · exact hMdisj X hXM Y hYM hne
        have hle := hMmax (insert A M) hM'S
        rw [Finset.card_insert_of_notMem hAnotM] at hle
        omega
      have hex_x : ∃ x ∈ U, k.factorial * (r - 1) ^ k < (F.filter (fun A => x ∈ A)).card := by
        by_contra hall
        push Not at hall
        have hFsub : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hinter A hA
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hFle : F.card ≤ (k + 1).factorial * (r - 1) ^ (k + 1) := by
          calc F.card
              ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hFsub
            _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ U, k.factorial * (r - 1) ^ k := Finset.sum_le_sum hall
            _ = U.card * (k.factorial * (r - 1) ^ k) := by simp
            _ ≤ ((r - 1) * (k + 1)) * (k.factorial * (r - 1) ^ k) :=
                Nat.mul_le_mul_right _ hUcard
            _ = (k + 1).factorial * (r - 1) ^ (k + 1) := by
                rw [Nat.factorial_succ, pow_succ]
                ring
        omega
      obtain ⟨x, _hxU, hxcard⟩ := hex_x
      let Fx : Finset (Finset (Fin n)) := F.filter (fun A => x ∈ A)
      let F' : Finset (Finset (Fin n)) := Fx.image (fun A => A.erase x)
      have hF'card : F'.card = Fx.card := by
        apply Finset.card_image_of_injOn
        intro A hA B hB hEq
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        have h1 : insert x (A.erase x) = insert x (B.erase x) := congrArg (insert x) hEq
        rwa [Finset.insert_erase hxA, Finset.insert_erase hxB] at h1
      have hF'unif : ∀ A' ∈ F', A'.card = k := by
        intro A' hA'
        obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hA'
        have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
        rw [Finset.card_erase_of_mem hxA, hunif A hAF]
        omega
      obtain ⟨G', hG'F', hG'r, Y', hY'⟩ := ih F' hF'unif (hF'card.symm ▸ hxcard)
      have hnotmem : ∀ A' ∈ G', x ∉ A' := by
        intro A' hA'
        obtain ⟨A, _hAFx, rfl⟩ := Finset.mem_image.mp (hG'F' hA')
        exact Finset.notMem_erase x A
      let G : Finset (Finset (Fin n)) := G'.image (fun A' => insert x A')
      refine ⟨G, ?_, ?_, insert x Y', ?_⟩
      · intro A hA
        obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBFx, rfl⟩ := Finset.mem_image.mp (hG'F' hA'G')
        have hBF : B ∈ F := (Finset.mem_filter.mp hBFx).1
        have hxB : x ∈ B := (Finset.mem_filter.mp hBFx).2
        rwa [Finset.insert_erase hxB]
      · rw [Finset.card_image_of_injOn, hG'r]
        intro A' hA' B' hB' hEq
        have h1 : (insert x A').erase x = (insert x B').erase x := congrArg (fun s => s.erase x) hEq
        rwa [Finset.erase_insert (hnotmem A' hA'), Finset.erase_insert (hnotmem B' hB')] at h1
      · intro A hA B hB hne
        obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB'G', rfl⟩ := Finset.mem_image.mp hB
        have hne' : A' ≠ B' := fun h => hne (congrArg (insert x) h)
        rw [← hY' A' hA'G' B' hB'G' hne']
        ext y
        simp
        tauto

theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R2.H1 := by
  intro r _hr k n F hunif hcard
  exact erdos_rado_sunflower r n k F hunif hcard
