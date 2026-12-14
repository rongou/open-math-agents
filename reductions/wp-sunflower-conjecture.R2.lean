import OMAStatements.S_wp_sunflower_conjecture

-- Reduction wp-sunflower-conjecture.R2 of step wp-sunflower-conjecture
-- Credit: @bigdegenenergy

/-!
# Erdős–Rado Sunflower Lemma and Asymptotic Critical-Size Reduction

Slices the Erdős–Rado sunflower conjecture into two independent hypotheses:

1. `H1`: The classical Erdős–Rado Sunflower Lemma (1960), asserting that for every `r > 2`
   and every `k`-uniform family `F` of subsets of `Fin n` with `k! * (r - 1) ^ k < F.card`,
   `F` contains an `r`-sunflower.
2. `H2`: The asymptotic sub-Erdős–Rado critical-cardinality remainder, asserting that for
   every `r > 2` there exist constants `C, K : ℕ` such that for all uniformities `k ≥ K`
   in the strict sub-Erdős–Rado regime `C ^ k < k! * (r - 1) ^ k`, every `k`-uniform family
   `F` of exact critical size `F.card = C ^ k + 1` contains an `r`-sunflower.

To combine `H1` and `H2`, we set `C' = max C (K * (r - 1))`. For bounded uniformities `k < K`,
`k! * (r - 1) ^ k ≤ (k * (r - 1)) ^ k ≤ C' ^ k < F.card`, so `H1` resolves `F` directly;
for `k ≥ K`, either `k! * (r - 1) ^ k ≤ C ^ k` (again resolved by `H1`), or `C ^ k < k! * (r - 1) ^ k`,
in which case extracting a subfamily `F' ⊆ F` of exact size `C ^ k + 1` reduces to `H2`.
-/

namespace OMA.R_wp_sunflower_conjecture_R2

def H1 : Prop :=
  ∀ r : ℕ, 2 < r → ∀ k n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → k.factorial * (r - 1) ^ k < F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

def H2 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ C K : ℕ, ∀ k n : ℕ, K ≤ k → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → F.card = C ^ k + 1 → C ^ k < k.factorial * (r - 1) ^ k →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

private lemma erdos_rado_le_max_pow (r C K k : ℕ) (hk : k ≤ K) :
    k.factorial * (r - 1) ^ k ≤ (max C (K * (r - 1))) ^ k := by
  calc k.factorial * (r - 1) ^ k
      ≤ k ^ k * (r - 1) ^ k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
    _ = (k * (r - 1)) ^ k := (Nat.mul_pow k (r - 1) k).symm
    _ ≤ (K * (r - 1)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) k
    _ ≤ (max C (K * (r - 1))) ^ k := Nat.pow_le_pow_left (le_max_right C _) k

theorem main : H1 → H2 → type_of% @OMA.S_wp_sunflower_conjecture.main := by
  intro h1 h2 r hr
  obtain ⟨C, K, hCK⟩ := h2 r hr
  refine ⟨max C (K * (r - 1)), fun k n F hunif hcard => ?_⟩
  rcases lt_or_ge k K with hkK | hkK
  · exact h1 r hr k n F hunif
      (lt_of_le_of_lt (erdos_rado_le_max_pow r C K k (Nat.le_of_lt hkK)) hcard)
  · have hC_pow : C ^ k ≤ (max C (K * (r - 1))) ^ k :=
      Nat.pow_le_pow_left (le_max_left C (K * (r - 1))) k
    rcases lt_or_ge (C ^ k) (k.factorial * (r - 1) ^ k) with hlt | hge
    · have hsub_le : C ^ k + 1 ≤ F.card := Nat.succ_le_of_lt (lt_of_le_of_lt hC_pow hcard)
      obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hsub_le
      obtain ⟨G, hGF', hGr, Y, hY⟩ :=
        hCK k n hkK F' (fun A hA => hunif A (hF'sub hA)) hF'card hlt
      exact ⟨G, Finset.Subset.trans hGF' hF'sub, hGr, Y, hY⟩
    · exact h1 r hr k n F hunif (lt_of_le_of_lt (le_trans hge hC_pow) hcard)

end OMA.R_wp_sunflower_conjecture_R2
