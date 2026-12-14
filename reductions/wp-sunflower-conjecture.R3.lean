import OMAStatements.S_wp_sunflower_conjecture

/-!
# Spread-Family Reduction for the Sunflower Conjecture

The classical first step in modern attacks on the Erdős–Rado sunflower conjecture
is to pass from arbitrary uniform families to *spread* families. A `k`-uniform family
`F` is `C`-spread if every nonempty set `S` lies in at most `C ^ (k - |S|)` members of
`F`. If `F` is not spread, some nonempty `S` has a large link
`{A \ S : S ⊆ A ∈ F}`, which is `(k - |S|)`-uniform of size more than `C ^ (k - |S|)`;
a sunflower in the link with core `Y` lifts to a sunflower in `F` with core `Y ∪ S`.
Strong induction on `k` therefore reduces the conjecture to spread families.

The reduction splits the conjecture into:

1. `H1` (spread case, large uniformity): for every `r > 2` there are `C₀` and `K` such
   that for every `C ≥ C₀` and every `k ≥ K`, each `C`-spread `k`-uniform family with
   more than `C ^ k` members contains an `r`-sunflower.
2. `H2` (bounded uniformity): for every `r > 2` and every fixed `k` there is a finite
   threshold `M` (uniform in the ground set) above which every `k`-uniform family
   contains an `r`-sunflower.

For the combination, take `D = max C₀ (max_{k < K} M k)`. Uniformities `0 < k < K`
are covered by `H2` since `M k ≤ D ≤ D ^ k`; `k = 0` is impossible as there is only
one `0`-set; for `k ≥ K` either `F` is `D`-spread (use `H1`), or a nonempty `S` with
large degree yields a smaller-uniformity link where the induction hypothesis applies.
-/

namespace OMA.R_wp_sunflower_conjecture_R3

def H1 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

def H2 : Prop :=
  ∀ r : ℕ, 2 < r → ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → M < F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

/-- A sunflower in the link of `S` lifts to a sunflower of the whole family. -/
private lemma lift_link {n r : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (h : ∃ G : Finset (Finset (Fin n)),
      G ⊆ (F.filter (fun A => S ⊆ A)).image (fun A => A \ S) ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
      ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y := by
  obtain ⟨G', hG', hG'r, Y', hY'⟩ := h
  have hdisj : ∀ A' ∈ G', Disjoint A' S := by
    intro A' hA'
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hG' hA')
    exact Finset.sdiff_disjoint
  refine ⟨G'.image (fun A' => A' ∪ S), ?_, ?_, Y' ∪ S, ?_⟩
  · intro A hA
    obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp (hG' hA'G')
    obtain ⟨hB, hSB⟩ := Finset.mem_filter.mp hBF
    rwa [Finset.sdiff_union_of_subset hSB]
  · rw [Finset.card_image_of_injOn, hG'r]
    intro A' hA' B' hB' hEq
    have h1 : (A' ∪ S) \ S = (B' ∪ S) \ S := congrArg (fun T => T \ S) hEq
    rwa [Finset.union_sdiff_cancel_right (hdisj A' hA'),
      Finset.union_sdiff_cancel_right (hdisj B' hB')] at h1
  · intro A hA B hB hne
    obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB'G', rfl⟩ := Finset.mem_image.mp hB
    have hne' : A' ≠ B' := fun h => hne (congrArg (fun T => T ∪ S) h)
    rw [← hY' A' hA'G' B' hB'G' hne']
    ext y
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto

theorem main : H1 → H2 → type_of% @OMA.S_wp_sunflower_conjecture.main := by
  intro h1 h2 r hr
  obtain ⟨C₀, K, hH1⟩ := h1 r hr
  choose M hM using h2 r hr
  refine ⟨max C₀ ((Finset.range K).sup M), ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n F hunif hcard
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exfalso
    have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB => by
      rw [Finset.card_eq_zero.mp (hunif A hA), Finset.card_eq_zero.mp (hunif B hB)]
    rw [pow_zero] at hcard
    omega
  rcases lt_or_ge k K with hkK | hkK
  · apply hM k n F hunif
    calc M k ≤ (Finset.range K).sup M := Finset.le_sup (Finset.mem_range.mpr hkK)
      _ ≤ max C₀ ((Finset.range K).sup M) := le_max_right _ _
      _ ≤ (max C₀ ((Finset.range K).sup M)) ^ k := Nat.le_self_pow hkpos.ne' _
      _ < F.card := hcard
  · by_cases hspread : ∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ (max C₀ ((Finset.range K).sup M)) ^ (k - S.card)
    · exact hH1 _ (le_max_left _ _) k n hkK F hunif hcard hspread
    · push Not at hspread
      obtain ⟨S, hSne, hdeg⟩ := hspread
      have hpos : 0 < (F.filter (fun A => S ⊆ A)).card := by omega
      obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hpos
      obtain ⟨hA₀F, hSA₀⟩ := Finset.mem_filter.mp hA₀
      have hSk : S.card ≤ k := by
        rw [← hunif A₀ hA₀F]
        exact Finset.card_le_card hSA₀
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      apply lift_link F S
      have hinj : Set.InjOn (fun A => A \ S) ((F.filter (fun A => S ⊆ A) : Finset _) : Set _) := by
        intro A hA B hB hEq
        have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
        have hSB : S ⊆ B := (Finset.mem_filter.mp hB).2
        have h' : A \ S ∪ S = B \ S ∪ S := congrArg (fun T => T ∪ S) hEq
        rwa [Finset.sdiff_union_of_subset hSA, Finset.sdiff_union_of_subset hSB] at h'
      refine ih (k - S.card) (by omega) n _ ?_ ?_
      · intro A' hA'
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
        obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
        rw [Finset.card_sdiff_of_subset hSA, hunif A hAF]
      · rw [Finset.card_image_of_injOn hinj]
        exact hdeg

end OMA.R_wp_sunflower_conjecture_R3
