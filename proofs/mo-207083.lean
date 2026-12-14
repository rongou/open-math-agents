import OMAStatements.S_mo_207083
import Mathlib

namespace W235_207083

lemma split (s : Set (Fin 2 → ℝ)) (hs : Convex ℝ s) (a b : Fin 2 → ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ∃ s1 s2 : Set (Fin 2 → ℝ), s1.Nonempty ∧ s2.Nonempty ∧ Convex ℝ s1 ∧
      Convex ℝ s2 ∧ s1 ⊆ s ∧ s2 ⊆ s ∧ Disjoint s1 s2 ∧ s1 ∪ s2 = s := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra h
    push_neg at h
    exact hab (funext h)
  have hlin : IsLinearMap ℝ (fun x : Fin 2 → ℝ => x j) := (LinearMap.proj (R := ℝ) j).isLinear
  set c := (a j + b j) / 2
  refine ⟨s ∩ {x | x j < c}, s ∩ {x | c ≤ x j}, ?_, ?_, hs.inter (convex_halfSpace_lt hlin c),
    hs.inter (convex_halfSpace_ge hlin c), Set.inter_subset_left, Set.inter_subset_left, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨a, ha, show a j < c by simp only [c]; linarith⟩
    · exact ⟨b, hb, show b j < c by simp only [c]; linarith⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨b, hb, show c ≤ b j by simp only [c]; linarith⟩
    · exact ⟨a, ha, show c ≤ a j by simp only [c]; linarith⟩
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
    simp only [Set.mem_setOf_eq] at hx1 hx2
    linarith
  · ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge (x j) c with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩

def Good (n : ℕ) (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ))
    (Q : Finset (Set (Fin 2 → ℝ))) : Prop :=
  (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
    (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
    ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X

lemma grow (n : ℕ) (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ)) (hX : X.Infinite) :
    ∀ k : ℕ, ∀ Q, Good n X P Q → Q.card + k = n → ∃ Q', Good n X P Q' ∧ Q'.card = n := by
  intro k
  induction k with
  | zero => intro Q hQ hk; exact ⟨Q, hQ, by simpa using hk⟩
  | succ k ih =>
    intro Q hQ hk
    obtain ⟨hmem, hdisj, hunion⟩ := hQ
    obtain ⟨s, hsQ, a, ha, b, hb, hab⟩ : ∃ s ∈ Q, ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
      by_contra h
      push_neg at h
      apply hX
      rw [← hunion]
      exact Set.Finite.sUnion Q.finite_toSet (fun t ht => Set.Subsingleton.finite
        (fun x hx y hy => h t ht x hx y hy))
    obtain ⟨hsne, hsc, i, hsi⟩ := hmem s hsQ
    obtain ⟨s1, s2, h1n, h2n, h1c, h2c, h1s, h2s, h12, hu⟩ := split s hsc a b ha hb hab
    have hdis_other : ∀ t ∈ Q.erase s, Disjoint s t := by
      intro t ht
      rw [Finset.mem_erase] at ht
      exact hdisj hsQ ht.2 (Ne.symm ht.1)
    have h2not : s2 ∉ Q.erase s := by
      intro h
      have := hdis_other s2 h
      obtain ⟨x, hx⟩ := h2n
      exact Set.disjoint_left.mp this (h2s hx) hx
    have h1not : s1 ∉ insert s2 (Q.erase s) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · obtain ⟨x, hx⟩ := h1n
        exact Set.disjoint_left.mp h12 hx (h ▸ hx)
      · have := hdis_other s1 h
        obtain ⟨x, hx⟩ := h1n
        exact Set.disjoint_left.mp this (h1s hx) hx
    apply ih (insert s1 (insert s2 (Q.erase s)))
    · refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · exact ⟨h1n, h1c, i, h1s.trans hsi⟩
        · exact ⟨h2n, h2c, i, h2s.trans hsi⟩
        · exact hmem t (Finset.mem_of_mem_erase ht)
      · rw [Finset.coe_insert, Finset.coe_insert]
        have hbase : ((Q.erase s : Finset _) : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id :=
          hdisj.subset (by intro t ht; exact Finset.mem_of_mem_erase ht)
        apply Set.PairwiseDisjoint.insert
        · apply Set.PairwiseDisjoint.insert hbase
          intro t ht _
          exact Set.disjoint_of_subset_left h2s (hdis_other t ht)
        · intro t ht hne
          rcases ht with rfl | ht
          · exact h12
          · exact Set.disjoint_of_subset_left h1s (hdis_other t ht)
      · rw [Finset.coe_insert, Finset.coe_insert, Set.sUnion_insert, Set.sUnion_insert,
          ← Set.union_assoc, hu, Finset.coe_erase, ← Set.sUnion_insert, Set.insert_diff_singleton,
          Set.insert_eq_of_mem (Finset.mem_coe.mpr hsQ), hunion]
    · rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not,
        Finset.card_erase_of_mem hsQ]
      have : 1 ≤ Q.card := Finset.card_pos.mpr ⟨s, hsQ⟩
      omega

end W235_207083

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  intro n X Y P hX hXc _ hXY hP hdisj hU
  let Q0 : Finset (Set (Fin 2 → ℝ)) :=
    (Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).image (fun i => X ∩ P i)
  have hQ0 : W235_207083.Good n X P Q0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [Q0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      exact ⟨hi, hXc.inter (hP i).2, i, Set.inter_subset_right⟩
    · intro s hs t ht hst
      simp only [Q0, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq,
        Finset.mem_univ, true_and] at hs ht
      obtain ⟨i, _, rfl⟩ := hs
      obtain ⟨j, _, rfl⟩ := ht
      have hij : i ≠ j := by rintro rfl; exact hst rfl
      exact Set.disjoint_of_subset Set.inter_subset_right Set.inter_subset_right (hdisj hij)
    · ext x
      simp only [Set.mem_sUnion, Q0, Finset.coe_image, Finset.coe_filter, Set.mem_image,
        Set.mem_setOf_eq, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ⟨i, _, rfl⟩, hx⟩; exact hx.1
      · intro hx
        have : x ∈ ⋃ i, P i := hU ▸ hXY hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
        exact ⟨X ∩ P i, ⟨i, ⟨x, hx, hi⟩, rfl⟩, hx, hi⟩
  have hcard : Q0.card ≤ n := by
    calc Q0.card ≤ (Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  obtain ⟨Q, ⟨h1, h2, h3⟩, h4⟩ :=
    W235_207083.grow n X P hX (n - Q0.card) Q0 hQ0 (by omega)
  exact ⟨Q, h4, h1, h2, h3⟩
