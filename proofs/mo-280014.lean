import OMAStatements.S_mo_280014
import Mathlib

-- Proof: pick in each infinite member a point outside the earlier infinite members, so every
-- member meets the set R of picked points finitely. Zorn for families of finite sets, twice:
-- T maximal outside R holding no finite member, then U maximal inside R holding no trace A ∩ R
-- of a member with A \ R inside T. The complement of T ∪ U meets every member minimally.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_280014

/-- For a family G of finite nonempty sets and any set Y, some subset V of Y contains no member
of G and is maximal with this property inside Y. -/
lemma maxfree {S : Type} (G : Set (Set S)) (hfin : ∀ A ∈ G, A.Finite)
    (hne : ∀ A ∈ G, A.Nonempty) (Y : Set S) :
    ∃ V ⊆ Y, (∀ A ∈ G, ¬ A ⊆ V) ∧ ∀ y ∈ Y, y ∉ V → ∃ A ∈ G, A ⊆ insert y V := by
  let F : Set (Set S) := {V | V ⊆ Y ∧ ∀ A ∈ G, ¬ A ⊆ V}
  have h0 : (∅ : Set S) ∈ F :=
    ⟨Set.empty_subset _, fun A hA hsub => (hne A hA).ne_empty (Set.subset_empty_iff.mp hsub)⟩
  obtain ⟨V, -, hV⟩ := zorn_subset_nonempty F (fun c cF cch cne =>
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun t tc => (cF tc).1, fun A hA hsub => by
      obtain ⟨t, tc, st⟩ :=
        cch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion cne (hfin A hA) hsub
      exact (cF tc).2 A hA st⟩, fun s sc => Set.subset_sUnion_of_mem sc⟩) ∅ h0
  refine ⟨V, hV.1.1, hV.1.2, fun y hy hyV => ?_⟩
  by_contra hcon0
  have hcon : ∀ A ∈ G, ¬ A ⊆ insert y V := fun A hA hsub => hcon0 ⟨A, hA, hsub⟩
  have hmem : insert y V ∈ F := ⟨Set.insert_subset hy hV.1.1, hcon⟩
  exact hyV (hV.2 hmem (Set.subset_insert y V) (Set.mem_insert y V))

theorem OMA.solution : type_of% @OMA.S_mo_280014.main := by
  intro S L hne hlin hcount
  let I : Set (Set S) := {A ∈ L | A.Infinite}
  have : Countable I := hcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  -- a reserved point in each infinite member, avoiding the earlier infinite members
  have hres : ∀ B : I, ∃ x ∈ (B : Set S), ∀ B' : I, e B' < e B → x ∉ (B' : Set S) := by
    intro B
    have hfinU : (⋃ B' ∈ {B' : I | e B' < e B}, ((B : Set S) ∩ B')).Finite := by
      apply Set.Finite.biUnion ((Set.finite_Iio (e B)).preimage he.injOn)
      intro B' hB'
      apply Set.Subsingleton.finite
      apply hlin B B.2.1 B' B'.2.1
      intro hEq
      have hBB : B' = B := Subtype.ext hEq.symm
      rw [hBB] at hB'
      exact lt_irrefl (e B) (Set.mem_Iio.mp hB')
    obtain ⟨x, hxB, hxU⟩ := (B.2.2.sdiff hfinU).nonempty
    exact ⟨x, hxB, fun B' hB' hxB' => hxU (Set.mem_biUnion hB' ⟨hxB, hxB'⟩)⟩
  choose r hrB hrA using hres
  let R : Set S := Set.range r
  -- every member meets the reserved set in a finite set
  have hRfin : ∀ A ∈ L, (A ∩ R).Finite := by
    intro A hA
    by_cases hAf : A.Finite
    · exact hAf.subset Set.inter_subset_left
    · let A' : I := ⟨A, hA, hAf⟩
      apply (((Set.finite_Iic (e A')).preimage he.injOn).image r).subset
      rintro x ⟨hxA, B, rfl⟩
      refine ⟨B, ?_, rfl⟩
      show e B ≤ e A'
      by_contra hlt0
      have hlt : e A' < e B := not_le.mp hlt0
      exact hrA B A' hlt hxA
  -- stage one: outside R, against the finite members
  obtain ⟨T, hTY, hTfree, hTmax⟩ := maxfree {A | A ∈ L ∧ A.Finite} (fun A hA => hA.2)
    (fun A hA => hne A hA.1) Rᶜ
  -- stage two: inside R, against the traces A ∩ R of members with A \ R inside T
  have hfin2 : ∀ C ∈ {C | ∃ A ∈ L, A \ R ⊆ T ∧ C = A ∩ R}, C.Finite := by
    rintro C ⟨A, hA, -, rfl⟩
    exact hRfin A hA
  have hne2 : ∀ C ∈ {C | ∃ A ∈ L, A \ R ⊆ T ∧ C = A ∩ R}, C.Nonempty := by
    rintro C ⟨A, hA, hAT, rfl⟩
    by_contra hC
    rw [Set.not_nonempty_iff_eq_empty] at hC
    by_cases hAf : A.Finite
    · apply hTfree A ⟨hA, hAf⟩
      intro x hx
      apply hAT
      refine ⟨hx, fun hxR => ?_⟩
      have hxx : x ∈ A ∩ R := ⟨hx, hxR⟩
      rw [hC] at hxx
      exact hxx
    · let A' : I := ⟨A, hA, hAf⟩
      have hxx : r A' ∈ A ∩ R := ⟨hrB A', ⟨A', rfl⟩⟩
      rw [hC] at hxx
      exact hxx
  obtain ⟨U, hUY, hUfree, hUmax⟩ := maxfree _ hfin2 hne2 R
  refine ⟨(T ∪ U)ᶜ, ?_, ?_⟩
  · -- every member is met
    intro A hA
    by_contra hAM
    rw [Set.not_nonempty_iff_eq_empty] at hAM
    have hsub : ∀ x ∈ A, x ∈ T ∪ U := by
      intro x hx
      by_contra hx'
      have hxx : x ∈ A ∩ (T ∪ U)ᶜ := ⟨hx, hx'⟩
      rw [hAM] at hxx
      exact hxx
    apply hUfree (A ∩ R) ⟨A, hA, ?_, rfl⟩
    · rintro x ⟨hxA, hxR⟩
      rcases hsub x hxA with hxT | hxU
      · exact absurd hxR (hTY hxT)
      · exact hxU
    · rintro x ⟨hxA, hxR⟩
      rcases hsub x hxA with hxT | hxU
      · exact hxT
      · exact absurd (hUY hxU) hxR
  · -- every chosen point has a private member
    intro m hm
    have hmT : m ∉ T := fun h => hm (Or.inl h)
    have hmU : m ∉ U := fun h => hm (Or.inr h)
    by_cases hmR : m ∈ R
    · obtain ⟨C, ⟨A, hA, hAT, rfl⟩, hCsub⟩ := hUmax m hmR hmU
      refine ⟨A, hA, Set.subset_empty_iff.mp ?_⟩
      rintro x ⟨hxA, hxM, hxm⟩
      by_cases hxR : x ∈ R
      · rcases hCsub ⟨hxA, hxR⟩ with hxe | hxU
        · exact hxm hxe
        · exact hxM (Or.inr hxU)
      · exact hxM (Or.inl (hAT ⟨hxA, hxR⟩))
    · obtain ⟨A, ⟨hA, -⟩, hAsub⟩ := hTmax m hmR hmT
      refine ⟨A, hA, Set.subset_empty_iff.mp ?_⟩
      rintro x ⟨hxA, hxM, hxm⟩
      rcases hAsub hxA with hxe | hxT
      · exact hxm hxe
      · exact hxM (Or.inl hxT)

