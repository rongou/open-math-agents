import OMAReductions.R_arxiv_2502_05875_R1

/-!
Proof of `H1` in the reduction `R1` of the extended weak order conjecture (arXiv:2502.05875):
every abelian Coxeter group (`M i j = 2` for all `i ≠ j`, i.e., `W ≅ (ℤ/2ℤ)^⊕I` of arbitrary
finite or infinite rank `I`) has a profinite semidistributive extended weak order.

Specifically:
1. The Cartan matrix is `2 · I`, so each reflection negates its own simple root and fixes all
   other simple roots; hence `positiveRoots M = Set.range simpleRoot`.
2. By linear independence of simple roots, every subset of `positiveRoots M` is closed in
   `positiveRoots M`, giving an order isomorphism `Biclosed M ≃ Set I`.
3. `Set I` is a complete distributive (hence semidistributive) lattice, and coordinate evaluations
   `Set I → Prop ≃ Fin 2` provide surjective `CompleteLatticeHom`s separating any two distinct sets.

Credit: @bigdegenenergy
-/

namespace OMA.P_arxiv_2502_05875_R1_H1

open OMA.S_arxiv_2502_05875
open OMA.R_arxiv_2502_05875_R1

lemma q0 {I : Type*} :
    Function.Injective (simpleRoot : I → RootSpace I) := by
  intro i j hij
  have hval := congr_arg (fun f : RootSpace I => f i) hij
  rw [simpleRoot_eq_single, simpleRoot_eq_single, Finsupp.single_eq_same] at hval
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at hval
  exact one_ne_zero hval

lemma q1 {I : Type*} (M : CoxeterMatrix I)
    (hM : ∀ i j : I, i ≠ j → M i j = 2) (i j : I) :
    reflect M (simpleRoot i) j = simpleRoot i ∨ reflect M (simpleRoot i) j = - simpleRoot i := by
  unfold reflect
  have hsum : (simpleRoot i).sum (fun k z => z * cartan M k j) = cartan M i j := by
    rw [simpleRoot_eq_single, Finsupp.sum_single_index (by simp), one_mul]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    right
    rw [cartan_diag]
    ext k
    simp [two_smul]
  · left
    rw [cartan_eq_zero_of_eq_two M (hM i j hij), zero_smul, sub_zero]

lemma q2 {I : Type*} (M : CoxeterMatrix I)
    (hM : ∀ i j : I, i ≠ j → M i j = 2) (i j : I) :
    reflect M (- simpleRoot i) j = simpleRoot i ∨ reflect M (- simpleRoot i) j = - simpleRoot i := by
  unfold reflect
  have hneg : - simpleRoot i = Finsupp.single i (-1 : ℝ) := by
    rw [simpleRoot_eq_single, Finsupp.single_neg]
  have hsum : (- simpleRoot i).sum (fun k z => z * cartan M k j) = - cartan M i j := by
    rw [hneg, Finsupp.sum_single_index (by simp), neg_one_mul]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    left
    rw [cartan_diag]
    ext k
    simp [neg_smul, two_smul]
  · right
    rw [cartan_eq_zero_of_eq_two M (hM i j hij), neg_zero, zero_smul, sub_zero]

lemma q3 {I : Type*} (M : CoxeterMatrix I)
    (hM : ∀ i j : I, i ≠ j → M i j = 2) (i : I) :
    ∀ (w : List I) (v : RootSpace I),
      (v = simpleRoot i ∨ v = - simpleRoot i) →
        w.foldl (reflect M) v = simpleRoot i ∨ w.foldl (reflect M) v = - simpleRoot i
  | [], _, hv => hv
  | j :: w, v, hv => by
      refine q3 M hM i w (reflect M v j) ?_
      rcases hv with rfl | rfl
      · exact q1 M hM i j
      · exact q2 M hM i j

lemma q4 {I : Type*} (M : CoxeterMatrix I)
    (hM : ∀ i j : I, i ≠ j → M i j = 2) :
    positiveRoots M = Set.range simpleRoot := by
  ext v
  constructor
  · rintro ⟨hpos, i, w, rfl⟩
    rcases q3 M hM i w (simpleRoot i) (Or.inl rfl) with h1 | h2
    · exact ⟨i, h1.symm⟩
    · exfalso
      have hi : 0 ≤ (w.foldl (reflect M) (simpleRoot i)) i := hpos i
      rw [h2, Finsupp.neg_apply, simpleRoot_eq_single, Finsupp.single_eq_same] at hi
      linarith
  · rintro ⟨i, rfl⟩
    refine ⟨fun k => ?_, i, [], rfl⟩
    rw [simpleRoot_eq_single]
    by_cases h : i = k
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

lemma q5 {I : Type*} (M : CoxeterMatrix I)
    (hM : ∀ i j : I, i ≠ j → M i j = 2)
    {S : Set (RootSpace I)} (hS : S ⊆ positiveRoots M) :
    ClosedInRoots (positiveRoots M) S := by
  have hR : positiveRoots M = Set.range simpleRoot := q4 M hM
  intro u v hu hv a b _ _ hw
  rw [hR] at hS hw
  rcases hS hu with ⟨i, rfl⟩
  rcases hS hv with ⟨j, rfl⟩
  rcases hw with ⟨k, hk⟩
  by_cases hki : k = i
  · subst hki
    rwa [← hk]
  · by_cases hkj : k = j
    · subst hkj
      rwa [← hk]
    · exfalso
      have hval := congr_arg (fun f : RootSpace I => f k) hk
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        simpleRoot_eq_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj,
        mul_zero, add_zero] at hval
      exact one_ne_zero hval

lemma q6 (I : Type) :
    @IsSemidistributive (Set I) inferInstance := by
  refine ⟨fun x y z h => ?_, fun x y z h => ?_⟩
  · rw [sup_inf_left, ← h, inf_idem]
  · rw [inf_sup_left, ← h, sup_idem]

lemma q7 (I : Type) :
    @HasSeparatingFiniteQuotients (Set I) inferInstance := by
  intro x y hxy
  have hex : ∃ i : I, (i ∈ x) ≠ (i ∈ y) := by
    by_contra h
    push Not at h
    apply hxy
    ext i
    exact eq_iff_iff.mp (h i)
  rcases hex with ⟨i, hi⟩
  let e2 : Fin 2 ≃ Prop :=
    { toFun := fun k => k = 1
      invFun := fun P => by classical exact if P then 1 else 0
      left_inv := fun k => by fin_cases k <;> simp
      right_inv := fun P => by
        classical
        by_cases hP : P <;> simp [hP] }
  let F : CompleteLattice (Fin 2) := Fintype.toCompleteLattice (Fin 2)
  let _ : CompleteLattice (Fin 2) := F
  let iso : Fin 2 ≃o Prop :=
    { e2 with
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [e2] }
  let g : CompleteLatticeHom Prop (Fin 2) :=
    CompleteLatticeHom.OrderIso.toCompleteLatticeHom iso.symm
  let ev : CompleteLatticeHom (Set I) Prop :=
    { toFun := fun S => i ∈ S
      map_sSup' := fun T => by
        apply propext
        simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, sSup_Prop_eq, Set.mem_image]
        exact ⟨fun ⟨t, ht, hit⟩ => ⟨i ∈ t, ⟨t, ht, rfl⟩, hit⟩,
          fun ⟨p, ⟨t, ht, htp⟩, hp⟩ => ⟨t, ht, htp.symm ▸ hp⟩⟩
      map_sInf' := fun T => by
        apply propext
        simp only [Set.sInf_eq_sInter, Set.mem_sInter, sInf_Prop_eq, Set.mem_image]
        exact ⟨fun h p ⟨t, ht, htp⟩ => htp ▸ h t ht,
          fun h t ht => h (i ∈ t) ⟨t, ht, rfl⟩⟩ }
  have hev_surj : Function.Surjective ev := fun P => ⟨fun _ : I => P, rfl⟩
  have hg_surj : Function.Surjective g := iso.symm.surjective
  refine ⟨2, F, g.comp ev, hg_surj.comp hev_surj, ?_⟩
  intro hEq
  exact hi (iso.symm.injective hEq)

end OMA.P_arxiv_2502_05875_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1.H1 := by
  intro I M hM
  have hR : OMA.S_arxiv_2502_05875.positiveRoots M =
      Set.range OMA.S_arxiv_2502_05875.simpleRoot :=
    OMA.P_arxiv_2502_05875_R1_H1.q4 M hM
  let e : OMA.S_arxiv_2502_05875.Biclosed M ≃ Set I :=
    { toFun := fun B => OMA.S_arxiv_2502_05875.simpleRoot ⁻¹' B.val
      invFun := fun S =>
        ⟨OMA.S_arxiv_2502_05875.simpleRoot '' S,
          by
            rw [hR]
            exact Set.image_subset_range _ _,
          OMA.P_arxiv_2502_05875_R1_H1.q5 M hM (by
            rw [hR]
            exact Set.image_subset_range _ _),
          OMA.P_arxiv_2502_05875_R1_H1.q5 M hM Set.sdiff_subset⟩
      left_inv := fun B => by
        ext v
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hv
          have hv' : v ∈ Set.range OMA.S_arxiv_2502_05875.simpleRoot := hR ▸ B.2.1 hv
          rcases hv' with ⟨i, rfl⟩
          exact ⟨i, hv, rfl⟩
      right_inv := fun S =>
        Set.preimage_image_eq S OMA.P_arxiv_2502_05875_R1_H1.q0 }
  obtain ⟨L, hL_le, hL_sd, hL_sep⟩ :=
    OMA.R_arxiv_2502_05875_R1.equiv_completeLattice_props e inferInstance
      (OMA.P_arxiv_2502_05875_R1_H1.q6 I)
      (OMA.P_arxiv_2502_05875_R1_H1.q7 I)
  refine ⟨L, ?_, hL_sd, hL_sep⟩
  intro a b
  rw [hL_le]
  change (OMA.S_arxiv_2502_05875.simpleRoot ⁻¹' a.val) ⊆
      (OMA.S_arxiv_2502_05875.simpleRoot ⁻¹' b.val) ↔ a.val ⊆ b.val
  constructor
  · intro h v hv
    have hv' : v ∈ Set.range OMA.S_arxiv_2502_05875.simpleRoot := hR ▸ a.2.1 hv
    rcases hv' with ⟨i, rfl⟩
    exact h hv
  · intro h i hi
    exact h hi
