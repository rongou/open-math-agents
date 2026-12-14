import OMAReductions.R_mo_298336_R1

/- Credit: @bigdegenenergy.  We sum the operation of adding a first arrow over
all elements of the group.  In positive degree the extra first face contributes
one copy of the input for each group element. -/
open CategoryTheory CategoryTheory.Limits

namespace FiniteNerveChains

variable (G : Type) [Group G]
private abbrev B := nerve (SingleObj G)
private abbrev Q := ModuleCat.of ℚ ℚ
private noncomputable abbrev K := (B G).chainComplex Q
private abbrev Simplex (n : ℕ) := ComposableArrows (SingleObj G) n
private abbrev addFirst {n : ℕ} (x : Simplex G n) (a : G) : Simplex G (n+1) :=
  x.precomp (X := SingleObj.star G) a
private noncomputable abbrev gen {n : ℕ} (x : Simplex G n) : Q ⟶ (K G).X n :=
  (B G).ιChainComplex x

private abbrev face {n : ℕ} (i : Fin (n+2)) (x : Simplex G (n+1)) : Simplex G n :=
  (B G).δ i x

private lemma gen_d (n : ℕ) (x : Simplex G (n+1)) :
    gen G x ≫ (K G).d (n+1) n = ∑ i : Fin (n+2), ((-1 : ℤ)^i.val) • gen G (face G i x) :=
  (B G).ιChainComplex_d Q x

variable [Fintype G]

private noncomputable def insertSum (n : ℕ) : (K G).X n ⟶ (K G).X (n+1) :=
  Sigma.desc (fun x : Simplex G n => ∑ a : G, gen G (addFirst G x a))

private lemma gen_insertSum {n : ℕ} (x : Simplex G n) :
    gen G x ≫ insertSum G n = ∑ a : G, gen G (addFirst G x a) := by
  apply Sigma.ι_desc

-- Removing the old first vertex changes the inserted group element by a
-- translation.  Removing any later vertex does not change it.
private lemma face_one (x : Simplex G 4) (a : G) :
    (B G).δ 1 (addFirst G x a) = addFirst G ((B G).δ 0 x) ((x.map' 0 1 : G) * a) := by
  refine ComposableArrows.ext ?_ ?_
  · intro k; rfl
  intro i hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  interval_cases i <;> rfl

set_option maxHeartbeats 800000 in
private lemma face_later (x : Simplex G 4) (a : G) (j : Fin 4) :
    (B G).δ j.succ.succ (addFirst G x a) = addFirst G ((B G).δ j.succ x) a := by
  refine ComposableArrows.ext ?_ ?_
  · intro k; rfl
  intro i hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  fin_cases j <;> interval_cases i <;> rfl

private lemma face_sum (x : Simplex G 4) (i : Fin 5) :
    (∑ a : G, gen G (face G i.succ (addFirst G x a))) =
      ∑ a : G, gen G (addFirst G (face G i x) a) := by
  unfold face
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [show (0 : Fin 5).succ = 1 from rfl, face_one]
    exact (Group.mulLeft_bijective (x.map' 0 1 : G)).sum_comp
      (fun a : G => gen G (addFirst G ((B G).δ 0 x) a))
  · simp only [face_later]

private lemma contracting :
    insertSum G 4 ≫ (K G).d 5 4 + (K G).d 4 3 ≫ insertSum G 3 =
      Fintype.card G • 𝟙 ((K G).X 4) := by
  apply (B G).chainComplex_hom_ext
  intro (x : Simplex G 4)
  change gen G x ≫ _ = gen G x ≫ _
  rw [Preadditive.comp_add, ← Category.assoc, gen_insertSum, Preadditive.sum_comp,
    Preadditive.comp_nsmul, Category.comp_id]
  rw [← Category.assoc, gen_d G 3]
  simp only [gen_d G 4, Preadditive.sum_comp, Preadditive.zsmul_comp, gen_insertSum]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, nerve.δ₀_eq, ComposableArrows.precomp_δ₀,
    Finset.sum_const, Finset.card_univ, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, face_sum]
  abel

private lemma vanishes : Limits.IsZero ((B G).homology Q 4) := by
  apply ((K G).exactAt_iff_isZero_homology 4).mp
  rw [(K G).exactAt_iff' 5 4 3 (ChainComplex.prev ℕ 4) (ChainComplex.next_nat_succ 3),
    ShortComplex.moduleCat_exact_iff]
  change ∀ (z : (K G).X 4), (K G).d 4 3 z = 0 → ∃ w, (K G).d 5 4 w = z
  intro z hz
  have h := congrArg (fun f : (K G).X 4 ⟶ (K G).X 4 => f z) (contracting G)
  change (K G).d 5 4 (insertSum G 4 z) + insertSum G 3 ((K G).d 4 3 z) = _ at h
  simp only [hz, map_zero, add_zero] at h
  have h' : (K G).d 5 4 (insertSum G 4 z) = (Fintype.card G : ℚ) • z := by
    change _ = (Fintype.card G • (LinearMap.id : (K G).X 4 →ₗ[ℚ] (K G).X 4)) z at h
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using h
  refine ⟨(Fintype.card G : ℚ)⁻¹ • insertSum G 4 z, ?_⟩
  rw [map_smul, h', inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

end FiniteNerveChains

theorem OMA.solution : OMA.R_mo_298336_R1.H1 := by
  intro F _ _
  letI := Fintype.ofFinite (OMA.S_mo_298336.PGL₂ F)
  exact FiniteNerveChains.vanishes _
