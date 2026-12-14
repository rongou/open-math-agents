import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1

/-! Impose one lifted conjugacy relation per word in the finite ball. -/

-- Credit: @longvvy

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H2 := by
  classical
  intro d G _ e a hsurj hnoncomm r hlocal
  let F := FreeGroup (Fin d)
  let f : F →* G := FreeGroup.lift e
  let Words := Σ n : Fin (r + 1), Fin n.val → Fin d × Bool
  let word (i : Words) : List (Fin d × Bool) := List.ofFn i.2
  have witnesses (i : Words) :
      ∃ (n : ℤ) (c : F), f c * f (FreeGroup.mk (word i)) * (f c)⁻¹ = f a ^ n := by
    have hi : (word i).length ≤ r := by
      simpa [word] using Nat.le_of_lt_succ i.1.isLt
    obtain ⟨n, hn⟩ := hlocal (word i) hi
    obtain ⟨g, hg⟩ := isConj_iff.mp hn
    obtain ⟨c, rfl⟩ := hsurj g
    exact ⟨n, c, hg⟩
  choose exponent conjugator hconj using witnesses
  let rel (i : Words) : F :=
    (conjugator i * FreeGroup.mk (word i) * (conjugator i)⁻¹) * (a ^ exponent i)⁻¹
  let rels : Finset F := Finset.univ.image rel
  let N : Subgroup F := Subgroup.normalClosure (rels : Set F)
  let : N.Normal := inferInstanceAs (Subgroup.normalClosure (rels : Set F)).Normal
  have hker : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ rels from hx)
    change f (rel i) = 1
    change f ((conjugator i * FreeGroup.mk (word i) * (conjugator i)⁻¹) *
      (a ^ exponent i)⁻¹) = 1
    rw [map_mul f, map_mul f, map_mul f, map_inv f, map_inv f, map_zpow f, hconj,
      mul_inv_cancel]
  let q := QuotientGroup.mk' N
  let lift := QuotientGroup.lift N f hker
  have lift_q (x : F) : lift (q x) = f x := QuotientGroup.lift_mk N hker x
  refine ⟨N, inferInstance, ⟨(rels : Set F), rels.finite_toSet, rfl⟩, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnoncomm
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    refine ⟨q u, q v, fun he => hxy ?_⟩
    simpa only [map_mul, lift_q] using congrArg lift he
  · intro w hw
    let i : Words := ⟨⟨w.length, by omega⟩, w.get⟩
    have hword : word i = w := List.ofFn_get w
    have hrel : q (rel i) = 1 :=
      (QuotientGroup.eq_one_iff (rel i)).mpr
        (Subgroup.subset_normalClosure (show rel i ∈ rels from
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    refine ⟨exponent i, isConj_iff.mpr ⟨q (conjugator i), ?_⟩⟩
    simp only [rel, map_mul, map_inv, map_zpow, hword] at hrel
    exact mul_inv_eq_one.mp hrel
