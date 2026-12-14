import OMAStatements.S_mo_284479

namespace OMA.S_mo_284479

open scoped MatrixGroups

private def weight {k : ℕ} (d : Fin k → ℕ) (i : BlockIndex d) : ℂ :=
  if i.2.val = 0 then 2 else 1

private lemma weight_ne_zero {k : ℕ} (d : Fin k → ℕ) (i : BlockIndex d) :
    weight d i ≠ 0 := by
  unfold weight
  split <;> norm_num

private noncomputable def stabilizer {k : ℕ} (d : Fin k → ℕ) : GL (BlockIndex d) ℂ :=
  ⟨Matrix.diagonal (weight d), Matrix.diagonal (fun i => (weight d i)⁻¹),
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (weight_ne_zero d i)),
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (weight_ne_zero d i))⟩

private lemma stabilizer_commutes {k : ℕ} (d : Fin k → ℕ) :
    (stabilizer d).val * chainRepresentative d =
      chainRepresentative d * (stabilizer d).val := by
  ext i j
  change (Matrix.diagonal (weight d) * chainRepresentative d) i j =
    (chainRepresentative d * Matrix.diagonal (weight d)) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : j.1.val + 1 = i.1.val ∧ i.2.val = j.2.val
  · simp [chainRepresentative, h, weight]
  · simp [chainRepresentative, h]

private lemma stabilizer_nontrivial {k : ℕ} (d : Fin k → ℕ) (h : ∃ b, 2 ≤ d b) :
    Matrix.ProjGenLinGroup.mk (stabilizer d) ≠ 1 := by
  obtain ⟨b, hb⟩ := h
  let i₀ : BlockIndex d := ⟨b, ⟨0, by omega⟩⟩
  let i₁ : BlockIndex d := ⟨b, ⟨1, by omega⟩⟩
  intro he
  have hm : Matrix.ProjGenLinGroup.mk (1 : GL (BlockIndex d) ℂ) =
      Matrix.ProjGenLinGroup.mk (stabilizer d) := he.symm
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hm
  have hdiag (i : BlockIndex d) : weight d i = (u : ℂ) := by
    rw [one_mul] at hu
    have hi := congrArg (fun a : GL (BlockIndex d) ℂ => a.val i i) hu.symm
    simpa [stabilizer, Matrix.scalar_apply] using hi
  have hw := (hdiag i₀).trans (hdiag i₁).symm
  norm_num [weight, i₀, i₁] at hw

private lemma representative_mem_domain {k : ℕ} (d : Fin k → ℕ) :
    chainRepresentative d ∈ Domain d := by
  refine ⟨0, by simp, ?_, 1, ?_, ?_⟩
  · intro i j _
    rfl
  · intro i j hij
    exact Matrix.one_apply_ne (fun he => hij (congrArg Sigma.fst he))
  · simp [matrixConjugation]

private lemma no_product_bijection {k : ℕ} (d : Fin k → ℕ) (h : ∃ b, 2 ≤ d b)
    (S : Set (BlockMatrix d)) :
    ¬ Set.BijOn (fun q : PGL(BlockIndex d, ℂ) × BlockMatrix d => adjoint q.1 q.2)
      (ParabolicPoints d ×ˢ S) (Domain d) := by
  intro hf
  obtain ⟨⟨g, y⟩, ⟨hg, hy⟩, hgy⟩ := hf.surjOn (representative_mem_domain d)
  obtain ⟨a, rfl, ha⟩ := hg
  change matrixConjugation a y = chainRepresentative d at hgy
  let t := stabilizer d
  have hta : UpperBlocks (d := d) (t * a).val := by
    intro i j hij
    change (Matrix.diagonal (weight d) * a.val) i j = 0
    rw [Matrix.diagonal_mul, ha i j hij, mul_zero]
  have hty : matrixConjugation (t * a) y = chainRepresentative d := by
    calc
      matrixConjugation (t * a) y = t.val * matrixConjugation a y * (t⁻¹).val := by
        simp only [matrixConjugation, Units.val_mul, mul_inv_rev, mul_assoc]
      _ = chainRepresentative d := by
        rw [hgy, stabilizer_commutes d, mul_assoc, Units.mul_inv, mul_one]
  have hnew : (Matrix.ProjGenLinGroup.mk (t * a), y) ∈ ParabolicPoints d ×ˢ S :=
    ⟨⟨t * a, rfl, hta⟩, hy⟩
  have hold : (Matrix.ProjGenLinGroup.mk a, y) ∈ ParabolicPoints d ×ˢ S :=
    ⟨⟨a, rfl, ha⟩, hy⟩
  have he := hf.injOn hnew hold (hty.trans hgy.symm)
  have hleft : Matrix.ProjGenLinGroup.mk (t * a) = Matrix.ProjGenLinGroup.mk a :=
    congrArg Prod.fst he
  rw [map_mul] at hleft
  exact stabilizer_nontrivial d h (mul_right_cancel (hleft.trans (one_mul _).symm))

end OMA.S_mo_284479

open OMA.S_mo_284479 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284479.main) := by
  intro hs
  let d : Fin 2 → ℕ := fun b => if b = 0 then 1 else 2
  have hpos (b : Fin 2) : 0 < d b := by
    unfold d
    split <;> decide
  have hlarge : ∃ b, 2 ≤ d b := ⟨1, by decide⟩
  obtain ⟨S, _, hS⟩ := hs 2 d (by decide) hpos hlarge
  exact no_product_bijection d hlarge S hS
