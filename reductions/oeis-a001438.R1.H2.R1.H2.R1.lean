import OMAReductions.R_oeis_a001438_R1_H2_R1

/-!
Reduction `oeis-a001438.R1.H2.R1.H2.R1` of step `H2` of `oeis-a001438.R1.H2.R1`:
symmetry-breaking and isotopy normalization of a binary-relation-free orthogonal pair `(A, B)`
of order 10 together with a transversal partition `col : Fin 10 → Fin 10 → Fin 10`.

By applying isotopies of `(A, B, col)`:
1. We normalize `A 0 j = j`, `A i 0 = i`, `B 0 j = j`, and `col t 0 = t`.
2. Orthogonality against row 0 then forces `A i j ≠ B i j` for all `i ≠ 0`, and in particular
   `B 1 0 ∉ {0, 1}`.
3. Conjugating by `Equiv.swap 2 (B 1 0)` (which fixes `0` and `1`) normalizes `B 1 0 = 2`.
4. Injectivity of `col 0` and `A 0 t = B 0 t = col t 0 = t` force `col t i ≠ t`,
   `A i (col t i) ≠ t`, and `B i (col t i) ≠ t` for all `i ≠ 0`, and `col 0 1 ≠ 0`.
5. Conjugating by `Equiv.swap 3 (col 0 1)` when `col 0 1 ∉ {1, 2}` normalizes `col 0 1 ∈ {1, 2, 3}`,
   splitting the residual cover problem cleanly into the three orbit cases `H1`, `H2`, `H3`.
-/

namespace OMA.R_oeis_a001438_R1_H2_R1_H2_R1

open OMA.S_oeis_a001438

/-- Normalized orthogonal pair and transversal cover with `col 0 1 = 1`. -/
def H1 : Prop :=
  ∀ A B : Fin 10 → Fin 10 → Fin 10, IsLatin A → IsLatin B → Orthogonal A B →
    (∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (A i j) + v (B i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0) →
    (∀ j, A 0 j = j) → (∀ i, A i 0 = i) → (∀ j, B 0 j = j) → B 1 0 = 2 →
    (∀ i j, i ≠ 0 → A i j ≠ B i j) →
    ¬ ∃ col : Fin 10 → Fin 10 → Fin 10,
      (∀ t, Function.Injective (col t)) ∧
      (∀ i, Function.Injective (fun t => col t i)) ∧
      (∀ t, Function.Injective (fun i => A i (col t i))) ∧
      (∀ t, Function.Injective (fun i => B i (col t i))) ∧
      (∀ t, col t 0 = t) ∧
      (∀ t i, i ≠ 0 → col t i ≠ t ∧ A i (col t i) ≠ t ∧ B i (col t i) ≠ t) ∧
      col 0 1 = 1

/-- Normalized orthogonal pair and transversal cover with `col 0 1 = 2`. -/
def H2 : Prop :=
  ∀ A B : Fin 10 → Fin 10 → Fin 10, IsLatin A → IsLatin B → Orthogonal A B →
    (∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (A i j) + v (B i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0) →
    (∀ j, A 0 j = j) → (∀ i, A i 0 = i) → (∀ j, B 0 j = j) → B 1 0 = 2 →
    (∀ i j, i ≠ 0 → A i j ≠ B i j) →
    ¬ ∃ col : Fin 10 → Fin 10 → Fin 10,
      (∀ t, Function.Injective (col t)) ∧
      (∀ i, Function.Injective (fun t => col t i)) ∧
      (∀ t, Function.Injective (fun i => A i (col t i))) ∧
      (∀ t, Function.Injective (fun i => B i (col t i))) ∧
      (∀ t, col t 0 = t) ∧
      (∀ t i, i ≠ 0 → col t i ≠ t ∧ A i (col t i) ≠ t ∧ B i (col t i) ≠ t) ∧
      col 0 1 = 2

/-- Normalized orthogonal pair and transversal cover with `col 0 1 = 3`. -/
def H3 : Prop :=
  ∀ A B : Fin 10 → Fin 10 → Fin 10, IsLatin A → IsLatin B → Orthogonal A B →
    (∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (A i j) + v (B i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0) →
    (∀ j, A 0 j = j) → (∀ i, A i 0 = i) → (∀ j, B 0 j = j) → B 1 0 = 2 →
    (∀ i j, i ≠ 0 → A i j ≠ B i j) →
    ¬ ∃ col : Fin 10 → Fin 10 → Fin 10,
      (∀ t, Function.Injective (col t)) ∧
      (∀ i, Function.Injective (fun t => col t i)) ∧
      (∀ t, Function.Injective (fun i => A i (col t i))) ∧
      (∀ t, Function.Injective (fun i => B i (col t i))) ∧
      (∀ t, col t 0 = t) ∧
      (∀ t i, i ≠ 0 → col t i ≠ t ∧ A i (col t i) ≠ t ∧ B i (col t i) ≠ t) ∧
      col 0 1 = 3

section Helpers

private lemma isLatin_isotopy {L : Fin 10 → Fin 10 → Fin 10} (hL : IsLatin L)
    (ρ κ σ : Fin 10 ≃ Fin 10) : IsLatin (fun i j => σ (L (ρ i) (κ j))) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact σ.bijective.comp ((hL.1 (ρ i)).comp κ.bijective)
  · exact σ.bijective.comp ((hL.2 (κ j)).comp ρ.bijective)

private lemma orthogonal_isotopy {A B : Fin 10 → Fin 10 → Fin 10} (hO : Orthogonal A B)
    (ρ κ σA σB : Fin 10 ≃ Fin 10) :
    Orthogonal (fun i j => σA (A (ρ i) (κ j))) (fun i j => σB (B (ρ i) (κ j))) := by
  intro p q hpq
  have hpq' : (A (ρ p.1) (κ p.2), B (ρ p.1) (κ p.2)) =
      (A (ρ q.1) (κ q.2), B (ρ q.1) (κ q.2)) :=
    Prod.ext (σA.injective (congrArg Prod.fst hpq)) (σB.injective (congrArg Prod.snd hpq))
  have hcell : (ρ p.1, κ p.2) = (ρ q.1, κ q.2) := hO hpq'
  exact Prod.ext (ρ.injective (congrArg Prod.fst hcell)) (κ.injective (congrArg Prod.snd hcell))

private lemma relFree_isotopy {A B : Fin 10 → Fin 10 → Fin 10}
    (hRel : ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (A i j) + v (B i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0)
    (ρ κ σA σB : Fin 10 ≃ Fin 10) :
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (σA (A (ρ i) (κ j))) + v (σB (B (ρ i) (κ j))) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0 := by
  intro r c u v hsum k
  have hsum' : ∀ i j, r (ρ.symm i) + c (κ.symm j) + u (σA (A i j)) + v (σB (B i j)) = 0 := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using hsum (ρ.symm i) (κ.symm j)
  have hconst := hRel (fun i => r (ρ.symm i)) (fun j => c (κ.symm j))
    (fun x => u (σA x)) (fun y => v (σB y)) hsum'
  have const_of_equiv {f : Fin 10 → ZMod 2} (e : Fin 10 ≃ Fin 10)
      (hf : ∀ x, f (e x) = f (e 0)) : ∀ x, f x = f 0 := by
    intro x
    calc f x = f (e (e.symm x)) := by rw [e.apply_symm_apply]
      _ = f (e 0) := hf (e.symm x)
      _ = f (e (e.symm 0)) := (hf (e.symm 0)).symm
      _ = f 0 := by rw [e.apply_symm_apply]
  exact ⟨const_of_equiv ρ.symm (fun x => (hconst x).1) k,
    const_of_equiv κ.symm (fun x => (hconst x).2.1) k,
    const_of_equiv σA (fun x => (hconst x).2.2.1) k,
    const_of_equiv σB (fun x => (hconst x).2.2.2) k⟩

private lemma cover_isotopy {A B col : Fin 10 → Fin 10 → Fin 10}
    (hc1 : ∀ t, Function.Injective (col t))
    (hc2 : ∀ i, Function.Injective (fun t => col t i))
    (hc3 : ∀ t, Function.Injective (fun i => A i (col t i)))
    (hc4 : ∀ t, Function.Injective (fun i => B i (col t i)))
    (ρ κ σA σB τ : Fin 10 ≃ Fin 10) :
    let A' := fun i j => σA (A (ρ i) (κ j))
    let B' := fun i j => σB (B (ρ i) (κ j))
    let col' := fun t i => κ.symm (col (τ t) (ρ i))
    (∀ t, Function.Injective (col' t)) ∧
    (∀ i, Function.Injective (fun t => col' t i)) ∧
    (∀ t, Function.Injective (fun i => A' i (col' t i))) ∧
    (∀ t, Function.Injective (fun i => B' i (col' t i))) := by
  refine ⟨fun t => ?_, fun i => ?_, fun t => ?_, fun t => ?_⟩
  · exact κ.symm.injective.comp ((hc1 (τ t)).comp ρ.injective)
  · intro t₁ t₂ h
    exact τ.injective (hc2 (ρ i) (κ.symm.injective h))
  · intro i₁ i₂ h
    simp only [Equiv.apply_symm_apply] at h
    exact ρ.injective (hc3 (τ t) (σA.injective h))
  · intro i₁ i₂ h
    simp only [Equiv.apply_symm_apply] at h
    exact ρ.injective (hc4 (τ t) (σB.injective h))

private lemma ne_diag_of_row0 {A B : Fin 10 → Fin 10 → Fin 10} (hO : Orthogonal A B)
    (hA0 : ∀ j, A 0 j = j) (hB0 : ∀ j, B 0 j = j) :
    ∀ i j, i ≠ 0 → A i j ≠ B i j := by
  intro i j hi hEq
  have hpair : (A i j, B i j) = (A 0 (A i j), B 0 (A i j)) := by
    rw [hA0, hB0, hEq]
  have hcell : (i, j) = (0, A i j) := hO hpair
  exact hi (congrArg Prod.fst hcell)

private lemma cover_ne_diag {A B col : Fin 10 → Fin 10 → Fin 10}
    (hc1 : ∀ t, Function.Injective (col t))
    (hc3 : ∀ t, Function.Injective (fun i => A i (col t i)))
    (hc4 : ∀ t, Function.Injective (fun i => B i (col t i)))
    (hA0 : ∀ j, A 0 j = j) (hB0 : ∀ j, B 0 j = j) (hcol0 : ∀ t, col t 0 = t) :
    ∀ t i, i ≠ 0 → col t i ≠ t ∧ A i (col t i) ≠ t ∧ B i (col t i) ≠ t := by
  intro t i hi
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hi ((hc1 t) (h.trans (hcol0 t).symm))
  · intro h
    have h0 : A 0 (col t 0) = t := by rw [hcol0, hA0]
    exact hi ((hc3 t) (h.trans h0.symm))
  · intro h
    have h0 : B 0 (col t 0) = t := by rw [hcol0, hB0]
    exact hi ((hc4 t) (h.trans h0.symm))

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a001438_R1_H2_R1.H2 := by
  rintro h1 h2 h3 A B hlatA hlatB hO hRel ⟨col, hc1, hc2, hc3, hc4⟩
  let eA0 : Fin 10 ≃ Fin 10 := Equiv.ofBijective (A 0) (hlatA.1 0)
  let eB0 : Fin 10 ≃ Fin 10 := Equiv.ofBijective (B 0) (hlatB.1 0)
  have hcolA1 : Function.Bijective (fun i => eA0.symm (A i 0)) :=
    eA0.symm.bijective.comp (hlatA.2 0)
  let ρ1 : Fin 10 ≃ Fin 10 := (Equiv.ofBijective (fun i => eA0.symm (A i 0)) hcolA1).symm
  have hcol0bij : Function.Bijective (fun t => col t 0) :=
    (Finite.injective_iff_bijective).mp (hc2 0)
  let τ1 : Fin 10 ≃ Fin 10 := (Equiv.ofBijective (fun t => col t 0) hcol0bij).symm
  have hρ10 : ρ1 0 = 0 := by
    apply (Equiv.ofBijective (fun i => eA0.symm (A i 0)) hcolA1).injective
    have h00 : eA0.symm (A (ρ1 0) 0) = 0 :=
      (Equiv.ofBijective (fun i => eA0.symm (A i 0)) hcolA1).apply_symm_apply 0
    change eA0.symm (A (ρ1 0) 0) = eA0.symm (A 0 0)
    rw [h00]
    change (0 : Fin 10) = eA0.symm (eA0 0)
    rw [Equiv.symm_apply_apply]
  let A1 : Fin 10 → Fin 10 → Fin 10 := fun i j => eA0.symm (A (ρ1 i) j)
  let B1 : Fin 10 → Fin 10 → Fin 10 := fun i j => eB0.symm (B (ρ1 i) j)
  let col1 : Fin 10 → Fin 10 → Fin 10 := fun t i => col (τ1 t) (ρ1 i)
  have hlatA1 : IsLatin A1 := isLatin_isotopy hlatA ρ1 (Equiv.refl _) eA0.symm
  have hlatB1 : IsLatin B1 := isLatin_isotopy hlatB ρ1 (Equiv.refl _) eB0.symm
  have hO1 : Orthogonal A1 B1 := orthogonal_isotopy hO ρ1 (Equiv.refl _) eA0.symm eB0.symm
  have hRel1 := relFree_isotopy hRel ρ1 (Equiv.refl _) eA0.symm eB0.symm
  have hcov1 : (∀ t, Function.Injective (col1 t)) ∧
      (∀ i, Function.Injective (fun t => col1 t i)) ∧
      (∀ t, Function.Injective (fun i => A1 i (col1 t i))) ∧
      (∀ t, Function.Injective (fun i => B1 i (col1 t i))) :=
    cover_isotopy hc1 hc2 hc3 hc4 ρ1 (Equiv.refl _) eA0.symm eB0.symm τ1
  have hA1_r0 : ∀ j, A1 0 j = j := fun j => by
    change eA0.symm (A (ρ1 0) j) = j
    rw [hρ10]
    exact eA0.symm_apply_apply j
  have hA1_c0 : ∀ i, A1 i 0 = i := fun i => by
    change eA0.symm (A (ρ1 i) 0) = i
    exact (Equiv.ofBijective (fun i => eA0.symm (A i 0)) hcolA1).apply_symm_apply i
  have hB1_r0 : ∀ j, B1 0 j = j := fun j => by
    change eB0.symm (B (ρ1 0) j) = j
    rw [hρ10]
    exact eB0.symm_apply_apply j
  have hcol1_0 : ∀ t, col1 t 0 = t := fun t => by
    change col (τ1 t) (ρ1 0) = t
    rw [hρ10]
    exact (Equiv.ofBijective (fun t => col t 0) hcol0bij).apply_symm_apply t
  have hdiag1 : ∀ i j, i ≠ 0 → A1 i j ≠ B1 i j := ne_diag_of_row0 hO1 hA1_r0 hB1_r0
  have hB1_10_ne0 : B1 1 0 ≠ 0 := by
    intro h0
    have := (hlatB1.2 0).injective (h0.trans (hB1_r0 0).symm)
    exact absurd this (by decide)
  have hB1_10_ne1 : B1 1 0 ≠ 1 := by
    intro h1eq
    have := hdiag1 1 0 (by decide)
    rw [hA1_c0 1, h1eq] at this
    exact this rfl
  let π2 : Fin 10 ≃ Fin 10 := Equiv.swap (2 : Fin 10) (B1 1 0)
  have hπ20 : π2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hB1_10_ne0.symm
  have hπ21 : π2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hB1_10_ne1.symm
  let A2 : Fin 10 → Fin 10 → Fin 10 := fun i j => π2.symm (A1 (π2 i) (π2 j))
  let B2 : Fin 10 → Fin 10 → Fin 10 := fun i j => π2.symm (B1 (π2 i) (π2 j))
  let col2 : Fin 10 → Fin 10 → Fin 10 := fun t i => π2.symm (col1 (π2 t) (π2 i))
  have hlatA2 : IsLatin A2 := isLatin_isotopy hlatA1 π2 π2 π2.symm
  have hlatB2 : IsLatin B2 := isLatin_isotopy hlatB1 π2 π2 π2.symm
  have hO2 : Orthogonal A2 B2 := orthogonal_isotopy hO1 π2 π2 π2.symm π2.symm
  have hRel2 := relFree_isotopy hRel1 π2 π2 π2.symm π2.symm
  have hcov2 : (∀ t, Function.Injective (col2 t)) ∧
      (∀ i, Function.Injective (fun t => col2 t i)) ∧
      (∀ t, Function.Injective (fun i => A2 i (col2 t i))) ∧
      (∀ t, Function.Injective (fun i => B2 i (col2 t i))) :=
    cover_isotopy hcov1.1 hcov1.2.1 hcov1.2.2.1 hcov1.2.2.2 π2 π2 π2.symm π2.symm π2
  have hA2_r0 : ∀ j, A2 0 j = j := fun j => by
    change π2.symm (A1 (π2 0) (π2 j)) = j
    rw [hπ20, hA1_r0, π2.symm_apply_apply]
  have hA2_c0 : ∀ i, A2 i 0 = i := fun i => by
    change π2.symm (A1 (π2 i) (π2 0)) = i
    rw [hπ20, hA1_c0, π2.symm_apply_apply]
  have hB2_r0 : ∀ j, B2 0 j = j := fun j => by
    change π2.symm (B1 (π2 0) (π2 j)) = j
    rw [hπ20, hB1_r0, π2.symm_apply_apply]
  have hB2_10 : B2 1 0 = 2 := by
    change π2.symm (B1 (π2 1) (π2 0)) = 2
    rw [hπ21, hπ20]
    exact Equiv.swap_apply_right 2 (B1 1 0)
  have hdiag2 : ∀ i j, i ≠ 0 → A2 i j ≠ B2 i j := ne_diag_of_row0 hO2 hA2_r0 hB2_r0
  have hcol2_0 : ∀ t, col2 t 0 = t := fun t => by
    change π2.symm (col1 (π2 t) (π2 0)) = t
    rw [hπ20, hcol1_0, π2.symm_apply_apply]
  have hcd2 := cover_ne_diag hcov2.1 hcov2.2.2.1 hcov2.2.2.2 hA2_r0 hB2_r0 hcol2_0
  by_cases hc1eq : col2 0 1 = 1
  · exact h1 A2 B2 hlatA2 hlatB2 hO2 hRel2 hA2_r0 hA2_c0 hB2_r0 hB2_10 hdiag2
      ⟨col2, hcov2.1, hcov2.2.1, hcov2.2.2.1, hcov2.2.2.2, hcol2_0, hcd2, hc1eq⟩
  by_cases hc2eq : col2 0 1 = 2
  · exact h2 A2 B2 hlatA2 hlatB2 hO2 hRel2 hA2_r0 hA2_c0 hB2_r0 hB2_10 hdiag2
      ⟨col2, hcov2.1, hcov2.2.1, hcov2.2.2.1, hcov2.2.2.2, hcol2_0, hcd2, hc2eq⟩
  have hc0ne : col2 0 1 ≠ 0 := (hcd2 0 1 (by decide)).1
  let π3 : Fin 10 ≃ Fin 10 := Equiv.swap (3 : Fin 10) (col2 0 1)
  have hπ30 : π3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hc0ne.symm
  have hπ31 : π3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hc1eq)
  have hπ32 : π3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hc2eq)
  let A3 : Fin 10 → Fin 10 → Fin 10 := fun i j => π3.symm (A2 (π3 i) (π3 j))
  let B3 : Fin 10 → Fin 10 → Fin 10 := fun i j => π3.symm (B2 (π3 i) (π3 j))
  let col3 : Fin 10 → Fin 10 → Fin 10 := fun t i => π3.symm (col2 (π3 t) (π3 i))
  have hlatA3 : IsLatin A3 := isLatin_isotopy hlatA2 π3 π3 π3.symm
  have hlatB3 : IsLatin B3 := isLatin_isotopy hlatB2 π3 π3 π3.symm
  have hO3 : Orthogonal A3 B3 := orthogonal_isotopy hO2 π3 π3 π3.symm π3.symm
  have hRel3 := relFree_isotopy hRel2 π3 π3 π3.symm π3.symm
  have hcov3 : (∀ t, Function.Injective (col3 t)) ∧
      (∀ i, Function.Injective (fun t => col3 t i)) ∧
      (∀ t, Function.Injective (fun i => A3 i (col3 t i))) ∧
      (∀ t, Function.Injective (fun i => B3 i (col3 t i))) :=
    cover_isotopy hcov2.1 hcov2.2.1 hcov2.2.2.1 hcov2.2.2.2 π3 π3 π3.symm π3.symm π3
  have hA3_r0 : ∀ j, A3 0 j = j := fun j => by
    change π3.symm (A2 (π3 0) (π3 j)) = j
    rw [hπ30, hA2_r0, π3.symm_apply_apply]
  have hA3_c0 : ∀ i, A3 i 0 = i := fun i => by
    change π3.symm (A2 (π3 i) (π3 0)) = i
    rw [hπ30, hA2_c0, π3.symm_apply_apply]
  have hB3_r0 : ∀ j, B3 0 j = j := fun j => by
    change π3.symm (B2 (π3 0) (π3 j)) = j
    rw [hπ30, hB2_r0, π3.symm_apply_apply]
  have hB3_10 : B3 1 0 = 2 := by
    change π3.symm (B2 (π3 1) (π3 0)) = 2
    rw [hπ31, hπ30, hB2_10]
    exact π3.symm_apply_eq.mpr hπ32.symm
  have hdiag3 : ∀ i j, i ≠ 0 → A3 i j ≠ B3 i j := ne_diag_of_row0 hO3 hA3_r0 hB3_r0
  have hcol3_0 : ∀ t, col3 t 0 = t := fun t => by
    change π3.symm (col2 (π3 t) (π3 0)) = t
    rw [hπ30, hcol2_0, π3.symm_apply_apply]
  have hcd3 := cover_ne_diag hcov3.1 hcov3.2.2.1 hcov3.2.2.2 hA3_r0 hB3_r0 hcol3_0
  have hcol3_01 : col3 0 1 = 3 := by
    change π3.symm (col2 (π3 0) (π3 1)) = 3
    rw [hπ30, hπ31]
    exact Equiv.swap_apply_right 3 (col2 0 1)
  exact h3 A3 B3 hlatA3 hlatB3 hO3 hRel3 hA3_r0 hA3_c0 hB3_r0 hB3_10 hdiag3
    ⟨col3, hcov3.1, hcov3.2.1, hcov3.2.2.1, hcov3.2.2.2, hcol3_0, hcd3, hcol3_01⟩

end OMA.R_oeis_a001438_R1_H2_R1_H2_R1
