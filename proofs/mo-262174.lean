import OMAStatements.S_mo_262174

namespace OMA.S_mo_262174

open Polynomial Filter Topology

private theorem q0 (p : ℚ[X]) : Nat.card p.Gal ≤ p.natDegree.factorial := by
  let hs : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  calc
    Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet p.SplittingField)) :=
      Nat.card_le_card_of_injective (Gal.galActionHom p p.SplittingField)
        (Gal.galActionHom_injective p p.SplittingField)
    _ ≤ p.natDegree.factorial := by
      rw [Nat.card_perm, Nat.card_coe_set_eq]
      exact Nat.factorial_le (ncard_rootSet_le p p.SplittingField)

private theorem q1 (p : ℚ[X]) (h : p.coeff 0 = 0) :
    Nat.card p.Gal ≤ (p.natDegree - 1).factorial := by
  have he : X * p.divX = p := by simpa [h] using X_mul_divX_add p
  calc
    Nat.card p.Gal = Nat.card ((X : ℚ[X]) * p.divX).Gal := by rw [he]
    _ ≤ Nat.card ((X : ℚ[X]).Gal × p.divX.Gal) :=
      Nat.card_le_card_of_injective (Gal.restrictProd X p.divX)
        (Gal.restrictProd_injective X p.divX)
    _ ≤ (p.natDegree - 1).factorial := by
      rw [Nat.card_prod, Nat.card_unique (α := (X : ℚ[X]).Gal), one_mul,
        ← natDegree_divX_eq_natDegree_tsub_one]
      exact q0 p.divX

private theorem q2 {m N : ℕ} (hm : 2 ≤ m)
    (f : favorable m N) : f.val.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨hmonic, hdeg, _, ⟨e⟩⟩ := f.property
  let p := f.val.map (Int.castRingHom ℚ)
  have hp : p.natDegree = m := (hmonic.natDegree_map _).trans hdeg
  have hpc : p.coeff 0 = 0 := by simp [p, h0]
  have hgal := q1 p hpc
  have hcard : Nat.card p.Gal = m.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  rw [hp, hcard] at hgal
  exact (not_le_of_gt (Nat.factorial_lt_of_lt (by omega) (by omega))) hgal

private theorem q3 (m N : ℕ) (hm : 2 ≤ m) :
    Nat.card (favorable m N) ≤ 2 * N * (2 * N + 1) ^ (m - 1) := by
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := I.erase 0
  have hI (f : favorable m N) (i : ℕ) : f.val.coeff i ∈ I :=
    Finset.mem_Icc.mpr (abs_le.mp (f.property.2.2.1 i))
  let coeffs : favorable m N → J × (Fin (m - 1) → I) := fun f =>
    (⟨f.val.coeff 0, Finset.mem_erase.mpr ⟨q2 hm f, hI f 0⟩⟩,
      fun j => ⟨f.val.coeff (j.val + 1), hI f _⟩)
  have hinj : Function.Injective coeffs := by
    intro f g h
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    by_cases hzero : i = 0
    · subst i
      exact congrArg (fun v : J × (Fin (m - 1) → I) => v.1.val) h
    by_cases hi : i < m
    · let j : Fin (m - 1) := ⟨i - 1, by omega⟩
      have hcoeff := congrArg (fun v : J × (Fin (m - 1) → I) => (v.2 j).val) h
      change f.val.coeff (j.val + 1) = g.val.coeff (j.val + 1) at hcoeff
      have hj : j.val + 1 = i := by dsimp [j]; omega
      simpa only [hj] using hcoeff
    by_cases he : i = m
    · have hf : f.val.coeff i = 1 := by
        rw [he.trans f.property.2.1.symm, coeff_natDegree]
        exact f.property.1
      have hg : g.val.coeff i = 1 := by
        rw [he.trans g.property.2.1.symm, coeff_natDegree]
        exact g.property.1
      exact hf.trans hg.symm
    · have hgt : m < i := by omega
      have hf : f.val.natDegree < i := f.property.2.1.symm ▸ hgt
      have hg : g.val.natDegree < i := g.property.2.1.symm ▸ hgt
      rw [coeff_eq_zero_of_natDegree_lt hf, coeff_eq_zero_of_natDegree_lt hg]
  have hcardI : I.card = 2 * N + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hz : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcardJ : J.card = 2 * N := by
    rw [Finset.card_erase_of_mem hz, hcardI]
    omega
  calc
    Nat.card (favorable m N) ≤ Nat.card (J × (Fin (m - 1) → I)) :=
      Nat.card_le_card_of_injective coeffs hinj
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, hcardI, hcardJ]

private theorem q4 {m N : ℕ} (hm : 2 ≤ m) :
    (Nat.card (favorable m N) : ℝ) / (2 * (N : ℝ) + 1) ^ m ≤
      (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
  have hbase : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hcast : (Nat.card (favorable m N) : ℝ) ≤
      (2 * (N : ℝ)) * (2 * (N : ℝ) + 1) ^ (m - 1) := by
    exact_mod_cast q3 m N hm
  apply (div_le_div_iff₀ (pow_pos hbase _) hbase).mpr
  calc
    _ ≤ ((2 * (N : ℝ)) * (2 * (N : ℝ) + 1) ^ (m - 1)) * (2 * (N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hcast hbase.le
    _ = _ := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]

end OMA.S_mo_262174

open OMA.S_mo_262174 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_262174.main := by
  intro N _
  refine ⟨fun m hm => q3 m N hm, ?_⟩
  intro h
  have he := Filter.eventually_atTop.mpr ⟨2, fun _ hm => q4 (N := N) hm⟩
  have hle := le_of_tendsto h he
  have hbase : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hlt : (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) < 1 := by
    apply (div_lt_one hbase).mpr
    linarith
  exact (not_le_of_gt hlt) hle
