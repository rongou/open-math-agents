import OMAStatements.S_mo_199624

/-!
# The hard-core law and its Bernoulli determinantal approximation

Proof by @rhys-3. Conditioning moves precisely the mass of subsets containing
an occupied edge. Two endpoint marginals of a three-vertex path distinguish
the hard-core law from every process with a Hermitian inclusion kernel.
-/

namespace OMA.S_mo_199624

variable {V : Type*} [DecidableEq V]

private theorem kernel_psd (p : ℝ) (hp : 0 ≤ p) : (kernel (V := V) p).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun _ => hp)

private theorem kernel_det (p : ℝ) (A : Finset V) :
    ((kernel p).submatrix (fun i : A => (i : V)) (fun i : A => (i : V))).det
      = p ^ A.card := by
  rw [kernel, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  simp

variable [Fintype V]

private theorem inc_pow (p : ℝ) (A : Finset V) :
    inclusion (bernoulli p) A = p ^ A.card := by
  classical
  let absent (i : V) : ℝ := if i ∈ A then 0 else 1 - p
  calc
    inclusion (bernoulli p) A =
        ∑ s : Finset V, (∏ _i ∈ s, p) * ∏ i ∈ Finset.univ \ s, absent i := by
      unfold inclusion
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : A ⊆ s
      · rw [if_pos h, OMA.S_mo_199624.bernoulli, Finset.prod_ite, Finset.filter_mem_eq_inter,
          Finset.filter_notMem_eq_sdiff, Finset.univ_inter]
        congr 1
        exact Finset.prod_congr rfl fun i hi =>
          (if_neg (fun ha => (Finset.mem_sdiff.mp hi).2 (h ha))).symm
      · rw [if_neg h]
        obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, his⟩)
          (show absent i = 0 from if_pos hi), mul_zero]
    _ = ∏ i : V, (p + absent i) := by
      simpa only [Finset.powerset_univ] using
        (Finset.prod_add (fun _ : V => p) absent Finset.univ).symm
    _ = ∏ i : V, (if i ∈ A then p else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ A <;> simp [absent, h]
    _ = p ^ A.card := by
      simp

private theorem bern_sum (p : ℝ) : (∑ s : Finset V, bernoulli p s) = 1 := by
  simpa [inclusion] using inc_pow p (∅ : Finset V)

private theorem bern_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset V) :
    0 ≤ bernoulli p s := by
  unfold OMA.S_mo_199624.bernoulli
  apply Finset.prod_nonneg
  intro i _
  split
  · exact hp
  · exact sub_nonneg.mpr hp1

private theorem goodMass_pos (E : Finset (V × V)) (p : ℝ) (hp1 : p < 1)
    (hnonneg : ∀ s : Finset V, 0 ≤ bernoulli p s) : 0 < goodMass E p := by
  classical
  have hempty : Free E (∅ : Finset V) := by simp [Free]
  have hpos : 0 < bernoulli p (∅ : Finset V) := by
    simpa [bernoulli] using pow_pos (sub_pos.mpr hp1) (Fintype.card V)
  apply hpos.trans_le
  unfold goodMass
  calc
    bernoulli p (∅ : Finset V) =
        (if Free E (∅ : Finset V) then bernoulli p ∅ else 0) := by simp [hempty]
    _ ≤ _ := Finset.single_le_sum
      (f := fun s : Finset V => if Free E s then bernoulli p s else 0)
      (fun s _ => by split <;> simp [hnonneg]) (Finset.mem_univ ∅)

private theorem goodMass_le_one (E : Finset (V × V)) (p : ℝ)
    (hnonneg : ∀ s : Finset V, 0 ≤ bernoulli p s)
    (hsum : (∑ s : Finset V, bernoulli p s) = 1) : goodMass E p ≤ 1 := by
  classical
  rw [← hsum]
  exact Finset.sum_le_sum (fun s _ => by split <;> simp [hnonneg])

private theorem hardCore_nonneg (E : Finset (V × V)) (p : ℝ)
    (hnonneg : ∀ s : Finset V, 0 ≤ bernoulli p s)
    (hpos : 0 < goodMass E p) (s : Finset V) : 0 ≤ hardCore E p s := by
  classical
  unfold hardCore
  split
  · exact div_nonneg (hnonneg s) hpos.le
  · exact le_rfl

private theorem hardCore_sum (E : Finset (V × V)) (p : ℝ)
    (hpos : 0 < goodMass E p) : (∑ s, hardCore E p s) = 1 := by
  classical
  calc
    (∑ s, hardCore E p s) =
        ∑ s : Finset V, (if Free E s then bernoulli p s else 0) / goodMass E p := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : Free E s <;> simp [hardCore, h]
    _ = goodMass E p / goodMass E p := by rw [← Finset.sum_div]; rfl
    _ = 1 := div_self hpos.ne'

private theorem hardCore_tv (E : Finset (V × V)) (p : ℝ)
    (hnonneg : ∀ s : Finset V, 0 ≤ bernoulli p s)
    (hsum : (∑ s : Finset V, bernoulli p s) = 1)
    (hpos : 0 < goodMass E p) (hle : goodMass E p ≤ 1) :
    tv (hardCore E p) (bernoulli p) = 1 - goodMass E p := by
  classical
  have habs (s : Finset V) :
      |hardCore E p s - bernoulli p s| = hardCore E p s + bernoulli p s -
        2 * (if Free E s then bernoulli p s else 0) := by
    by_cases h : Free E s
    · have hle' : bernoulli p s ≤ bernoulli p s / goodMass E p := by
        apply (le_div_iff₀ hpos).2
        simpa using mul_le_mul_of_nonneg_left hle (hnonneg s)
      simp only [hardCore, if_pos h, abs_of_nonneg (sub_nonneg.mpr hle')]
      ring
    · simp [hardCore, h, abs_of_nonneg (hnonneg s)]
  unfold tv
  simp_rw [habs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hardCore_sum E p hpos, hsum]
  change (1 + 1 - 2 * goodMass E p) / 2 = _
  ring

private theorem badMass_le_edges
    (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) (p : ℝ)
    (hnonneg : ∀ s : Finset V, 0 ≤ bernoulli p s)
    (hsum : (∑ s : Finset V, bernoulli p s) = 1)
    (hinc : ∀ A : Finset V, inclusion (bernoulli p) A = p ^ A.card) :
    1 - goodMass E p ≤ E.card * p ^ 2 := by
  classical
  let hit (s : Finset V) (e : V × V) : ℝ :=
    if {e.1, e.2} ⊆ s then bernoulli p s else 0
  have hit_nonneg (s : Finset V) (e : V × V) : 0 ≤ hit s e := by
    dsimp [hit]
    split
    · exact hnonneg s
    · exact le_rfl
  calc
    1 - goodMass E p = ∑ s : Finset V,
        (bernoulli p s - if Free E s then bernoulli p s else 0) := by
      rw [← hsum, goodMass, Finset.sum_sub_distrib]
    _ ≤ ∑ s : Finset V, ∑ e ∈ E, hit s e := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : Free E s
      · simpa [hs] using Finset.sum_nonneg (fun e (_ : e ∈ E) => hit_nonneg s e)
      · obtain ⟨e, he, he₁, he₂⟩ : ∃ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s := by
          simpa [Free] using hs
        have hsub : {e.1, e.2} ⊆ s :=
          Finset.insert_subset he₁ (Finset.singleton_subset_iff.mpr he₂)
        simpa [hs, hit, hsub] using
          (Finset.single_le_sum (fun i (_ : i ∈ E) => hit_nonneg s i) he)
    _ = ∑ e ∈ E, ∑ s : Finset V, hit s e := Finset.sum_comm
    _ = ∑ e ∈ E, p ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      change inclusion (bernoulli p) {e.1, e.2} = p ^ 2
      simp [hinc, hE e he]
    _ = E.card * p ^ 2 := by simp

private abbrev pathEdges : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

private lemma path_samples : (Finset.univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

private lemma path_sum (f : Finset (Fin 3) → ℝ) :
    ∑ s, f s = f ∅ + (f {0} + (f {1} + (f {2} +
      (f {0, 1} + (f {0, 2} + (f {1, 2} + f {0, 1, 2})))))) := by
  rw [path_samples]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]

private lemma path_free (s : Finset (Fin 3)) :
    Free pathEdges s ↔ ¬ (0 ∈ s ∧ 1 ∈ s) ∧ ¬ (1 ∈ s ∧ 2 ∈ s) := by
  simp [Free, pathEdges]

private lemma path_bernoulli (p : ℝ) (s : Finset (Fin 3)) : bernoulli p s =
    (if 0 ∈ s then p else 1 - p) * (if 1 ∈ s then p else 1 - p) *
      (if 2 ∈ s then p else 1 - p) := by
  simp [bernoulli, Fin.prod_univ_succ, mul_assoc]

private abbrev pathDen (p : ℝ) := 1 + p * (1 - p)

private lemma path_mass (p : ℝ) : goodMass pathEdges p = (1 - p) * pathDen p := by
  classical
  norm_num [goodMass, path_sum, path_free, path_bernoulli, pathDen,
    show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide]
  ring

private lemma path_inclusions (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    inclusion (hardCore pathEdges p) {0} = p / pathDen p ∧
    inclusion (hardCore pathEdges p) {2} = p / pathDen p ∧
    inclusion (hardCore pathEdges p) {0, 2} = p ^ 2 / pathDen p := by
  classical
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hD : 0 < pathDen p := by unfold pathDen; positivity
  norm_num [inclusion, hardCore, path_sum, path_free, path_bernoulli, path_mass,
    Finset.insert_subset_iff, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  constructor
  · field_simp [hq.ne', hD.ne']; ring
  constructor
  · field_simp [hq.ne', hD.ne']
    ring
  · field_simp [hq.ne', hD.ne']

private noncomputable def ends : Fin 2 ≃ ↥({0, 2} : Finset (Fin 3)) :=
  Equiv.ofBijective ![⟨0, by decide⟩, ⟨2, by decide⟩] (by decide)

/-- The total variation error of the Bernoulli approximation on the three-vertex path. -/
private theorem path_tv_exact (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    tv (hardCore ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) p) (bernoulli p) =
      p ^ 2 * (2 - p) := by
  have hpos := bern_nonneg (V := Fin 3) p hp.le hp1.le
  have hsum := bern_sum (V := Fin 3) p
  rw [hardCore_tv pathEdges p hpos hsum (goodMass_pos pathEdges p hp1 hpos)
    (goodMass_le_one pathEdges p hpos hsum), path_mass]
  unfold pathDen
  ring

/-- The endpoint indicators of the hard-core law on a three-vertex path are
positively correlated for every nondegenerate Bernoulli parameter. -/
private theorem path_not_determinantal (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ¬ ∃ K : Matrix (Fin 3) (Fin 3) ℂ, K.IsHermitian ∧
      ∀ A : Finset (Fin 3), (inclusion (hardCore {(0, 1), (1, 2)} p) A : ℂ) =
        (K.submatrix (fun i : A => (i : Fin 3)) (fun i : A => (i : Fin 3))).det := by
  classical
  rintro ⟨K, hK, h⟩
  obtain ⟨h₀, h₂, h₀₂⟩ := path_inclusions p hp hp1
  have hsingle (i : Fin 3) :
      (inclusion (hardCore pathEdges p) {i} : ℂ) = K i i := by
    simpa [Matrix.det_unique] using h {i}
  have hdiag₀ := hsingle 0
  have hdiag₂ := hsingle 2
  rw [h₀] at hdiag₀
  rw [h₂] at hdiag₂
  let B := K.submatrix (fun i : ↥({0, 2} : Finset (Fin 3)) => (i : Fin 3))
    (fun i : ↥({0, 2} : Finset (Fin 3)) => (i : Fin 3))
  have hdet : (inclusion (hardCore pathEdges p) {0, 2} : ℂ) = B.det := h {0, 2}
  rw [h₀₂, ← Matrix.det_submatrix_equiv_self ends B, Matrix.det_fin_two] at hdet
  change ((p ^ 2 / pathDen p : ℝ) : ℂ) = K 0 0 * K 2 2 - K 0 2 * K 2 0 at hdet
  have hconj : (starRingEnd ℂ) (K 0 2) = K 2 0 := hK.apply 2 0
  rw [← hdiag₀, ← hdiag₂, ← hconj, Complex.mul_conj, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_inj] at hdet
  have hD : 1 < pathDen p := lt_add_of_pos_right _ (mul_pos hp (sub_pos.mpr hp1))
  have hDpos : 0 < pathDen p := lt_trans zero_lt_one hD
  have hgap : (p / pathDen p) * (p / pathDen p) < p ^ 2 / pathDen p := by
    apply (lt_div_iff₀ hDpos).2
    calc
      _ = p ^ 2 / pathDen p := by field_simp
      _ < p ^ 2 := div_lt_self (sq_pos_of_pos hp) hD
  linarith [Complex.normSq_nonneg (K 0 2)]

end OMA.S_mo_199624

open OMA.S_mo_199624

theorem OMA.solution : type_of% @OMA.S_mo_199624.main := by
  constructor
  · intro V _ _ E hE p hp hp1
    have hnn := bern_nonneg (V := V) p hp hp1.le
    have hsum := bern_sum (V := V) p
    have hpos := goodMass_pos E p hp1 hnn
    have htv := hardCore_tv E p hnn hsum hpos (goodMass_le_one E p hnn hsum)
    exact ⟨hnn, hsum, kernel_psd p hp, fun A => (inc_pow p A).trans (kernel_det p A).symm,
      hardCore_nonneg E p hnn hpos, hardCore_sum E p hpos, htv,
      htv.le.trans (badMass_le_edges E hE p hnn hsum (inc_pow p))⟩
  · intro p hp hp1
    exact ⟨path_tv_exact p hp hp1, path_not_determinantal p hp hp1⟩
