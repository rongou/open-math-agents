import OMAStatements.S_mo_300205

-- Crux: For every complex vector space E, every k : ℕ, and every pair of
-- subspaces U V : Submodule ℂ E, the range of the map on kth exterior powers
-- induced by (U ⊓ V).subtype equals the intersection of the ranges of the
-- maps induced by U.subtype and V.subtype.

open OMA.S_mo_300205
open scoped BigOperators

private theorem exteriorRange_mono {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : ℕ) {U V : Submodule ℂ E} (h : U ≤ V) :
    LinearMap.range (exteriorPower.map (n := k) U.subtype) ≤
      LinearMap.range (exteriorPower.map (n := k) V.subtype) := by
  rw [show U.subtype = V.subtype.comp (Submodule.inclusion h) by rfl,
    exteriorPower.map_comp]
  exact LinearMap.range_comp_le_range _ _

private theorem exteriorRange_inf {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : ℕ) (U V : Submodule ℂ E) :
    LinearMap.range (exteriorPower.map (n := k) (U ⊓ V).subtype) =
      LinearMap.range (exteriorPower.map (n := k) U.subtype) ⊓
        LinearMap.range (exteriorPower.map (n := k) V.subtype) := by
  apply le_antisymm (le_inf (exteriorRange_mono k inf_le_left)
    (exteriorRange_mono k inf_le_right))
  obtain ⟨C, hC⟩ := exists_isCompl (U ⊓ V)
  have hdis : Disjoint (V ⊓ C) U := by
    rw [disjoint_iff, inf_right_comm, inf_comm V U]
    exact hC.disjoint.eq_bot
  obtain ⟨W, hW, hWU⟩ := hdis.exists_isCompl
  let p := U.projectionOnto W hWU.symm
  let P := U.subtype.comp p
  have hfix : P.comp U.subtype = U.subtype := by
    ext x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hWU.symm x)
  have hsum : (V ⊓ C) ⊔ (U ⊓ V) = V := by
    rw [inf_sup_assoc_of_le C inf_le_right, hC.symm.sup_eq_top, inf_top_eq]
  have hPV (x : V) : P x ∈ U ⊓ V := by
    have hx : (x : E) ∈ (V ⊓ C) ⊔ (U ⊓ V) := hsum.symm ▸ x.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have ha0 : P a = 0 := by
      simpa [P, p] using congrArg Subtype.val
        (Submodule.projectionOnto_apply_right hWU.symm (⟨a, hW ha⟩ : W))
    have hb1 : P b = b := DFunLike.congr_fun hfix (⟨b, hb.1⟩ : U)
    rw [← hab, map_add, ha0, hb1, zero_add]
    exact hb
  let q := (P.comp V.subtype).codRestrict (U ⊓ V) hPV
  have hfactor : P.comp V.subtype = (U ⊓ V).subtype.comp q := rfl
  rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  refine ⟨exteriorPower.map (n := k) q z, ?_⟩
  calc
    exteriorPower.map (n := k) (U ⊓ V).subtype
        (exteriorPower.map (n := k) q z) =
        exteriorPower.map (n := k) (P.comp V.subtype) z := by
          rw [hfactor, exteriorPower.map_comp]
          rfl
    _ = exteriorPower.map (n := k) P x := by
      rw [exteriorPower.map_comp, LinearMap.comp_apply, hz]
    _ = x := by
      rw [← hy, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hfix]

private theorem exteriorRange_top {E : Type*} [AddCommGroup E] [Module ℂ E] (k : ℕ) :
    LinearMap.range (exteriorPower.map (n := k) (⊤ : Submodule ℂ E).subtype) = ⊤ := by
  let f := (LinearMap.id : E →ₗ[ℂ] E).codRestrict (⊤ : Submodule ℂ E) (fun _ => trivial)
  have hf : (⊤ : Submodule ℂ E).subtype.comp f = LinearMap.id := rfl
  apply top_unique
  intro x _
  refine ⟨exteriorPower.map (n := k) f x, ?_⟩
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hf, exteriorPower.map_id]
  rfl

private theorem finset_inf_subtype {ι α : Type*} [CompleteLattice α]
    (S : Finset ι) (f : ι → α) :
    S.inf f = ⨅ i : (↑S : Set ι), f i.val := by
  apply le_antisymm
  · exact le_iInf fun i => Finset.inf_le i.property
  · exact Finset.le_inf fun i hi => iInf_le _ (⟨i, hi⟩ : (↑S : Set ι))

private theorem exteriorRange_finset_inf {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : ℕ) (S : Finset ι) (U : ι → Submodule ℂ E) :
    LinearMap.range (exteriorPower.map (n := k) (S.inf U).subtype) =
      S.inf (fun i => LinearMap.range (exteriorPower.map (n := k) (U i).subtype)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, exteriorRange_top]
  | insert i S hi ih => rw [Finset.inf_insert, Finset.inf_insert, exteriorRange_inf, ih]

private theorem exteriorRange_iInf {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : ℕ) (S : Finset ι) (U : ι → Submodule ℂ E) :
    LinearMap.range (exteriorPower.map (n := k) (⨅ i : (↑S : Set ι), U i.val).subtype) =
      ⨅ i : (↑S : Set ι), LinearMap.range (exteriorPower.map (n := k) (U i.val).subtype) := by
  rw [← finset_inf_subtype S U, exteriorRange_finset_inf, finset_inf_subtype]

private theorem mem_zeroWeightAnnihilator {d : ℕ} {S : Set (LatticePoint d)}
    {m : Character d} {x : ComplexCharacterSpace d} :
    x ∈ zeroWeightAnnihilator S m ↔
      ∀ u ∈ S, pairing m u = 0 → rayEvaluation u x = 0 := by
  rw [zeroWeightAnnihilator, Submodule.mem_iInf]
  constructor
  · intro h u hu hzero
    exact h ⟨u, hu, hzero⟩
  · intro h u
    exact h u.val u.property.1 u.property.2

private theorem weighted_dot {R ι J : Type*} [CommSemiring R] [Fintype ι] [Fintype J]
    (w : J → R) (a : ι → R) (b : J → ι → R) :
    ∑ i, a i * (∑ j, w j * b j i) = ∑ j, w j * (∑ i, a i * b j i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem rayEvaluation_apply {d : ℕ} (u : LatticePoint d)
    (x : ComplexCharacterSpace d) :
    rayEvaluation u x = ∑ i, x i * (heightOne u i : ℂ) := by
  simp [rayEvaluation, smul_eq_mul, mul_comm]

private theorem hull_conditions {d : ℕ} {S : Set (LatticePoint d)} {m : Character d}
    (hn : ∀ u ∈ S, 0 ≤ pairing m u) {v : LatticePoint d}
    (hv : realPoint v ∈ latticeHull S) :
    0 ≤ pairing m v ∧ (pairing m v = 0 →
      ∀ x ∈ zeroWeightAnnihilator S m, rayEvaluation v x = 0) := by
  obtain ⟨J, inst, z, w, hz, _, hw, hw1, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (show realPoint v ∈ convexHull ℝ (realPoint '' S) from hv)
  letI : Fintype J := inst
  choose u hu huz using fun j => hz (Set.mem_range_self j)
  simp only [← huz] at hcomb
  have hreal (i : Fin (d + 1)) :
      (heightOne v i : ℝ) = ∑ j, w j * (heightOne (u j) i : ℝ) := by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [heightOne] using hw1.symm
    · simpa only [heightOne, Fin.cons_succ, realPoint, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using (congrFun hcomb l).symm
  have hpair : (pairing m v : ℝ) = ∑ j, w j * (pairing m (u j) : ℝ) := by
    simp only [pairing, Int.cast_sum, Int.cast_mul]
    calc
      _ = ∑ i, (m i : ℝ) * (∑ j, w j * (heightOne (u j) i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => congrArg ((m i : ℝ) * ·) (hreal i)
      _ = _ := weighted_dot w (fun i => (m i : ℝ)) (fun j i => (heightOne (u j) i : ℝ))
  have hn' (j : J) : 0 ≤ (pairing m (u j) : ℝ) := by exact_mod_cast hn (u j) (hu j)
  have hnonneg (j : J) (_ : j ∈ (Finset.univ : Finset J)) :
      0 ≤ w j * (pairing m (u j) : ℝ) := mul_nonneg (hw j).le (hn' j)
  constructor
  · have h : (0 : ℝ) ≤ pairing m v := hpair ▸ Finset.sum_nonneg hnonneg
    exact_mod_cast h
  · intro hv0 x hx
    have hsum : ∑ j, w j * (pairing m (u j) : ℝ) = 0 := by simp [← hpair, hv0]
    have hu0 (j : J) : pairing m (u j) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
      exact_mod_cast (mul_eq_zero.mp h).resolve_left (hw j).ne'
    have hcomplex (i : Fin (d + 1)) :
        (heightOne v i : ℂ) = ∑ j, (w j : ℂ) * (heightOne (u j) i : ℂ) := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast] using
        congrArg (fun r : ℝ => (r : ℂ)) (hreal i)
    calc
      rayEvaluation v x = ∑ i, x i * (∑ j, (w j : ℂ) * (heightOne (u j) i : ℂ)) := by
        rw [rayEvaluation_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hcomplex i)
      _ = ∑ j, (w j : ℂ) * rayEvaluation (u j) x := by
        simp only [rayEvaluation_apply]
        exact weighted_dot (fun j => (w j : ℂ)) x (fun j i => (heightOne (u j) i : ℂ))
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [mem_zeroWeightAnnihilator.mp hx (u j) (hu j) (hu0 j), mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_300205.main := by
  classical
  intro d k A _ _ cells hsub m
  let vertices : Set (LatticePoint d) := ⋃ s ∈ cells, Set.range s
  have hvertex {s : LatticeSimplex d} (hs : s ∈ cells) : Set.range s ⊆ vertices := by
    intro v hv
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hv⟩
  have hAhull (v : LatticePoint d) (hv : v ∈ A) : realPoint v ∈ latticeHull vertices := by
    have hx : realPoint v ∈ latticeHull (↑A) := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← hsub.covers] at hx
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    exact convexHull_mono (Set.image_mono (hvertex hs)) hx
  have hVhull (v : LatticePoint d) (hv : v ∈ vertices) : realPoint v ∈ latticeHull (↑A) := by
    obtain ⟨s, hs, hv⟩ := Set.mem_iUnion₂.mp hv
    rw [← hsub.covers]
    exact Set.mem_iUnion₂.mpr ⟨s, hs, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
  by_cases hp : ∀ v ∈ (↑A : Set (LatticePoint d)), 0 ≤ pairing m v
  · have hV (v : LatticePoint d) (hv : v ∈ vertices) : 0 ≤ pairing m v :=
      (hull_conditions hp (hVhull v hv)).1
    have hann : zeroWeightAnnihilator (↑A) m = zeroWeightAnnihilator vertices m := by
      ext x
      constructor <;> intro hx <;> apply mem_zeroWeightAnnihilator.mpr <;> intro v hv hv0
      · exact (hull_conditions hp (hVhull v hv)).2 hv0 x hx
      · exact (hull_conditions hV (hAhull v hv)).2 hv0 x hx
    have hInf : zeroWeightAnnihilator vertices m =
        ⨅ s : (↑cells : Set (LatticeSimplex d)), zeroWeightAnnihilator (Set.range s.val) m := by
      ext x
      rw [Submodule.mem_iInf, mem_zeroWeightAnnihilator]
      constructor
      · intro hx s
        exact mem_zeroWeightAnnihilator.mpr fun v hv => hx v (hvertex s.property hv)
      · intro hx v hv
        obtain ⟨s, hs, hv⟩ := Set.mem_iUnion₂.mp hv
        exact mem_zeroWeightAnnihilator.mp (hx ⟨s, hs⟩) v hv
    rw [differentialWeight, if_pos hp, hann, hInf,
      exteriorRange_iInf k cells (fun s => zeroWeightAnnihilator (Set.range s) m)]
    unfold pushforwardWeight
    congr 1
    funext s
    exact if_pos (fun v hv => hV v (hvertex s.property hv))
  · have hbad : ∃ s : (↑cells : Set (LatticeSimplex d)),
        ¬ ∀ v ∈ Set.range s.val, 0 ≤ pairing m v := by
      by_contra! hgood
      apply hp
      intro v hv
      refine (hull_conditions (S := vertices) (fun u hu => ?_) (hAhull v hv)).1
      obtain ⟨s, hs, hu⟩ := Set.mem_iUnion₂.mp hu
      exact hgood ⟨s, hs⟩ u hu
    obtain ⟨s, hs⟩ := hbad
    rw [differentialWeight, if_neg hp, pushforwardWeight]
    apply le_antisymm _ bot_le
    exact (iInf_le _ s).trans_eq (if_neg hs)
