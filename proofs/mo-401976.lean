import OMAStatements.S_mo_401976

namespace ProjectiveProjectionProof

open OMA.S_mo_401976
open Set

private abbrev Coordinates (k : ℕ) := Fin (k + 1) → ℂ

private def firstCoord (k : ℕ) : Fin (k + 2) := ⟨0, by omega⟩
private def secondCoord (k : ℕ) : Fin (k + 2) := ⟨1, by omega⟩
private def thirdCoord (n : ℕ) : Fin (n + 2 + 1) := ⟨2, by omega⟩

private theorem first_ne_second (k : ℕ) : firstCoord k ≠ secondCoord k := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

private theorem first_ne_third (n : ℕ) : firstCoord (n + 1) ≠ thirdCoord n := by
  intro h
  have hv : (0 : ℕ) = 2 := congrArg Fin.val h
  omega

private theorem second_ne_third (n : ℕ) : secondCoord (n + 1) ≠ thirdCoord n := by
  intro h
  have hv : (1 : ℕ) = 2 := congrArg Fin.val h
  omega

private noncomputable def basisVector {d : ℕ} (i : Fin d) : Fin d → ℂ := Pi.single i 1

private theorem basisVector_ne_zero {d : ℕ} (i : Fin d) : basisVector i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp only [basisVector, Pi.single_eq_same, Pi.zero_apply] at hi
  exact one_ne_zero hi

private noncomputable def coordinateProjection (n m : ℕ) :
    Coordinates (n + 2) →ₗ[ℂ] Coordinates (m + 1) :=
  (LinearMap.single ℂ (fun _ : Fin (m + 2) => ℂ) (firstCoord m)).comp
      (LinearMap.proj (firstCoord (n + 1)) : Coordinates (n + 2) →ₗ[ℂ] ℂ) +
    (LinearMap.single ℂ (fun _ : Fin (m + 2) => ℂ) (secondCoord m)).comp
      (LinearMap.proj (secondCoord (n + 1)) : Coordinates (n + 2) →ₗ[ℂ] ℂ)

private theorem coordinateProjection_apply (n m : ℕ) (v : Coordinates (n + 2)) :
    coordinateProjection n m v =
      Pi.single (firstCoord m) (v (firstCoord (n + 1))) +
        Pi.single (secondCoord m) (v (secondCoord (n + 1))) := by
  simp only [coordinateProjection, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.single_apply, LinearMap.proj_apply]

private theorem coordinateProjection_zero_iff (n m : ℕ) (v : Coordinates (n + 2)) :
    coordinateProjection n m v = 0 ↔
      v (firstCoord (n + 1)) = 0 ∧ v (secondCoord (n + 1)) = 0 := by
  rw [coordinateProjection_apply]
  constructor
  · intro h
    have ha := congrFun h (firstCoord m)
    have hb := congrFun h (secondCoord m)
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (first_ne_second m),
      add_zero, Pi.zero_apply] at ha
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (first_ne_second m).symm,
      zero_add, Pi.zero_apply] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    simp only [ha, hb, Pi.single_zero, add_zero]

private theorem coordinateProjection_first (n m : ℕ) :
    coordinateProjection n m (basisVector (firstCoord (n + 1))) = basisVector (firstCoord m) := by
  simp only [coordinateProjection_apply, basisVector, Pi.single_eq_same,
    Pi.single_eq_of_ne (first_ne_second (n + 1)).symm, Pi.single_zero, add_zero]

private theorem coordinateProjection_second (n m : ℕ) :
    coordinateProjection n m (basisVector (secondCoord (n + 1))) = basisVector (secondCoord m) := by
  simp only [coordinateProjection_apply, basisVector, Pi.single_eq_same,
    Pi.single_eq_of_ne (first_ne_second (n + 1)), Pi.single_zero, zero_add]

private theorem coordinateProjection_third (n m : ℕ) :
    coordinateProjection n m (basisVector (thirdCoord n)) = 0 := by
  simp only [coordinateProjection_apply, basisVector, Pi.single_eq_of_ne (first_ne_third n),
    Pi.single_eq_of_ne (second_ne_third n), Pi.single_zero, add_zero]

private noncomputable def projectionDomain {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m) :
    Set (CP n) :=
  {p | L p.rep ≠ 0}

private noncomputable def project {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m) (q : CP m)
    (p : CP n) : CP m := by
  classical
  exact if h : L p.rep ≠ 0 then Projectivization.mk ℂ (L p.rep) h else q

private theorem projected_rep {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m)
    (v : Coordinates n) (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ L (Projectivization.mk ℂ v hv).rep = a • L v := by
  let p : CP n := Projectivization.mk ℂ v hv
  have hmk : Projectivization.mk ℂ p.rep p.rep_nonzero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep p
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ p.rep v p.rep_nonzero hv).mp hmk
  have ha₀ : a ≠ 0 := by
    intro h
    apply p.rep_nonzero
    rw [← ha, h, zero_smul]
  refine ⟨a, ha₀, ?_⟩
  change L p.rep = a • L v
  rw [← ha, L.map_smul]

private theorem projectionDomain_mk {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m)
    (v : Coordinates n) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ projectionDomain L ↔ L v ≠ 0 := by
  obtain ⟨a, ha, hscale⟩ := projected_rep L v hv
  change L (Projectivization.mk ℂ v hv).rep ≠ 0 ↔ L v ≠ 0
  rw [hscale]
  exact smul_ne_zero_iff_right ha

private theorem project_mk {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m) (q : CP m)
    (v : Coordinates n) (hv : v ≠ 0) (hL : L v ≠ 0) :
    project L q (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (L v) hL := by
  obtain ⟨a, _, hscale⟩ := projected_rep L v hv
  have hrep : L (Projectivization.mk ℂ v hv).rep ≠ 0 :=
    (projectionDomain_mk L v hv).mpr hL
  unfold project
  rw [dif_pos hrep]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hrep hL).mpr ⟨a, hscale.symm⟩

private theorem projection_zariski_open (n m : ℕ) :
    IsZariskiOpen (projectionDomain (coordinateProjection n m)) := by
  let X₀ : MvPolynomial (Fin (n + 2 + 1)) ℂ := MvPolynomial.X (firstCoord (n + 1))
  let X₁ : MvPolynomial (Fin (n + 2 + 1)) ℂ := MvPolynomial.X (secondCoord (n + 1))
  refine ⟨{X₀, X₁}, ?_, ?_⟩
  · intro P hP
    rcases Set.mem_insert_iff.mp hP with h | h
    · rw [h]
      exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · intro v hv
    simp only [projectionDomain_mk, ne_eq, coordinateProjection_zero_iff, not_and_or]
    constructor
    · rintro (h | h)
      · exact ⟨X₀, Set.mem_insert _ _, by simpa only [X₀, MvPolynomial.eval_X] using h⟩
      · exact ⟨X₁, Set.mem_insert_of_mem _ (Set.mem_singleton _),
          by simpa only [X₁, MvPolynomial.eval_X] using h⟩
    · rintro ⟨P, hP, h⟩
      rcases Set.mem_insert_iff.mp hP with h₀ | h₁
      · left
        simpa only [h₀, X₀, MvPolynomial.eval_X] using h
      · right
        have h₁' : P = X₁ := Set.mem_singleton_iff.mp h₁
        simpa only [h₁', X₁, MvPolynomial.eval_X] using h

private noncomputable def coordinatePolynomials (n m : ℕ) (j : Fin (m + 2)) :
    MvPolynomial (Fin (n + 2 + 1)) ℂ :=
  if j = firstCoord m then MvPolynomial.X (firstCoord (n + 1))
  else if j = secondCoord m then MvPolynomial.X (secondCoord (n + 1))
  else 0

private theorem eval_coordinatePolynomials (n m : ℕ) (v : Coordinates (n + 2)) :
    (fun j => MvPolynomial.eval v (coordinatePolynomials n m j)) =
      coordinateProjection n m v := by
  funext j
  rw [coordinateProjection_apply]
  by_cases h₀ : j = firstCoord m
  · rw [coordinatePolynomials, if_pos h₀, MvPolynomial.eval_X, h₀]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (first_ne_second m), add_zero]
  · by_cases h₁ : j = secondCoord m
    · rw [coordinatePolynomials, if_neg h₀, if_pos h₁, MvPolynomial.eval_X, h₁]
      simp only [Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (first_ne_second m).symm, zero_add]
    · simp only [coordinatePolynomials, if_neg h₀, if_neg h₁, map_zero, Pi.add_apply,
        Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁, add_zero]

private theorem projection_regular (n m : ℕ) (q : CP (m + 1)) :
    IsRegularOn (projectionDomain (coordinateProjection n m))
      (project (coordinateProjection n m) q) := by
  intro p hp
  refine ⟨1, coordinatePolynomials n m, ?_, ?_, ?_⟩
  · intro j
    unfold coordinatePolynomials
    split_ifs
    · exact MvPolynomial.isHomogeneous_X ℂ _
    · exact MvPolynomial.isHomogeneous_X ℂ _
    · exact MvPolynomial.isHomogeneous_zero (σ := Fin (n + 2 + 1)) (R := ℂ) 1
  · intro v hv heq
    have hmem : Projectivization.mk ℂ v hv ∈ projectionDomain (coordinateProjection n m) := by
      rw [heq]
      exact hp
    rw [eval_coordinatePolynomials]
    exact (projectionDomain_mk (coordinateProjection n m) v hv).mp hmem
  · intro v hv hmem hF
    have hL := (projectionDomain_mk (coordinateProjection n m) v hv).mp hmem
    refine (project_mk (coordinateProjection n m) q v hv hL).trans ?_
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ hL hF).mpr ⟨1, ?_⟩
    rw [one_smul]
    exact eval_coordinatePolynomials n m v

private theorem projective_singleton_closed {k : ℕ} (w : Coordinates k) (hw : w ≠ 0) :
    IsClosed ({Projectivization.mk ℂ w hw} : Set (CP k)) := by
  let π : {v : Coordinates k // v ≠ 0} → CP k := Projectivization.mk' ℂ
  let W : Submodule ℂ (Coordinates k) := Submodule.span ℂ {w}
  have hpre :
      π ⁻¹' ({Projectivization.mk ℂ w hw} : Set (CP k)) =
        (fun u : {v : Coordinates k // v ≠ 0} => u.1) ⁻¹' (W : Set (Coordinates k)) := by
    apply Set.ext
    intro u
    change Projectivization.mk ℂ u.1 u.2 ∈ ({Projectivization.mk ℂ w hw} : Set (CP k)) ↔
      u.1 ∈ W
    rw [Set.mem_singleton_iff]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ u.2 hw).trans
      (Submodule.mem_span_singleton (R := ℂ) (x := u.1) (y := w)).symm
  refine (isClosed_coinduced (t := inferInstance) (f := π)).mpr ?_
  rw [hpre]
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_singleton ℂ w
  exact W.closed_of_finiteDimensional.preimage continuous_subtype_val

private theorem value_at_base {n m : ℕ} (L : Coordinates n →ₗ[ℂ] Coordinates m) (q : CP m)
    {g : CP n → CP m} (hg : Continuous g)
    (hagree : ∀ p ∈ projectionDomain L, g p = project L q p)
    {v w : Coordinates n} (hv : v ≠ 0) (i : Fin (n + 1)) (hvi : v i = 1) (hwi : w i = 0)
    (hvL : L v = 0) (hwL : L w ≠ 0) :
    g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (L w) hwL := by
  let a : ℂ → Coordinates n := fun t => t • w + v
  have ha (t : ℂ) : a t ≠ 0 := by
    intro ht
    have hi := congrFun ht i
    simp only [a, Pi.add_apply, Pi.smul_apply, hwi, smul_zero, zero_add,
      hvi, Pi.zero_apply] at hi
    exact one_ne_zero hi
  let p : ℂ → CP n := fun t => Projectivization.mk ℂ (a t) (ha t)
  have ha_cont : Continuous a :=
    ((continuous_id' : Continuous (fun t : ℂ => t)).smul
      (continuous_const : Continuous (fun _ : ℂ => w))).add
        (continuous_const : Continuous (fun _ : ℂ => v))
  have hmk_cont : Continuous (Projectivization.mk' ℂ :
      {u : Coordinates n // u ≠ 0} → CP n) :=
    continuous_coinduced_rng
  have hp_cont : Continuous p := hmk_cont.comp (ha_cont.subtype_mk ha)
  let s : Set (CP m) := {Projectivization.mk ℂ (L w) hwL}
  have hclosed : IsClosed ((g ∘ p) ⁻¹' s) :=
    (projective_singleton_closed (L w) hwL).preimage (hg.comp hp_cont)
  have hpunctured : ({(0 : ℂ)}ᶜ : Set ℂ) ⊆ (g ∘ p) ⁻¹' s := by
    intro t ht
    change t ∉ ({(0 : ℂ)} : Set ℂ) at ht
    have ht₀ : t ≠ 0 := Set.notMem_singleton_iff.mp ht
    have hscale : L (a t) = t • L w := by
      simp only [a, L.map_add, L.map_smul, hvL, add_zero]
    have hLa : L (a t) ≠ 0 := by
      rw [hscale]
      exact smul_ne_zero ht₀ hwL
    have hmem : p t ∈ projectionDomain L := (projectionDomain_mk L (a t) (ha t)).mpr hLa
    have hproject : project L q (p t) = Projectivization.mk ℂ (L w) hwL :=
      (project_mk L q (a t) (ha t) hLa).trans
        ((Projectivization.mk_eq_mk_iff' ℂ _ _ hLa hwL).mpr ⟨t, hscale.symm⟩)
    change g (p t) ∈ ({Projectivization.mk ℂ (L w) hwL} : Set (CP m))
    exact Set.mem_singleton_iff.mpr ((hagree (p t) hmem).trans hproject)
  have hzero : p 0 = Projectivization.mk ℂ v hv := by
    change Projectivization.mk ℂ (a 0) (ha 0) = Projectivization.mk ℂ v hv
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ (ha 0) hv).mpr ⟨1, ?_⟩
    simp only [a, zero_smul, zero_add, one_smul]
  have hzero_mem : (0 : ℂ) ∈ (g ∘ p) ⁻¹' s :=
    (hclosed.closure_subset_iff.mpr hpunctured) (dense_compl_singleton (0 : ℂ) 0)
  change g (p 0) ∈ ({Projectivization.mk ℂ (L w) hwL} : Set (CP m)) at hzero_mem
  have heq : g (p 0) = Projectivization.mk ℂ (L w) hwL :=
    Set.mem_singleton_iff.mp hzero_mem
  rw [hzero] at heq
  exact heq

theorem main_proof : ∀ n m : ℕ, ∃ (U : Set (CP (n + 2))) (f : CP (n + 2) → CP (m + 1)),
    IsZariskiOpen U ∧ U.Nonempty ∧ IsRegularOn U f ∧
    ¬ ∃ g : CP (n + 2) → CP (m + 1), Continuous g ∧ ∀ p ∈ U, g p = f p := by
  intro n m
  let L := coordinateProjection n m
  let q : CP (m + 1) :=
    Projectivization.mk ℂ (basisVector (firstCoord m)) (basisVector_ne_zero (firstCoord m))
  have hleft : L (basisVector (firstCoord (n + 1))) ≠ 0 := by
    change coordinateProjection n m (basisVector (firstCoord (n + 1))) ≠ 0
    rw [coordinateProjection_first]
    exact basisVector_ne_zero (firstCoord m)
  refine ⟨projectionDomain L, project L q, projection_zariski_open n m, ?_,
    projection_regular n m q, ?_⟩
  · let v := basisVector (firstCoord (n + 1))
    have hv : v ≠ 0 := basisVector_ne_zero (firstCoord (n + 1))
    exact ⟨Projectivization.mk ℂ v hv, (projectionDomain_mk L v hv).mpr hleft⟩
  · rintro ⟨g, hg, hagree⟩
    have hright : L (basisVector (secondCoord (n + 1))) ≠ 0 := by
      change coordinateProjection n m (basisVector (secondCoord (n + 1))) ≠ 0
      rw [coordinateProjection_second]
      exact basisVector_ne_zero (secondCoord m)
    have hbase : L (basisVector (thirdCoord n)) = 0 := coordinateProjection_third n m
    have hbase_coord : basisVector (thirdCoord n) (thirdCoord n) = 1 := Pi.single_eq_same _ _
    have h₀ := value_at_base L q hg hagree (w := basisVector (firstCoord (n + 1)))
      (basisVector_ne_zero (thirdCoord n)) (thirdCoord n) hbase_coord
      (Pi.single_eq_of_ne (first_ne_third n).symm (1 : ℂ)) hbase hleft
    have h₁ := value_at_base L q hg hagree (w := basisVector (secondCoord (n + 1)))
      (basisVector_ne_zero (thirdCoord n)) (thirdCoord n) hbase_coord
      (Pi.single_eq_of_ne (second_ne_third n).symm (1 : ℂ)) hbase hright
    obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ hleft hright).mp (h₀.symm.trans h₁)
    change a • coordinateProjection n m (basisVector (secondCoord (n + 1))) =
      coordinateProjection n m (basisVector (firstCoord (n + 1))) at ha
    rw [coordinateProjection_second, coordinateProjection_first] at ha
    have hbad := congrFun ha (firstCoord m)
    simp only [basisVector, Pi.smul_apply, Pi.single_eq_of_ne (first_ne_second m),
      Pi.single_eq_same, smul_zero] at hbad
    exact one_ne_zero hbad.symm

end ProjectiveProjectionProof

theorem OMA.solution : type_of% @OMA.S_mo_401976.main := ProjectiveProjectionProof.main_proof
