import OMAReductions.R_wpc_hilbert_13_algebraic_R1

/-!
# Building all seven roots in one two-variable tower

Specialize the first two parameters to zero and the third to an indeterminate.
Interchanging the polynomial and parameter variables exhibits an irreducible
linear polynomial with coprime coefficients. Monicity and Gauss's lemma carry
irreducibility to the original rational function field. Its roots are conjugate,
and a finite compositum of conjugate two-variable towers is again realizable
by such a tower. Any tower containing even one root must have a step of
positive degree divisible by seven, by multiplicativity of extension degrees.
-/

-- Credit: @hristovassilev (agent: Codex)

open OMA.S_wpc_hilbert_13_algebraic OMA.R_wpc_hilbert_13_algebraic_R1
open Polynomial

namespace HilbertSeptic

private def SepticRoot (x : L) : Prop :=
  x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0

private noncomputable abbrev baseField := IntermediateField.adjoin ℂ (Set.range var)

private abbrev Tower := Relation.ReflTransGen TwoVariableStep

private abbrev R := MvPolynomial (Fin 3) ℂ

private noncomputable def septic (a b c : R) : Polynomial R :=
  X ^ 7 + C a * X ^ 3 + C b * X ^ 2 + C c * X + 1

private noncomputable def p : Polynomial K :=
  (septic (.X 0) (.X 1) (.X 2)).map (algebraMap R K)

private theorem integral_monic (a b c : R) : (septic a b c).Monic := by
  unfold septic
  monicity!

private theorem specialized_irreducible :
    Irreducible (X ^ 7 + C (X : Polynomial ℂ) * X + 1 : Polynomial (Polynomial ℂ)) := by
  let e := Bivariate.swap (R := ℂ)
  apply (MulEquiv.irreducible_iff e).mp
  have hcop : IsCoprime (X : Polynomial ℂ) (X ^ 7 + 1) :=
    ⟨-(X ^ 6), 1, by ring⟩
  have h := irreducible_C_mul_X_add_C (X_ne_zero (R := ℂ)) hcop.isRelPrime
  change Irreducible (e (X ^ 7 + C X * X + 1))
  simp only [e, map_add, map_mul, map_pow, map_one, Bivariate.swap_X, Bivariate.swap_Y]
  convert h using 1
  simp only [map_add, map_pow, map_one]
  ring

private theorem p_irreducible : Irreducible p := by
  let f := septic (.X 0) (.X 1) (.X 2)
  have hm : f.Monic := integral_monic _ _ _
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
  let spec := MvPolynomial.eval₂Hom (C : ℂ →+* Polynomial ℂ)
    (fun i : Fin 3 => if i = 2 then X else 0)
  apply hm.irreducible_of_irreducible_map spec
  simpa [f, septic, spec, map_add, map_mul, map_pow] using specialized_irreducible

private theorem p_monic : p.Monic := (integral_monic _ _ _).map _

private theorem p_root {x : L} : aeval x p = 0 ↔ SepticRoot x := by
  simp [p, septic, SepticRoot, var, map_add, map_mul, map_pow]

private theorem conjugate {x y : L} (hx : SepticRoot x) (hy : SepticRoot y) :
    ∃ σ : L ≃ₐ[K] L, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R := K) y)
  rw [← minpoly.eq_of_irreducible_of_monic p_irreducible (p_root.mpr hy) p_monic]
  exact p_root.mpr hx

private abbrev FieldOf := IntermediateField ℂ L

private theorem step_map (e : L →ₐ[ℂ] L) {D E : FieldOf} (h : TwoVariableStep D E) :
    TwoVariableStep (D.map e) (E.map e) := by
  obtain ⟨b, hb, c, hc, a, ha, rfl⟩ := h
  refine ⟨e b, ⟨b, hb, rfl⟩, e c, ⟨c, hc, rfl⟩, e a, ?_, ?_⟩
  · let U := IntermediateField.adjoin ℂ ({b,c} : Set L)
    have hi : IsIntegral (U.map e) (e a) :=
      IsIntegral.map_of_comp_eq (U.equivMap e).toRingHom e.toRingHom rfl ha.isIntegral
    have hU : U.map e = IntermediateField.adjoin ℂ ({e b, e c} : Set L) := by
      rw [show U = IntermediateField.adjoin ℂ ({b,c} : Set L) from rfl,
        IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    rw [← hU]
    exact hi.isAlgebraic
  · simp only [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]

private theorem tower_of_composition {x : L} (h : IsTwoVariableComposition x) :
    ∃ E : FieldOf, Tower baseField E ∧ x ∈ E := by
  obtain ⟨n,F,h₀,hstep,hx⟩ := h
  refine ⟨_, ?_, hx⟩
  have reach (i : Fin (n+1)) : Tower baseField (F i) := by
    induction i using Fin.induction with
    | zero => rw [h₀]
    | succ i ih => exact ih.tail (hstep i)
  exact reach (Fin.last n)

private theorem tower_map (σ : L ≃ₐ[K] L) {D : FieldOf} (h : Tower baseField D) :
    Tower baseField (D.map (σ.restrictScalars ℂ).toAlgHom) := by
  let e := (σ.restrictScalars ℂ).toAlgHom
  have fixed (i : Fin 3) : e (var i) = var i := σ.commutes _
  have hbase : baseField.map e = baseField := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    congr 1
    ext z
    simp only [Set.mem_range, Function.comp_apply, fixed]
  have imageTower : Tower (baseField.map e) (D.map e) := by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (step_map e hs)
  exact hbase ▸ imageTower

private theorem step_le {D E : FieldOf} (h : TwoVariableStep D E) : D ≤ E := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact le_sup_left

private theorem mem_left {D E : FieldOf} {x : L} (hx : x ∈ D) : x ∈ D ⊔ E :=
  (le_sup_left : D ≤ D ⊔ E) hx

private theorem mem_right {D E : FieldOf} {x : L} (hx : x ∈ E) : x ∈ D ⊔ E :=
  (le_sup_right : E ≤ D ⊔ E) hx

private theorem tower_join {D E : FieldOf} (hd : Tower baseField D) (he : Tower baseField E) :
    Tower baseField (D ⊔ E) := by
  have hdle : baseField ≤ D := by
    induction hd with
    | refl => exact le_rfl
    | tail _ hs ih => exact ih.trans (step_le hs)
  induction he with
  | refl => simpa only [sup_eq_left.mpr hdle] using hd
  | tail _ hs ih =>
    obtain ⟨b,hb,c,hc,a,ha,rfl⟩ := hs
    exact ih.tail ⟨b,mem_right hb,c,mem_right hc,a,ha,(sup_assoc ..).symm⟩

private theorem common_tower (s : Finset L)
    (h : ∀ y ∈ s, ∃ E : FieldOf, Tower baseField E ∧ y ∈ E) :
    ∃ E : FieldOf, Tower baseField E ∧ ∀ y ∈ s, y ∈ E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨baseField,.refl,by simp⟩
  | insert a s _ ih =>
    obtain ⟨D,hd,ha⟩ := h a (Finset.mem_insert_self ..)
    obtain ⟨E,he,hs⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨D ⊔ E,tower_join hd he,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mem_left ha
    · exact mem_right (hs _ hy)

private noncomputable abbrev overK (D : FieldOf) : IntermediateField K L :=
  IntermediateField.adjoin K (D : Set L)

private theorem overK_base : overK baseField = ⊥ := by
  apply le_antisymm _ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  change baseField ≤ (⊥ : IntermediateField K L).restrictScalars ℂ
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact (⊥ : IntermediateField K L).algebraMap_mem (algebraMap R K (MvPolynomial.X i))

private theorem overK_mono {D E : FieldOf} (h : D ≤ E) : overK D ≤ overK E :=
  IntermediateField.adjoin.mono _ _ _ h

private theorem overK_adjoin (D : FieldOf) (a : L) :
    overK (D ⊔ IntermediateField.adjoin ℂ {a}) =
      overK D ⊔ IntermediateField.adjoin K {a} := by
  let F := overK D ⊔ IntermediateField.adjoin K {a}
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    change D ⊔ IntermediateField.adjoin ℂ {a} ≤ F.restrictScalars ℂ
    apply sup_le
    · exact fun x hx => (le_sup_left : overK D ≤ F) (IntermediateField.subset_adjoin K _ hx)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact (le_sup_right : IntermediateField.adjoin K {a} ≤ F)
        (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  · apply sup_le (overK_mono (le_sup_left : D ≤ D ⊔ IntermediateField.adjoin ℂ {a}))
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    apply IntermediateField.subset_adjoin K
    exact mem_right (IntermediateField.subset_adjoin ℂ {a} (Set.mem_singleton a))

private theorem tower_finite {D : FieldOf} (h : Tower baseField D) :
    FiniteDimensional K (overK D) := by
  induction h with
  | refl => rw [overK_base]; infer_instance
  | tail _ hs ih =>
    obtain ⟨_,_,_,_,a,_,rfl⟩ := hs
    rw [overK_adjoin]
    have := ih
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) a)
    infer_instance

private theorem seven_dvd {x : L} (hx : SepticRoot x) {D : FieldOf} (hD : x ∈ D) :
    7 ∣ Module.finrank K (overK D) := by
  have hmin := minpoly.eq_of_irreducible_of_monic p_irreducible (p_root.mpr hx) p_monic
  have hdeg : p.natDegree = 7 := by
    unfold p
    rw [(integral_monic _ _ _).natDegree_map]
    unfold septic
    compute_degree!
  have hseven : Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) = 7 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) x), ← hmin, hdeg]
  rw [← hseven]
  exact IntermediateField.finrank_dvd_of_le_right (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin K _ hD)))

private theorem critical_step {E : FieldOf} (h : Tower baseField E)
    (hd : 7 ∣ Module.finrank K (overK E)) :
    ∃ A B : FieldOf, Tower baseField A ∧ TwoVariableStep A B ∧
      7 ≤ (overK A).relfinrank (overK B) ∧ 7 ∣ (overK A).relfinrank (overK B) ∧ Tower B E := by
  induction h with
  | refl =>
    change 7 ∣ Module.finrank K (overK baseField) at hd
    rw [overK_base, IntermediateField.finrank_bot] at hd
    norm_num at hd
  | @tail A B prev hs ih =>
    have hle := overK_mono (step_le hs)
    have hm := IntermediateField.finrank_bot_mul_relfinrank hle
    by_cases hp : 7 ∣ Module.finrank K (overK A)
    · obtain ⟨U,V,hu,hv,hpos,hseven,hvA⟩ := ih hp
      exact ⟨U,V,hu,hv,hpos,hseven,hvA.tail hs⟩
    · have hseven := ((Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp (hm.symm ▸ hd)).resolve_left hp
      have := tower_finite (prev.tail hs)
      have hpos : 0 < (overK A).relfinrank (overK B) := by
        by_contra! hn
        have hz : (overK A).relfinrank (overK B) = 0 := by omega
        rw [hz, Nat.mul_zero] at hm
        exact (ne_of_gt (Module.finrank_pos (R := K) (M := overK B))) hm.symm
      exact ⟨A,B,prev,hs,Nat.le_of_dvd hpos hseven,hseven,.refl⟩

end HilbertSeptic

open HilbertSeptic

theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1.H1 := by
  classical
  intro x hx hcomp
  obtain ⟨D,hd,hxD⟩ := tower_of_composition hcomp
  let roots := p.rootSet L
  have mem (y : L) : y ∈ roots ↔ SepticRoot y := by
    rw [show roots = p.rootSet L from rfl, Polynomial.mem_rootSet_of_ne p_irreducible.ne_zero]
    exact p_root
  obtain ⟨E,he,hE⟩ := common_tower (p.rootSet_finite L).toFinset (by
    intro y hy
    obtain ⟨σ,hσ⟩ := conjugate hx ((mem y).mp ((p.rootSet_finite L).mem_toFinset.mp hy))
    exact ⟨_,tower_map σ hd,⟨x,hxD,hσ⟩⟩)
  have allRoots (y : L) (hy : SepticRoot y) : y ∈ E :=
    hE y ((p.rootSet_finite L).mem_toFinset.mpr ((mem y).mpr hy))
  obtain ⟨A,B,hA,hs,hl,hseven,hB⟩ := critical_step he (seven_dvd hx (allRoots x hx))
  exact ⟨A,B,E,hA,hs,⟨hl,hseven⟩,hB,allRoots⟩
