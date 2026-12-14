import OMAStatements.S_mo_358601

/-
Crux.
∀ {G : Type u} [Group G] (s : G →* G) (hs : Function.Injective s),
  (∀ S : Finset G, ∃ c : G, ∀ a ∈ S, s a = c * a * c⁻¹) →
  ∀ (K : Set (CubeBase G)), IsCompact K →
    ContinuousMap.Homotopic ((baseMap s hs).comp (inclusionMap K)) (inclusionMap K).

The points of CubeBase G are orbits of finite weighted configurations
under simultaneous left multiplication of the labels. Compactness restricts
K to finitely many characteristic cubes, whose representatives supply the
rows and labels. Right multiplication realizes the conjugation on their
orbits. Interpolating through a copy in unused rows gives the homotopy.
-/

namespace OMA.Mo358601

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Opposite
open scoped Simplicial DirectSum

universe u

private abbrev coefficients.{v} : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)

private noncomputable abbrev chains.{v} : TopCat.{v} ⥤ ChainComplex (ModuleCat.{v} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{v} ℤ)).obj coefficients

private def inclusionMap {X : Type u} [TopologicalSpace X] (K : Set X) : C(K, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def chainsInclusion {X : Type u} [TopologicalSpace X] (K : Set X) :=
  chains.map (TopCat.ofHom (inclusionMap K))

private lemma chain_from_compact {X : Type u} [TopologicalSpace X] (n : ℕ)
    (c : ((chains.obj (TopCat.of X)).X n : Type u)) :
    ∃ K : Set X, IsCompact K ∧ ∀ L : Set X, K ⊆ L →
      ∃ b : ((chains.obj (TopCat.of L)).X n : Type u), (chainsInclusion L).f n b = c := by
  classical
  let S := TopCat.toSSet.obj (TopCat.of X)
  let R := coefficients.{u}
  let M : S _⦋n⦌ → ModuleCat.{u} ℤ := fun _ => R
  let e : (chains.obj (TopCat.of X)).X n ≅ ModuleCat.of ℤ (⨁ i, M i) :=
    ModuleCat.coprodIsoDirectSum M
  have he : e.inv (e.hom c) = c := by
    exact ConcreteCategory.congr_hom e.hom_inv_id c
  rw [← he]
  generalize e.hom c = z
  induction z using DirectSum.induction_on with
  | zero =>
    refine ⟨∅, isCompact_empty, fun L _ => ⟨0, by simp⟩⟩
  | of a r =>
    let s := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) a
    refine ⟨Set.range s, isCompact_range s.continuous, fun L hL => ?_⟩
    let t : C(stdSimplex ℝ (Fin (n + 1)), L) :=
      ⟨fun x => ⟨s x, hL ⟨x, rfl⟩⟩, s.continuous.subtype_mk _⟩
    let T := TopCat.toSSet.obj (TopCat.of L)
    let a' := ((TopCat.of L).toSSetObjEquiv (op ⦋n⦌)).symm t
    have ha : (TopCat.toSSet.map (TopCat.ofHom (inclusionMap L))).app _ a' = a := by
      apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
      have : (TopCat.of L).toSSetObjEquiv (op ⦋n⦌) a' = t :=
        Equiv.apply_symm_apply _ _
      ext x
      change ((TopCat.of L).toSSetObjEquiv (op ⦋n⦌) a' x).val = s x
      rw [this]
      rfl
    refine ⟨(T.ιChainComplex (R := R) a') r, ?_⟩
    have hmap := ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f T S (TopCat.toSSet.map (TopCat.ofHom (inclusionMap L))) R a') r
    rw [ha] at hmap
    have hsum := ConcreteCategory.congr_hom (ModuleCat.lof_coprodIsoDirectSum_inv M a) r
    refine hmap.trans ?_
    change (Sigma.ι M a) r = e.inv (DirectSum.of (fun i => (M i : Type u)) a r)
    change e.inv (DirectSum.lof ℤ _ _ a r) = (Sigma.ι M a) r at hsum
    rw [DirectSum.lof_eq_of] at hsum
    exact hsum.symm
  | add x y hx hy =>
    obtain ⟨K, hK, hx⟩ := hx
    obtain ⟨K', hK', hy⟩ := hy
    refine ⟨K ∪ K', hK.union hK', fun L hL => ?_⟩
    obtain ⟨a, ha⟩ := hx L (Set.subset_union_left.trans hL)
    obtain ⟨b, hb⟩ := hy L (Set.subset_union_right.trans hL)
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

private lemma homology_from_compact {X : Type u} [TopologicalSpace X] (n : ℕ)
    (a : ((chains.obj (TopCat.of X)).homology n : Type u)) :
    ∃ K : Set X, IsCompact K ∧
      ∃ b : ((chains.obj (TopCat.of K)).homology n : Type u),
        HomologicalComplex.homologyMap (chainsInclusion K) n b = a := by
  let C := chains.obj (TopCat.of X)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  obtain ⟨K, hK, h⟩ := chain_from_compact n (C.iCycles n z)
  obtain ⟨y, hy⟩ := h K le_rfl
  let D := chains.obj (TopCat.of K)
  let F := chainsInclusion K
  haveI : Mono (TopCat.ofHom (inclusionMap K)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  haveI : Mono F := Functor.map_mono _ _
  let m := (ComplexShape.down ℕ).next n
  have hdy : D.d n m y = 0 := by
    apply (ModuleCat.mono_iff_injective (F.f m)).mp inferInstance
    have hcomm := ConcreteCategory.congr_hom (F.comm n m) y
    change F.f m (D.d n m y) = F.f m 0
    rw [map_zero]
    change F.f m (D.d n m y) = 0
    exact hcomm.symm.trans (by
      change C.d n m (F.f n y) = 0
      rw [show F.f n y = C.iCycles n z from hy]
      exact ConcreteCategory.congr_hom (C.iCycles_d n m) z)
  let z' := D.cyclesMk y m rfl hdy
  have hz' : D.iCycles n z' = y := D.i_cyclesMk y m rfl hdy
  refine ⟨K, hK, D.homologyπ n z', ?_⟩
  have hzz : HomologicalComplex.cyclesMap F n z' = z := by
    apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    have hh := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F n) z'
    exact hh.trans (by change F.f n (D.iCycles n z') = C.iCycles n z; rw [hz', hy])
  have hh := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F n) z'
  exact hh.trans (by change C.homologyπ n (HomologicalComplex.cyclesMap F n z') = a; rw [hzz, hz])

set_option maxHeartbeats 900000 in
private lemma homologyEquivalence_of_compact_homotopies {X : Type u} [TopologicalSpace X]
    (f : C(X, X)) (hf : ∀ K : Set X, IsCompact K →
      ContinuousMap.Homotopic (f.comp (inclusionMap K)) (inclusionMap K)) :
    OMA.S_mo_358601.IntegralHomologyEquivalence f := by
  intro n
  let H := (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj coefficients
  change IsIso (H.map (TopCat.ofHom f))
  have heq : H.map (TopCat.ofHom f) = 𝟙 (H.obj (TopCat.of X)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨K, hK, b, hb⟩ := homology_from_compact n a
    obtain ⟨h⟩ := hf K hK
    let j := TopCat.ofHom (inclusionMap K)
    have hh : H.map (j ≫ TopCat.ofHom f) = H.map j :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := j ≫ TopCat.ofHom f) (g := j) h coefficients n
    change H.map j b = a at hb
    rw [← hb]
    exact (ConcreteCategory.congr_hom ((H.map_comp j (TopCat.ofHom f)).symm.trans hh) b)
  rw [heq]
  infer_instance

private lemma freeLoop_compact_homotopies {X : Type u} [TopologicalSpace X] (f : C(X, X))
    (hf : ∀ K : Set X, IsCompact K →
      ContinuousMap.Homotopic (f.comp (inclusionMap K)) (inclusionMap K)) (L : Set C(Circle, X))
    (hL : IsCompact L) :
    ContinuousMap.Homotopic ((OMA.S_mo_358601.freeLoopMap f).comp (inclusionMap L))
      (inclusionMap L) := by
  haveI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let ev : L × Circle → X := fun p => p.1.val p.2
  have hev : Continuous ev :=
    continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
  let K := Set.range ev
  obtain ⟨h⟩ := hf K (isCompact_range hev)
  let evK : C(L × Circle, K) :=
    ⟨fun p => ⟨ev p, ⟨p, rfl⟩⟩, hev.subtype_mk _⟩
  let H : C((unitInterval × L) × Circle, X) :=
    h.toContinuousMap.comp ⟨fun p => (p.1.1, evK (p.1.2, p.2)), by fun_prop⟩
  refine ⟨⟨H.curry, ?_, ?_⟩⟩
  · intro x
    ext s
    exact h.apply_zero (evK (x, s))
  · intro x
    ext s
    exact h.apply_one (evK (x, s))

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology
open scoped unitInterval Topology.Homotopy

private lemma not_weak_of_covering
    {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
    {p : E → X} (cov : IsQuotientCoveringMap p G) (s : G →* G)
    {e : E} {F : C(E, E)} {f : C(X, X)}
    (hF : F e = e) (hp : ∀ x, p (F x) = f (p x))
    (heq : ∀ a x, F (a • x) = s a • F x)
    {g : G} (hg : g ∉ range s) (z : Path e (g • e)) :
    ¬ OMA.S_mo_358601.IsWeakHomotopyEquivalence f := by
  intro h
  have hf : f (p e) = p e := (hp e).symm.trans (congrArg p hF)
  let q : C(E, X) := ⟨p, cov.continuous⟩
  let z' : Path (f (p e)) (f (p e)) :=
    (z.map q.continuous).cast hf ((cov.map_smul g).trans hf.symm).symm
  let zl := (genLoopEquivOfUnique (Fin 1)).symm z'
  obtain ⟨b, hb⟩ := (h.2 (p e) 0).2 (Quotient.mk _ zl)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep b
  let a' := genLoopEquivOfUnique (Fin 1) a
  have hab : (f.comp a'.toContinuousMap).HomotopicRel z'.toContinuousMap {0, 1} := by
    have h' := Quotient.exact hb
    obtain ⟨H⟩ := h'
    refine ⟨⟨⟨fun t => H (t.1, fun _ => t.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩
    · intro t
      exact H.apply_zero _
    · intro t
      exact (H.apply_one _).trans (congrFun (congrArg DFunLike.coe
        ((genLoopEquivOfUnique (Fin 1)).apply_symm_apply z')) t)
    · intro t j hj
      exact H.prop' _ _ ⟨default, hj⟩
  let c := cov.isCoveringMap
  let A := c.liftPath a'.toContinuousMap e a'.source
  have hAl : p ∘ A = a'.toContinuousMap := c.liftPath_lifts ..
  have hA0 : A 0 = e := c.liftPath_zero ..
  have hA1 : p (A 1) = p e := (congrFun hAl 1).trans a'.target
  obtain ⟨d, hd⟩ := cov.apply_eq_iff_mem_orbit.mp hA1
  have hfa : (f.comp a'.toContinuousMap) 0 = p e :=
    (congrArg f a'.source).trans hf
  have hFA : F.comp A = c.liftPath (f.comp a'.toContinuousMap) e hfa := by
    apply (c.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => ?_, ?_⟩
    · exact (hp (A t)).trans (congrArg f (congrFun hAl t))
    · change F (A 0) = e
      rw [hA0, hF]
  have hz : z.toContinuousMap = c.liftPath z'.toContinuousMap e (z'.source.trans hf) := by
    apply (c.eq_liftPath_iff' _).mpr
    exact ⟨rfl, z.source⟩
  have ht := c.liftPath_apply_one_eq_of_homotopicRel hab e
    hfa (z'.source.trans hf)
  rw [← hFA, ← hz] at ht
  change F (A 1) = z 1 at ht
  rw [← hd, heq, hF, z.target] at ht
  letI := cov.isCancelSMul
  exact hg ⟨d, IsCancelSMul.right_cancel _ _ _ ht⟩

end OMA.Mo358601

namespace OMA.Mo358601

private def finitaryPerm : Subgroup (Equiv.Perm ℕ) where
  carrier := {p | ∃ N : ℕ, ∀ k ≥ N, p k = k}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun k hk => by
      change p (q k) = k
      rw [hM k (le_trans (le_max_right _ _) hk), hN k (le_trans (le_max_left _ _) hk)]⟩
  inv_mem' := by
    rintro p ⟨N, hN⟩
    exact ⟨N, fun k hk => p.injective (by simpa using (hN k hk).symm)⟩

private def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

private noncomputable def permShift : Equiv.Perm ℕ →* Equiv.Perm ℕ :=
  Equiv.Perm.viaEmbeddingHom succEmbedding

private lemma permShift_zero (p : Equiv.Perm ℕ) : permShift p 0 = 0 :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by
    rintro ⟨k, hk⟩
    exact Nat.succ_ne_zero k hk)

private lemma permShift_succ (p : Equiv.Perm ℕ) (k : ℕ) :
    permShift p (k + 1) = p k + 1 :=
  Equiv.Perm.viaEmbedding_apply _ _ k

private noncomputable def finitaryShift : finitaryPerm →* finitaryPerm :=
  (permShift.comp finitaryPerm.subtype).codRestrict finitaryPerm (by
    rintro ⟨p, N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      change permShift p (k + 1) = k + 1
      rw [permShift_succ, hN k (by omega)])

private lemma finitaryShift_not_surjective : ¬ Function.Surjective finitaryShift := by
  intro h
  obtain ⟨p, hp⟩ := h ⟨Equiv.swap 0 1, 2, fun k hk =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  have hh := congrArg (fun q : finitaryPerm => (q : Equiv.Perm ℕ) 0) hp
  change permShift p.val 0 = Equiv.swap 0 1 0 at hh
  rw [permShift_zero, Equiv.swap_apply_left] at hh
  omega

private def permCycle (N : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < N then k + 1 else if k = N then 0 else k
  invFun k := if k = 0 then N else if k ≤ N then k - 1 else k
  left_inv := by
    intro k
    dsimp only
    by_cases hk : k < N
    · simp [hk, Nat.succ_le_of_lt hk]
    by_cases he : k = N
    · subst k
      simp
    · simp [hk, he, show k ≠ 0 by omega, show ¬ k ≤ N by omega]
  right_inv := by
    intro k
    dsimp only
    split_ifs <;> omega

private def finitaryCycle (N : ℕ) : finitaryPerm :=
  ⟨permCycle N, N + 1, fun k hk => by
    change (if k < N then k + 1 else if k = N then 0 else k) = k
    split_ifs <;> omega⟩

private lemma finitaryShift_eq_conj_of_bound (N : ℕ) (p : finitaryPerm)
    (hp : ∀ k ≥ N, p.val k = k) :
    finitaryShift p = finitaryCycle N * p * (finitaryCycle N)⁻¹ := by
  have heq : finitaryShift p * finitaryCycle N = finitaryCycle N * p := by
    apply Subtype.ext
    ext k
    change permShift p.val (permCycle N k) = permCycle N (p.val k)
    by_cases hk : k < N
    · have hk' : p.val k < N := by
        by_contra! h
        have he : p.val (p.val k) = p.val k := hp _ h
        exact (not_le_of_gt hk) (p.val.injective he ▸ h)
      change permShift p.val (if k < N then k + 1 else if k = N then 0 else k) =
        (if p.val k < N then p.val k + 1 else if p.val k = N then 0 else p.val k)
      simp [hk, hk', permShift_succ]
    · rw [hp _ (by omega)]
      by_cases h : k = N
      · subst k
        have hc : permCycle N N = 0 := by simp [permCycle]
        rw [hc, permShift_zero]
      · have hc : permCycle N k = k := by simp [permCycle, hk, h]
        rw [hc]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [permShift_succ, hp _ (by omega)]
  calc
    finitaryShift p = (finitaryShift p * finitaryCycle N) * (finitaryCycle N)⁻¹ := by simp
    _ = _ := by rw [heq]

private lemma finitaryShift_locally_inner (S : Finset finitaryPerm) :
    ∃ c : finitaryPerm, ∀ p ∈ S, finitaryShift p = c * p * c⁻¹ := by
  classical
  have bound (p : finitaryPerm) : ∃ N : ℕ, ∀ k ≥ N, p.val k = k := p.property
  let N := S.sup (fun p => (bound p).choose)
  refine ⟨finitaryCycle N, fun p hp => finitaryShift_eq_conj_of_bound N p ?_⟩
  have hle : (bound p).choose ≤ N := Finset.le_sup (f := fun q => (bound q).choose) hp
  exact fun k hk => (bound p).choose_spec k (hle.trans hk)


private theorem finitaryShift_injective : Function.Injective finitaryShift := by
  intro p q h
  apply Subtype.ext
  ext k
  have he := congrArg (fun x : finitaryPerm => x.val (k + 1)) h
  change permShift p.val (k + 1) = permShift q.val (k + 1) at he
  rw [permShift_succ, permShift_succ] at he
  exact Nat.add_right_cancel he

universe u

private noncomputable def liftedFinitaryShift :
    ULift.{u} finitaryPerm →* ULift.{u} finitaryPerm where
  toFun p := ⟨finitaryShift p.down⟩
  map_one' := congrArg ULift.up finitaryShift.map_one
  map_mul' p q := congrArg ULift.up (finitaryShift.map_mul p.down q.down)

private theorem liftedFinitaryShift_injective : Function.Injective liftedFinitaryShift.{u} := by
  intro p q h
  exact ULift.ext _ _ (finitaryShift_injective (congrArg ULift.down h))

private theorem liftedFinitaryShift_not_surjective : ¬ Function.Surjective liftedFinitaryShift.{u} := by
  intro h
  apply finitaryShift_not_surjective
  intro q
  obtain ⟨p, hp⟩ := h (ULift.up q)
  exact ⟨p.down, congrArg ULift.down hp⟩

private theorem liftedFinitaryShift_locally_inner (S : Finset (ULift.{u} finitaryPerm)) :
    ∃ c : ULift.{u} finitaryPerm, ∀ p ∈ S, liftedFinitaryShift p = c * p * c⁻¹ := by
  classical
  obtain ⟨c, hc⟩ := finitaryShift_locally_inner (S.image ULift.down)
  exact ⟨ULift.up c, fun p hp => ULift.ext _ _ (hc _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))⟩

end OMA.Mo358601

namespace OMA.Mo358601

open Topology Set
open Topology.CWComplex Topology.RelCWComplex

private lemma finite_cells_meeting_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (K : Set X) (hK : IsCompact K) :
    {i : Σ n, cell (univ : Set X) n | (K ∩ openCell i.1 i.2).Nonempty}.Finite := by
  classical
  let J := {i : Σ n, cell (univ : Set X) n | (K ∩ openCell i.1 i.2).Nonempty}
  let pick (i : J) := i.property.choose
  have hp (i : J) : pick i ∈ K ∩ openCell i.val.1 i.val.2 := i.property.choose_spec
  have heq {i j : J} (h : pick i ∈ openCell j.val.1 j.val.2) : i = j := by
    apply Subtype.ext
    exact CWComplex.eq_of_not_disjoint_openCell
      (not_disjoint_iff.mpr ⟨pick i, (hp i).2, h⟩)
  have hinj : Function.Injective pick := fun i j h => heq (h ▸ (hp j).2)
  have hclosed (A : Set X) (hA : A ⊆ range pick) : IsClosed A := by
    apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell
      (subset_univ A)
    intro n hn j
    left
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    obtain ⟨i, rfl⟩ := hA hx.1
    obtain ⟨i', rfl⟩ := hA hy.1
    have hneq : i.val = i'.val := by
      exact (CWComplex.eq_of_not_disjoint_openCell
        (not_disjoint_iff.mpr ⟨pick i, (hp i).2, hx.2⟩)).trans
        (CWComplex.eq_of_not_disjoint_openCell
          (not_disjoint_iff.mpr ⟨pick i', (hp i').2, hy.2⟩)).symm
    exact congrArg pick (Subtype.ext hneq)
  have hs : IsCompact (range pick) :=
    hK.of_isClosed_subset (hclosed _ Subset.rfl) (by rintro x ⟨i, rfl⟩; exact (hp i).1)
  have hd : IsDiscrete (range pick) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr
      (fun A hA => ⟨A, hclosed A hA, inter_eq_left.mpr hA⟩)
  haveI : Finite (Set.range pick) := (hs.finite hd).to_subtype
  haveI : Finite J := Finite.of_injective (Set.rangeFactorization pick)
    (fun _ _ h => hinj (congrArg Subtype.val h))
  exact Set.toFinite J

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology Filter
open scoped unitInterval

universe u v

private structure WeightedConfig (G : Type u) where
  weight : ℕ × G → ℝ
  finite : (Function.support weight).Finite
  rows : InjOn Prod.fst (Function.support weight)
  bounds : ∀ v, weight v ∈ I
  unit : ∃ v, weight v = 1

private theorem WeightedConfig.ext {G : Type u} {x y : WeightedConfig G}
    (h : ∀ v, x.weight v = y.weight v) : x = y := by
  cases x
  cases y
  congr
  exact funext h

private structure CubeShape (G : Type u) where
  vertices : Finset (ℕ × G)
  rows : InjOn Prod.fst (vertices : Set (ℕ × G))
  anchor : ℕ × G
  anchor_mem : anchor ∈ vertices

private def CubeShape.Domain {G : Type u} (A : CubeShape G) :=
  {w : ℕ × G → ℝ // (∀ v ∉ A.vertices, w v = 0) ∧ w A.anchor = 1 ∧ ∀ v, w v ∈ I}

private instance {G : Type u} (A : CubeShape G) : TopologicalSpace A.Domain :=
  inferInstanceAs (TopologicalSpace {w : ℕ × G → ℝ // _})

private def CubeShape.config {G : Type u} (A : CubeShape G) (w : A.Domain) :
    WeightedConfig G where
  weight := w.val
  finite := A.vertices.finite_toSet.subset (fun v hv => by
    by_contra! hn
    exact hv (w.property.1 v hn))
  rows := A.rows.mono (fun v hv => by
    by_contra! hn
    exact hv (w.property.1 v hn))
  bounds := w.property.2.2
  unit := ⟨_, w.property.2.1⟩

private instance {G : Type u} : TopologicalSpace (WeightedConfig G) :=
  ⨆ A : CubeShape G, TopologicalSpace.coinduced A.config inferInstance

private theorem continuous_cubeConfig {G : Type u} (A : CubeShape G) :
    Continuous A.config :=
  continuous_iSup_rng (i := A) continuous_coinduced_rng

private theorem continuous_config_iff {G : Type u} {Y : Type v} [TopologicalSpace Y]
    (f : WeightedConfig G → Y) : Continuous f ↔ ∀ A : CubeShape G, Continuous (f ∘ A.config) := by
  change @Continuous _ _ (⨆ A : CubeShape G, TopologicalSpace.coinduced A.config inferInstance) _ _ ↔ _
  rw [continuous_iSup_dom]
  exact forall_congr' (fun _ => continuous_coinduced_dom)

private theorem continuous_weight {G : Type u} :
    Continuous (WeightedConfig.weight : WeightedConfig G → ℕ × G → ℝ) := by
  apply (continuous_config_iff _).mpr
  intro A
  exact continuous_subtype_val

private instance {G : Type u} : T2Space (WeightedConfig G) :=
  T2Space.of_injective_continuous (fun _ _ h => WeightedConfig.ext (congrFun h)) continuous_weight

private theorem continuous_into_cube {G : Type u} {Y : Type v} [TopologicalSpace Y]
    {A : CubeShape G} (f : Y → WeightedConfig G)
    (hs : ∀ y v, v ∉ A.vertices → (f y).weight v = 0)
    (ha : ∀ y, (f y).weight A.anchor = 1)
    (hcont : Continuous fun y => (f y).weight) : Continuous f := by
  let g : Y → A.Domain := fun y => ⟨(f y).weight, hs y, ha y, (f y).bounds⟩
  have hg : Continuous g := hcont.subtype_mk _
  have hcomp : A.config ∘ g = f := funext fun y => WeightedConfig.ext fun _ => rfl
  rw [← hcomp]
  exact (continuous_cubeConfig A).comp hg

private noncomputable def shapeOf {G : Type u} (x : WeightedConfig G) : CubeShape G where
  vertices := x.finite.toFinset
  rows := by simpa using x.rows
  anchor := x.unit.choose
  anchor_mem := x.finite.mem_toFinset.mpr (by
    change x.weight x.unit.choose ≠ 0
    rw [x.unit.choose_spec]
    exact one_ne_zero)

private noncomputable def coordinatesInShape {G : Type u} (x : WeightedConfig G) : (shapeOf x).Domain :=
  ⟨x.weight, fun v hv => by
    by_contra! h
    exact hv (x.finite.mem_toFinset.mpr h), x.unit.choose_spec, x.bounds⟩

private theorem shapeOf_config {G : Type u} (x : WeightedConfig G) :
    (shapeOf x).config (coordinatesInShape x) = x :=
  WeightedConfig.ext fun _ => rfl

private theorem cube_compact {G : Type u} (A : CubeShape G) : CompactSpace A.Domain := by
  classical
  let fill (t : A.vertices → I) (v : ℕ × G) :=
    if v = A.anchor then (1 : ℝ)
    else if h : v ∈ A.vertices then (t ⟨v, h⟩).val else 0
  let lift (t : A.vertices → I) : A.Domain :=
    ⟨fill t, by intro v hv; simp [fill, hv, ne_of_mem_of_not_mem A.anchor_mem hv |>.symm],
      by simp [fill], by
        intro v
        unfold fill
        split_ifs <;> simp [Set.mem_Icc]⟩
  have hc : Continuous lift := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    unfold fill
    split_ifs
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)
    · exact continuous_const
  have hs : Surjective lift := by
    intro w
    refine ⟨fun v => ⟨w.val v, w.property.2.2 _⟩, ?_⟩
    apply Subtype.ext
    funext v
    dsimp [lift, fill]
    split_ifs with h h'
    · rw [h, w.property.2.1]
    · rfl
    · exact (w.property.1 _ h').symm
  exact hs.compactSpace hc

private theorem weight_mem {G : Type u} (x : WeightedConfig G) (a : ℕ × G) :
    0 ≤ x.weight a ∧ x.weight a ≤ 1 := x.bounds a

private theorem weight_in_support {G : Type u} (x : WeightedConfig G) (a : ℕ × G)
    (h : 0 < x.weight a) : a ∈ support x.weight := ne_of_gt h

private noncomputable def pushConfig {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (he : ∀ a b, (e a).1 = (e b).1 → a.1 = b.1)
    (x : WeightedConfig G) : WeightedConfig H := by
  let w := Function.extend e x.weight (fun _ => 0)
  have hs : support w = e '' support x.weight := by
    ext b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simp [w, mem_support, e.injective.extend_apply, e.injective.eq_iff]
    · constructor
      · intro h
        exact (h (Function.extend_apply' _ _ _ hb)).elim
      · rintro ⟨a, _, ha⟩
        exact (hb ⟨a, ha⟩).elim
  refine ⟨w, hs ▸ x.finite.image e, ?_, ?_, ?_⟩
  · rw [hs]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg e (x.rows ha hb (he a b hab))
  · intro b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simpa only [w, e.injective.extend_apply] using x.bounds a
    · simp [w, Function.extend_apply' _ _ _ hb]
  · obtain ⟨a, ha⟩ := x.unit
    exact ⟨e a, (e.injective.extend_apply _ _ _).trans ha⟩

private theorem pushConfig_apply {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (he) (x : WeightedConfig G) (a : ℕ × G) :
    (pushConfig e he x).weight (e a) = x.weight a :=
  e.injective.extend_apply x.weight (fun _ => 0) a

private theorem pushConfig_apply_of_notMem {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (he) (x : WeightedConfig G) (b : ℕ × H)
    (hb : ¬ ∃ a, e a = b) : (pushConfig e he x).weight b = 0 :=
  Function.extend_apply' x.weight (fun _ => 0) b hb

private theorem pushConfig_injective {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (he) : Injective (pushConfig e he) := by
  intro x y h
  apply WeightedConfig.ext
  intro a
  simpa only [pushConfig_apply] using congrArg (fun z : WeightedConfig H => z.weight (e a)) h

private theorem continuous_pushConfig {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (he) : Continuous (pushConfig e he) := by
  apply (continuous_config_iff _).mpr
  intro A
  let B : CubeShape H :=
    ⟨A.vertices.map e, by
      rintro _ ha _ hb hab
      have ha' : _ ∈ A.vertices.map e := ha
      have hb' : _ ∈ A.vertices.map e := hb
      obtain ⟨a, hu, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b, hv, rfl⟩ := Finset.mem_map.mp hb'
      exact congrArg e (A.rows hu hv (he a b hab)),
      e A.anchor, Finset.mem_map.mpr ⟨A.anchor, A.anchor_mem, rfl⟩⟩
  apply continuous_into_cube (A := B)
  · intro y b hb
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      rw [comp_apply, pushConfig_apply]
      exact y.property.1 _ (fun ha => hb (Finset.mem_map.mpr ⟨_, ha, rfl⟩))
    · exact pushConfig_apply_of_notMem _ _ _ _ h
  · intro y
    exact (pushConfig_apply _ _ _ _).trans y.property.2.1
  · apply continuous_pi
    intro b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simp only [comp_apply, pushConfig_apply]
      exact (continuous_apply a).comp continuous_subtype_val
    · simp only [comp_apply, pushConfig_apply_of_notMem _ _ _ _ hb]
      exact continuous_const

private def leftVertices {G : Type u} [Group G] (g : G) :
    ℕ × G ≃ ℕ × G :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)

private noncomputable def configSMul {G : Type u} [Group G]
    (g : G) (x : WeightedConfig G) : WeightedConfig G :=
  pushConfig (leftVertices g).toEmbedding (fun _ _ h => h) x

private theorem configSMul_weight {G : Type u} [Group G]
    (g : G) (x : WeightedConfig G) (i : ℕ) (a : G) :
    (configSMul g x).weight (i, g * a) = x.weight (i, a) :=
  pushConfig_apply (leftVertices g).toEmbedding _ _ (i, a)

private noncomputable instance {G : Type u} [Group G] : MulAction G (WeightedConfig G) where
  smul := configSMul
  one_smul x := WeightedConfig.ext fun ⟨i, a⟩ => by
    change (configSMul 1 x).weight (i, a) = x.weight (i, a)
    simpa only [one_mul] using configSMul_weight 1 x i a
  mul_smul g h x := WeightedConfig.ext fun ⟨i, a⟩ => by
    have he : g * (h * ((g * h)⁻¹ * a)) = a := by simp [← mul_assoc]
    calc
      (configSMul (g * h) x).weight (i, a) = x.weight (i, (g * h)⁻¹ * a) := by
        have hh := configSMul_weight (g * h) x i ((g * h)⁻¹ * a)
        rwa [mul_inv_cancel_left] at hh
      _ = (configSMul h x).weight (i, h * ((g * h)⁻¹ * a)) :=
        (configSMul_weight h x i _).symm
      _ = (configSMul g (configSMul h x)).weight (i, a) := by
        rw [← configSMul_weight g (configSMul h x) i (h * ((g * h)⁻¹ * a)), he]

private theorem smul_weight {G : Type u} [Group G]
    (g : G) (x : WeightedConfig G) (i : ℕ) (a : G) :
    (g • x).weight (i, g * a) = x.weight (i, a) :=
  configSMul_weight g x i a

private instance {G : Type u} [Group G] : ContinuousConstSMul G (WeightedConfig G) where
  continuous_const_smul g := continuous_pushConfig (leftVertices g).toEmbedding (fun _ _ h => h)

private def CubeBase (G : Type u) [Group G] := Quotient (MulAction.orbitRel G (WeightedConfig G))

private instance {G : Type u} [Group G] : TopologicalSpace (CubeBase G) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G (WeightedConfig G))))

private noncomputable def cubeProj {G : Type u} [Group G] : WeightedConfig G → CubeBase G :=
  Quotient.mk _

private theorem cubeProj_open {G : Type u} [Group G] : IsOpenQuotientMap (@cubeProj G _) :=
  MulAction.isOpenQuotientMap_quotientMk

private theorem cubeProj_covering {G : Type u} [Group G] : IsQuotientCoveringMap (@cubeProj G _) G where
  __ := cubeProj_open.isQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint x := by
    obtain ⟨⟨i, a⟩, ha⟩ := x.unit
    let U := {y : WeightedConfig G | 0 < y.weight (i, a)}
    have hU : IsOpen U :=
      isOpen_lt continuous_const ((continuous_apply (i, a)).comp continuous_weight)
    refine ⟨U, hU.mem_nhds (by change 0 < x.weight (i, a); rw [ha]; exact zero_lt_one), ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    have hga : 0 < (g • y).weight (i, g * a) := (smul_weight g y i a).symm ▸ hy
    have h := (g • y).rows (weight_in_support _ _ hga) (weight_in_support _ _ hy') rfl
    exact mul_right_cancel (show g * a = 1 * a from (congrArg Prod.snd h).trans (one_mul a).symm)


private noncomputable def rowWeight {G : Type u} (i : ℕ) (x : WeightedConfig G) : ℝ := by
  classical
  exact if h : ∃ a : G, x.weight (i, a) ≠ 0 then x.weight (i, h.choose) else 0

private theorem rowWeight_eq {G : Type u} (x : WeightedConfig G) (i : ℕ) (a : G)
    (h : ∀ b, x.weight (i, b) ≠ 0 → b = a) : rowWeight i x = x.weight (i, a) := by
  classical
  unfold rowWeight
  split_ifs with hx
  · rw [h _ hx.choose_spec]
  · by_contra hn
    exact hx ⟨a, Ne.symm hn⟩

private theorem rowWeight_of_ne_zero {G : Type u} (x : WeightedConfig G) (i : ℕ) (a : G)
    (ha : x.weight (i, a) ≠ 0) : rowWeight i x = x.weight (i, a) :=
  rowWeight_eq x i a (fun b hb => congrArg Prod.snd (x.rows hb ha rfl))

private theorem continuous_rowWeight {G : Type u} (i : ℕ) :
    Continuous (rowWeight (G := G) i) := by
  apply (continuous_config_iff _).mpr
  intro A
  by_cases h : ∃ a : G, (i, a) ∈ A.vertices
  · obtain ⟨a, ha⟩ := h
    have he : rowWeight i ∘ A.config = fun w : A.Domain => w.val (i, a) := by
      funext w
      apply rowWeight_eq
      intro b hb
      have hb' : (i, b) ∈ A.vertices := by
        by_contra! hn
        exact hb (w.property.1 _ hn)
      exact congrArg Prod.snd (A.rows hb' ha rfl)
    rw [he]
    exact (continuous_apply _).comp continuous_subtype_val
  · have he : rowWeight i ∘ A.config = fun _ : A.Domain => 0 := by
      funext w
      change rowWeight i (A.config w) = 0
      unfold rowWeight
      split_ifs with hx
      · exact (hx.choose_spec (w.property.1 _ (fun ha => h ⟨_, ha⟩))).elim
      · rfl
    rw [he]
    exact continuous_const

private theorem rowWeight_smul {G : Type u} [Group G] (i : ℕ) (g : G)
    (x : WeightedConfig G) : rowWeight i (g • x) = rowWeight i x := by
  by_cases h : ∃ a, x.weight (i, a) ≠ 0
  · obtain ⟨a, ha⟩ := h
    have hga : (g • x).weight (i, g * a) ≠ 0 := by rwa [smul_weight]
    rw [rowWeight_of_ne_zero _ _ _ hga, rowWeight_of_ne_zero _ _ _ ha, smul_weight]
  · have hg : ¬ ∃ a, (g • x).weight (i, a) ≠ 0 := by
      rintro ⟨a, ha⟩
      have he := smul_weight g x i (g⁻¹ * a)
      rw [mul_inv_cancel_left] at he
      exact h ⟨_, he ▸ ha⟩
    unfold rowWeight
    rw [dif_neg h, dif_neg hg]

private noncomputable def baseRowWeight {G : Type u} [Group G] (i : ℕ) (x : CubeBase G) : ℝ :=
  Quotient.lift (rowWeight i) (fun a b hab => by
    obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff).mp hab
    exact rowWeight_smul i g b) x

private theorem continuous_baseRowWeight {G : Type u} [Group G] (i : ℕ) :
    Continuous (baseRowWeight (G := G) i) :=
  cubeProj_open.isQuotientMap.continuous_iff.mpr (continuous_rowWeight i)

private instance {G : Type u} [Group G] : T2Space (CubeBase G) := by
  rw [t2Space_iff_nhds]
  intro x y hxy
  obtain ⟨x, rfl⟩ := cubeProj_open.surjective x
  obtain ⟨y, rfl⟩ := cubeProj_open.surjective y
  obtain ⟨⟨i, a⟩, ha⟩ := x.unit
  by_cases hy : ∃ b, y.weight (i, b) ≠ 0
  · obtain ⟨b, hb⟩ := hy
    let g : G := b * a⁻¹
    have hg : g • x ≠ y := by
      intro he
      exact hxy ((cubeProj_covering.map_smul g).symm.trans (congrArg cubeProj he))
    obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds hg
    let A := {z : WeightedConfig G | 0 < z.weight (i, a)}
    let B := {z : WeightedConfig G | 0 < z.weight (i, b)}
    have hopen (d : G) : IsOpen {z : WeightedConfig G | 0 < z.weight (i, d)} :=
      isOpen_lt continuous_const ((continuous_apply (i, d)).comp continuous_weight)
    have hA : A ∈ 𝓝 x := (hopen a).mem_nhds (by change 0 < x.weight (i, a); rw [ha]; exact zero_lt_one)
    have hB : B ∈ 𝓝 y := (hopen b).mem_nhds (lt_of_le_of_ne (y.bounds _).1 hb.symm)
    let U' := (g • ·) ⁻¹' U ∩ A
    let V' := V ∩ B
    refine ⟨cubeProj '' U', cubeProj_open.isOpenMap.image_mem_nhds
      (inter_mem ((continuous_const_smul g).continuousAt hU) hA),
      cubeProj '' V', cubeProj_open.isOpenMap.image_mem_nhds (inter_mem hV hB), ?_⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    obtain ⟨k, rfl⟩ := cubeProj_covering.apply_eq_iff_mem_orbit.mp hzw
    have hk : 0 < (k • z).weight (i, k * a) := (smul_weight k z i a).symm ▸ hz.2
    have hk' := (k • z).rows (weight_in_support _ _ hk) (weight_in_support _ _ hw.2) rfl
    have hkg : k = g := (eq_mul_inv_iff_mul_eq).mpr (congrArg Prod.snd hk')
    subst k
    exact Set.disjoint_left.mp hd hz.1 hw.1
  · have hwx : baseRowWeight i (cubeProj x) = 1 :=
      (rowWeight_of_ne_zero x i a (ha.trans_ne one_ne_zero)).trans ha
    have hwy : baseRowWeight i (cubeProj y) = 0 := by
      change rowWeight i y = 0
      unfold rowWeight
      rw [dif_neg hy]
    obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds (show (1 : ℝ) ≠ 0 by norm_num)
    rw [← hwx] at hU
    rw [← hwy] at hV
    exact ⟨_, (continuous_baseRowWeight i).continuousAt hU, _,
      (continuous_baseRowWeight i).continuousAt hV, hd.preimage _⟩


private def labelEmbedding {G : Type u} {H : Type v} (s : G ↪ H) : ℕ × G ↪ ℕ × H :=
  (Function.Embedding.refl ℕ).prodMap s

private noncomputable def configMap {G : Type u} {H : Type v} (s : G ↪ H) :
    C(WeightedConfig G, WeightedConfig H) :=
  ⟨pushConfig (labelEmbedding s) (fun _ _ h => h),
    continuous_pushConfig (labelEmbedding s) (fun _ _ h => h)⟩

private theorem configMap_weight {G : Type u} {H : Type v} (s : G ↪ H) (x : WeightedConfig G)
    (i : ℕ) (a : G) : (configMap s x).weight (i, s a) = x.weight (i, a) :=
  pushConfig_apply (labelEmbedding s) (fun _ _ h => h) x (i, a)

private theorem configMap_weight_of_notMem {G : Type u} {H : Type v}
    (s : G ↪ H) (x : WeightedConfig G) (i : ℕ) (b : H) (hb : b ∉ range s) :
    (configMap s x).weight (i, b) = 0 :=
  pushConfig_apply_of_notMem (labelEmbedding s) (fun _ _ h => h) x (i, b) (by
    rintro ⟨⟨k, a⟩, ha⟩
    exact hb ⟨a, congrArg Prod.snd ha⟩)

private theorem configMap_smul {G : Type u} {H : Type v} [Group G] [Group H]
    (s : G →* H) (hs : Injective s) (g : G) (x : WeightedConfig G) :
    configMap ⟨s, hs⟩ (g • x) = s g • configMap ⟨s, hs⟩ x := by
  let e : G ↪ H := ⟨s, hs⟩
  apply WeightedConfig.ext
  rintro ⟨i, b⟩
  change (configMap e (g • x)).weight (i, b) = (s g • configMap e x).weight (i, b)
  by_cases hb : b ∈ range s
  · obtain ⟨a, rfl⟩ := hb
    let a' := g⁻¹ * a
    have ha : g * a' = a := mul_inv_cancel_left g a
    rw [← ha]
    calc
      (configMap e (g • x)).weight (i, s (g * a')) =
          (g • x).weight (i, g * a') := configMap_weight e _ _ _
      _ = x.weight (i, a') := smul_weight _ _ _ _
      _ = (configMap e x).weight (i, s a') := (configMap_weight e _ _ _).symm
      _ = (s g • configMap e x).weight (i, s (g * a')) := by
        have h := smul_weight (s g) (configMap e x) i (s a')
        rw [← s.map_mul] at h
        exact h.symm
  · have hb' : s g⁻¹ * b ∉ range s := by
      rintro ⟨a, ha⟩
      exact hb ⟨g * a, by rw [map_mul, ha, map_inv, mul_inv_cancel_left]⟩
    have he := smul_weight (s g) (configMap e x) i (s g⁻¹ * b)
    rw [map_inv, mul_inv_cancel_left] at he
    rw [configMap_weight_of_notMem e _ _ _ hb, he]
    rw [← map_inv]
    exact (configMap_weight_of_notMem e _ _ _ hb').symm

private noncomputable def baseMap {G : Type u} {H : Type v} [Group G] [Group H]
    (s : G →* H) (hs : Injective s) : C(CubeBase G, CubeBase H) := by
  let f : CubeBase G → CubeBase H := Quotient.map (configMap ⟨s, hs⟩) (fun a b h => by
    obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff).mp h
    exact ⟨s g, (configMap_smul s hs g b).symm⟩)
  exact ⟨f, cubeProj_open.isQuotientMap.continuous_iff.mpr
    (cubeProj_open.continuous.comp (configMap ⟨s, hs⟩).continuous)⟩

private theorem baseMap_proj {G : Type u} {H : Type v} [Group G] [Group H]
    (s : G →* H) (hs : Injective s) (x : WeightedConfig G) :
    baseMap s hs (cubeProj x) = cubeProj (configMap ⟨s, hs⟩ x) := rfl

private noncomputable def vertex {G : Type u} (a : ℕ × G) : WeightedConfig G := by
  classical
  let A : CubeShape G :=
    ⟨{a}, by simp only [Finset.coe_singleton, Set.injOn_singleton], a, Finset.mem_singleton_self _⟩
  exact A.config ⟨fun b => if b = a then 1 else 0,
    by
      intro b hb
      have h : b ≠ a := by rintro rfl; exact hb A.anchor_mem
      exact if_neg h,
    if_pos rfl, fun b => by by_cases h : b = a <;> simp [h]⟩

private theorem vertex_weight {G : Type u} (a : ℕ × G) (b : ℕ × G) :
    (vertex a).weight b = (by classical exact if b = a then 1 else 0) := rfl

private theorem smul_vertex {G : Type u} [Group G] (g : G) (i : ℕ) (a : G) :
    g • vertex (i, a) = vertex (i, g * a) := by
  classical
  apply WeightedConfig.ext
  rintro ⟨j, b⟩
  have h := smul_weight g (vertex (i, a)) j (g⁻¹ * b)
  rw [mul_inv_cancel_left] at h
  rw [h, vertex_weight, vertex_weight]
  simp only [Prod.mk.injEq, inv_mul_eq_iff_eq_mul]

private theorem configMap_vertex {G : Type u} {H : Type v} (s : G ↪ H) (i : ℕ) (a : G) :
    configMap s (vertex (i, a)) = vertex (i, s a) := by
  classical
  apply WeightedConfig.ext
  rintro ⟨j, b⟩
  by_cases h : b ∈ range s
  · obtain ⟨b, rfl⟩ := h
    rw [configMap_weight, vertex_weight, vertex_weight]
    simp only [Prod.mk.injEq, s.injective.eq_iff]
  · rw [configMap_weight_of_notMem _ _ _ _ h, vertex_weight,
      if_neg (show (j, b) ≠ (i, s a) from fun hb => h ⟨a, (congrArg Prod.snd hb).symm⟩)]

private noncomputable def edgeWeights {G : Type u} (a b : ℕ × G) (hab : a.1 ≠ b.1) :
    C(I, WeightedConfig G) := by
  classical
  let A : CubeShape G :=
    ⟨{a, b}, by
      intro x hx y hy he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact (hab he).elim
      · exact (hab he.symm).elim
      · rfl,
      a, by simp⟩
  let w (t : I) (v : ℕ × G) : ℝ := if v = a then 1 else if v = b then t.val else 0
  let c (t : I) : A.Domain :=
    ⟨w t, by intro v hv; simp [w, show v ≠ a by aesop, show v ≠ b by aesop],
      by change w t a = 1; simp [w], by
        intro v
        change (if v = a then 1 else if v = b then t.val else 0) ∈ I
        split_ifs
        · exact unitInterval.one_mem
        · exact t.property
        · exact unitInterval.zero_mem⟩
  refine ⟨A.config ∘ c, (continuous_cubeConfig A).comp ?_⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  unfold w
  split_ifs
  · exact continuous_const
  · exact continuous_subtype_val
  · exact continuous_const

private theorem edgeWeights_zero {G : Type u} (a b : ℕ × G) (hab : a.1 ≠ b.1) :
    edgeWeights a b hab 0 = vertex a := by
  classical
  apply WeightedConfig.ext
  intro v
  rw [vertex_weight]
  change (if v = a then (1 : ℝ) else if v = b then 0 else 0) = _
  by_cases h : v = a <;> simp [h]

private theorem edgeWeights_one {G : Type u} (a b : ℕ × G) (hab : a.1 ≠ b.1) :
    edgeWeights a b hab 1 = edgeWeights b a hab.symm 1 := by
  classical
  apply WeightedConfig.ext
  intro v
  change (if v = a then (1 : ℝ) else if v = b then 1 else 0) =
    (if v = b then 1 else if v = a then 1 else 0)
  split_ifs <;> rfl

private noncomputable def vertexPath {G : Type u} {a b : ℕ × G} (hab : a.1 ≠ b.1) :
    Path (vertex a) (vertex b) :=
  (⟨edgeWeights a b hab, edgeWeights_zero a b hab, rfl⟩ :
    Path (vertex a) (edgeWeights a b hab 1)).trans
    (⟨edgeWeights b a hab.symm, edgeWeights_zero b a hab.symm, (edgeWeights_one a b hab).symm⟩ :
      Path (vertex b) (edgeWeights a b hab 1)).symm

private noncomputable def deckPath {G : Type u} [Group G] (g : G) :
    Path (vertex (0, (1 : G))) (g • vertex (0, (1 : G))) := by
  rw [smul_vertex, mul_one]
  exact (vertexPath (b := (1, 1)) (by norm_num)).trans (vertexPath (by norm_num))

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology Metric
open scoped unitInterval

universe u

private noncomputable def roundWeight (r : ℝ) : ℝ :=
  if r = 0 then 0 else if r = 1 then 1 else 1 / 2

private theorem roundWeight_zero : roundWeight 0 = 0 := by simp [roundWeight]
private theorem roundWeight_one : roundWeight 1 = 1 := by simp [roundWeight]

private theorem roundWeight_eq_zero (r : ℝ) : roundWeight r = 0 ↔ r = 0 := by
  unfold roundWeight
  split_ifs <;> norm_num <;> assumption

private theorem roundWeight_eq_one (r : ℝ) : roundWeight r = 1 ↔ r = 1 := by
  unfold roundWeight
  split_ifs <;> norm_num <;> aesop

private theorem roundWeight_idem (r : ℝ) : roundWeight (roundWeight r) = roundWeight r := by
  by_cases h₀ : r = 0
  · simp [h₀, roundWeight_zero]
  by_cases h₁ : r = 1
  · simp [h₁, roundWeight_one]
  have h : roundWeight r = 1 / 2 := by simp [roundWeight, h₀, h₁]
  rw [h]
  norm_num [roundWeight]

private noncomputable def roundConfig {G : Type u} (x : WeightedConfig G) :
    WeightedConfig G := by
  have hs : support (roundWeight ∘ x.weight) = support x.weight := by
    ext a
    exact not_congr (roundWeight_eq_zero _)
  refine ⟨roundWeight ∘ x.weight, hs ▸ x.finite, hs ▸ x.rows, ?_, ?_⟩
  · intro a
    change roundWeight (x.weight a) ∈ I
    unfold roundWeight
    split_ifs <;> norm_num [Set.mem_Icc]
  · obtain ⟨a, ha⟩ := x.unit
    exact ⟨a, (roundWeight_eq_one _).mpr ha⟩

private theorem roundConfig_idem {G : Type u} (x : WeightedConfig G) :
    roundConfig (roundConfig x) = roundConfig x :=
  WeightedConfig.ext fun _ => roundWeight_idem _

private theorem roundConfig_smul {G : Type u} [Group G] (g : G) (x : WeightedConfig G) :
    roundConfig (g • x) = g • roundConfig x := by
  apply WeightedConfig.ext
  rintro ⟨i, a⟩
  let b := g⁻¹ * a
  have hb : g * b = a := mul_inv_cancel_left g a
  rw [← hb, smul_weight]
  change roundWeight ((g • x).weight (i, g * b)) = roundWeight (x.weight (i, b))
  rw [smul_weight]

private noncomputable def roundBase {G : Type u} [Group G] : CubeBase G → CubeBase G :=
  Quotient.map roundConfig fun a b hab => by
    obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff).mp hab
    exact ⟨g, (roundConfig_smul g b).symm⟩

private theorem roundBase_proj {G : Type u} [Group G] (x : WeightedConfig G) :
    roundBase (cubeProj x) = cubeProj (roundConfig x) := rfl

private theorem roundBase_idem {G : Type u} [Group G] (x : CubeBase G) :
    roundBase (roundBase x) = roundBase x := by
  obtain ⟨z, rfl⟩ := cubeProj_open.surjective x
  rw [roundBase_proj, roundBase_proj, roundConfig_idem]

private noncomputable def freeVertices {G : Type u} (x : WeightedConfig G) : Finset (ℕ × G) := by
  classical
  exact x.finite.toFinset.filter (fun a => x.weight a ≠ 1)

private theorem mem_freeVertices {G : Type u} (x : WeightedConfig G) (a : ℕ × G) :
    a ∈ freeVertices x ↔ x.weight a ≠ 0 ∧ x.weight a ≠ 1 := by
  classical
  simp [freeVertices, mem_support]

private theorem freeVertices_smul {G : Type u} [Group G] (g : G) (x : WeightedConfig G) :
    freeVertices (g • x) = (freeVertices x).map (leftVertices g).toEmbedding := by
  ext a
  obtain ⟨⟨i, b⟩, rfl⟩ := (leftVertices g).surjective a
  rw [Finset.mem_map_equiv, mem_freeVertices, mem_freeVertices]
  simp only [Equiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (fun r : ℝ => r ≠ 0 ∧ r ≠ 1) (smul_weight g x i b))

private theorem freeVertices_round {G : Type u} (x : WeightedConfig G) :
    freeVertices (roundConfig x) = freeVertices x := by
  ext a
  rw [mem_freeVertices, mem_freeVertices]
  change (roundWeight (x.weight a) ≠ 0 ∧ roundWeight (x.weight a) ≠ 1) ↔ _
  simp only [ne_eq, roundWeight_eq_zero, roundWeight_eq_one]

private noncomputable def baseDimension {G : Type u} [Group G] : CubeBase G → ℕ :=
  Quotient.lift (fun x => (freeVertices x).card) fun a b hab => by
    obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff).mp hab
    rw [freeVertices_smul, Finset.card_map]

private theorem baseDimension_proj {G : Type u} [Group G] (x : WeightedConfig G) :
    baseDimension (cubeProj x) = (freeVertices x).card := rfl

private def BaseCell {G : Type u} [Group G] (n : ℕ) :=
  {x : CubeBase G // roundBase x = x ∧ baseDimension x = n}

private noncomputable def BaseCell.representative {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : WeightedConfig G :=
  roundConfig (cubeProj_open.surjective c.val).choose

private theorem BaseCell.proj_representative {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : cubeProj c.representative = c.val := by
  have h := (cubeProj_open.surjective c.val).choose_spec
  change cubeProj (roundConfig _) = c.val
  rw [← roundBase_proj, h]
  exact c.property.1

private theorem BaseCell.round_representative {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : roundConfig c.representative = c.representative :=
  roundConfig_idem _

private noncomputable def BaseCell.coordinates {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : (freeVertices c.representative : Type u) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, ← baseDimension_proj, c.proj_representative]
    exact c.property.2)

private noncomputable def clampedWeight (r : ℝ) : ℝ :=
  max 0 (min 1 ((r + 1) / 2))

private theorem clampedWeight_bounds (r : ℝ) : clampedWeight r ∈ I := by
  unfold clampedWeight
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clampedWeight_eq {r : ℝ} (h : |r| ≤ 1) : clampedWeight r = (r + 1) / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold clampedWeight
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem continuous_clampedWeight : Continuous clampedWeight := by
  unfold clampedWeight
  fun_prop

private noncomputable def BaseCell.weights {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) (a : ℕ × G) : ℝ := by
  classical
  exact if h : a ∈ freeVertices c.representative
    then clampedWeight (r (c.coordinates ⟨a, h⟩))
    else c.representative.weight a

private noncomputable def BaseCell.domainMap {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) : (shapeOf c.representative).Domain := by
  classical
  refine ⟨c.weights r, ?_, ?_, ?_⟩
  · intro a ha
    have hz : c.representative.weight a = 0 := (coordinatesInShape c.representative).property.1 _ ha
    unfold BaseCell.weights
    rw [dif_neg (fun h => (mem_freeVertices _ _).mp h |>.1 hz), hz]
  · have ho : c.representative.weight (shapeOf c.representative).anchor = 1 :=
      (coordinatesInShape c.representative).property.2.1
    unfold BaseCell.weights
    rw [dif_neg (fun h => (mem_freeVertices _ _).mp h |>.2 ho), ho]
  · intro a
    unfold BaseCell.weights
    split_ifs
    · exact clampedWeight_bounds _
    · exact c.representative.bounds _

private theorem BaseCell.continuous_domainMap {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : Continuous c.domainMap := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  unfold BaseCell.weights
  split_ifs
  · exact continuous_clampedWeight.comp (continuous_apply _)
  · exact continuous_const

private noncomputable def BaseCell.charConfig {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) : WeightedConfig G :=
  (shapeOf c.representative).config (c.domainMap r)

private noncomputable def BaseCell.charMap {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : C((Fin n → ℝ), CubeBase G) :=
  ⟨cubeProj ∘ c.charConfig,
    cubeProj_open.continuous.comp ((continuous_cubeConfig _).comp c.continuous_domainMap)⟩

private noncomputable def BaseCell.invCoords {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (x : CubeBase G) (i : Fin n) : ℝ :=
  2 * baseRowWeight (c.coordinates.symm i).val.1 x - 1

private theorem BaseCell.continuous_invCoords {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : Continuous c.invCoords :=
  continuous_pi fun _ => (continuous_const.mul (continuous_baseRowWeight _)).sub continuous_const


private theorem BaseCell.charConfig_weight {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) (a : ℕ × G) :
    (c.charConfig r).weight a = c.weights r a := rfl

private theorem BaseCell.charConfig_free {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) (a : freeVertices c.representative) :
    (c.charConfig r).weight a.val = clampedWeight (r (c.coordinates a)) := by
  rw [c.charConfig_weight]
  unfold BaseCell.weights
  rw [dif_pos a.property]

private theorem BaseCell.charConfig_fixed {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) (a : ℕ × G)
    (ha : a ∉ freeVertices c.representative) :
    (c.charConfig r).weight a = c.representative.weight a := by
  rw [c.charConfig_weight]
  unfold BaseCell.weights
  rw [dif_neg ha]

private theorem BaseCell.charMap_proj {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) : c.charMap r = cubeProj (c.charConfig r) := rfl

private theorem BaseCell.invCoords_charMap {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) {r : Fin n → ℝ} (hr : r ∈ closedBall 0 1) :
    c.invCoords (c.charMap r) = r := by
  funext i
  let a := c.coordinates.symm i
  have hra : |r i| ≤ 1 := by
    have h := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (mem_closedBall.mp hr) i
    simpa [Real.dist_eq] using h
  have hw : rowWeight a.val.1 (c.charConfig r) = (c.charConfig r).weight a.val := by
    refine rowWeight_eq _ _ _ fun b hb => ?_
    have hb' : (a.val.1, b) ∈ (shapeOf c.representative).vertices := by
      by_contra! h
      exact hb ((c.domainMap r).property.1 _ h)
    have ha' : a.val ∈ (shapeOf c.representative).vertices :=
      c.representative.finite.mem_toFinset.mpr ((mem_freeVertices _ _).mp a.property).1
    exact congrArg Prod.snd ((shapeOf c.representative).rows hb' ha' rfl)
  change 2 * rowWeight a.val.1 (c.charConfig r) - 1 = r i
  rw [hw, c.charConfig_free, Equiv.apply_symm_apply, clampedWeight_eq hra]
  ring

private noncomputable def BaseCell.partialEquiv {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : PartialEquiv (Fin n → ℝ) (CubeBase G) where
  toFun := c.charMap
  invFun := c.invCoords
  source := ball 0 1
  target := c.charMap '' ball 0 1
  map_source' _ hr := mem_image_of_mem _ hr
  map_target' x hx := by
    obtain ⟨r, hr, rfl⟩ := hx
    rwa [c.invCoords_charMap (ball_subset_closedBall hr)]
  left_inv' _ hr := c.invCoords_charMap (ball_subset_closedBall hr)
  right_inv' x hx := by
    obtain ⟨r, hr, rfl⟩ := hx
    rw [c.invCoords_charMap (ball_subset_closedBall hr)]

private theorem roundWeight_of_between {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) :
    roundWeight r = 1 / 2 := by
  simp [roundWeight, h₀.ne', h₁.ne]

private theorem BaseCell.round_charMap {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) {r : Fin n → ℝ} (hr : r ∈ ball 0 1) :
    roundBase (c.charMap r) = c.val := by
  rw [c.charMap_proj, roundBase_proj, ← c.proj_representative]
  apply congrArg cubeProj
  apply WeightedConfig.ext
  intro a
  change roundWeight ((c.charConfig r).weight a) = c.representative.weight a
  have hround : roundWeight (c.representative.weight a) = c.representative.weight a :=
    congrArg (fun x : WeightedConfig G => x.weight a) c.round_representative
  by_cases ha : a ∈ freeVertices c.representative
  · let i := c.coordinates ⟨a, ha⟩
    have h : |r i| < 1 := by
      have h := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1)).mp (mem_ball.mp hr) i
      simpa [Real.dist_eq] using h
    have hh := abs_lt.mp h
    have h₀ : 0 < clampedWeight (r i) := by rw [clampedWeight_eq h.le]; linarith [hh.1]
    have h₁ : clampedWeight (r i) < 1 := by rw [clampedWeight_eq h.le]; linarith [hh.2]
    rw [c.charConfig_free r ⟨a, ha⟩, roundWeight_of_between h₀ h₁, ← hround]
    have ha' := (mem_freeVertices _ _).mp ha
    simp [roundWeight, ha'.1, ha'.2]
  · rwa [c.charConfig_fixed r a ha]

private theorem BaseCell.pairwiseDisjoint_charMap {G : Type u} [Group G] :
    (univ : Set (Σ n, BaseCell (G := G) n)).PairwiseDisjoint
      (fun ni => ni.2.charMap '' ball 0 1) := by
  intro a _ b _ hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
  have hh : a.2.val = b.2.val := (a.2.round_charMap hr).symm.trans
    ((congrArg roundBase he).symm.trans (b.2.round_charMap hs))
  have hn : a.1 = b.1 := a.2.property.2.symm.trans
    ((congrArg baseDimension hh).trans b.2.property.2)
  rcases a with ⟨n, a⟩
  rcases b with ⟨m, b⟩
  dsimp at hn hh
  subst m
  exact hab (congrArg (Sigma.mk n) (Subtype.ext hh))


private def CellCompatible {G : Type u} (x y : WeightedConfig G) : Prop :=
  support y.weight ⊆ support x.weight ∧ ∀ a, x.weight a = 1 → y.weight a = 1

private theorem CellCompatible.refl {G : Type u} (x : WeightedConfig G) : CellCompatible x x :=
  ⟨fun _ h => h, fun _ h => h⟩

private theorem CellCompatible.smul {G : Type u} [Group G] {x y : WeightedConfig G}
    (h : CellCompatible x y) (g : G) : CellCompatible (g • x) (g • y) := by
  constructor
  · rintro ⟨i, a⟩
    let b := g⁻¹ * a
    have hb : g * b = a := mul_inv_cancel_left g a
    rw [← hb, mem_support, mem_support, smul_weight, smul_weight]
    exact fun ha => h.1 (show (i, b) ∈ support y.weight from ha)
  · rintro ⟨i, a⟩
    let b := g⁻¹ * a
    have hb : g * b = a := mul_inv_cancel_left g a
    rw [← hb, smul_weight, smul_weight]
    exact h.2 _

private theorem CellCompatible.round_left {G : Type u} {x y : WeightedConfig G}
    (h : CellCompatible x y) : CellCompatible (roundConfig x) y := by
  constructor
  · intro a ha
    change roundWeight (x.weight a) ≠ 0
    exact fun he => h.1 ha ((roundWeight_eq_zero _).mp he)
  · intro a ha
    exact h.2 a ((roundWeight_eq_one _).mp ha)

private theorem BaseCell.exists_coords {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) {y : WeightedConfig G}
    (h : CellCompatible c.representative y) :
    ∃ r ∈ closedBall (0 : Fin n → ℝ) 1, c.charConfig r = y := by
  let r : Fin n → ℝ := fun i => 2 * y.weight (c.coordinates.symm i).val - 1
  have hr (i : Fin n) : |r i| ≤ 1 := by
    have hy := y.bounds (c.coordinates.symm i).val
    apply abs_le.mpr
    change -1 ≤ 2 * y.weight (c.coordinates.symm i).val - 1 ∧
      2 * y.weight (c.coordinates.symm i).val - 1 ≤ 1
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨r, mem_closedBall.mpr ((dist_pi_le_iff zero_le_one).mpr fun i => ?_), ?_⟩
  · simpa [Real.dist_eq] using hr i
  · apply WeightedConfig.ext
    intro a
    by_cases ha : a ∈ freeVertices c.representative
    · let j : freeVertices c.representative := ⟨a, ha⟩
      rw [c.charConfig_free r j, clampedWeight_eq (hr (c.coordinates j))]
      change (2 * y.weight (c.coordinates.symm (c.coordinates j)).val - 1 + 1) / 2 = _
      rw [Equiv.symm_apply_apply]
      change (2 * y.weight a - 1 + 1) / 2 = y.weight a
      ring
    · rw [c.charConfig_fixed r a ha]
      by_cases hz : c.representative.weight a = 0
      · exact hz.trans (not_not.mp (fun hy => h.1 hy hz)).symm
      · have ho : c.representative.weight a = 1 := not_not.mp
          (fun hn => ha ((mem_freeVertices _ _).mpr ⟨hz, hn⟩))
        exact ho.trans (h.2 a ho).symm

private noncomputable def cellOfConfig {G : Type u} [Group G] (x : WeightedConfig G) :
    Σ n, BaseCell (G := G) n :=
  ⟨(freeVertices x).card, cubeProj (roundConfig x), by rw [roundBase_proj, roundConfig_idem],
    by rw [baseDimension_proj, freeVertices_round]⟩

private theorem proj_mem_cellOfConfig {G : Type u} [Group G] {x y : WeightedConfig G}
    (h : CellCompatible x y) :
    cubeProj y ∈ (cellOfConfig x).2.charMap '' closedBall 0 1 := by
  let c := (cellOfConfig x).2
  have hrep : cubeProj c.representative = cubeProj (roundConfig x) := c.proj_representative
  obtain ⟨g, hg⟩ := cubeProj_covering.apply_eq_iff_mem_orbit.mp hrep
  have hcomp : CellCompatible c.representative (g • y) := hg ▸ h.round_left.smul g
  obtain ⟨r, hr, he⟩ := c.exists_coords hcomp
  exact ⟨r, hr, (congrArg cubeProj he).trans (cubeProj_covering.map_smul g)⟩

private noncomputable def CubeShape.center {G : Type u} (A : CubeShape G) : A.Domain := by
  classical
  let w (a : ℕ × G) : ℝ := if a = A.anchor then 1 else if a ∈ A.vertices then 1 / 2 else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a ha
    have h : a ≠ A.anchor := fun h => ha (h.symm ▸ A.anchor_mem)
    simp [w, h, ha]
  · simp [w]
  · intro a
    unfold w
    split_ifs <;> norm_num [Set.mem_Icc]

private theorem CubeShape.center_compatible {G : Type u} (A : CubeShape G) (z : A.Domain) :
    CellCompatible (A.config A.center) (A.config z) := by
  classical
  constructor
  · intro a ha
    have ham : a ∈ A.vertices := by
      by_contra! h
      exact ha (z.property.1 a h)
    by_cases h : a = A.anchor
    · simp [mem_support, CubeShape.config, CubeShape.center, h]
    · norm_num [mem_support, CubeShape.config, CubeShape.center, h, ham]
  · intro a ha
    by_cases h : a = A.anchor
    · exact h.symm ▸ z.property.2.1
    · have hf : (A.config A.center).weight a ≠ 1 := by
        by_cases hm : a ∈ A.vertices <;>
          norm_num [CubeShape.config, CubeShape.center, h, hm]
      exact (hf ha).elim


private theorem cubeBase_closed_of_cells {G : Type u} [Group G] (T : Set (CubeBase G))
    (hT : ∀ n (c : BaseCell (G := G) n), IsClosed (T ∩ c.charMap '' closedBall 0 1)) :
    IsClosed T := by
  apply cubeProj_open.isQuotientMap.isClosed_preimage.mp
  change IsClosed[⨆ A : CubeShape G, TopologicalSpace.coinduced A.config inferInstance] _
  rw [isClosed_iSup_iff]
  intro A
  apply isClosed_coinduced.mpr
  let c := cellOfConfig (A.config A.center)
  have hsub : ∀ z : A.Domain, cubeProj (A.config z) ∈ c.2.charMap '' closedBall 0 1 :=
    fun z => proj_mem_cellOfConfig (A.center_compatible z)
  have he : A.config ⁻¹' (cubeProj ⁻¹' T) =
      (cubeProj ∘ A.config) ⁻¹' (T ∩ c.2.charMap '' closedBall 0 1) := by
    ext z
    exact ⟨fun hz => ⟨hz, hsub z⟩, fun hz => hz.1⟩
  rw [he]
  exact (hT c.1 c.2).preimage (cubeProj_open.continuous.comp (continuous_cubeConfig A))

private theorem BaseCell.charConfig_compatible {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) (r : Fin n → ℝ) :
    CellCompatible c.representative (c.charConfig r) := by
  constructor
  · intro a ha hz
    have hf : a ∉ freeVertices c.representative := fun h => ((mem_freeVertices _ _).mp h).1 hz
    exact ha ((c.charConfig_fixed r a hf).trans hz)
  · intro a ha
    have hf : a ∉ freeVertices c.representative := fun h => ((mem_freeVertices _ _).mp h).2 ha
    exact (c.charConfig_fixed r a hf).trans ha

private theorem CellCompatible.round_right {G : Type u} {x y : WeightedConfig G}
    (h : CellCompatible x y) : CellCompatible x (roundConfig y) := by
  constructor
  · intro a ha
    exact h.1 (fun hz => ha ((roundWeight_eq_zero _).mpr hz))
  · intro a ha
    exact (roundWeight_eq_one _).mpr (h.2 a ha)

private theorem finite_compatible_rounded {G : Type u} (x : WeightedConfig G) :
    {y : WeightedConfig G | roundConfig y = y ∧ CellCompatible x y}.Finite := by
  let f (y : WeightedConfig G) := (support y.weight, {a | y.weight a = 1})
  let S : Set (Set (ℕ × G)) := {s | s ⊆ support x.weight}
  have hS : S.Finite := x.finite.finite_subsets
  refine Set.Finite.of_injOn (f := f) (t := S ×ˢ S) ?_ ?_ (hS.prod hS)
  · intro y hy
    exact ⟨hy.2.1, fun a ha => hy.2.1 (show y.weight a ≠ 0 from ha.trans_ne one_ne_zero)⟩
  · intro y hy z hz he
    apply WeightedConfig.ext
    intro a
    have h₀ : y.weight a ≠ 0 ↔ z.weight a ≠ 0 :=
      Iff.of_eq (congrArg (fun s : Set (ℕ × G) => a ∈ s) (congrArg Prod.fst he))
    have h₁ : y.weight a = 1 ↔ z.weight a = 1 :=
      Iff.of_eq (congrArg (fun s : Set (ℕ × G) => a ∈ s) (congrArg Prod.snd he))
    have hyr : roundWeight (y.weight a) = y.weight a :=
      congrArg (fun w : WeightedConfig G => w.weight a) hy.1
    have hzr : roundWeight (z.weight a) = z.weight a :=
      congrArg (fun w : WeightedConfig G => w.weight a) hz.1
    by_cases h : y.weight a = 0
    · exact h.trans (not_not.mp (fun h' => (h₀.mpr h') h)).symm
    by_cases h' : y.weight a = 1
    · exact h'.trans (h₁.mp h').symm
    rw [← hyr, ← hzr]
    have hz' : z.weight a ≠ 1 := fun he => h' (h₁.mpr he)
    simp [roundWeight, h, h', h₀.mp h, hz']

private theorem BaseCell.sphere_dim_lt {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) {r : Fin n → ℝ} (hr : r ∈ sphere 0 1) :
    (freeVertices (c.charConfig r)).card < n := by
  have hd : (freeVertices c.representative).card = n := by
    rw [← baseDimension_proj, c.proj_representative]
    exact c.property.2
  have hsub : freeVertices (c.charConfig r) ⊆ freeVertices c.representative := by
    intro a ha
    by_contra! hh
    exact hh ((mem_freeVertices _ _).mpr (by
      rw [← c.charConfig_fixed r a hh]
      exact (mem_freeVertices _ _).mp ha))
  have hr' := (dist_pi_eq_iff (by norm_num : (0 : ℝ) < 1)).mp (mem_sphere.mp hr)
  obtain ⟨i, hi⟩ := hr'.1
  have hi' : |r i| = 1 := by simpa [Real.dist_eq] using hi
  let a := c.coordinates.symm i
  have hva : (c.charConfig r).weight a.val = clampedWeight (r i) := by
    rw [c.charConfig_free r a, Equiv.apply_symm_apply]
  have ha : a.val ∉ freeVertices (c.charConfig r) := by
    have ht : r i = 1 ∨ r i = -1 := by simpa using (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hi'
    rw [mem_freeVertices, hva, clampedWeight_eq hi'.le]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  exact (Finset.card_lt_card (lt_of_le_of_ne hsub (fun h => ha (h.symm ▸ a.property)))).trans_eq hd

private theorem cubeBase_mapsTo_finite {G : Type u} [Group G] {n : ℕ}
    (c : BaseCell (G := G) n) : ∃ indices : Π m, Finset (BaseCell (G := G) m),
    MapsTo c.charMap (sphere 0 1) (⋃ (m < n) (j ∈ indices m), j.charMap '' closedBall 0 1) := by
  classical
  let S := cellOfConfig '' {y : WeightedConfig G | roundConfig y = y ∧ CellCompatible c.representative y}
  have hS : S.Finite := (finite_compatible_rounded c.representative).image _
  let extract (m : ℕ)
      (a : {a // a ∈ hS.toFinset.filter (fun a => a.1 = m)}) : BaseCell (G := G) m :=
    cast (congrArg (BaseCell (G := G)) (Finset.mem_filter.mp a.property).2) a.val.2
  let indices (m : ℕ) := (hS.toFinset.filter (fun a => a.1 = m)).attach.image (extract m)
  refine ⟨indices, fun r hr => ?_⟩
  let y := c.charConfig r
  let d := cellOfConfig (roundConfig y)
  have hd : d ∈ hS.toFinset := hS.mem_toFinset.mpr
    ⟨roundConfig y, ⟨roundConfig_idem y, (c.charConfig_compatible r).round_right⟩, rfl⟩
  have hin : d.2 ∈ indices d.1 := by
    apply Finset.mem_image.mpr
    refine ⟨⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
    simp [extract]
  have hlt : d.1 < n := by
    change (freeVertices (roundConfig y)).card < n
    rw [freeVertices_round]
    exact c.sphere_dim_lt hr
  apply mem_iUnion.mpr
  refine ⟨d.1, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨d.2, mem_iUnion.mpr ⟨hin, ?_⟩⟩⟩⟩
  exact proj_mem_cellOfConfig (CellCompatible.refl y).round_left

private noncomputable def cubeBaseCW_checked (G : Type u) [Group G] :
    CWComplex (Set.univ : Set (CubeBase G)) where
  cell := BaseCell
  map _ c := c.partialEquiv
  source_eq _ _ := rfl
  continuousOn _ c := c.charMap.continuous.continuousOn
  continuousOn_symm _ c := c.continuous_invCoords.continuousOn
  pairwiseDisjoint' := BaseCell.pairwiseDisjoint_charMap
  mapsTo' _ c := cubeBase_mapsTo_finite c
  closed' T _ := cubeBase_closed_of_cells T
  union' := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨x, rfl⟩ := cubeProj_open.surjective p
    exact mem_iUnion₂.mpr ⟨_, (cellOfConfig x).2, proj_mem_cellOfConfig (CellCompatible.refl x)⟩

end OMA.Mo358601


namespace OMA.Mo358601

open Set Function Topology
open scoped unitInterval

universe u v

private def DisjointRows {G : Type u} (x y : WeightedConfig G) : Prop :=
  ∀ a ∈ support x.weight, ∀ b ∈ support y.weight, a.1 ≠ b.1

private theorem DisjointRows.symm {G : Type u} {x y : WeightedConfig G}
    (h : DisjointRows x y) : DisjointRows y x :=
  fun a ha b hb he => h b hb a ha he.symm

private theorem DisjointRows.not_both {G : Type u} {x y : WeightedConfig G}
    (h : DisjointRows x y) (a : ℕ × G) : x.weight a = 0 ∨ y.weight a = 0 := by
  by_contra! he
  exact h a he.1 a he.2 rfl

private noncomputable def joinConfig {G : Type u} (x y : WeightedConfig G)
    (h : DisjointRows x y) (t s : I) (hs : t = 1 ∨ s = 1) : WeightedConfig G := by
  let w (a : ℕ × G) := t.val * x.weight a + s.val * y.weight a
  have hsub : support w ⊆ support x.weight ∪ support y.weight := by
    intro a ha
    by_contra! hn
    have hx : x.weight a = 0 := not_not.mp (fun hx => hn (Or.inl hx))
    have hy : y.weight a = 0 := not_not.mp (fun hy => hn (Or.inr hy))
    exact ha (by simp [w, hx, hy])
  refine ⟨w, (x.finite.union y.finite).subset hsub, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases hsub ha with ha | ha <;> rcases hsub hb with hb | hb
    · exact x.rows ha hb hab
    · exact (h a ha b hb hab).elim
    · exact (h b hb a ha hab.symm).elim
    · exact y.rows ha hb hab
  · intro a
    have hmul {r : ℝ} (hr : r ∈ I) (d : I) : d.val * r ∈ I :=
      ⟨mul_nonneg d.property.1 hr.1,
        mul_le_one₀ d.property.2 hr.1 hr.2⟩
    rcases h.not_both a with ha | ha
    · simpa [w, ha] using hmul (y.bounds a) s
    · simpa [w, ha] using hmul (x.bounds a) t
  · rcases hs with rfl | rfl
    · obtain ⟨a, ha⟩ := x.unit
      have hzero : y.weight a = 0 := (h.not_both a).resolve_left (ha.trans_ne one_ne_zero)
      refine ⟨a, ?_⟩
      simp [w, ha, hzero]
    · obtain ⟨a, ha⟩ := y.unit
      have hzero : x.weight a = 0 := (h.not_both a).resolve_right (ha.trans_ne one_ne_zero)
      refine ⟨a, ?_⟩
      simp [w, ha, hzero]

private theorem joinConfig_weight {G : Type u} (x y : WeightedConfig G)
    (h : DisjointRows x y) (t s : I) (hs : t = 1 ∨ s = 1) (a : ℕ × G) :
    (joinConfig x y h t s hs).weight a = t.val * x.weight a + s.val * y.weight a := rfl

private theorem joinConfig_left {G : Type u} (x y : WeightedConfig G) (h : DisjointRows x y) :
    joinConfig x y h 1 0 (Or.inl rfl) = x := by
  apply WeightedConfig.ext
  intro a
  simp [joinConfig_weight]

private theorem joinConfig_swap {G : Type u} (x y : WeightedConfig G)
    (h : DisjointRows x y) (t s : I) (hs : t = 1 ∨ s = 1) :
    joinConfig x y h t s hs = joinConfig y x h.symm s t hs.symm := by
  apply WeightedConfig.ext
  intro a
  simp only [joinConfig_weight, add_comm]

private theorem DisjointRows.smul {G : Type u} [Group G] {x y : WeightedConfig G}
    (h : DisjointRows x y) (g : G) : DisjointRows (g • x) (g • y) := by
  rintro ⟨i, a⟩ ha ⟨j, b⟩ hb hij
  have ha' := smul_weight g x i (g⁻¹ * a)
  have hb' := smul_weight g y j (g⁻¹ * b)
  rw [mul_inv_cancel_left] at ha' hb'
  have hax : (g • x).weight (i, a) ≠ 0 := ha
  have hby : (g • y).weight (j, b) ≠ 0 := hb
  rw [ha'] at hax
  rw [hb'] at hby
  exact h (i, g⁻¹ * a) hax (j, g⁻¹ * b) hby hij

private theorem joinConfig_smul {G : Type u} [Group G] (x y : WeightedConfig G)
    (h : DisjointRows x y) (t s : I) (hs : t = 1 ∨ s = 1) (g : G) :
    joinConfig (g • x) (g • y) (h.smul g) t s hs = g • joinConfig x y h t s hs := by
  apply WeightedConfig.ext
  rintro ⟨i, a⟩
  let b := g⁻¹ * a
  have hb : g * b = a := mul_inv_cancel_left g a
  rw [← hb, smul_weight, joinConfig_weight, joinConfig_weight, smul_weight, smul_weight]

private theorem continuous_join_on_charts {G : Type u} {Z : Type v} [TopologicalSpace Z]
    (A B : CubeShape G) (h : ∀ a ∈ A.vertices, ∀ b ∈ B.vertices, a.1 ≠ b.1)
    (f : Z → A.Domain) (g : Z → B.Domain) (s : Z → I)
    (hf : Continuous f) (hg : Continuous g) (hs : Continuous s)
    (hfg : ∀ z, DisjointRows (A.config (f z)) (B.config (g z))) :
    Continuous (fun z => joinConfig (A.config (f z)) (B.config (g z)) (hfg z) 1 (s z) (Or.inl rfl)) := by
  classical
  let D : CubeShape G :=
    ⟨A.vertices ∪ B.vertices, by
      intro a ha b hb he
      have ha' : a ∈ A.vertices ∨ a ∈ B.vertices := Finset.mem_union.mp ha
      have hb' : b ∈ A.vertices ∨ b ∈ B.vertices := Finset.mem_union.mp hb
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact A.rows ha' hb' he
      · exact (h a ha' b hb' he).elim
      · exact (h b hb' a ha' he.symm).elim
      · exact B.rows ha' hb' he,
      A.anchor, Finset.mem_union_left _ A.anchor_mem⟩
  apply continuous_into_cube (A := D)
  · intro z a ha
    have ha' : a ∉ A.vertices ∧ a ∉ B.vertices := by simpa [D] using ha
    rw [joinConfig_weight]
    change 1 * (f z).val a + (s z).val * (g z).val a = 0
    simp [(f z).property.1 _ ha'.1, (g z).property.1 _ ha'.2]
  · intro z
    have hz : D.anchor ∉ B.vertices := fun hb => h _ A.anchor_mem _ hb rfl
    rw [joinConfig_weight]
    change 1 * (f z).val A.anchor + (s z).val * (g z).val D.anchor = 1
    simp [(f z).property.2.1, (g z).property.1 _ hz]
  · apply continuous_pi
    intro a
    simp only [joinConfig_weight]
    exact (continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp hf))).add
      ((continuous_subtype_val.comp hs).mul ((continuous_apply a).comp (continuous_subtype_val.comp hg)))

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology
universe u v w

private theorem pushConfig_comp {G : Type u} {H : Type v} {J : Type w}
    (e : ℕ × G ↪ ℕ × H) (de : ∀ a b, (e a).1 = (e b).1 → a.1 = b.1)
    (f : ℕ × H ↪ ℕ × J) (df : ∀ a b, (f a).1 = (f b).1 → a.1 = b.1)
    (x : WeightedConfig G) :
    pushConfig f df (pushConfig e de x) =
      pushConfig (e.trans f) (fun a b h => de a b (df _ _ h)) x := by
  apply WeightedConfig.ext
  intro a
  change Function.extend f (Function.extend e x.weight (fun _ => 0)) (fun _ => 0) a =
    Function.extend (f ∘ e) x.weight (fun _ => 0) a
  exact congrFun (e.injective.extend_comp f.injective x.weight (fun _ => 0)).symm a

private theorem pushConfig_congr {G : Type u} {H : Type v}
    (e f : ℕ × G ↪ ℕ × H)
    (de : ∀ a b, (e a).1 = (e b).1 → a.1 = b.1)
    (df : ∀ a b, (f a).1 = (f b).1 → a.1 = b.1)
    (x : WeightedConfig G) (h : ∀ a ∈ support x.weight, e a = f a) :
    pushConfig e de x = pushConfig f df x := by
  apply WeightedConfig.ext
  intro b
  by_cases hb : ∃ a ∈ support x.weight, e a = b
  · obtain ⟨a, ha, rfl⟩ := hb
    have he := pushConfig_apply e de x a
    have hf := pushConfig_apply f df x a
    rw [← h a ha] at hf
    exact he.trans hf.symm
  · have hz (p : ℕ × G ↪ ℕ × H)
        (dp : ∀ a b, (p a).1 = (p b).1 → a.1 = b.1)
        (hp : ¬ ∃ a ∈ support x.weight, p a = b) :
        (pushConfig p dp x).weight b = 0 := by
      by_cases hr : ∃ a, p a = b
      · obtain ⟨a, rfl⟩ := hr
        rw [pushConfig_apply]
        exact not_not.mp (fun ha => hp ⟨a, ha, rfl⟩)
      · exact pushConfig_apply_of_notMem p dp x b hr
    exact (hz e de hb).trans (hz f df (by
      rintro ⟨a, ha, he⟩
      exact hb ⟨a, ha, (h a ha).trans he⟩)).symm

private theorem support_pushConfig {G : Type u} {H : Type v}
    (e : ℕ × G ↪ ℕ × H) (de : ∀ a b, (e a).1 = (e b).1 → a.1 = b.1)
    (x : WeightedConfig G) :
    support (pushConfig e de x).weight = e '' support x.weight := by
  ext b
  by_cases h : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := h
    simp only [mem_support, pushConfig_apply, mem_image, e.injective.eq_iff, exists_eq_right]
  · constructor
    · intro hb
      exact (hb (pushConfig_apply_of_notMem e de x b h)).elim
    · rintro ⟨a, _, ha⟩
      exact (h ⟨a, ha⟩).elim

private def relocate {G : Type u} [Group G] (N : ℕ) (c : G) : ℕ × G ↪ ℕ × G where
  toFun a := (a.1 + N, a.2 * c)
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
      (mul_right_cancel (congrArg Prod.snd h))

private theorem relocate_rows {G : Type u} [Group G] (N : ℕ) (c : G) :
    ∀ a b, (relocate N c a).1 = (relocate N c b).1 → a.1 = b.1 :=
  fun _ _ h => Nat.add_right_cancel h

private noncomputable def relocateConfig {G : Type u} [Group G] (N : ℕ) (c : G)
    (x : WeightedConfig G) : WeightedConfig G :=
  pushConfig (relocate N c) (relocate_rows N c) x

private theorem relocateConfig_smul {G : Type u} [Group G] (N : ℕ) (c g : G)
    (x : WeightedConfig G) : relocateConfig N c (g • x) = g • relocateConfig N c x := by
  change pushConfig (relocate N c) (relocate_rows N c)
      (pushConfig (leftVertices g).toEmbedding (fun _ _ h => h) x) =
    pushConfig (leftVertices g).toEmbedding (fun _ _ h => h)
      (pushConfig (relocate N c) (relocate_rows N c) x)
  rw (config := { transparency := .default }) [pushConfig_comp, pushConfig_comp]
  apply pushConfig_congr
  rintro ⟨i, a⟩ _
  exact Prod.ext rfl (mul_assoc _ _ _)

private theorem relocateConfig_proj_eq {G : Type u} [Group G]
    (s : G →* G) (hs : Injective s) (c : G) (x : WeightedConfig G)
    (h : ∀ a ∈ support x.weight, s a.2 = c * a.2 * c⁻¹) :
    cubeProj (relocateConfig 0 c⁻¹ x) = baseMap s hs (cubeProj x) := by
  rw [baseMap_proj, ← cubeProj_covering.map_smul c (e := relocateConfig 0 c⁻¹ x)]
  change cubeProj (pushConfig (leftVertices c).toEmbedding (fun _ _ h => h)
    (pushConfig (relocate 0 c⁻¹) (relocate_rows 0 c⁻¹) x)) =
    cubeProj (pushConfig (labelEmbedding ⟨s, hs⟩) (fun _ _ h => h) x)
  rw (config := { transparency := .default }) [pushConfig_comp]
  apply congrArg cubeProj
  apply pushConfig_congr
  rintro ⟨i, a⟩ ha
  exact Prod.ext rfl ((mul_assoc c a c⁻¹).symm.trans (h (i, a) ha).symm)


private noncomputable def relocateShape {G : Type u} [Group G] (N : ℕ) (c : G)
    (A : CubeShape G) : CubeShape G where
  vertices := A.vertices.map (relocate N c)
  rows := by
    intro a ha b hb he
    have ha' : a ∈ A.vertices.map (relocate N c) := ha
    have hb' : b ∈ A.vertices.map (relocate N c) := hb
    obtain ⟨a, hA, rfl⟩ := Finset.mem_map.mp ha'
    obtain ⟨b, hB, rfl⟩ := Finset.mem_map.mp hb'
    exact congrArg (relocate N c) (A.rows hA hB (relocate_rows N c _ _ he))
  anchor := relocate N c A.anchor
  anchor_mem := Finset.mem_map.mpr ⟨_, A.anchor_mem, rfl⟩

private noncomputable def relocateDomain {G : Type u} [Group G] (N : ℕ) (c : G)
    (A : CubeShape G) (x : A.Domain) : (relocateShape N c A).Domain := by
  let y := relocateConfig N c (A.config x)
  refine ⟨y.weight, ?_, ?_, y.bounds⟩
  · intro a ha
    by_contra! hz
    change a ∈ support (pushConfig (relocate N c) (relocate_rows N c) (A.config x)).weight at hz
    rw [support_pushConfig] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    have hb' : b ∈ A.vertices := by
      by_contra! h
      exact hb (x.property.1 _ h)
    exact ha (Finset.mem_map.mpr ⟨b, hb', rfl⟩)
  · exact (pushConfig_apply (relocate N c) (relocate_rows N c) _ _).trans x.property.2.1

private theorem relocateDomain_config {G : Type u} [Group G] (N : ℕ) (c : G)
    (A : CubeShape G) (x : A.Domain) :
    (relocateShape N c A).config (relocateDomain N c A x) = relocateConfig N c (A.config x) :=
  WeightedConfig.ext fun _ => rfl

private theorem continuous_relocateDomain {G : Type u} [Group G] (N : ℕ) (c : G)
    (A : CubeShape G) : Continuous (relocateDomain N c A) := by
  apply Continuous.subtype_mk
  exact continuous_weight.comp
    ((continuous_pushConfig (relocate N c) (relocate_rows N c)).comp (continuous_cubeConfig A))

private theorem relocateConfig_zero_one {G : Type u} [Group G] (x : WeightedConfig G) :
    relocateConfig 0 1 x = x := by
  apply WeightedConfig.ext
  rintro ⟨n, a⟩
  have h := pushConfig_apply (relocate 0 (1 : G)) (relocate_rows 0 1) x (n, a)
  change (relocateConfig 0 1 x).weight (n + 0, a * 1) = _ at h
  simpa only [Nat.add_zero, mul_one] using h

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology Metric
open scoped unitInterval

universe u

private theorem compact_chart_cover {G : Type u} [Group G] (K : Set (CubeBase G))
    (hK : IsCompact K) :
    ∃ J : Finset (Σ n, BaseCell (G := G) n),
      ∀ p ∈ K, ∃ j ∈ J, p ∈ j.2.charMap '' closedBall 0 1 := by
  letI : CWComplex (univ : Set (CubeBase G)) := cubeBaseCW_checked G
  have hfinite := finite_cells_meeting_compact K hK
  refine ⟨hfinite.toFinset, fun p hp => ?_⟩
  have hunion := CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (CubeBase G)))
  have hm : p ∈ ⋃ n, ⋃ j : BaseCell (G := G) n, j.charMap '' ball 0 1 :=
    Eq.mpr (congrArg (fun S : Set (CubeBase G) => p ∈ S) hunion) (mem_univ p)
  obtain ⟨n, j, r, hr, he⟩ := mem_iUnion₂.mp hm
  exact ⟨⟨n, j⟩, hfinite.mem_toFinset.mpr ⟨p, hp, ⟨r, hr, he⟩⟩,
    ⟨r, ball_subset_closedBall hr, he⟩⟩

private def cellUnion {G : Type u} [Group G] (J : Finset (Σ n, BaseCell (G := G) n)) :
    Set (CubeBase G) :=
  ⋃ j : J, j.val.2.charMap '' closedBall 0 1

private def CellUnionDomain {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) :=
  Σ j : J, closedBall (0 : Fin j.val.1 → ℝ) 1

private instance {G : Type u} [Group G] (J : Finset (Σ n, BaseCell (G := G) n)) :
    TopologicalSpace (CellUnionDomain J) :=
  inferInstanceAs (TopologicalSpace (Σ j : J, closedBall (0 : Fin j.val.1 → ℝ) 1))

private theorem compact_cellUnionDomain {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) : CompactSpace (CellUnionDomain J) := by
  change CompactSpace (Σ j : J, closedBall (0 : Fin j.val.1 → ℝ) 1)
  haveI (j : J) : CompactSpace (closedBall (0 : Fin j.val.1 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

private noncomputable def cellUnionProj {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) : CellUnionDomain J → cellUnion J :=
  fun z => ⟨z.1.val.2.charMap z.2.val, mem_iUnion.mpr ⟨z.1, ⟨z.2.val, z.2.property, rfl⟩⟩⟩

private theorem cellUnionProj_quotient {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) : IsQuotientMap (cellUnionProj J) := by
  haveI := compact_cellUnionDomain J
  apply IsQuotientMap.of_surjective_continuous
  · intro z
    obtain ⟨j, r, hr, he⟩ := mem_iUnion.mp z.property
    exact ⟨⟨j, ⟨r, hr⟩⟩, Subtype.ext he⟩
  · apply Continuous.subtype_mk
    apply continuous_sigma_iff.mpr
    intro j
    exact j.val.2.charMap.continuous.comp continuous_subtype_val

private theorem cellUnionProj_continuous_prod {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n))
    (H : I × cellUnion J → CubeBase G)
    (hH : ∀ j : J, Continuous (fun tr : I × closedBall (0 : Fin j.val.1 → ℝ) 1 =>
      H (tr.1, cellUnionProj J ⟨j, tr.2⟩))) : Continuous H := by
  apply (cellUnionProj_quotient J).continuous_lift_prod_right
  let f (z : CellUnionDomain J) : C(I, CubeBase G) :=
    ⟨fun t => H (t, cellUnionProj J z), (hH z.1).comp ((continuous_id).prodMk continuous_const)⟩
  have hf : Continuous f := by
    apply continuous_sigma_iff.mpr
    intro j
    exact (⟨_, (hH j).comp continuous_swap⟩ :
      C((closedBall (0 : Fin j.val.1 → ℝ) 1) × I, CubeBase G)).curry.continuous
  exact (ContinuousMap.continuous_uncurry_of_continuous
    (⟨f, hf⟩ : C(CellUnionDomain J, C(I, CubeBase G)))).comp continuous_swap

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology Metric
open scoped unitInterval
universe u

private noncomputable def chartVertices {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) : Finset (ℕ × G) := by
  classical
  exact J.biUnion fun j => (shapeOf j.2.representative).vertices

private noncomputable def freshRow {G : Type u} [Group G]
    (J : Finset (Σ n, BaseCell (G := G) n)) : ℕ :=
  (chartVertices J).sup Prod.fst + 1

private theorem mem_chartVertices {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (j : J) {a : ℕ × G}
    (ha : a ∈ (shapeOf j.val.2.representative).vertices) : a ∈ chartVertices J := by
  classical
  exact Finset.mem_biUnion.mpr ⟨j.val, j.property, ha⟩

private theorem row_lt_freshRow {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} {a : ℕ × G}
    (ha : a ∈ chartVertices J) : a.1 < freshRow J :=
  Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha)

private noncomputable def chartPoint {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (z : CellUnionDomain J) : WeightedConfig G :=
  z.1.val.2.charConfig z.2.val

private theorem chartPoint_support {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (z : CellUnionDomain J) :
    ∀ a ∈ support (chartPoint z).weight, a ∈ chartVertices J := by
  intro a ha
  apply mem_chartVertices z.1
  by_contra hn
  exact ha ((z.1.val.2.domainMap z.2.val).property.1 a hn)

private theorem relocateConfig_disjoint {G : Type u} [Group G]
    (N : ℕ) (b d : G) (x : WeightedConfig G)
    (hx : ∀ a ∈ support x.weight, a.1 < N) :
    DisjointRows (relocateConfig 0 b x) (relocateConfig N d x) := by
  intro a ha a' ha' he
  change a ∈ support (pushConfig (relocate 0 b) (relocate_rows 0 b) x).weight at ha
  change a' ∈ support (pushConfig (relocate N d) (relocate_rows N d) x).weight at ha'
  rw [support_pushConfig] at ha ha'
  obtain ⟨a, hA, rfl⟩ := ha
  obtain ⟨a', _, rfl⟩ := ha'
  change a.1 + 0 = a'.1 + N at he
  have hlt := hx a hA
  omega

private theorem relocateShape_disjoint {G : Type u} [Group G]
    (N : ℕ) (b d : G) (A : CubeShape G)
    (hA : ∀ a ∈ A.vertices, a.1 < N) :
    ∀ a ∈ (relocateShape 0 b A).vertices,
      ∀ a' ∈ (relocateShape N d A).vertices, a.1 ≠ a'.1 := by
  intro a ha a' ha' he
  change a ∈ A.vertices.map (relocate 0 b) at ha
  change a' ∈ A.vertices.map (relocate N d) at ha'
  obtain ⟨a, hA', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha'
  change a.1 + 0 = a'.1 + N at he
  have hlt := hA a hA'
  omega

end OMA.Mo358601

namespace OMA.Mo358601

open Set Function Topology Metric
open scoped unitInterval
universe u

private noncomputable def chosenChart {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (x : cellUnion J) : CellUnionDomain J :=
  (cellUnionProj_quotient J).surjective.hasRightInverse.choose x

private theorem chosenChart_proj {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (x : cellUnion J) :
    cellUnionProj J (chosenChart x) = x :=
  (cellUnionProj_quotient J).surjective.hasRightInverse.choose_spec x

private noncomputable def chartBlend {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (m n : ℕ) (b d : G)
    (hd : ∀ z : CellUnionDomain J,
      DisjointRows (relocateConfig m b (chartPoint z)) (relocateConfig n d (chartPoint z)))
    (t : I) (z : CellUnionDomain J) : CubeBase G :=
  cubeProj (joinConfig _ _ (hd z) 1 t (Or.inl rfl))

private theorem chartBlend_eq {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (m n : ℕ) (b d : G)
    (hd : ∀ z : CellUnionDomain J,
      DisjointRows (relocateConfig m b (chartPoint z)) (relocateConfig n d (chartPoint z)))
    (t : I) {z w : CellUnionDomain J} (h : cellUnionProj J z = cellUnionProj J w) :
    chartBlend m n b d hd t z = chartBlend m n b d hd t w := by
  have hp : cubeProj (chartPoint z) = cubeProj (chartPoint w) := congrArg Subtype.val h
  obtain ⟨g, hg⟩ := cubeProj_covering.apply_eq_iff_mem_orbit.mp hp
  have h₁ := (congrArg (relocateConfig m b) hg).symm.trans
    (relocateConfig_smul m b g (chartPoint w))
  have h₂ := (congrArg (relocateConfig n d) hg).symm.trans
    (relocateConfig_smul n d g (chartPoint w))
  unfold chartBlend
  generalize hd z = hz
  revert hz
  rw [h₁, h₂]
  intro hz
  rw [joinConfig_smul, cubeProj_covering.map_smul]

private theorem continuous_chartBlend {G : Type u} [Group G]
    {J : Finset (Σ n, BaseCell (G := G) n)} (m n : ℕ) (b d : G)
    (hd : ∀ z : CellUnionDomain J,
      DisjointRows (relocateConfig m b (chartPoint z)) (relocateConfig n d (chartPoint z)))
    (hsh : ∀ j : J, ∀ a ∈ (relocateShape m b (shapeOf j.val.2.representative)).vertices,
      ∀ a' ∈ (relocateShape n d (shapeOf j.val.2.representative)).vertices, a.1 ≠ a'.1) :
    Continuous (fun tx : I × cellUnion J => chartBlend m n b d hd tx.1 (chosenChart tx.2)) := by
  apply cellUnionProj_continuous_prod J
  intro j
  let c := j.val.2
  let A := shapeOf c.representative
  have hparam := c.continuous_domainMap.comp (continuous_subtype_val.comp
    (continuous_snd : Continuous (Prod.snd : I × closedBall (0 : Fin j.val.1 → ℝ) 1 → _)))
  apply Continuous.congr (cubeProj_open.continuous.comp
    (continuous_join_on_charts (relocateShape m b A) (relocateShape n d A)
      (hsh j)
      (fun tr => relocateDomain m b A (c.domainMap tr.2.val))
      (fun tr => relocateDomain n d A (c.domainMap tr.2.val)) Prod.fst
      ((continuous_relocateDomain m b A).comp hparam)
      ((continuous_relocateDomain n d A).comp hparam) continuous_fst
      (fun tr => by simpa only [relocateDomain_config, chartPoint, BaseCell.charConfig] using hd ⟨j, tr.2⟩)))
  intro tr
  simp only [Function.comp_apply]
  rw [chartBlend_eq m n b d hd tr.1 (chosenChart_proj (cellUnionProj J ⟨j, tr.2⟩))]
  simp only [chartBlend, chartPoint, BaseCell.charConfig, relocateDomain_config]
  rfl

end OMA.Mo358601
namespace OMA.Mo358601

open Set Function Topology
open scoped unitInterval
universe u

private theorem compact_homotopies_of_local_conjugacy {G : Type u} [Group G]
    (s : G →* G) (hs : Injective s)
    (hl : ∀ S : Finset G, ∃ c : G, ∀ a ∈ S, s a = c * a * c⁻¹)
    (K : Set (CubeBase G)) (hK : IsCompact K) :
    ContinuousMap.Homotopic ((baseMap s hs).comp (inclusionMap K)) (inclusionMap K) := by
  classical
  obtain ⟨J, hJ⟩ := compact_chart_cover K hK
  let V := chartVertices J
  obtain ⟨c, hc⟩ := hl (V.image Prod.snd)
  let N := freshRow J
  let chartDisjoint (b d : G) (z : CellUnionDomain J) :=
    relocateConfig_disjoint N b d (chartPoint z)
      (fun a ha => row_lt_freshRow (chartPoint_support z a ha))
  let shapeDisjoint (b d : G) (j : J) :=
    relocateShape_disjoint N b d (shapeOf j.val.2.representative)
      (fun a ha => row_lt_freshRow (mem_chartVertices j ha))
  let A (b : G) : C(I × cellUnion J, CubeBase G) :=
    ⟨fun tx => chartBlend 0 N b c⁻¹ (chartDisjoint b c⁻¹) tx.1 (chosenChart tx.2),
      continuous_chartBlend 0 N b c⁻¹ (chartDisjoint b c⁻¹) (shapeDisjoint b c⁻¹)⟩
  let reversedDisjoint (b : G) (z : CellUnionDomain J) := (chartDisjoint b c⁻¹ z).symm
  let B (b : G) : C(I × cellUnion J, CubeBase G) :=
    ⟨fun tx => chartBlend N 0 c⁻¹ b (reversedDisjoint b) tx.1 (chosenChart tx.2),
      continuous_chartBlend N 0 c⁻¹ b (reversedDisjoint b) (fun j a ha a' ha' he =>
        shapeDisjoint b c⁻¹ j a' ha' a ha he.symm)⟩
  let E (f : C(I × cellUnion J, CubeBase G)) (t : I) : C(cellUnion J, CubeBase G) :=
    ⟨fun x => f (t, x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H (f : C(I × cellUnion J, CubeBase G)) : ContinuousMap.Homotopy (E f 0) (E f 1) :=
    ⟨f, fun _ => rfl, fun _ => rfl⟩
  have hend (b : G) : E (A b) 1 = E (B b) 1 := by
    ext x
    let z := chosenChart x
    exact congrArg cubeProj (joinConfig_swap
      (relocateConfig 0 b (chartPoint z)) (relocateConfig N c⁻¹ (chartPoint z))
      (chartDisjoint b c⁻¹ z) 1 1 (Or.inl rfl))
  have hstart (b : G) : E (B b) 0 = E (B 1) 0 := by
    ext x
    simp only [E, B, ContinuousMap.coe_mk, chartBlend, joinConfig_left]
  have htrans : ContinuousMap.Homotopy (E (A c⁻¹) 0) (E (A 1) 0) := by
    have F := H (A c⁻¹)
    have R := (H (B c⁻¹)).symm
    have S := H (B 1)
    have T := (H (A 1)).symm
    rw [← hend c⁻¹, hstart c⁻¹] at R
    rw [← hend 1] at S
    exact ((F.trans R).trans S).trans T
  have hsub : K ⊆ cellUnion J := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := hJ x hx
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  let inc : C(K, cellUnion J) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have ha (x : cellUnion J) (b : G) :
      E (A b) 0 x = cubeProj (relocateConfig 0 b (chartPoint (chosenChart x))) := by
    let z := chosenChart x
    exact congrArg cubeProj (joinConfig_left
      (relocateConfig 0 b (chartPoint z)) (relocateConfig N c⁻¹ (chartPoint z))
      (chartDisjoint b c⁻¹ z))
  have hp (x : cellUnion J) : cubeProj (chartPoint (chosenChart x)) = x.val :=
    congrArg Subtype.val (chosenChart_proj x)
  have hleft : (E (A c⁻¹) 0).comp inc = (baseMap s hs).comp (inclusionMap K) := by
    ext x
    change E (A c⁻¹) 0 (inc x) = baseMap s hs x.val
    have hconj : ∀ a ∈ support (chartPoint (chosenChart (inc x))).weight,
        s a.2 = c * a.2 * c⁻¹ :=
      fun a ha' => hc a.2 (Finset.mem_image.mpr ⟨a, chartPoint_support _ a ha', rfl⟩)
    rw [ha, relocateConfig_proj_eq s hs c _ hconj, hp]
    rfl
  have hright : (E (A 1) 0).comp inc = inclusionMap K := by
    ext x
    change E (A 1) 0 (inc x) = x.val
    rw [ha, relocateConfig_zero_one, hp]
    rfl
  rw [← hleft, ← hright]
  exact ⟨htrans.compContinuousMap inc⟩

end OMA.Mo358601

open OMA.Mo358601 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358601.main) := by
  intro h
  let G := ULift finitaryPerm
  let s : G →* G := liftedFinitaryShift
  have hs : Function.Injective s := liftedFinitaryShift_injective
  let B := CubeBase G
  letI : Topology.CWComplex (Set.univ : Set B) := cubeBaseCW_checked G
  let f : C(B, B) := baseMap s hs
  have hc := compact_homotopies_of_local_conjugacy s hs liftedFinitaryShift_locally_inner
  have hweak := h B B f (homologyEquivalence_of_compact_homotopies f hc)
    (homologyEquivalence_of_compact_homotopies _
      (freeLoop_compact_homotopies f hc))
  have hns : ¬ Function.Surjective s := liftedFinitaryShift_not_surjective
  obtain ⟨g, hg⟩ := not_forall.mp hns
  let e : WeightedConfig G := vertex (0, 1)
  let F := configMap ⟨s, hs⟩
  have hF : F e = e := by
    change configMap (⟨s, hs⟩ : G ↪ G) (vertex (0, 1)) = _
    rw [configMap_vertex]
    simp [e]
  exact not_weak_of_covering cubeProj_covering s hF
    (fun x => (baseMap_proj s hs x).symm) (configMap_smul s hs) hg (deckPath g) hweak
