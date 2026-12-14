import OMAStatements.S_mo_430678

-- Crux: For all topological spaces M and N and compact Hausdorff spaces A,
-- all continuous f : M → N admitting local motion on an open neighborhood
-- of every point of N, all H : C(unitInterval × A, N) and all g : C(A, M)
-- with ∀ a, f (g a) = H (0, a), there is L : C(unitInterval × A, M) with
-- (∀ t a, f (L (t, a)) = H (t, a)), (∀ a, L (0, a) = g a), and
-- ∀ a, (∀ t, H (t, a) = H (0, a)) → ∀ t, L (t, a) = g a.
-- Local motion on U is a continuous move : (f ⁻¹' U) × U → M with
-- ∀ p y, f (move (p, y)) = y and ∀ p, move (p, ⟨f p, p.property⟩) = p.

open OMA.S_mo_430678
open Set Topology TopologicalSpace unitInterval CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology BigOperators

universe u v

namespace OMA.FibrationProof

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

private structure LocalMotion (f : C(M, N)) (U : Opens N) where
  move : C(({p : M // f p ∈ U}) × U, M)
  proj (p : {p : M // f p ∈ U}) (y : U) : f (move (p, y)) = y
  fixed (p : {p : M // f p ∈ U}) : move (p, ⟨f p, p.property⟩) = p

private def HasMotion (f : C(M, N)) : Prop :=
  ∀ x : N, ∃ U : Opens N, x ∈ U ∧ Nonempty (LocalMotion f U)

private theorem smooth_hasMotion {m n : ℕ} [ChartedSpace (Euclidean m) M]
    [ChartedSpace (Euclidean n) N] {f : C(M, N)}
    (hf : IsSmoothFibration (m := m) (n := n) f) : HasMotion f := by
  intro x
  obtain ⟨U, hx, d, F, tF, cF, hF, e, he⟩ := hf.2.2 x
  letI := tF
  letI := cF
  haveI := hF
  let V : Opens M := ⟨f ⁻¹' (U : Set N), U.isOpen.preimage f.continuous⟩
  let E : V ≃ₜ (U × F) := e.toHomeomorph
  have hE (p : V) : (E p).1.val = f p.val := he p
  let move : C(V × U, M) :=
    ⟨fun p => (E.symm (p.2, (E p.1).2)).val,
      continuous_subtype_val.comp
        (E.symm.continuous.comp (continuous_snd.prodMk
          (continuous_snd.comp (E.continuous.comp continuous_fst))))⟩
  refine ⟨U, hx, ⟨⟨move, ?_, ?_⟩⟩⟩
  · intro p y
    change f (E.symm (y, (E p).2)).val = y.val
    rw [← hE, E.apply_symm_apply]
  · intro p
    have hp : (⟨f p, p.property⟩ : U) = (E p).1 := Subtype.ext (hE p).symm
    change (E.symm (⟨f p, p.property⟩, (E p).2)).val = p.val
    rw [hp, Prod.eta, E.symm_apply_apply]

variable {A : Type v} [TopologicalSpace A]

private theorem motion_step {f : C(M, N)} {U : Opens N} (L : LocalMotion f U)
    (g : C(A, M)) (b : C(A, N)) (K : Set A) (hK : IsClosed K)
    (hin : ∀ a ∈ K, f (g a) ∈ U ∧ b a ∈ U)
    (hout : ∀ a ∉ K, b a = f (g a)) :
    ∃ g' : C(A, M), (∀ a, f (g' a) = b a) ∧
      ∀ a, b a = f (g a) → g' a = g a := by
  classical
  let D : Set A := {a | f (g a) ∈ U ∧ b a ∈ U}
  have hD : IsOpen D :=
    (U.isOpen.preimage (f.continuous.comp g.continuous)).inter
      (U.isOpen.preimage b.continuous)
  let G (a : A) : M :=
    if h : a ∈ D then L.move (⟨g a, h.1⟩, ⟨b a, h.2⟩) else g a
  have hfix (a : A) (h : b a = f (g a)) : G a = g a := by
    dsimp only [G]
    split
    · rename_i ha
      have hy : (⟨b a, ha.2⟩ : U) = ⟨f (g a), ha.1⟩ := Subtype.ext h
      rw [hy, L.fixed]
    · rfl
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro a
    by_cases ha : a ∈ D
    · have hc : ContinuousOn G D := by
        rw [continuousOn_iff_continuous_restrict]
        let gD : C(D, {p : M // f p ∈ U}) :=
          ⟨fun a => ⟨g a, a.2.1⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
        let bD : C(D, U) :=
          ⟨fun a => ⟨b a, a.2.2⟩, (b.continuous.comp continuous_subtype_val).subtype_mk _⟩
        have hfun : D.domRestrict G = fun a : D => L.move (gD a, bD a) := by
          funext a
          exact dif_pos a.2
        rw [hfun]
        exact L.move.continuous.comp (gD.continuous.prodMk bD.continuous)
      exact hc.continuousAt (hD.mem_nhds ha)
    · have hak : a ∉ K := fun hk => ha (hin a hk)
      exact g.continuous.continuousAt.congr
        (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hak)
          fun x hx => (hfix x (hout x hx)).symm)
  refine ⟨⟨G, hG⟩, ?_, hfix⟩
  intro a
  change f (G a) = b a
  dsimp only [G]
  split
  · exact L.proj _ _
  · rename_i ha
    exact (hout a (fun hk => ha (hin a hk))).symm

variable [CompactSpace A] [T2Space A]

/-- Advance through one time block using the partial sums of a subordinate partition. -/
private theorem lift_block {f : C(M, N)} (H : C(I × A, N))
    {s t : I} (hst : s ≤ t) (g : C(A, M)) (hg : ∀ a, f (g a) = H (s, a))
    {ι : Type v} [Fintype ι] (W : ι → Set A) (hW : ∀ j, IsOpen (W j))
    (hcover : univ ⊆ ⋃ j, W j) (U : ι → Opens N) (L : ∀ j, LocalMotion f (U j))
    (hrect : ∀ j, ∀ a ∈ W j, ∀ q ∈ Icc s t, H (q, a) ∈ U j) :
    ∃ g' : C(A, M), (∀ a, f (g' a) = H (t, a)) ∧
      ∀ a, (∀ q ∈ Icc s t, H (q, a) = H (s, a)) → g' a = g a := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hW hcover
  have hsum (a : A) : (∑ j : ι, ρ j a) = 1 :=
    ρ.sum_finsupport' (mem_univ a) (Finset.subset_univ _)
  let weight (J : Finset ι) (a : A) : I :=
    ⟨∑ j ∈ J, ρ j a, Finset.sum_nonneg (fun j _ => ρ.nonneg j a),
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun j _ _ => ρ.nonneg j a)).trans (hsum a).le⟩
  let time (J : Finset ι) (a : A) : I := Set.Icc.convexComb s t (weight J a)
  have hmem (J : Finset ι) (a : A) : time J a ∈ Icc s t :=
    ⟨Set.Icc.le_convexComb hst _, Set.Icc.convexComb_le hst _⟩
  have hcont (J : Finset ι) : Continuous (time J) := by
    apply Continuous.subtype_mk
    have hw : Continuous fun a : A => ∑ j ∈ J, ρ j a :=
      continuous_finset_sum _ fun j _ => (ρ j).continuous
    change Continuous fun a : A =>
      (1 - ∑ j ∈ J, ρ j a) * (s : ℝ) + (∑ j ∈ J, ρ j a) * (t : ℝ)
    fun_prop
  have hz (a : A) : time ∅ a = s := by
    have : weight ∅ a = 0 := Subtype.ext (Finset.sum_empty (f := fun j : ι => ρ j a))
    simp [time, this]
  have ho (a : A) : time Finset.univ a = t := by
    have : weight Finset.univ a = 1 := Subtype.ext (hsum a)
    simp [time, this]
  have build (J : Finset ι) :
      ∃ G : C(A, M), (∀ a, f (G a) = H (time J a, a)) ∧
        ∀ a, (∀ q ∈ Icc s t, H (q, a) = H (s, a)) → G a = g a := by
    induction J using Finset.induction_on with
    | empty => exact ⟨g, fun a => by rw [hz]; exact hg a, fun _ _ => rfl⟩
    | @insert j J hj ih =>
      obtain ⟨G, hG, hconst⟩ := ih
      let b : C(A, N) := ⟨fun a => H (time (insert j J) a, a),
        H.continuous.comp ((hcont _).prodMk continuous_id)⟩
      have hin (a : A) (ha : a ∈ tsupport (ρ j)) :
          f (G a) ∈ U j ∧ b a ∈ U j :=
        ⟨hG a ▸ hrect j a (hρ j ha) _ (hmem J a),
          hrect j a (hρ j ha) _ (hmem _ a)⟩
      have hout (a : A) (ha : a ∉ tsupport (ρ j)) : b a = f (G a) := by
        have hzero : ρ j a = 0 := by
          by_contra hn
          exact ha (subset_closure (show a ∈ Function.support (ρ j) from hn))
        have hw : weight (insert j J) a = weight J a := by
          apply Subtype.ext
          change (∑ k ∈ insert j J, ρ k a) = ∑ k ∈ J, ρ k a
          rw [Finset.sum_insert hj, hzero, zero_add]
        rw [hG]
        change H (time (insert j J) a, a) = H (time J a, a)
        simp only [time, hw]
      obtain ⟨G', hG', hfix⟩ := motion_step (L j) G b _ isClosed_closure hin hout
      refine ⟨G', hG', fun a ha => (hfix a ?_).trans (hconst a ha)⟩
      exact (ha _ (hmem _ a)).trans ((hG a).trans (ha _ (hmem _ a))).symm
  obtain ⟨G, hG, hfix⟩ := build Finset.univ
  exact ⟨G, fun a => ho a ▸ hG a, hfix⟩

private structure TimeBlock (f : C(M, N)) (H : C(I × A, N)) where
  J : Opens I
  ι : Type v
  finite : Fintype ι
  W : ι → Set A
  Wopen : ∀ j, IsOpen (W j)
  cover : univ ⊆ ⋃ j, W j
  U : ι → Opens N
  move : ∀ j, LocalMotion f (U j)
  rect : ∀ j, ∀ a ∈ W j, ∀ s ∈ J, H (s, a) ∈ U j

private theorem time_block_at {f : C(M, N)} (hf : HasMotion f)
    (H : C(I × A, N)) (s : I) :
    ∃ B : TimeBlock f H, s ∈ B.J := by
  classical
  have h (a : A) :
      ∃ (J : Set I) (W : Set A) (U : Opens N),
        IsOpen J ∧ IsOpen W ∧ s ∈ J ∧ a ∈ W ∧ Nonempty (LocalMotion f U) ∧
          ∀ q ∈ J, ∀ b ∈ W, H (q,b) ∈ U := by
    obtain ⟨U, hU, L⟩ := hf (H (s,a))
    obtain ⟨J, W, hJ, hW, hs, ha, hsub⟩ :=
      isOpen_prod_iff.mp (U.isOpen.preimage H.continuous) s a hU
    exact ⟨J, W, U, hJ, hW, hs, ha, L, fun q hq b hb => hsub ⟨hq,hb⟩⟩
  choose J W U hJ hW hs ha L hrect using h
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun a _ => mem_iUnion.mpr ⟨a, ha a⟩)
  let J' : Opens I := ⟨⋂ j : F, J j, isOpen_iInter_of_finite fun j : F => hJ j⟩
  have hF' : univ ⊆ ⋃ j : F, W j := by
    intro a ha
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hF ha)
    obtain ⟨hjF, hjW⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjF⟩, hjW⟩
  exact ⟨⟨J', F, inferInstance, fun j => W j, fun j => hW j, hF', fun j => U j,
    fun j => Classical.choice (L j),
    fun j a ha q hq => hrect j q (mem_iInter.mp hq j) a ha⟩,
    mem_iInter.mpr fun j : F => hs j⟩

private theorem endpoint_lift {f : C(M, N)} (hf : HasMotion f)
    (H : C(I × A, N)) (g : C(A, M)) (hg : ∀ a, f (g a) = H (0, a)) :
    ∃ l : C(A, M), (∀ a, f (l a) = H (1, a)) ∧
      ∀ a, (∀ q, H (q, a) = H (0, a)) → l a = g a := by
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun B : TimeBlock f H => B.J)
      (fun B => B.J.isOpen) (fun s _ => mem_iUnion.mpr (time_block_at hf H s))
  have build (k : ℕ) :
      ∃ l : C(A, M), (∀ a, f (l a) = H (t k, a)) ∧
        ∀ a, (∀ q, H (q, a) = H (0, a)) → l a = g a := by
    induction k with
    | zero => exact ⟨g, fun a => ht0.symm ▸ hg a, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨l, hl, hfix⟩ := ih
      obtain ⟨B, hB⟩ := ht k
      letI := B.finite
      obtain ⟨l', hl', hfix'⟩ := lift_block H (htmono k.le_succ) l hl
        B.W B.Wopen B.cover B.U B.move
        (fun j a ha q hq => B.rect j a ha q (hB hq))
      exact ⟨l', hl', fun a ha =>
        (hfix' a fun q _ => (ha q).trans (ha (t k)).symm).trans (hfix a ha)⟩
  obtain ⟨l, hl, hfix⟩ := build n
  exact ⟨l, fun a => hn n le_rfl ▸ hl a, hfix⟩

private theorem regular_lift {f : C(M, N)} (hf : HasMotion f)
    (H : C(I × A, N)) (g : C(A, M)) (hg : ∀ a, f (g a) = H (0, a)) :
    ∃ L : C(I × A, M), (∀ t a, f (L (t, a)) = H (t, a)) ∧
      (∀ a, L (0, a) = g a) ∧
      ∀ a, (∀ t, H (t, a) = H (0, a)) → ∀ t, L (t, a) = g a := by
  let K : C(I × (I × A), N) := ⟨fun p => H (min p.1 p.2.1, p.2.2), by fun_prop⟩
  let g' : C(I × A, M) := g.comp ContinuousMap.snd
  obtain ⟨L, hL, hfix⟩ := endpoint_lift hf K g' (fun p => by
    change f (g p.2) = H (min 0 p.1, p.2)
    rw [min_eq_left (show (0 : I) ≤ p.1 from bot_le), hg])
  refine ⟨L, ?_, ?_, ?_⟩
  · intro t a
    simpa only [K, ContinuousMap.coe_mk, min_eq_right (show t ≤ (1 : I) from le_top)]
      using hL (t, a)
  · intro a
    apply hfix (0,a)
    intro t
    change H (min t 0, a) = H (min 0 0, a)
    rw [min_eq_right (show (0 : I) ≤ t from bot_le), min_self]
  · intro a ha t
    exact hfix (t,a) fun q => (ha _).trans (ha _).symm

private def HomotopyOver (f : C(M, N)) (k : A → N) (g₀ g₁ : C(A, M)) : Prop :=
  ∃ H : g₀.Homotopy g₁, ∀ t a, f (H (t, a)) = k a

/-- Lift the reversed prefixes of the common projected homotopy. The resulting endpoints
lie over time zero, and at time one the inputs to the endpoint lift agree. -/
private theorem compare_starts [CompactSpace M] [T2Space M] [T2Space N]
    {f : C(M, N)} (hf : HasMotion f) (H : C(I × A, N))
    (L₀ L₁ : C(I × A, M)) (h₀ : ∀ t a, f (L₀ (t, a)) = H (t, a))
    (h₁ : ∀ t a, f (L₁ (t, a)) = H (t, a))
    (he : ∀ a, L₀ (1, a) = L₁ (1, a)) (g₀ g₁ : C(A, M))
    (hstart₀ : ∀ a, L₀ (0, a) = g₀ a) (hstart₁ : ∀ a, L₁ (0, a) = g₁ a) :
    HomotopyOver f (fun a => H (0, a)) g₀ g₁ := by
  let S : Set ((I × A) × M) := {p | f p.2 = H p.1}
  have hS : IsClosed S :=
    isClosed_eq (f.continuous.comp continuous_snd) (H.continuous.comp continuous_fst)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let K : C(I × S, N) := ⟨fun p => H (min (unitInterval.symm p.1) p.2.val.1.1, p.2.val.1.2),
    H.continuous.comp
      (((unitInterval.continuous_symm.comp continuous_fst).min (by fun_prop)).prodMk
        (by fun_prop))⟩
  let g : C(S, M) := ⟨fun p => p.val.2, by fun_prop⟩
  have hg (p : S) : f (g p) = K (0, p) := by
    change f p.val.2 = H (min (unitInterval.symm 0) p.val.1.1, p.val.1.2)
    rw [unitInterval.symm_zero, min_eq_right (show p.val.1.1 ≤ (1 : I) from le_top)]
    exact p.2
  obtain ⟨R, hR, hfix⟩ := endpoint_lift hf K g hg
  let retract (L : C(I × A, M)) (hL : ∀ t a, f (L (t, a)) = H (t, a)) :
      C(I × A, M) :=
    R.comp ⟨fun p => ⟨(p,L p), hL p.1 p.2⟩,
      (continuous_id.prodMk L.continuous).subtype_mk _⟩
  have hproj (L : C(I × A, M)) (hL : ∀ t a, f (L (t,a)) = H (t,a)) (t : I) (a : A) :
      f (retract L hL (t,a)) = H (0,a) := by
    have eq := hR ⟨((t,a), L (t,a)), hL t a⟩
    change f (retract L hL (t,a)) = H (min (unitInterval.symm 1) t, a) at eq
    rw [unitInterval.symm_one, min_eq_left (show (0 : I) ≤ t from bot_le)] at eq
    exact eq
  have hzero (L : C(I × A, M)) (hL : ∀ t a, f (L (t,a)) = H (t,a)) (a : A) :
      retract L hL (0,a) = L (0,a) := by
    apply hfix ⟨((0,a), L (0,a)), hL 0 a⟩
    intro t
    change H (min (unitInterval.symm t) 0, a) = H (min (unitInterval.symm 0) 0, a)
    rw [min_eq_right (show (0 : I) ≤ unitInterval.symm t from bot_le),
      min_eq_right (show (0 : I) ≤ unitInterval.symm 0 from bot_le)]
  let k : C(A, M) := (retract L₀ h₀).comp ⟨fun a => (1,a), by fun_prop⟩
  have hk (a : A) : retract L₁ h₁ (1,a) = k a := by
    change R ⟨((1,a), L₁ (1,a)), _⟩ = R ⟨((1,a), L₀ (1,a)), _⟩
    exact congrArg R (Subtype.ext (congrArg (Prod.mk (1,a)) (he a).symm))
  let F₀ : g₀.Homotopy k := ⟨retract L₀ h₀, fun a => (hzero L₀ h₀ a).trans (hstart₀ a),
    fun _ => rfl⟩
  let F₁ : g₁.Homotopy k := ⟨retract L₁ h₁, fun a => (hzero L₁ h₁ a).trans (hstart₁ a), hk⟩
  refine ⟨F₀.trans F₁.symm, fun t a => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hproj L₀ h₀ _ a
  · rw [ContinuousMap.Homotopy.symm_apply]
    exact hproj L₁ h₁ _ a

private theorem comparison [CompactSpace M] [T2Space M] [T2Space N]
    {f₀ f₁ : C(M, N)} (hf₀ : HasMotion f₀) (hf₁ : HasMotion f₁)
    (H : f₀.Homotopy f₁) :
    ∃ U V : C(M, M), (∀ p, f₁ (U p) = f₀ p) ∧ (∀ p, f₀ (V p) = f₁ p) ∧
      HomotopyOver f₀ f₀ (V.comp U) (ContinuousMap.id M) ∧
      HomotopyOver f₁ f₁ (U.comp V) (ContinuousMap.id M) := by
  obtain ⟨B, hB, hB₀, _⟩ := regular_lift hf₀ H.toContinuousMap (ContinuousMap.id M)
    (fun p => (H.map_zero_left p).symm)
  obtain ⟨D, hD, hD₀, _⟩ := regular_lift hf₁ H.symm.toContinuousMap (ContinuousMap.id M)
    (fun p => (H.symm.map_zero_left p).symm)
  let U : C(M, M) := D.comp ⟨fun p => (1,p), by fun_prop⟩
  let V : C(M, M) := B.comp ⟨fun p => (1,p), by fun_prop⟩
  have hU (p : M) : f₁ (U p) = f₀ p := (hD 1 p).trans (H.symm.map_one_left p)
  have hV (p : M) : f₀ (V p) = f₁ p := (hB 1 p).trans (H.map_one_left p)
  let rev : C(I × M, I × M) := ⟨fun p => (unitInterval.symm p.1, p.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  have hrev₀ (a : M) : rev (0,a) = (1,a) := by
    change (unitInterval.symm 0,a) = (1,a)
    rw [unitInterval.symm_zero]
  have hrev₁ (a : M) : rev (1,a) = (0,a) := by
    change (unitInterval.symm 1,a) = (0,a)
    rw [unitInterval.symm_one]
  refine ⟨U,V,hU,hV,?_,?_⟩
  · have hp (t : I) (a : M) : f₀ ((V.comp (D.comp rev)) (t,a)) = H (t,a) := by
      change f₀ (V (D (unitInterval.symm t,a))) = H (t,a)
      rw [hV, hD]
      change H.symm (unitInterval.symm t,a) = H (t,a)
      rw [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_symm]
    have he (a : M) : (V.comp (D.comp rev)) (1,a) = B (1,a) := by
      change V (D (rev (1,a))) = V a
      rw [hrev₁, hD₀]
      rfl
    have hz (a : M) : (V.comp (D.comp rev)) (0,a) = (V.comp U) a := by
      change V (D (rev (0,a))) = V (D (1,a))
      rw [hrev₀]
    obtain ⟨F,hF⟩ := compare_starts hf₀ H.toContinuousMap _ B hp hB he _ _ hz hB₀
    exact ⟨F, fun t a => (hF t a).trans (H.map_zero_left a)⟩
  · have hp (t : I) (a : M) : f₁ ((U.comp (B.comp rev)) (t,a)) = H.symm (t,a) := by
      change f₁ (U (B (unitInterval.symm t,a))) = H (unitInterval.symm t,a)
      rw [hU, hB]
      rfl
    have he (a : M) : (U.comp (B.comp rev)) (1,a) = D (1,a) := by
      change U (B (rev (1,a))) = U a
      rw [hrev₁, hB₀]
      rfl
    have hz (a : M) : (U.comp (B.comp rev)) (0,a) = (U.comp V) a := by
      change U (B (rev (0,a))) = U (B (1,a))
      rw [hrev₀]
    obtain ⟨F,hF⟩ := compare_starts hf₁ H.symm.toContinuousMap _ D hp hD he _ _ hz hD₀
    exact ⟨F, fun t a => (hF t a).trans (H.symm.map_zero_left a)⟩

section Cohomology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem pull_id (i : ℕ) :
    cohomologyPullback i (ContinuousMap.id X) = LinearMap.id := by
  rw [cohomologyPullback, TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
    LinearMap.dualMap_id]

private theorem pull_comp (i : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    cohomologyPullback i (g.comp f) =
      (cohomologyPullback i f).comp (cohomologyPullback i g) := by
  simp only [cohomologyPullback, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.dualMap_comp_dualMap]

private theorem pull_homotopic (i : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    cohomologyPullback i f = cohomologyPullback i g := by
  obtain ⟨H⟩ := h
  have heq : (realHomology i).map (TopCat.ofHom f) = (realHomology i).map (TopCat.ofHom g) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℝ (ULift.{u} ℝ)) i
  exact congrArg (fun k => k.hom.dualMap) heq

end Cohomology

private def onFiber {f g : C(M, N)} (U : C(M, M)) (hU : ∀ p, g (U p) = f p) (x : N) :
    C(Fiber f x, Fiber g x) :=
  ⟨fun p => ⟨U p, (hU p).trans p.2⟩, (U.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def onPath {f g : C(M, N)} (U : C(M, M)) (hU : ∀ p, g (U p) = f p)
    (γ : C(I, N)) : C(PathPullback f γ, PathPullback g γ) :=
  ⟨fun p => ⟨(p.val.1,U p.val.2), (hU p.val.2).trans p.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (U.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

private theorem pull_natural (i : ℕ) {f g : C(M, N)}
    (U : C(M, M)) (hU : ∀ p, g (U p) = f p) (γ : C(I, N)) (t : I)
    (c : RealCohomology i (PathPullback g γ)) :
    cohomologyPullback i (fiberInclusion f γ t) (cohomologyPullback i (onPath U hU γ) c) =
      cohomologyPullback i (onFiber U hU (γ t)) (cohomologyPullback i (fiberInclusion g γ t) c) := by
  have hs : (onPath U hU γ).comp (fiberInclusion f γ t) =
      (fiberInclusion g γ t).comp (onFiber U hU (γ t)) := by
    apply ContinuousMap.ext
    intro p
    rfl
  rw [← LinearMap.comp_apply, ← pull_comp, hs, pull_comp, LinearMap.comp_apply]

private theorem pull_inverse (i : ℕ) {f g : C(M, N)}
    (U V : C(M, M)) (hU : ∀ p, g (U p) = f p) (hV : ∀ p, f (V p) = g p)
    (h : HomotopyOver f f (V.comp U) (ContinuousMap.id M)) (x : N) :
    (cohomologyPullback i (onFiber U hU x)).comp (cohomologyPullback i (onFiber V hV x)) =
      LinearMap.id := by
  rw [← pull_comp, ← pull_id]
  apply pull_homotopic
  obtain ⟨F, hF⟩ := h
  let T : C(I × Fiber f x, Fiber f x) := ⟨
    fun p => ⟨F (p.1,p.2), (hF p.1 p.2).trans p.2.property⟩,
    (F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact ⟨⟨T, fun p => Subtype.ext (F.map_zero_left p),
    fun p => Subtype.ext (F.map_one_left p)⟩⟩

end OMA.FibrationProof

open OMA.FibrationProof in
theorem OMA.solution : type_of% @OMA.S_mo_430678.main := by
  intro m n M N _ _ _ _ _ _ _ _ _ _ _ _ i f₀ f₁ hf₀ hf₁ h
  obtain ⟨H⟩ := h
  obtain ⟨U, V, hU, hV, hVU, hUV⟩ :=
    comparison (smooth_hasMotion hf₀) (smooth_hasMotion hf₁) H
  let e (x : N) : RealCohomology i (Fiber f₀ x) ≃ₗ[ℝ] RealCohomology i (Fiber f₁ x) :=
    LinearEquiv.ofLinearMap
      (cohomologyPullback i (onFiber V hV x)) (cohomologyPullback i (onFiber U hU x))
      (pull_inverse i V U hV hU hUV x) (pull_inverse i U V hU hV hVU x)
  refine ⟨e, fun γ a b => ⟨?_, ?_⟩⟩
  · rintro ⟨c, ha, hb⟩
    refine ⟨cohomologyPullback i (onPath V hV γ) c, ?_, ?_⟩
    · rw [pull_natural i V hV, ha]
      rfl
    · rw [pull_natural i V hV, hb]
      rfl
  · rintro ⟨c, ha, hb⟩
    refine ⟨cohomologyPullback i (onPath U hU γ) c, ?_, ?_⟩
    · rw [pull_natural i U hU, ha]
      exact (e (γ 0)).symm_apply_apply a
    · rw [pull_natural i U hU, hb]
      exact (e (γ 1)).symm_apply_apply b
