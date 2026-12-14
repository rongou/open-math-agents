import OMAStatements.S_mo_300722

-- Crux: For every d : ℕ, every Y : SymplecticManifold d with connected point space,
-- every Hamiltonian circle action A on Y with at least one free point, and every
-- n : ℕ, let F = {x : Y.Point | A.act (1 / ((n + 2 : ℕ) : ℝ)) x = x}.
-- Then the complement of F is dense and for every x ∈ F and every open neighborhood
-- W of x there is an open neighborhood B of x contained in W such that B ∖ F is
-- preconnected.

open scoped Manifold ContDiff Topology BigOperators
open Set Function Filter OMA.S_mo_300722

universe u v

namespace OMA

variable {d : ℕ} {Y : SymplecticManifold.{u} d}

private def periods (A : HamiltonianCircleAction Y) (x : Y.Point) : AddSubgroup ℝ where
  carrier := {t | A.act t x = x}
  zero_mem' := A.act_zero x
  add_mem' := by
    intro s t hs ht
    change A.act (s + t) x = x
    rw [A.act_add, show A.act t x = x from ht]
    exact hs
  neg_mem' := by
    intro t ht
    change A.act (-t) x = x
    calc
      A.act (-t) x = A.act (-t) (A.act t x) := congrArg (A.act (-t)) ht.symm
      _ = x := by rw [← A.act_add, neg_add_cancel, A.act_zero]

private theorem between_no_integer {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ¬ ∃ k : ℤ, t = (k : ℝ) := by
  rintro ⟨k, rfl⟩
  have hk : 0 < k := by exact_mod_cast ht
  have hk' : k < 1 := by exact_mod_cast ht'
  omega

private theorem nonfree_iff_period (A : HamiltonianCircleAction Y) (x : Y.Point) :
    ¬ FreeAt A x ↔ ∃ n : ℕ, 2 ≤ n ∧ 1 / (n : ℝ) ∈ periods A x := by
  constructor
  · intro hnfree
    let S := periods A x
    have hS : IsClosed (S : Set ℝ) :=
      isClosed_eq (A.smoothAct.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const
    rcases S.dense_or_cyclic with hd | ⟨a, ha⟩
    · refine ⟨2, le_rfl, ?_⟩
      change 1 / ((2 : ℕ) : ℝ) ∈ (S : Set ℝ)
      rw [← hS.closure_eq]
      exact hd _
    · rw [← AddSubgroup.zmultiples_eq_closure] at ha
      let b := |a|
      have hb : S = AddSubgroup.zmultiples b := by
        by_cases hp : 0 ≤ a
        · simpa [b, abs_of_nonneg hp] using ha
        · simpa [b, abs_of_neg (lt_of_not_ge hp), AddSubgroup.zmultiples_neg] using ha
      have h1 : (1 : ℝ) ∈ S := A.act_one x
      rw [hb, AddSubgroup.mem_zmultiples_iff] at h1
      obtain ⟨k, hk⟩ := h1
      rw [zsmul_eq_mul] at hk
      have hb0 : 0 ≤ b := abs_nonneg _
      have hk0 : 0 < k := by
        by_contra! h
        have h' : (k : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hb0]
      have hk2 : 2 ≤ k := by
        by_contra! hh
        have hko : k = 1 := by omega
        have hbo : b = 1 := by simpa [hko] using hk
        apply hnfree
        intro t ht
        have hmem : t ∈ S := ht
        rw [hb, hbo, AddSubgroup.mem_zmultiples_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, by simpa [zsmul_eq_mul] using hi.symm⟩
      have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_nat
      refine ⟨k.toNat, by omega, ?_⟩
      have hn_pos : 0 < (k.toNat : ℝ) := by exact_mod_cast (show 0 < k.toNat by omega)
      have he : 1 / (k.toNat : ℝ) = b := by
        apply (div_eq_iff (ne_of_gt hn_pos)).2
        rw [hk_cast, mul_comm]
        exact hk.symm
      change 1 / (k.toNat : ℝ) ∈ S
      rw [he, hb]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  · rintro ⟨n, hn, ht⟩ hf
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact between_no_integer (by positivity : 0 < 1 / (n : ℝ))
      ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).2 (by linarith))
      (hf _ ht)

private theorem nonfree_iff_period_in_interval (A : HamiltonianCircleAction Y) (x : Y.Point) :
    ¬ FreeAt A x ↔ ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4), A.act t x = x := by
  constructor
  · intro hx
    obtain ⟨n, hn, ht⟩ := (nonfree_iff_period A x).mp hx
    let k := n / 2
    have hk₁ : n ≤ 4 * k := by dsimp [k]; omega
    have hk₂ : 4 * k ≤ 3 * n := by dsimp [k]; omega
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk₁' : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hk₁
    have hk₂' : 4 * (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hk₂
    refine ⟨(k : ℝ) / (n : ℝ), ⟨?_, ?_⟩, ?_⟩
    · exact (le_div_iff₀ hnp).2 (by linarith)
    · exact (div_le_iff₀ hnp).2 (by linarith)
    · have hmem := (periods A x).nsmul_mem ht k
      change (k : ℝ) / (n : ℝ) ∈ periods A x
      simpa [nsmul_eq_mul, div_eq_mul_inv] using hmem
  · rintro ⟨t, ht, he⟩ hf
    exact between_no_integer (by linarith [ht.1]) (by linarith [ht.2]) (hf t he)

private theorem free_locus_open (A : HamiltonianCircleAction Y) :
    IsOpen {x : Y.Point | FreeAt A x} := by
  apply isClosed_compl_iff.mp
  let K := Icc (1 / 4 : ℝ) (3 / 4)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (K × Y.Point) := {p | A.act p.1.val p.2 = p.2}
  have hS : IsClosed S := isClosed_eq
    (A.smoothAct.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) continuous_snd
  have he : {x : Y.Point | FreeAt A x}ᶜ = Prod.snd '' S := by
    ext x
    change (¬ FreeAt A x) ↔ x ∈ Prod.snd '' S
    rw [nonfree_iff_period_in_interval]
    constructor
    · rintro ⟨t, ht, hs⟩
      exact ⟨(⟨t, ht⟩, x), hs, rfl⟩
    · rintro ⟨⟨⟨t, ht⟩, y⟩, hs, rfl⟩
      exact ⟨t, ht, hs⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace S hS

private theorem connected_avoiding_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [ConnectedSpace X] (F : ℕ → Set X)
    (hF : ∀ i, IsClosed (F i)) (hDense : ∀ i, Dense (F i)ᶜ)
    (hLocal : ∀ i x, x ∈ F i → ∀ W, IsOpen W → x ∈ W →
      ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsPreconnected (B \ F i)) :
    IsConnected (⋂ i, (F i)ᶜ) := by
  let D := ⋂ i, (F i)ᶜ
  have hd : Dense D := dense_iInter_of_isOpen (fun i => (hF i).isOpen_compl) hDense
  refine ⟨hd.nonempty, ?_⟩
  intro U V hU hV hcover hleft hright
  by_contra hdisjoint
  let L := closure (D ∩ U)
  let R := closure (D ∩ V)
  have hunion : (univ : Set X) ⊆ L ∪ R := by
    rw [← hd.closure_eq]
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    rcases hcover hx with hu | hv
    · exact Or.inl (subset_closure ⟨hx, hu⟩)
    · exact Or.inr (subset_closure ⟨hx, hv⟩)
  let C := L ∩ R
  have hC : IsClosed C := isClosed_closure.inter isClosed_closure
  have hCn : C.Nonempty := by
    obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.mp isConnected_univ.isPreconnected L R
      isClosed_closure isClosed_closure hunion
      (hleft.mono fun _ hy => ⟨mem_univ _, subset_closure hy⟩)
      (hright.mono fun _ hy => ⟨mem_univ _, subset_closure hy⟩)
    exact ⟨x, hx⟩
  have hCD : Disjoint C D := by
    apply disjoint_left.2
    intro x hx hxD
    rcases hcover hxD with hxU | hxV
    · obtain ⟨y, hyU, hyD, hyV⟩ := mem_closure_iff.mp hx.2 U hU hxU
      exact hdisjoint ⟨y, hyD, hyU, hyV⟩
    · obtain ⟨y, hyV, hyD, hyU⟩ := mem_closure_iff.mp hx.1 V hV hxV
      exact hdisjoint ⟨y, hyD, hyU, hyV⟩
  letI : Nonempty C := hCn.to_subtype
  letI : LocallyCompactSpace C := hC.locallyCompactSpace
  let E (i : ℕ) : Set C := Subtype.val ⁻¹' F i
  have hE : (⋃ i, E i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hxD := disjoint_left.mp hCD x.property
    simpa [E, D] using hxD
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (hF i).preimage continuous_subtype_val) hE
  obtain ⟨W, hW, hEW⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (E i)))
  have hxW : x.val ∈ W := by
    change x ∈ Subtype.val ⁻¹' W
    rw [hEW]
    exact hx
  have hCW : C ∩ W ⊆ F i := by
    rintro y ⟨hyC, hyW⟩
    have h : (⟨y, hyC⟩ : C) ∈ Subtype.val ⁻¹' W := hyW
    rw [hEW] at h
    have h' : (⟨y, hyC⟩ : C) ∈ E i := interior_subset h
    exact h'
  obtain ⟨B, hB, hxB, hBW, hconn⟩ := hLocal i x.val
    (hCW ⟨x.property, hxW⟩) W hW hxW
  have havoid : ∀ y ∈ D, y ∉ F i := fun y hy => mem_iInter.mp hy i
  have hhitL : ((B \ F i) ∩ L).Nonempty := by
    obtain ⟨y, hyB, hyD, hyU⟩ := mem_closure_iff.mp x.property.1 B hB hxB
    exact ⟨y, ⟨hyB, havoid y hyD⟩, subset_closure ⟨hyD, hyU⟩⟩
  have hhitR : ((B \ F i) ∩ R).Nonempty := by
    obtain ⟨y, hyB, hyD, hyV⟩ := mem_closure_iff.mp x.property.2 B hB hxB
    exact ⟨y, ⟨hyB, havoid y hyD⟩, subset_closure ⟨hyD, hyV⟩⟩
  obtain ⟨y, hy, hyC⟩ := isPreconnected_closed_iff.mp hconn L R
    isClosed_closure isClosed_closure (subset_univ _ |>.trans hunion) hhitL hhitR
  exact hy.2 (hCW ⟨hyC, hBW hy.1⟩)

private theorem linearize_finite_action {G E : Type*} [AddGroup G] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : G → E → E) (p : E) (hfix : ∀ i, f i p = p)
    (hzero : f 0 =ᶠ[𝓝 p] id)
    (hadd : ∀ i j, f (i + j) =ᶠ[𝓝 p] f i ∘ f j)
    (hsmooth : ∀ i, ContDiffAt ℝ 1 (f i) p) :
    ∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧ e p = 0 ∧
      ∀ i : G, (fun y => e (f i y)) =ᶠ[𝓝 p] fun y => fderiv ℝ (f i) p (e y) := by
  classical
  let D (i : G) := fderiv ℝ (f i) p
  have hD₀ : D 0 = ContinuousLinearMap.id ℝ E := hzero.fderiv_eq.trans fderiv_id
  have hD (i j : G) : D (i + j) = (D i).comp (D j) := by
    refine (hadd i j).fderiv_eq.trans ?_
    have hi : DifferentiableAt ℝ (f i) (f j p) := by
      rw [hfix j]
      exact (hsmooth i).differentiableAt one_ne_zero
    rw [fderiv_comp p hi ((hsmooth j).differentiableAt one_ne_zero), hfix j]
  let T (i : G) (y : E) := D (-i) (f i y - p)
  let c := (Fintype.card G : ℝ)⁻¹
  let g (y : E) := c • ∑ i : G, T i y
  have hT (i : G) : HasStrictFDerivAt (T i) (ContinuousLinearMap.id ℝ E) p := by
    have hi := ((hsmooth i).hasStrictFDerivAt one_ne_zero).sub_const p
    have hcomp := (D (-i)).hasStrictFDerivAt.comp p hi
    have he : (D (-i)).comp (D i) = ContinuousLinearMap.id ℝ E := by
      rw [← hD, neg_add_cancel, hD₀]
    rwa [he] at hcomp
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ E) p := by
    have hsum := HasStrictFDerivAt.fun_sum
      (u := (Finset.univ : Finset G)) (fun i _ => hT i)
    have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
    have hnorm :
        c • (∑ _ : G, ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      simp [c, hc]
    change HasStrictFDerivAt (c • fun y => ∑ i : G, T i y)
      (ContinuousLinearMap.id ℝ E) p
    simpa only [hnorm] using hsum.const_smul c
  let L := ContinuousLinearEquiv.refl ℝ E
  let e := hg.toOpenPartialHomeomorph (f' := L) g
  have he (y : E) : e y = g y := rfl
  refine ⟨e, hg.mem_toOpenPartialHomeomorph_source, ?_, ?_⟩
  · simp [he, g, T, hfix]
  · intro j
    have hnear : ∀ᶠ y in 𝓝 p, ∀ i : G, f (i + j) y = f i (f j y) :=
      eventually_all.2 fun i => hadd i j
    filter_upwards [hnear] with y hy
    simp only [he, g, T]
    change c • (∑ i : G, D (-i) (f i (f j y) - p)) =
      D j (c • (∑ i : G, D (-i) (f i y - p)))
    rw [map_smul, map_sum]
    apply congrArg (fun z : E => c • z)
    calc
      (∑ i : G, D (-i) (f i (f j y) - p)) =
          ∑ i : G, D j (D (-(i + j)) (f (i + j) y - p)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hy i, ← ContinuousLinearMap.comp_apply, ← hD, neg_add_rev,
          ← add_assoc, add_neg_cancel, zero_add]
      _ = ∑ i : G, D j (D (-i) (f i y - p)) :=
        Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl)

private theorem fixed_chart {G : Type*} [AddGroup G] [Fintype G]
    (f : G → Y.Point → Y.Point)
    (hzero : ∀ y, f 0 y = y)
    (hadd : ∀ i j y, f (i + j) y = f i (f j y))
    (hs : ∀ i, ContMDiff (Model d) (Model d) ∞ (f i))
    (x : Y.Point) (hx : ∀ i, f i x = x) :
    ∃ e : OpenPartialHomeomorph Y.Point (Coordinates d), x ∈ e.source ∧ e x = 0 ∧
      ∀ᶠ y in 𝓝 x, (∀ i, f i y = y) ↔
        ∀ i, mfderiv (Model d) (Model d) (f i) x (e y) = e y := by
  let a := chartAt (Coordinates d) x
  let p := a x
  let g (i : G) := a ∘ f i ∘ a.symm
  have hxS : x ∈ a.source := mem_chart_source _ _
  have hxT : p ∈ a.target := a.map_source hxS
  have hap : a.symm p = x := a.left_inv hxS
  have hgfix (i : G) : g i p = p := by simp [g, hap, hx, p]
  have hRange : range (Model d) = (univ : Set (Coordinates d)) := by
    simp [Model, modelWithCornersSelf_coe]
  have hcont (i : G) : ContDiffAt ℝ 1 (g i) p := by
    have h := ((contMDiffAt_iff (I := Model d) (I' := Model d)).1
      ((hs i).contMDiffAt (x := x))).2
    rw [hx i, hRange, contDiffWithinAt_univ] at h
    exact h.of_le (by simp)
  have hgzero : g 0 =ᶠ[𝓝 p] id := by
    filter_upwards [a.open_target.mem_nhds hxT] with y hy
    simpa [g, hzero] using a.right_inv hy
  have hgadd (i j : G) : g (i + j) =ᶠ[𝓝 p] g i ∘ g j := by
    have ht : Tendsto (f j ∘ a.symm) (𝓝 p) (𝓝 x) := by
      have hc := ((hs j).continuous.continuousAt (x := a.symm p)).comp
        (a.continuousAt_symm hxT)
      simpa only [ContinuousAt, comp_apply, hap, hx j] using hc
    filter_upwards [ht.eventually (a.open_source.mem_nhds hxS)] with y hy
    change f j (a.symm y) ∈ a.source at hy
    simp only [g, comp_apply, hadd, a.left_inv hy]
  have hd (i : G) : fderiv ℝ (g i) p = mfderiv (Model d) (Model d) (f i) x := by
    classical
    change _ = (if MDifferentiableAt (Model d) (Model d) (f i) x then
      fderivWithin ℝ _ (range (Model d)) _ else (0 : Coordinates d →L[ℝ] Coordinates d))
    rw [if_pos ((hs i).mdifferentiableAt (by simp)), hRange, fderivWithin_univ,
      writtenInExtChartAt, hx i]
    rfl
  obtain ⟨b, hb, hb0, heq⟩ := linearize_finite_action g p hgfix hgzero hgadd hcont
  let e := a.trans b
  have he : x ∈ e.source := ⟨hxS, hb⟩
  refine ⟨e, he, hb0, ?_⟩
  have hnear (i : G) : ∀ᶠ y in 𝓝 x, e (f i y) = (fderiv ℝ (g i) p) (e y) := by
    have ht : Tendsto a (𝓝 x) (𝓝 p) := a.continuousAt hxS
    filter_upwards [ht.eventually (heq i), a.open_source.mem_nhds hxS] with y hy hyS
    change b (g i (a y)) = (fderiv ℝ (g i) p) (b (a y)) at hy
    change b (a (f i y)) = (fderiv ℝ (g i) p) (b (a y))
    simpa only [g, comp_apply, a.left_inv hyS] using hy
  have hin (i : G) : ∀ᶠ y in 𝓝 x, f i y ∈ e.source := by
    have ht : Tendsto (f i) (𝓝 x) (𝓝 (f i x)) :=
      (hs i).continuous.continuousAt
    rw [hx i] at ht
    exact ht.eventually (e.open_source.mem_nhds he)
  filter_upwards [eventually_all.2 hnear, eventually_all.2 hin, e.open_source.mem_nhds he]
    with y hy hyin hyS
  simp only [← hd]
  exact ⟨fun hf i => (hy i).symm.trans (congrArg e (hf i)),
    fun hD i => e.injOn (hyin i) hyS ((hy i).trans (hD i))⟩

private theorem finite_times (A : HamiltonianCircleAction Y) (n : ℕ) :
    let f (i : ZMod (n + 2)) := A.act ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ))
    (∀ y, f 0 y = y) ∧
      (∀ i j y, f (i + j) y = f i (f j y)) ∧
      (∀ i, ContMDiff (Model d) (Model d) ∞ (f i)) ∧
      ∀ y, (∀ i, f i y = y) ↔ A.act (1 / ((n + 2 : ℕ) : ℝ)) y = y := by
  letI : NeZero (n + 2) := ⟨by omega⟩
  letI : Fact (1 < n + 2) := ⟨by omega⟩
  let N : ℝ := ((n + 2 : ℕ) : ℝ)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hone (k : ℕ) (y : Y.Point) : A.act (k : ℝ) y = y := by
    induction k with
    | zero => simpa using A.act_zero y
    | succ k ih => rw [Nat.cast_succ, A.act_add, A.act_one, ih]
  dsimp only
  refine ⟨fun y => by simpa using A.act_zero y, ?_, ?_, ?_⟩
  · intro i j y
    let k := (i.val + j.val) / (n + 2)
    have hnat : (n + 2) * k + (i + j).val = i.val + j.val := by
      rw [ZMod.val_add]
      exact Nat.div_add_mod _ _
    have hcast : N * (k : ℝ) + ((i + j).val : ℝ) =
        (i.val : ℝ) + (j.val : ℝ) := by
      dsimp [N]
      exact_mod_cast hnat
    have htime : (i.val : ℝ) / N + (j.val : ℝ) / N =
        ((i + j).val : ℝ) / N + (k : ℝ) := by
      field_simp
      linarith
    change A.act (((i + j).val : ℝ) / N) y =
      A.act ((i.val : ℝ) / N) (A.act ((j.val : ℝ) / N) y)
    rw [← A.act_add, htime, A.act_add, hone]
  · intro i
    exact A.smoothAct.comp (contMDiff_const.prodMk contMDiff_id)
  · intro y
    constructor
    · intro hy
      simpa [ZMod.val_one] using hy 1
    · intro hy i
      have hh (k : ℕ) : A.act ((k : ℝ) / N) y = y := by
        induction k with
        | zero => simpa using A.act_zero y
        | succ k ih =>
          rw [Nat.cast_succ, add_div, A.act_add,
            show A.act (1 / N) y = y from hy, ih]
      exact hh i.val

private def commonFixedSubmodule {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : G → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {z | ∀ i, D i z = z}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy i
    rw [map_add, hx i, hy i]
  smul_mem' := by
    intro c x hx i
    rw [map_smul, hx i]

private theorem proper_fixed_charts {X E : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Set X}
    (hc : IsClosed F) (hproper : F ≠ univ)
    (hcharts : ∀ x ∈ F, ∃ (e : OpenPartialHomeomorph X E) (S : Submodule ℝ E),
      x ∈ e.source ∧ e x = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ F ↔ e y ∈ S) :
    Dense Fᶜ ∧ ∀ x ∈ F, ∀ (e : OpenPartialHomeomorph X E) (S : Submodule ℝ E),
      x ∈ e.source → (∀ᶠ y in 𝓝 x, y ∈ F ↔ e y ∈ S) → S ≠ ⊤ := by
  -- A chart meeting the interior of the fixed set must have full fixed subspace.
  have htop (x : X) (e : OpenPartialHomeomorph X E) (S : Submodule ℝ E)
      (hS : S = ⊤) (hnear : ∀ᶠ y in 𝓝 x, y ∈ F ↔ e y ∈ S) : x ∈ interior F := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hnear] with y hy
    exact hy.mpr (by simp [hS])
  have hi : IsClosed (interior F) := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    have hxF : x ∈ F := closure_minimal interior_subset hc hx
    obtain ⟨e, S, he, -, hn⟩ := hcharts x hxF
    obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp
      (show {y | y ∈ F ↔ e y ∈ S} ∈ 𝓝 x from hn)
    let V := (U ∩ e.source) ∩ interior F
    have hV : IsOpen V := (ho.inter e.open_source).inter isOpen_interior
    have hVS : V ⊆ e.source := fun _ hy => hy.1.2
    have hVo : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVS
    have hVi : e '' V ⊆ (S : Set E) := by
      rintro z ⟨y, hy, rfl⟩
      exact (hU hy.1.1).mp (interior_subset hy.2)
    obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp hx (U ∩ e.source)
      (ho.inter e.open_source) ⟨hxU, he⟩
    have hnonempty : (interior (S : Set E)).Nonempty :=
      ⟨e y, interior_maximal hVi hVo ⟨y, ⟨hy, hyi⟩, rfl⟩⟩
    exact htop x e S (S.eq_top_of_nonempty_interior' hnonempty) hn
  have hempty : interior F = ∅ := by
    rcases isClopen_iff.mp (show IsClopen (interior F) from ⟨hi, isOpen_interior⟩) with h | h
    · exact h
    · exact (hproper (eq_univ_of_forall fun x => interior_subset (by rw [h]; trivial))).elim
  refine ⟨interior_eq_empty_iff_dense_compl.mp hempty, ?_⟩
  intro x _ e S _ hn hS
  have := htop x e S hS hn
  simpa [hempty] using this

private theorem fixed_submodule_codim {G E : Type*} [AddGroup G] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : G → E →L[ℝ] E) (form : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hD : ∀ i j, D (i + j) = (D i).comp (D j))
    (hω : ∀ i z w, form ![D i z, D i w] = form ![z, w])
    (hnd : ∀ z, (∀ w, form ![z, w] = 0) → z = 0)
    (hproper : commonFixedSubmodule D ≠ ⊤) :
    1 < Module.rank ℝ (E ⧸ commonFixedSubmodule D) := by
  classical
  let S := commonFixedSubmodule D
  let c := (Fintype.card G : ℝ)⁻¹
  -- Averaging projects to the common fixed subspace.
  let P (v : E) := c • ∑ i : G, D i v
  have hP (v : E) : P v ∈ S := by
    intro j
    change D j (c • ∑ i : G, D i v) = c • ∑ i : G, D i v
    rw [map_smul, map_sum]
    apply congrArg (fun w : E => c • w)
    exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => by
      change D j (D i v) = D (j + i) v
      rw [hD, ContinuousLinearMap.comp_apply]
  let L (w : E) := form.toAlternatingMap.toMultilinearMap.toLinearMap ![0, w] 0
  let R (v : E) := form.toAlternatingMap.toMultilinearMap.toLinearMap ![v, 0] 1
  have hL (v w : E) : L w v = form ![v, w] := by
    change form (Function.update ![0, w] 0 v) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have hR (v w : E) : R v w = form ![v, w] := by
    change form (Function.update ![v, 0] 1 w) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have horth (v w : E) (hw : w ∈ S) : form ![v - P v, w] = 0 := by
    rw [← hL, map_sub]
    suffices L w (P v) = L w v by rw [this, sub_self]
    change L w (c • ∑ i : G, D i v) = L w v
    rw [map_smul, map_sum]
    have he (i : G) : L w (D i v) = L w v := by
      simp only [hL]
      simpa only [show D i w = w from hw i] using hω i v w
    simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
    simp [c, hc]
  by_contra! h
  obtain ⟨q, hq⟩ := rank_le_one_iff.mp h
  obtain ⟨v, hv⟩ := S.mkQ_surjective q
  have hzero (w : E) : S.mkQ w = 0 ↔ w ∈ S :=
    Submodule.Quotient.mk_eq_zero S
  let z := v - P v
  have hzq : S.mkQ z = q := by
    change S.mkQ (v - P v) = q
    rw [map_sub, hv, (hzero _).2 (hP v), sub_zero]
  have hz : z = 0 := by
    apply hnd
    intro w
    obtain ⟨a, ha⟩ := hq (S.mkQ w)
    have hw : w - a • z ∈ S := (hzero _).1 (by
      rw [map_sub, map_smul, hzq, ha, sub_self])
    have ho : form ![z, w - a • z] = 0 := horth v _ hw
    have haa : form ![z, z] = 0 :=
      form.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
    rw [← hR, map_sub, map_smul, hR, hR, haa, smul_zero, sub_zero] at ho
    exact ho
  have hq0 : q = 0 := by simpa [hz] using hzq.symm
  apply hproper
  apply Submodule.eq_top_iff'.mpr
  intro w
  obtain ⟨a, ha⟩ := hq (S.mkQ w)
  exact (hzero _).1 (by simpa [hq0] using ha.symm)

private theorem preconnected_ball_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : 1 < Module.rank ℝ (E ⧸ S))
    {r : ℝ} (hr : 0 < r) : IsPreconnected (Metric.ball (0 : E) r \ (S : Set E)) := by
  let b := OpenPartialHomeomorph.univBall (0 : E) r
  have hsource (z : E) : z ∈ b.source := by simp [b]
  have htarget : b.target = Metric.ball (0 : E) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have hb (z : E) : b z ∈ S ↔ z ∈ S := by
    unfold b OpenPartialHomeomorph.univBall
    rw [dif_pos hr]
    change r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) + 0 ∈ S ↔ z ∈ S
    rw [add_zero, S.smul_mem_iff hr.ne', S.smul_mem_iff (inv_ne_zero (Real.sqrt_ne_zero'.mpr
      (by positivity)))]
  have heq : b '' (S : Set E)ᶜ = Metric.ball (0 : E) r \ (S : Set E) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨htarget ▸ b.map_source (hsource z), fun h => hz ((hb z).mp h)⟩
    · rintro ⟨hy, hn⟩
      have hy' : y ∈ b.target := htarget.symm ▸ hy
      refine ⟨b.symm y, ?_, b.right_inv hy'⟩
      intro h
      exact hn (b.right_inv hy' ▸ (hb _).mpr h)
  rw [← heq]
  exact (isPathConnected_compl_of_one_lt_codim hS).isConnected.isPreconnected.image b
    (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn

private theorem fixed_chart_complement {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F W : Set X} {x : X}
    (hW : IsOpen W) (hxW : x ∈ W) (e : OpenPartialHomeomorph X E)
    (S : Submodule ℝ E) (he : x ∈ e.source) (he0 : e x = 0)
    (hnear : ∀ᶠ y in 𝓝 x, y ∈ F ↔ e y ∈ S)
    (hcodim : 1 < Module.rank ℝ (E ⧸ S)) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsPreconnected (B \ F) := by
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp
    (show {y | y ∈ F ↔ e y ∈ S} ∈ 𝓝 x from hnear)
  let V := (U ∩ W) ∩ e.source
  have hV : IsOpen V := (ho.inter hW).inter e.open_source
  have hVS : V ⊆ e.source := fun _ hy => hy.2
  have hVo : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVS
  have heV : 0 ∈ e '' V := ⟨x, ⟨⟨hxU, hxW⟩, he⟩, he0⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo 0 heV
  have ht : Metric.ball 0 r ⊆ e.target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hball hz
    exact e.map_source (hVS hy)
  have hv (z : E) (hz : z ∈ Metric.ball 0 r) : e.symm z ∈ V := by
    obtain ⟨y, hy, rfl⟩ := hball hz
    rwa [e.left_inv (hVS hy)]
  let B := e.symm '' Metric.ball 0 r
  have hxB : x ∈ B :=
    ⟨e x, he0.symm ▸ Metric.mem_ball_self hr, e.left_inv he⟩
  refine ⟨B, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball ht, hxB, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hv z hz).1.2
  have hiff (z : E) (hz : z ∈ Metric.ball 0 r) : e.symm z ∈ F ↔ z ∈ S := by
    have h : e.symm z ∈ F ↔ e (e.symm z) ∈ S := hU (hv z hz).1.1
    rwa [e.right_inv (ht hz)] at h
  have hEq : B \ F = e.symm '' (Metric.ball 0 r \ (S : Set E)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, fun h => hy ((hiff z hz).mpr h)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hn ((hiff z hz).mp h)⟩
  rw [hEq]
  exact (preconnected_ball_diff S hcodim hr).image e.symm
    (e.symm.continuousOn.mono fun _ hz => ht hz.1)

private theorem finite_order_fixed_locus (A : HamiltonianCircleAction Y)
    (hY : ConnectedSpace Y.Point) (hfree : ∃ x : Y.Point, FreeAt A x) (n : ℕ) :
    let F : Set Y.Point := {x | A.act (1 / ((n + 2 : ℕ) : ℝ)) x = x}
    Dense Fᶜ ∧
      ∀ x ∈ F, ∀ W, IsOpen W → x ∈ W →
        ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsPreconnected (B \ F) := by
  letI := hY
  letI : NeZero (n + 2) := ⟨by omega⟩
  let t : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
  let F : Set Y.Point := {x | A.act t x = x}
  let f (i : ZMod (n + 2)) := A.act ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ))
  obtain ⟨hf0, hfa, hfs, hff⟩ := finite_times A n
  have hfa' (i j : ZMod (n + 2)) : f (i + j) = f i ∘ f j := funext (hfa i j)
  let D (x : Y.Point) (i : ZMod (n + 2)) : Coordinates d →L[ℝ] Coordinates d :=
    mfderiv (Model d) (Model d) (f i) x
  have hc : IsClosed F := isClosed_eq
    (A.smoothAct.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
  have hp : F ≠ univ := by
    intro h
    obtain ⟨x, hx⟩ := hfree
    have hxF : x ∈ F := by simp [h]
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ n + 2 by omega)
    have ht : t < 1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).2
      (by linarith)
    exact between_no_integer (show 0 < t by dsimp [t]; positivity) ht (hx t hxF)
  have charts (x : Y.Point) (hx : x ∈ F) :
      ∃ e : OpenPartialHomeomorph Y.Point (Coordinates d),
        x ∈ e.source ∧ e x = 0 ∧
          ∀ᶠ y in 𝓝 x, y ∈ F ↔ e y ∈ commonFixedSubmodule (D x) := by
    obtain ⟨e, he, he0, hn⟩ :=
      fixed_chart f hf0 hfa hfs x ((hff x).mpr hx)
    refine ⟨e, he, he0, ?_⟩
    filter_upwards [hn] with y hy
    exact (hff y).symm.trans hy
  obtain ⟨hdense, hproper⟩ := proper_fixed_charts hc hp
    (fun x hx => by
      obtain ⟨e, he, hz, hn⟩ := charts x hx
      exact ⟨e, commonFixedSubmodule (D x), he, hz, hn⟩)
  refine ⟨hdense, ?_⟩
  intro x hx W hW hxW
  obtain ⟨e, he, hz, hn⟩ := charts x hx
  have hfix (i : ZMod (n + 2)) : f i x = x := (hff x).mpr hx i
  have hD (i j : ZMod (n + 2)) : D x (i + j) = (D x i).comp (D x j) := by
    have hm := mfderiv_comp_of_eq ((hfs i).mdifferentiableAt (by simp) (x := x))
      ((hfs j).mdifferentiableAt (by simp) (x := x)) (hfix j)
    change mfderiv (Model d) (Model d) (f i ∘ f j) x =
      (mfderiv (Model d) (Model d) (f i) (f j x)).comp (D x j) at hm
    rw [hfix j] at hm
    change mfderiv (Model d) (Model d) (f (i + j)) x = (D x i).comp (D x j)
    rw [hfa' i j]
    exact hm
  have hω (i : ZMod (n + 2)) (z w : Coordinates d) :
      Y.form x ![D x i z, D x i w] = Y.form x ![z, w] := by
    have hform := A.preservesForm ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ)) x
    change (Y.form (f i x)).compContinuousLinearMap (D x i) = Y.form x at hform
    rw [hfix i] at hform
    have hval := congrArg
      (fun form : Coordinates d [⋀^Fin 2]→L[ℝ] ℝ => form ![z, w]) hform
    change Y.form x (D x i ∘ ![z, w]) = Y.form x ![z, w] at hval
    have heq : D x i ∘ ![z, w] = ![D x i z, D x i w] := by
      funext j
      fin_cases j <;> simp
    exact (congrArg (fun v : Fin 2 → Coordinates d => Y.form x v) heq.symm).trans hval
  have hcodim := fixed_submodule_codim (D x) (Y.form x) hD hω (Y.nondegenerate x)
    (hproper x hx e _ he hn)
  exact fixed_chart_complement hW hxW e _ he hz hn hcodim

private theorem free_locus_connected (A : HamiltonianCircleAction Y)
    (hY : ConnectedSpace Y.Point) (hfree : ∃ x : Y.Point, FreeAt A x) :
    IsConnected {x : Y.Point | FreeAt A x} := by
  letI := hY
  letI : LocallyCompactSpace Y.Point := ChartedSpace.locallyCompactSpace (Coordinates d) Y.Point
  let F (n : ℕ) : Set Y.Point := {x | A.act (1 / ((n + 2 : ℕ) : ℝ)) x = x}
  have hEq : {x : Y.Point | FreeAt A x} = ⋂ n, (F n)ᶜ := by
    ext x
    simp only [mem_iInter, F, mem_compl_iff, mem_setOf_eq]
    rw [← not_iff_not, nonfree_iff_period, not_forall]
    simp only [not_not]
    constructor
    · rintro ⟨n, hn, hx⟩
      refine ⟨n - 2, ?_⟩
      rw [Nat.sub_add_cancel hn]
      exact hx
    · rintro ⟨n, hx⟩
      exact ⟨n + 2, by omega, hx⟩
  rw [hEq]
  refine connected_avoiding_closed F (fun n => ?_)
    (fun n => (finite_order_fixed_locus A hY hfree n).1)
    (fun n => (finite_order_fixed_locus A hY hfree n).2)
  exact isClosed_eq
    (A.smoothAct.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id

variable {m : ℕ}

private theorem restrict_deriv_val (V : TopologicalSpace.Opens Y.Point)
    (x : V) :
    mfderiv (Model d) (Model d) (Subtype.val : V → Y.Point) x =
      ContinuousLinearMap.id ℝ (Coordinates d) := by
  have hx : Nonempty V := ⟨x⟩
  have hmd := (contMDiff_subtype_val (I := Model d) (U := V) (n := ∞)).mdifferentiableAt
    (by simp) (x := x)
  have hc : chartAt (Coordinates d) x =
      (chartAt (Coordinates d) x.val).subtypeRestr hx := by
    rfl
  have ht := mem_chart_target (Coordinates d) x
  have he : writtenInExtChartAt (Model d) (Model d) x (Subtype.val : V → Y.Point) =ᶠ[𝓝
      ((extChartAt (Model d) x) x)] id := by
    filter_upwards [(chartAt (Coordinates d) x).open_target.mem_nhds ht] with z hz
    have hs := (chartAt (Coordinates d) x.val).subtypeRestr_symm_apply hx
      (hc ▸ hz)
    have hzs := (chartAt (Coordinates d) x.val).subtypeRestr_target_subset hx (hc ▸ hz)
    change (chartAt (Coordinates d) x.val) (↑((chartAt (Coordinates d) x).symm z) :
      Y.Point) = z
    rw [hc]
    exact congrArg (chartAt (Coordinates d) x.val) hs |>.trans
      ((chartAt (Coordinates d) x.val).right_inv hzs)
  classical
  change (if MDifferentiableAt (Model d) (Model d) (Subtype.val : V → Y.Point) x then
    fderivWithin ℝ _ (range (Model d)) _ else (0 : Coordinates d →L[ℝ] Coordinates d)) = _
  rw [if_pos hmd, show range (Model d) = univ by simp [Model, modelWithCornersSelf_coe],
    fderivWithin_univ, he.fderiv_eq]
  exact fderiv_id

private theorem restrict_coordinateForm (V : TopologicalSpace.Opens Y.Point) (x : V) :
    let a := chartAt (Coordinates d) x
    let b := chartAt (Coordinates d) x.val
    a.target ⊆ b.target ∧
    EqOn
      (fun z : Coordinates d => (Y.form (a.symm z).val).compContinuousLinearMap
        ((mfderiv (Model d) (Model d) a.symm z).comp
          (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap))
      (fun z : Coordinates d => (Y.form (b.symm z)).compContinuousLinearMap
        ((mfderiv (Model d) (Model d) b.symm z).comp
          (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap))
      a.target := by
  let a := chartAt (Coordinates d) x
  let b := chartAt (Coordinates d) x.val
  have hx : Nonempty V := ⟨x⟩
  have hc : a = b.subtypeRestr hx := rfl
  have hsub : a.target ⊆ b.target := hc ▸ b.subtypeRestr_target_subset hx
  refine ⟨hsub, ?_⟩
  intro z hz
  have h_eq : (Subtype.val : V → Y.Point) ∘ a.symm =ᶠ[𝓝 z] b.symm := by
    filter_upwards [a.open_target.mem_nhds hz] with w hw
    exact b.subtypeRestr_symm_apply hx (hc ▸ hw)
  have h_diff : MDifferentiableAt (Model d) (Model d) a.symm z :=
    mdifferentiableAt_atlas_symm (I := Model d) (chart_mem_atlas _ x) hz
  have heq_deriv : mfderiv (Model d) (Model d) a.symm z =
      mfderiv (Model d) (Model d) b.symm z := by
    have hcomp := mfderiv_comp (I := Model d) (I' := Model d) (I'' := Model d) z
      ((contMDiff_subtype_val (I := Model d) (U := V) (n := ∞)).mdifferentiableAt
        (by simp)) h_diff
    rw [restrict_deriv_val] at hcomp
    have hcomp' : _ = mfderiv (Model d) (Model d) a.symm z :=
      hcomp.trans (ContinuousLinearMap.id_comp _)
    exact hcomp'.symm.trans h_eq.mfderiv_eq
  change (Y.form (a.symm z).val).compContinuousLinearMap _ = _
  rw [show (a.symm z).val = b.symm z from h_eq.self_of_nhds, heq_deriv]
  rfl

private noncomputable def restrictManifold (V : TopologicalSpace.Opens Y.Point) :
    SymplecticManifold.{u} d where
  Point := V
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  charts := inferInstance
  smoothCharts := inferInstance
  form x := Y.form x.val
  nondegenerate x := Y.nondegenerate x.val
  smoothClosed x := by
    obtain ⟨hsub, heq⟩ := restrict_coordinateForm V x
    obtain ⟨hs, hc⟩ := Y.smoothClosed x.val
    refine ⟨(hs.mono hsub).congr heq, ?_⟩
    intro z hz
    have he :
        (chartAt (Coordinates d) x).target =ᶠ[𝓝 z] (chartAt (Coordinates d) x.val).target := by
      filter_upwards [(chartAt (Coordinates d) x).open_target.mem_nhds hz,
        (chartAt (Coordinates d) x.val).open_target.mem_nhds (hsub hz)] with w hw hw'
      exact propext ⟨fun _ => hw', fun _ => hw⟩
    refine (extDerivWithin_congr' heq hz).trans ?_
    change extDerivWithin _ (chartAt (Coordinates d) x).target z = 0
    rw [extDerivWithin, fderivWithin_congr_set he]
    exact hc z (hsub hz)

private theorem restrict_smooth_val (V : TopologicalSpace.Opens Y.Point) :
    ContMDiff (Model d) (Model d) ∞
      (Subtype.val : (restrictManifold V).Point → Y.Point) :=
  contMDiff_subtype_val (U := V)

private theorem free_act (A : HamiltonianCircleAction Y) (t : ℝ) {x : Y.Point}
    (hx : FreeAt A x) : FreeAt A (A.act t x) := by
  intro s hs
  apply hx s
  have he (y : Y.Point) : A.act (-t) (A.act t y) = y := by
    rw [← A.act_add, neg_add_cancel, A.act_zero]
  have hc : A.act s (A.act t x) = A.act t (A.act s x) := by
    rw [← A.act_add, ← A.act_add, add_comm s t]
  rw [hc] at hs
  simpa only [he] using congrArg (A.act (-t)) hs

private theorem restrict_mfderiv {k : ℕ} {X : SymplecticManifold.{v} k}
    (V : TopologicalSpace.Opens Y.Point) {f : X.Point → (restrictManifold V).Point}
    {x : X.Point} (hf : MDifferentiableAt (Model k) (Model d) f x) :
    mfderiv (Model k) (Model d) ((Subtype.val : (restrictManifold V).Point → Y.Point) ∘ f) x =
      mfderiv (Model k) (Model d) f x := by
  rw [mfderiv_comp x ((restrict_smooth_val V).mdifferentiableAt (by simp)) hf]
  exact (congrArg (fun L => ContinuousLinearMap.comp L
    (mfderiv (Model k) (Model d) f x)) (restrict_deriv_val V (f x))).trans
      (ContinuousLinearMap.id_comp _)

private noncomputable def restrictAction (A : HamiltonianCircleAction Y)
    (V : TopologicalSpace.Opens Y.Point) (hV : ∀ t (x : V), A.act t x.val ∈ V) :
    HamiltonianCircleAction (restrictManifold V) where
  act t x := ⟨A.act t x.val, hV t x⟩
  act_zero x := Subtype.ext (A.act_zero x.val)
  act_add s t x := Subtype.ext (A.act_add s t x.val)
  act_one x := Subtype.ext (A.act_one x.val)
  smoothAct := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    exact A.smoothAct.comp (contMDiff_fst.prodMk
      ((restrict_smooth_val V).comp contMDiff_snd))
  preservesForm t x := by
    let f : (restrictManifold V).Point → (restrictManifold V).Point :=
      fun y => ⟨A.act t y.val, hV t y⟩
    have hs : ContMDiff (Model d) (Model d) ∞ (A.act t) :=
      A.smoothAct.comp (contMDiff_const.prodMk contMDiff_id)
    have hf : ContMDiff (Model d) (Model d) ∞ f :=
      (ContMDiff.subtypeVal_comp_iff V _).mp (hs.comp (restrict_smooth_val V))
    have hcomp := mfderiv_comp (I := Model d) (I' := Model d) (I'' := Model d) x
      (hs.mdifferentiableAt (by simp))
      ((restrict_smooth_val V).mdifferentiableAt (by simp))
    have he := restrict_mfderiv V (hf.mdifferentiableAt (by simp) (x := x))
    change mfderiv (Model d) (Model d)
      (A.act t ∘ (Subtype.val : V → Y.Point)) x =
        mfderiv (Model d) (Model d) f x at he
    change (Y.form (A.act t x.val)).compContinuousLinearMap
      (mfderiv (Model d) (Model d) f x) = Y.form x.val
    have hcomp' : mfderiv (Model d) (Model d) (A.act t ∘ (Subtype.val : V → Y.Point)) x =
        mfderiv (Model d) (Model d) (A.act t) x.val := by
      refine hcomp.trans ?_
      erw [restrict_deriv_val V x]
      exact ContinuousLinearMap.comp_id _
    rw [← he, hcomp']
    exact A.preservesForm t x.val
  hamiltonian x := A.hamiltonian x.val
  smoothHamiltonian := A.smoothHamiltonian.comp (restrict_smooth_val V)
  invariantHamiltonian t x := A.invariantHamiltonian t x.val
  generates x := by
    let f : ℝ → (restrictManifold V).Point := fun t => ⟨A.act t x.val, hV t x⟩
    have hs : ContMDiff 𝓘(ℝ) (Model d) ∞ (fun t => A.act t x.val) :=
      A.smoothAct.comp (contMDiff_id.prodMk contMDiff_const)
    have hf : ContMDiff 𝓘(ℝ) (Model d) ∞ f :=
      (ContMDiff.subtypeVal_comp_iff V _).mp hs
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := Model d) (I'' := Model d) (0 : ℝ)
      ((restrict_smooth_val V).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    have hgen : mfderiv 𝓘(ℝ) (Model d) f (0 : ℝ) =
        mfderiv 𝓘(ℝ) (Model d) (fun t => A.act t x.val) (0 : ℝ) := by
      rw [restrict_deriv_val V (f 0)] at hcomp
      exact (hcomp.trans (ContinuousLinearMap.id_comp _)).symm
    have hham := mfderiv_comp (I := Model d) (I' := Model d) (I'' := 𝓘(ℝ)) x
      (A.smoothHamiltonian.mdifferentiableAt (by simp))
      ((restrict_smooth_val V).mdifferentiableAt (by simp))
    intro w
    change Y.form x.val ![mfderiv 𝓘(ℝ) (Model d) f 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1), w] =
      NormedSpace.fromTangentSpace (A.hamiltonian x.val)
        (mfderiv (Model d) 𝓘(ℝ) (A.hamiltonian ∘ (Subtype.val : V → Y.Point)) x w)
    have hham' : mfderiv (Model d) 𝓘(ℝ) (A.hamiltonian ∘ (Subtype.val : V → Y.Point)) x =
        mfderiv (Model d) 𝓘(ℝ) A.hamiltonian x.val := by
      refine hham.trans ?_
      erw [restrict_deriv_val V x]
      exact ContinuousLinearMap.comp_id _
    rw [hgen, hham']
    exact A.generates x.val w

private noncomputable def restrictLevel (A : HamiltonianCircleAction Y)
    (V : TopologicalSpace.Opens Y.Point) (hV : ∀ t (x : V), A.act t x.val ∈ V)
    (c : ℝ) (hc : ∀ x : Level A c, x.val ∈ V) :
    Level (restrictAction A V hV) c ≃ₜ Level A c where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hc x⟩, x.property⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl
  continuous_toFun := by
    change Continuous (fun x : {y : V // A.hamiltonian y.val = c} =>
      (⟨x.val.val, x.property⟩ : Level A c))
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private noncomputable def extendFromOpen (V : TopologicalSpace.Opens Y.Point)
    (F : (restrictManifold V).Point → ℝ) : Y.Point → ℝ :=
  (Subtype.val : V → Y.Point).extend F 0

private theorem extendFromOpen_apply (V : TopologicalSpace.Opens Y.Point)
    (F : (restrictManifold V).Point → ℝ) (x : (restrictManifold V).Point) :
    extendFromOpen V F x.val = F x :=
  Subtype.val_injective.extend_apply _ _ x

private theorem restrict_lift
    (A : HamiltonianCircleAction Y) (V : TopologicalSpace.Opens Y.Point)
    (hV : ∀ t (x : V), A.act t x.val ∈ V) {c : ℝ}
    (hc : ∀ x : Level A c, x.val ∈ V) {M : SymplecticManifold.{v} m}
    {π : Level A c → M.Point} {f : M.Point → ℝ} {F : Y.Point → ℝ} {U : Set Y.Point}
    (h : SmoothInvariantLift A π f F U) :
    SmoothInvariantLift (restrictAction A V hV) (π ∘ restrictLevel A V hV c hc) f
      (F ∘ (Subtype.val : (restrictManifold V).Point → Y.Point)) (Subtype.val ⁻¹' U) := by
  obtain ⟨ho, hs, hi, hl⟩ := h
  refine ⟨ho.preimage continuous_subtype_val,
    hs.comp (restrict_smooth_val V).contMDiffOn ?_, ?_, ?_⟩
  · exact fun _ h => h
  · intro t x hx
    exact hi t x.val hx
  · intro x hx
    exact hl (restrictLevel A V hV c hc x) hx

private theorem extend_lift
    (A : HamiltonianCircleAction Y) (V : TopologicalSpace.Opens Y.Point)
    (hV : ∀ t (x : V), A.act t x.val ∈ V) {c : ℝ}
    (hc : ∀ x : Level A c, x.val ∈ V) {M : SymplecticManifold.{v} m}
    {π : Level A c → M.Point} {f : M.Point → ℝ}
    {F : (restrictManifold V).Point → ℝ} {U : Set (restrictManifold V).Point}
    (h : SmoothInvariantLift (restrictAction A V hV) (π ∘ restrictLevel A V hV c hc)
      f F U) :
    SmoothInvariantLift A π f (extendFromOpen V F) ((Subtype.val : V → Y.Point) '' U) := by
  obtain ⟨ho, hs, hi, hl⟩ := h
  refine ⟨V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U ho, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := V)).mp
    rw [show (fun y : V => extendFromOpen V F y.val) = F from
      funext (extendFromOpen_apply V F)]
    exact hs.contMDiffAt (ho.mem_nhds hx)
  · rintro t _ ⟨x, hx, rfl⟩
    obtain ⟨ht, he⟩ := hi t x hx
    refine ⟨⟨(restrictAction A V hV).act t x, ht, rfl⟩, ?_⟩
    calc
      extendFromOpen V F (A.act t x.val) = F ((restrictAction A V hV).act t x) :=
        extendFromOpen_apply V F ((restrictAction A V hV).act t x)
      _ = F x := he
      _ = extendFromOpen V F x.val := (extendFromOpen_apply V F x).symm
  · intro x hx
    let e := restrictLevel A V hV c hc
    have hx' : (e.symm x).val ∈ U := by
      obtain ⟨y, hy, hey⟩ := hx
      have hye : y = (e.symm x).val := Subtype.ext hey
      exact hye ▸ hy
    calc
      extendFromOpen V F x.val = F (e.symm x).val := extendFromOpen_apply V F (e.symm x).val
      _ = f (π (e (e.symm x))) := hl (e.symm x) hx'
      _ = f (π x) := by rw [e.apply_symm_apply]

private theorem extend_hamiltonianVector (V : TopologicalSpace.Opens Y.Point)
    {F : (restrictManifold V).Point → ℝ} {U : Set (restrictManifold V).Point} (hU : IsOpen U)
    (hF : ContMDiffOn (Model d) 𝓘(ℝ) ∞ F U)
    {x : (restrictManifold V).Point} (hx : x ∈ U) {w : TangentSpace (Model d) x}
    (hw : IsHamiltonianVector (restrictManifold V) F x w) :
    IsHamiltonianVector Y (extendFromOpen V F) x.val w := by
  have hdiff : ContMDiffAt (Model d) 𝓘(ℝ) ∞ (extendFromOpen V F) x.val := by
    apply (contMDiffAt_subtype_iff (U := V)).mp
    rw [show (fun y : V => extendFromOpen V F y.val) = F from
      funext (extendFromOpen_apply V F)]
    exact hF.contMDiffAt (hU.mem_nhds hx)
  have hcomp := mfderiv_comp (I := Model d) (I' := Model d) (I'' := 𝓘(ℝ)) x
    (hdiff.mdifferentiableAt (by simp))
    ((restrict_smooth_val V).mdifferentiableAt (by simp))
  have he : (extendFromOpen V F) ∘ (Subtype.val : V → Y.Point) = F :=
    funext (extendFromOpen_apply V F)
  have hcomp' : mfderiv (Model d) 𝓘(ℝ) F x =
      mfderiv (Model d) 𝓘(ℝ) (extendFromOpen V F) x.val := by
    refine (mfderiv_congr he).symm.trans (hcomp.trans ?_)
    erw [restrict_deriv_val V x]
    exact ContinuousLinearMap.comp_id _
  intro v
  change Y.form x.val ![w, v] = _
  rw [show extendFromOpen V F x.val = F x from extendFromOpen_apply V F x]
  exact (hw v).trans (congrArg (fun L => NormedSpace.fromTangentSpace (F x) (L v)) hcomp')

private theorem restrict_reduction
    (A : HamiltonianCircleAction Y) (V : TopologicalSpace.Opens Y.Point)
    (hV : ∀ t (x : V), A.act t x.val ∈ V) {c : ℝ}
    (hc : ∀ x : Level A c, x.val ∈ V) {M : SymplecticManifold.{v} m}
    (h : IsSymplecticReduction A c M) :
    IsSymplecticReduction (restrictAction A V hV) c M := by
  obtain ⟨⟨x₀⟩, π, hπ, horbit, hsmooth, hform⟩ := h
  let e := restrictLevel A V hV c hc
  refine ⟨⟨e.symm x₀⟩, π ∘ e, hπ.comp e.isQuotientMap, ?_, ?_, ?_⟩
  · intro x y
    change π (e x) = π (e y) ↔ ∃ t, (restrictAction A V hV).act t x.val = y.val
    rw [horbit]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩,
      fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩⟩
  · intro f
    constructor
    · intro hf x
      obtain ⟨U, F, hx, hF⟩ := (hsmooth f).mp hf (e x)
      exact ⟨Subtype.val ⁻¹' U, F ∘ Subtype.val, hx, restrict_lift A V hV hc hF⟩
    · intro hloc
      apply (hsmooth f).mpr
      intro x
      obtain ⟨U, F, hx, hF⟩ := hloc (e.symm x)
      exact ⟨Subtype.val '' U, extendFromOpen V F, ⟨(e.symm x).val, hx, rfl⟩,
        extend_lift A V hV hc hF⟩
  · intro f g F G U hF hG x hx w z w' z' hw hz hw' hz'
    exact hform f g (extendFromOpen V F) (extendFromOpen V G) (Subtype.val '' U)
      (extend_lift A V hV hc hF) (extend_lift A V hV hc hG) (e x)
      ⟨x.val, hx, rfl⟩ w z w' z'
      (extend_hamiltonianVector V hF.1 hF.2.1 hx hw)
      (extend_hamiltonianVector V hG.1 hG.2.1 hx hz) hw' hz'


end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_300722.main := by
  intro n M₁ M₂ _ _ Y A hY c₁ c₂ h₁ h₂ hr₁ hr₂
  have hfree : ∃ x : Y.Point, FreeAt A x := by
    obtain ⟨x⟩ := hr₁.1
    exact ⟨x.val, h₁ x⟩
  let V : TopologicalSpace.Opens Y.Point := ⟨{x | FreeAt A x}, free_locus_open A⟩
  have hV : ∀ t (x : V), A.act t x.val ∈ V :=
    fun t x => free_act A t x.property
  refine ⟨restrictManifold V, restrictAction A V hV, ?_, ?_, c₁, c₂,
    restrict_reduction A V hV h₁ hr₁, restrict_reduction A V hV h₂ hr₂⟩
  · exact isConnected_iff_connectedSpace.mp (free_locus_connected A hY hfree)
  · intro x
    right
    intro t ht
    exact x.property t (congrArg Subtype.val ht)
