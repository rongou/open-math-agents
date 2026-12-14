import OMAStatements.S_mo_160470

/-
Crux. For all fields k and K, groups H, natural numbers n, coefficient maps
ι : k →+* K, subgroups G and T of GLn n K, equivalences e : G ≃* H × H,
elements p : H, automorphisms θ : algebraicAut ι G, and elements a of the
centralizer of θ, assume that for all z : G the first component of e (a z)
is p * (e z).2 * p⁻¹. If for every z : G belonging to T the second
component of e (θ z) equals (e z).2, and there exists x : G belonging to T
whose first component changes under θ, then θ has no torus-preserving
section. The quotient class of a has no torus-preserving representative.
-/

open OMA.S_mo_160470

private theorem no_section
    {k K H : Type*} [Field k] [Field K] [Group H] {n : ℕ}
    {ι : k →+* K} {G T : Subgroup (GLn n K)}
    (e : G ≃* H × H) (p : H)
    (θ : algebraicAut ι G)
    (a : Subgroup.centralizer ({θ} : Set (algebraicAut ι G)))
    (ha : ∀ z : G, (e (a.val.val z)).1 = p * (e z).2 * p⁻¹)
    (hfix : ∀ z : G, z.val ∈ T → (e (θ.val z)).2 = (e z).2)
    (hnfix : ∃ x : G, x.val ∈ T ∧ (e (θ.val x)).1 ≠ (e x).1) :
    ¬ HasTorusPreservingSection T θ := by
  rintro ⟨s, hs, hpres⟩
  let q := QuotientGroup.mk' (innerCentralizer θ) a
  let c := s q
  have hca : c / a ∈ innerCentralizer θ :=
    QuotientGroup.eq_iff_div_mem.mp (hs q)
  obtain ⟨b, hb⟩ := hca
  have hc : c.val.val = MulAut.conj b * a.val.val := by
    have hh : MulAut.conj b = c.val.val / a.val.val := hb
    rw [hh, div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨x, hx, hne⟩ := hnfix
  have hx' : x ∈ c.val.val '' {z : G | z.val ∈ T} := by
    rw [hpres q]
    exact hx
  obtain ⟨y, hy, hyx⟩ := hx'
  have hcomm : c.val.val (θ.val y) = θ.val (c.val.val y) := by
    have h := Subgroup.mem_centralizer_singleton_iff.mp c.property
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  apply hne
  rw [← hyx, ← hcomm]
  have hform (z : G) :
      (e (c.val.val z)).1 = (e b).1 * (p * (e z).2 * p⁻¹) * (e b).1⁻¹ := by
    rw [hc]
    change (e (b * a.val.val z * b⁻¹)).1 = _
    simp [ha]
  rw [hform, hform, hfix y hy]

open Matrix MvPolynomial
open scoped BigOperators

noncomputable section

variable {k K : Type*} [Field k] [Field K]

private abbrev M₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K

private def blockIndex : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def blockRing (K : Type*) [CommRing K] : M₂ K × M₂ K →+* Matrix (Fin 4) (Fin 4) K :=
  (reindexRingEquiv K blockIndex).toRingHom.comp
    { toFun := fun x => fromBlocks x.1 0 0 x.2
      map_one' := fromBlocks_one
      map_mul' := by
        intro a b
        simp [fromBlocks_multiply]
      map_zero' := by
        ext (i|i) (j|j) <;> rfl
      map_add' := by
        intro a b
        rw [fromBlocks_add]
        simp }

private theorem blockRing_injective (K : Type*) [CommRing K] :
    Function.Injective (blockRing K) := by
  intro a b h
  have h' : fromBlocks a.1 0 0 a.2 = fromBlocks b.1 0 0 b.2 :=
    (reindexRingEquiv K blockIndex).injective h
  exact Prod.ext (congrArg toBlocks₁₁ h') (congrArg toBlocks₂₂ h')

private def blockMap (K : Type*) [Field K] : GLn 2 K × GLn 2 K →* GLn 4 K :=
  (Units.map (blockRing K).toMonoidHom).comp (MulEquiv.prodUnits.symm.toMonoidHom)

private def blockGroup (K : Type*) [Field K] : Subgroup (GLn 4 K) := (blockMap K).range

private def blockEquiv (K : Type*) [Field K] : GLn 2 K × GLn 2 K ≃* blockGroup K :=
  MonoidHom.ofInjective ((Units.map_injective (blockRing_injective K)).comp
    MulEquiv.prodUnits.symm.injective)

private theorem block_entry (a : GLn 2 K × GLn 2 K) (i j : Fin 2 ⊕ Fin 2) :
    (blockMap K a).val (blockIndex i) (blockIndex j) =
      fromBlocks a.1.val 0 0 a.2.val i j := by
  change fromBlocks a.1.val 0 0 a.2.val (blockIndex.symm (blockIndex i))
    (blockIndex.symm (blockIndex j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
private theorem block_det (a : GLn 2 K × GLn 2 K) :
    (blockMap K a).det = a.1.det * a.2.det := by
  apply Units.ext
  change (reindex blockIndex blockIndex (fromBlocks a.1.val 0 0 a.2.val)).det = _
  rw [det_reindex_self, det_fromBlocks_zero₂₁]
  rfl

private def blockOff (i j : Fin 4) : Prop :=
  (∃ a b, i = blockIndex (Sum.inl a) ∧ j = blockIndex (Sum.inr b)) ∨
  (∃ a b, i = blockIndex (Sum.inr a) ∧ j = blockIndex (Sum.inl b))

private theorem mem_blocks (g : GLn 4 K) :
    g ∈ blockGroup K ↔ ∀ i j, blockOff i j → g.val i j = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ i j (⟨b, c, rfl, rfl⟩ | ⟨b, c, rfl, rfl⟩) <;> rw [block_entry] <;> rfl
  · intro h
    let B := g.val.submatrix blockIndex blockIndex
    have h₁₂ : B.toBlocks₁₂ = 0 := by
      ext i j
      exact h _ _ (Or.inl ⟨i, j, rfl, rfl⟩)
    have h₂₁ : B.toBlocks₂₁ = 0 := by
      ext i j
      exact h _ _ (Or.inr ⟨i, j, rfl, rfl⟩)
    have hB : fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ = B := by
      simpa only [h₁₂, h₂₁] using fromBlocks_toBlocks B
    have hd : B.toBlocks₁₁.det * B.toBlocks₂₂.det ≠ 0 := by
      rw [← det_fromBlocks_zero₂₁ _ 0, hB, show B.det = g.val.det from
        det_submatrix_equiv_self blockIndex g.val]
      exact g.det_ne_zero
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hd
    refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ ha, GeneralLinearGroup.mkOfDetNeZero _ hb), ?_⟩
    apply GeneralLinearGroup.ext
    intro i j
    obtain ⟨i, rfl⟩ := blockIndex.surjective i
    obtain ⟨j, rfl⟩ := blockIndex.surjective j
    rw [block_entry]
    exact congrArg (fun m : Matrix _ _ K => m i j) hB

private theorem mem_vanishing {n : ℕ} (ι : k →+* K) (S : Set (GLn n K))
    (p : MvPolynomial (MatrixCoordinates n) k) :
    p ∈ vanishingIdeal ι S ↔ ∀ x ∈ S, eval₂ ι (matrixCoordinates x) p = 0 := by
  simp [OMA.S_mo_160470.vanishingIdeal, RingHom.mem_ker, Subtype.forall]

private theorem defined_of_surjective {n : ℕ} {ι : k →+* K}
    (hι : Function.Surjective ι) (S : Set (GLn n K)) : IsDefinedOver ι S := by
  unfold IsDefinedOver
  ext p
  rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.map ι) (MvPolynomial.map_surjective ι hι)]
  rw [mem_vanishing]
  constructor
  · rintro ⟨r, hr, rfl⟩ x hx
    simpa only [eval_map, eval₂_id] using (mem_vanishing _ _ _).mp hr x hx
  · intro h
    obtain ⟨r, rfl⟩ := MvPolynomial.map_surjective (σ := MatrixCoordinates n) ι hι p
    exact ⟨r, (mem_vanishing _ _ _).mpr (by simpa only [eval_map, eval₂_id] using h), rfl⟩

private theorem entries_closed {n : ℕ} (S : Set (GLn n K)) (P : Fin n → Fin n → Prop)
    (hm : ∀ g : GLn n K, g ∈ S ↔ ∀ i j, P i j → g.val i j = 0) :
    IsZariskiClosed S := by
  intro g hg
  apply (hm g).mpr
  intro i j hij
  have hX : X (some (i, j)) ∈ vanishingIdeal (RingHom.id K) S := by
    rw [mem_vanishing]
    intro x hx
    simpa [matrixCoordinates] using (hm x).mp hx i j hij
  simpa [matrixCoordinates] using hg _ hX

private def diagMap (n : ℕ) (K : Type*) [Field K] : (Fin n → Kˣ) →* GLn n K where
  toFun t :=
    ⟨diagonal (fun i => (t i).val), diagonal (fun i => (t i)⁻¹.val),
      by simp [diagonal_mul_diagonal],
      by simp [diagonal_mul_diagonal]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    exact (diagonal_mul_diagonal' _ _).symm

private def diagGroup (n : ℕ) (K : Type*) [Field K] : Subgroup (GLn n K) := (diagMap n K).range

private theorem diagMap_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (diagMap n K) := by
  intro a b h
  funext i
  apply Units.ext
  simpa [diagMap] using congrArg (fun x : GLn n K => x.val i i) h

private def diagEquiv (n : ℕ) (K : Type*) [Field K] : (Fin n → Kˣ) ≃* diagGroup n K :=
  MonoidHom.ofInjective (diagMap_injective n K)

private theorem mem_diag {n : ℕ} (g : GLn n K) :
    g ∈ diagGroup n K ↔ ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j hij
    exact diagonal_apply_ne _ hij
  · intro h
    have hd : diagonal (fun i => g.val i i) = g.val := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, h i j hij]
    have hp : ∏ i, g.val i i ≠ 0 := by
      rw [← det_diagonal, hd]
      exact g.det_ne_zero
    refine ⟨fun i => Units.mk0 (g.val i i) ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)), ?_⟩
    exact Units.ext hd

private theorem diag_le_blocks : diagGroup 4 K ≤ blockGroup K := by
  intro x hx
  apply (mem_blocks x).mpr
  rintro i j (⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩)
  all_goals
    apply (mem_diag x).mp hx
    intro h
    cases blockIndex.injective h

private theorem regular_of_coordinates {A B σ τ : Type*} {ι : k →+* K}
    {a : A → σ → K} {b : B → τ → K} {f : A → B}
    (h : ∀ i : τ, ∃ q : MvPolynomial σ k, ∀ x : A, eval₂ ι (a x) q = b (f x) i) :
    IsRegular ι a b f := by
  choose q hq using h
  intro p
  refine ⟨bind₁ q p, fun x => ?_⟩
  change eval₂Hom ι (a x) (bind₁ q p) = _
  rw [eval₂Hom_bind₁]
  have he : (fun i => eval₂Hom ι (a x) (q i)) = b (f x) :=
    _root_.funext fun i => hq i x
  rw [he]
  rfl

private theorem regular_of_id {A B σ τ : Type*} {ι : k →+* K}
    {a : A → σ → K} {b : B → τ → K} {f : A → B}
    (hι : Function.Surjective ι) (h : IsRegular (RingHom.id K) a b f) :
    IsRegular ι a b f := by
  intro p
  obtain ⟨q, hq⟩ := h (MvPolynomial.map ι p)
  obtain ⟨r, rfl⟩ := MvPolynomial.map_surjective ι hι q
  exact ⟨r, fun x => by simpa only [eval₂_map, RingHom.id_comp] using hq x⟩

private theorem diag_forward (n : ℕ) (ι : k →+* K) :
    IsRegular ι torusCoordinates (fun x : diagGroup n K => matrixCoordinates x.val)
      (diagEquiv n K) := by
  apply regular_of_coordinates
  intro i
  rcases i with _ | ⟨i,j⟩
  · refine ⟨∏ j : Fin n, X (Sum.inr j), fun t => ?_⟩
    simp only [← coe_eval₂Hom, map_prod, eval₂Hom_X', torusCoordinates, matrixCoordinates]
    have h (t : Fin n → Kˣ) : (diagMap n K t).det = ∏ j, t j := by
      apply Units.ext
      change (diagonal (fun i => (t i).val)).det = _
      simp
    change _ = ((diagMap n K t).det⁻¹).val
    rw [h, ← Finset.prod_inv_distrib, Units.coe_prod]
  · by_cases hij : i = j
    · subst j
      refine ⟨X (Sum.inl i), fun t => ?_⟩
      rw [eval₂_X]
      change (t i).val = diagonal (fun l => (t l).val) i i
      rw [diagonal_apply_eq]
    · refine ⟨0, fun t => ?_⟩
      rw [eval₂_zero]
      exact (diagonal_apply_ne _ hij).symm

private theorem diag_backward (n : ℕ) (ι : k →+* K) :
    IsRegular ι (fun x : diagGroup n K => matrixCoordinates x.val) torusCoordinates
      (diagEquiv n K).symm := by
  apply regular_of_coordinates
  intro i
  rcases i with i | i
  · refine ⟨X (some (i, i)), fun x => ?_⟩
    obtain ⟨t, rfl⟩ := (diagEquiv n K).surjective x
    rw [eval₂_X, MulEquiv.symm_apply_apply]
    exact diagonal_apply_eq _ _
  · refine ⟨X none * ∏ j ∈ Finset.univ.erase i, X (some (j,j)), fun x => ?_⟩
    obtain ⟨t, rfl⟩ := (diagEquiv n K).surjective x
    simp only [MulEquiv.symm_apply_apply, ← coe_eval₂Hom, map_mul, map_prod, eval₂Hom_X',
      matrixCoordinates, torusCoordinates]
    have h : (diagMap n K t).det = ∏ j, t j := by
      apply Units.ext
      change (diagonal (fun i => (t i).val)).det = _
      simp
    change ((diagMap n K t).det⁻¹).val *
      (∏ j ∈ Finset.univ.erase i, diagonal (fun l => (t l).val) j j) = (t i)⁻¹.val
    simp only [h, diagonal_apply_eq]
    rw [← Units.coe_prod, ← Units.val_mul]
    apply congrArg Units.val
    rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)]
    rw [_root_.mul_inv_rev, mul_assoc, mul_comm (t i)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem diag_maximal [CharZero K] {ι : k →+* K} (hι : Function.Surjective ι) :
    IsSplitMaximalTorus ι (blockGroup K) (diagGroup 4 K) := by
  refine ⟨diag_le_blocks, ⟨entries_closed _ (· ≠ ·) mem_diag, defined_of_surjective hι _,
    ⟨4, diagEquiv 4 K, diag_forward 4 ι, diag_backward 4 ι⟩⟩, ?_⟩
  intro U hU hle _
  obtain ⟨r, e, _, _⟩ := hU.2.2
  apply le_antisymm _ hle
  intro x hx
  apply (mem_diag x).mpr
  intro i j hij
  let t : Fin 4 → Kˣ := fun l => if l = i then Units.mk0 (2 : K) (by norm_num) else 1
  let d := diagMap 4 K t
  have hd : d ∈ diagGroup 4 K := ⟨t, rfl⟩
  have hcomm : d * x = x * d := by
    have h : (⟨d, hle hd⟩ : U) * ⟨x, hx⟩ = ⟨x, hx⟩ * ⟨d, hle hd⟩ := by
      apply e.symm.injective
      simp only [map_mul]
      exact mul_comm _ _
    exact congrArg Subtype.val h
  have he := congrArg (fun a : GLn 4 K => a.val i j) hcomm
  change (diagonal (fun l => (t l).val) * x.val) i j =
    (x.val * diagonal (fun l => (t l).val)) i j at he
  rw [diagonal_mul, mul_diagonal] at he
  simp [t, Ne.symm hij] at he
  linear_combination he

private theorem inner_regular {n : ℕ} (G : Subgroup (GLn n K)) {ι : k →+* K}
    (hι : Function.Surjective ι) (a : G) : MulAut.conj a ∈ algebraicAut ι G := by
  have aux (b : G) : IsRegular (RingHom.id K)
      (fun x : G => matrixCoordinates x.val) (fun x : G => matrixCoordinates x.val)
      (MulAut.conj b) := by
    apply regular_of_coordinates
    intro i
    rcases i with _ | ⟨i,j⟩
    · refine ⟨X none, fun x => ?_⟩
      have hd : (b.val * x.val * b.val⁻¹).det = x.val.det := by
        simp
      rw [eval₂_X]
      exact congrArg (fun u : Kˣ => u⁻¹.val) hd.symm
    · refine ⟨∑ l : Fin n, (∑ m : Fin n,
        C (b.val.val i m) * X (some (m,l))) * C (b.val⁻¹.val l j), fun x => ?_⟩
      simp only [← coe_eval₂Hom, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
        RingHom.id_apply, matrixCoordinates]
      change _ = ((b.val.val * x.val.val) * b.val⁻¹.val) i j
      simp only [Matrix.mul_apply]
  exact ⟨regular_of_id hι (aux a), regular_of_id hι (aux a⁻¹)⟩

private abbrev BlockVariables := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

private def values (A B : M₂ K) : BlockVariables → K :=
  Sum.elim (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2)

private def blockDetPoly (K : Type*) [Field K] : MvPolynomial BlockVariables K :=
  (X (Sum.inl (0,0)) * X (Sum.inl (1,1)) - X (Sum.inl (0,1)) * X (Sum.inl (1,0))) *
  (X (Sum.inr (0,0)) * X (Sum.inr (1,1)) - X (Sum.inr (0,1)) * X (Sum.inr (1,0)))

private theorem eval_blockDetPoly (A B : M₂ K) :
    eval (values A B) (blockDetPoly K) = A.det * B.det := by
  simp [blockDetPoly, values, det_fin_two]

-- The inverse determinant is the only coordinate with a denominator.
private theorem clear_denominator (f : MvPolynomial (MatrixCoordinates 4) K) :
    ∃ m : ℕ, ∃ q : MvPolynomial BlockVariables K, ∀ a : GLn 2 K × GLn 2 K,
      eval (values a.1.val a.2.val) q =
        ((blockMap K a).det.val)^m * eval (matrixCoordinates (blockMap K a)) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, C c, fun a => by simp⟩
  | add f g hf hg =>
    obtain ⟨m, q, hq⟩ := hf
    obtain ⟨l, r, hr⟩ := hg
    refine ⟨m + l, q * blockDetPoly K ^ l + r * blockDetPoly K ^ m, fun a => ?_⟩
    simp [hq, hr, eval_blockDetPoly, block_det, Units.val_mul, pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨m, q, hq⟩ := hf
    rcases i with _ | ⟨i,j⟩
    · refine ⟨m+1, q, fun a => ?_⟩
      rw [hq]
      simp only [pow_succ, map_mul, eval_X, matrixCoordinates]
      symm
      calc
        _ = (blockMap K a).det.val ^ m * eval (matrixCoordinates (blockMap K a)) f *
              ((blockMap K a).det.val * ((blockMap K a).det⁻¹).val) := by ring
        _ = _ := by
          rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (blockMap K a).det.ne_zero, mul_one]
    · obtain ⟨i, rfl⟩ := blockIndex.surjective i
      obtain ⟨j, rfl⟩ := blockIndex.surjective j
      rcases i with i | i <;> rcases j with j | j
      · refine ⟨m, q * X (Sum.inl (i,j)), fun a => ?_⟩
        rw [map_mul, hq]
        simp [matrixCoordinates, block_entry, values, mul_assoc]
      · exact ⟨0, 0, fun a => by simp [matrixCoordinates, block_entry]⟩
      · exact ⟨0, 0, fun a => by simp [matrixCoordinates, block_entry]⟩
      · refine ⟨m, q * X (Sum.inr (i,j)), fun a => ?_⟩
        rw [map_mul, hq]
        simp [matrixCoordinates, block_entry, values, mul_assoc]

private theorem block_prime [Infinite K] :
    (OMA.S_mo_160470.vanishingIdeal (RingHom.id K) (blockGroup K : Set (GLn 4 K))).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : MvPolynomial (MatrixCoordinates 4) K) ∈
        OMA.S_mo_160470.vanishingIdeal (RingHom.id K) (blockGroup K : Set (GLn 4 K)) := by
      rw [h]
      trivial
    have hz := (mem_vanishing _ _ _).mp h1 1 (blockGroup K).one_mem
    simp at hz
  · intro f g hfg
    obtain ⟨m, q, hq⟩ := clear_denominator f
    obtain ⟨l, r, hr⟩ := clear_denominator g
    have hqr : blockDetPoly K * (q * r) = 0 := by
      apply MvPolynomial.funext
      intro z
      by_cases h0 : eval z (blockDetPoly K) = 0
      · simp [h0]
      let A : M₂ K := Matrix.of fun i j => z (Sum.inl (i,j))
      let B : M₂ K := Matrix.of fun i j => z (Sum.inr (i,j))
      have hz : values A B = z := by
        funext i
        cases i <;> rfl
      rw [← hz, eval_blockDetPoly] at h0
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h0
      let a : GLn 2 K × GLn 2 K := (GeneralLinearGroup.mkOfDetNeZero A ha,
        GeneralLinearGroup.mkOfDetNeZero B hb)
      have hz' : z = values a.1.val a.2.val := hz.symm
      have hfg' := (mem_vanishing _ _ _).mp hfg (blockMap K a) ⟨a, rfl⟩
      simp only [eval₂_id, map_mul] at hfg'
      rw [hz', map_mul, map_mul, hq, hr, map_zero]
      rw [mul_mul_mul_comm, hfg', mul_zero, mul_zero]
    have hd : blockDetPoly K ≠ 0 := by
      intro h
      have hh := congrArg (eval (values (1 : M₂ K) 1)) h
      simp [eval_blockDetPoly] at hh
    have hq_or_hr : q = 0 ∨ r = 0 := mul_eq_zero.mp ((mul_eq_zero.mp hqr).resolve_left hd)
    have aux (f : MvPolynomial (MatrixCoordinates 4) K) (m : ℕ)
        (h : ∀ a : GLn 2 K × GLn 2 K, 0 =
          ((blockMap K a).det.val)^m * eval (matrixCoordinates (blockMap K a)) f) :
        f ∈ OMA.S_mo_160470.vanishingIdeal (RingHom.id K) (blockGroup K : Set (GLn 4 K)) := by
      rw [mem_vanishing]
      rintro _ ⟨a, rfl⟩
      rw [eval₂_id]
      exact (mul_eq_zero.mp (h a).symm).resolve_left (pow_ne_zero _ (blockMap K a).det.ne_zero)
    rcases hq_or_hr with h0 | h0
    · exact Or.inl (aux f m (by simpa [h0] using hq))
    · exact Or.inr (aux g l (by simpa [h0] using hr))

private def swap₂ (K : Type*) [Field K] : GLn 2 K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem swap₂_conj (a : GLn 2 K) (i j : Fin 2) :
    (swap₂ K * a * (swap₂ K)⁻¹).val i j =
      a.val (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  change ((!![0, 1; 1, 0] * a.val * !![0, 1; 1, 0]) : M₂ K) i j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Equiv.swap_apply_def]

private def lower₂ (K : Type*) [Field K] : GLn 2 K :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem unipotent_trace (a : GLn 2 K) (h : IsNilpotent (a.val - 1)) :
    a.val 0 0 + a.val 1 1 = 2 := by
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  rw [trace_sub, trace_fin_two, trace_fin_two] at ht
  norm_num at ht
  linear_combination ht

private theorem unipotent_det (a : GLn 2 K) (h : IsNilpotent (a.val - 1)) :
    (a.val 0 0 - 1) * (a.val 1 1 - 1) - a.val 0 1 * a.val 1 0 = 0 := by
  obtain ⟨m, hm⟩ := h
  have hd : (a.val - 1).det = 0 := by
    by_contra hd
    apply pow_ne_zero m hd
    rw [← det_pow, hm, det_zero]
  simpa [det_fin_two, Matrix.sub_apply] using hd

private theorem unipotent_normal₂ (N : Subgroup (GLn 2 K)) (hN : N.Normal)
    (h : ∀ a ∈ N, IsNilpotent (a.val - 1)) : N = ⊥ := by
  -- Conjugating by a lower transvection forces the upper-right entry to vanish.
  have h01 (a : GLn 2 K) (ha : a ∈ N) : a.val 0 1 = 0 := by
    let b := lower₂ K
    have hb := hN.conj_mem a ha b
    have hc := h _ (N.mul_mem ha hb)
    have ht := unipotent_trace a (h a ha)
    have hd := unipotent_det a (h a ha)
    have ht' := unipotent_trace (a * (b * a * b⁻¹)) hc
    change ((a.val * (!![1,0;1,1] * a.val * !![1,0;-1,1])) : M₂ K) 0 0 +
      ((a.val * (!![1,0;1,1] * a.val * !![1,0;-1,1])) : M₂ K) 1 1 = 2 at ht'
    norm_num [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.mulVec_apply, dotProduct,
      Fin.sum_univ_two] at ht'
    have hsq : a.val 0 1 ^ 2 = 0 := by
      linear_combination (a.val 0 0 + a.val 1 1 + 2) * ht - 2 * ht - 2 * hd - ht'
    by_contra hne
    exact pow_ne_zero 2 hne hsq
  rw [eq_bot_iff]
  intro a ha
  rw [Subgroup.mem_bot]
  have hu := h01 a ha
  have hl := h01 _ (hN.conj_mem a ha (swap₂ K))
  rw [swap₂_conj] at hl
  norm_num [Equiv.swap_apply_def] at hl
  have ht := unipotent_trace a (h a ha)
  have hd := unipotent_det a (h a ha)
  have hx : a.val 0 0 = 1 := by
    have hsq : (a.val 0 0 - 1) ^ 2 = 0 := by
      rw [hu, hl] at hd
      linear_combination (a.val 0 0 - 1) * ht - hd
    by_contra hne
    exact pow_ne_zero 2 (sub_ne_zero.mpr hne) hsq
  have hy : a.val 1 1 = 1 := by linear_combination ht - hx
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx, hy, hu, hl]

private theorem block_reductive [Infinite K] : IsReductive (blockGroup K) := by
  refine ⟨entries_closed _ blockOff mem_blocks, block_prime, ?_⟩
  intro N hn _ _ hN
  let e := (blockEquiv K).symm
  let π₁ := (MonoidHom.fst (GLn 2 K) (GLn 2 K)).comp e.toMonoidHom
  let π₂ := (MonoidHom.snd (GLn 2 K) (GLn 2 K)).comp e.toMonoidHom
  have hπ₁ : Function.Surjective π₁ := fun a => ⟨e.symm (a, 1), by simp [π₁]⟩
  have hπ₂ : Function.Surjective π₂ := fun a => ⟨e.symm (1, a), by simp [π₂]⟩
  have hproj (x : N) : IsNilpotent ((π₁ x.val).val - 1) ∧ IsNilpotent ((π₂ x.val).val - 1) := by
    have hh := hN x
    let P : M₂ K × M₂ K := ((π₁ x.val).val, (π₂ x.val).val)
    have hp : blockRing K P = x.val.val.val := by
      change (blockMap K (e x.val)).val = _
      exact congrArg (fun y : blockGroup K => y.val.val) (e.symm_apply_apply x.val)
    have hn' : IsNilpotent (blockRing K (P - 1)) := by
      rwa [map_sub, map_one, hp]
    have hp' : IsNilpotent (P - 1) := (IsNilpotent.map_iff (blockRing_injective K)).mp hn'
    exact ⟨hp'.map (RingHom.fst _ _), hp'.map (RingHom.snd _ _)⟩
  have h₁ : N.map π₁ = ⊥ := unipotent_normal₂ _ (hn.map π₁ hπ₁) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hproj ⟨x, hx⟩).1)
  have h₂ : N.map π₂ = ⊥ := unipotent_normal₂ _ (hn.map π₂ hπ₂) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hproj ⟨x, hx⟩).2)
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  apply e.injective
  rw [map_one]
  exact Prod.ext (Subgroup.mem_bot.mp (h₁ ▸ ⟨x, hx, rfl⟩ : π₁ x ∈ ⊥))
    (Subgroup.mem_bot.mp (h₂ ▸ ⟨x, hx, rfl⟩ : π₂ x ∈ ⊥))

private theorem diag_pair (a : GLn 2 K × GLn 2 K) :
    blockMap K a ∈ diagGroup 4 K ↔ a.1 ∈ diagGroup 2 K ∧ a.2 ∈ diagGroup 2 K := by
  simp only [mem_diag]
  constructor
  · intro h
    constructor <;> intro i j hij
    · simpa only [block_entry, fromBlocks_apply₁₁] using h (blockIndex (Sum.inl i))
        (blockIndex (Sum.inl j)) (fun he => hij (Sum.inl.inj (blockIndex.injective he)))
    · simpa only [block_entry, fromBlocks_apply₂₂] using h (blockIndex (Sum.inr i))
        (blockIndex (Sum.inr j)) (fun he => hij (Sum.inr.inj (blockIndex.injective he)))
  · rintro ⟨h₁, h₂⟩ i j hij
    obtain ⟨i, rfl⟩ := blockIndex.surjective i
    obtain ⟨j, rfl⟩ := blockIndex.surjective j
    rw [block_entry]
    rcases i with i | i <;> rcases j with j | j
    · exact h₁ _ _ (fun he => hij (by rw [he]))
    · rfl
    · rfl
    · exact h₂ _ _ (fun he => hij (by rw [he]))

private theorem swap₂_diag (a : GLn 2 K) :
    swap₂ K * a * (swap₂ K)⁻¹ ∈ diagGroup 2 K ↔ a ∈ diagGroup 2 K := by
  simp only [mem_diag, swap₂_conj]
  let f : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  constructor
  · intro h i j hij
    have he := h (f.symm i) (f.symm j) (fun he => hij (f.symm.injective he))
    change a.val (f (f.symm i)) (f (f.symm j)) = 0 at he
    simpa only [Equiv.apply_symm_apply] using he
  · exact fun h i j hij => h _ _ (fun he => hij (f.injective he))

private def factorSwap (K : Type*) [Field K] : MulAut (blockGroup K) :=
  MulAut.congr (blockEquiv K) (MulEquiv.prodComm : MulAut (GLn 2 K × GLn 2 K))

private theorem factorSwap_apply (a : GLn 2 K × GLn 2 K) :
    factorSwap K (blockEquiv K a) = blockEquiv K (a.2, a.1) := by
  change blockEquiv K (MulEquiv.prodComm ((blockEquiv K).symm (blockEquiv K a))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem factorSwap_regular {ι : k →+* K} : factorSwap K ∈ algebraicAut ι (blockGroup K) := by
  have hswap : (factorSwap K).symm = factorSwap K := by
    apply DFunLike.ext
    intro z
    obtain ⟨a,rfl⟩ := (blockEquiv K).surjective z
    apply (factorSwap K).injective
    rw [MulEquiv.apply_symm_apply, factorSwap_apply, factorSwap_apply]
  have h : IsRegular ι (fun x : blockGroup K => matrixCoordinates x.val)
      (fun x : blockGroup K => matrixCoordinates x.val) (factorSwap K) := by
    apply regular_of_coordinates
    intro i
    rcases i with _ | ⟨i,j⟩
    · refine ⟨X none, fun x => ?_⟩
      obtain ⟨a,rfl⟩ := (blockEquiv K).surjective x
      rw [eval₂_X, factorSwap_apply]
      change ((blockMap K a).det⁻¹).val = ((blockMap K (a.2, a.1)).det⁻¹).val
      simp only [block_det, mul_comm]
    · obtain ⟨i,rfl⟩ := blockIndex.surjective i
      obtain ⟨j,rfl⟩ := blockIndex.surjective j
      refine ⟨X (some (blockIndex i.swap, blockIndex j.swap)), fun x => ?_⟩
      obtain ⟨a,rfl⟩ := (blockEquiv K).surjective x
      rw [eval₂_X, factorSwap_apply]
      change (blockMap K a).val (blockIndex i.swap) (blockIndex j.swap) =
        (blockMap K (a.2, a.1)).val (blockIndex i) (blockIndex j)
      rw [block_entry, block_entry]
      cases i <;> cases j <;> rfl
  exact ⟨h, by rw [hswap]; exact h⟩

private def diagSign (K : Type*) [Field K] : GLn 2 K :=
  diagMap 2 K (fun i => if i = 0 then 1 else -1)

private theorem diagSign_conj (a : GLn 2 K) (ha : a ∈ diagGroup 2 K) :
    diagSign K * a * (diagSign K)⁻¹ = a := by
  obtain ⟨t, rfl⟩ := ha
  unfold diagSign
  rw [← map_inv, ← map_mul, ← map_mul, mul_comm _ t, mul_inv_cancel_right]

private def conjugator (K : Type*) [Field K] [CharZero K] : GLn 2 K :=
  GeneralLinearGroup.mkOfDetNeZero !![1,1;1,-1] (by rw [det_fin_two_of]; norm_num)

private theorem conjugator_conj [CharZero K] :
    conjugator K * swap₂ K * (conjugator K)⁻¹ = diagSign K := by
  rw [mul_inv_eq_iff_eq_mul]
  apply GeneralLinearGroup.ext
  intro i j
  change ((!![1,1;1,-1] * !![0,1;1,0]) : M₂ K) i j =
    ((diagonal (fun l : Fin 2 => ((if l = 0 then 1 else -1) : Kˣ).val) * !![1,1;1,-1]) : M₂ K) i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

private def diagTest (K : Type*) [Field K] [CharZero K] : GLn 2 K :=
  diagMap 2 K (fun i => if i = 0 then 1 else Units.mk0 2 (by norm_num))

private theorem diagTest_moves [CharZero K] :
    swap₂ K * diagTest K * (swap₂ K)⁻¹ ≠ diagTest K := by
  intro h
  have he := congrArg (fun a : GLn 2 K => a.val 0 0) h
  rw [swap₂_conj] at he
  norm_num [Equiv.swap_apply_def, diagTest, diagMap] at he

private theorem blocks_have_no_section [CharZero K] {ι : k →+* K}
    (hι : Function.Surjective ι) :
    ∃ θ : algebraicAut ι (blockGroup K),
      PreservesTorus (diagGroup 4 K) θ.val ∧ ¬ HasTorusPreservingSection (diagGroup 4 K) θ := by
  let e := blockEquiv K
  let u := swap₂ K
  let v := diagSign K
  let p := conjugator K
  let θ : algebraicAut ι (blockGroup K) := ⟨MulAut.conj (e (u,v)), inner_regular _ hι _⟩
  let b : algebraicAut ι (blockGroup K) := ⟨MulAut.conj (e (p⁻¹,p)) * factorSwap K,
    (algebraicAut ι (blockGroup K)).mul_mem (inner_regular _ hι _) factorSwap_regular⟩
  have hθ (z : blockGroup K) :
      e.symm (θ.val z) = (u * (e.symm z).1 * u⁻¹, v * (e.symm z).2 * v⁻¹) := by
    change e.symm (e (u,v) * z * (e (u,v))⁻¹) = _
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
    rfl
  have hb (z : blockGroup K) :
      e.symm (b.val z) = (p⁻¹ * (e.symm z).2 * p, p * (e.symm z).1 * p⁻¹) := by
    obtain ⟨a,rfl⟩ := e.surjective z
    change e.symm (e (p⁻¹,p) * factorSwap K (e a) * (e (p⁻¹,p))⁻¹) = _
    rw [show factorSwap K (e a) = e (a.2,a.1) from factorSwap_apply a]
    simp
  have hmem (z : blockGroup K) :
      z.val ∈ diagGroup 4 K ↔ (e.symm z).1 ∈ diagGroup 2 K ∧ (e.symm z).2 ∈ diagGroup 2 K := by
    obtain ⟨a,rfl⟩ := e.surjective z
    simp only [MulEquiv.symm_apply_apply]
    exact diag_pair a
  have hfix (z : blockGroup K) (hz : z.val ∈ diagGroup 4 K) :
      (e.symm (θ.val z)).2 = (e.symm z).2 := by
    rw [hθ]
    exact diagSign_conj _ ((hmem z).mp hz).2
  have hpres (z : blockGroup K) : (θ.val z).val ∈ diagGroup 4 K ↔ z.val ∈ diagGroup 4 K := by
    rw [hmem, hmem, hθ]
    change (u * _ * u⁻¹ ∈ diagGroup 2 K ∧ v * _ * v⁻¹ ∈ diagGroup 2 K) ↔ _
    have hv (a : GLn 2 K) : v * a * v⁻¹ ∈ diagGroup 2 K ↔ a ∈ diagGroup 2 K := by
      have hm : v ∈ diagGroup 2 K := ⟨_, rfl⟩
      constructor
      · intro h
        have hh := (diagGroup 2 K).mul_mem ((diagGroup 2 K).mul_mem ((diagGroup 2 K).inv_mem hm) h) hm
        convert hh using 1
        group
      · exact fun h => (diagGroup 2 K).mul_mem ((diagGroup 2 K).mul_mem hm h) ((diagGroup 2 K).inv_mem hm)
    rw [swap₂_diag, hv]
  have hcomm : b ∈ Subgroup.centralizer ({θ} : Set (algebraicAut ι (blockGroup K))) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Subtype.ext
    apply DFunLike.ext
    intro z
    change b.val (θ.val z) = θ.val (b.val z)
    apply e.symm.injective
    rw [hb, hθ, hθ, hb]
    have hp : v = p * u * p⁻¹ := conjugator_conj.symm
    rw [hp]
    congr 1 <;> group
  refine ⟨θ, ?_, no_section e.symm p⁻¹ θ ⟨b,hcomm⟩ ?_ hfix ?_⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hpres z).mpr hz
    · intro hx
      change x.val ∈ diagGroup 4 K at hx
      refine ⟨θ.val.symm x, (hpres _).mp ?_, θ.val.apply_symm_apply x⟩
      simpa only [MulEquiv.apply_symm_apply] using hx
  · intro z
    simpa only [inv_inv] using congrArg Prod.fst (hb z)
  · refine ⟨e (diagTest K, 1), (hmem _).mpr ?_, ?_⟩
    · rw [MulEquiv.symm_apply_apply]
      exact ⟨⟨_, rfl⟩, (diagGroup 2 K).one_mem⟩
    · rw [hθ, MulEquiv.symm_apply_apply]
      exact diagTest_moves

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160470.main) := by
  intro h
  let k₀ := ULift ℚ
  let k := AlgebraicClosure k₀
  specialize h k 4
  letI : CharZero k₀ := ⟨fun a b hab => by
    have he : (a : ℚ) = (b : ℚ) := congrArg ULift.down hab
    exact Nat.cast_injective he⟩
  let K := AlgebraicClosure k
  have hι : Function.Surjective (algebraMap k K) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  obtain ⟨θ, hθ, hn⟩ := blocks_have_no_section hι
  exact hn (h (blockGroup K) (diagGroup 4 K)
    (defined_of_surjective hι _) block_reductive (diag_maximal hι) θ hθ)
