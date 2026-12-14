import OMAStatements.S_mo_444177

namespace OMA.P_mo_444177

open OMA.S_mo_444177 Finset
open scoped BigOperators

private def low {n : ℕ} (s : Vertex n) : Vertex (n + 1) :=
  s.map Fin.castSuccEmb

private def high {n : ℕ} (s : Vertex n) : Vertex (n + 1) :=
  insert (Fin.last n) (low s)

@[simp] private theorem last_notMem_low {n : ℕ} (s : Vertex n) :
    Fin.last n ∉ low s := by
  simp [low, Finset.mem_map]

@[simp] private theorem castSucc_mem_low {n : ℕ} (s : Vertex n) (i : Fin n) :
    i.castSucc ∈ low s ↔ i ∈ s := by simp [low]

private noncomputable def vertexSplit (n : ℕ) : Vertex (n + 1) ≃ Vertex n ⊕ Vertex n where
  toFun s :=
    let t := s.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
    if Fin.last n ∈ s then Sum.inr t else Sum.inl t
  invFun := Sum.elim low high
  left_inv s := by
    by_cases h : Fin.last n ∈ s
    all_goals
      simp only [h, if_true, if_false, Sum.elim_inl, Sum.elim_inr]
      ext i
      induction i using Fin.lastCases <;>
        simp [high, h, Fin.castSucc_ne_last, Finset.mem_preimage]
  right_inv u := by
    cases u with
    | inl s =>
      simp only [Sum.elim_inl, last_notMem_low, if_false, Sum.inl.injEq]
      exact preimage_map _ _
    | inr s =>
      simp only [Sum.elim_inr, high, mem_insert_self, if_true, Sum.inr.injEq]
      ext i
      simp [mem_preimage, Fin.castSucc_ne_last]

@[simp] private theorem vertexSplit_symm_inl {n : ℕ} (s : Vertex n) :
    (vertexSplit n).symm (Sum.inl s) = low s := rfl

@[simp] private theorem vertexSplit_symm_inr {n : ℕ} (s : Vertex n) :
    (vertexSplit n).symm (Sum.inr s) = high s := rfl

private theorem dist_eq_zero {n : ℕ} (s t : Vertex n) :
    (s \ t).card + (t \ s).card = 0 ↔ s = t := by
  simp only [Nat.add_eq_zero_iff, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩

@[simp] private theorem low_sdiff {n : ℕ} (s t : Vertex n) :
    low s \ low t = low (s \ t) := (Finset.map_sdiff s t).symm

@[simp] private theorem low_sdiff_high {n : ℕ} (s t : Vertex n) :
    low s \ high t = low (s \ t) := by
  rw [high, sdiff_insert_of_notMem (last_notMem_low s), low_sdiff]

@[simp] private theorem high_sdiff_low {n : ℕ} (s t : Vertex n) :
    high s \ low t = high (s \ t) := by
  rw [high, insert_sdiff_of_notMem _ (last_notMem_low t), low_sdiff]
  rfl

@[simp] private theorem high_sdiff {n : ℕ} (s t : Vertex n) :
    high s \ high t = low (s \ t) := by
  rw [high, high, insert_sdiff_insert, ← high, low_sdiff_high]

@[simp] private theorem card_low {n : ℕ} (s : Vertex n) : (low s).card = s.card :=
  card_map _

@[simp] private theorem card_high {n : ℕ} (s : Vertex n) :
    (high s).card = s.card + 1 := by simp [high, card_insert_of_notMem, last_notMem_low]

private theorem split_apply (n : ℕ) (s t : Vertex (n + 1)) :
    laplacian (n + 1) s t = splitLaplacian n (vertexSplit n s) (vertexSplit n t) := by
  obtain ⟨a, rfl⟩ := (vertexSplit n).symm.surjective s
  obtain ⟨b, rfl⟩ := (vertexSplit n).symm.surjective t
  simp only [Equiv.apply_symm_apply]
  have eq_split (x y : Vertex n ⊕ Vertex n) :
      (vertexSplit n).symm x = (vertexSplit n).symm y ↔ x = y :=
    (vertexSplit n).symm.injective.eq_iff
  simp only [laplacian, eq_split]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      simp only [splitLaplacian, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
        Matrix.one_apply, laplacian, Sum.inl.injEq, vertexSplit_symm_inl,
        low_sdiff, card_low, Nat.cast_add, Nat.cast_one]
      split_ifs <;> rfl
    | inr y =>
      have he := dist_eq_zero x y
      simp only [splitLaplacian, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.one_apply, Sum.inl_ne_inr, if_false,
        vertexSplit_symm_inl, vertexSplit_symm_inr, low_sdiff_high, high_sdiff_low,
        card_low, card_high]
      by_cases h : x = y
      · subst y
        simp
      · have : (x \ y).card + ((y \ x).card + 1) ≠ 1 := by
          have := mt he.mp h
          omega
        simp [h, this]
  | inr x =>
    cases b with
    | inl y =>
      have he := dist_eq_zero x y
      simp only [splitLaplacian, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        Matrix.one_apply, Sum.inr_ne_inl, if_false,
        vertexSplit_symm_inl, vertexSplit_symm_inr, low_sdiff_high, high_sdiff_low,
        card_low, card_high]
      by_cases h : x = y
      · subst y
        simp
      · have : (x \ y).card + 1 + (y \ x).card ≠ 1 := by
          have := mt he.mp h
          omega
        simp [h, this]
    | inr y =>
      simp only [splitLaplacian, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        Matrix.one_apply, laplacian, Sum.inr.injEq, vertexSplit_symm_inr,
        high_sdiff, card_low, Nat.cast_add, Nat.cast_one]
      split_ifs <;> rfl

private theorem block_compress (n : ℕ) :
    ∃ U V : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧ U * splitLaplacian n * V = compressed n := by
  let A := laplacian n + 1
  let U : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ := Matrix.fromBlocks 0 (-1) 1 A
  let V : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ := Matrix.fromBlocks 1 A 0 1
  refine ⟨U, V, ?_, ?_, ?_⟩
  · apply Matrix.isUnit_det_of_right_inverse (B := Matrix.fromBlocks A 1 (-1) 0)
    simp [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [V]
  · have hA : A * A - 1 =
        laplacian n * (laplacian n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ)) := by
      dsimp [A]
      rw [two_nsmul]
      noncomm_ring
    change Matrix.fromBlocks 0 (-1) 1 A * Matrix.fromBlocks A (-1) (-1) A *
      Matrix.fromBlocks 1 A 0 1 = _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, compressed]
    have hA' : -1 + A * A = laplacian n * (laplacian n + 2 • 1) := by
      rw [add_comm, ← sub_eq_add_neg, hA]
    simpa [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one] using hA'

/-- Splitting the last coordinate and compressing the resulting block matrix. -/
theorem partOne (n : ℕ) :
    (∃ e : Vertex (n + 1) ≃ Vertex n ⊕ Vertex n,
      ∀ s t, laplacian (n + 1) s t = splitLaplacian n (e s) (e t)) ∧
    (∃ U V : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧ U * splitLaplacian n * V = compressed n) :=
  ⟨⟨vertexSplit n, split_apply n⟩, block_compress n⟩

private def tri (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s t => if s = t then 2 * (s.card : ℤ)
    else if s ⊆ t ∧ s.card + 1 = t.card then -1 else 0

@[simp] private theorem low_eq_low {n : ℕ} {s t : Vertex n} : low s = low t ↔ s = t := by
  simpa only [vertexSplit_symm_inl, Sum.inl.injEq] using
    ((vertexSplit n).symm.injective.eq_iff (a := Sum.inl s) (b := Sum.inl t))

@[simp] private theorem high_eq_high {n : ℕ} {s t : Vertex n} : high s = high t ↔ s = t := by
  simpa only [vertexSplit_symm_inr, Sum.inr.injEq] using
    ((vertexSplit n).symm.injective.eq_iff (a := Sum.inr s) (b := Sum.inr t))

@[simp] private theorem low_ne_high {n : ℕ} (s t : Vertex n) : low s ≠ high t := by
  intro h
  exact Sum.inl_ne_inr ((vertexSplit n).symm.injective h)

@[simp] private theorem high_ne_low {n : ℕ} (s t : Vertex n) : high s ≠ low t :=
  (low_ne_high t s).symm

private theorem subset_criterion {α : Type*} [DecidableEq α] (s t : Finset α) :
    s ⊆ t ↔ (s \ t).card = 0 := by
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]

@[simp] private theorem low_subset_low {n : ℕ} {s t : Vertex n} : low s ⊆ low t ↔ s ⊆ t := by
  rw [subset_criterion (low s), subset_criterion s, low_sdiff, card_low]

@[simp] private theorem low_subset_high {n : ℕ} {s t : Vertex n} : low s ⊆ high t ↔ s ⊆ t := by
  rw [subset_criterion (low s), subset_criterion s, low_sdiff_high, card_low]

@[simp] private theorem high_subset_high {n : ℕ} {s t : Vertex n} : high s ⊆ high t ↔ s ⊆ t := by
  rw [subset_criterion (high s), subset_criterion s, high_sdiff, card_low]

@[simp] private theorem high_not_subset_low {n : ℕ} (s t : Vertex n) : ¬ high s ⊆ low t :=
  fun h => last_notMem_low t (h (mem_insert_self _ _))

private theorem card_eq_iff_of_subset {α : Type*} {s t : Finset α} (h : s ⊆ t) :
    s.card = t.card ↔ s = t :=
  ⟨fun he => eq_of_subset_of_card_le h he.ge, fun he => congrArg Finset.card he⟩

private theorem tri_split (n : ℕ) :
    Matrix.reindex (vertexSplit n) (vertexSplit n) (tri (n + 1)) =
      Matrix.fromBlocks (tri n) (-1) 0 (tri n + 2 • 1) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.reindex, Matrix.submatrix, tri, Matrix.one_apply, Matrix.add_apply, Matrix.ofNat_apply]
  · rename_i s t
    by_cases h : s ⊆ t
    · by_cases he : s = t <;> simp [h, card_eq_iff_of_subset h, he]
    · have hn : s ≠ t := fun e => h (e ▸ Subset.rfl)
      simp [h, hn]
  · rename_i s t
    by_cases h : s = t
    · subst t
      simp
      ring
    · simp [h]

private def quad {R : Type*} [Ring R] (A : R) : R := A * (A + 2 • 1)

private theorem quad_shift {R : Type*} [Ring R] (A : R) :
    quad (A + 2 • 1) = quad A + 2 • (2 • (A + 2 • 1)) := by
  simp only [quad, two_nsmul]
  noncomm_ring

private theorem sparse_split (n : ℕ) :
    Matrix.reindex (vertexSplit n) (vertexSplit n) (sparseRemainder (n + 1)) =
      Matrix.fromBlocks (sparseRemainder n) (-(tri n + 2 • 1)) 0
        (sparseRemainder n + 2 • (tri n + 2 • 1)) := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.reindex, Matrix.submatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, two_nsmul, Matrix.add_apply, Matrix.neg_apply] <;>
    simp [sparseRemainder, tri, Matrix.one_apply]
  · rename_i s t
    by_cases hs : s = t
    · subst t
      simp
      ring
    · by_cases ht : s ⊆ t
      · have hn : s.card ≠ t.card := fun h => hs ((card_eq_iff_of_subset ht).mp h)
        simp [hs, ht, hn]
        split_ifs <;> rfl
      · simp [hs, ht]
  · rename_i s t
    by_cases hs : s = t
    · subst t
      simp
      ring
    · by_cases ht : s ⊆ t
      · simp [hs, ht]
        split_ifs <;> ring
      · simp [hs, ht]

private theorem tri_zero : tri 0 = 0 := by
  ext s t
  have hs : s = ∅ := eq_empty_of_isEmpty s
  have ht : t = ∅ := eq_empty_of_isEmpty t
  simp [tri, hs, ht]

private theorem sparse_zero : sparseRemainder 0 = 0 := by
  ext s t
  have hs : s = ∅ := eq_empty_of_isEmpty s
  have ht : t = ∅ := eq_empty_of_isEmpty t
  simp [sparseRemainder, hs, ht]

private theorem tri_quad (n : ℕ) : quad (tri n) = 2 • sparseRemainder n := by
  induction n with
  | zero => simp [tri_zero, sparse_zero, quad]
  | succ n ih =>
    let e := Matrix.reindexAlgEquiv ℤ ℤ (vertexSplit n)
    apply e.injective
    rw [show e (quad (tri (n + 1))) = quad (e (tri (n + 1))) by
      simp only [quad, map_mul, map_add, map_nsmul, map_one], map_nsmul]
    change quad (Matrix.reindex (vertexSplit n) (vertexSplit n) (tri (n + 1))) =
      2 • Matrix.reindex (vertexSplit n) (vertexSplit n) (sparseRemainder (n + 1))
    rw [tri_split, sparse_split, quad, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    have h := quad_shift (tri n)
    rw [ih] at h
    refine ⟨?_, ?_, by simp, ?_⟩
    · simpa [quad] using ih
    · simp only [smul_zero, add_zero, two_nsmul, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul]
      abel
    · simpa [quad, two_nsmul, add_assoc] using h

private theorem lap_zero : laplacian 0 = 0 := by
  ext s t
  have hs : s = ∅ := eq_empty_of_isEmpty s
  have ht : t = ∅ := eq_empty_of_isEmpty t
  simp [laplacian, hs, ht]

private theorem lap_split (n : ℕ) :
    Matrix.reindex (vertexSplit n) (vertexSplit n) (laplacian (n + 1)) = splitLaplacian n := by
  ext a b
  simpa using split_apply n ((vertexSplit n).symm a) ((vertexSplit n).symm b)

private theorem tri_similar (n : ℕ) :
    ∃ P : Matrix (Vertex n) (Vertex n) ℤ, IsUnit P.det ∧
      P * laplacian n = tri n * P := by
  induction n with
  | zero => exact ⟨1, by simp, by simp [tri_zero, lap_zero]⟩
  | succ n ih =>
    obtain ⟨P, hP, h⟩ := ih
    let e := Matrix.reindexAlgEquiv ℤ ℤ (vertexSplit n)
    let M := Matrix.fromBlocks P 0 (-P) P
    refine ⟨e.symm M, ?_, ?_⟩
    · apply (Matrix.isUnit_iff_isUnit_det _).1
      apply IsUnit.map e.symm
      exact (Matrix.isUnit_iff_isUnit_det _).2 (by
        simpa [M, Matrix.det_fromBlocks_zero₁₂] using hP.mul hP)
    · apply e.injective
      simp only [map_mul, e.apply_symm_apply, e, Matrix.coe_reindexAlgEquiv, lap_split, tri_split]
      simp only [M, splitLaplacian, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
      simp only [two_nsmul, mul_add, add_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.one_mul, Matrix.mul_one, zero_mul, mul_zero, zero_add, add_zero, h]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | abel

/-- The quadratic polynomial in the Laplacian is similar to the sparse remainder. -/
theorem partTwo (n : ℕ) :
    ∃ P : Matrix (Vertex n) (Vertex n) ℤ, IsUnit P.det ∧
      P * quad (laplacian n) = (2 • sparseRemainder n) * P := by
  obtain ⟨P, hP, h⟩ := tri_similar n
  refine ⟨P, hP, ?_⟩
  rw [← tri_quad]
  have hx : P * (laplacian n + 2 • 1) = (tri n + 2 • 1) * P := by
    simp only [two_nsmul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, h]
  rw [quad, quad, ← mul_assoc, h, mul_assoc, hx, mul_assoc]

open OMA.S_mo_444177 Matrix
open scoped BigOperators

section
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

private def MatEq (A B : Matrix ι ι R) : Prop :=
  ∃ U V : Matrix ι ι R, IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B

private theorem matEq_refl (A : Matrix ι ι R) : MatEq A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

private theorem matEq_trans {A B C : Matrix ι ι R} (h : MatEq A B) (g : MatEq B C) :
    MatEq A C := by
  obtain ⟨U, V, hu, hv, rfl⟩ := h
  obtain ⟨X, Y, hx, hy, hxy⟩ := g
  exact ⟨X * U, V * Y, by simpa only [det_mul] using hx.mul hu,
    by simpa only [det_mul] using hv.mul hy, by simpa only [mul_assoc] using hxy⟩

private theorem matEq_map {S : Type*} [CommRing S] (f : R →+* S)
    {A B : Matrix ι ι R} (h : MatEq A B) :
    MatEq (f.mapMatrix A) (f.mapMatrix B) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  refine ⟨f.mapMatrix U, f.mapMatrix V, ?_, ?_, ?_⟩
  · rw [← f.map_det]
    exact hU.map f
  · rw [← f.map_det]
    exact hV.map f
  · simp only [← map_mul, hUV]

private theorem matEq_reindex (e : ι ≃ κ) {A B : Matrix ι ι R} (h : MatEq A B) :
    MatEq (reindex e e A) (reindex e e B) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  let f := reindexAlgEquiv R R e
  refine ⟨f U, f V, ?_, ?_, ?_⟩
  · rwa [show (f U).det = U.det from det_reindex_self _ _]
  · rwa [show (f V).det = V.det from det_reindex_self _ _]
  · change f U * f A * f V = f B
    simp only [← map_mul, hUV]

private theorem perm_det_unit (e : Equiv.Perm ι) : IsUnit (e.permMatrix R).det := by
  rw [det_permutation]
  exact ((Equiv.Perm.sign e).isUnit.map (Int.castRingHom R))

private theorem matEq_submatrix (A : Matrix ι ι R) (e f : Equiv.Perm ι) :
    MatEq A (A.submatrix e f) := by
  refine ⟨e.permMatrix R, (Equiv.Perm.permMatrix R f.symm), perm_det_unit e, perm_det_unit f.symm, ?_⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private theorem matEq_blocks {A A' : Matrix ι ι R} {B B' : Matrix κ κ R}
    (ha : MatEq A A') (hb : MatEq B B') :
    MatEq (fromBlocks A 0 0 B) (fromBlocks A' 0 0 B') := by
  obtain ⟨U, V, hu, hv, h⟩ := ha
  obtain ⟨X, Y, hx, hy, g⟩ := hb
  refine ⟨fromBlocks U 0 0 X, fromBlocks V 0 0 Y, ?_, ?_, ?_⟩
  · simpa using hu.mul hx
  · simpa using hv.mul hy
  · simp [fromBlocks_multiply, h, g]

private theorem matEq_pivot (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R) (X : Matrix κ ι R) (Y : Matrix ι κ R)
    (hx : X * A = C) (hy : A * Y = B) :
    MatEq (fromBlocks A B C D) (fromBlocks A 0 0 (D - X * B)) := by
  refine ⟨fromBlocks 1 0 (-X) 1, fromBlocks 1 (-Y) 0 1, by simp, by simp, ?_⟩
  simp [fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, hx, hy, sub_eq_add_neg, add_comm]

private theorem matEq_similar {A B P : Matrix ι ι R} (hP : IsUnit P.det)
    (h : P * A = B * P) : MatEq A B := by
  refine ⟨P, P⁻¹, hP, isUnit_nonsing_inv_det _ hP, ?_⟩
  rw [h, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one]

private abbrev Nullspace (A : Matrix ι ι R) := {x : ι → R // A *ᵥ x = 0}

private noncomputable def nullCard (A : Matrix ι ι R) : Nat := Nat.card (Nullspace A)

private theorem nullCard_eq {A B : Matrix ι ι R} (h : MatEq A B) :
    nullCard A = nullCard B := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  let e : Nullspace (U * A * V) ≃ Nullspace A :=
    { toFun := fun x => ⟨V *ᵥ x.val, by
        have hx := x.property
        change (U * A * V) *ᵥ x.val = 0 at hx
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          nonsing_inv_mul _ hU, Matrix.one_mul, Matrix.mulVec_zero] using
            congrArg (U⁻¹ *ᵥ ·) hx⟩
      invFun := fun x => ⟨V⁻¹ *ᵥ x.val, by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * A), mul_nonsing_inv _ hV,
          Matrix.mul_one, ← Matrix.mulVec_mulVec, x.property, Matrix.mulVec_zero]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change V⁻¹ *ᵥ (V *ᵥ x.val) = x.val
        rw [Matrix.mulVec_mulVec, nonsing_inv_mul _ hV, one_mulVec]
      right_inv := by
        intro x
        apply Subtype.ext
        change V *ᵥ (V⁻¹ *ᵥ x.val) = x.val
        rw [Matrix.mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec] }
  exact Nat.card_congr e.symm

omit [DecidableEq ι] [DecidableEq κ] in
private theorem nullCard_reindex (e : ι ≃ κ) (A : Matrix ι ι R) :
    nullCard (reindex e e A) = nullCard A := by
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨x.val ∘ e, ?_⟩
      invFun := fun x => ⟨x.val ∘ e.symm, ?_⟩
      left_inv := fun x => Subtype.ext (by funext i; simp [Function.comp_def])
      right_inv := fun x => Subtype.ext (by funext i; simp [Function.comp_def]) }
  · have hx := x.property
    simp only [reindex_apply, submatrix_mulVec_equiv] at hx
    ext i
    simpa using congrFun hx (e i)
  · simp only [reindex_apply, submatrix_mulVec_equiv]
    ext i
    simpa [Function.comp_def] using congrFun x.property (e.symm i)

private theorem nullCard_diag (d : ι → R) :
    nullCard (diagonal d) = ∏ i, Nat.card {x : R // d i * x = 0} := by
  let e : Nullspace (diagonal d) ≃ ∀ i, {x : R // d i * x = 0} :=
    { toFun := fun x i => ⟨x.val i, by
        simpa [Matrix.mulVec_diagonal] using congrFun x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, by
        ext i
        simpa [Matrix.mulVec_diagonal] using (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [nullCard, Nat.card_congr e, Nat.card_pi]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem nullCard_blocks (A : Matrix ι ι R) (B : Matrix κ κ R) :
    nullCard (fromBlocks A 0 0 B) = nullCard A * nullCard B := by
  let e : Nullspace (fromBlocks A 0 0 B) ≃ Nullspace A × Nullspace B :=
    { toFun := fun x =>
        ⟨⟨x.val ∘ Sum.inl, by
          funext i
          simpa [fromBlocks_mulVec] using congrFun x.property (Sum.inl i)⟩,
         ⟨x.val ∘ Sum.inr, by
          funext i
          simpa [fromBlocks_mulVec] using congrFun x.property (Sum.inr i)⟩⟩
      invFun := fun x => ⟨Sum.elim x.1.val x.2.val, by
        have h₁ : Sum.elim x.1.val x.2.val ∘ Sum.inl = x.1.val := rfl
        have h₂ : Sum.elim x.1.val x.2.val ∘ Sum.inr = x.2.val := rfl
        simp [fromBlocks_mulVec, h₁, h₂, x.1.property, x.2.property]⟩
      left_inv := fun x => Subtype.ext (by funext i; cases i <;> rfl)
      right_inv := fun _ => rfl }
  rw [nullCard, Nat.card_congr e, Nat.card_prod]
  rfl

end

private theorem nat_mul_dvd_iff (m a x : ℕ) (hm : m ≠ 0) :
    m ∣ a * x ↔ m / m.gcd a ∣ x := by
  let g := m.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)
  have ha : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right m a)
  have hb : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m a)
  conv_lhs => rw [← hb, ← ha]
  rw [show a / g * g * x = a / g * x * g by ac_rfl, Nat.mul_dvd_mul_iff_right hg]
  exact ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left, fun h => h.mul_left _⟩

private theorem scalar_nullCard (m a : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // (a : ZMod m) * x = 0} = m.gcd a := by
  let g := m.gcd a
  let q := m / g
  have hm : m ≠ 0 := NeZero.ne m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)
  have hqg : q * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m a)
  have hq : 0 < q := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hqg
    exact hm hqg.symm
  have crit (x : ZMod m) : (a : ZMod m) * x = 0 ↔ q ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact nat_mul_dvd_iff m a x.val hm
  let e : Fin g ≃ {x : ZMod m // (a : ZMod m) * x = 0} :=
    { toFun := fun j => ⟨(q * j.val : ℕ), (crit _).2 (by
        rw [ZMod.val_cast_of_lt (by rw [← hqg]; exact Nat.mul_lt_mul_of_pos_left j.isLt hq)]
        exact dvd_mul_right _ _)⟩
      invFun := fun x => ⟨x.val.val / q, (Nat.div_lt_iff_lt_mul hq).2 (by
        rw [Nat.mul_comm g, hqg]
        exact x.val.val_lt)⟩
      left_inv := fun j => Fin.ext (by
        change (((q * j.val : ℕ) : ZMod m).val / q) = j.val
        rw [ZMod.val_cast_of_lt (by rw [← hqg]; exact Nat.mul_lt_mul_of_pos_left j.isLt hq),
          Nat.mul_div_cancel_left _ hq])
      right_inv := fun x => Subtype.ext (by
        change (((q * (x.val.val / q) : ℕ)) : ZMod m) = x.val
        rw [Nat.mul_comm q, Nat.div_mul_cancel ((crit _).1 x.property), ZMod.natCast_zmod_val]) }
  simpa [g] using (Nat.card_congr e).symm

private def above {ι : Type*} [Fintype ι] (d : ι → ℕ) (p k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => p ^ k ∣ d i).card

private def profile {ι : Type*} [Fintype ι] (d : ι → ℕ) (p k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => p ^ k ∣ d i ∧ ¬ p ^ (k + 1) ∣ d i).card

private theorem profile_eq {ι : Type*} [Fintype ι] (d : ι → ℕ) (p k : ℕ) :
    profile d p k = above d p k - above d p (k + 1) := by
  classical
  unfold profile above
  have hsub : Finset.univ.filter (fun i => p ^ (k + 1) ∣ d i) ⊆
      Finset.univ.filter (fun i => p ^ k ∣ d i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (pow_dvd_pow p (Nat.le_succ k)).trans hi
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext i
  simp

private theorem gcd_prime_pow_step (p a k : ℕ) (hp : p.Prime) :
    (p ^ (k + 1)).gcd a = (p ^ k).gcd a * (if p ^ (k + 1) ∣ a then p else 1) := by
  by_cases hd : p ^ (k+1) ∣ a
  · rw [if_pos hd, Nat.gcd_eq_left hd, Nat.gcd_eq_left
      ((pow_dvd_pow p (Nat.le_succ k)).trans hd), pow_succ]
  · rw [if_neg hd, mul_one]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p ^ (k+1)) a)
      have hne : j ≠ k+1 := fun heq => hd (by
        simpa [heq, he] using Nat.gcd_dvd_right (p ^ (k+1)) a)
      rw [he]
      exact pow_dvd_pow p (by omega)
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ k)))
        (Nat.gcd_dvd_right _ _)

private theorem diag_count_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (p k : ℕ) (hp : p.Prime) :
    nullCard (Matrix.diagonal fun i => (d i : ZMod (p ^ (k + 1)))) =
      nullCard (Matrix.diagonal fun i => (d i : ZMod (p ^ k))) * p ^ above d p (k + 1) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [nullCard_diag, scalar_nullCard, gcd_prime_pow_step p _ k hp,
    Finset.prod_mul_distrib, above, Finset.prod_ite, Finset.prod_const, one_pow,
    mul_one]

private theorem diag_above_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℕ) (e : κ → ℕ) (p r : ℕ) (hp : p.Prime)
    (hsize : Fintype.card ι = Fintype.card κ)
    (h : ∀ j ≤ r, nullCard (Matrix.diagonal fun i => (d i : ZMod (p ^ j))) =
      nullCard (Matrix.diagonal fun i => (e i : ZMod (p ^ j)))) :
    above d p r = above e p r := by
  cases r with
  | zero => simpa [above] using hsize
  | succ k =>
    have h' := h (k+1) le_rfl
    rw [diag_count_step d p k hp, diag_count_step e p k hp, h k (Nat.le_succ _)] at h'
    have pos : 0 < nullCard (Matrix.diagonal fun i => (e i : ZMod (p ^ k))) := by
      let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      simp only [nullCard_diag, scalar_nullCard]
      exact Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)
    exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left pos h')

private def finSplit (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).symm

@[simp] private theorem finSplit_inl (n : ℕ) : (finSplit n).symm (Sum.inl 0) = 0 := by
  apply Fin.ext
  rfl

@[simp] private theorem finSplit_inr {n : ℕ} (i : Fin n) :
    (finSplit n).symm (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

private theorem finSplit_diagonal {R : Type*} [Zero R] {n : ℕ} (a : R) (d : Fin n → R) :
    Matrix.reindex (finSplit n) (finSplit n) (Matrix.diagonal (Fin.cons a d)) =
      Matrix.fromBlocks (Matrix.diagonal fun _ => a) 0 0 (Matrix.diagonal d) := by
  ext (i|i) (j|j)
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.reindex_apply]
  · rw [Subsingleton.elim i 0]
    simp [Matrix.reindex_apply, Ne.symm (Fin.succ_ne_zero j)]
  · rw [Subsingleton.elim j 0]
    simp [Matrix.reindex_apply]
  · simp [Matrix.reindex_apply, Matrix.diagonal_apply]

private theorem dvd_entry_mul {ι κ μ : Type*} [Fintype κ] {a : ℤ}
    (B : Matrix ι κ ℤ) (C : Matrix κ μ ℤ)
    (h : (∀ i j, a ∣ B i j) ∨ (∀ i j, a ∣ C i j)) :
    ∀ i j, a ∣ (B * C) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => h.elim (fun hB => (hB i k).mul_right _)
    (fun hC => (hC k j).mul_left _)

private theorem min_pivot_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {a : ℤ} (ha : a ≠ 0)
    (hmin : ∀ B : Matrix ι ι ℤ, MatEq A B → ∀ i j, B i j ≠ 0 →
      a.natAbs ≤ (B i j).natAbs)
    {i j : ι} (hp : A i j = a) (r : ι) : a ∣ A r j := by
  by_cases hr : r = i
  · simp [hr, hp]
  · let E := Matrix.transvection r i (-(A r j / a))
    have hrel : MatEq A (E * A) := ⟨E, 1, by simp [E, Matrix.det_transvection_of_ne _ _ hr _],
      by simp, by simp⟩
    have hentry : (E * A) r j = A r j % a := by
      rw [Matrix.transvection_mul_apply_same, hp]
      have h := Int.emod_add_mul_ediv (A r j) a
      linarith only [h, show -(A r j / a) * a = -(a * (A r j / a)) by ring]
    have hz : A r j % a = 0 := by
      by_contra hn
      have h := hmin (E * A) hrel r j (hentry ▸ hn)
      rw [hentry] at h
      have hlt := Int.emod_lt_abs (A r j) ha
      rw [Int.abs_eq_natAbs] at hlt
      exact (not_lt_of_ge h) (by
        simpa only [Int.natAbs_natCast] using Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg _ ha) hlt)
    exact Int.dvd_of_emod_eq_zero hz

private theorem min_pivot_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {a : ℤ} (ha : a ≠ 0)
    (hmin : ∀ B : Matrix ι ι ℤ, MatEq A B → ∀ i j, B i j ≠ 0 →
      a.natAbs ≤ (B i j).natAbs)
    {i j : ι} (hp : A i j = a) (c : ι) : a ∣ A i c := by
  by_cases hc : c = j
  · simp [hc, hp]
  · let E := Matrix.transvection j c (-(A i c / a))
    have hrel : MatEq A (A * E) := ⟨1, E, by simp,
      by simp [E, Matrix.det_transvection_of_ne _ _ (Ne.symm hc) _], by simp⟩
    have hentry : (A * E) i c = A i c % a := by
      rw [Matrix.mul_transvection_apply_same, hp]
      have h := Int.emod_add_mul_ediv (A i c) a
      linarith only [h, show a * -(A i c / a) = -(a * (A i c / a)) by ring]
    have hz : A i c % a = 0 := by
      by_contra hn
      have h := hmin (A * E) hrel i c (hentry ▸ hn)
      rw [hentry] at h
      have hlt := Int.emod_lt_abs (A i c) ha
      rw [Int.abs_eq_natAbs] at hlt
      exact (not_lt_of_ge h) (by
        simpa only [Int.natAbs_natCast] using Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg _ ha) hlt)
    exact Int.dvd_of_emod_eq_zero hz

private theorem nonnegative_singleton (a : ℤ) :
    MatEq (Matrix.diagonal (fun _ : Fin 1 => a))
      (Matrix.diagonal (fun _ : Fin 1 => (a.natAbs : ℤ))) := by
  by_cases h : 0 ≤ a
  · simpa [Int.natAbs_of_nonneg h] using matEq_refl (Matrix.diagonal (fun _ : Fin 1 => a))
  · refine ⟨-1, 1, Matrix.isUnit_det_of_right_inverse (B := -1) (by simp), by simp, ?_⟩
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [abs_of_neg (lt_of_not_ge h)]

set_option maxHeartbeats 800000 in
private theorem smith_fin (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ d : Fin n → ℤ, (∀ i, 0 ≤ d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      MatEq A (Matrix.diagonal d) := by
  induction n with
  | zero =>
    have hz : A = 0 := by ext i; exact Fin.elim0 i
    subst A
    exact ⟨0, by simp, by simp, by change MatEq 0 (Matrix.diagonal (fun _ : Fin 0 => 0)); rw [Matrix.diagonal_zero]; exact matEq_refl _⟩
  | succ n ih =>
    by_cases hz : A = 0
    · subst A
      exact ⟨0, by simp, by simp, by simpa using matEq_refl (0 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)⟩
    · let S (k : ℕ) := ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, MatEq A B ∧
        ∃ i j, B i j ≠ 0 ∧ (B i j).natAbs = k
      let := Classical.decPred S
      have hS : ∃ k, S k := by
        obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
          by_contra! h
          exact hz (Matrix.ext h)
        exact ⟨_, A, matEq_refl A, i, j, hij, rfl⟩
      obtain ⟨B, hAB, i, j, hij, hnat⟩ := Nat.find_spec hS
      let a := B i j
      let e := finSplit n
      let f := Equiv.swap 0 i
      let g := Equiv.swap 0 j
      let C := Matrix.reindex e e (B.submatrix f g)
      let M := Matrix.reindex e e A
      have hMC : MatEq M C := matEq_reindex e (matEq_trans hAB (matEq_submatrix B f g))
      have hmin (N : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ) (hMN : MatEq M N)
          (r s) (hn : N r s ≠ 0) : a.natAbs ≤ (N r s).natAbs := by
        rw [show a.natAbs = Nat.find hS from hnat]
        apply Nat.find_min'
        refine ⟨Matrix.reindex e.symm e.symm N, ?_, e.symm r, e.symm s, ?_⟩
        · simpa [M, Matrix.reindex_apply, Matrix.submatrix_submatrix] using matEq_reindex e.symm hMN
        · simpa [Matrix.reindex_apply] using hn
      let o : Fin 1 ⊕ Fin n := Sum.inl 0
      have hp : C o o = a := by simp [C, e, o, Matrix.reindex_apply, f, g, a]
      have hC₁ : C.toBlocks₁₁ = Matrix.diagonal (fun _ : Fin 1 => a) := by
        ext r s
        rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        exact hp
      let X : Matrix (Fin n) (Fin 1) ℤ := fun r s => C.toBlocks₂₁ r s / a
      let Y : Matrix (Fin 1) (Fin n) ℤ := fun r s => C.toBlocks₁₂ r s / a
      have hx : X * C.toBlocks₁₁ = C.toBlocks₂₁ := by
        rw [hC₁]
        ext r s
        rw [Matrix.mul_diagonal, Subsingleton.elim s 0]
        exact Int.ediv_mul_cancel (min_pivot_col hij (fun N h => hmin N (matEq_trans hMC h))
          hp (Sum.inr r))
      have hy : C.toBlocks₁₁ * Y = C.toBlocks₁₂ := by
        rw [hC₁]
        ext r s
        rw [Matrix.diagonal_mul, Subsingleton.elim r 0, mul_comm]
        exact Int.ediv_mul_cancel (min_pivot_row hij (fun N h => hmin N (matEq_trans hMC h))
          hp (Sum.inr s))
      let D := C.toBlocks₂₂ - X * C.toBlocks₁₂
      let F := Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => a)) 0 0 D
      have hMF : MatEq M F := by
        apply matEq_trans hMC
        have hc := matEq_pivot _ _ _ C.toBlocks₂₂ X Y hx hy
        rw [Matrix.fromBlocks_toBlocks, hC₁] at hc
        exact hc
      have hD (r s : Fin n) : a ∣ D r s := by
        let E := Matrix.transvection o (Sum.inr r) (1 : ℤ)
        have hne : o ≠ Sum.inr r := Sum.inl_ne_inr
        have hFE : MatEq F (E * F) := ⟨E, 1,
          by simp [E, Matrix.det_transvection_of_ne _ _ hne _], by simp, by simp⟩
        have hp' : (E * F) o o = a := by
          simp [E, Matrix.transvection_mul_apply_same, F, o]
        have hd := min_pivot_row hij (fun N h => hmin N (matEq_trans (matEq_trans hMF hFE) h))
          hp' (Sum.inr s)
        simpa [E, Matrix.transvection_mul_apply_same, F, o] using hd
      obtain ⟨d, hnonneg, hchain, hd⟩ := ih D
      have hda (i : Fin n) : (a.natAbs : ℤ) ∣ d i := by
        obtain ⟨U,V,_,_,he⟩ := hd
        have hh := dvd_entry_mul (U * D) V
          (.inl (dvd_entry_mul U D (.inr hD))) i i
        rw [he, Matrix.diagonal_apply_eq] at hh
        exact Int.natAbs_dvd.mpr hh
      refine ⟨Fin.cons (a.natAbs : ℤ) d, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => hnonneg i) i
        simp
      · intro i j hj
        induction i using Fin.cases <;> induction j using Fin.cases
        · exact dvd_rfl
        · exact hda _
        · simp at hj
        · exact hchain _ _ (Fin.succ_le_succ_iff.mp hj)
      · have heq := matEq_trans hMF (matEq_blocks (nonnegative_singleton a) hd)
        rw [← finSplit_diagonal] at heq
        have h := matEq_reindex e.symm heq
        change MatEq ((Matrix.reindex e e).symm ((Matrix.reindex e e) A))
          ((Matrix.reindex e e).symm ((Matrix.reindex e e) (Matrix.diagonal _))) at h
        simpa only [Equiv.symm_apply_apply] using h

private def eigenvalue (n : ℕ) (s : Vertex n) : ℕ := 2 * s.card

private theorem eigen_split (n : ℕ) :
    Matrix.reindex (vertexSplit n) (vertexSplit n)
        (Matrix.diagonal fun s => (eigenvalue (n+1) s : ℤ)) =
      Matrix.fromBlocks (Matrix.diagonal fun s => (eigenvalue n s : ℤ)) 0 0
        ((Matrix.diagonal fun s => (eigenvalue n s : ℤ)) + 2 • 1) := by
  ext (s|s) (t|t) <;>
    simp [Matrix.reindex_apply, eigenvalue, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.ofNat_apply]
  split_ifs <;> ring

private theorem hadamard_lap (n : ℕ) :
    ∃ H : Matrix (Vertex n) (Vertex n) ℤ,
      H * H = 2 ^ n • 1 ∧ H * laplacian n = (Matrix.diagonal fun s => (eigenvalue n s : ℤ)) * H := by
  induction n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [lap_zero]
    have h : (fun s => (eigenvalue 0 s : ℤ)) = 0 := by
      funext s
      simp [eigenvalue, eq_empty_of_isEmpty s]
    simp [h]
  | succ n ih =>
    obtain ⟨H, hh, hl⟩ := ih
    let e := Matrix.reindexAlgEquiv ℤ ℤ (vertexSplit n)
    let X := Matrix.fromBlocks H H H (-H)
    refine ⟨e.symm X, e.injective ?_, e.injective ?_⟩
    · rw [map_mul, e.apply_symm_apply, map_nsmul, map_one,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_inj]
      simp [hh, pow_succ, Nat.mul_two]
    · simp only [map_mul, e.apply_symm_apply, e, Matrix.coe_reindexAlgEquiv, lap_split, eigen_split]
      simp only [X, splitLaplacian, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj,
        two_nsmul, Matrix.mul_neg, Matrix.neg_mul, mul_add, add_mul, Matrix.one_mul, Matrix.mul_one,
        zero_mul, zero_add, add_zero, hl]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

private theorem map_diagonal_ring {R S ι : Type*} [Semiring R] [Semiring S]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (v : ι → R) :
    f.mapMatrix (Matrix.diagonal v) = Matrix.diagonal (f ∘ v) :=
  Matrix.diagonal_map (map_zero f)

private theorem odd_diag_card (n p k : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    nullCard ((Int.castRingHom (ZMod (p ^ k))).mapMatrix (laplacian n)) =
      nullCard (Matrix.diagonal fun s => (eigenvalue n s : ZMod (p ^ k))) := by
  let f := Int.castRingHom (ZMod (p ^ k))
  obtain ⟨H, hh, hl⟩ := hadamard_lap n
  have hu : IsUnit ((2 ^ n : ℕ) : ZMod (p ^ k)) :=
    (ZMod.unitOfCoprime _ (Nat.coprime_pow_primes n k Nat.prime_two hp (Ne.symm hne))).isUnit
  have hH : IsUnit (f.mapMatrix H) := by
    have hx := congrArg f.mapMatrix hh
    rw [map_mul, map_nsmul, map_one] at hx
    have hcast := hu.map (algebraMap (ZMod (p ^ k)) (Matrix (Vertex n) (Vertex n) (ZMod (p ^ k))))
    have hn : IsUnit ((2 ^ n : ℕ) • (1 : Matrix (Vertex n) (Vertex n) (ZMod (p ^ k)))) := by
      have heq : (algebraMap (ZMod (p ^ k)) (Matrix (Vertex n) (Vertex n) (ZMod (p ^ k))))
          ((2 ^ n : ℕ) : ZMod (p ^ k)) = (2 ^ n : ℕ) • 1 := by
        rw [map_natCast, nsmul_eq_mul, mul_one]
      rwa [heq] at hcast
    exact isUnit_of_mul_isUnit_left (hx ▸ hn)
  have h := congrArg f.mapMatrix hl
  rw [map_mul, map_mul, map_diagonal_ring] at h
  have hc : f ∘ (fun s => (eigenvalue n s : ℤ)) =
      (fun s => (eigenvalue n s : ZMod (p ^ k))) := by
    funext s
    exact Int.cast_natCast _
  rw [hc] at h
  exact nullCard_eq (matEq_similar ((Matrix.isUnit_iff_isUnit_det _).1 hH) h)

private theorem smith_exists (n : ℕ) :
    ∃ d : Fin (2 ^ n) → ℤ, SmithDiagonal (laplacian n) d := by
  let e : Fin (2 ^ n) ≃ Vertex n := Fintype.equivOfCardEq (by simp [Fintype.card_finset])
  obtain ⟨d, hp, hdiv, h⟩ := smith_fin _ (Matrix.reindex e.symm e.symm (laplacian n))
  exact ⟨d, hp, hdiv, e, h⟩

private theorem smith_diag_card {n : ℕ} {d : Fin (2 ^ n) → ℤ}
    (hs : SmithDiagonal (laplacian n) d) (m : ℕ) :
    nullCard ((Int.castRingHom (ZMod m)).mapMatrix (laplacian n)) =
      nullCard (Matrix.diagonal fun i => ((d i).natAbs : ZMod m)) := by
  obtain ⟨hp, _, e, h⟩ := hs
  let f := Int.castRingHom (ZMod m)
  have hmap := matEq_map (ι := Fin (2^n)) f h
  rw [map_diagonal_ring] at hmap
  have he : f ∘ d = fun i => ((d i).natAbs : ZMod m) := by
    funext i
    change (d i : ZMod m) = _
    exact (congrArg (Int.castRingHom (ZMod m)) (Int.eq_natAbs_of_nonneg (hp i))).trans (Int.cast_natCast _)
  rw [he] at hmap
  refine (?_ : nullCard (Matrix.reindex e.symm e.symm (f.mapMatrix (laplacian n))) =
    nullCard ((Int.castRingHom (ZMod m)).mapMatrix (laplacian n))).symm.trans (nullCard_eq hmap)
  exact nullCard_reindex e.symm _

private theorem smith_odd_above {n : ℕ} {d : Fin (2 ^ n) → ℤ}
    (hs : SmithDiagonal (laplacian n) d) (p k : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    above (Int.natAbs ∘ d) p k = above (eigenvalue n) p k := by
  apply diag_above_eq _ _ p k hp (by simp [Fintype.card_finset])
  intro j _
  exact (smith_diag_card hs (p ^ j)).symm.trans (odd_diag_card n p j hp hne)

private theorem multiplicity_profile {m : ℕ} (d : Fin m → ℤ) (p k : ℕ) :
    S_mo_444177.multiplicity d p k = profile (Int.natAbs ∘ d) p k := by
  unfold S_mo_444177.multiplicity profile
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · exact And.right
  · exact fun h => ⟨fun he => h.2 (by simp [he]), h⟩

private theorem eigen_profile (n p k : ℕ) :
    profile (eigenvalue n) p k = oddMultiplicity n p k := by
  let T := (Finset.Icc 1 n).filter (fun i => p ^ k ∣ 2 * i ∧ ¬ p ^ (k+1) ∣ 2 * i)
  have hT : (Finset.univ.filter fun s : Vertex n =>
      p ^ k ∣ eigenvalue n s ∧ ¬ p ^ (k + 1) ∣ eigenvalue n s) =
        Finset.univ.filter (fun s : Vertex n => s.card ∈ T) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_Icc]
    change (p ^ k ∣ 2 * s.card ∧ ¬ p ^ (k + 1) ∣ 2 * s.card) ↔
      (1 ≤ s.card ∧ s.card ≤ n) ∧ (p ^ k ∣ 2 * s.card ∧ ¬ p ^ (k + 1) ∣ 2 * s.card)
    refine ⟨fun h => ⟨⟨?_, ?_⟩, h⟩, And.right⟩
    · by_contra! he
      exact h.2 (by simp [show s.card = 0 by omega])
    · simpa using Finset.card_le_univ s
  rw [profile, hT, ← Finset.sum_card_fiberwise_eq_card_filter, oddMultiplicity]
  simp only [T, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have h : (Finset.univ.filter fun s : Vertex n => s.card = j).card = n.choose j := by
    simp [Finset.card_powersetCard]
  rw [h]

private theorem smith_nullity {n : ℕ} {d : Fin (2 ^ n) → ℤ}
    (hs : SmithDiagonal (laplacian n) d) :
    (Finset.univ.filter fun i => d i = 0).card = 1 := by
  let M := Finset.univ.sup (fun i => (d i).natAbs)
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (3 + 2 * n + M)
  have he := smith_odd_above hs p 1 hp (by omega)
  have crit (a : ℕ) (ha : a < p) : p ∣ a ↔ a = 0 :=
    ⟨fun h => by by_contra! hz; exact (Nat.not_le_of_gt ha) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h),
      fun h => h ▸ dvd_zero p⟩
  have hl (i : Fin (2 ^ n)) : p ∣ (d i).natAbs ↔ d i = 0 := by
    have hm : (d i).natAbs ≤ M := Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ i)
    rw [crit _ (by omega), Int.natAbs_eq_zero]
  have hr (s : Vertex n) : p ∣ eigenvalue n s ↔ s = ∅ := by
    have hm : s.card ≤ n := by simpa using s.card_le_univ
    rw [crit _ (by unfold eigenvalue; omega)]
    simp [eigenvalue]
  have hsingle : (Finset.univ.filter fun s : Vertex n => s = ∅) = {∅} := by
    ext s
    simp
  simpa only [above, Function.comp_apply, pow_one, hl, hr, hsingle,
    Finset.card_singleton] using he

/-- Integral Smith form, nullity, and the odd-prime multiplicities. -/
theorem partThree (n : ℕ) :
    ∃ d : Fin (2 ^ n) → ℤ, SmithDiagonal (laplacian n) d ∧
      (Finset.univ.filter fun i => d i = 0).card = 1 ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → S_mo_444177.multiplicity d p k = oddMultiplicity n p k := by
  obtain ⟨d, hd⟩ := smith_exists n
  refine ⟨d, hd, smith_nullity hd, fun p k hp hne => ?_⟩
  rw [multiplicity_profile, ← eigen_profile, profile_eq, profile_eq,
    smith_odd_above hd p k hp hne, smith_odd_above hd p (k+1) hp hne]

private theorem modTwoCard {d : Fin (2 ^ 13) → ℤ}
    (hs : SmithDiagonal (laplacian 13) d) (v : Vertex 13 → ℕ)
    (hh : MatEq ((Int.castRingHom (ZMod 32768)).mapMatrix (laplacian 13))
      (Matrix.diagonal fun i => (v i : ZMod 32768)))
    (r : ℕ) (hr : r ≤ 15) :
    above (Int.natAbs ∘ d) 2 r = above v 2 r := by
  apply diag_above_eq _ _ 2 r Nat.prime_two (by simp [Fintype.card_finset])
  intro j hj
  let f := ZMod.castHom (m := 2 ^ j) (n := 32768)
    (pow_dvd_pow 2 (hj.trans hr)) (ZMod (2 ^ j))
  have h := matEq_map f hh
  rw [map_diagonal_ring] at h
  have h₁ : f.mapMatrix ((Int.castRingHom (ZMod 32768)).mapMatrix (laplacian 13)) =
      (Int.castRingHom (ZMod (2 ^ j))).mapMatrix (laplacian 13) := by
    ext a b
    simp
  have h₂ : f ∘ (fun i => (v i : ZMod 32768)) = fun i => (v i : ZMod (2 ^ j)) := by
    funext i
    exact map_natCast f _
  rw [h₁, h₂] at h
  exact (smith_diag_card hs (2 ^ j)).symm.trans (nullCard_eq h)

set_option maxRecDepth 1000 in
/-- A diagonal certificate modulo $2^{15}$ determines the 2-primary multiplicities. -/
theorem twoProfile_of_diagonal {d : Fin (2 ^ 13) → ℤ}
    (hs : SmithDiagonal (laplacian 13) d) (v : Vertex 13 → ℕ)
    (hh : MatEq ((Int.castRingHom (ZMod 32768)).mapMatrix (laplacian 13))
      (Matrix.diagonal fun i => (v i : ZMod 32768)))
    (hv₁ : above v 2 15 = 1)
    (hv₂ : ∀ k < 15, profile v 2 k = twoMultiplicities13.getD k 0)
    (k : ℕ) : S_mo_444177.multiplicity d 2 k = twoMultiplicities13.getD k 0 := by
  by_cases hk : k < 15
  · rw [multiplicity_profile, profile_eq, modTwoCard hs v hh k hk.le,
      modTwoCard hs v hh (k+1) (by omega), ← profile_eq, hv₂ k hk]
  · have he : Finset.univ.filter (fun i => d i = 0) =
        Finset.univ.filter (fun i => 2 ^ 15 ∣ (d i).natAbs) := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        have hi' : d i = 0 := (Finset.mem_filter.mp hi).2
        simp [hi']
      · change above (Int.natAbs ∘ d) 2 15 ≤ _
        rw [modTwoCard hs v hh 15 le_rfl, hv₁, smith_nullity hs]
    have hempty : (Finset.univ.filter fun i =>
        d i ≠ 0 ∧ 2 ^ k ∣ (d i).natAbs ∧ ¬ 2 ^ (k + 1) ∣ (d i).natAbs) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have hm := (pow_dvd_pow 2 (by omega : 15 ≤ k)).trans h.2.1
      have hz : i ∈ Finset.univ.filter (fun i => d i = 0) := by
        rw [he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      exact h.1 (Finset.mem_filter.mp hz).2
    rw [S_mo_444177.multiplicity, hempty, Finset.card_empty]
    symm
    apply List.getD_eq_default
    exact Nat.le_of_not_gt hk

private abbrev WBase : Nat := 4294967296
private abbrev WMod : Nat := 32768
private abbrev WPad : Nat := 2147483648
private abbrev WZ := ZMod 32768

private def digit (a i : Nat) : Nat := (a >>> (32 * i)) % WMod

private def mask : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, d => d + WBase * mask n d

private def good : Nat → Nat → Prop
  | 0, a => a = 0
  | n+1, a => a % WBase < WMod ∧ good n (a / WBase)

private theorem good_head {n a : Nat} (h : good (n+1) a) : a % WBase < WMod := h.1

private theorem good_tail {n a : Nat} (h : good (n+1) a) : good n (a / WBase) := h.2

private theorem digit_zero (a : Nat) : digit a 0 = a % WMod := rfl

private theorem digit_succ (a i : Nat) : digit a (i+1) = digit (a / WBase) i := by
  simp only [digit, Nat.mul_succ, Nat.add_comm (32 * i), Nat.shiftRight_add]
  rw [Nat.shiftRight_eq_div_pow a 32]

private theorem good_digit_zero {n a : Nat} (h : good (n+1) a) : digit a 0 = a % WBase := by
  rw [digit_zero, ← Nat.mod_mod_of_dvd a (show WMod ∣ WBase by decide),
    Nat.mod_eq_of_lt h.1]

private theorem split_sub (b a c x y : Nat) (h : x ≤ y) (h' : c ≤ a) :
    (y + b * a) - (x + b * c) = y - x + b * (a-c) := by
  have h₁ := Nat.sub_add_cancel h
  have h₂ := Nat.sub_add_cancel h'
  have he : y + b * a = (y - x + b * (a-c)) + (x + b*c) := by
    calc
      _ = (y - x + x) + b * ((a-c)+c) := by rw [h₁,h₂]
      _ = _ := by ring
  rw [he, Nat.add_sub_cancel]

private theorem good_ge_prod {n a v q : Nat} (ha : good n a) (hv : good n v) (hq : q < WMod) :
    q*v ≤ a + mask n WPad := by
  induction n generalizing a v with
  | zero =>
    change a = 0 at ha
    change v = 0 at hv
    simp [ha,hv,mask]
  | succ n ih =>
    have htail := ih ha.2 hv.2
    have hl : q * (v % WBase) ≤ WPad :=
      (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hv.1)).trans (by decide)
    have h₁ := Nat.mod_add_div a WBase
    have h₂ := Nat.mod_add_div v WBase
    calc
      q*v = q*(v % WBase) + WBase*(q*(v/WBase)) := by
        calc
          _ = q*(v % WBase + WBase*(v/WBase)) := by rw [h₂]
          _ = _ := by ring
      _ ≤ (a % WBase + WPad) + WBase*(a / WBase + mask n WPad) :=
        Nat.add_le_add (hl.trans (Nat.le_add_left ..)) (Nat.mul_le_mul_left _ htail)
      _ = a + mask (n+1) WPad := by
        rw [mask, Nat.mul_add]
        calc
          _ = (a % WBase + WBase * (a / WBase)) + (WPad + WBase * mask n WPad) := by ac_rfl
          _ = _ := by rw [h₁]

private theorem raw_sub_decomp {n a v q : Nat}
    (ha : good (n+1) a) (hv : good (n+1) v) (hq : q < WMod) :
    a + mask (n+1) WPad - q*v =
    (a % WBase + WPad - q*(v % WBase)) + WBase*(a / WBase + mask n WPad - q*(v / WBase)) := by
  have hl : q * (v % WBase) ≤ WPad :=
    (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hv.1)).trans (by decide)
  have htail := good_ge_prod ha.2 hv.2 hq
  have h₁ : a + mask (n+1) WPad = a % WBase + WPad + WBase*(a / WBase + mask n WPad) := by
    rw [mask, Nat.mul_add]
    calc
      _ = (a % WBase + WBase * (a / WBase)) + (WPad + WBase * mask n WPad) := by rw [Nat.mod_add_div]
      _ = _ := by ac_rfl
  have h₂ : q*v = q*(v%WBase) + WBase*(q*(v/WBase)) := by
    calc
      _ = q*(v % WBase + WBase*(v/WBase)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [h₁,h₂,split_sub _ _ _ _ _ (hl.trans (Nat.le_add_left ..)) htail]

private theorem raw_sub_low_lt {n a v q : Nat} (ha : good (n+1) a) :
    a % WBase + WPad - q*(v % WBase) < WBase := by
  exact (Nat.sub_le _ _).trans_lt
    ((Nat.add_lt_add_right (good_head ha) _).trans_le (by decide))

private theorem shift_land (a b i : Nat) :
    (a &&& b) >>> i = (a >>> i) &&& (b >>> i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp

private theorem mask_head (n : Nat) : mask (n+1) (WMod-1) % WBase = WMod-1 := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]

private theorem mask_tail (n : Nat) : mask (n+1) (WMod-1) / WBase = mask n (WMod-1) := by
  rw [mask, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide : WMod-1 < WBase), zero_add]

private theorem masked_head (n a : Nat) :
    (a &&& mask (n+1) (WMod-1)) % WBase = a % WMod := by
  rw [show WBase = 2^32 from rfl, Nat.and_mod_two_pow]
  change ((a % WBase) &&& (mask (n+1) (WMod-1) % WBase)) = _
  rw [mask_head, show WMod-1 = 2^15-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd a (by decide : WMod ∣ WBase)]

private theorem masked_tail (n a : Nat) :
    (a &&& mask (n+1) (WMod-1)) / WBase = (a / WBase) &&& mask n (WMod-1) := by
  change (a &&& mask (n+1) (WMod-1)) / 2^32 = _
  rw [← Nat.shiftRight_eq_div_pow, shift_land, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact congrArg (Nat.land (a / WBase)) (mask_tail n)

private theorem good_mask (n a : Nat) : good n (a &&& mask n (WMod-1)) := by
  induction n generalizing a with
  | zero => simp [good, mask]
  | succ n ih =>
    exact ⟨by rw [masked_head]; exact Nat.mod_lt _ (by decide),
      (masked_tail n a).symm ▸ ih (a / WBase)⟩

private theorem digit_sub (n a v q : Nat) (ha : good n a) (hv : good n v) (hq : q < WMod)
    (j : Nat) (hj : j < n) :
    (digit ((a + mask n WPad - q*v) &&& mask n (WMod-1)) j : WZ) =
      (digit a j : WZ) - (q : WZ) * (digit v j : WZ) := by
  induction n generalizing a v j with
  | zero => omega
  | succ n ih =>
    have hd := raw_sub_decomp ha hv hq
    have hlt := raw_sub_low_lt (q := q) (v := v) ha
    cases j with
    | zero =>
      rw [good_digit_zero (good_mask (n+1) _), masked_head, hd,
        good_digit_zero ha, good_digit_zero hv, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        show (WBase : WZ) = 0 by decide, zero_mul, add_zero, Nat.cast_sub (by
          exact (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hv.1)).trans
            ((by decide : WMod * WMod ≤ WPad).trans (Nat.le_add_left ..))),
        Nat.cast_add, Nat.cast_mul, show (WPad : WZ) = 0 by decide, add_zero]
    | succ j =>
      rw [digit_succ, digit_succ a, digit_succ v, masked_tail, hd,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
      exact ih _ _ ha.2 hv.2 j (Nat.lt_of_succ_lt_succ hj)


private structure Pivot where
  exponent : ℕ
  row : ℕ
  col : ℕ
  inverse : ℕ

private def swapIndex (r i : ℕ) : ℕ :=
  if i = 0 then r else if i = r then 0 else i

private theorem swapIndex_eq {n : ℕ} (r : Fin (n+1)) (i : Fin (n+1)) :
    swapIndex r.val i.val = (Equiv.swap 0 r i).val := by
  simp only [swapIndex, Equiv.swap_apply_def, ← Fin.val_eq_val, Fin.val_zero]
  split_ifs <;> rfl

private theorem singletonScale {R : Type*} [CommRing R] (a u : R) (hu : IsUnit u) :
    MatEq (Matrix.diagonal (fun _ : Fin 1 => a)) (Matrix.diagonal fun _ => a*u) := by
  refine ⟨1, Matrix.diagonal (fun _ => u), by simp, ?_, by simp⟩
  simpa using hu

private def pivotEntry (a : ℕ → ℕ → ℕ) (p : Pivot) (i j : ℕ) : ℕ :=
  a (swapIndex p.row i) (swapIndex p.col j)

private theorem numeric_pivot {n : ℕ} (a : ℕ → ℕ → ℕ) (p : Pivot)
    (hr : p.row < n+1) (hc : p.col < n+1) (hu : p.inverse % 2 = 1)
    (hp : pivotEntry a p 0 0 * p.inverse % 32768 = (2 ^ p.exponent) % 32768)
    (hall : ∀ i < n+1, pivotEntry a p i 0 % 2 ^ p.exponent = 0 ∧
      pivotEntry a p 0 i % 2 ^ p.exponent = 0) :
    MatEq (Matrix.reindex (finSplit n) (finSplit n)
        (fun (i j : Fin (n+1)) => (a i.val j.val : WZ)))
      (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => (2 : WZ) ^ p.exponent) 0 0
        (fun (i j : Fin n) => (pivotEntry a p (i.val+1) (j.val+1) : WZ) -
          ((pivotEntry a p (i.val+1) 0 / 2 ^ p.exponent : ℕ) : WZ) *
          (p.inverse : WZ) * (pivotEntry a p 0 (j.val+1) : WZ))) := by
  let row : Fin (n+1) := ⟨p.row, hr⟩
  let col : Fin (n+1) := ⟨p.col, hc⟩
  let e := finSplit n
  let A : Matrix (Fin (n+1)) (Fin (n+1)) WZ := fun i j => (a i.val j.val : WZ)
  let C := Matrix.reindex e e (A.submatrix (Equiv.swap 0 row) (Equiv.swap 0 col))
  have hC : MatEq (Matrix.reindex e e A) C :=
    matEq_reindex e (matEq_submatrix A (Equiv.swap 0 row) (Equiv.swap 0 col))
  let p0 := pivotEntry a p 0 0
  let u := (p.inverse : WZ)
  let d := 2 ^ p.exponent
  have hu' : IsUnit u := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (p := 2) (d := 15) Nat.prime_two (by decide)).2
    rw [Nat.dvd_iff_mod_eq_zero, hu]
    decide
  have hp' : (p0 : WZ) * u = (d : WZ) := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hp
  have he (i j : Fin 1 ⊕ Fin n) :
      C i j = (pivotEntry a p (e.symm i).val (e.symm j).val : WZ) := by
    change (a (Equiv.swap 0 row (e.symm i)).val (Equiv.swap 0 col (e.symm j)).val : WZ) = _
    change _ = (a (swapIndex row.val (e.symm i).val) (swapIndex col.val (e.symm j).val) : WZ)
    rw [swapIndex_eq row, swapIndex_eq col]
  have h₁₁ : C.toBlocks₁₁ = Matrix.diagonal (fun _ => (p0 : WZ)) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    change C (Sum.inl 0) (Sum.inl 0) = _
    simp [he, e, p0]
  let X : Matrix (Fin n) (Fin 1) WZ := fun i _ =>
    (pivotEntry a p (i.val+1) 0 / d : ℕ) * u
  let Y : Matrix (Fin 1) (Fin n) WZ := fun _ j =>
    (pivotEntry a p 0 (j.val+1) / d : ℕ) * u
  have castDiv (x : ℕ) (hx : x % d = 0) :
      ((x / d : ℕ) : WZ) * (d : WZ) = x := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx)]
  have hx : X * C.toBlocks₁₁ = C.toBlocks₂₁ := by
    rw [h₁₁]
    ext i j
    rw [Matrix.mul_diagonal, Subsingleton.elim j 0]
    change ((pivotEntry a p (i.val+1) 0 / d : ℕ) : WZ) * u * (p0 : WZ) =
      C (Sum.inr i) (Sum.inl 0)
    rw [mul_assoc, mul_comm u, hp', castDiv (pivotEntry a p (i.val+1) 0) ((hall _ i.succ.isLt).1), he]
    simp [e]
  have hy : C.toBlocks₁₁ * Y = C.toBlocks₁₂ := by
    rw [h₁₁]
    ext i j
    rw [Matrix.diagonal_mul, Subsingleton.elim i 0]
    change (p0 : WZ) * (((pivotEntry a p 0 (j.val+1) / d : ℕ) : WZ) * u) =
      C (Sum.inl 0) (Sum.inr j)
    rw [mul_left_comm, hp', castDiv (pivotEntry a p 0 (j.val+1)) ((hall _ j.succ.isLt).2), he]
    simp [e]
  let Z : Matrix (Fin n) (Fin n) WZ := fun i j =>
    (pivotEntry a p (i.val+1) (j.val+1) : WZ) -
      ((pivotEntry a p (i.val+1) 0 / d : ℕ) : WZ) * u *
      (pivotEntry a p 0 (j.val+1) : WZ)
  have hs : C.toBlocks₂₂ - X * C.toBlocks₁₂ = Z := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    change C (Sum.inr i) (Sum.inr j) - X i 0 * C (Sum.inl 0) (Sum.inr j) = _
    simp only [he, e, finSplit_inl, finSplit_inr, X, Fin.val_zero, Fin.val_succ, Z]
  have heq := matEq_pivot _ _ _ C.toBlocks₂₂ X Y hx hy
  rw [Matrix.fromBlocks_toBlocks, h₁₁, hs] at heq
  have hunit := singletonScale (p0 : WZ) u hu'
  rw [hp', Nat.cast_pow, Nat.cast_two] at hunit
  exact matEq_trans hC (matEq_trans heq (matEq_blocks hunit (matEq_refl Z)))

private structure WideState where
  rows : List ℕ
  cols : List ℕ

private def rowAt (s : WideState) (i : ℕ) : ℕ := s.rows[i]?.getD 0

private def colAt (s : WideState) (j : ℕ) : ℕ := s.cols[j]?.getD 0

private def entry (s : WideState) (i j : ℕ) : ℕ := digit (rowAt s i) (colAt s j)

private def removeSwap (xs : List ℕ) (r : ℕ) : List ℕ :=
  (xs.set r (xs[0]?.getD 0)).drop 1

@[simp] private theorem removeSwap_len (xs : List ℕ) (r : ℕ) :
    (removeSwap xs r).length = xs.length - 1 := by simp [removeSwap]

private def fastStep (s : WideState) (w : ℕ) (p : Pivot) : WideState :=
  let top := rowAt s p.row
  let col := colAt s p.col
  let power := 2 ^ p.exponent
  let high := mask w WPad
  let low := mask w (WMod-1)
  { rows := (removeSwap s.rows p.row).map fun a =>
      let q := (digit a col / power * p.inverse) % WMod
      (a + high - q*top) &&& low
    cols := removeSwap s.cols p.col }

private def pivotValid (s : WideState) (n : ℕ) (p : Pivot) : Bool :=
  let a := pivotEntry (entry s) p
  let d := 2 ^ p.exponent
  p.row < n && p.col < n && p.inverse % 2 == 1 &&
    a 0 0 * p.inverse % WMod == d % WMod &&
    (List.range n).all (fun i => a i 0 % d == 0 && a 0 i % d == 0)

private def verifyFast (s : WideState) (w : ℕ) (n : ℕ) (steps : List Pivot) : Bool :=
  match n, steps with
  | 0, [] => true
  | n+1, p :: rest => pivotValid s (n+1) p && verifyFast (fastStep s w p) w n rest
  | _, _ => false

private def stateMatrix (s : WideState) (n : ℕ) : Matrix (Fin n) (Fin n) WZ :=
  fun i j => (entry s i.val j.val : WZ)

private def stateValid (s : WideState) (w n : ℕ) : Prop :=
  s.rows.length = n ∧ s.cols.length = n ∧
    (∀ a ∈ s.rows, good w a) ∧ (∀ j ∈ s.cols, j < w)

private theorem get_keep {xs : List ℕ} {r i : ℕ} (hi : i+1 < xs.length) :
    (removeSwap xs r)[i]? = xs[swapIndex r (i+1)]? := by
  unfold removeSwap swapIndex
  simp only [List.getElem?_drop, Nat.add_comm 1 i, Nat.succ_ne_zero, if_false,
    List.getElem?_set]
  by_cases h : i+1 = r
  · subst r
    have hz : 0 < xs.length := by omega
    simp [hi, List.getElem?_eq_getElem hz]
  · simp [h, Ne.symm h]

private theorem swapIndex_lt {r i n : ℕ} (hr : r < n) (hi : i < n) :
    swapIndex r i < n := by
  unfold swapIndex
  split_ifs <;> omega

private theorem get_row_mem {s : WideState} {i : ℕ} (h : i < s.rows.length) :
    rowAt s i ∈ s.rows := by
  simp [rowAt, List.getElem?_eq_getElem h]

private theorem get_col_mem {s : WideState} {i : ℕ} (h : i < s.cols.length) :
    colAt s i ∈ s.cols := by
  simp [colAt, List.getElem?_eq_getElem h]

private theorem keep_mem {xs : List ℕ} {r a : ℕ} (h : a ∈ removeSwap xs r) : a ∈ xs := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have hi' : i+1 < xs.length := by
    rw [removeSwap_len] at hi
    omega
  have hget := get_keep (r := r) hi'
  rw [List.getElem?_eq_getElem hi, he] at hget
  exact List.mem_of_getElem? hget.symm


private theorem fast_valid {s : WideState} {w n : ℕ} (h : stateValid s w (n+1)) (p : Pivot) :
    stateValid (fastStep s w p) w n := by
  refine ⟨by simp [fastStep, h.1], by simp [fastStep, h.2.1], ?_, ?_⟩
  · intro a ha
    simp only [fastStep, List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact good_mask _ _
  · intro b hb
    exact h.2.2.2 b (keep_mem hb)

private theorem fast_entry {s : WideState} {w n : ℕ} (h : stateValid s w (n+1))
    {p : Pivot} (hr : p.row < n+1) (hc : p.col < n+1) (i j : Fin n) :
    stateMatrix (fastStep s w p) n i j =
      (pivotEntry (entry s) p (i.val+1) (j.val+1) : WZ) -
      ((pivotEntry (entry s) p (i.val+1) 0 / 2 ^ p.exponent : ℕ) : WZ) *
      (p.inverse : WZ) * (pivotEntry (entry s) p 0 (j.val+1) : WZ) := by
  let r := swapIndex p.row (i.val+1)
  let c := swapIndex p.col (j.val+1)
  have hri : r < s.rows.length := by rw [h.1]; exact swapIndex_lt hr i.succ.isLt
  have hcj : c < s.cols.length := by rw [h.2.1]; exact swapIndex_lt hc j.succ.isLt
  have hrr : p.row < s.rows.length := by rwa [h.1]
  have hrgood := h.2.2.1 _ (get_row_mem hri)
  have htgood := h.2.2.1 _ (get_row_mem hrr)
  have hcol := h.2.2.2 _ (get_col_mem hcj)
  let f : ℕ → ℕ := fun a =>
    let q := (digit a (colAt s p.col) / 2^p.exponent * p.inverse) % WMod
    (a + mask w WPad - q * rowAt s p.row) &&& mask w (WMod-1)
  have hx : rowAt (fastStep s w p) i.val = f (rowAt s r) := by
    unfold rowAt
    change (((removeSwap s.rows p.row).map f)[i.val]?).getD 0 = _
    rw [List.getElem?_map, get_keep (by rw [h.1]; exact i.succ.isLt),
      List.getElem?_eq_getElem hri]
    rfl
  have hy : colAt (fastStep s w p) j.val = colAt s c := by
    unfold colAt
    rw [show (fastStep s w p).cols = removeSwap s.cols p.col from rfl,
      get_keep (by rw [h.2.1]; exact j.succ.isLt)]
  unfold stateMatrix
  change (digit (rowAt (fastStep s w p) i.val) (colAt (fastStep s w p) j.val) : WZ) = _
  rw [hx, hy]
  unfold f
  rw [digit_sub w _ _ _ hrgood htgood (Nat.mod_lt _ (by decide)) _ hcol,
    ZMod.natCast_mod, Nat.cast_mul]
  simp [r, c, pivotEntry, swapIndex, entry]

private theorem verifyFast_sound {s : WideState} {w n : ℕ} {steps : List Pivot}
    (hs : stateValid s w n) (h : verifyFast s w n steps = true) :
    ∃ d : Fin n → ℕ, List.ofFn d = steps.map Pivot.exponent ∧
      MatEq (stateMatrix s n) (Matrix.diagonal fun i => (2 : WZ) ^ d i) := by
  induction n generalizing s steps with
  | zero =>
    cases steps with
    | nil =>
      refine ⟨Fin.elim0, rfl, ?_⟩
      have he : stateMatrix s 0 = Matrix.diagonal (fun i => (2 : WZ) ^ Fin.elim0 i) := by
        ext i
        exact Fin.elim0 i
      rw [he]
      exact matEq_refl _
    | cons p rest => simp [verifyFast] at h
  | succ n ih =>
    cases steps with
    | nil => simp [verifyFast] at h
    | cons p rest =>
      rw [verifyFast, Bool.and_eq_true] at h
      obtain ⟨d, hd, hm⟩ := ih (fast_valid hs p) h.2
      refine ⟨Fin.cons p.exponent d, by simp [List.ofFn_succ, hd], ?_⟩
      have hp := h.1
      simp only [pivotValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range] at hp
      obtain ⟨⟨⟨⟨hr, hc⟩, hu⟩, hp⟩, hall⟩ := hp
      have he := numeric_pivot (entry s) p hr hc hu hp hall
      have hnext := Matrix.ext (fast_entry hs hr hc)
      rw [← hnext] at he
      have heq := matEq_trans he (matEq_blocks (matEq_refl
        (Matrix.diagonal fun _ : Fin 1 => (2 : WZ) ^ p.exponent)) hm)
      have hdiag : (fun i => (2 : WZ) ^ Fin.cons p.exponent d i) =
          Fin.cons ((2 : WZ) ^ p.exponent) (fun i => (2 : WZ) ^ d i) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [hdiag]
      rw [← finSplit_diagonal] at heq
      have hh := matEq_reindex (finSplit n).symm heq
      change MatEq ((Matrix.reindex (finSplit n) (finSplit n)).symm
          ((Matrix.reindex (finSplit n) (finSplit n)) (stateMatrix s (n+1))))
        ((Matrix.reindex (finSplit n) (finSplit n)).symm
          ((Matrix.reindex (finSplit n) (finSplit n))
            (Matrix.diagonal (Fin.cons ((2 : WZ) ^ p.exponent) (fun i => (2 : WZ) ^ d i))))) at hh
      simpa only [Equiv.symm_apply_apply] using hh




open scoped Kronecker

section
variable {R ι κ ν ξ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]

private def ksum (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

omit [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ξ] in
private theorem ksum_reindex (A : Matrix ι ι R) (B : Matrix κ κ R) (e : ι ≃ ν) (f : κ ≃ ξ) :
    ksum (Matrix.reindex e e A) (Matrix.reindex f f B) =
      Matrix.reindex (Equiv.prodCongr e f) (Equiv.prodCongr e f) (ksum A B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [ksum, Matrix.reindex_apply, Matrix.one_apply]

omit [Fintype ι] [Fintype κ] [Fintype ν] in
private theorem ksum_assoc (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix ν ν R) :
    Matrix.reindex (Equiv.prodAssoc ι κ ν) (Equiv.prodAssoc ι κ ν)
      (ksum (ksum A B) C) = ksum A (ksum B C) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  by_cases h₁ : i = l <;> by_cases h₂ : j = m <;> by_cases h₃ : k = n <;>
    simp [ksum, Matrix.reindex_apply, h₁, h₂, h₃, add_assoc]

end

private def baseTri (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; 0, 2]

private def addBit {α : Type*} : (α ⊕ α) ≃ Fin 2 × α where
  toFun := Sum.elim (fun x => (0,x)) (fun x => (1,x))
  invFun := fun p => Fin.cases (Sum.inl p.2) (fun _ => Sum.inr p.2) p.1
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro ⟨i,x⟩; fin_cases i <;> rfl

@[simp] private theorem addBit_symm_zero {α : Type*} (x : α) :
    addBit.symm ((0 : Fin 2),x) = Sum.inl x := rfl

@[simp] private theorem addBit_symm_one {α : Type*} (x : α) :
    addBit.symm ((1 : Fin 2),x) = Sum.inr x := rfl

private theorem tri_ksum (n : ℕ) :
    Matrix.reindex ((vertexSplit n).trans addBit) ((vertexSplit n).trans addBit) (tri (n+1)) =
      ksum (baseTri ℤ) (tri n) := by
  rw [show Matrix.reindex ((vertexSplit n).trans addBit) ((vertexSplit n).trans addBit) (tri (n+1)) =
    Matrix.reindex addBit addBit (Matrix.reindex (vertexSplit n) (vertexSplit n) (tri (n+1))) from rfl,
    tri_split]
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    by_cases h : x = y <;>
    simp [ksum, baseTri, Matrix.reindex_apply, Matrix.add_apply,
      Matrix.ofNat_apply, add_comm, h]

private theorem tri_add (n m : ℕ) :
    ∃ e : Vertex (n+m) ≃ Vertex n × Vertex m,
      Matrix.reindex e e (tri (n+m)) = ksum (tri n) (tri m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    let e : Vertex m ≃ Vertex 0 × Vertex m :=
      { toFun := fun x => (∅,x)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := by intro ⟨x,y⟩; rw [eq_empty_of_isEmpty x] }
    use e
    ext ⟨i,j⟩ ⟨k,l⟩
    have h : i = k := (eq_empty_of_isEmpty i).trans (eq_empty_of_isEmpty k).symm
    simp [e, Matrix.reindex_apply, ksum, tri_zero, h]
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    rw [Nat.succ_add]
    let e₁ := (vertexSplit (n+m)).trans addBit
    let e₂ := Equiv.prodCongr (Equiv.refl (Fin 2)) f
    let e₃ := (Equiv.prodAssoc (Fin 2) (Vertex n) (Vertex m)).symm
    let e₄ := Equiv.prodCongr ((vertexSplit n).trans addBit).symm (Equiv.refl (Vertex m))
    refine ⟨e₁.trans (e₂.trans (e₃.trans e₄)), ?_⟩
    change Matrix.reindex e₄ e₄ (Matrix.reindex e₃ e₃ (Matrix.reindex e₂ e₂
      (Matrix.reindex e₁ e₁ (tri (n+m+1))))) = _
    rw [show Matrix.reindex e₁ e₁ (tri (n+m+1)) = ksum (baseTri ℤ) (tri (n+m))
      from tri_ksum _]
    rw [show Matrix.reindex e₂ e₂ (ksum (baseTri ℤ) (tri (n+m))) =
      ksum (baseTri ℤ) (ksum (tri n) (tri m)) by
        rw [← ksum_reindex, hf]
        rfl]
    rw [show Matrix.reindex e₃ e₃ (ksum (baseTri ℤ) (ksum (tri n) (tri m))) =
      ksum (ksum (baseTri ℤ) (tri n)) (tri m) by
        rw [← ksum_assoc]
        exact Equiv.symm_apply_apply (Matrix.reindex _ _) _]
    rw [← ksum_reindex]
    rw [show Matrix.reindex ((vertexSplit n).trans addBit).symm
      ((vertexSplit n).trans addBit).symm (ksum (baseTri ℤ) (tri n)) = tri (n+1) by
        rw [← tri_ksum]
        exact Equiv.symm_apply_apply (Matrix.reindex _ _) _]
    rfl


section
variable {R ι κ ν ξ : Type*} [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]

private def blocks (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks A 0 0 B

private def shift (c : ℕ) (A : Matrix ι ι R) : Matrix ι ι R := A + c • 1

private def MatSim (A B : Matrix ι ι R) : Prop :=
  ∃ P : Matrix ι ι R, IsUnit P.det ∧ P * A = B * P

private def Sim (A : Matrix ι ι R) (B : Matrix κ κ R) : Prop :=
  ∃ e : ι ≃ κ, MatSim (reindex e e A) B

private theorem MatSim.refl (A : Matrix ι ι R) : MatSim A A :=
  ⟨1, by simp, by simp⟩

private theorem MatSim.trans {A B C : Matrix ι ι R} (h : MatSim A B) (g : MatSim B C) :
    MatSim A C := by
  obtain ⟨P, hp, he⟩ := h
  obtain ⟨Q, hq, hf⟩ := g
  exact ⟨Q*P, by simpa only [det_mul] using hq.mul hp, by rw [mul_assoc, he, ← mul_assoc, hf, mul_assoc]⟩

private theorem MatSim.reindex (e : ι ≃ κ) {A B : Matrix ι ι R} (h : MatSim A B) :
    MatSim (Matrix.reindex e e A) (Matrix.reindex e e B) := by
  obtain ⟨P, hp, he⟩ := h
  let f := reindexAlgEquiv R R e
  refine ⟨f P, ?_, ?_⟩
  · rwa [show (f P).det = P.det from det_reindex_self _ _]
  · change f P * f A = f B * f P
    rw [← map_mul, he, map_mul]

private theorem MatSim.map {S : Type*} [CommRing S] (f : R →+* S)
    {A B : Matrix ι ι R} (h : MatSim A B) : MatSim (f.mapMatrix A) (f.mapMatrix B) := by
  obtain ⟨P, hp, he⟩ := h
  exact ⟨f.mapMatrix P, by rw [← f.map_det]; exact hp.map f,
    by rw [← map_mul, he, map_mul]⟩

private theorem MatSim.addScalar {A B : Matrix ι ι R} (h : MatSim A B) (c : ℕ) :
    MatSim (shift c A) (shift c B) := by
  obtain ⟨P, hp, he⟩ := h
  refine ⟨P, hp, ?_⟩
  simp [shift, mul_add, add_mul, he, (Nat.cast_commute c P).eq]

private theorem MatSim.quadratic {A B : Matrix ι ι R} (h : MatSim A B) :
    MatSim (quad A) (quad B) := by
  obtain ⟨P, hp, he⟩ := h
  have hx : P * (A + 2 • 1) = (B + 2 • 1) * P := by
    simp only [two_nsmul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, he]
  exact ⟨P, hp, by rw [quad, quad, ← mul_assoc, he, mul_assoc, hx, mul_assoc]⟩

private theorem MatSim.tensorSum {A A' : Matrix ι ι R} {B B' : Matrix κ κ R}
    (h : MatSim A A') (g : MatSim B B') : MatSim (ksum A B) (ksum A' B') := by
  obtain ⟨P, hp, he⟩ := h
  obtain ⟨Q, hq, hf⟩ := g
  refine ⟨P ⊗ₖ Q, ?_, ?_⟩
  · apply isUnit_det_of_right_inverse (B := P⁻¹ ⊗ₖ Q⁻¹)
    rw [← mul_kronecker_mul, mul_nonsing_inv _ hp, mul_nonsing_inv _ hq, one_kronecker_one]
  · simp only [ksum, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, he, hf]

private theorem MatSim.directSum {A A' : Matrix ι ι R} {B B' : Matrix κ κ R}
    (h : MatSim A A') (g : MatSim B B') : MatSim (blocks A B) (blocks A' B') := by
  obtain ⟨P, hp, he⟩ := h
  obtain ⟨Q, hq, hf⟩ := g
  exact ⟨blocks P Q, by simpa [blocks] using hp.mul hq,
    by simp [blocks, fromBlocks_multiply, he, hf]⟩

private theorem MatSim.matEq {A B : Matrix ι ι R} (h : MatSim A B) : MatEq A B := by
  obtain ⟨P, hp, he⟩ := h
  exact matEq_similar hp he

omit [Fintype ι] [DecidableEq ι] in
private theorem Sim.ofReindex {A : Matrix ι ι R} {B : Matrix κ κ R}
    (e : ι ≃ κ) (h : reindex e e A = B) : Sim A B :=
  ⟨e, h ▸ MatSim.refl (reindex e e A)⟩

private theorem Sim.refl (A : Matrix ι ι R) : Sim A A :=
  Sim.ofReindex (Equiv.refl _) rfl

private theorem Sim.ofEq {A B : Matrix ι ι R} (h : A = B) : Sim A B :=
  h ▸ Sim.refl A

omit [Fintype ι] [DecidableEq ι] in
private theorem Sim.trans {A : Matrix ι ι R} {B : Matrix κ κ R} {C : Matrix ν ν R}
    (h : Sim A B) (g : Sim B C) : Sim A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨e.trans f, (he.reindex f).trans hf⟩

omit [Fintype ι] [Fintype κ] in
private theorem Sim.tensorSum {A : Matrix ι ι R} {B : Matrix κ κ R}
    {A' : Matrix ν ν R} {B' : Matrix ξ ξ R}
    (h : Sim A A') (g : Sim B B') : Sim (ksum A B) (ksum A' B') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨Equiv.prodCongr e f, ksum_reindex A B e f ▸ he.tensorSum hf⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem Sim.directSum {A : Matrix ι ι R} {B : Matrix κ κ R}
    {A' : Matrix ν ν R} {B' : Matrix ξ ξ R}
    (h : Sim A A') (g : Sim B B') : Sim (blocks A B) (blocks A' B') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.sumCongr e f, ?_⟩
  rw [show reindex (Equiv.sumCongr e f) (Equiv.sumCongr e f) (blocks A B) =
      blocks (reindex e e A) (reindex f f B) by
    ext (i|i) (j|j) <;> simp [blocks, reindex_apply]]
  exact he.directSum hf

private theorem Sim.addScalar {A : Matrix ι ι R} {B : Matrix κ κ R} (h : Sim A B) (c : ℕ) :
    Sim (shift c A) (shift c B) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by
    change MatSim ((reindexAlgEquiv R R e) (A + c • 1)) _
    rw [map_add, map_nsmul, map_one]
    exact he.addScalar c⟩

private theorem Sim.quadratic {A : Matrix ι ι R} {B : Matrix κ κ R} (h : Sim A B) :
    Sim (quad A) (quad B) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by
    change MatSim ((reindexAlgEquiv R R e) (quad A)) _
    simp only [quad, map_mul, map_add, map_nsmul, map_one]
    exact he.quadratic⟩

omit [Fintype ι] [Fintype κ] in
private theorem ksum_shift_left (c : ℕ) (A : Matrix ι ι R) (B : Matrix κ κ R) :
    ksum (shift c A) B = shift c (ksum A B) := by
  simp only [shift, ksum, Matrix.add_kronecker, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, add_assoc, add_comm]

omit [Fintype ι] [Fintype κ] in
private theorem ksum_shift_right (c : ℕ) (A : Matrix ι ι R) (B : Matrix κ κ R) :
    ksum A (shift c B) = shift c (ksum A B) := by
  simp only [shift, ksum, Matrix.kronecker_add, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, add_assoc]

omit [Fintype ι] in
private theorem shift_add (c d : ℕ) (A : Matrix ι ι R) :
    shift c (shift d A) = shift (c + d) A := by
  simp only [shift, add_nsmul]
  abel

omit [Fintype ι] [Fintype κ] in
private theorem shift_blocks (c : ℕ) (A : Matrix ι ι R) (B : Matrix κ κ R) :
    shift c (blocks A B) = blocks (shift c A) (shift c B) := by
  rw [shift, blocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp [blocks, shift]

private theorem quad_blocks (A : Matrix ι ι R) (B : Matrix κ κ R) :
    quad (blocks A B) = blocks (quad A) (quad B) := by
  rw [quad, blocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    Matrix.fromBlocks_multiply]
  simp [quad, blocks]

private theorem ksum_blocks_left (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix ν ν R) :
    Sim (ksum (blocks A B) C) (blocks (ksum A C) (ksum B C)) := by
  apply Sim.ofReindex (Equiv.sumProdDistrib ι κ ν)
  ext (i|i) (j|j) <;>
    simp [ksum, blocks, Matrix.reindex_apply, Matrix.one_apply]

private theorem ksum_blocks_right (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix ν ν R) :
    Sim (ksum A (blocks B C)) (blocks (ksum A B) (ksum A C)) := by
  apply Sim.ofReindex (Equiv.prodSumDistrib ι κ ν)
  ext (i|i) (j|j) <;>
    simp [ksum, blocks, Matrix.reindex_apply, Matrix.one_apply]

private theorem ksum_swap (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Sim (ksum A B) (ksum B A) := by
  apply Sim.ofReindex (Equiv.prodComm ι κ)
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [ksum, Matrix.reindex_apply, Matrix.one_apply, add_comm, mul_comm]

private theorem ksum_assoc_sim (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix ν ν R) :
    Sim (ksum (ksum A B) C) (ksum A (ksum B C)) :=
  Sim.ofReindex _ (ksum_assoc A B C)

private theorem ksum_assoc_symm (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix ν ν R) :
    Sim (ksum A (ksum B C)) (ksum (ksum A B) C) := by
  apply Sim.ofReindex (Equiv.prodAssoc ι κ ν).symm
  rw [← ksum_assoc]
  exact Equiv.symm_apply_apply (reindex _ _) _

private theorem map_ksum {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix ι ι R) (B : Matrix κ κ R) :
    f.mapMatrix (ksum A B) = ksum (f.mapMatrix A) (f.mapMatrix B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [ksum, Matrix.one_apply, apply_ite f]

private theorem map_quad {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    f.mapMatrix (quad A) = quad (f.mapMatrix A) := by
  simp only [quad, map_mul, map_add, map_one, map_nsmul]

end

-- Each entry occupies a 32-bit lane. The upper bits allow scalar multiplication
-- before the next reduction modulo 2^15.
private def addPacked (n acc q row : ℕ) : ℕ :=
  if q = 0 then acc
  else (acc + mask n WPad - (WMod - q) * row) &&& mask n (WMod-1)

private theorem good_addPacked {n acc q row : ℕ} (ha : good n acc) :
    good n (addPacked n acc q row) := by
  unfold addPacked
  split
  · exact ha
  · exact good_mask _ _

private theorem digit_addPacked {n acc q row : ℕ} (ha : good n acc) (hr : good n row)
    (hq : q < WMod) (j : Fin n) :
    (digit (addPacked n acc q row) j.val : WZ) =
      (digit acc j.val : WZ) + (q : WZ) * (digit row j.val : WZ) := by
  unfold addPacked
  split
  · next h => simp [h]
  · next h =>
    rw [digit_sub n acc row (WMod-q) ha hr (by omega) _ j.isLt,
      Nat.cast_sub hq.le, show (WMod : WZ) = 0 by decide, zero_sub, neg_mul, sub_neg_eq_add]

private def packedMatrix {n : ℕ} (rows : List ℕ) : Matrix (Fin n) (Fin n) WZ :=
  fun i j => (digit (rows[i.val]?.getD 0) j.val : WZ)

private def maskedRows (n : ℕ) (rows : List ℕ) : Bool :=
  rows.all (fun a => a &&& mask n (WMod-1) == a)

private theorem good_of_maskedRows {n : ℕ} {rows : List ℕ} (hg : maskedRows n rows = true)
    {a : ℕ} (ha : a ∈ rows) : good n a :=
  (beq_iff_eq.mp (List.all_eq_true.mp hg a ha)) ▸ good_mask n a

private def shiftedRows (n : ℕ) (rows : List ℕ) : List ℕ :=
  rows.zipIdx.map fun (a, i) => addPacked n a 2 (WBase ^ i)

private theorem goodZeroRows (n : ℕ) : good n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨by decide, ih⟩

private theorem good_lane (n i : ℕ) (hi : i < n) : good n (WBase ^ i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      refine ⟨by decide, ?_⟩
      exact goodZeroRows n
    | succ i =>
      rw [pow_succ']
      exact ⟨by simp, by
        rw [Nat.mul_div_cancel_left _ (by decide)]
        exact ih i (Nat.lt_of_succ_lt_succ hi)⟩

private theorem digit_lane (i j : ℕ) : digit (WBase ^ i) j = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_zero, digit_succ, show 1 / WBase = 0 by decide]
      simp [digit]
  | succ i ih =>
    cases j with
    | zero =>
      rw [digit_zero, pow_succ', Nat.mul_mod, show WBase % WMod = 0 by decide]
      simp
    | succ j =>
      rw [digit_succ, pow_succ', Nat.mul_div_cancel_left _ (by decide), ih]
      simp

private def identityRows (n : ℕ) : List ℕ := (List.range n).map (fun i => WBase ^ i)

private theorem packed_identity (n : ℕ) : packedMatrix (n := n) (identityRows n) = 1 := by
  ext i j
  by_cases hij : i = j <;>
    simp [packedMatrix, identityRows, i.isLt, digit_lane, Matrix.one_apply, Fin.val_inj, hij]

private theorem packed_shiftedRows {n : ℕ} {rows : List ℕ} (h : rows.length = n)
    (hg : maskedRows n rows = true) :
    packedMatrix (n := n) (shiftedRows n rows) = shift 2 (packedMatrix rows) := by
  ext i j
  have hi : i.val < rows.length := by rw [h]; exact i.isLt
  have hg' := good_of_maskedRows hg (List.getElem_mem (h := hi))
  have hs : (shiftedRows n rows)[i.val]?.getD 0 = addPacked n rows[i.val] 2 (WBase ^ i.val) := by
    simp [shiftedRows, List.getElem?_map, List.getElem?_zipIdx, getElem?_pos rows i.val hi]
  change (digit ((shiftedRows n rows)[i.val]?.getD 0) j.val : WZ) =
    (digit (rows[i.val]?.getD 0) j.val : WZ) + (2 • (1 : Matrix (Fin n) (Fin n) WZ)) i j
  rw [hs, digit_addPacked hg' (good_lane n i.val i.isLt) (by decide), digit_lane, getElem?_pos rows i.val hi]
  by_cases hij : i = j <;> simp [hij, Fin.val_inj]


-- A sparse row specifies a linear combination of rows of the right factor.
-- The same combination applied to the identity gives the row of the left factor.
private abbrev SparseRow (n : ℕ) := List (Fin n × ℕ)

private def sparseCombination (n : ℕ) (b : List ℕ) : SparseRow n → ℕ
  | [] => 0
  | (k,q) :: rest => addPacked n (sparseCombination n b rest) (q % WMod) (b[k.val]?.getD 0)

private theorem good_sparseCombination (n : ℕ) (b : List ℕ) (s : SparseRow n) :
    good n (sparseCombination n b s) := by
  induction s with
  | nil => exact goodZeroRows n
  | cons p rest ih =>
    obtain ⟨k,q⟩ := p
    exact good_addPacked ih

private theorem digit_sparseCombination {n : ℕ} (b : List ℕ) (hb : b.length = n)
    (hg : ∀ a ∈ b, good n a) (s : SparseRow n) (j : Fin n) :
    (digit (sparseCombination n b s) j.val : WZ) =
      (s.map fun (k,q) => (q : WZ) * (packedMatrix b) k j).sum := by
  induction s with
  | nil => simp [sparseCombination, digit]
  | cons p rest ih =>
    obtain ⟨k,q⟩ := p
    have hk : k.val < b.length := by rw [hb]; exact k.isLt
    have hg' : good n (b[k.val]?.getD 0) := by
      rw [getElem?_pos b k.val hk, Option.getD_some]
      exact hg _ (List.getElem_mem (h := hk))
    rw [sparseCombination, digit_addPacked (good_sparseCombination n b rest) hg'
      (Nat.mod_lt _ (by decide)), ih, ZMod.natCast_mod]
    simp only [List.map_cons, List.sum_cons, packedMatrix, add_comm]

private theorem sparse_sum_mul {n : ℕ} (s : SparseRow n) (B : Matrix (Fin n) (Fin n) WZ)
    (j : Fin n) :
    (∑ k : Fin n, (s.map fun (l,q) => (q : WZ) * (1 : Matrix (Fin n) (Fin n) WZ) l k).sum *
        B k j) = (s.map fun (l,q) => (q : WZ) * B l j).sum := by
  induction s with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨l,q⟩ := p
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Matrix.mul_apply, one_mul]

private def sparseProductRows {n : ℕ} (s : List (SparseRow n)) (b : List ℕ) : List ℕ :=
  s.map (sparseCombination n b)

private theorem sparseProduct {n : ℕ} {s : List (SparseRow n)} {a b c : List ℕ}
    (hs : s.length = n) (hb : b.length = n) (hg : maskedRows n b = true)
    (ha : (sparseProductRows s (identityRows n) == a) = true)
    (hc : (sparseProductRows s b == c) = true) :
    packedMatrix (n := n) a * packedMatrix b = packedMatrix c := by
  rw [← beq_iff_eq.mp ha, ← beq_iff_eq.mp hc]
  ext i j
  have hi : i.val < s.length := by rw [hs]; exact i.isLt
  have hrow (rows : List ℕ) (k : Fin n) :
      packedMatrix (sparseProductRows s rows) i k =
        (digit (sparseCombination n rows s[i.val]) k.val : WZ) := by
    simp only [packedMatrix, sparseProductRows, List.getElem?_map, getElem?_pos s i.val hi,
      Option.map_some, Option.getD_some]
  have hIdLen : (identityRows n).length = n := by simp [identityRows]
  have hIdGood : ∀ r ∈ identityRows n, good n r := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact good_lane n k (List.mem_range.mp hk)
  simp only [Matrix.mul_apply, hrow, digit_sparseCombination _ hb (fun _ ha => good_of_maskedRows hg ha),
    digit_sparseCombination _ hIdLen hIdGood, packed_identity]
  exact sparse_sum_mul s[i.val] (packedMatrix b) j

private abbrev T := baseTri WZ

private def W : Matrix (Fin 4) (Fin 4) WZ :=
  !![0, -3, 0, 0; 0, 2, -2, 0; 0, 0, 4, -1; 0, 0, 0, 6]

private def triple {ι : Type*} [DecidableEq ι] (A : Matrix ι ι WZ) :=
  ksum (ksum A A) A

private def flatKsum {m n : ℕ} (A : Matrix (Fin m) (Fin m) WZ)
    (B : Matrix (Fin n) (Fin n) WZ) : Matrix (Fin (m*n)) (Fin (m*n)) WZ :=
  reindex finProdFinEquiv finProdFinEquiv (ksum A B)

private def flatTriple {n : ℕ} (A : Matrix (Fin n) (Fin n) WZ) :
    Matrix (Fin (n*n*n)) (Fin (n*n*n)) WZ :=
  flatKsum (flatKsum A A) A

private def flatBlocks {m n : ℕ} (A : Matrix (Fin m) (Fin m) WZ)
    (B : Matrix (Fin n) (Fin n) WZ) : Matrix (Fin (m+n)) (Fin (m+n)) WZ :=
  reindex finSumFinEquiv finSumFinEquiv (blocks A B)

private theorem flatKsum_sim {m n : ℕ} (A : Matrix (Fin m) (Fin m) WZ)
    (B : Matrix (Fin n) (Fin n) WZ) : Sim (ksum A B) (flatKsum A B) :=
  Sim.ofReindex finProdFinEquiv rfl

private theorem flatTriple_sim {n : ℕ} (A : Matrix (Fin n) (Fin n) WZ) :
    Sim (triple A) (flatTriple A) :=
  ((flatKsum_sim A A).tensorSum (Sim.refl A)).trans (flatKsum_sim _ _)

private theorem flatBlocks_sim {m n : ℕ} (A : Matrix (Fin m) (Fin m) WZ)
    (B : Matrix (Fin n) (Fin n) WZ) : Sim (flatBlocks A B) (blocks A B) :=
  Sim.ofReindex finSumFinEquiv.symm (Equiv.symm_apply_apply (reindex _ _) _)

private theorem unflattenThree {m n : ℕ} (A : Matrix (Fin m) (Fin m) WZ)
    (B : Matrix (Fin n) (Fin n) WZ) :
    Sim (flatBlocks A (flatBlocks B B)) (blocks A (blocks B B)) :=
  (flatBlocks_sim _ _).trans ((Sim.refl A).directSum (flatBlocks_sim _ _))

private theorem similarity_of_basis {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) WZ}
    (h : C * D = 1) (he : A * C = C * B) : MatSim A B := by
  have hD : D * C = 1 := mul_eq_one_comm.mp h
  refine ⟨D, isUnit_det_of_right_inverse hD, ?_⟩
  calc
    D * A = D * A * (C * D) := by rw [h, mul_one]
    _ = (D * (A * C)) * D := by simp only [mul_assoc]
    _ = B * D := by rw [he, ← mul_assoc D C B, hD, one_mul]


-- Natural-number entry formulas for the small flattened Kronecker sums.
private def entryMatrix {n : ℕ} (f : ℕ → ℕ → ℕ) : Matrix (Fin n) (Fin n) WZ :=
  fun i j => (f i.val j.val : WZ)

private structure FlatData (n : ℕ) where
  matrix : Matrix (Fin n) (Fin n) WZ
  entry : ℕ → ℕ → ℕ
  spec : matrix = entryMatrix entry

private def FlatData.packed (n : ℕ) (rows : List ℕ) : FlatData n :=
  ⟨packedMatrix rows, fun i j => digit (rows[i]?.getD 0) j, rfl⟩

private def FlatData.tensorSum {m n : ℕ} (A : FlatData m) (B : FlatData n) : FlatData (m*n) where
  matrix := flatKsum A.matrix B.matrix
  entry i j := (if i % n = j % n then A.entry (i / n) (j / n) else 0) +
    (if i / n = j / n then B.entry (i % n) (j % n) else 0)
  spec := by
    rw [A.spec, B.spec]
    ext i j
    simp only [flatKsum, ksum, reindex_apply, submatrix_apply, Matrix.add_apply]
    change ((A.entry (i.val/n) (j.val/n) : ℕ) : WZ) * (if i.modNat = j.modNat then 1 else 0) +
      (if i.divNat = j.divNat then 1 else 0) * (B.entry (i.val%n) (j.val%n) : WZ) = _
    simp only [show (i.modNat : Fin n) = j.modNat ↔ i.val%n = j.val%n from Fin.val_inj.symm,
      show (i.divNat : Fin m) = j.divNat ↔ i.val/n = j.val/n from Fin.val_inj.symm]
    change _ = ((((if i.val%n = j.val%n then A.entry (i.val/n) (j.val/n) else 0) +
      (if i.val/n = j.val/n then B.entry (i.val%n) (j.val%n) else 0)) : ℕ) : WZ)
    rw [Nat.cast_add]
    split_ifs <;> simp

private def FlatData.addScalar {n : ℕ} (c : ℕ) (A : FlatData n) : FlatData n where
  matrix := shift c A.matrix
  entry i j := A.entry i j + if i = j then c else 0
  spec := by
    rw [A.spec]
    ext i j
    by_cases hij : i = j <;> simp [shift, entryMatrix, hij, Fin.val_inj, Matrix.natCast_apply]

private def FlatData.directSum {m n : ℕ} (A : FlatData m) (B : FlatData n) : FlatData (m+n) where
  matrix := flatBlocks A.matrix B.matrix
  entry i j :=
    if i < m then
      if j < m then A.entry i j else 0
    else if j < m then 0 else B.entry (i-m) (j-m)
  spec := by
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [flatBlocks, blocks, reindex_apply, A.spec, B.spec, entryMatrix, i.isLt, j.isLt]

private def FlatData.tripleSum {n : ℕ} (A : FlatData n) : FlatData (n*n*n) :=
  (A.tensorSum A).tensorSum A

private def flatT : FlatData 2 :=
  ⟨T, fun i j => if i = j then 2*i else if i = 0 ∧ j = 1 then 32767 else 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl⟩

private def flatW : FlatData 4 :=
  ⟨W, fun i j => if i = j then 2*i else if j = i+1 then WMod-(3-i) else 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl⟩

private def matchesEntries {n : ℕ} (A : FlatData n) (rows : List ℕ) : Bool :=
  rows.length == n && ((List.range n).zip rows).all fun (i, row) =>
    (List.range n).all fun j => A.entry i j % WMod == digit row j

private theorem matchesEntries_eq {n : ℕ} (A : FlatData n) (rows : List ℕ)
    (h : matchesEntries A rows = true) : A.matrix = packedMatrix rows := by
  simp only [matchesEntries, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, hall⟩ := h
  ext i j
  have hi : i.val < rows.length := by rw [hn]; exact i.isLt
  have hz : i.val < ((List.range n).zip rows).length := by
    simp [hn, i.isLt]
  have hm : (i.val, rows[i.val]) ∈ (List.range n).zip rows := by
    simpa only [List.getElem_zip, List.getElem_range] using
      (List.getElem_mem (l := (List.range n).zip rows) (n := i.val) (h := hz))
  have hr := List.all_eq_true.mp hall (i.val, rows[i.val]) hm
  have hj := beq_iff_eq.mp (List.all_eq_true.mp hr j.val (List.mem_range.mpr j.isLt))
  rw [A.spec, packedMatrix, getElem?_pos rows i.val hi, Option.getD_some, ← hj, entryMatrix, ZMod.natCast_mod]
-- Packed rows of the two four-dimensional triple-sum summands.
private def dataB24 : FlatData 24 :=
  FlatData.packed _ [0x7ffd00000000,
  0x7ffa0000000000007ffe0000000200000000,
  0x7ffd0000000000007ffd0000000000007fff000000040000000000000000,
  0x7ffd00000000000000000000000000007ffd000000000000000000000006000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000007ffe0000000000007ffe0000000400000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007ffe0000000000007fff000000060000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007ffe000000000000000000000008000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff0000000000007ffe0000000600000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007fff0000000000007fff000000080000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007fff00000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffe0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007fff0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007ffe000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000007fff00007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private abbrev B24 := dataB24.matrix

private def dataB20 : FlatData 20 :=
  FlatData.packed _ [0x30000000000000000000000000000000000007ffe00000002,
  0x7ffd00000000000000000000000000007ffd00007fff0000000400000000,
  0x7ffd00000000000000000000000000007ffd00000000000000060000000000000000,
  0x2000000000000000000007ffd0000000000000000000000000000000000007fff00000006000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007ffe0000000800000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000,
  0x7ffe00000004000000000000000000000004000000000000000000000000,
  0x7ffd00007fff0000000600000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd00000000000000080000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000007fff00000008000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000007ffe000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff00000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000,
  0x7ffd000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000a0000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private abbrev B20 := dataB20.matrix

-- Basis from the cyclic projector and two complementary summands for T.
private def basisT : List ℕ :=
  [0x1,
  0x5555000000000000000000000000000000000000000100000000,
  0x2aab0000000000002aab00000000000000000000000100000000,
  0x2aab0000000000000000000000010000000000000000,
  0x555500000000000000000000000100000000,
  0x555500000000000055550000000000000000000000010000000000000000,
  0x2aab00000000000000000000000000000000000000010000000000000000,
  0x1000000000000000000000000]

private def basisTInv : List ℕ :=
  [0x1,
  0x2aab0000000000002aab00002aab00000000,
  0x2aab00002aab0000000000002aab000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000010000000100000000,
  0x7fff00007fff0000000000000002000000000000000000000000,
  0x1000000000000000100007ffe00000000,
  0x200007fff0000000000007fff000000000000000000000000]

private def splitTRows : List ℕ :=
  [0x7ffd00000000,
  0x7ffe0000000200000000,
  0x7fff000000040000000000000000,
  0x6000000000000000000000000,
  0x7fff0000000200000000000000000000000000000000,
  0x40000000000000000000000000000000000000000,
  0x7fff00000002000000000000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000000000000000000]

-- Basis from the cyclic projector and two complementary summands for W.
private def basisW : List ℕ :=
  [0x1,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000,
  0x2aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000,
  0x2aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000,
  0x2aab00000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000,
  0x2aab00000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000,
  0x2aab000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x55550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def basisWInv : List ℕ :=
  [0x1,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000,
  0x10000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000,
  0x7fff000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007ffe00000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000007ffe0000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007fff000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def splitWRows : List ℕ :=
  [0x7ffd00000000,
  0x7ffa0000000000007ffe0000000200000000,
  0x7ffd0000000000007ffd0000000000007fff000000040000000000000000,
  0x7ffd00000000000000000000000000007ffd000000000000000000000006000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000007ffe0000000000007ffe0000000400000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007ffe0000000000007fff000000060000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007ffe000000000000000000000008000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff0000000000007ffe0000000600000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007fff0000000000007fff000000080000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007fff00000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffe0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000007fff0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007ffe000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000007fff00007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000000000000000000000000000000000007ffe00000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd00007fff0000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd00000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000007ffd0000000000000000000000000000000000007fff00000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007ffe0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000004000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000007fff00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000007ffe000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff00000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000a0000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000000000000000000000000000000000007ffe000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd00007fff00000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000007ffd0000000000000000000000000000000000007fff000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000007ffe00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000040000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff00000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000007ffe000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff000000080000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000a00000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def sparseTripleT : List (SparseRow 8) := [
  [(1, 32767), (2, 32767), (4, 32767)],
  [(1, 2), (3, 32767), (5, 32767)],
  [(2, 2), (3, 32767), (6, 32767)],
  [(3, 4), (7, 32767)],
  [(4, 2), (5, 32767), (6, 32767)],
  [(5, 4), (7, 32767)],
  [(6, 4), (7, 32767)],
  [(7, 6)]]

private def sparseBasisT : List (SparseRow 8) := [
  [(0, 1)],
  [(1, 1), (6, 21845)],
  [(1, 1), (4, 10923), (6, 10923)],
  [(2, 1), (5, 10923)],
  [(1, 1), (4, 21845)],
  [(2, 1), (5, 21845), (7, 21845)],
  [(2, 1), (7, 10923)],
  [(3, 1)]]

private def sparseTripleW : List (SparseRow 64) := [
  [(1, 32765), (4, 32765), (16, 32765)],
  [(1, 2), (2, 32766), (5, 32765), (17, 32765)],
  [(2, 4), (3, 32767), (6, 32765), (18, 32765)],
  [(3, 6), (7, 32765), (19, 32765)],
  [(4, 2), (5, 32765), (8, 32766), (20, 32765)],
  [(5, 4), (6, 32766), (9, 32766), (21, 32765)],
  [(6, 6), (7, 32767), (10, 32766), (22, 32765)],
  [(7, 8), (11, 32766), (23, 32765)],
  [(8, 4), (9, 32765), (12, 32767), (24, 32765)],
  [(9, 6), (10, 32766), (13, 32767), (25, 32765)],
  [(10, 8), (11, 32767), (14, 32767), (26, 32765)],
  [(11, 10), (15, 32767), (27, 32765)],
  [(12, 6), (13, 32765), (28, 32765)],
  [(13, 8), (14, 32766), (29, 32765)],
  [(14, 10), (15, 32767), (30, 32765)],
  [(15, 12), (31, 32765)],
  [(16, 2), (17, 32765), (20, 32765), (32, 32766)],
  [(17, 4), (18, 32766), (21, 32765), (33, 32766)],
  [(18, 6), (19, 32767), (22, 32765), (34, 32766)],
  [(19, 8), (23, 32765), (35, 32766)],
  [(20, 4), (21, 32765), (24, 32766), (36, 32766)],
  [(21, 6), (22, 32766), (25, 32766), (37, 32766)],
  [(22, 8), (23, 32767), (26, 32766), (38, 32766)],
  [(23, 10), (27, 32766), (39, 32766)],
  [(24, 6), (25, 32765), (28, 32767), (40, 32766)],
  [(25, 8), (26, 32766), (29, 32767), (41, 32766)],
  [(26, 10), (27, 32767), (30, 32767), (42, 32766)],
  [(27, 12), (31, 32767), (43, 32766)],
  [(28, 8), (29, 32765), (44, 32766)],
  [(29, 10), (30, 32766), (45, 32766)],
  [(30, 12), (31, 32767), (46, 32766)],
  [(31, 14), (47, 32766)],
  [(32, 4), (33, 32765), (36, 32765), (48, 32767)],
  [(33, 6), (34, 32766), (37, 32765), (49, 32767)],
  [(34, 8), (35, 32767), (38, 32765), (50, 32767)],
  [(35, 10), (39, 32765), (51, 32767)],
  [(36, 6), (37, 32765), (40, 32766), (52, 32767)],
  [(37, 8), (38, 32766), (41, 32766), (53, 32767)],
  [(38, 10), (39, 32767), (42, 32766), (54, 32767)],
  [(39, 12), (43, 32766), (55, 32767)],
  [(40, 8), (41, 32765), (44, 32767), (56, 32767)],
  [(41, 10), (42, 32766), (45, 32767), (57, 32767)],
  [(42, 12), (43, 32767), (46, 32767), (58, 32767)],
  [(43, 14), (47, 32767), (59, 32767)],
  [(44, 10), (45, 32765), (60, 32767)],
  [(45, 12), (46, 32766), (61, 32767)],
  [(46, 14), (47, 32767), (62, 32767)],
  [(47, 16), (63, 32767)],
  [(48, 6), (49, 32765), (52, 32765)],
  [(49, 8), (50, 32766), (53, 32765)],
  [(50, 10), (51, 32767), (54, 32765)],
  [(51, 12), (55, 32765)],
  [(52, 8), (53, 32765), (56, 32766)],
  [(53, 10), (54, 32766), (57, 32766)],
  [(54, 12), (55, 32767), (58, 32766)],
  [(55, 14), (59, 32766)],
  [(56, 10), (57, 32765), (60, 32767)],
  [(57, 12), (58, 32766), (61, 32767)],
  [(58, 14), (59, 32767), (62, 32767)],
  [(59, 16), (63, 32767)],
  [(60, 12), (61, 32765)],
  [(61, 14), (62, 32766)],
  [(62, 16), (63, 32767)],
  [(63, 18)]]

private def sparseBasisW : List (SparseRow 64) := [
  [(0, 1)],
  [(1, 10923), (44, 21845)],
  [(2, 10923), (45, 21845)],
  [(3, 10923), (46, 21845)],
  [(1, 10923), (24, 10923), (44, 10923)],
  [(4, 10923), (30, 21845)],
  [(5, 10923), (27, 10923), (31, 21845), (51, 21845)],
  [(6, 10923), (28, 10923), (32, 21845), (52, 21845)],
  [(2, 10923), (25, 10923), (45, 10923)],
  [(7, 10923), (27, 10923), (51, 10923)],
  [(8, 10923), (36, 21845)],
  [(9, 10923), (29, 10923), (37, 21845), (57, 21845)],
  [(3, 10923), (26, 10923), (46, 10923)],
  [(10, 10923), (28, 10923), (52, 10923)],
  [(11, 10923), (29, 10923), (57, 10923)],
  [(12, 10923), (41, 21845)],
  [(1, 10923), (24, 21845)],
  [(4, 10923), (30, 10923), (50, 10923)],
  [(7, 10923), (27, 21845), (31, 10923), (47, 21845)],
  [(10, 10923), (28, 21845), (32, 10923), (48, 21845)],
  [(4, 10923), (50, 21845)],
  [(13, 1)],
  [(14, 10923), (53, 21845)],
  [(15, 10923), (54, 21845)],
  [(5, 10923), (31, 10923), (47, 10923)],
  [(14, 10923), (33, 10923), (53, 10923)],
  [(16, 10923), (38, 21845)],
  [(17, 10923), (35, 10923), (39, 21845), (59, 21845)],
  [(6, 10923), (32, 10923), (48, 10923)],
  [(15, 10923), (34, 10923), (54, 10923)],
  [(18, 10923), (35, 10923), (59, 10923)],
  [(19, 10923), (42, 21845)],
  [(2, 10923), (25, 21845)],
  [(5, 10923), (27, 21845), (47, 21845), (51, 10923)],
  [(8, 10923), (36, 10923), (56, 10923)],
  [(11, 10923), (29, 21845), (37, 10923), (49, 21845)],
  [(7, 10923), (31, 21845), (47, 10923), (51, 21845)],
  [(14, 10923), (33, 21845)],
  [(16, 10923), (38, 10923), (58, 10923)],
  [(18, 10923), (35, 21845), (39, 10923), (55, 21845)],
  [(8, 10923), (56, 21845)],
  [(16, 10923), (58, 21845)],
  [(20, 1)],
  [(21, 10923), (60, 21845)],
  [(9, 10923), (37, 10923), (49, 10923)],
  [(17, 10923), (39, 10923), (55, 10923)],
  [(21, 10923), (40, 10923), (60, 10923)],
  [(22, 10923), (43, 21845)],
  [(3, 10923), (26, 21845)],
  [(6, 10923), (28, 21845), (48, 21845), (52, 10923)],
  [(9, 10923), (29, 21845), (49, 21845), (57, 10923)],
  [(12, 10923), (41, 10923), (61, 10923)],
  [(10, 10923), (32, 21845), (48, 10923), (52, 21845)],
  [(15, 10923), (34, 21845)],
  [(17, 10923), (35, 21845), (55, 21845), (59, 10923)],
  [(19, 10923), (42, 10923), (62, 10923)],
  [(11, 10923), (37, 21845), (49, 10923), (57, 21845)],
  [(18, 10923), (39, 21845), (55, 10923), (59, 21845)],
  [(21, 10923), (40, 21845)],
  [(22, 10923), (43, 10923), (63, 10923)],
  [(12, 10923), (61, 21845)],
  [(19, 10923), (62, 21845)],
  [(22, 10923), (63, 21845)],
  [(23, 1)]]

private def tripleTRows : List ℕ := sparseProductRows sparseTripleT (identityRows 8)
private def tripleWRows : List ℕ := sparseProductRows sparseTripleW (identityRows 64)


private theorem checkedBasis {n : ℕ} (A B : FlatData n)
    (a b c ci : List ℕ) (sa sc : List (SparseRow n))
    (ha : matchesEntries A a = true) (hb : matchesEntries B b = true)
    (al : sa.length = n) (sl : sc.length = n)
    (bl : b.length = n) (cl : c.length = n) (cil : ci.length = n)
    (bg : maskedRows n b = true) (cg : maskedRows n c = true) (cig : maskedRows n ci = true)
    (hA : (sparseProductRows sa (identityRows n) == a) = true)
    (hC : (sparseProductRows sc (identityRows n) == c) = true)
    (hInv : (sparseProductRows sc ci == identityRows n) = true)
    (hInt : (sparseProductRows sa c == sparseProductRows sc b) = true) :
    MatSim A.matrix B.matrix := by
  apply similarity_of_basis (C := packedMatrix c) (D := packedMatrix ci)
  · exact (sparseProduct sl cil cig hC hInv).trans (packed_identity n)
  · rw [matchesEntries_eq _ _ ha, matchesEntries_eq _ _ hb]
    exact (sparseProduct al cl cg hA hInt).trans (sparseProduct sl bl bg hC (by simp)).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem basisT_valid : MatSim (flatTriple T) (flatBlocks W (flatBlocks (shift 2 T) (shift 2 T))) :=
  checkedBasis flatT.tripleSum
    (flatW.directSum ((flatT.addScalar 2).directSum (flatT.addScalar 2))) tripleTRows splitTRows basisT basisTInv
    sparseTripleT sparseBasisT
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [tripleTRows]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem basisW_valid :
    MatSim (flatTriple W) (flatBlocks (m := 24) (n := 40) B24 (flatBlocks (m := 20) (n := 20) B20 B20)) :=
  checkedBasis flatW.tripleSum
    (dataB24.directSum (dataB20.directSum dataB20)) tripleWRows splitWRows basisW basisWInv
    sparseTripleW sparseBasisW
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [tripleWRows]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem splitT : Sim (triple T) (blocks W (blocks (shift 2 T) (shift 2 T))) :=
  (flatTriple_sim T).trans (Sim.trans ⟨Equiv.refl _, basisT_valid⟩ (unflattenThree _ _))

private theorem splitW : Sim (triple W) (blocks B24 (blocks B20 B20)) :=
  (flatTriple_sim W).trans (Sim.trans ⟨Equiv.refl _, basisW_valid⟩ (unflattenThree _ _))

private abbrev T3 := flatTriple T

private theorem splitFlatT : Sim T3 (blocks W (blocks (shift 2 T) (shift 2 T))) :=
  Sim.trans ⟨Equiv.refl _, basisT_valid⟩ (unflattenThree _ _)


private def exponentCount {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ) : ℕ :=
  ∑ i, if d i = k then 1 else 0

private def DiagonalProfile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι WZ) (counts : ℕ → ℕ) : Prop :=
  ∃ d : ι → ℕ, (∀ i, d i ≤ 15) ∧ (∀ k, exponentCount d k = counts k) ∧
    MatEq A (diagonal fun i => (2 : WZ) ^ d i)

private theorem exponentCount_list {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    exponentCount d k = (List.ofFn d).count k := by
  induction n with
  | zero => simp [exponentCount]
  | succ n ih =>
    unfold exponentCount
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_eq_countP, List.countP_cons,
      ← List.count_eq_countP, ← ih (fun i => d i.succ), add_comm]
    simp [exponentCount]

private theorem exponentCount_filter {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ) :
    exponentCount d k = (Finset.univ.filter fun i => d i = k).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem DiagonalProfile.ofMatEq {A B : Matrix ι ι WZ} {f : ℕ → ℕ}
    (h : MatEq A B) (g : DiagonalProfile B f) : DiagonalProfile A f := by
  obtain ⟨d, hd, he, hg⟩ := g
  exact ⟨d, hd, he, matEq_trans h hg⟩

private theorem DiagonalProfile.ofReindex {A : Matrix ι ι WZ} {f : ℕ → ℕ}
    (e : ι ≃ κ) (h : DiagonalProfile (reindex e e A) f) : DiagonalProfile A f := by
  obtain ⟨d, hd, he, hh⟩ := h
  refine ⟨d ∘ e, fun i => hd (e i), fun k => ?_, ?_⟩
  · rw [← he k]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · have h' := matEq_reindex e.symm hh
    rw [show reindex e.symm e.symm (reindex e e A) = A from Equiv.symm_apply_apply (reindex e e) A,
      reindex_apply, submatrix_diagonal_equiv] at h'
    exact h'

private theorem DiagonalProfile.ofSim {A : Matrix ι ι WZ} {B : Matrix κ κ WZ} {f : ℕ → ℕ}
    (h : Sim A B) (g : DiagonalProfile B f) : DiagonalProfile A f := by
  obtain ⟨e, he⟩ := h
  exact DiagonalProfile.ofReindex e (DiagonalProfile.ofMatEq he.matEq g)

private theorem DiagonalProfile.directSum {A : Matrix ι ι WZ} {B : Matrix κ κ WZ} {f g : ℕ → ℕ}
    (h : DiagonalProfile A f) (j : DiagonalProfile B g) :
    DiagonalProfile (blocks A B) (fun k => f k + g k) := by
  obtain ⟨d, hd, hc, hA⟩ := h
  obtain ⟨e, he, hd', hB⟩ := j
  refine ⟨Sum.elim d e, (fun i => by cases i with | inl i => exact hd i | inr i => exact he i), fun k => ?_, ?_⟩
  · change exponentCount (Sum.elim d e) k = f k + g k
    rw [← hc k, ← hd' k]
    simp only [exponentCount, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hh := matEq_blocks hA hB
    rw [fromBlocks_diagonal] at hh
    have hpow : (fun i => (2 : WZ) ^ Sum.elim d e i) =
        Sum.elim (fun i => (2 : WZ) ^ d i) (fun i => (2 : WZ) ^ e i) :=
      funext fun i => by cases i <;> rfl
    rw [hpow]
    exact hh

private theorem identityProfile :
    DiagonalProfile (1 : Matrix ι ι WZ) (fun k => if k = 0 then Fintype.card ι else 0) := by
  refine ⟨fun _ => 0, fun _ => Nat.zero_le 15, fun k => ?_, ?_⟩
  · by_cases hk : k = 0 <;> simp [exponentCount, hk, eq_comm]
  · simpa only [pow_zero, diagonal_one] using matEq_refl (1 : Matrix ι ι WZ)

end

private theorem initialValid {n : ℕ} {rows : List ℕ}
    (h : rows.length = n) (hg : rows.all (fun a => a &&& mask n (WMod-1) == a) = true) :
    stateValid ⟨rows, List.range n⟩ n n := by
  refine ⟨h, List.length_range, fun a ha => ?_, fun j hj => List.mem_range.mp hj⟩
  have hm := beq_iff_eq.mp (List.all_eq_true.mp hg a ha)
  exact hm ▸ good_mask n a

private theorem initialMatrix (n : ℕ) (rows : List ℕ) :
    stateMatrix ⟨rows, List.range n⟩ n = packedMatrix rows := by
  ext i j
  simp [stateMatrix, packedMatrix, entry, colAt, rowAt, j.isLt]

private def pivotCounts (steps : List Pivot) (k : ℕ) : ℕ :=
  (steps.map Pivot.exponent).count k

private theorem certifiedProfile {n : ℕ} {rows : List ℕ} {steps : List Pivot}
    (h : rows.length = n) (hg : rows.all (fun a => a &&& mask n (WMod-1) == a) = true)
    (hcheck : verifyFast ⟨rows, List.range n⟩ n n steps = true)
    (hmax : steps.all (fun p => p.exponent ≤ 15) = true) :
    DiagonalProfile (packedMatrix (n := n) rows) (pivotCounts steps) := by
  obtain ⟨d, hd, hm⟩ := verifyFast_sound (initialValid h hg) hcheck
  rw [initialMatrix] at hm
  refine ⟨d, fun i => ?_, fun k => by rw [exponentCount_list, hd, pivotCounts], hm⟩
  have hi : d i ∈ steps.map Pivot.exponent := hd ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hi
  rw [← hpi]
  exact of_decide_eq_true (List.all_eq_true.mp hmax p hp)


-- Packed rows and elimination pivots for the eight block polynomials.
private def input0 : List Nat := [
0x200007fe800007fe800000078,
0x7fe400000000000000a800000000,
0x7fe4000000a80000000000000000,
0xe0000000000000000000000000
]
private def steps0 : List Pivot := [
⟨1, 0, 3, 1⟩,
⟨3, 0, 0, 8387⟩,
⟨3, 0, 0, 28607⟩,
⟨7, 0, 0, 12171⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock0 : verifyFast ⟨input0, List.range 4⟩ 4 4 steps0 = true := by decide +kernel
private def input1 : List Nat := [
0x60000000600007fc400007fec00000050,
0x60000000000007fb8000000000000007800000000,
0x20000000400007fd000007fe8000000780000000000000000,
0x20000000000007fc800000000000000a8000000000000000000000000,
0x200007fe400007fe4000000a800000000000000000000000000000000,
0x7fe000000000000000e00000000000000000000000000000000000000000,
0x7fe0000000e0000000000000000000000000000000000000000000000000,
0x12000000000000000000000000000000000000000000000000000000000
]
private def steps1 : List Pivot := [
⟨1, 0, 3, 10923⟩,
⟨1, 0, 4, 10923⟩,
⟨1, 0, 4, 1⟩,
⟨1, 0, 4, 1⟩,
⟨4, 0, 0, 2113⟩,
⟨7, 0, 0, 22389⟩,
⟨7, 0, 0, 22095⟩,
⟨9, 0, 0, 28607⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock1 : verifyFast ⟨input1, List.range 8⟩ 8 8 steps1 = true := by decide +kernel
private def input2 : List Nat := [
0x600000000000000000000001200007fd0000000000000000600007fd000000030,
0x600000000000000000000000c00007fc4000000000000000200007fd80000005000000000,
0x600000000000000000000000600007fb8000000000000000000007fe8000000780000000000000000,
0x600000000000000000000000000007fac000000000000000000000000000000a8000000000000000000000000,
0x200000000000000000000000c00007fd8000000000000000600007fc40000005000000000000000000000000000000000,
0x200000000000000000000000800007fd0000000000000000200007fd0000000780000000000000000000000000000000000000000,
0x200000000000000000000000400007fc8000000000000000000007fe4000000a8000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007fc0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000,
0x600007fe8000000000000000600007fb8000000780000000000000000000000000000000000000000000000000000000000000000,
0x400007fe4000000000000000200007fc8000000a8000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fe0000000000000000000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fdc000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600007fac000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fc0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps2 : List Pivot := [
⟨1, 0, 2, 10923⟩,
⟨1, 0, 2, 1⟩,
⟨1, 0, 5, 10923⟩,
⟨1, 0, 8, 10923⟩,
⟨1, 0, 2, 10923⟩,
⟨1, 0, 5, 10923⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 8, 1⟩,
⟨2, 0, 5, 1⟩,
⟨4, 0, 0, 2113⟩,
⟨4, 2, 2, 4057⟩,
⟨7, 1, 1, 18609⟩,
⟨7, 1, 1, 22095⟩,
⟨9, 0, 0, 10923⟩,
⟨9, 0, 0, 18971⟩,
⟨11, 0, 0, 20165⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock2 : verifyFast ⟨input2, List.range 16⟩ 16 16 steps2 = true := by decide +kernel
private def input3 : List Nat := [
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000060000000600007fdc000000000000000000000000000000000000000000000000000000000000000600000000000000060000000600007fdc0000000200007ff400007ff400000018,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000060000000000007fd0000000000000000000000000000000000000000000000000000000000000000600000000000000060000000000007fd00000000000007ff0000000000000003000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000600007fd0000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fd0000000000000000000007ff0000000300000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000007fc4000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fc400000000000000000000000000000050000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000060000000600007fd0000000000000000000000000000000000000000000000000000000000000000200000000000000040000000400007fe00000000200007ff000007ff00000003000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000060000000000007fc4000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000007fd80000000000007fec00000000000000500000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000600007fc4000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400007fd8000000000000000000007fec00000050000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000007fb8000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000007fd00000000000000000000000000000007800000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000060000000600007fc4000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200007fec0000000200007fec00007fec000000500000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000060000000000007fb8000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000007fe80000000000007fe80000000000000078000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe8000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe4000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000600007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe800007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe400000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000040000000400007fe0000000000000000000000000000000000000000000000000000000000000000600000000000000060000000600007fd00000000200007ff000007ff00000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000040000000000007fd8000000000000000000000000000000000000000000000000000000000000000600000000000000060000000000007fc40000000000007fec00000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000400007fd8000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fc4000000000000000000007fec00000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000007fd0000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fb80000000000000000000000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000400007fd8000000000000000000000000000000000000000000000000000000000000000200000000000000040000000400007fd80000000200007fec00007fec000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000007fd0000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000007fd00000000000007fe80000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000400007fd0000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400007fd0000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000007fc8000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000007fc8000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000400007fd0000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200007fe80000000200007fe800007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000007fc8000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000007fe40000000000007fe400000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400007fc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe4000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000007fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000400007fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe400007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000007fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000020000000200007fec000000000000000000000000000000000000000000000000000000000000000600000000000000060000000600007fc40000000200007fec00007fec000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000020000000000007fe8000000000000000000000000000000000000000000000000000000000000000600000000000000060000000000007fb80000000000007fe80000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000200007fe8000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb8000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fe4000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000020000000200007fe8000000000000000000000000000000000000000000000000000000000000000200000000000000040000000400007fd00000000200007fe800007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000020000000000007fe4000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000007fc80000000000007fe400000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000200007fe4000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400007fc8000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000007fe0000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000007fc0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000020000000200007fe4000000000000000000000000000000000000000000000000000000000000000000000000000000020000000200007fe40000000200007fe400007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000020000000000007fe0000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000007fe00000000000007fe000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000200007fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe0000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007fdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc0000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000200007fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe000007fe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000007fdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc0000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000060000000600007fb80000000200007fe800007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000060000000000007fac0000000000007fe400000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000600007fac000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fa0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000040000000400007fc80000000200007fe400007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000040000000000007fc00000000000007fe000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000400007fc0000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007fb80000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000200007fe00000000200007fe000007fe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000007fdc0000000000007fdc0000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fdc000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd8000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fdc00007fdc00000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd8000000000000016800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd8000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps3 : List Pivot := [
⟨1, 0, 3, 1⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 7, 5461⟩,
⟨1, 0, 8, 10923⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 15, 10923⟩,
⟨1, 0, 18, 5461⟩,
⟨1, 0, 19, 5461⟩,
⟨1, 0, 20, 10923⟩,
⟨1, 0, 27, 10923⟩,
⟨1, 0, 30, 5461⟩,
⟨1, 0, 31, 5461⟩,
⟨1, 0, 32, 10923⟩,
⟨1, 0, 3, 1⟩,
⟨1, 0, 9, 10923⟩,
⟨1, 0, 7, 12743⟩,
⟨1, 0, 11, 10923⟩,
⟨1, 0, 15, 16381⟩,
⟨1, 0, 21, 5461⟩,
⟨1, 0, 19, 5461⟩,
⟨1, 0, 23, 10923⟩,
⟨1, 0, 27, 1⟩,
⟨1, 0, 30, 16383⟩,
⟨1, 0, 31, 16383⟩,
⟨1, 0, 32, 1⟩,
⟨1, 0, 30, 16383⟩,
⟨1, 0, 32, 1⟩,
⟨1, 0, 32, 1⟩,
⟨1, 0, 32, 1⟩,
⟨2, 0, 8, 3641⟩,
⟨2, 0, 11, 10923⟩,
⟨2, 0, 19, 24575⟩,
⟨2, 0, 25, 1⟩,
⟨2, 0, 18, 24575⟩,
⟨2, 11, 19, 19661⟩,
⟨4, 0, 11, 26819⟩,
⟨4, 1, 10, 28607⟩,
⟨4, 8, 12, 7365⟩,
⟨4, 8, 9, 26663⟩,
⟨4, 8, 14, 31381⟩,
⟨4, 9, 15, 4057⟩,
⟨7, 0, 5, 22389⟩,
⟨7, 3, 5, 22095⟩,
⟨7, 3, 2, 18609⟩,
⟨7, 3, 2, 22095⟩,
⟨7, 3, 5, 18609⟩,
⟨7, 4, 7, 18609⟩,
⟨7, 4, 4, 19133⟩,
⟨7, 5, 0, 993⟩,
⟨9, 0, 0, 10923⟩,
⟨9, 0, 0, 28087⟩,
⟨9, 1, 1, 20165⟩,
⟨9, 1, 0, 19661⟩,
⟨9, 1, 1, 28087⟩,
⟨9, 1, 1, 18971⟩,
⟨11, 0, 0, 10923⟩,
⟨11, 0, 2, 10923⟩,
⟨11, 0, 0, 3641⟩,
⟨11, 0, 0, 10923⟩,
⟨11, 0, 0, 19661⟩,
⟨11, 0, 0, 28087⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock3 : verifyFast ⟨input3, List.range 64⟩ 64 64 steps3 = true := by decide +kernel
private def input4 : List Nat := [
0x12000000000000000000000000000000060000000600007fe800007ff800000008,
0x12000000000000000000000000000000060000000000007fdc000000000000001800000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000120000000c00007fb800000000000000020000000400007fe800007ff4000000180000000000000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000120000000000007fa000000000000000020000000000007fe00000000000000030000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000c0000000600007fd000000000000000060000000600007fd000000000000000000000000200007ff000007ff00000003000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000c0000000000007fc400000000000000060000000000007fc400000000000000000000000000007fec00000000000000500000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000600007fc40000000000000006000000000000000000000000000000000000000600007fc40000000000000000000000000000000000007fec00000050000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000007fb80000000000000006000000000000000000000000000000000000000000007fb800000000000000000000000000000000000000000000007800000000000000000000000000000000000000000000000000000000,
0x1e0000001200007f70000000000000000000000000000000000000000000000002000000000000000000000000000000080000000400007fe000000000000000020000000400007fe000007ff0000000300000000000000000000000000000000000000000000000000000000000000000,
0x1e0000000000007f4c000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000007fd800000000000000020000000000007fd80000000000000050000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000060000000600007fc4000000000000000000000000000000000000000000000002000000000000000000000000000000040000000400007fd800000000000000000000000200007fec00007fec0000005000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000060000000000007fb8000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000007fd000000000000000000000000000007fe800000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000c00000000000000000000000600007fb8000000000000000000000000000000000000000000000002000000000000000000000000000000000000000400007fd00000000000000000000000000000000000007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000c00000000000000000000000000007fac000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000007fc80000000000000000000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000060000000600007fc40000000000000000000000000000000000000000000000040000000200007fec00000000000000020000000400007fd800007fec000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000060000000000007fb80000000000000000000000000000000000000000000000040000000000007fe800000000000000020000000000007fd00000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000060000000600007fb800000000000000000000000000000000000000000000000000000000000000020000000200007fe800000000000000000000000200007fe800007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000060000000000007fac00000000000000000000000000000000000000000000000000000000000000020000000000007fe400000000000000000000000000007fe400000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000600000000000000000000000600007fac00000000000000000000000000000000000000000000000000000000000000000000000200007fe40000000000000000000000000000000000007fe4000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000600000000000000000000000000007fa000000000000000000000000000000000000000000000000000000000000000000000000000007fe00000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000600000000000000000000000600007fb80000000000000000000000000000000000000000000000020000000400007fd000007fe8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000600000000000000000000000000007fac0000000000000000000000000000000000000000000000020000000000007fc800000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000060000000600007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe400007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000060000000000007fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000600007fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000007f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800000000000000020000000400007fd800007fec000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800000000000000020000000000007fd00000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x180000000000000000000000000000000600000000000000060000000800007fa00000000200007fe800007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x180000000000000000000000000000000600000000000000060000000000007f900000000000007fe400000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000040000000400007fc80000000400007fc8000000000000000000007fe4000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000040000000000007fc00000000000007fc0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa0000000c00007f5800000000000000020000000200007fe40000000200007fe400007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa0000000000007f4000000000000000020000000000007fe00000000000007fe000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000400007fc000000000000000000000000200007fe0000000000000000000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007fb800000000000000000000000000007fdc000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000400007fc000000000000000000000000200007fe000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007fb800000000000000000000000000007fdc000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000400007fb80000000000000000000000000000000000007fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007fb0000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000200007fe000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000007fdc00000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000400007fb800007fdc00000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007fb0000000000000016800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600007f8800007fd8000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7f7c00000000000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd4000001b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps4 : List Pivot := [
⟨1, 0, 3, 10923⟩,
⟨1, 0, 4, 10923⟩,
⟨1, 0, 4, 1⟩,
⟨1, 0, 4, 1⟩,
⟨1, 0, 8, 10923⟩,
⟨1, 0, 8, 10923⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 2, 13, 16383⟩,
⟨1, 2, 14, 16383⟩,
⟨1, 2, 14, 1⟩,
⟨1, 2, 14, 1⟩,
⟨1, 2, 18, 5461⟩,
⟨1, 2, 18, 5461⟩,
⟨1, 2, 19, 20753⟩,
⟨1, 2, 20, 5461⟩,
⟨1, 2, 21, 5461⟩,
⟨1, 2, 22, 10923⟩,
⟨1, 2, 16, 5461⟩,
⟨1, 2, 19, 10923⟩,
⟨1, 4, 23, 5461⟩,
⟨1, 4, 24, 10923⟩,
⟨1, 16, 24, 10923⟩,
⟨1, 16, 24, 10923⟩,
⟨2, 0, 3, 3641⟩,
⟨2, 0, 14, 1⟩,
⟨2, 0, 3, 4915⟩,
⟨2, 0, 9, 24575⟩,
⟨2, 0, 12, 28399⟩,
⟨2, 0, 12, 28399⟩,
⟨2, 0, 12, 1⟩,
⟨2, 0, 13, 1⟩,
⟨4, 0, 14, 28607⟩,
⟨4, 5, 13, 12875⟩,
⟨7, 0, 3, 32269⟩,
⟨7, 1, 5, 22095⟩,
⟨7, 2, 4, 7791⟩,
⟨7, 2, 2, 17611⟩,
⟨8, 2, 5, 28607⟩,
⟨9, 0, 2, 12171⟩,
⟨9, 0, 0, 28607⟩,
⟨11, 0, 3, 10923⟩,
⟨11, 0, 2, 3641⟩,
⟨11, 0, 1, 10923⟩,
⟨11, 0, 1, 28087⟩,
⟨11, 0, 2, 2979⟩,
⟨11, 0, 0, 28399⟩,
⟨14, 0, 0, 1⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock4 : verifyFast ⟨input4, List.range 48⟩ 48 48 steps4 = true := by decide +kernel
private def input5 : List Nat := [
0x7ffa0000002400000000000000000000000000000000000000000000001200000000000000020000000400007fe800007ff400000018,
0x3000000000000000000000000000000000000000000000001200000000000000020000000000007fe0000000000000003000000000,
0x7ffa00000000000000000000000000000000000000000000001200000000000000060000000600007fd00000000000000000000000000000000000000000000000060000000600007fd00000000200007ff000007ff0000000300000000000000000,
0x7ffa00000000000000000000000000000000000000000000001200000000000000060000000000007fc40000000000000000000000000000000000000000000000060000000000007fc40000000000007fec0000000000000050000000000000000000000000,
0x600000000000000000000000000000000000000000000001200000000000000000000000600007fc40000000000000000000000000000000000000000000000060000000600007fc4000000000000000000007fec0000005000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000001200000000000000000000000000007fb80000000000000000000000000000000000000000000000060000000000007fb8000000000000000000000000000000780000000000000000000000000000000000000000,
0x7ff40000000000007ffe00007ffc00000028000000000000000000000000000000060000000600007fc400000000000000000000000000000000000000000000000000000000000000060000000200007fec00007fec00000050000000000000000000000000000000000000000000000000,
0x7ff40000000000007ffe0000000000000030000000000000000000000000000000060000000000007fb800000000000000000000000000000000000000000000000000000000000000060000000000007fe8000000000000007800000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c0000000600007fb800000000000000000000000000000000000000000000000000000000000000000000000400007fd000007fe8000000780000000000000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c0000000000007fac00000000000000000000000000000000000000000000000000000000000000000000000000007fc800000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa00007ffe0000001c000000000000000600000000000000000000000000000000000000000000000000000000000000000000000600007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa0000000000000020000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000007fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000007ffa00000000000000020000000400007fe000007ff00000003000000000000000000000000000007ffc00007ff800000040000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000007ffa00000000000000020000000000007fd8000000000000005000000000000000000000000000007ffc000000000000005000000000000000000000000000000000000000000000000000000000,
0x7ffa00000000000000020000000000000000000000000000000000000000000000060000000600007fc40000000200007fec00007fec000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa00000000000000020000000000000000000000000000000000000000000000060000000000007fb80000000000007fe80000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc00000000000000000000000400007fd0000000000000000000000000000000060000000600007fb8000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc00000000000000000000000000007fc8000000000000000000000000000000060000000000007fac000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000300000000000000000000000000000000000000000000000060000000200007fe800007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x380000000000000000000000000000000000000000000000060000000000007fe400000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000080000000400007fc80000000000000000000000000000000000000000000000000000000400007fc800007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000080000000000007fc00000000000000000000000000000000000000000000000000000000000007fc000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc00007ffe0000002000000000000000000000000400007fc0000000000000000000000000000000000000000000000000000000000000000000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000000000002400000000000000000000000000007fb8000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000060000000600007fb80000000200007fe800007fe8000000780000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000060000000000007fac0000000000007fe400000000000000a80000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000600007fac000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007fa0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007ffe0000000200007fe400007fe4000000a80000000000000000000000000000000000007ffc0000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007ffe0000000000007fe000000000000000e00000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000400007fc000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000007fb8000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000240000000000000000000000000000000000007fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x28000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000600007fa000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000007f9400000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400007fb800007fdc00000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fb0000000000000016800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd8000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps5 : List Pivot := [
⟨1, 0, 4, 1⟩,
⟨1, 0, 4, 1⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 11, 16383⟩,
⟨1, 1, 14, 5461⟩,
⟨1, 1, 23, 10923⟩,
⟨1, 1, 14, 10923⟩,
⟨1, 1, 23, 10923⟩,
⟨1, 1, 5, 10923⟩,
⟨1, 2, 8, 5461⟩,
⟨1, 2, 14, 16383⟩,
⟨1, 2, 8, 3641⟩,
⟨1, 2, 17, 3641⟩,
⟨1, 4, 20, 10923⟩,
⟨1, 4, 20, 10923⟩,
⟨1, 12, 20, 16383⟩,
⟨1, 12, 20, 16383⟩,
⟨2, 0, 9, 13653⟩,
⟨2, 0, 4, 28087⟩,
⟨2, 2, 12, 8195⟩,
⟨2, 2, 12, 16381⟩,
⟨2, 6, 6, 4915⟩,
⟨4, 1, 1, 26663⟩,
⟨4, 2, 13, 28317⟩,
⟨4, 4, 1, 2113⟩,
⟨7, 1, 4, 16583⟩,
⟨7, 1, 9, 14247⟩,
⟨7, 1, 9, 20285⟩,
⟨7, 3, 8, 26413⟩,
⟨9, 0, 0, 10923⟩,
⟨9, 1, 2, 18971⟩,
⟨9, 2, 3, 20285⟩,
⟨11, 0, 0, 28399⟩,
⟨11, 0, 0, 10923⟩,
⟨11, 0, 2, 20165⟩,
⟨11, 0, 0, 19661⟩,
⟨11, 0, 0, 2979⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock5 : verifyFast ⟨input5, List.range 40⟩ 40 40 steps5 = true := by decide +kernel
private def input6 : List Nat := [
0x12000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007ff4000000000000000600007ff400000000,
0x12000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fe8000000000000000200007ff00000000800000000,
0x12000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fdc000000000000000000007ff4000000180000000000000000,
0x12000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fd000000000000000000000000000000030000000000000000000000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000002400007fd00000000000000000000000000000000200000000000000000000000c00007ff0000000000000000600007fe80000000800000000000000000000000000000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000001800007fb80000000000000000000000000000000200000000000000000000000800007fe8000000000000000200007fe8000000180000000000000000000000000000000000000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000000c00007fa00000000000000000000000000000000200000000000000000000000400007fe0000000000000000000007ff000000030000000000000000000000000000000000000000000000000,
0x36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000007f880000000000000000000000000000000200000000000000000000000000007fd80000000000000000000000000000005000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c00000000000000000000001200007fdc0000000000000000000000000000000600000000000000000000001200007fdc0000000000000000000000000000000000000000000000000000000600007ff4000000000000000600007fdc000000180000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000c00007fd00000000000000000000000000000000600000000000000000000000c00007fd00000000000000000000000000000000000000000000000000000000400007ff0000000000000000200007fe000000030000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000600007fc40000000000000000000000000000000600000000000000000000000600007fc40000000000000000000000000000000000000000000000000000000200007fec000000000000000000007fec0000005000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000007fb80000000000000000000000000000000600000000000000000000000000007fb80000000000000000000000000000000000000000000000000000000000007fe8000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fd000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200007fd00000000000000000000000000000000000000000000000000000000000000000000000000000000600007fd000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fc400000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fc40000000000000000000000000000000000000000000000000000000000000000000000000000000200007fd80000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb800000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1e00000000000000000000003600007f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000800000000000000000000000c00007fe80000000000000000000000000000000200000000000000000000000c00007fe8000000000000000600007fdc0000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1e00000000000000000000002400007f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000800000000000000000000000800007fe00000000000000000000000000000000200000000000000000000000800007fe0000000000000000200007fe0000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1e00000000000000000000001200007f4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000800000000000000000000000400007fd80000000000000000000000000000000200000000000000000000000400007fd8000000000000000000007fec00000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1e00000000000000000000000000007f28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000007fd00000000000000000000000000000000200000000000000000000000000007fd00000000000000000000000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000001200007fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000c00007fe00000000000000000000000000000000000000000000000000000000600007ff0000000000000000600007fd0000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000c00007fc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000800007fd80000000000000000000000000000000000000000000000000000000400007fec000000000000000200007fd800000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000600007fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400007fd00000000000000000000000000000000000000000000000000000000200007fe8000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000000007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000007fc80000000000000000000000000000000000000000000000000000000000007fe4000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000c0000000000000000000000000000000000000000000000000000001200007fc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fd80000000000000000000000000000000000000000000000000000000000000000000000000000000600007fc400000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000c00007fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800007fd00000000000000000000000000000000000000000000000000000000000000000000000000000000200007fd00000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000600007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000007fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000001200007fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000600007ff00000000000000000000000000000000200000000000000000000000c00007fe0000000000000000600007fd00000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000c00007fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400007fec0000000000000000000000000000000200000000000000000000000800007fd8000000000000000200007fd8000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000600007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000200007fe80000000000000000000000000000000200000000000000000000000400007fd0000000000000000000007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x120000000000000000000000000000000600000000000000000000000000007fac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000007fe40000000000000000000000000000000200000000000000000000000000007fc8000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000001200007fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000600007fec0000000000000000000000000000000000000000000000000000000600007fec000000000000000600007fc4000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000000c00007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400007fe80000000000000000000000000000000000000000000000000000000400007fe8000000000000000200007fd000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000000600007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000200007fe40000000000000000000000000000000000000000000000000000000200007fe4000000000000000000007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000000000007fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000007fe00000000000000000000000000000000000000000000000000000000000007fe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000001200007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fe80000000000000000000000000000000000000000000000000000000000000000000000000000000600007fb800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000c00007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fe40000000000000000000000000000000000000000000000000000000000000000000000000000000200007fc8000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000600007fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000007f940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000000000000000000060000000000000000000000000000000000000000000000000000001200007fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000c00007fd8000000000000000600007fc40000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000000000000000000060000000000000000000000000000000000000000000000000000000c00007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000800007fd0000000000000000200007fd0000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000000000000000000060000000000000000000000000000000000000000000000000000000600007fac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400007fc8000000000000000000007fe4000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000007fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000007fc0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fe8000000000000000600007fb8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fe4000000000000000200007fc8000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fe0000000000000000000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200007fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fac000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fc0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000200000000000000000000000c00007fe0000000000000000600007fd00000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000200000000000000000000000800007fd8000000000000000200007fd8000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000200000000000000000000000400007fd0000000000000000000007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000200000000000000000000000000007fc8000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1800000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000001800007fb000000000000000000000000600007fec000000000000000600007fc4000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1800000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000001000007fa000000000000000000000000400007fe8000000000000000200007fd000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1800000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000000800007f9000000000000000000000000200007fe4000000000000000000007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1800000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000000000000000007f8000000000000000000000000000007fe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000400000000000000000000000c00007fd000000000000000000000000c00007fd000000000000000000000000000000000000000000000000600007fb800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000400000000000000000000000800007fc800000000000000000000000800007fc800000000000000000000000000000000000000000000000200007fc8000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400007fc000000000000000000000000400007fc000000000000000000000000000000000000000000000000000007fe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000007fb800000000000000000000000000007fb80000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa00000000000000000000002400007f700000000000000000000000000000000200000000000000000000000600007fe800000000000000000000000600007fe8000000000000000600007fb80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa00000000000000000000001800007f580000000000000000000000000000000200000000000000000000000400007fe400000000000000000000000400007fe4000000000000000200007fc8000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa00000000000000000000000c00007f400000000000000000000000000000000200000000000000000000000200007fe000000000000000000000000200007fe0000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xa00000000000000000000000000007f280000000000000000000000000000000200000000000000000000000000007fdc00000000000000000000000000007fdc0000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fc80000000000000000000000000000000000000000000000000000000600007fe400000000000000000000000000000000000000000000000600007fac000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000800007fc00000000000000000000000000000000000000000000000000000000400007fe000000000000000000000000000000000000000000000000200007fc0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000400007fb80000000000000000000000000000000000000000000000000000000200007fdc00000000000000000000000000000000000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fb00000000000000000000000000000000000000000000000000000000000007fd800000000000000000000000000000000000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fc80000000000000000000000000000000000000000000000000000000600007fe4000000000000000600007fac000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000800007fc00000000000000000000000000000000000000000000000000000000400007fe0000000000000000200007fc0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000400007fb80000000000000000000000000000000000000000000000000000000200007fdc000000000000000000007fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fb00000000000000000000000000000000000000000000000000000000000007fd800000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fc00000000000000000000000000000000000000000000000000000000000000000000000000000000600007fa0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000800007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000200007fb8000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000400007fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000007fd800000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000600007fe4000000000000000600007fac000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000400007fe0000000000000000200007fc0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000200007fdc000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000007fd8000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fc0000000000000000600007fa0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000800007fb8000000000000000200007fb80000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000400007fb0000000000000000000007fd8000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007fa8000000000000000000000000000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1200007f94000000000000000600007f940000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc00007f88000000000000000200007fb0000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600007f7c000000000000000000007fd4000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7f700000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600007f88000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fa8000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd00000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps6 : List Pivot := [
⟨1, 0, 2, 10923⟩,
⟨1, 0, 2, 1⟩,
⟨1, 0, 5, 10923⟩,
⟨1, 0, 8, 10923⟩,
⟨1, 0, 2, 10923⟩,
⟨1, 0, 5, 10923⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 10, 12743⟩,
⟨1, 0, 10, 5461⟩,
⟨1, 0, 16, 10923⟩,
⟨1, 0, 16, 10923⟩,
⟨1, 0, 10, 26093⟩,
⟨1, 0, 10, 10923⟩,
⟨1, 0, 24, 10923⟩,
⟨1, 0, 24, 10923⟩,
⟨1, 4, 14, 5461⟩,
⟨1, 4, 14, 16383⟩,
⟨1, 4, 25, 16383⟩,
⟨1, 4, 28, 16383⟩,
⟨1, 4, 22, 5461⟩,
⟨1, 4, 25, 5461⟩,
⟨1, 4, 28, 1⟩,
⟨1, 4, 28, 1⟩,
⟨1, 4, 30, 12743⟩,
⟨1, 4, 30, 26093⟩,
⟨1, 4, 36, 5461⟩,
⟨1, 4, 36, 5461⟩,
⟨1, 4, 6, 10923⟩,
⟨1, 4, 6, 13405⟩,
⟨1, 4, 37, 20753⟩,
⟨1, 4, 40, 5461⟩,
⟨1, 4, 34, 3381⟩,
⟨1, 4, 37, 29647⟩,
⟨1, 4, 41, 5461⟩,
⟨1, 4, 44, 10923⟩,
⟨1, 4, 22, 12743⟩,
⟨1, 4, 22, 30341⟩,
⟨1, 4, 36, 7389⟩,
⟨1, 4, 39, 10923⟩,
⟨1, 8, 42, 7147⟩,
⟨1, 8, 42, 3641⟩,
⟨1, 8, 45, 5461⟩,
⟨1, 8, 48, 10923⟩,
⟨1, 32, 42, 3641⟩,
⟨1, 32, 45, 10923⟩,
⟨1, 32, 48, 10923⟩,
⟨1, 32, 48, 10923⟩,
⟨2, 0, 3, 8195⟩,
⟨2, 0, 6, 1⟩,
⟨2, 0, 1, 26917⟩,
⟨2, 0, 4, 25007⟩,
⟨2, 0, 6, 29493⟩,
⟨2, 0, 6, 29493⟩,
⟨2, 0, 22, 18957⟩,
⟨2, 0, 22, 27851⟩,
⟨2, 0, 5, 14747⟩,
⟨2, 0, 24, 28035⟩,
⟨2, 0, 27, 19661⟩,
⟨2, 0, 30, 4915⟩,
⟨2, 0, 24, 1⟩,
⟨2, 0, 27, 8195⟩,
⟨2, 0, 30, 16381⟩,
⟨2, 0, 30, 24575⟩,
⟨2, 0, 5, 21425⟩,
⟨2, 11, 8, 3589⟩,
⟨4, 2, 6, 9673⟩,
⟨4, 5, 1, 2061⟩,
⟨4, 8, 12, 10761⟩,
⟨4, 8, 4, 32153⟩,
⟨5, 10, 20, 22971⟩,
⟨7, 2, 10, 6203⟩,
⟨7, 4, 12, 6521⟩,
⟨7, 4, 10, 1461⟩,
⟨7, 4, 9, 29415⟩,
⟨8, 6, 15, 18409⟩,
⟨8, 8, 10, 5909⟩,
⟨9, 1, 5, 20389⟩,
⟨9, 1, 1, 23593⟩,
⟨9, 1, 7, 7085⟩,
⟨9, 2, 4, 18127⟩,
⟨10, 3, 7, 31711⟩,
⟨11, 0, 0, 28087⟩,
⟨11, 0, 4, 19661⟩,
⟨11, 0, 4, 3641⟩,
⟨11, 0, 3, 28399⟩,
⟨11, 0, 2, 20165⟩,
⟨11, 0, 2, 28399⟩,
⟨11, 0, 3, 10923⟩,
⟨11, 0, 6, 28399⟩,
⟨11, 0, 4, 1⟩,
⟨11, 1, 3, 2979⟩,
⟨12, 1, 0, 10923⟩,
⟨14, 0, 0, 1⟩,
⟨14, 0, 1, 1⟩,
⟨15, 0, 0, 1⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock6 : verifyFast ⟨input6, List.range 96⟩ 96 96 steps6 = true := by decide +kernel
private def input7 : List Nat := [
0x7fee000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000200000000000000000000000c00007ff0000000000000000600007fe800000008,
0x7ff4000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000200000000000000000000000800007fe8000000000000000200007fe80000001800000000,
0x7ffa000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000200000000000000000000000400007fe0000000000000000000007ff0000000300000000000000000,
0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000200000000000000000000000000007fd800000000000000000000000000000050000000000000000000000000,
0x7ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000600000000000000000000001200007fdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fdc00000000000000000000000600007ff4000000000000000600007fdc0000001800000000000000000000000000000000,
0x7ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000600000000000000000000000c00007fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fd000000000000000000000000400007ff0000000000000000200007fe0000000300000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000600000000000000000000000600007fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fc400000000000000000000000200007fec000000000000000000007fec00000050000000000000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000600000000000000000000000000007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fb800000000000000000000000000007fe80000000000000000000000000000007800000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000001200007fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fd000000000000000000000000000000000000000000000000600007fd0000000300000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000c00007fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fc400000000000000000000000000000000000000000000000200007fd800000050000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000600007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb800000000000000000000000000000000000000000000000000007fe80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000007fac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac00000000000000000000000000000000000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff400000000000000000000000000007ffe000000000000000000007ff400000020000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007ff0000000000000000600007fd000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff400000000000000000000000000007ffe000000000000000000007ff800000028000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000400007fec000000000000000200007fd80000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff400000000000000000000000000007ffe000000000000000000007ffc00000030000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000200007fe8000000000000000000007fe8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff400000000000000000000000000007ffe00000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fe4000000000000000000000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000001200007fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fd8000000000000000600007fc40000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000c00007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800007fd0000000000000000200007fd0000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000600007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fc8000000000000000000007fe4000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe00000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000007fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa000000000000000000007ffa00000018000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200007fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fb8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa000000000000000000007ffc0000001c000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fc8000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa000000000000000000007ffe00000020000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa00000000000000000000000000000024000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffa0000000000000000000000000000000200000000000000000000000c00007fe8000000000000000600007fdc000000180000000000000000000000000000000000000000000000000000000000007ffc000000000000000000007fe800000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffa0000000000000000000000000000000200000000000000000000000800007fe0000000000000000200007fe0000000300000000000000000000000000000000000000000000000000000000000007ffc000000000000000000007ff00000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffa0000000000000000000000000000000200000000000000000000000400007fd8000000000000000000007fec000000500000000000000000000000000000000000000000000000000000000000007ffc000000000000000000007ff8000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffa0000000000000000000000000000000200000000000000000000000000007fd0000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000007ffc00000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fd000000000000000000000000600007ff0000000000000000600007fd00000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fc400000000000000000000000400007fec000000000000000200007fd8000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fb800000000000000000000000200007fe8000000000000000000007fe800000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fac00000000000000000000000000007fe4000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc0000000000000000000000000000000000000000000000000000000c00007fd8000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fc400000000000000000000000000000000000000000000000600007fc4000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc0000000000000000000000000000000000000000000000000000000800007fd0000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fb800000000000000000000000000000000000000000000000200007fd000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc0000000000000000000000000000000000000000000000000000000400007fc8000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fac00000000000000000000000000000000000000000000000000007fe4000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc0000000000000000000000000000000000000000000000000000000000007fc0000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fa000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff40000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fec000000000000000600007fc400000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ff80000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000400007fe8000000000000000200007fd00000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc0000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000200007fe4000000000000000000007fe4000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fe0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000800000000000000000000000c00007fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fd0000000000000000600007fb80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000800000000000000000000000800007fc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800007fc8000000000000000200007fc8000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000800000000000000000000000400007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fc0000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fb80000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000000000000000007ffa0000001c0000000000000000000000000000000000000000000000000000000c00007fc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600007fac000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000000000000000007ffc000000200000000000000000000000000000000000000000000000000000000800007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200007fc0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000000000000000007ffe000000240000000000000000000000000000000000000000000000000000000400007fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000007fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000600000000000000000000001200007fc400000000000000000000000600007fec000000000000000600007fc40000005000000000000000000000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff4000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000600000000000000000000000c00007fb800000000000000000000000400007fe8000000000000000200007fd00000007800000000000000000000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000600000000000000000000000600007fac00000000000000000000000200007fe4000000000000000000007fe4000000a800000000000000000000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000007fa000000000000000000000000000007fe0000000000000000000000000000000e000000000000000000000000000007ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000001200007fb800000000000000000000000000000000000000000000000600007fb80000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fac00000000000000000000000000000000000000000000000200007fc8000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000600007fa000000000000000000000000000000000000000000000000000007fe0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007f94000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000600007fe8000000000000000600007fb8000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff4000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000400007fe4000000000000000200007fc8000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000200007fe0000000000000000000007fe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000007fdc000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00007fc8000000000000000600007fac000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800007fc0000000000000000200007fc0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400007fb8000000000000000000007fdc000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fb000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffa000000200000000000000000000000000000000000000000000000000000000000000000000000000000000600007fa0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffc000000240000000000000000000000000000000000000000000000000000000000000000000000000000000200007fb8000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7ffe000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000007fd800000168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000001200007fac000000000000000600007fac000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000c00007fa0000000000000000200007fc0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000600007f94000000000000000000007fdc0000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600000000000000000000000000007f88000000000000000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xc00007fc0000000000000000600007fa0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800007fb8000000000000000200007fb80000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400007fb0000000000000000000007fd8000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fa8000000000000000000000000000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x600007f940000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200007fb0000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x7fd4000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
private def steps7 : List Pivot := [
⟨1, 0, 2, 10923⟩,
⟨1, 0, 2, 1⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 8, 1⟩,
⟨1, 0, 2, 10923⟩,
⟨1, 0, 2, 5461⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 0, 6, 5461⟩,
⟨1, 0, 6, 10923⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 0, 12, 10923⟩,
⟨1, 0, 15, 5461⟩,
⟨1, 1, 22, 16383⟩,
⟨1, 2, 17, 3641⟩,
⟨1, 2, 36, 1⟩,
⟨1, 2, 27, 5461⟩,
⟨1, 2, 46, 10923⟩,
⟨1, 2, 21, 3641⟩,
⟨1, 2, 36, 1⟩,
⟨1, 2, 27, 10923⟩,
⟨1, 2, 46, 10923⟩,
⟨1, 2, 4, 10923⟩,
⟨1, 3, 11, 16383⟩,
⟨1, 4, 6, 10923⟩,
⟨1, 4, 25, 28399⟩,
⟨1, 4, 16, 3641⟩,
⟨1, 4, 32, 5461⟩,
⟨1, 4, 10, 32161⟩,
⟨1, 4, 29, 3641⟩,
⟨1, 4, 16, 3641⟩,
⟨1, 4, 35, 3641⟩,
⟨1, 8, 22, 16383⟩,
⟨1, 8, 29, 5461⟩,
⟨1, 8, 40, 10923⟩,
⟨1, 8, 40, 10923⟩,
⟨1, 24, 34, 16381⟩,
⟨1, 24, 34, 19659⟩,
⟨1, 24, 40, 16383⟩,
⟨1, 24, 40, 16383⟩,
⟨2, 0, 13, 16381⟩,
⟨2, 0, 6, 19661⟩,
⟨2, 0, 23, 28567⟩,
⟨2, 0, 2, 20935⟩,
⟨2, 0, 29, 30949⟩,
⟨2, 3, 2, 28399⟩,
⟨2, 3, 15, 10923⟩,
⟨2, 3, 29, 4915⟩,
⟨2, 3, 29, 13655⟩,
⟨2, 3, 15, 4915⟩,
⟨2, 6, 22, 9831⟩,
⟨2, 9, 17, 27851⟩,
⟨2, 9, 17, 27851⟩,
⟨4, 0, 4, 31381⟩,
⟨4, 3, 13, 12171⟩,
⟨4, 7, 5, 12171⟩,
⟨4, 12, 17, 1461⟩,
⟨7, 0, 0, 22095⟩,
⟨7, 0, 6, 32551⟩,
⟨7, 1, 3, 2611⟩,
⟨7, 3, 3, 18513⟩,
⟨7, 3, 8, 13703⟩,
⟨7, 10, 9, 26413⟩,
⟨8, 6, 10, 5909⟩,
⟨9, 0, 0, 22771⟩,
⟨9, 0, 2, 28607⟩,
⟨9, 3, 4, 19661⟩,
⟨9, 3, 8, 20285⟩,
⟨11, 0, 2, 20165⟩,
⟨11, 0, 2, 20165⟩,
⟨11, 0, 0, 10923⟩,
⟨11, 0, 2, 28087⟩,
⟨11, 0, 2, 19661⟩,
⟨11, 0, 4, 10923⟩,
⟨11, 0, 0, 28399⟩,
⟨11, 0, 4, 28087⟩,
⟨11, 0, 0, 28087⟩,
⟨11, 0, 1, 20165⟩,
⟨11, 0, 0, 28399⟩,
⟨14, 0, 0, 1⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyBlock7 : verifyFast ⟨input7, List.range 80⟩ 80 80 steps7 = true := by decide +kernel

-- Packed rows of the block matrices before the quadratic polynomial is applied.
private def blockRows0 : List ℕ :=
  [0x7fff00007fff0000000a,
  0x7fff000000000000000c00000000,
  0x7fff0000000c0000000000000000,
  0xe000000000000000000000000]

private def blockRows1 : List ℕ :=
  [0x7ffd00007fff00000008,
  0x7ffd000000000000000a00000000,
  0x7ffe00007fff0000000a0000000000000000,
  0x7ffe000000000000000c000000000000000000000000,
  0x7fff00007fff0000000c00000000000000000000000000000000,
  0x7fff000000000000000e0000000000000000000000000000000000000000,
  0x7fff0000000e000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000]

private def blockRows2 : List ℕ :=
  [0x7ffd000000000000000000007ffd00000006,
  0x7ffd000000000000000000007ffe0000000800000000,
  0x7ffd000000000000000000007fff0000000a0000000000000000,
  0x7ffd0000000000000000000000000000000c000000000000000000000000,
  0x7ffe000000000000000000007ffd0000000800000000000000000000000000000000,
  0x7ffe000000000000000000007ffe0000000a0000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff0000000c000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffd0000000a0000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def blockRows3 : List ℕ :=
  [0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff00007fff00000004,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff000000000000000600000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd000000000000000000007fff000000060000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000008000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff00007fff0000000600000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff00000000000000080000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff00000008000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff00007fff000000080000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff00007fff0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd000000000000000000007fff00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff00007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000007fff000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00007fff0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff00007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007fff000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000000007fff00007fff0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000000000007fff0000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00007fff00000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def blockRows4 : List ℕ :=
  [0x7ffd00007fff00000002,
  0x7ffd000000000000000400000000,
  0x7ffa00000000000000000000000000007ffe00007fff000000040000000000000000,
  0x7ffa00000000000000000000000000007ffe0000000000000006000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd00000000000000000000000000007fff00007fff0000000600000000000000000000000000000000,
  0x7ffd00000000000000000000000000007ffd00000000000000000000000000007fff00000000000000080000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000007fff00000008000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000007ffe00007fff000000060000000000000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000007ffe0000000000000008000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000007fff00007fff0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000007fff000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007ffe00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007ffe000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff00007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffe00007fff0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffe000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc0000000000007fff00007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc0000000000007fff000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007ffe000000000000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000007ffe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa00000000000000000000000000007fff0000000000007fff00007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa00000000000000000000000000007fff0000000000007fff000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007fff000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007fff000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007fff00007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007fff000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000007fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007fff00000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def blockRows5 : List ℕ :=
  [0x300000000000000000000000000000000000000000000000000000000000000000000000000007ffe00007fff00000004,
  0x300000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000600000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff00007fff000000060000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000007fff0000000000000008000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd000000000000000000007fff0000000800000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000a0000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff00007fff00000008000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000a00000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007ffe00007fff0000000a0000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007fff00000006000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff00007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000007ffd000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000007ffd0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007ffe00007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007ffe000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000007ffe000000000000000000000000000000000000000000000000000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000007ffe000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff00007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000007fff000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00007fff0000000c00000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000e0000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000007fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00007fff00000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def blockRows6 : List ℕ :=
  [0x7ffd000000000000000000007ffd00000000,
  0x7ffd000000000000000000007ffe0000000200000000,
  0x7ffd000000000000000000007fff000000040000000000000000,
  0x7ffd00000000000000000000000000000006000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000200000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe000000040000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff00000006000000000000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000800000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd000000040000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe00000006000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffe000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00000000000000000000000000007fff000000000000000000007ffd000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00000000000000000000000000007fff000000000000000000007ffe0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00000000000000000000000000007fff000000000000000000007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc00000000000000000000000000007fff0000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe00000000000000000000000000000000000000000000000000007ffd0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe00000000000000000000000000000000000000000000000000007ffe0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe00000000000000000000000000000000000000000000000000007fff0000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff000000000000000000007ffd0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff000000000000000000007ffe0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffa0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000007fff0000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000007ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000007ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000007fff00000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffe0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007ffd0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007ffe000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007fff00000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff0000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def blockRows7 : List ℕ :=
  [0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd00000002,
  0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe0000000400000000,
  0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff000000060000000000000000,
  0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000008000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000007fff000000000000000000007ffd0000000400000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000007fff000000000000000000007ffe000000060000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000007fff000000000000000000007fff00000008000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000007fff0000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007ffd000000060000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007ffe00000008000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007fff0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd00000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd00000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffe0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007ffd0000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007ffe000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007fff0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007ffd000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007ffe0000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd00000000000000000000000000000000000000000000000000007fff0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffd00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007ffe0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffd0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007ffe0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007ffd00000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007ffe0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff000000000000000000007fff0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000007fff0000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000007ffd0000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000007ffe0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd00000000000000000000000000000000000000000000000000007fff0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffd0000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007ffe0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000007fff0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffe0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007ffd0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007ffe0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000007fff0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffd0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007ffe0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000000000000000007fff000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffd0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def sparseLeaf0 : List (SparseRow 4) := [
  [(0, 10), (1, 32767), (2, 32767)],
  [(1, 12), (3, 32767)],
  [(2, 12), (3, 32767)],
  [(3, 14)]]

private def sparseLeaf1 : List (SparseRow 8) := [
  [(0, 8), (1, 32767), (2, 32765)],
  [(1, 10), (3, 32765)],
  [(2, 10), (3, 32767), (4, 32766)],
  [(3, 12), (5, 32766)],
  [(4, 12), (5, 32767), (6, 32767)],
  [(5, 14), (7, 32767)],
  [(6, 14), (7, 32767)],
  [(7, 16)]]

private def sparseLeaf2 : List (SparseRow 16) := [
  [(0, 6), (1, 32765), (4, 32765)],
  [(1, 8), (2, 32766), (5, 32765)],
  [(2, 10), (3, 32767), (6, 32765)],
  [(3, 12), (7, 32765)],
  [(4, 8), (5, 32765), (8, 32766)],
  [(5, 10), (6, 32766), (9, 32766)],
  [(6, 12), (7, 32767), (10, 32766)],
  [(7, 14), (11, 32766)],
  [(8, 10), (9, 32765), (12, 32767)],
  [(9, 12), (10, 32766), (13, 32767)],
  [(10, 14), (11, 32767), (14, 32767)],
  [(11, 16), (15, 32767)],
  [(12, 12), (13, 32765)],
  [(13, 14), (14, 32766)],
  [(14, 16), (15, 32767)],
  [(15, 18)]]

private def sparseLeaf3 : List (SparseRow 64) := [
  [(0, 4), (1, 32767), (2, 32767), (4, 32765), (16, 32765)],
  [(1, 6), (3, 32767), (5, 32765), (17, 32765)],
  [(2, 6), (3, 32767), (6, 32765), (18, 32765)],
  [(3, 8), (7, 32765), (19, 32765)],
  [(4, 6), (5, 32767), (6, 32767), (8, 32766), (20, 32765)],
  [(5, 8), (7, 32767), (9, 32766), (21, 32765)],
  [(6, 8), (7, 32767), (10, 32766), (22, 32765)],
  [(7, 10), (11, 32766), (23, 32765)],
  [(8, 8), (9, 32767), (10, 32767), (12, 32767), (24, 32765)],
  [(9, 10), (11, 32767), (13, 32767), (25, 32765)],
  [(10, 10), (11, 32767), (14, 32767), (26, 32765)],
  [(11, 12), (15, 32767), (27, 32765)],
  [(12, 10), (13, 32767), (14, 32767), (28, 32765)],
  [(13, 12), (15, 32767), (29, 32765)],
  [(14, 12), (15, 32767), (30, 32765)],
  [(15, 14), (31, 32765)],
  [(16, 6), (17, 32767), (18, 32767), (20, 32765), (32, 32766)],
  [(17, 8), (19, 32767), (21, 32765), (33, 32766)],
  [(18, 8), (19, 32767), (22, 32765), (34, 32766)],
  [(19, 10), (23, 32765), (35, 32766)],
  [(20, 8), (21, 32767), (22, 32767), (24, 32766), (36, 32766)],
  [(21, 10), (23, 32767), (25, 32766), (37, 32766)],
  [(22, 10), (23, 32767), (26, 32766), (38, 32766)],
  [(23, 12), (27, 32766), (39, 32766)],
  [(24, 10), (25, 32767), (26, 32767), (28, 32767), (40, 32766)],
  [(25, 12), (27, 32767), (29, 32767), (41, 32766)],
  [(26, 12), (27, 32767), (30, 32767), (42, 32766)],
  [(27, 14), (31, 32767), (43, 32766)],
  [(28, 12), (29, 32767), (30, 32767), (44, 32766)],
  [(29, 14), (31, 32767), (45, 32766)],
  [(30, 14), (31, 32767), (46, 32766)],
  [(31, 16), (47, 32766)],
  [(32, 8), (33, 32767), (34, 32767), (36, 32765), (48, 32767)],
  [(33, 10), (35, 32767), (37, 32765), (49, 32767)],
  [(34, 10), (35, 32767), (38, 32765), (50, 32767)],
  [(35, 12), (39, 32765), (51, 32767)],
  [(36, 10), (37, 32767), (38, 32767), (40, 32766), (52, 32767)],
  [(37, 12), (39, 32767), (41, 32766), (53, 32767)],
  [(38, 12), (39, 32767), (42, 32766), (54, 32767)],
  [(39, 14), (43, 32766), (55, 32767)],
  [(40, 12), (41, 32767), (42, 32767), (44, 32767), (56, 32767)],
  [(41, 14), (43, 32767), (45, 32767), (57, 32767)],
  [(42, 14), (43, 32767), (46, 32767), (58, 32767)],
  [(43, 16), (47, 32767), (59, 32767)],
  [(44, 14), (45, 32767), (46, 32767), (60, 32767)],
  [(45, 16), (47, 32767), (61, 32767)],
  [(46, 16), (47, 32767), (62, 32767)],
  [(47, 18), (63, 32767)],
  [(48, 10), (49, 32767), (50, 32767), (52, 32765)],
  [(49, 12), (51, 32767), (53, 32765)],
  [(50, 12), (51, 32767), (54, 32765)],
  [(51, 14), (55, 32765)],
  [(52, 12), (53, 32767), (54, 32767), (56, 32766)],
  [(53, 14), (55, 32767), (57, 32766)],
  [(54, 14), (55, 32767), (58, 32766)],
  [(55, 16), (59, 32766)],
  [(56, 14), (57, 32767), (58, 32767), (60, 32767)],
  [(57, 16), (59, 32767), (61, 32767)],
  [(58, 16), (59, 32767), (62, 32767)],
  [(59, 18), (63, 32767)],
  [(60, 16), (61, 32767), (62, 32767)],
  [(61, 18), (63, 32767)],
  [(62, 18), (63, 32767)],
  [(63, 20)]]

private def sparseLeaf4 : List (SparseRow 48) := [
  [(0, 2), (1, 32767), (2, 32765)],
  [(1, 4), (3, 32765)],
  [(2, 4), (3, 32767), (4, 32766), (8, 32762)],
  [(3, 6), (5, 32766), (9, 32762)],
  [(4, 6), (5, 32767), (6, 32767), (10, 32765), (14, 32765)],
  [(5, 8), (7, 32767), (11, 32765), (15, 32765)],
  [(6, 8), (7, 32767), (12, 32765), (20, 32765)],
  [(7, 10), (13, 32765), (21, 32765)],
  [(8, 6), (9, 32767), (10, 32766), (14, 32766), (26, 32759)],
  [(9, 8), (11, 32766), (15, 32766), (27, 32759)],
  [(10, 8), (11, 32767), (12, 32767), (16, 32766), (28, 32765)],
  [(11, 10), (13, 32767), (17, 32766), (29, 32765)],
  [(12, 10), (13, 32767), (18, 32766), (30, 32765)],
  [(13, 12), (19, 32766), (31, 32765)],
  [(14, 8), (15, 32767), (16, 32766), (20, 32767), (28, 32765)],
  [(15, 10), (17, 32766), (21, 32767), (29, 32765)],
  [(16, 10), (17, 32767), (18, 32767), (22, 32767), (32, 32765)],
  [(17, 12), (19, 32767), (23, 32767), (33, 32765)],
  [(18, 12), (19, 32767), (24, 32767), (34, 32765)],
  [(19, 14), (25, 32767), (35, 32765)],
  [(20, 10), (21, 32767), (22, 32766), (30, 32765)],
  [(21, 12), (23, 32766), (31, 32765)],
  [(22, 12), (23, 32767), (24, 32767), (36, 32765)],
  [(23, 14), (25, 32767), (37, 32765)],
  [(24, 14), (25, 32767), (38, 32765)],
  [(25, 16), (39, 32765)],
  [(26, 8), (27, 32767), (28, 32766)],
  [(27, 10), (29, 32766)],
  [(28, 10), (29, 32767), (30, 32767), (32, 32764)],
  [(29, 12), (31, 32767), (33, 32764)],
  [(30, 12), (31, 32767), (34, 32766), (36, 32766)],
  [(31, 14), (35, 32766), (37, 32766)],
  [(32, 12), (33, 32767), (34, 32767), (36, 32767), (40, 32762)],
  [(33, 14), (35, 32767), (37, 32767), (41, 32762)],
  [(34, 14), (35, 32767), (38, 32767), (42, 32766)],
  [(35, 16), (39, 32767), (43, 32766)],
  [(36, 14), (37, 32767), (38, 32767), (42, 32766)],
  [(37, 16), (39, 32767), (43, 32766)],
  [(38, 16), (39, 32767), (44, 32766)],
  [(39, 18), (45, 32766)],
  [(40, 14), (41, 32767), (42, 32767)],
  [(41, 16), (43, 32767)],
  [(42, 16), (43, 32767), (44, 32766)],
  [(43, 18), (45, 32766)],
  [(44, 18), (45, 32767), (46, 32765)],
  [(45, 20), (47, 32765)],
  [(46, 20), (47, 32767)],
  [(47, 22)]]

private def sparseLeaf5 : List (SparseRow 40) := [
  [(0, 4), (1, 32767), (2, 32766), (12, 3)],
  [(1, 6), (3, 32766), (13, 3)],
  [(2, 6), (3, 32767), (4, 32767), (6, 32765), (14, 32765)],
  [(3, 8), (5, 32767), (7, 32765), (15, 32765)],
  [(4, 8), (5, 32767), (8, 32765), (16, 32765)],
  [(5, 10), (9, 32765), (17, 32765)],
  [(6, 8), (7, 32767), (8, 32767), (18, 32765), (24, 2)],
  [(7, 10), (9, 32767), (19, 32765), (25, 2)],
  [(8, 10), (9, 32767), (10, 32766), (20, 32765)],
  [(9, 12), (11, 32766), (21, 32765)],
  [(10, 12), (11, 32767), (22, 32765), (34, 1)],
  [(11, 14), (23, 32765), (35, 1)],
  [(6, 4), (12, 6), (13, 32767), (14, 32766)],
  [(7, 4), (13, 8), (15, 32766)],
  [(14, 8), (15, 32767), (16, 32767), (18, 32765)],
  [(15, 10), (17, 32767), (19, 32765)],
  [(16, 10), (17, 32767), (20, 32765), (26, 32766)],
  [(17, 12), (21, 32765), (27, 32766)],
  [(18, 10), (19, 32767), (20, 32767), (28, 2)],
  [(19, 12), (21, 32767), (29, 2)],
  [(20, 12), (21, 32767), (22, 32766), (30, 32766)],
  [(21, 14), (23, 32766), (31, 32766)],
  [(22, 14), (23, 32767), (32, 32766), (36, 1)],
  [(23, 16), (33, 32766), (37, 1)],
  [(10, 2), (24, 10), (25, 32767), (26, 32767), (28, 32765)],
  [(11, 2), (25, 12), (27, 32767), (29, 32765)],
  [(26, 12), (27, 32767), (30, 32765)],
  [(27, 14), (31, 32765)],
  [(22, 2), (28, 12), (29, 32767), (30, 32767)],
  [(23, 2), (29, 14), (31, 32767)],
  [(30, 14), (31, 32767), (32, 32766)],
  [(31, 16), (33, 32766)],
  [(32, 16), (33, 32767), (38, 1)],
  [(33, 18), (39, 1)],
  [(34, 14), (35, 32767), (36, 32765)],
  [(35, 16), (37, 32765)],
  [(36, 16), (37, 32767), (38, 32766)],
  [(37, 18), (39, 32766)],
  [(38, 18), (39, 32767)],
  [(39, 20)]]

private def sparseLeaf6 : List (SparseRow 96) := [
  [(1, 32765), (4, 32765)],
  [(1, 2), (2, 32766), (5, 32765)],
  [(2, 4), (3, 32767), (6, 32765)],
  [(3, 6), (7, 32765)],
  [(4, 2), (5, 32765), (8, 32766), (16, 32762)],
  [(5, 4), (6, 32766), (9, 32766), (17, 32762)],
  [(6, 6), (7, 32767), (10, 32766), (18, 32762)],
  [(7, 8), (11, 32766), (19, 32762)],
  [(8, 4), (9, 32765), (12, 32767), (20, 32765), (28, 32765)],
  [(9, 6), (10, 32766), (13, 32767), (21, 32765), (29, 32765)],
  [(10, 8), (11, 32767), (14, 32767), (22, 32765), (30, 32765)],
  [(11, 10), (15, 32767), (23, 32765), (31, 32765)],
  [(12, 6), (13, 32765), (24, 32765), (40, 32765)],
  [(13, 8), (14, 32766), (25, 32765), (41, 32765)],
  [(14, 10), (15, 32767), (26, 32765), (42, 32765)],
  [(15, 12), (27, 32765), (43, 32765)],
  [(16, 4), (17, 32765), (20, 32766), (28, 32766), (52, 32759)],
  [(17, 6), (18, 32766), (21, 32766), (29, 32766), (53, 32759)],
  [(18, 8), (19, 32767), (22, 32766), (30, 32766), (54, 32759)],
  [(19, 10), (23, 32766), (31, 32766), (55, 32759)],
  [(20, 6), (21, 32765), (24, 32767), (32, 32766), (56, 32765)],
  [(21, 8), (22, 32766), (25, 32767), (33, 32766), (57, 32765)],
  [(22, 10), (23, 32767), (26, 32767), (34, 32766), (58, 32765)],
  [(23, 12), (27, 32767), (35, 32766), (59, 32765)],
  [(24, 8), (25, 32765), (36, 32766), (60, 32765)],
  [(25, 10), (26, 32766), (37, 32766), (61, 32765)],
  [(26, 12), (27, 32767), (38, 32766), (62, 32765)],
  [(27, 14), (39, 32766), (63, 32765)],
  [(28, 6), (29, 32765), (32, 32766), (40, 32767), (56, 32765)],
  [(29, 8), (30, 32766), (33, 32766), (41, 32767), (57, 32765)],
  [(30, 10), (31, 32767), (34, 32766), (42, 32767), (58, 32765)],
  [(31, 12), (35, 32766), (43, 32767), (59, 32765)],
  [(32, 8), (33, 32765), (36, 32767), (44, 32767), (64, 32765)],
  [(33, 10), (34, 32766), (37, 32767), (45, 32767), (65, 32765)],
  [(34, 12), (35, 32767), (38, 32767), (46, 32767), (66, 32765)],
  [(35, 14), (39, 32767), (47, 32767), (67, 32765)],
  [(36, 10), (37, 32765), (48, 32767), (68, 32765)],
  [(37, 12), (38, 32766), (49, 32767), (69, 32765)],
  [(38, 14), (39, 32767), (50, 32767), (70, 32765)],
  [(39, 16), (51, 32767), (71, 32765)],
  [(40, 8), (41, 32765), (44, 32766), (60, 32765)],
  [(41, 10), (42, 32766), (45, 32766), (61, 32765)],
  [(42, 12), (43, 32767), (46, 32766), (62, 32765)],
  [(43, 14), (47, 32766), (63, 32765)],
  [(44, 10), (45, 32765), (48, 32767), (72, 32765)],
  [(45, 12), (46, 32766), (49, 32767), (73, 32765)],
  [(46, 14), (47, 32767), (50, 32767), (74, 32765)],
  [(47, 16), (51, 32767), (75, 32765)],
  [(48, 12), (49, 32765), (76, 32765)],
  [(49, 14), (50, 32766), (77, 32765)],
  [(50, 16), (51, 32767), (78, 32765)],
  [(51, 18), (79, 32765)],
  [(52, 6), (53, 32765), (56, 32766)],
  [(53, 8), (54, 32766), (57, 32766)],
  [(54, 10), (55, 32767), (58, 32766)],
  [(55, 12), (59, 32766)],
  [(56, 8), (57, 32765), (60, 32767), (64, 32764)],
  [(57, 10), (58, 32766), (61, 32767), (65, 32764)],
  [(58, 12), (59, 32767), (62, 32767), (66, 32764)],
  [(59, 14), (63, 32767), (67, 32764)],
  [(60, 10), (61, 32765), (68, 32766), (72, 32766)],
  [(61, 12), (62, 32766), (69, 32766), (73, 32766)],
  [(62, 14), (63, 32767), (70, 32766), (74, 32766)],
  [(63, 16), (71, 32766), (75, 32766)],
  [(64, 10), (65, 32765), (68, 32767), (72, 32767), (80, 32762)],
  [(65, 12), (66, 32766), (69, 32767), (73, 32767), (81, 32762)],
  [(66, 14), (67, 32767), (70, 32767), (74, 32767), (82, 32762)],
  [(67, 16), (71, 32767), (75, 32767), (83, 32762)],
  [(68, 12), (69, 32765), (76, 32767), (84, 32766)],
  [(69, 14), (70, 32766), (77, 32767), (85, 32766)],
  [(70, 16), (71, 32767), (78, 32767), (86, 32766)],
  [(71, 18), (79, 32767), (87, 32766)],
  [(72, 12), (73, 32765), (76, 32767), (84, 32766)],
  [(73, 14), (74, 32766), (77, 32767), (85, 32766)],
  [(74, 16), (75, 32767), (78, 32767), (86, 32766)],
  [(75, 18), (79, 32767), (87, 32766)],
  [(76, 14), (77, 32765), (88, 32766)],
  [(77, 16), (78, 32766), (89, 32766)],
  [(78, 18), (79, 32767), (90, 32766)],
  [(79, 20), (91, 32766)],
  [(80, 12), (81, 32765), (84, 32767)],
  [(81, 14), (82, 32766), (85, 32767)],
  [(82, 16), (83, 32767), (86, 32767)],
  [(83, 18), (87, 32767)],
  [(84, 14), (85, 32765), (88, 32766)],
  [(85, 16), (86, 32766), (89, 32766)],
  [(86, 18), (87, 32767), (90, 32766)],
  [(87, 20), (91, 32766)],
  [(88, 16), (89, 32765), (92, 32765)],
  [(89, 18), (90, 32766), (93, 32765)],
  [(90, 20), (91, 32767), (94, 32765)],
  [(91, 22), (95, 32765)],
  [(92, 18), (93, 32765)],
  [(93, 20), (94, 32766)],
  [(94, 22), (95, 32767)],
  [(95, 24)]]

private def sparseLeaf7 : List (SparseRow 80) := [
  [(0, 2), (1, 32765), (4, 32766), (24, 3)],
  [(1, 4), (2, 32766), (5, 32766), (25, 3)],
  [(2, 6), (3, 32767), (6, 32766), (26, 3)],
  [(3, 8), (7, 32766), (27, 3)],
  [(4, 4), (5, 32765), (8, 32767), (12, 32765), (28, 32765)],
  [(5, 6), (6, 32766), (9, 32767), (13, 32765), (29, 32765)],
  [(6, 8), (7, 32767), (10, 32767), (14, 32765), (30, 32765)],
  [(7, 10), (11, 32767), (15, 32765), (31, 32765)],
  [(8, 6), (9, 32765), (16, 32765), (32, 32765)],
  [(9, 8), (10, 32766), (17, 32765), (33, 32765)],
  [(10, 10), (11, 32767), (18, 32765), (34, 32765)],
  [(11, 12), (19, 32765), (35, 32765)],
  [(12, 6), (13, 32765), (16, 32767), (36, 32765), (48, 2)],
  [(13, 8), (14, 32766), (17, 32767), (37, 32765), (49, 2)],
  [(14, 10), (15, 32767), (18, 32767), (38, 32765), (50, 2)],
  [(15, 12), (19, 32767), (39, 32765), (51, 2)],
  [(16, 8), (17, 32765), (20, 32766), (40, 32765)],
  [(17, 10), (18, 32766), (21, 32766), (41, 32765)],
  [(18, 12), (19, 32767), (22, 32766), (42, 32765)],
  [(19, 14), (23, 32766), (43, 32765)],
  [(20, 10), (21, 32765), (44, 32765), (68, 1)],
  [(21, 12), (22, 32766), (45, 32765), (69, 1)],
  [(22, 14), (23, 32767), (46, 32765), (70, 1)],
  [(23, 16), (47, 32765), (71, 1)],
  [(12, 4), (24, 4), (25, 32765), (28, 32766)],
  [(13, 4), (25, 6), (26, 32766), (29, 32766)],
  [(14, 4), (26, 8), (27, 32767), (30, 32766)],
  [(15, 4), (27, 10), (31, 32766)],
  [(28, 6), (29, 32765), (32, 32767), (36, 32765)],
  [(29, 8), (30, 32766), (33, 32767), (37, 32765)],
  [(30, 10), (31, 32767), (34, 32767), (38, 32765)],
  [(31, 12), (35, 32767), (39, 32765)],
  [(32, 8), (33, 32765), (40, 32765), (52, 32766)],
  [(33, 10), (34, 32766), (41, 32765), (53, 32766)],
  [(34, 12), (35, 32767), (42, 32765), (54, 32766)],
  [(35, 14), (43, 32765), (55, 32766)],
  [(36, 8), (37, 32765), (40, 32767), (56, 2)],
  [(37, 10), (38, 32766), (41, 32767), (57, 2)],
  [(38, 12), (39, 32767), (42, 32767), (58, 2)],
  [(39, 14), (43, 32767), (59, 2)],
  [(40, 10), (41, 32765), (44, 32766), (60, 32766)],
  [(41, 12), (42, 32766), (45, 32766), (61, 32766)],
  [(42, 14), (43, 32767), (46, 32766), (62, 32766)],
  [(43, 16), (47, 32766), (63, 32766)],
  [(44, 12), (45, 32765), (64, 32766), (72, 1)],
  [(45, 14), (46, 32766), (65, 32766), (73, 1)],
  [(46, 16), (47, 32767), (66, 32766), (74, 1)],
  [(47, 18), (67, 32766), (75, 1)],
  [(20, 2), (48, 8), (49, 32765), (52, 32767), (56, 32765)],
  [(21, 2), (49, 10), (50, 32766), (53, 32767), (57, 32765)],
  [(22, 2), (50, 12), (51, 32767), (54, 32767), (58, 32765)],
  [(23, 2), (51, 14), (55, 32767), (59, 32765)],
  [(52, 10), (53, 32765), (60, 32765)],
  [(53, 12), (54, 32766), (61, 32765)],
  [(54, 14), (55, 32767), (62, 32765)],
  [(55, 16), (63, 32765)],
  [(44, 2), (56, 10), (57, 32765), (60, 32767)],
  [(45, 2), (57, 12), (58, 32766), (61, 32767)],
  [(46, 2), (58, 14), (59, 32767), (62, 32767)],
  [(47, 2), (59, 16), (63, 32767)],
  [(60, 12), (61, 32765), (64, 32766)],
  [(61, 14), (62, 32766), (65, 32766)],
  [(62, 16), (63, 32767), (66, 32766)],
  [(63, 18), (67, 32766)],
  [(64, 14), (65, 32765), (76, 1)],
  [(65, 16), (66, 32766), (77, 1)],
  [(66, 18), (67, 32767), (78, 1)],
  [(67, 20), (79, 1)],
  [(68, 12), (69, 32765), (72, 32765)],
  [(69, 14), (70, 32766), (73, 32765)],
  [(70, 16), (71, 32767), (74, 32765)],
  [(71, 18), (75, 32765)],
  [(72, 14), (73, 32765), (76, 32766)],
  [(73, 16), (74, 32766), (77, 32766)],
  [(74, 18), (75, 32767), (78, 32766)],
  [(75, 20), (79, 32766)],
  [(76, 16), (77, 32765)],
  [(77, 18), (78, 32766)],
  [(78, 20), (79, 32767)],
  [(79, 22)]]


private theorem checkedPolynomial {n : ℕ} (A : FlatData n) (a out : List ℕ)
    (s : List (SparseRow n))
    (ha : matchesEntries A a = true) (ag : maskedRows n a = true)
    (al : a.length = n) (sl : s.length = n) (bl : (shiftedRows n a).length = n)
    (bg : maskedRows n (shiftedRows n a) = true)
    (hA : (sparseProductRows s (identityRows n) == a) = true)
    (h : (sparseProductRows s (shiftedRows n a) == out) = true) :
    quad A.matrix = packedMatrix out := by
  change A.matrix * shift 2 A.matrix = _
  rw [matchesEntries_eq _ _ ha, ← packed_shiftedRows al ag]
  exact sparseProduct sl bl bg hA h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf0 : DiagonalProfile (quad (shift 10 (flatKsum T T))) (pivotCounts steps0) := by
  have hp : quad (shift 10 (flatKsum T T)) = packedMatrix input0 :=
    checkedPolynomial ((flatT.tensorSum flatT).addScalar 10) blockRows0 input0 sparseLeaf0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf1 : DiagonalProfile (quad (shift 8 (flatKsum W T))) (pivotCounts steps1) := by
  have hp : quad (shift 8 (flatKsum W T)) = packedMatrix input1 :=
    checkedPolynomial ((flatW.tensorSum flatT).addScalar 8) blockRows1 input1 sparseLeaf1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf2 : DiagonalProfile (quad (shift 6 (flatKsum W W))) (pivotCounts steps2) := by
  have hp : quad (shift 6 (flatKsum W W)) = packedMatrix input2 :=
    checkedPolynomial ((flatW.tensorSum flatW).addScalar 6) blockRows2 input2 sparseLeaf2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf3 : DiagonalProfile (quad (shift 4 (flatKsum (flatKsum W W) (flatKsum T T)))) (pivotCounts steps3) := by
  have hp : quad (shift 4 (flatKsum (flatKsum W W) (flatKsum T T))) = packedMatrix input3 :=
    checkedPolynomial (((flatW.tensorSum flatW).tensorSum (flatT.tensorSum flatT)).addScalar 4) blockRows3 input3 sparseLeaf3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock3 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf4 : DiagonalProfile (quad (shift 2 (flatKsum B24 T))) (pivotCounts steps4) := by
  have hp : quad (shift 2 (flatKsum B24 T)) = packedMatrix input4 :=
    checkedPolynomial ((dataB24.tensorSum flatT).addScalar 2) blockRows4 input4 sparseLeaf4
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock4 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf5 : DiagonalProfile (quad (shift 2 (flatKsum B20 T))) (pivotCounts steps5) := by
  have hp : quad (shift 2 (flatKsum B20 T)) = packedMatrix input5 :=
    checkedPolynomial ((dataB20.tensorSum flatT).addScalar 2) blockRows5 input5 sparseLeaf5
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock5 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf6 : DiagonalProfile (quad (flatKsum B24 W)) (pivotCounts steps6) := by
  have hp : quad (flatKsum B24 W) = packedMatrix input6 :=
    checkedPolynomial (dataB24.tensorSum flatW) blockRows6 input6 sparseLeaf6
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock6 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leaf7 : DiagonalProfile (quad (flatKsum B20 W)) (pivotCounts steps7) := by
  have hp : quad (flatKsum B20 W) = packedMatrix input7 :=
    checkedPolynomial (dataB20.tensorSum flatW) blockRows7 input7 sparseLeaf7
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact certifiedProfile (by decide +kernel) (by decide +kernel)
    verifyBlock7 (by decide +kernel)


private def twoCopies (f g : ℕ → ℕ) (k : ℕ) := f k + (g k + g k)

-- A triple split has one cyclic-projector block and two copies of its complement.
private theorem splitProfileLeft {ι κ ν ξ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
    {X : Matrix ι ι WZ} {U : Matrix κ κ WZ} {V : Matrix ν ν WZ}
    {A : Matrix ξ ξ WZ} {a c : ℕ} {f g : ℕ → ℕ}
    (s : Sim X (blocks U (blocks (shift a V) (shift a V))))
    (h : DiagonalProfile (quad (shift c (ksum U A))) f)
    (j : DiagonalProfile (quad (shift (c+a) (ksum V A))) g) :
    DiagonalProfile (quad (shift c (ksum X A))) (twoCopies f g) := by
  apply DiagonalProfile.ofSim ((s.tensorSum (Sim.refl A)).addScalar c).quadratic
  apply DiagonalProfile.ofSim ((ksum_blocks_left U (blocks (shift a V) (shift a V)) A).addScalar c).quadratic
  rw [shift_blocks, quad_blocks]
  refine h.directSum ?_
  apply DiagonalProfile.ofSim ((ksum_blocks_left (shift a V) (shift a V) A).addScalar c).quadratic
  rw [shift_blocks, quad_blocks, ksum_shift_left, shift_add]
  exact j.directSum j

private theorem splitW_shift0 :
    Sim (triple W) (blocks B24 (blocks (shift 0 B20) (shift 0 B20))) := by
  simpa [shift] using splitW

private theorem shift_zero {ι : Type*} [DecidableEq ι] (A : Matrix ι ι WZ) :
    shift 0 A = A := by simp [shift]

private theorem exchangeFirst {ι κ ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (A : Matrix ι ι WZ) (B : Matrix κ κ WZ) (C : Matrix ν ν WZ) :
    Sim (ksum A (ksum B C)) (ksum B (ksum A C)) :=
  (ksum_assoc_symm A B C).trans
    (((ksum_swap A B).tensorSum (Sim.refl C)).trans (ksum_assoc_sim B A C))

private theorem groupFirstThree {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι WZ) (B : Matrix κ κ WZ) :
    Sim (ksum A (ksum A (ksum A B))) (ksum (triple A) B) :=
  (ksum_assoc_symm A A (ksum A B)).trans (ksum_assoc_symm (ksum A A) A B)

private theorem flatLeaf {m n c : ℕ}
    {A : Matrix (Fin m) (Fin m) WZ} {B : Matrix (Fin n) (Fin n) WZ} {f : ℕ → ℕ}
    (h : DiagonalProfile (quad (shift c (flatKsum A B))) f) :
    DiagonalProfile (quad (shift c (ksum A B))) f :=
  DiagonalProfile.ofSim ((flatKsum_sim A B).addScalar c).quadratic h

private def countsNoW := twoCopies (pivotCounts steps1) (pivotCounts steps0)
private def countsOneW := twoCopies (pivotCounts steps2) (pivotCounts steps1)
private def countsTwoW := pivotCounts steps3
private def countsThreeW := twoCopies (pivotCounts steps4) (pivotCounts steps5)
private def countsFourW := twoCopies (pivotCounts steps6) (pivotCounts steps7)

private theorem profileNoW : DiagonalProfile (quad (shift 8 (ksum T (ksum T (ksum T T))))) countsNoW :=
  DiagonalProfile.ofSim ((groupFirstThree T T).addScalar 8).quadratic
    (splitProfileLeft splitT (flatLeaf leaf1) (flatLeaf leaf0))

private theorem profileOneW : DiagonalProfile (quad (shift 6 (ksum W (ksum T (ksum T T))))) countsOneW := by
  apply DiagonalProfile.ofSim
    (((Sim.refl W).tensorSum (ksum_assoc_symm T T T)).trans
      (ksum_swap W (triple T)) |>.addScalar 6).quadratic
  apply splitProfileLeft splitT (flatLeaf leaf2)
  exact DiagonalProfile.ofSim ((ksum_swap T W).addScalar 8).quadratic (flatLeaf leaf1)

private theorem profileTwoW : DiagonalProfile (quad (shift 4 (ksum W (ksum W (ksum T T))))) countsTwoW := by
  apply DiagonalProfile.ofSim ((ksum_assoc_symm W W (ksum T T)).addScalar 4).quadratic
  apply DiagonalProfile.ofSim
    (((flatKsum_sim W W).tensorSum (flatKsum_sim T T)).addScalar 4).quadratic
  exact flatLeaf leaf3

private theorem profileThreeW : DiagonalProfile (quad (shift 2 (ksum W (ksum W (ksum W T))))) countsThreeW :=
  DiagonalProfile.ofSim ((groupFirstThree W T).addScalar 2).quadratic
    (splitProfileLeft splitW_shift0 (flatLeaf leaf4) (flatLeaf leaf5))

private theorem profileFourW : DiagonalProfile (quad (shift 0 (ksum W (ksum W (ksum W W))))) countsFourW := by
  apply DiagonalProfile.ofSim ((groupFirstThree W W).addScalar 0).quadratic
  apply splitProfileLeft splitW_shift0
  · exact flatLeaf (c := 0) (by simpa only [shift_zero] using leaf6)
  · exact flatLeaf (c := 0) (by simpa only [shift_zero] using leaf7)


-- Split one triple at a time, moving its summands into W-before-T order.

private def countsWith1Triples0W := twoCopies countsOneW countsNoW

private theorem profileWith1Triples0W :
    DiagonalProfile (quad (shift 6 (ksum T3 (ksum T (ksum T T))))) countsWith1Triples0W := by
  apply splitProfileLeft splitFlatT
  · exact profileOneW
  · exact profileNoW

private def countsWith1Triples1W := twoCopies countsTwoW countsOneW

private theorem profileWith1Triples1W :
    DiagonalProfile (quad (shift 4 (ksum T3 (ksum W (ksum T T))))) countsWith1Triples1W := by
  apply splitProfileLeft splitFlatT
  · exact profileTwoW
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T W (ksum T T))).addScalar 6).quadratic
      profileOneW

private def countsWith1Triples2W := twoCopies countsThreeW countsTwoW

private theorem profileWith1Triples2W :
    DiagonalProfile (quad (shift 2 (ksum T3 (ksum W (ksum W T))))) countsWith1Triples2W := by
  apply splitProfileLeft splitFlatT
  · exact profileThreeW
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T W (ksum W T)) |>.trans ((Sim.refl W).tensorSum (exchangeFirst T W T))).addScalar 4).quadratic
      profileTwoW

private def countsWith1Triples3W := twoCopies countsFourW countsThreeW

private theorem profileWith1Triples3W :
    DiagonalProfile (quad (shift 0 (ksum T3 (ksum W (ksum W W))))) countsWith1Triples3W := by
  apply splitProfileLeft splitFlatT
  · exact profileFourW
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T W (ksum W W)) |>.trans ((Sim.refl W).tensorSum (exchangeFirst T W W)) |>.trans ((Sim.refl W).tensorSum ((Sim.refl W).tensorSum (ksum_swap T W)))).addScalar 2).quadratic
      profileThreeW

private def countsWith2Triples0W := twoCopies countsWith1Triples1W countsWith1Triples0W

private theorem profileWith2Triples0W :
    DiagonalProfile (quad (shift 4 (ksum T3 (ksum T3 (ksum T T))))) countsWith2Triples0W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum T T))).addScalar 4).quadratic
      profileWith1Triples1W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum T T))).addScalar 6).quadratic
      profileWith1Triples0W

private def countsWith2Triples1W := twoCopies countsWith1Triples2W countsWith1Triples1W

private theorem profileWith2Triples1W :
    DiagonalProfile (quad (shift 2 (ksum T3 (ksum T3 (ksum W T))))) countsWith2Triples1W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum W T))).addScalar 2).quadratic
      profileWith1Triples2W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum W T)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst T W T))).addScalar 4).quadratic
      profileWith1Triples1W

private def countsWith2Triples2W := twoCopies countsWith1Triples3W countsWith1Triples2W

private theorem profileWith2Triples2W :
    DiagonalProfile (quad (shift 0 (ksum T3 (ksum T3 (ksum W W))))) countsWith2Triples2W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum W W))).addScalar 0).quadratic
      profileWith1Triples3W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum W W)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst T W W)) |>.trans ((Sim.refl T3).tensorSum ((Sim.refl W).tensorSum (ksum_swap T W)))).addScalar 2).quadratic
      profileWith1Triples2W

private def countsWith3Triples0W := twoCopies countsWith2Triples1W countsWith2Triples0W

private theorem profileWith3Triples0W :
    DiagonalProfile (quad (shift 2 (ksum T3 (ksum T3 (ksum T3 T))))) countsWith3Triples0W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum T3 T)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst W T3 T))).addScalar 2).quadratic
      profileWith2Triples1W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum T3 T)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst T T3 T))).addScalar 4).quadratic
      profileWith2Triples0W

private def countsWith3Triples1W := twoCopies countsWith2Triples2W countsWith2Triples1W

private theorem profileWith3Triples1W :
    DiagonalProfile (quad (shift 0 (ksum T3 (ksum T3 (ksum T3 W))))) countsWith3Triples1W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum T3 W)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst W T3 W))).addScalar 0).quadratic
      profileWith2Triples2W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum T3 W)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst T T3 W)) |>.trans ((Sim.refl T3).tensorSum ((Sim.refl T3).tensorSum (ksum_swap T W)))).addScalar 2).quadratic
      profileWith2Triples1W

private def countsWith4Triples0W := twoCopies countsWith3Triples1W countsWith3Triples0W

set_option maxRecDepth 2000 in
set_option synthInstance.maxSize 400 in
private theorem profileWith4Triples0W :
    DiagonalProfile (quad (shift 0 (ksum T3 (ksum T3 (ksum T3 T3))))) countsWith4Triples0W := by
  apply splitProfileLeft splitFlatT
  · exact DiagonalProfile.ofSim
      (((exchangeFirst W T3 (ksum T3 T3)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst W T3 T3)) |>.trans ((Sim.refl T3).tensorSum ((Sim.refl T3).tensorSum (ksum_swap W T3)))).addScalar 0).quadratic
      profileWith3Triples1W
  · exact DiagonalProfile.ofSim
      (((exchangeFirst T T3 (ksum T3 T3)) |>.trans ((Sim.refl T3).tensorSum (exchangeFirst T T3 T3)) |>.trans ((Sim.refl T3).tensorSum ((Sim.refl T3).tensorSum (ksum_swap T T3)))).addScalar 2).quadratic
      profileWith3Triples0W

private abbrev castW : ℤ →+* WZ := Int.castRingHom WZ

private theorem tri_mod_one : Sim (castW.mapMatrix (tri 1)) T := by
  let _ : Unique (Vertex 0) := ⟨⟨∅⟩, fun s => eq_empty_of_isEmpty s⟩
  let e := (vertexSplit 0).trans (addBit.trans (Equiv.prodUnique (Fin 2) (Vertex 0)))
  apply Sim.ofReindex e
  change castW.mapMatrix
    (reindex (Equiv.prodUnique (Fin 2) (Vertex 0)) (Equiv.prodUnique (Fin 2) (Vertex 0))
      (reindex ((vertexSplit 0).trans addBit) ((vertexSplit 0).trans addBit) (tri 1))) = T
  rw [tri_ksum, tri_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem tri_mod_add (n m : ℕ) :
    Sim (castW.mapMatrix (tri (n+m))) (ksum (castW.mapMatrix (tri n)) (castW.mapMatrix (tri m))) := by
  obtain ⟨e, he⟩ := tri_add n m
  apply Sim.ofReindex e
  change castW.mapMatrix (reindex e e (tri (n+m))) = _
  rw [he, map_ksum]

private theorem tri_mod_three : Sim (castW.mapMatrix (tri 3)) T3 := by
  exact ((tri_mod_add 2 1).trans
    (((tri_mod_add 1 1).trans (tri_mod_one.tensorSum tri_mod_one)).tensorSum tri_mod_one)).trans
    (flatTriple_sim T)

private theorem tri_mod_twelve :
    Sim (castW.mapMatrix (tri 12)) (ksum T3 (ksum T3 (ksum T3 T3))) :=
  (tri_mod_add 3 9).trans (tri_mod_three.tensorSum
    ((tri_mod_add 3 6).trans (tri_mod_three.tensorSum
      ((tri_mod_add 3 3).trans (tri_mod_three.tensorSum tri_mod_three)))))

private theorem map_compressedW (n : ℕ) :
    castW.mapMatrix (compressed n) = blocks 1 (quad (castW.mapMatrix (laplacian n))) := by
  change castW.mapMatrix (blocks 1 (quad (laplacian n))) = _
  rw [← map_quad]
  ext (i|i) (j|j) <;> simp [blocks, Matrix.one_apply]

private def totalCounts (k : ℕ) := (if k = 0 then 4096 else 0) + countsWith4Triples0W k

private theorem totalCounts_formula (k : ℕ) :
    totalCounts k = (if k = 0 then 4096 else 0) +
      (32 * pivotCounts steps0 k + 80 * pivotCounts steps1 k + 32 * pivotCounts steps2 k +
        24 * pivotCounts steps3 k + 8 * pivotCounts steps4 k + 16 * pivotCounts steps5 k +
        pivotCounts steps6 k + 2 * pivotCounts steps7 k) := by
  unfold totalCounts countsWith4Triples0W countsWith3Triples0W countsWith3Triples1W
    countsWith2Triples0W countsWith2Triples1W countsWith2Triples2W
    countsWith1Triples0W countsWith1Triples1W countsWith1Triples2W countsWith1Triples3W
    countsNoW countsOneW countsTwoW countsThreeW countsFourW twoCopies
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem totalCounts_checked (k : Fin 16) :
    totalCounts k = if k.val = 15 then 1 else twoMultiplicities13.getD k.val 0 := by
  rw [totalCounts_formula]
  exact (show ∀ j : Fin 16,
    (if j.val = 0 then 4096 else 0) +
      (32 * pivotCounts steps0 j + 80 * pivotCounts steps1 j + 32 * pivotCounts steps2 j +
        24 * pivotCounts steps3 j + 8 * pivotCounts steps4 j + 16 * pivotCounts steps5 j +
        pivotCounts steps6 j + 2 * pivotCounts steps7 j) =
      if j.val = 15 then 1 else twoMultiplicities13.getD j.val 0 by decide +kernel) k

set_option maxRecDepth 2000 in
set_option synthInstance.maxSize 400 in
private theorem modularProfile : DiagonalProfile (castW.mapMatrix (laplacian 13)) totalCounts := by
  obtain ⟨⟨e, he⟩, U, V, hu, hv, hh⟩ := partOne 12
  have hsplit : reindex e e (laplacian 13) = splitLaplacian 12 := by
    ext i j
    simpa only [reindex_apply, submatrix_apply, Equiv.apply_symm_apply] using he (e.symm i) (e.symm j)
  have h := matEq_map castW (show MatEq (splitLaplacian 12) (compressed 12) from ⟨U,V,hu,hv,hh⟩)
  rw [← hsplit, map_compressedW] at h
  apply DiagonalProfile.ofReindex e
  apply DiagonalProfile.ofMatEq h
  have hs : MatSim (laplacian 12) (tri 12) := tri_similar 12
  have hq := DiagonalProfile.ofMatEq (hs.map castW).quadratic.matEq
    (DiagonalProfile.ofSim tri_mod_twelve.quadratic
      (by simpa only [shift_zero] using profileWith4Triples0W))
  have hi := (identityProfile (ι := Vertex 12)).directSum hq
  have hcard : Fintype.card (Vertex 12) = 4096 := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using (show 2^12 = 4096 by decide)
  unfold totalCounts
  simpa only [hcard] using hi

private theorem profile_powers {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ) :
    profile (fun i => 2 ^ d i) 2 k = exponentCount d k := by
  rw [exponentCount_filter, profile]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  omega

private theorem above_powers {ι : Type*} [Fintype ι] (d : ι → ℕ) (h : ∀ i, d i ≤ 15) :
    above (fun i => 2 ^ d i) 2 15 = exponentCount d 15 := by
  rw [exponentCount_filter, above]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  exact ⟨fun hi => le_antisymm (h i) hi, fun hi => hi.ge⟩

theorem partFour :
    ∃ d : Fin (2 ^ 13) → ℤ, SmithDiagonal (laplacian 13) d ∧
      (Finset.univ.filter fun i => d i = 0).card = 1 ∧
      (∀ k : ℕ, S_mo_444177.multiplicity d 2 k = twoMultiplicities13.getD k 0) ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → S_mo_444177.multiplicity d p k = oddMultiplicity 13 p k := by
  obtain ⟨d, hd, hz, hodd⟩ := partThree 13
  obtain ⟨exponents, hcap, hc, hm⟩ := modularProfile
  refine ⟨d, hd, hz, ?_, hodd⟩
  apply twoProfile_of_diagonal hd (fun i => 2 ^ exponents i)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm
  · rw [above_powers exponents hcap, hc]
    exact totalCounts_checked (15 : Fin 16)
  · intro k hk
    rw [profile_powers, hc]
    simpa only [Fin.val_mk, if_neg (Nat.ne_of_lt hk)] using totalCounts_checked ⟨k, by omega⟩

end OMA.P_mo_444177

theorem OMA.solution : type_of% @OMA.S_mo_444177.main :=
  ⟨OMA.P_mo_444177.partOne, OMA.P_mo_444177.partTwo,
    OMA.P_mo_444177.partThree, OMA.P_mo_444177.partFour⟩
