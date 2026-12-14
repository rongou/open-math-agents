import OMAStatements.S_mo_115639

/-
Crux. For all natural numbers a b c r, every ordered tuple t of r
projective tensors and every projective tensor p, assume (t,p) belongs
to the closed r-secant incidence of the triple Segre in dimensions
a,b,c. For every i : Fin r, every k : Fin (c+1), and every list d of
r+1 row coordinates from Fin (a+1) × Fin (b+1), every (r+1)-minor
using those rows and any r+1 columns of the flattening obtained by
adjoining the k-th slice of t i to the flattening of p is zero.
Consequently, if c+1 = r and the slices of p are independent, every
slice of every t i is in their span, even on the boundary of incidence.
-/

namespace OMA.SecantProof

open OMA.S_mo_115639 Matrix Set Topology
open scoped BigOperators

private abbrev Rep (I : Type) := {v : I → ℂ // v ≠ 0}

private def flattenReps {J I : Type} (v : J → Rep I) : J × I → ℂ :=
  fun ji => (v ji.1).val ji.2

private noncomputable def liftProduct {J I : Type} (v : J → Rep I) :
    J → Projective I :=
  fun j => Projectivization.mk ℂ (v j).val (v j).property

private theorem rep_eq_smul {I : Type} (v : I → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧
      (Projectivization.mk ℂ v hv).rep = a • v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv))
  exact ⟨(a : ℂ), a.ne_zero, ha.symm⟩

private theorem affineOpen {I : Type} (f : MvPolynomial I ℂ) :
    IsOpen[affineZariski I] {v | MvPolynomial.eval v f ≠ 0} :=
  TopologicalSpace.GenerateOpen.basic _ ⟨f, rfl⟩

private theorem affineClosed {I : Type} (f : MvPolynomial I ℂ) :
    IsClosed[affineZariski I] {v | MvPolynomial.eval v f = 0} := by
  letI := affineZariski I
  exact ⟨by simpa only [compl_setOf, not_not] using affineOpen f⟩

private theorem productClosed {J I : Type} (S : Set (J → Projective I))
    (f : MvPolynomial (J × I) ℂ)
    (hf : ∀ v : J → Rep I,
      liftProduct v ∈ S ↔ MvPolynomial.eval (flattenReps v) f = 0) :
    IsClosed[projectiveProductZariski J I] S := by
  letI := affineZariski (J × I)
  apply isClosed_coinduced.mpr
  apply isClosed_induced_iff.mpr
  exact ⟨_, affineClosed f, Set.ext hf |>.symm⟩

private def incEncode {I : Type} {r : ℕ} (z : IncidencePoint I r)
    (j : Option (Fin r)) : Projective I :=
  j.elim z.2 z.1

private def incDecode {I : Type} {r : ℕ}
    (s : Option (Fin r) → Projective I) : IncidencePoint I r :=
  (fun j => s (some j), s none)

private theorem decode_encode {I : Type} {r : ℕ} (z : IncidencePoint I r) :
    incDecode (incEncode z) = z := by
  cases z
  rfl

private theorem incidenceClosed {I : Type} {r : ℕ} (S : Set (IncidencePoint I r))
    (f : MvPolynomial (Option (Fin r) × I) ℂ)
    (hf : ∀ v : Option (Fin r) → Rep I,
      incDecode (liftProduct v) ∈ S ↔ MvPolynomial.eval (flattenReps v) f = 0) :
    IsClosed[incidenceZariski I r] S := by
  letI := projectiveProductZariski (Option (Fin r)) I
  apply isClosed_induced_iff.mpr
  refine ⟨incDecode ⁻¹' S, productClosed _ f hf, ?_⟩
  ext z
  exact iff_of_eq (congrArg (fun y => y ∈ S) (decode_encode z))

private theorem detCertificate {I J n : Type}
    [Fintype n] [DecidableEq n]
    (coord : n → n → J) (q : I → Projective J)
    (v : I → Rep J) (h : ∀ j, liftProduct v j = q j)
    (which : n → I) :
    (Matrix.of fun u w => (q (which w)).rep (coord u w)).det = 0 ↔
      (Matrix.of fun u w => (v (which w)).val (coord u w)).det = 0 := by
  choose a ha hn using fun j => rep_eq_smul (v j).val (v j).property
  have he :
      (Matrix.of fun u w => (q (which w)).rep (coord u w)) =
        (Matrix.of fun u w => (v (which w)).val (coord u w)) *
          Matrix.diagonal (fun w => a (which w)) := by
    ext u w
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    rw [← h, liftProduct, hn]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, mul_eq_zero]
  exact or_iff_left (Finset.prod_ne_zero_iff.mpr fun w _ => ha (which w))

private theorem incidenceDetClosed {I : Type} {r : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (which : n → Option (Fin r))
    (coord : n → n → I) :
    IsClosed[incidenceZariski I r]
      {z | (Matrix.of fun u w => (incEncode z (which w)).rep (coord u w)).det = 0} := by
  apply incidenceClosed _ (Matrix.of fun u w => MvPolynomial.X (which w, coord u w)).det
  intro v
  have he : ∀ j, liftProduct v j = incEncode (incDecode (liftProduct v)) j := by
    intro j
    cases j <;> rfl
  rw [RingHom.map_det]
  change (Matrix.of fun u w =>
      (incEncode (incDecode (liftProduct v)) (which w)).rep (coord u w)).det = 0 ↔ _
  rw [detCertificate coord _ v he]
  have hm : (MvPolynomial.eval (flattenReps v)).mapMatrix
      (Matrix.of fun u w => MvPolynomial.X (which w, coord u w)) =
      (Matrix.of fun u w => (v (which w)).val (coord u w)) := by
    ext u w
    simp [flattenReps]
  rw [hm]

private def rawIncidence {I : Type} (X : Set (Projective I)) (r : ℕ) :
    Set (IncidencePoint I r) :=
  {z | (∀ i, z.1 i ∈ X) ∧ z.2.submodule ≤ ⨆ i, (z.1 i).submodule}

private theorem projectiveSubmodule {I : Type} (q : Projective I) :
    q.submodule = ℂ ∙ q.rep := by
  conv_lhs => rw [← q.mk_rep]
  exact Projectivization.submodule_mk _ _

private theorem raw_sum {I : Type} {X : Set (Projective I)} {r : ℕ}
    {z : IncidencePoint I r} (hz : z ∈ rawIncidence X r) :
    ∃ d : Fin r → ℂ, ∀ j, z.2.rep j = ∑ i, d i * (z.1 i).rep j := by
  have h := hz.2
  simp only [projectiveSubmodule, Submodule.iSup_span, Submodule.span_singleton_le_iff_mem,
    Set.iUnion_singleton_eq_range] at h
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨d, fun j => by simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hd j).symm⟩

private theorem det_of_rectangular {r : ℕ} {s : Type} [Fintype s] [DecidableEq s]
    (hs : r < Fintype.card s)
    (A : Matrix s (Fin r) ℂ) (B : Matrix (Fin r) s ℂ) :
    (A * B).det = 0 := by
  by_contra h
  have h₁ := Matrix.rank_of_det_ne_zero h
  have h₂ := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [h₁] at h₂
  exact (not_le_of_gt hs) (by simpa using h₂)

private theorem segre_flatten_minor {a b c r : ℕ} {s : Type}
    [Fintype s] [DecidableEq s] (hs : r < Fintype.card s)
    {z : IncidencePoint (TensorIndex a b c) r} (hz : z ∈ abstractSecant (segre a b c) r)
    (i : Fin r) (k : Fin (c+1))
    (row : s → Fin (a+1) × Fin (b+1))
    (col : s → Option (Fin (c+1))) :
    (Matrix.of fun u w => (incEncode z ((col w).elim (some i) (fun _ => none))).rep
       ((row u).1, (row u).2, (col w).getD k)).det = 0 := by
  let S : Set (IncidencePoint (TensorIndex a b c) r) :=
    {y | (Matrix.of fun u w => (incEncode y ((col w).elim (some i) (fun _ => none))).rep
      ((row u).1, (row u).2, (col w).getD k)).det = 0}
  have hS : IsClosed[incidenceZariski (TensorIndex a b c) r] S :=
    incidenceDetClosed _ _
  letI := incidenceZariski (TensorIndex a b c) r
  change z ∈ S
  apply hS.closure_subset
  refine closure_mono ?_ hz
  intro y hy
  have hy' : y ∈ rawIncidence (segre a b c) r := hy
  obtain ⟨d, hd⟩ := raw_sum hy'
  choose l m n h using hy'.1
  let A : Matrix s (Fin r) ℂ :=
    Matrix.of fun u j => l j (row u).1 * m j (row u).2
  let B : Matrix (Fin r) s ℂ := Matrix.of fun j w =>
    (col w).elim (if j = i then n i k else 0) (fun v => d j * n j v)
  have eq : (Matrix.of fun u w => (incEncode y ((col w).elim (some i) (fun _ => none))).rep
      ((row u).1, (row u).2, (col w).getD k)) = A * B := by
    ext u w
    cases hw : col w with
    | none =>
      simp [A, B, hw, Matrix.mul_apply, incEncode, h i, mul_ite]
    | some v =>
      simp only [hw, Option.elim_some, Option.getD_some, Matrix.of_apply,
        incEncode, Option.elim_none, hd, Matrix.mul_apply, A, B]
      apply Finset.sum_congr rfl
      intro j _
      rw [h j]
      ring
  change _ = 0
  rw [eq, det_of_rectangular hs]

private theorem span_minor {I : Type} {r : ℕ} {s : Type}
    [Fintype s] [DecidableEq s] (hs : r < Fintype.card s)
    {X : Set (Projective I)} {z : IncidencePoint I r}
    (hz : z ∈ abstractSecant X r) (row : s → I) (col : s → Option (Fin r)) :
    (Matrix.of fun u w => (incEncode z (col w)).rep (row u)).det = 0 := by
  let S : Set (IncidencePoint I r) :=
    {y | (Matrix.of fun u w => (incEncode y (col w)).rep (row u)).det = 0}
  have hS : IsClosed[incidenceZariski I r] S := incidenceDetClosed _ _
  letI := incidenceZariski I r
  change z ∈ S
  apply hS.closure_subset
  refine closure_mono ?_ hz
  intro y hy
  have hy' : y ∈ rawIncidence X r := hy
  obtain ⟨d, hd⟩ := raw_sum hy'
  let A : Matrix s (Fin r) ℂ := Matrix.of fun u j => (y.1 j).rep (row u)
  let B : Matrix (Fin r) s ℂ := Matrix.of fun j w =>
    (col w).elim (d j) (fun k => if j = k then 1 else 0)
  have eq : (Matrix.of fun u w => (incEncode y (col w)).rep (row u)) = A * B := by
    ext u w
    cases hw : col w with
    | none =>
      simp [A, B, hw, Matrix.mul_apply, incEncode, hd, mul_comm]
    | some v =>
      simp [A, B, hw, Matrix.mul_apply, incEncode, mul_ite]
  change _ = 0
  rw [eq, det_of_rectangular hs]

private def coordinateMatrix {I : Type} {r : ℕ} (col : Fin r → I → ℂ)
    (row : Fin r → I) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun u w => col w (row u)

private theorem from_border_minors {I : Type} {r : ℕ} (col : Fin r → I → ℂ)
    (row : Fin r → I) (v : I → ℂ) (hdet : (coordinateMatrix col row).det ≠ 0)
    (hminor : ∀ u : I, (Matrix.of fun (a b : Fin r ⊕ Unit) =>
      b.elim (fun j => col j (a.elim row (fun _ => u)))
        (fun _ => v (a.elim row (fun _ => u)))).det = 0) :
    ∃ d : Fin r → ℂ, ∀ i, v i = ∑ j, d j * col j i := by
  let A := coordinateMatrix col row
  let B : Matrix (Fin r) Unit ℂ := Matrix.of fun i _ => v (row i)
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun j => (⅟A * B) j (), fun i => ?_⟩
  let C : Matrix Unit (Fin r) ℂ := Matrix.of fun _ j => col j i
  let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ => v i
  have heq : Matrix.fromBlocks A B C D = (Matrix.of fun (a b : Fin r ⊕ Unit) =>
      b.elim (fun j => col j (a.elim row (fun _ => i)))
        (fun _ => v (a.elim row (fun _ => i)))) := by
    apply Matrix.ext
    rintro (a | a) (b | b) <;> rfl
  have hblock : (Matrix.fromBlocks A B C D).det = 0 := heq ▸ hminor i
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (D - C * ⅟A * B), mul_eq_zero] at hblock
  have he := sub_eq_zero.mp (hblock.resolve_left hdet)
  rw [Matrix.mul_assoc] at he
  simpa [C, D, Matrix.mul_apply, mul_comm] using he

private def slice {a b c : ℕ} (T : TensorIndex a b c → ℂ) (k : Fin (c+1)) :
    Fin (a+1) × Fin (b+1) → ℂ :=
  fun ij => T (ij.1, ij.2, k)

private theorem segre_flatten_recovery {a b r : ℕ}
    {z : IncidencePoint (TensorIndex a b r) (r+1)}
    (hz : z ∈ abstractSecant (segre a b r) (r+1))
    (row : Fin (r+1) → Fin (a+1) × Fin (b+1))
    (hdet : (coordinateMatrix (slice z.2.rep) row).det ≠ 0)
    (i : Fin (r+1)) (k : Fin (r+1)) :
    ∃ d : Fin (r+1) → ℂ, ∀ j, slice (z.1 i).rep k j = ∑ l, d l * slice z.2.rep l j := by
  refine from_border_minors _ row _ hdet (fun j => ?_)
  convert segre_flatten_minor (s := Fin (r+1) ⊕ Unit)
    (by simp) hz i k (fun v => v.elim row (fun _ => j))
    (fun v => v.elim some (fun _ => none)) using 1
  congr 1
  ext (u | u) (v | v) <;> rfl

private theorem abstract_span_recovery {I : Type} {r : ℕ} {X : Set (Projective I)}
    {z : IncidencePoint I r} (hz : z ∈ abstractSecant X r)
    (row : Fin r → I)
    (hdet : (coordinateMatrix (fun i => (z.1 i).rep) row).det ≠ 0) :
    ∃ d : Fin r → ℂ, ∀ j, z.2.rep j = ∑ l, d l * (z.1 l).rep j := by
  refine from_border_minors _ row _ hdet (fun j => ?_)
  convert span_minor (s := Fin r ⊕ Unit)
    (by simp) hz (fun v => v.elim row (fun _ => j))
    (fun v => v.elim some (fun _ => none)) using 1
  congr 1
  ext (u | u) (v | v) <;> rfl


private def smallVectorsInt : Fin 11 → Fin 5 → ℤ :=
  ![
    ![1, 1, 0, 0, 3],
    ![1, (-1), 0, 1, 0],
    ![0, 0, 0, 1, (-1)],
    ![0, 0, 0, 1, 1],
    ![0, 1, (-2), 0, 0],
    ![0, 1, 1, 0, (-1)],
    ![0, 1, 1, 0, 3],
    ![1, (-2), 1, (-1), 0],
    ![1, 1, (-2), (-1), 0],
    ![1, 0, (-1), (-1), 2],
    ![1, 0, (-1), (-1), (-1)]
  ]

private def smallVectors (R : Type) [Ring R] (j : Fin 11) (i : Fin 5) : R :=
  ↑(smallVectorsInt j i)

private def specialRows : Fin 11 → Fin 5 × Fin 5 :=
  ![(0,0), (0,1), (0,2), (0,3), (0,4), (1,1), (1,2), (1,4), (2,2), (3,3), (3,4)]

private def specialMatrix (R : Type) [Ring R] : Matrix (Fin 11) (Fin 11) R :=
  Matrix.of fun i j =>
    smallVectors R j (specialRows i).1 * smallVectors R j (specialRows i).2

private def specialInverseModFive : Matrix (Fin 11) (Fin 11) (ZMod 5) :=
  Matrix.of ![
    ![3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0],
    ![3, 1, 1, 0, 2, 0, 0, 0, 0, 3, 2],
    ![4, 2, 2, 0, 3, 0, 0, 0, 0, 3, 3],
    ![2, 0, 4, 0, 0, 3, 0, 0, 2, 0, 0],
    ![2, 1, 4, 0, 0, 4, 1, 1, 2, 0, 0],
    ![1, 4, 0, 0, 0, 3, 2, 4, 4, 0, 0],
    ![2, 2, 0, 4, 0, 1, 2, 0, 2, 0, 0],
    ![0, 3, 3, 1, 0, 2, 4, 0, 4, 0, 0],
    ![1, 4, 3, 4, 2, 4, 3, 0, 3, 0, 0],
    ![1, 2, 0, 3, 3, 3, 1, 0, 1, 0, 0]
  ]

private theorem specialMatrix_modFive : (specialMatrix (ZMod 5)).det ≠ 0 := by
  have h : ∀ i j, (specialInverseModFive * specialMatrix (ZMod 5)) i j = (1 : Matrix (Fin 11) (Fin 11) (ZMod 5)) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have he : specialInverseModFive * specialMatrix (ZMod 5) = 1 := Matrix.ext h
  intro hz
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hh
  exact (show (0 : ZMod 5) ≠ 1 by decide) hh

private theorem specialMatrix_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (specialMatrix R) = specialMatrix S := by
  ext i j
  simp [specialMatrix, smallVectors]

private theorem specialMatrix_det : (specialMatrix ℂ).det ≠ 0 := by
  have hint : (specialMatrix ℤ).det ≠ 0 := by
    intro hz
    have h := congrArg (Int.castRingHom (ZMod 5)) hz
    rw [RingHom.map_det, specialMatrix_map, map_zero] at h
    exact specialMatrix_modFive h
  intro h
  have he := (Int.castRingHom ℂ).map_det (specialMatrix ℤ)
  rw [specialMatrix_map, h] at he
  exact hint (Int.cast_eq_zero.mp he)

private theorem special_classify (x : Fin 5 → ℂ)
    (h0 : x 2 * (x 0 + x 3) = 0)
    (h1 : x 3 * (x 0 + x 1 + x 2) = 0)
    (h2 : x 4 * (x 0 - x 1 + x 2) = 0)
    (h3 : (x 2 + x 3 + x 4) * (x 0 + 2*x 1 + x 2 + x 3 - x 4) = 0) :
    (x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) ∨
      ∃ (j : Fin 11) (d : ℂ), x = d • smallVectors ℂ j := by
  rcases mul_eq_zero.mp h0 with h0 | h0 <;>
    rcases mul_eq_zero.mp h1 with h1 | h1 <;>
    rcases mul_eq_zero.mp h2 with h2 | h2 <;>
    rcases mul_eq_zero.mp h3 with h3 | h3
  · left
    constructor
    · exact h0
    constructor
    · exact h1
    · exact h2
  · left
    constructor
    · exact h0
    constructor
    · exact h1
    · exact h2
  · left
    constructor
    · exact h0
    constructor
    · exact h1
    · linear_combination h3 - h0 - h1
  · right
    refine ⟨0, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 0 0
      have hv : smallVectorsInt 0 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 0 1
      have hv : smallVectorsInt 0 1 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h2
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 0 2
      have hv : smallVectorsInt 0 2 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 0 3
      have hv : smallVectorsInt 0 3 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h1
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 0 4
      have hv : smallVectorsInt 0 4 = (3 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((3 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h1 + ((-2 : ℂ) / 1) * h2 + ((-1 : ℂ) / 1) * h3
  · left
    constructor
    · exact h0
    constructor
    · linear_combination h3 - h0 - h2
    · exact h2
  · right
    refine ⟨1, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 1 0
      have hv : smallVectorsInt 1 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 1 1
      have hv : smallVectorsInt 1 1 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h1
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 1 2
      have hv : smallVectorsInt 1 2 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 1 3
      have hv : smallVectorsInt 1 3 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-2 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2 + ((1 : ℂ) / 1) * h3
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 1 4
      have hv : smallVectorsInt 1 4 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h2
  · right
    refine ⟨2, x 3 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 3 / (1 : ℂ)) * smallVectors ℂ 2 0
      have hv : smallVectorsInt 2 0 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2
    · change x 1 = (x 3 / (1 : ℂ)) * smallVectors ℂ 2 1
      have hv : smallVectorsInt 2 1 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2
    · change x 2 = (x 3 / (1 : ℂ)) * smallVectors ℂ 2 2
      have hv : smallVectorsInt 2 2 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 3 = (x 3 / (1 : ℂ)) * smallVectors ℂ 2 3
      have hv : smallVectorsInt 2 3 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 4 = (x 3 / (1 : ℂ)) * smallVectors ℂ 2 4
      have hv : smallVectorsInt 2 4 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h3
  · right
    refine ⟨3, x 3 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 3 / (1 : ℂ)) * smallVectors ℂ 3 0
      have hv : smallVectorsInt 3 0 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2
    · change x 1 = (x 3 / (1 : ℂ)) * smallVectors ℂ 3 1
      have hv : smallVectorsInt 3 1 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2
    · change x 2 = (x 3 / (1 : ℂ)) * smallVectors ℂ 3 2
      have hv : smallVectorsInt 3 2 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 3 = (x 3 / (1 : ℂ)) * smallVectors ℂ 3 3
      have hv : smallVectorsInt 3 3 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 4 = (x 3 / (1 : ℂ)) * smallVectors ℂ 3 4
      have hv : smallVectorsInt 3 4 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((3 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2 + ((-1 : ℂ) / 1) * h3
  · left
    constructor
    · linear_combination h3 - h1 - h2
    constructor
    · exact h1
    · exact h2
  · right
    refine ⟨4, x 1 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 1 / (1 : ℂ)) * smallVectors ℂ 4 0
      have hv : smallVectorsInt 4 0 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h1
    · change x 1 = (x 1 / (1 : ℂ)) * smallVectors ℂ 4 1
      have hv : smallVectorsInt 4 1 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 2 = (x 1 / (1 : ℂ)) * smallVectors ℂ 4 2
      have hv : smallVectorsInt 4 2 = (-2 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h2 + ((1 : ℂ) / 1) * h3
    · change x 3 = (x 1 / (1 : ℂ)) * smallVectors ℂ 4 3
      have hv : smallVectorsInt 4 3 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h1
    · change x 4 = (x 1 / (1 : ℂ)) * smallVectors ℂ 4 4
      have hv : smallVectorsInt 4 4 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h2
  · right
    refine ⟨5, x 1 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 1 / (1 : ℂ)) * smallVectors ℂ 5 0
      have hv : smallVectorsInt 5 0 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h1
    · change x 1 = (x 1 / (1 : ℂ)) * smallVectors ℂ 5 1
      have hv : smallVectorsInt 5 1 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 2 = (x 1 / (1 : ℂ)) * smallVectors ℂ 5 2
      have hv : smallVectorsInt 5 2 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2
    · change x 3 = (x 1 / (1 : ℂ)) * smallVectors ℂ 5 3
      have hv : smallVectorsInt 5 3 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h1
    · change x 4 = (x 1 / (1 : ℂ)) * smallVectors ℂ 5 4
      have hv : smallVectorsInt 5 4 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-2 : ℂ) / 1) * h1 + ((-1 : ℂ) / 1) * h2 + ((1 : ℂ) / 1) * h3
  · right
    refine ⟨6, x 1 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 1 / (1 : ℂ)) * smallVectors ℂ 6 0
      have hv : smallVectorsInt 6 0 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h1
    · change x 1 = (x 1 / (1 : ℂ)) * smallVectors ℂ 6 1
      have hv : smallVectorsInt 6 1 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 2 = (x 1 / (1 : ℂ)) * smallVectors ℂ 6 2
      have hv : smallVectorsInt 6 2 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2
    · change x 3 = (x 1 / (1 : ℂ)) * smallVectors ℂ 6 3
      have hv : smallVectorsInt 6 3 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h1
    · change x 4 = (x 1 / (1 : ℂ)) * smallVectors ℂ 6 4
      have hv : smallVectorsInt 6 4 = (3 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2 + ((-1 : ℂ) / 1) * h3
  · right
    refine ⟨7, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 7 0
      have hv : smallVectorsInt 7 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 7 1
      have hv : smallVectorsInt 7 1 = (-2 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((1 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2 + ((-1 : ℂ) / 1) * h3
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 7 2
      have hv : smallVectorsInt 7 2 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h2 + ((1 : ℂ) / 1) * h3
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 7 3
      have hv : smallVectorsInt 7 3 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 7 4
      have hv : smallVectorsInt 7 4 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h2
  · right
    refine ⟨8, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 8 0
      have hv : smallVectorsInt 8 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 8 1
      have hv : smallVectorsInt 8 1 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 1) * h1 + ((1 : ℂ) / 1) * h2 + ((1 : ℂ) / 1) * h3
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 8 2
      have hv : smallVectorsInt 8 2 = (-2 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((2 : ℂ) / 1) * h1 + ((-1 : ℂ) / 1) * h2 + ((-1 : ℂ) / 1) * h3
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 8 3
      have hv : smallVectorsInt 8 3 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 8 4
      have hv : smallVectorsInt 8 4 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h2
  · right
    refine ⟨9, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 9 0
      have hv : smallVectorsInt 9 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 9 1
      have hv : smallVectorsInt 9 1 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 9 2
      have hv : smallVectorsInt 9 2 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 9 3
      have hv : smallVectorsInt 9 3 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 9 4
      have hv : smallVectorsInt 9 4 = (2 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((-1 : ℂ) / 1) * h0 + ((-1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2 + ((1 : ℂ) / 1) * h3
  · right
    refine ⟨10, x 0 / 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (x 0 / (1 : ℂ)) * smallVectors ℂ 10 0
      have hv : smallVectorsInt 10 0 = (1 : ℤ) := by decide
      norm_num [smallVectors, hv] <;> ring
    · change x 1 = (x 0 / (1 : ℂ)) * smallVectors ℂ 10 1
      have hv : smallVectorsInt 10 1 = (0 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2
    · change x 2 = (x 0 / (1 : ℂ)) * smallVectors ℂ 10 2
      have hv : smallVectorsInt 10 2 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2
    · change x 3 = (x 0 / (1 : ℂ)) * smallVectors ℂ 10 3
      have hv : smallVectorsInt 10 3 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0
    · change x 4 = (x 0 / (1 : ℂ)) * smallVectors ℂ 10 4
      have hv : smallVectorsInt 10 4 = (-1 : ℤ) := by decide
      norm_num [smallVectors, hv]
      linear_combination ((1 : ℂ) / 1) * h0 + ((3 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2 + ((-1 : ℂ) / 1) * h3


private theorem polyContinuous {I J : Type} (f : J → MvPolynomial I ℂ) :
    Continuous[affineZariski I, affineZariski J]
      (fun x j => MvPolynomial.eval x (f j)) := by
  letI := affineZariski I
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨g, rfl⟩
  have h : ∀ x : I → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval x (f j)) g =
      MvPolynomial.eval x (MvPolynomial.bind₁ f g) := by
    intro x
    exact (MvPolynomial.aeval_bind₁ x f g).symm
  simpa only [preimage_setOf_eq, h] using affineOpen (MvPolynomial.bind₁ f g)

private theorem continuous_liftProduct {I J A : Type} [TopologicalSpace A]
    (f : A → J → Rep I) (h : Continuous[_, affineZariski (J × I)] (flattenReps ∘ f)) :
    Continuous[_, projectiveProductZariski J I] (liftProduct ∘ f) := by
  letI := affineZariski (J × I)
  letI := TopologicalSpace.induced (flattenReps (J := J) (I := I)) (affineZariski (J × I))
  letI := projectiveProductZariski J I
  exact continuous_coinduced_rng.comp (continuous_induced_rng.mpr h)

private theorem continuous_projective_eval {I J : Type} (j : J) :
    Continuous[projectiveProductZariski J I, projectiveZariski I]
      (fun s => s j) := by
  apply continuous_coinduced_dom.mpr
  apply continuous_induced_rng.mpr
  letI := affineZariski (J × I)
  letI := TopologicalSpace.induced (flattenReps (J := J) (I := I)) (affineZariski (J × I))
  letI := affineZariski (Unit × I)
  apply continuous_liftProduct (fun (v : J → Rep I) (_ : Unit) => v j)
  have h := (polyContinuous (fun ij : Unit × I => MvPolynomial.X (j, ij.2))).comp
    (continuous_induced_dom (f := flattenReps (J := J) (I := I)))
  change Continuous (fun (x : J → Rep I) (ji : Unit × I) => (x j).val ji.2)
  simpa [Function.comp_def, flattenReps] using h

private theorem continuous_incidence_snd {I : Type} {r : ℕ} :
    Continuous[incidenceZariski I r, projectiveZariski I] (Prod.snd : IncidencePoint I r → _) := by
  letI := projectiveProductZariski (Option (Fin r)) I
  letI := projectiveZariski I
  letI := incidenceZariski I r
  exact (continuous_projective_eval (I := I) (none : Option (Fin r))).comp
    (continuous_induced_dom (f := incEncode (I := I) (r := r)))

private theorem projectiveClosed {I : Type} (S : Set (Projective I))
    (f : MvPolynomial I ℂ)
    (hf : ∀ (v : I → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ S ↔ MvPolynomial.eval v f = 0) :
    IsClosed[projectiveZariski I] S := by
  letI := projectiveProductZariski Unit I
  apply isClosed_induced_iff.mpr
  refine ⟨(fun v => v ()) ⁻¹' S, ?_, rfl⟩
  apply productClosed _ (MvPolynomial.rename (fun i => ((), i)) f)
  intro v
  rw [MvPolynomial.eval_rename]
  exact hf (v ()).val (v ()).property

private theorem affine_hasBasic {I : Type} {U : Set (I → ℂ)}
    (hU : IsOpen[affineZariski I] U) (x : I → ℂ) (hx : x ∈ U) :
    ∃ f : MvPolynomial I ℂ, MvPolynomial.eval x f ≠ 0 ∧
      {v | MvPolynomial.eval v f ≠ 0} ⊆ U := by
  induction hU with
  | basic U hU =>
    rcases hU with ⟨f, rfl⟩
    exact ⟨f, hx, Subset.rfl⟩
  | univ => exact ⟨1, by simp, subset_univ _⟩
  | inter U V _ _ ihU ihV =>
    obtain ⟨f, hf, hf'⟩ := ihU hx.1
    obtain ⟨g, hg, hg'⟩ := ihV hx.2
    refine ⟨f * g, by simpa only [map_mul] using mul_ne_zero hf hg, ?_⟩
    intro v hv
    change MvPolynomial.eval v (f * g) ≠ 0 at hv
    rw [map_mul] at hv
    exact ⟨hf' (left_ne_zero_of_mul hv), hg' (right_ne_zero_of_mul hv)⟩
  | sUnion Us _ ih =>
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨f, hf, hf'⟩ := ih U hU hxU
    exact ⟨f, hf, hf'.trans (subset_sUnion_of_mem hU)⟩

private theorem affine_irreducible (I : Type) :
    @IrreducibleSpace (I → ℂ) (affineZariski I) := by
  letI := affineZariski I
  refine { toNonempty := ⟨0⟩, isPreirreducible_univ := ?_ }
  rintro U V hU hV ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨f, hf, hf'⟩ := affine_hasBasic hU u hu.2
  obtain ⟨g, hg, hg'⟩ := affine_hasBasic hV v hv.2
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hg0 : g ≠ 0 := fun h => hg (by simp [h])
  obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z (f*g) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hf0 hg0 (MvPolynomial.funext fun z => by simpa using h z)
  rw [map_mul] at hz
  exact ⟨z, mem_univ z, hf' (left_ne_zero_of_mul hz), hg' (right_ne_zero_of_mul hz)⟩

private theorem affine_open_irreducible {I : Type} {U : Set (I → ℂ)}
    (hU : IsOpen[affineZariski I] U) (hne : U.Nonempty) :
    @_root_.IsIrreducible _ (affineZariski I) U := by
  letI := affineZariski I
  letI := affine_irreducible I
  have hd := hU.dense hne
  rw [← isIrreducible_iff_closure, hd.closure_eq]
  exact IrreducibleSpace.isIrreducible_univ _

private def tensor {R : Type} [Mul R] {a b c : ℕ}
    (u : Fin (a+1) → R) (v : Fin (b+1) → R) (w : Fin (c+1) → R) :
    TensorIndex a b c → R :=
  fun j => u j.1 * v j.2.1 * w j.2.2

private theorem tensor_scale {a b c : ℕ} (d : ℂ) (u : Fin (a+1) → ℂ)
    (v : Fin (b+1) → ℂ) (w : Fin (c+1) → ℂ) :
    tensor (d • u) v w = d • tensor u v w := by
  funext j
  simp [tensor, mul_assoc]

private theorem mk_segre {a b c : ℕ} {u : Fin (a+1) → ℂ} {v : Fin (b+1) → ℂ}
    {w : Fin (c+1) → ℂ} (h : tensor u v w ≠ 0) :
    Projectivization.mk ℂ (tensor u v w) h ∈ segre a b c := by
  obtain ⟨d, _, hd⟩ := rep_eq_smul _ h
  exact ⟨d • u, v, w, hd.trans (tensor_scale d u v w).symm⟩

private theorem raw_of_sum {I : Type} {r : ℕ} {X : Set (Projective I)}
    {p : Projective I} {t : Fin r → Projective I}
    (ht : ∀ i, t i ∈ X) (q : I → ℂ) (hq : q ≠ 0)
    (hp : p = Projectivization.mk ℂ q hq)
    (v : Fin r → I → ℂ) (hv : ∀ i, v i ≠ 0)
    (hm : ∀ i, t i = Projectivization.mk ℂ (v i) (hv i))
    (coeff : Fin r → ℂ) (hs : ∑ i, coeff i • v i = q) :
    (t,p) ∈ rawIncidence X r := by
  refine ⟨ht, ?_⟩
  change p.submodule ≤ ⨆ i, (t i).submodule
  simp only [hp, hm, Projectivization.submodule_mk, Submodule.iSup_span,
    Submodule.span_singleton_le_iff_mem, Set.iUnion_singleton_eq_range]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨coeff, hs⟩

private abbrev Parameter (a b c r : ℕ) :=
  Fin r × Option (Fin (a+1) ⊕ (Fin (b+1) ⊕ Fin (c+1)))

private noncomputable def termPolynomial {a b c r : ℕ} (i : Fin r) (j : TensorIndex a b c) :
    MvPolynomial (Parameter a b c r) ℂ :=
  MvPolynomial.X (i, some (.inl j.1)) *
    MvPolynomial.X (i, some (.inr (.inl j.2.1))) *
    MvPolynomial.X (i, some (.inr (.inr j.2.2)))

private noncomputable def incidencePolynomial {a b c r : ℕ}
    (i : Option (Fin r)) (j : TensorIndex a b c) :
    MvPolynomial (Parameter a b c r) ℂ :=
  i.elim (∑ k, MvPolynomial.X (k, none) * termPolynomial k j)
    (fun k => termPolynomial k j)

private def ParamDomain (a b c r : ℕ) : Set (Parameter a b c r → ℂ) :=
  {v | ∀ i, (fun j => MvPolynomial.eval v (incidencePolynomial i j)) ≠ 0}

private theorem paramDomain_open (a b c r : ℕ) :
    IsOpen[affineZariski (Parameter a b c r)] (ParamDomain a b c r) := by
  letI := affineZariski (Parameter a b c r)
  have h : ParamDomain a b c r =
      ⋂ i, ⋃ j : TensorIndex a b c,
        {v | MvPolynomial.eval v (incidencePolynomial i j) ≠ 0} := by
    ext v
    simp [ParamDomain, Function.ne_iff]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iUnion fun j => affineOpen _

private noncomputable def paramMap {a b c r : ℕ} (v : ParamDomain a b c r) :
    IncidencePoint (TensorIndex a b c) r :=
  incDecode (liftProduct (fun i => ⟨fun j => MvPolynomial.eval v.val
    (incidencePolynomial i j), v.property i⟩))

set_option maxHeartbeats 1200000 in
private theorem continuous_paramMap {a b c r : ℕ} :
    letI := affineZariski (Parameter a b c r)
    Continuous[_, incidenceZariski (TensorIndex a b c) r] (paramMap (a := a) (b := b) (c := c) (r := r)) := by
  letI := affineZariski (Parameter a b c r)
  apply continuous_induced_rng.mpr
  have he : incEncode ∘ (paramMap (a := a) (b := b) (c := c) (r := r)) =
      liftProduct ∘ (fun (v : ParamDomain a b c r) i => ⟨fun j =>
        MvPolynomial.eval v.val (incidencePolynomial i j), v.property i⟩) := by
    funext v i
    cases i <;> rfl
  change Continuous[_, projectiveProductZariski _ _] (incEncode ∘ paramMap)
  rw [he]
  have hc : Continuous[_, affineZariski (Option (Fin r) × TensorIndex a b c)]
      (fun (v : ParamDomain a b c r) ij => MvPolynomial.eval v.val
        (incidencePolynomial ij.1 ij.2)) := by
    letI := affineZariski (Option (Fin r) × TensorIndex a b c)
    exact (polyContinuous (fun ij : Option (Fin r) × TensorIndex a b c =>
      incidencePolynomial ij.1 ij.2)).comp continuous_subtype_val
  exact continuous_liftProduct (fun (v : ParamDomain a b c r) i =>
    (⟨fun j => MvPolynomial.eval v.val (incidencePolynomial i j), v.property i⟩ : Rep _)) hc

private theorem mk_congr {I : Type} {v w : I → ℂ} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : v = w) : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
  subst w
  rfl

private theorem range_paramMap {a b c r : ℕ} :
    Set.range (paramMap (a := a) (b := b) (c := c) (r := r)) = rawIncidence (segre a b c) r := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    let V (i : Fin r) : TensorIndex a b c → ℂ :=
      tensor (fun j => v.val (i, some (.inl j)))
        (fun j => v.val (i, some (.inr (.inl j))))
        (fun j => v.val (i, some (.inr (.inr j))))
    have hv : ∀ i, V i = fun j => MvPolynomial.eval v.val (incidencePolynomial (some i) j) := by
      intro i
      funext j
      simp [V, tensor, incidencePolynomial, termPolynomial]
    let coeff (i : Fin r) := v.val (i, none)
    have hp : (fun j => MvPolynomial.eval v.val (incidencePolynomial none j)) =
        ∑ i, coeff i • V i := by
      funext j
      simp [coeff, V, tensor, incidencePolynomial, termPolynomial, Finset.sum_apply]
    refine raw_of_sum ?_ _ (v.property none) rfl V
      (fun i => hv i ▸ v.property (some i)) ?_ coeff hp.symm
    · intro i
      change Projectivization.mk ℂ (fun j => MvPolynomial.eval v.val
        (incidencePolynomial (some i) j)) _ ∈ segre a b c
      have hV : V i ≠ 0 := hv i ▸ v.property (some i)
      exact (mk_congr (hw := hV) (hv i).symm).symm ▸ mk_segre hV
    · intro i
      change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ (V i) _
      congr 1
      exact (hv i).symm
  · intro hz
    obtain ⟨coeff,hcoeff⟩ := raw_sum hz
    choose u v w h using hz.1
    let params : Parameter a b c r → ℂ := fun ⟨i,j⟩ =>
      j.elim (coeff i) (Sum.elim (u i) (Sum.elim (v i) (w i)))
    have he (i : Option (Fin r)) :
        (fun j => MvPolynomial.eval params (incidencePolynomial i j)) = (incEncode z i).rep := by
      funext j
      cases i with
      | none => simp [params, incidencePolynomial, termPolynomial, incEncode, hcoeff, h]
      | some i => simp [params, incidencePolynomial, termPolynomial, incEncode, h]
    refine ⟨⟨params, fun i => he i ▸ (incEncode z i).rep_nonzero⟩, ?_⟩
    have ht (i : Option (Fin r)) :
        liftProduct (fun i => (⟨fun j => MvPolynomial.eval params (incidencePolynomial i j),
          he i ▸ (incEncode z i).rep_nonzero⟩ : Rep _)) i = incEncode z i := by
      change Projectivization.mk ℂ (fun j => MvPolynomial.eval params
        (incidencePolynomial i j)) _ = _
      exact (mk_congr (hw := (incEncode z i).rep_nonzero) (he i)).trans
        (Projectivization.mk_rep _)
    change incDecode _ = z
    rw [show _ = incEncode z from funext ht, decode_encode]

private theorem raw_irreducible {a b c r : ℕ}
    (hne : (rawIncidence (segre a b c) r).Nonempty) :
    @_root_.IsIrreducible _ (incidenceZariski (TensorIndex a b c) r) (rawIncidence (segre a b c) r) := by
  letI := affineZariski (Parameter a b c r)
  letI := incidenceZariski (TensorIndex a b c) r
  rw [← range_paramMap] at hne ⊢
  obtain ⟨_, ⟨v,_⟩⟩ := hne
  have hi := affine_open_irreducible (paramDomain_open a b c r) ⟨v.val, v.property⟩
  letI : IrreducibleSpace (ParamDomain a b c r) := isIrreducible_iff_irreducibleSpace.mp hi
  simpa only [image_univ] using ((IrreducibleSpace.isIrreducible_univ (ParamDomain a b c r)).image paramMap continuous_paramMap.continuousOn)

private theorem secant_irreducible {a b c r : ℕ}
    (hne : (rawIncidence (segre a b c) r).Nonempty) :
    @_root_.IsIrreducible _ (projectiveZariski (TensorIndex a b c)) (actualSecant (segre a b c) r) := by
  letI := incidenceZariski (TensorIndex a b c) r
  letI := projectiveZariski (TensorIndex a b c)
  exact (raw_irreducible hne).closure.image Prod.snd continuous_incidence_snd.continuousOn

private theorem secant_pair_relation {I : Type} {r : ℕ} {X : Set (Projective I)}
    {z : IncidencePoint I r} (hz : z ∈ abstractSecant X r)
    (i : Fin r) (a b c d : I)
    (h : ∀ q ∈ X, q.rep a * q.rep b = q.rep c * q.rep d) :
    (z.1 i).rep a * (z.1 i).rep b = (z.1 i).rep c * (z.1 i).rep d := by
  let coord : Fin 2 → Fin 2 → I := ![![a,c], ![d,b]]
  let S : Set (IncidencePoint I r) :=
    {y | (Matrix.of fun (u w : Fin 2) => (incEncode y (some i)).rep (coord u w)).det = 0}
  letI := incidenceZariski I r
  have hS : IsClosed S := incidenceDetClosed (fun _ : Fin 2 => some i) coord
  have hS' : ∀ y, y ∈ S ↔
      (y.1 i).rep a * (y.1 i).rep b = (y.1 i).rep c * (y.1 i).rep d := by
    intro y
    change (Matrix.of _).det = 0 ↔ _
    simp [Matrix.det_fin_two, coord, incEncode, sub_eq_zero]
  refine (hS' z).mp (hS.closure_subset (closure_mono ?_ hz))
  intro y hy
  have hy' : y ∈ rawIncidence X r := hy
  exact (hS' y).mpr (h (y.1 i) (hy'.1 i))

private theorem segre_vertices {a b c r : ℕ} {z : IncidencePoint (TensorIndex a b c) r}
    (hz : z ∈ abstractSecant (segre a b c) r) (i : Fin r) :
    z.1 i ∈ segre a b c := by
  let q := (z.1 i).rep
  obtain ⟨⟨a₀,b₀,c₀⟩, hp⟩ : ∃ j, q j ≠ 0 := by
    by_contra! h
    exact (z.1 i).rep_nonzero (funext h)
  let K := q (a₀,b₀,c₀)
  refine ⟨fun a => q (a,b₀,c₀), fun b => q (a₀,b,c₀),
    fun c => q (a₀,b₀,c) / K ^ 2, ?_⟩
  funext ⟨a,b,c⟩
  have h₁ : q (a,b,c) * K = q (a,b₀,c₀) * q (a₀,b,c) := by
    refine secant_pair_relation hz i _ _ _ _ ?_
    rintro y ⟨u,v,w,hy⟩
    simp only [hy]
    ring
  have h₂ : q (a₀,b,c) * K = q (a₀,b,c₀) * q (a₀,b₀,c) := by
    refine secant_pair_relation hz i _ _ _ _ ?_
    rintro y ⟨u,v,w,hy⟩
    simp only [hy]
    ring
  change q (a,b,c) = q (a,b₀,c₀) * q (a₀,b,c₀) * (q (a₀,b₀,c) / K ^ 2)
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ hp)]
  linear_combination K * h₁ + q (a,b₀,c₀) * h₂

private def coreSquare (x : Fin 5 → ℂ) : Fin 5 × Fin 5 → ℂ :=
  fun ij => x ij.1 * x ij.2

private def coreEval (i j : Fin 5) : (Fin 5 × Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (i,j)

private def coreEquations : (Fin 5 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.pi ![
    coreEval 0 2 + coreEval 2 3,
    coreEval 0 3 + coreEval 1 3 + coreEval 2 3,
    coreEval 0 4 - coreEval 1 4 + coreEval 2 4,
    coreEval 0 2 + coreEval 0 3 + coreEval 0 4 +
      2 • (coreEval 1 2 + coreEval 1 3 + coreEval 1 4) +
      coreEval 2 2 + 2 • coreEval 2 3 + coreEval 3 3 - coreEval 4 4
  ]

private def coreProducts {R : Type} [Ring R] (x : Fin 5 → R) : Fin 4 → R :=
  ![x 2 * (x 0 + x 3), x 3 * (x 0 + x 1 + x 2), x 4 * (x 0 - x 1 + x 2),
    (x 2 + x 3 + x 4) * (x 0 + 2*x 1 + x 2 + x 3 - x 4)]

private theorem coreEquations_square (x : Fin 5 → ℂ) :
    coreEquations (coreSquare x) = coreProducts x := by
  funext i
  fin_cases i <;>
    simp [coreEquations, coreEval, coreSquare, coreProducts, Matrix.cons_val_succ] <;> ring

private theorem coreEquations_small (i : Fin 11) :
    coreEquations (coreSquare (smallVectors ℂ i)) = 0 := by
  rw [coreEquations_square]
  funext k
  have hk : coreProducts (smallVectorsInt i) k = 0 := by
    fin_cases k <;> fin_cases i <;> decide
  have hmap : coreProducts (smallVectors ℂ i) k =
      (Int.castRingHom ℂ) (coreProducts (smallVectorsInt i) k) := by
    fin_cases k <;> simp [coreProducts, smallVectors, Matrix.cons_val_succ]
  simp [hmap, hk]

private theorem core_zero_of_entries (M : Fin 5 × Fin 5 → ℂ)
    (hsym : ∀ i j, M (i,j) = M (j,i))
    (hEq : coreEquations M = 0) (hP : ∀ i, M (specialRows i) = 0) : M = 0 := by
  have h02 : M (0,2) = 0 := hP 2
  have h03 : M (0,3) = 0 := hP 3
  have h04 : M (0,4) = 0 := hP 4
  have h12 : M (1,2) = 0 := hP 6
  have h14 : M (1,4) = 0 := hP 7
  have h22 : M (2,2) = 0 := hP 8
  have h33 : M (3,3) = 0 := hP 9
  have h23 : M (2,3) = 0 := by
    have h := congrFun hEq 0
    change M (0,2) + M (2,3) = 0 at h
    linear_combination h - h02
  have h13 : M (1,3) = 0 := by
    have h := congrFun hEq 1
    change M (0,3) + M (1,3) + M (2,3) = 0 at h
    linear_combination h - h03 - h23
  have h24 : M (2,4) = 0 := by
    have h := congrFun hEq 2
    change M (0,4) - M (1,4) + M (2,4) = 0 at h
    linear_combination h - h04 + h14
  have h44 : M (4,4) = 0 := by
    have h := congrFun hEq 3
    simp [coreEquations, coreEval, two_smul, Matrix.cons_val_succ] at h
    linear_combination -h + h02 + h03 + h04 + 2 * h12 + 2 * h13 +
      2 * h14 + h22 + 2 * h23 + h33
  funext ⟨i,j⟩
  change M (i,j) = 0
  fin_cases i <;> fin_cases j <;>
    first
    | exact hP 0
    | exact hP 1
    | exact hP 2
    | exact hP 3
    | exact hP 4
    | exact hP 5
    | exact hP 6
    | exact hP 7
    | exact hP 8
    | exact hP 9
    | exact hP 10
    | exact h13
    | exact h23
    | exact h24
    | exact h44
    | rw [hsym] <;>
        first
        | exact hP 1
        | exact hP 2
        | exact hP 3
        | exact hP 4
        | exact hP 6
        | exact hP 7
        | exact hP 10
        | exact h13
        | exact h23
        | exact h24

private noncomputable def coreCoefficients (M : Fin 5 × Fin 5 → ℂ) : Fin 11 → ℂ :=
  (specialMatrix ℂ)⁻¹.mulVec (fun i => M (specialRows i))

private theorem core_expansion (M : Fin 5 × Fin 5 → ℂ)
    (hsym : ∀ i j, M (i,j) = M (j,i))
    (hEq : coreEquations M = 0) :
    ∑ i, coreCoefficients M i • coreSquare (smallVectors ℂ i) = M := by
  let N := ∑ i, coreCoefficients M i • coreSquare (smallVectors ℂ i)
  have hsN : ∀ i j, N (i,j) = N (j,i) := by
    intro i j
    simp only [N, Finset.sum_apply, Pi.smul_apply, coreSquare, mul_comm (smallVectors ℂ _ i)]
  have hEqN : coreEquations N = 0 := by
    simp [N, map_sum, coreEquations_small]
  have hpN : (specialMatrix ℂ).mulVec (coreCoefficients M) = fun i => M (specialRows i) := by
    rw [coreCoefficients, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr specialMatrix_det), Matrix.one_mulVec]
  have hrows (i : Fin 11) : N (specialRows i) = M (specialRows i) := by
    simpa [N, Matrix.mulVec, dotProduct, specialMatrix, coreSquare, smul_eq_mul, mul_comm]
      using congrFun hpN i
  have hz : N - M = 0 := by
    apply core_zero_of_entries
    · intro i j
      exact congrArg₂ Sub.sub (hsN i j) (hsym i j)
    · simp [hEqN, hEq]
    · intro i
      exact sub_eq_zero.mpr (hrows i)
  exact sub_eq_zero.mp hz

private abbrev big5 (i : Fin 5) : Fin 11 := Fin.castLE (by decide) i

private def padVector {R : Type} [Zero R] (x : Fin 5 → R) : Fin 11 → R :=
  fun j => if h : j.val < 5 then x ⟨j.val,h⟩ else 0

private def padMatrix (M : Fin 5 × Fin 5 → ℂ) :
    (Fin 11 × Fin 11 → ℂ) :=
  fun ij => if hi : ij.1.val < 5 then if hj : ij.2.val < 5 then
    M (⟨ij.1.val,hi⟩, ⟨ij.2.val,hj⟩) else 0 else 0

private theorem padVector_big (x : Fin 5 → ℂ) (i : Fin 5) :
    padVector x (big5 i) = x i := dif_pos i.isLt

private theorem pad_square (x : Fin 5 → ℂ) (i j : Fin 11) :
    padMatrix (coreSquare x) (i,j) = padVector x i * padVector x j := by
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5 <;>
    simp [padMatrix, padVector, coreSquare, hi, hj]

private theorem pad_expansion (M : Fin 5 × Fin 5 → ℂ)
    (hsym : ∀ i j, M (i,j) = M (j,i))
    (hEq : coreEquations M = 0) :
    ∑ i, coreCoefficients M i • padMatrix (coreSquare (smallVectors ℂ i)) = padMatrix M := by
  funext ⟨j,k⟩
  by_cases hj : j.val < 5 <;> by_cases hk : k.val < 5 <;>
    simp [padMatrix, hj, hk, Finset.sum_apply]
  exact congrFun (core_expansion M hsym hEq) (⟨j.val,hj⟩,⟨k.val,hk⟩)

private abbrev SpecialIndex := TensorIndex 10 10 10

private def squareCol (i : Fin 11) : Fin 11 × Fin 11 → ℂ :=
  padMatrix (coreSquare (smallVectors ℂ i))

private def specialSpot (i : Fin 11) : Fin 5 :=
  (![4,3,3,3,2,2,2,2,2,2,2] : Fin 11 → Fin 5) i

private theorem specialSpot_ge (i : Fin 11) : 2 ≤ (specialSpot i).val := by
  fin_cases i <;> decide

private theorem specialSpot_ne (i : Fin 11) : smallVectors ℂ i (specialSpot i) ≠ 0 := by
  have h : smallVectorsInt i (specialSpot i) ≠ 0 := by
    fin_cases i <;> decide
  exact fun hz => h (Int.cast_eq_zero.mp hz)

private def pivotRows (i : Fin 11) : Fin 11 × Fin 11 :=
  (big5 (specialRows i).1, big5 (specialRows i).2)

private theorem squareCol_pivot : coordinateMatrix squareCol pivotRows = specialMatrix ℂ := by
  ext i j
  simp only [coordinateMatrix, specialMatrix, Matrix.of_apply, squareCol, pad_square, pivotRows,
    padVector_big]

private def specVector (j : SpecialIndex) : ℂ :=
  squareCol j.2.2 (j.1,j.2.1)

private def indicator (i : Fin 11) : Fin 11 → ℂ := fun j => if j = i then 1 else 0

private def specTerm (i : Fin 11) : SpecialIndex → ℂ :=
  tensor (padVector (smallVectors ℂ i)) (padVector (smallVectors ℂ i)) (indicator i)

private def diagRow (i : Fin 11) : SpecialIndex :=
  (big5 (specialSpot i), big5 (specialSpot i), i)

private theorem specVector_ne : specVector ≠ 0 := by
  intro h
  have hz := congrFun h (diagRow 0)
  change squareCol 0 (big5 (specialSpot 0),big5 (specialSpot 0)) = 0 at hz
  rw [squareCol, pad_square, padVector_big, mul_eq_zero] at hz
  exact hz.elim (specialSpot_ne 0) (specialSpot_ne 0)

private theorem specTerm_ne (i : Fin 11) : specTerm i ≠ 0 := by
  intro h
  have hz := congrFun h (diagRow i)
  have he : specTerm i (diagRow i) = smallVectors ℂ i (specialSpot i) ^ 2 := by
    simp [specTerm, tensor, diagRow, padVector_big, indicator, pow_two]
  exact (pow_ne_zero 2 (specialSpot_ne i)) (he ▸ hz)

private noncomputable def specPoint : Projective SpecialIndex :=
  Projectivization.mk ℂ specVector specVector_ne

private noncomputable def specTuple (i : Fin 11) : Projective SpecialIndex :=
  Projectivization.mk ℂ (specTerm i) (specTerm_ne i)

private theorem sum_specTerm : ∑ i, specTerm i = specVector := by
  funext ⟨a,b,c⟩
  simp [Finset.sum_apply, specTerm, specVector, tensor, indicator, squareCol, pad_square, mul_ite,
    eq_comm]

private theorem specRaw : (specTuple, specPoint) ∈ rawIncidence (segre 10 10 10) 11 := by
  refine raw_of_sum (fun i => mk_segre (specTerm_ne i)) specVector specVector_ne
    rfl specTerm specTerm_ne (fun _ => rfl) (fun _ => 1) ?_
  simpa only [one_smul] using sum_specTerm

private theorem specFiber_mem : specTuple ∈ secantFiber (segre 10 10 10) 11 specPoint := by
  letI := incidenceZariski SpecialIndex 11
  exact subset_closure specRaw

private theorem specPivot_ne :
    (coordinateMatrix (slice specPoint.rep) pivotRows).det ≠ 0 := by
  obtain ⟨d, hd, he⟩ := rep_eq_smul specVector specVector_ne
  change specPoint.rep = d • specVector at he
  have hs : coordinateMatrix (slice specPoint.rep) pivotRows = d • specialMatrix ℂ := by
    rw [he, ← squareCol_pivot]
    ext i j
    rfl
  rw [hs, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hd) specialMatrix_det

private theorem diagPivot_ne :
    (coordinateMatrix (fun i => (specTuple i).rep) diagRow).det ≠ 0 := by
  choose d hd hrep using fun i => rep_eq_smul (specTerm i) (specTerm_ne i)
  have he : coordinateMatrix (fun i => (specTuple i).rep) diagRow =
      Matrix.diagonal (fun i => d i * (smallVectors ℂ i (specialSpot i))^2) := by
    ext i j
    change (specTuple j).rep (diagRow i) = _
    have hr : (specTuple j).rep = d j • specTerm j := hrep j
    rw [hr]
    by_cases h : i = j
    · subst j
      simp [specTerm, diagRow, tensor, padVector_big, indicator, pow_two, mul_assoc]
    · simp [specTerm, diagRow, tensor, indicator, h, Matrix.diagonal_apply_ne _ h]
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hd j) (pow_ne_zero _ (specialSpot_ne j))

private theorem sum_special_shape {A : Fin 11 × Fin 11 → ℂ}
    (d : Fin 11 → ℂ) (hA : ∑ i, d i • squareCol i = A) :
    (∀ a b, A (a,b) = A (b,a)) ∧
      (∀ a b, 5 ≤ a.val ∨ 5 ≤ b.val → A (a,b) = 0) ∧
        coreEquations (fun j => A (big5 j.1,big5 j.2)) = 0 := by
  rw [← hA]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp [Finset.sum_apply, squareCol, pad_square, mul_comm (padVector (smallVectors ℂ _) a)]
  · intro a b h
    rcases h with h | h
    · simp [Finset.sum_apply, squareCol, pad_square, padVector, not_lt.mpr h]
    · simp [Finset.sum_apply, squareCol, pad_square, padVector, not_lt.mpr h]
  · have he : (fun j : Fin 5 × Fin 5 => (∑ i, d i • squareCol i) (big5 j.1,big5 j.2)) =
        ∑ i, d i • coreSquare (smallVectors ℂ i) := by
      funext j
      simp [Finset.sum_apply, squareCol, pad_square, padVector_big, coreSquare]
    rw [he]
    simp [map_sum, coreEquations_small]

private theorem rankOne_special_classify (u v : Fin 11 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (d : Fin 11 → ℂ) (hd : ∑ i, d i • squareCol i = fun ab => u ab.1 * v ab.2) :
    (∀ a b, 2 ≤ a.val → u a * v b = 0) ∨
      ∃ (i : Fin 11) (s : ℂ), (fun ab : Fin 11 × Fin 11 => u ab.1 * v ab.2) = s • squareCol i := by
  obtain ⟨hs, hpad, hcore⟩ := sum_special_shape d hd
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have hva : v a ≠ 0 := by
    intro hz
    apply hv
    funext b
    have he := hs a b
    change u a * v b = u b * v a at he
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  let k := v a / u a
  have hk : k ≠ 0 := div_ne_zero hva ha
  have hvu : ∀ b, v b = k * u b := by
    intro b
    have h := hs a b
    change u a * v b = u b * v a at h
    calc
      v b = (u b * v a) / u a := (eq_div_iff ha).mpr (by simpa [mul_comm] using h)
      _ = k * u b := by dsimp [k]; ring
  let x : Fin 5 → ℂ := fun i => u (big5 i)
  have hp : u = padVector x := by
    funext b
    by_cases h : b.val < 5
    · have hb : big5 (⟨b.val,h⟩ : Fin 5) = b := Fin.ext rfl
      simp [padVector, h, x, hb]
    · rw [padVector, dif_neg h]
      exact (mul_eq_zero.mp (hpad b a (Or.inl (by omega)))).resolve_right hva
  have hpCore : (fun j : Fin 5 × Fin 5 => u (big5 j.1) * v (big5 j.2)) =
      k • coreSquare x := by
    funext ij
    rw [hvu]
    simp [coreSquare, x, mul_left_comm]
  rw [hpCore, map_smul, smul_eq_zero] at hcore
  have hq := hcore.resolve_left hk
  rw [coreEquations_square] at hq
  obtain hline | ⟨i,s,hi⟩ := special_classify x
    (congrFun hq 0) (congrFun hq 1) (congrFun hq 2) (congrFun hq 3)
  · left
    intro a b ha
    have hxa : u a = 0 := by
      rw [hp, padVector]
      split
      next halt =>
        have ha' : a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
        rcases ha' with h | h | h
        · rw [show (⟨a.val,halt⟩ : Fin 5) = 2 from Fin.ext h]; exact hline.1
        · rw [show (⟨a.val,halt⟩ : Fin 5) = 3 from Fin.ext h]; exact hline.2.1
        · rw [show (⟨a.val,halt⟩ : Fin 5) = 4 from Fin.ext h]; exact hline.2.2
      next => rfl
    rw [hxa, zero_mul]
  · right
    refine ⟨i,k*s^2,?_⟩
    have hup (b : Fin 11) : u b = s * padVector (smallVectors ℂ i) b := by
      rw [hp, hi]
      by_cases h : b.val < 5 <;> simp [padVector, h]
    funext ⟨a,b⟩
    simp only [hvu, squareCol, pad_square, Pi.smul_apply, smul_eq_mul]
    rw [hup a, hup b]
    ring

private theorem special_fiber_vertices {t : Fin 11 → Projective SpecialIndex}
    (ht : t ∈ secantFiber (segre 10 10 10) 11 specPoint) (i : Fin 11) :
    (∀ j : SpecialIndex, 2 ≤ j.1.val → (t i).rep j = 0) ∨
      ∃ (s : Fin 11) (w : Fin 11 → ℂ),
        (t i).rep = fun j => squareCol s (j.1,j.2.1) * w j.2.2 := by
  obtain ⟨u,v,w,h⟩ := segre_vertices ht i
  change (t i).rep = tensor u v w at h
  have hx (hu : u = 0 ∨ v = 0 ∨ w = 0) : False := by
    apply (t i).rep_nonzero
    rw [h]
    funext j
    rcases hu with h | h | h <;> simp [h, tensor]
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! he
    exact hx (Or.inr (Or.inr (funext he)))
  obtain ⟨d,hd⟩ := segre_flatten_recovery ht pivotRows specPivot_ne i k
  obtain ⟨e,he,hep⟩ := rep_eq_smul specVector specVector_ne
  have hep' : specPoint.rep = e • specVector := hep
  have H : (∑ l : Fin 11, (d l * e / w k) • squareCol l) = fun ab => u ab.1 * v ab.2 := by
    funext j
    have hj := hd j
    rw [h, hep'] at hj
    simp only [slice, tensor, specVector, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hm : (∑ l, d l * (e * squareCol l j)) = ∑ l, (d l * e) * squareCol l j := by
      simp only [mul_assoc]
    rw [hm] at hj
    apply (mul_right_cancel₀ hk)
    rw [Finset.sum_mul, hj]
    apply Finset.sum_congr rfl
    intro l _
    field_simp
  rcases rankOne_special_classify u v (fun h => hx (Or.inl h))
      (fun h => hx (Or.inr (Or.inl h))) _ H with hl | ⟨s,d,hs⟩
  · left
    intro j hj
    simp [h, tensor, hl _ _ hj]
  · right
    refine ⟨s,d • w,?_⟩
    funext j
    have hr := congrFun hs (j.1,j.2.1)
    change u j.1 * v j.2.1 = d * squareCol s (j.1,j.2.1) at hr
    rw [h, tensor, hr]
    simp [mul_left_comm, mul_assoc]

private theorem incidenceLinearClosed {I : Type} {r : ℕ}
    (i : Option (Fin r)) (x y : I) (a b : ℂ) :
    IsClosed[incidenceZariski I r]
      {z | a * (incEncode z i).rep x + b * (incEncode z i).rep y = 0} := by
  apply incidenceClosed _
    (MvPolynomial.C a * MvPolynomial.X (i,x) + MvPolynomial.C b * MvPolynomial.X (i,y))
  intro v
  obtain ⟨d, hd, hr⟩ := rep_eq_smul (v i).val (v i).property
  have he : (incEncode (incDecode (liftProduct v)) i).rep = d • (v i).val := by
    cases i <;> exact hr
  change a * (incEncode (incDecode (liftProduct v)) i).rep x +
     b * (incEncode (incDecode (liftProduct v)) i).rep y = 0 ↔ _
  rw [he]
  simp only [Pi.smul_apply, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, flattenReps]
  rw [show a * (d * (v i).val x) + b * (d * (v i).val y) =
    d * (a * (v i).val x + b * (v i).val y) by ring, mul_eq_zero, or_iff_right hd]

private theorem proportional_of_cross {I : Type} {v w : I → ℂ} (hw : w ≠ 0)
    (h : ∀ i j, w i * v j = w j * v i) : ∃ d : ℂ, v = d • w := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  refine ⟨v i / w i, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hi]
  simpa [mul_comm] using h i j

private theorem squareCol_independent : LinearIndependent ℂ squareCol := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro x y h
  apply Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero specialMatrix_det)
  rw [← squareCol_pivot]
  funext i
  simpa [coordinateMatrix, Matrix.mulVec, dotProduct, mul_comm, Fintype.linearCombination_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h (pivotRows i)

private abbrev SpecialInc := IncidencePoint SpecialIndex 11

private def lineBad (i : Fin 11) : Set SpecialInc :=
  {z | ∀ j : SpecialIndex, 2 ≤ j.1.val → (z.1 i).rep j = 0}

private def directionSet (i j : Fin 11) : Set SpecialInc :=
  {z | ∀ (k : Fin 11) (a b : Fin 11 × Fin 11),
    squareCol j a * slice (z.1 i).rep k b = squareCol j b * slice (z.1 i).rep k a}

private theorem lineBad_closed (i : Fin 11) :
    IsClosed[incidenceZariski SpecialIndex 11] (lineBad i) := by
  letI := incidenceZariski SpecialIndex 11
  have he : lineBad i =
      ⋂ j : {j : SpecialIndex // 2 ≤ j.1.val}, {z | (z.1 i).rep j.val = 0} := by
    ext z
    simp only [lineBad, mem_setOf_eq, mem_iInter, Subtype.forall]
  rw [he]
  exact isClosed_iInter fun j => by
    simpa [incEncode] using incidenceLinearClosed (r := 11) (some i) j.val j.val 1 0

private theorem directionSet_closed (i j : Fin 11) :
    IsClosed[incidenceZariski SpecialIndex 11] (directionSet i j) := by
  letI := incidenceZariski SpecialIndex 11
  have he : directionSet i j = ⋂ k : Fin 11, ⋂ a : Fin 11 × Fin 11, ⋂ b : Fin 11 × Fin 11,
      {z | squareCol j a * slice (z.1 i).rep k b = squareCol j b * slice (z.1 i).rep k a} := by
    ext z
    simp only [directionSet, mem_setOf_eq, mem_iInter]
  rw [he]
  refine isClosed_iInter fun k => isClosed_iInter fun a => isClosed_iInter fun b => ?_
  simpa [incEncode, slice, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using
    incidenceLinearClosed (r := 11) (some i)
      ((b.1,b.2,k) : SpecialIndex) ((a.1,a.2,k) : SpecialIndex)
      (squareCol j a) (-squareCol j b)

private def specialNeighborhood : Set SpecialInc :=
  (⋂ i, (lineBad i)ᶜ) ∩
    (⋂ i, ⋂ j : {j : Fin 11 // j ≠ i}, (directionSet i j.val)ᶜ) ∩
    {z | (coordinateMatrix (fun i => (z.1 i).rep) diagRow).det = 0}ᶜ

private theorem specialNeighborhood_open :
    IsOpen[incidenceZariski SpecialIndex 11] specialNeighborhood := by
  classical
  letI := incidenceZariski SpecialIndex 11
  have h1 : IsOpen (⋂ i : Fin 11, (lineBad i)ᶜ) :=
    isOpen_iInter_of_finite (fun i => (lineBad_closed i).isOpen_compl)
  have h2 (i : Fin 11) : IsOpen (⋂ j : {j : Fin 11 // j ≠ i}, (directionSet i j.val)ᶜ) :=
    isOpen_iInter_of_finite (fun (j : {j : Fin 11 // j ≠ i}) => (directionSet_closed i j.val).isOpen_compl)
  have h3 : IsOpen {z : SpecialInc | (coordinateMatrix (fun i => (z.1 i).rep) diagRow).det = 0}ᶜ :=
    (incidenceDetClosed (fun i => some i) (fun i _ => diagRow i)).isOpen_compl
  exact (h1.inter (isOpen_iInter_of_finite h2)).inter h3

private theorem spec_in_neighborhood : (specTuple,specPoint) ∈ specialNeighborhood := by
  have hi : ∀ i j, specTerm i j = squareCol i (j.1,j.2.1) * indicator i j.2.2 := by
    intro i j
    simp [specTerm, tensor, squareCol, pad_square]
  choose d hd hr using fun i => rep_eq_smul (specTerm i) (specTerm_ne i)
  have hrep i : (specTuple i).rep = d i • specTerm i := hr i
  refine ⟨⟨mem_iInter.mpr (fun i h => ?_), mem_iInter.mpr (fun i => mem_iInter.mpr
      (fun ⟨j,hj⟩ h => ?_))⟩, diagPivot_ne⟩
  · have hz := h (diagRow i) (specialSpot_ge i)
    rw [hrep i, Pi.smul_apply, smul_eq_mul, hi] at hz
    simp [diagRow, indicator, squareCol, pad_square, padVector_big, hd i, specialSpot_ne i] at hz
  · have H : ∀ a b, squareCol j a * squareCol i b = squareCol j b * squareCol i a := by
      intro a b
      have hh := h i a b
      change squareCol j a * slice (specTuple i).rep i b =
        squareCol j b * slice (specTuple i).rep i a at hh
      rw [hrep i] at hh
      simp [slice, hi, indicator, mul_left_comm] at hh
      exact hh.resolve_right (hd i)
    have hn : squareCol j ≠ 0 := squareCol_independent.ne_zero j
    obtain ⟨e,he⟩ := proportional_of_cross hn H
    have hji : i ∉ ({j} : Set (Fin 11)) := by simpa using Ne.symm hj
    apply squareCol_independent.notMem_span_image hji
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl, rfl⟩)

private theorem projective_eq_of_rep_smul {I : Type} {v w : Projective I}
    {d : ℂ} (h : v.rep = d • w.rep) : v = w := by
  rw [← Projectivization.mk_rep v, ← Projectivization.mk_rep w]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨d,h.symm⟩

private theorem special_unique {t : Fin 11 → Projective SpecialIndex}
    (ht : t ∈ secantFiber (segre 10 10 10) 11 specPoint)
    (hn : (t,specPoint) ∈ specialNeighborhood) : t = specTuple := by
  have hs (i : Fin 11) : ∃ w : Fin 11 → ℂ,
      (t i).rep = fun j => squareCol i (j.1,j.2.1) * w j.2.2 := by
    rcases special_fiber_vertices ht i with h | ⟨s,w,h⟩
    · exact ((mem_iInter.mp hn.1.1 i) h).elim
    by_cases e : s = i
    · exact ⟨w,e ▸ h⟩
    exfalso
    apply mem_iInter.mp (mem_iInter.mp hn.1.2 i) ⟨s,e⟩
    intro k a b
    change squareCol s a * (t i).rep (b.1,b.2,k) =
      squareCol s b * (t i).rep (a.1,a.2,k)
    rw [h]
    ring
  choose w hw using hs
  obtain ⟨b,hb⟩ := abstract_span_recovery ht diagRow hn.2
  obtain ⟨d,hd,hr⟩ := rep_eq_smul specVector specVector_ne
  have hr' : specPoint.rep = d • specVector := hr
  have H (k : Fin 11) : ∑ i : Fin 11, (b i * w i k) • squareCol i = d • squareCol k := by
    funext j
    have hj := hb (j.1,j.2,k)
    change specPoint.rep (j.1,j.2,k) = _ at hj
    rw [hr'] at hj
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, specVector] at hj ⊢
    rw [hj]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have Hc (k : Fin 11) : (fun i : Fin 11 => b i * w i k) = d • indicator k := by
    apply (linearIndependent_iff_injective_fintypeLinearCombination.mp squareCol_independent)
    simp only [Fintype.linearCombination_apply]
    rw [H]
    simp [indicator, ite_smul]
  funext i
  have hbi : b i ≠ 0 := by
    intro h
    have hh := congrFun (Hc i) i
    exact hd (by simpa [h, indicator] using hh.symm)
  have hwi (k : Fin 11) : w i k = (d / b i) * indicator i k := by
    have hh := congrFun (Hc k) i
    refine (mul_left_cancel₀ hbi) ?_
    rw [hh]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ hbi]
    simp [indicator, eq_comm]
  obtain ⟨di,hdi,hri⟩ := rep_eq_smul (specTerm i) (specTerm_ne i)
  apply projective_eq_of_rep_smul (d := d / b i / di)
  change (t i).rep = (d / b i / di) • (specTuple i).rep
  change (specTuple i).rep = di • specTerm i at hri
  rw [hri, smul_smul, div_mul_cancel₀ _ hdi]
  funext j
  rw [hw]
  dsimp only
  rw [hwi]
  simp only [specTerm, tensor, squareCol, pad_square, Pi.smul_apply, smul_eq_mul]
  ring

private abbrev SpecFiber := secantFiber (segre 10 10 10) 11 specPoint

private noncomputable def specFiberTopology : TopologicalSpace SpecFiber :=
  TopologicalSpace.induced (fun t : SpecFiber => (t.val, specPoint))
    (incidenceZariski SpecialIndex 11)

private noncomputable def isolatedTuple : SpecFiber := ⟨specTuple,specFiber_mem⟩

private theorem isolatedTuple_open : IsOpen[specFiberTopology] ({isolatedTuple} : Set SpecFiber) := by
  letI := specFiberTopology
  letI := incidenceZariski SpecialIndex 11
  have h : (fun t : SpecFiber => (t.val,specPoint)) ⁻¹' specialNeighborhood = {isolatedTuple} := by
    ext t
    constructor
    · intro ht
      exact mem_singleton_iff.mpr (Subtype.ext (special_unique t.property ht))
    · rintro (rfl : t = isolatedTuple)
      exact spec_in_neighborhood
  rw [← h]
  exact specialNeighborhood_open.preimage continuous_induced_dom

private theorem specFiber_singleton_closed (t : SpecFiber) :
    IsClosed[specFiberTopology] ({t} : Set SpecFiber) := by
  letI := specFiberTopology
  letI := incidenceZariski SpecialIndex 11
  let cross (i : Fin 11) (x y : SpecialIndex) : Set SpecialInc :=
    {z | (t.val i).rep x * (z.1 i).rep y = (t.val i).rep y * (z.1 i).rep x}
  have hc (i : Fin 11) (x y : SpecialIndex) : IsClosed (cross i x y) := by
    simpa [cross, incEncode, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using
      incidenceLinearClosed (r := 11) (some i) y x ((t.val i).rep x) (-(t.val i).rep y)
  have he : (fun u : SpecFiber => (u.val,specPoint)) ⁻¹' (⋂ i, ⋂ x, ⋂ y, cross i x y) = {t} := by
    ext u
    simp only [mem_preimage, mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      funext i
      obtain ⟨d,hd⟩ := proportional_of_cross (t.val i).rep_nonzero (h i)
      exact projective_eq_of_rep_smul hd
    · rintro rfl i x y
      exact mul_comm _ _
  rw [← he]
  exact (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
    hc i x y).preimage continuous_induced_dom

private theorem isolatedTuple_component :
    letI := specFiberTopology
    ({isolatedTuple} : Set SpecFiber) ∈ irreducibleComponents SpecFiber := by
  letI := specFiberTopology
  refine ⟨isIrreducible_singleton, ?_⟩
  intro C hC hsub
  intro x hx
  by_contra hxt
  have h1 : (C ∩ {isolatedTuple}).Nonempty :=
    ⟨isolatedTuple, hsub (by simp), by simp⟩
  have h2 : (C ∩ {isolatedTuple}ᶜ).Nonempty := ⟨x,hx,hxt⟩
  obtain ⟨y,hy⟩ := hC.2 _ _ isolatedTuple_open (specFiber_singleton_closed _).isOpen_compl h1 h2
  exact hy.2.2 hy.2.1

private def lineVector {R : Type} [Zero R] [One R] (s : R) : Fin 5 → R :=
  ![1,s,0,0,0]

private abbrev LinePolynomial := MvPolynomial Unit ℂ

private noncomputable def coeffPoly (i : Fin 11) : LinePolynomial :=
  ∑ j, MvPolynomial.C ((specialMatrix ℂ)⁻¹ i j) *
    lineVector (MvPolynomial.X ()) (specialRows j).1 *
      lineVector (MvPolynomial.X ()) (specialRows j).2

private theorem eval_lineVector (v : Unit → ℂ) (j : Fin 5) :
    MvPolynomial.eval v (lineVector (MvPolynomial.X ()) j) = lineVector (v ()) j := by
  fin_cases j <;> simp [lineVector, Matrix.cons_val_succ]

private theorem coeffPoly_eval (v : Unit → ℂ) (i : Fin 11) :
    MvPolynomial.eval v (coeffPoly i) = coreCoefficients (coreSquare (lineVector (v ()))) i := by
  simp [coeffPoly, coreCoefficients, coreSquare, Matrix.mulVec, dotProduct, eval_lineVector, mul_assoc]

private theorem line_expansion (v : Unit → ℂ) (j : Fin 11 × Fin 11) :
    ∑ i, MvPolynomial.eval v (coeffPoly i) * squareCol i j =
      padVector (lineVector (v ())) j.1 * padVector (lineVector (v ())) j.2 := by
  have he : coreEquations (coreSquare (lineVector (v ()))) = 0 := by
    rw [coreEquations_square]
    funext k
    fin_cases k <;> simp [coreProducts, lineVector, Matrix.cons_val_succ]
  have h := congrFun (pad_expansion _ (fun a b => mul_comm _ _) he) j
  rw [pad_square] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, squareCol, coeffPoly_eval] using h

private theorem coeffPoly_nonzero_at_zero :
    ∃ k, MvPolynomial.eval (0 : Unit → ℂ) (coeffPoly k) ≠ 0 := by
  by_contra! h
  have he := line_expansion (0 : Unit → ℂ) (big5 0,big5 0)
  simp only [h, zero_mul, Finset.sum_const_zero, padVector_big] at he
  norm_num [lineVector] at he

private def familyDomain (k : Fin 11) : Set (Unit → ℂ) :=
  {v | MvPolynomial.eval v (coeffPoly k) ≠ 0}

private noncomputable def familyTermPoly (k i : Fin 11) (j : SpecialIndex) :
    LinePolynomial :=
  if i = k then
    padVector (lineVector (MvPolynomial.X ())) j.1 *
      padVector (lineVector (MvPolynomial.X ())) j.2.1 * MvPolynomial.C (indicator k j.2.2)
  else MvPolynomial.C (squareCol i (j.1,j.2.1)) *
    (coeffPoly k * MvPolynomial.C (indicator i j.2.2) -
      coeffPoly i * MvPolynomial.C (indicator k j.2.2))

private noncomputable def familyTerm (k : Fin 11) (v : Unit → ℂ) (i : Fin 11) :
    SpecialIndex → ℂ :=
  fun j => MvPolynomial.eval v (familyTermPoly k i j)

private theorem eval_pad_line (v : Unit → ℂ) (i : Fin 11) :
    MvPolynomial.eval v (padVector (lineVector (MvPolynomial.X ())) i) =
      padVector (lineVector (v ())) i := by
  by_cases hi : i.val < 5 <;> simp [padVector, hi, eval_lineVector]

private theorem familyTerm_self (k : Fin 11) (v : Unit → ℂ) :
    familyTerm k v k =
      tensor (padVector (lineVector (v ()))) (padVector (lineVector (v ()))) (indicator k) := by
  funext j
  simp [familyTerm, familyTermPoly, tensor, eval_pad_line]

private theorem familyTerm_other {k i : Fin 11} (h : i ≠ k) (v : Unit → ℂ) :
    familyTerm k v i = tensor (padVector (smallVectors ℂ i)) (padVector (smallVectors ℂ i))
      (fun l => MvPolynomial.eval v (coeffPoly k) * indicator i l -
        MvPolynomial.eval v (coeffPoly i) * indicator k l) := by
  funext j
  simp [familyTerm, familyTermPoly, h, tensor, squareCol, pad_square]

private theorem familyTerm_ne {k : Fin 11} (v : familyDomain k) (i : Fin 11) :
    familyTerm k v.val i ≠ 0 := by
  intro h
  by_cases hi : i = k
  · subst i
    have hh := congrFun h ((big5 0,big5 0,k) : SpecialIndex)
    rw [familyTerm_self] at hh
    simp only [tensor, padVector_big] at hh
    simp [lineVector, indicator] at hh
  · have hh := congrFun h (diagRow i)
    rw [familyTerm_other hi] at hh
    simp [diagRow, tensor, padVector_big, indicator, hi, specialSpot_ne] at hh
    exact v.property hh

private theorem familyTerm_sum (k : Fin 11) (v : Unit → ℂ) :
    ∑ i, familyTerm k v i = MvPolynomial.eval v (coeffPoly k) • specVector := by
  funext j
  rw [Finset.sum_apply]
  have hterm (i : Fin 11) : familyTerm k v i j =
      MvPolynomial.eval v (coeffPoly k) * specTerm i j +
      (if i = k then 1 else 0) *
        (padVector (lineVector (v ())) j.1 * padVector (lineVector (v ())) j.2.1) * indicator k j.2.2 -
      MvPolynomial.eval v (coeffPoly i) * squareCol i (j.1,j.2.1) * indicator k j.2.2 := by
    by_cases hi : i = k
    · subst i
      rw [familyTerm_self]
      simp only [if_true, tensor, specTerm, squareCol, pad_square]
      ring
    · rw [familyTerm_other hi]
      simp only [hi, if_false, tensor, specTerm, squareCol, pad_square]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), line_expansion]
  simp only [← Finset.sum_apply, sum_specTerm, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]

private noncomputable def familyTuple {k : Fin 11} (v : familyDomain k) :
    Fin 11 → Projective SpecialIndex :=
  fun i => Projectivization.mk ℂ _ (familyTerm_ne v i)

private theorem family_mem {k : Fin 11} (v : familyDomain k) :
    familyTuple v ∈ SpecFiber := by
  letI := incidenceZariski SpecialIndex 11
  apply subset_closure
  refine raw_of_sum (fun i => ?_) specVector specVector_ne rfl
    (familyTerm k v.val) (familyTerm_ne v) (fun _ => rfl)
    (fun _ => (MvPolynomial.eval v.val (coeffPoly k))⁻¹) ?_
  · by_cases hi : i = k
    · subst i
      unfold familyTuple
      have hn := (familyTerm_self k v.val) ▸ familyTerm_ne v k
      exact (mk_congr (hw := hn) (familyTerm_self k v.val)).symm ▸ mk_segre hn
    · have h := familyTerm_other hi v.val
      unfold familyTuple
      have hn := h ▸ familyTerm_ne v i
      exact (mk_congr (hw := hn) h).symm ▸ mk_segre hn
  · rw [← Finset.smul_sum, familyTerm_sum, smul_smul,
      inv_mul_cancel₀ v.property, one_smul]

private noncomputable def familyMap {k : Fin 11} (v : familyDomain k) : SpecFiber :=
  ⟨familyTuple v,family_mem v⟩

private theorem family_continuous (k : Fin 11) :
    letI := affineZariski Unit
    Continuous[_,specFiberTopology] (familyMap (k := k)) := by
  letI := affineZariski Unit
  letI := specFiberTopology
  letI := incidenceZariski SpecialIndex 11
  letI := projectiveProductZariski (Option (Fin 11)) SpecialIndex
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  let f (v : familyDomain k) (i : Option (Fin 11)) : Rep SpecialIndex :=
    i.elim ⟨specVector,specVector_ne⟩ (fun j => ⟨familyTerm k v.val j,familyTerm_ne v j⟩)
  have h := continuous_liftProduct f ?_
  · convert h using 1
    funext v i
    cases i <;> rfl
  · letI := affineZariski (Option (Fin 11) × SpecialIndex)
    have hc : Continuous (Subtype.val : familyDomain k → Unit → ℂ) := continuous_subtype_val
    have h' := (polyContinuous (fun ij : Option (Fin 11) × SpecialIndex =>
      ij.1.elim (MvPolynomial.C (specVector ij.2)) (fun i => familyTermPoly k i ij.2))).comp
        hc
    convert h' using 1
    funext v ⟨i,j⟩
    cases i <;> simp [f, Function.comp_def, flattenReps, familyTerm]

private theorem family_injective (k : Fin 11) : Function.Injective (familyMap (k := k)) := by
  intro v w h
  have he := congrArg (fun u : SpecFiber => u.val k) h
  change Projectivization.mk ℂ _ (familyTerm_ne v k) =
    Projectivization.mk ℂ _ (familyTerm_ne w k) at he
  obtain ⟨d,hd⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  have h0 := congrFun hd ((big5 0,big5 0,k) : SpecialIndex)
  have h1 := congrFun hd ((big5 0,big5 1,k) : SpecialIndex)
  simp only [familyTerm_self, Pi.smul_apply, smul_eq_mul, tensor, padVector_big] at h0 h1
  simp [indicator, lineVector] at h0 h1
  subst d
  apply Subtype.ext
  funext u
  cases u
  simpa using h1.symm

private theorem family_two_points (k : Fin 11)
    (hk : MvPolynomial.eval (0 : Unit → ℂ) (coeffPoly k) ≠ 0) :
    ∃ v : familyDomain k, v.val () ≠ 0 := by
  have hc : coeffPoly k ≠ 0 := fun h => hk (by simp [h])
  have hprod : coeffPoly k * MvPolynomial.X () ≠ 0 := mul_ne_zero hc (MvPolynomial.X_ne_zero _)
  have h : ∃ v : Unit → ℂ, MvPolynomial.eval v (coeffPoly k * MvPolynomial.X ()) ≠ 0 := by
    by_contra! H
    exact hprod (MvPolynomial.funext (fun v => by simpa using H v))
  obtain ⟨v,hv⟩ := h
  rw [map_mul, MvPolynomial.eval_X] at hv
  exact ⟨⟨v,left_ne_zero_of_mul hv⟩,right_ne_zero_of_mul hv⟩

private theorem positive_component :
    letI := specFiberTopology
    ∃ C ∈ irreducibleComponents SpecFiber, 0 < topologicalKrullDim C := by
  letI := specFiberTopology
  letI := affineZariski Unit
  obtain ⟨k,hk⟩ := coeffPoly_nonzero_at_zero
  let z : familyDomain k := ⟨0,hk⟩
  have hD : IsIrreducible (familyDomain k) :=
    affine_open_irreducible (affineOpen (coeffPoly k)) ⟨0,hk⟩
  letI : IrreducibleSpace (familyDomain k) := isIrreducible_iff_irreducibleSpace.mp hD
  have hR : IsIrreducible (Set.range (familyMap (k := k))) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (family_continuous k).continuousOn
  obtain ⟨C,hC,hCR⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hR
  refine ⟨C,hC,?_⟩
  have hirr : IsIrreducible C := hC.1
  letI : IrreducibleSpace C := isIrreducible_iff_irreducibleSpace.mp hirr
  letI : T1Space SpecFiber := ⟨specFiber_singleton_closed⟩
  obtain ⟨v,hv⟩ := family_two_points k hk
  let a : C := ⟨familyMap z,hCR ⟨z,rfl⟩⟩
  let b : C := ⟨familyMap v,hCR ⟨v,rfl⟩⟩
  have hab : b ≠ a := fun h => hv (congrArg (fun x : familyDomain k => x.val ()) (family_injective k (congrArg Subtype.val h)))
  let S : TopologicalSpace.IrreducibleCloseds C := ⟨{a},isIrreducible_singleton,isClosed_singleton⟩
  let T : TopologicalSpace.IrreducibleCloseds C :=
    ⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  apply lt_of_not_ge
  intro h
  have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp h S
  have hle : S ≤ T := subset_univ _
  have hba : b ∈ ({a} : Set C) := hmax hle (mem_univ b)
  exact hab (mem_singleton_iff.mp hba)

private theorem special_mixed :
    hasMixedFiberComponents (segre 10 10 10) 11 specPoint := by
  letI := specFiberTopology
  obtain ⟨C,hC,hpos⟩ := positive_component
  exact ⟨isolatedTuple,C,isolatedTuple_component,isolatedTuple_open,hC,hpos⟩

private theorem special_actual : specPoint ∈ actualSecant (segre 10 10 10) 11 :=
  ⟨(specTuple,specPoint),specFiber_mem,rfl⟩

private abbrev Axis := Fin 11

private def axisCoord (m : Fin 3) (i j k : Axis) : SpecialIndex :=
  if m = 0 then (i,j,k) else if m = 1 then (k,i,j) else (j,k,i)

private def axisFactor {R : Type} (m : Fin 3) (u v w : Axis → R) : Axis → R :=
  if m = 0 then u else if m = 1 then v else w

private theorem axis_tensor {R : Type} [CommSemigroup R]
    (m : Fin 3) (u v w : Axis → R) (i j k : Axis) :
    tensor u v w (axisCoord m i j k) =
      axisFactor m u v w i * axisFactor (m+1) u v w j * axisFactor (m+2) u v w k := by
  fin_cases m <;> simp [axisCoord, axisFactor, tensor, mul_comm, mul_left_comm, mul_assoc]

private theorem axis_diag {m : Fin 3} {i j k : Axis} :
    ((axisCoord m i j k).1 = (axisCoord m i j k).2.1 ∧
      (axisCoord m i j k).2.1 = (axisCoord m i j k).2.2) ↔ i = j ∧ j = k := by
  fin_cases m <;> simp [axisCoord] <;> grind

private def modeMat {R : Type} [CommRing R] (m : Fin 3) (f : Axis → R)
    (p : SpecialIndex → R) : Matrix Axis Axis R :=
  Matrix.of fun i j => ∑ k, f k * p (axisCoord m i j k)

private def weights {R : Type} [CommRing R] (i : Axis) : R := (i.val : R)

private def modeEnd {R : Type} [CommRing R] (m : Fin 3) (p : SpecialIndex → R) :
    Matrix Axis Axis R :=
  modeMat m weights p * (modeMat m (fun _ => 1) p).adjugate

private def axisColumn {R : Type} (m : Fin 3) (v : SpecialIndex → R)
    (j k : Axis) : Axis → R := fun i => v (axisCoord m i j k)

private theorem map_modeMat {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : Fin 3) (f : Axis → R) (p : SpecialIndex → R) :
    φ.mapMatrix (modeMat m f p) = modeMat m (φ ∘ f) (φ ∘ p) := by
  ext i j
  simp [modeMat, map_sum]

private theorem map_modeEnd {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : Fin 3) (p : SpecialIndex → R) :
    φ.mapMatrix (modeEnd m p) = modeEnd m (φ ∘ p) := by
  rw [modeEnd, map_mul, RingHom.map_adjugate, map_modeMat, map_modeMat]
  simp [modeEnd, Function.comp_def, weights]
  rfl

private theorem modeMat_smul {R : Type} [CommRing R] (m : Fin 3) (f : Axis → R)
    (d : R) (p : SpecialIndex → R) :
    modeMat m f (d • p) = d • modeMat m f p := by
  ext i j
  simp [modeMat, Finset.mul_sum, mul_left_comm]

private theorem modeEnd_smul (m : Fin 3) (d : ℂ) (p : SpecialIndex → ℂ) :
    modeEnd m (d • p) = (d ^ 11) • modeEnd m p := by
  rw [modeEnd, modeMat_smul, modeMat_smul, Matrix.adjugate_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  simp [modeEnd, pow_succ', Fintype.card_fin]

private theorem modeMat_factor (m : Fin 3) (f : Axis → ℂ)
    (p : SpecialIndex → ℂ) (d : Axis → ℂ) (u v w : Axis → Axis → ℂ)
    (h : ∀ j, p j = ∑ l, d l * tensor (u l) (v l) (w l) j) :
    let U : Matrix Axis Axis ℂ := Matrix.of fun i l => axisFactor m (u l) (v l) (w l) i
    let V : Matrix Axis Axis ℂ := Matrix.of fun l j => axisFactor (m+1) (u l) (v l) (w l) j
    let D : Matrix Axis Axis ℂ := diagonal fun l =>
      d l * ∑ k, f k * axisFactor (m+2) (u l) (v l) (w l) k
    modeMat m f p = U * D * V := by
  dsimp only
  ext i j
  rw [Matrix.mul_apply]
  simp only [modeMat, Matrix.of_apply, h, Finset.mul_sum, axis_tensor,
    Matrix.mul_diagonal, diagonal_apply_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem modeEnd_factor (m : Fin 3)
    (p : SpecialIndex → ℂ) (d : Axis → ℂ) (u v w : Axis → Axis → ℂ)
    (h : ∀ j, p j = ∑ l, d l * tensor (u l) (v l) (w l) j) :
    let U : Matrix Axis Axis ℂ := Matrix.of fun i l => axisFactor m (u l) (v l) (w l) i
    ∃ e : Axis → ℂ, modeEnd m p * U = U * diagonal e := by
  dsimp only
  set U : Matrix Axis Axis ℂ := Matrix.of fun i l => axisFactor m (u l) (v l) (w l) i
  set V : Matrix Axis Axis ℂ := Matrix.of fun l j => axisFactor (m+1) (u l) (v l) (w l) j
  let f (g : Axis → ℂ) (l : Axis) := d l * ∑ k, g k * axisFactor (m+2) (u l) (v l) (w l) k
  let D := diagonal (f weights)
  let E := diagonal (f (fun _ => 1))
  have hD : modeMat m weights p = U * D * V := modeMat_factor m weights p d u v w h
  have hE : modeMat m (fun _ => 1) p = U * E * V := modeMat_factor m (fun _ => 1) p d u v w h
  have hh : modeEnd m p * U = U * ((V.det * U.det) • (D * E.adjugate)) := by
    rw [modeEnd, hD, hE, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      (U * D * V) * (V.adjugate * (E.adjugate * U.adjugate)) * U =
          U * D * (V * V.adjugate) * E.adjugate * (U.adjugate * U) := by noncomm_ring
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
        simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]
  rw [hh]
  dsimp only [E,D]
  rw [Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  exact ⟨_,rfl⟩

private def eigenCross {R : Type} [CommRing R] (A : Matrix Axis Axis R)
    (u : Axis → R) (a b : Axis) : R :=
  u a * (A.mulVec u) b - u b * (A.mulVec u) a

private theorem map_eigenCross {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix Axis Axis R) (u : Axis → R) (a b : Axis) :
    φ (eigenCross A u a b) = eigenCross (φ.mapMatrix A) (φ ∘ u) a b := by
  simp [eigenCross, Matrix.mulVec, dotProduct, map_sum, Function.comp_def]

private theorem eigenCross_smul (A : Matrix Axis Axis ℂ) (u : Axis → ℂ)
    (d e : ℂ) (a b : Axis) :
    eigenCross (d • A) (e • u) a b = (d * e^2) * eigenCross A u a b := by
  simp only [eigenCross, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem axisColumn_smul (m : Fin 3) (v : SpecialIndex → ℂ) (d : ℂ)
    (j k : Axis) : axisColumn m (d • v) j k = d • axisColumn m v j k := rfl

private theorem modeEigen_closed (m : Fin 3) (i j k a b : Axis) :
    IsClosed[incidenceZariski SpecialIndex 11] {z : SpecialInc |
      eigenCross (modeEnd m z.2.rep) (axisColumn m (z.1 i).rep j k) a b = 0} := by
  apply incidenceClosed _
    (eigenCross (modeEnd m (fun l => MvPolynomial.X (none,l)))
      (axisColumn m (fun l => MvPolynomial.X (some i,l)) j k) a b)
  intro v
  obtain ⟨d,hd,hp⟩ := rep_eq_smul (v none).val (v none).property
  obtain ⟨e,he,ht⟩ := rep_eq_smul (v (some i)).val (v (some i)).property
  change eigenCross (modeEnd m (liftProduct v none).rep)
    (axisColumn m (liftProduct v (some i)).rep j k) a b = 0 ↔ _
  change (liftProduct v none).rep = _ at hp
  change (liftProduct v (some i)).rep = _ at ht
  rw [hp,ht, modeEnd_smul, axisColumn_smul, eigenCross_smul, mul_eq_zero, or_iff_right]
  · rw [map_eigenCross, map_modeEnd]
    simp only [Function.comp_def, MvPolynomial.eval_X, flattenReps, axisColumn]
    rfl
  · exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ he)

private theorem raw_modeEigen (m : Fin 3) (i j k : Axis) {z : SpecialInc}
    (hz : z ∈ rawIncidence (segre 10 10 10) 11) :
    ∃ e : ℂ, (modeEnd m z.2.rep).mulVec (axisColumn m (z.1 i).rep j k) =
      e • axisColumn m (z.1 i).rep j k := by
  obtain ⟨d,hd⟩ := raw_sum hz
  choose u v w h using hz.1
  have hrep (l : Axis) : (z.1 l).rep = tensor (u l) (v l) (w l) := h l
  have hp : ∀ j, z.2.rep j = ∑ l, d l * tensor (u l) (v l) (w l) j := by
    simpa only [hrep] using hd
  obtain ⟨e,he⟩ := modeEnd_factor m z.2.rep d u v w hp
  let x := axisFactor m (u i) (v i) (w i)
  have hv : (modeEnd m z.2.rep).mulVec x = e i • x := by
    funext a
    have hh := congrArg (fun M : Matrix Axis Axis ℂ => M a i) he
    change (modeEnd m z.2.rep * Matrix.of _ : Matrix Axis Axis ℂ) a i =
      (Matrix.of _ * Matrix.diagonal e : Matrix Axis Axis ℂ) a i at hh
    rw [Matrix.mul_diagonal] at hh
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x, mul_comm] using hh
  have hx : axisColumn m (z.1 i).rep j k =
      (axisFactor (m+1) (u i) (v i) (w i) j * axisFactor (m+2) (u i) (v i) (w i) k) • x := by
    funext a
    simp [axisColumn, hrep, axis_tensor, x, mul_left_comm, mul_comm, mul_assoc]
  exact ⟨e i, by rw [hx, Matrix.mulVec_smul, hv, smul_comm]⟩

private theorem closure_modeEigen (m : Fin 3) (i j k a b : Axis) {z : SpecialInc}
    (hz : z ∈ abstractSecant (segre 10 10 10) 11) :
    eigenCross (modeEnd m z.2.rep) (axisColumn m (z.1 i).rep j k) a b = 0 := by
  letI := incidenceZariski SpecialIndex 11
  apply (modeEigen_closed m i j k a b).closure_subset
  refine closure_mono ?_ hz
  intro y hy
  obtain ⟨e,he⟩ := raw_modeEigen m i j k hy
  change eigenCross (modeEnd m y.2.rep) (axisColumn m (y.1 i).rep j k) a b = _
  simp only [eigenCross, he, Pi.smul_apply, smul_eq_mul]
  ring

private theorem factor_modeEigen (m : Fin 3) (i : Axis) {z : SpecialInc}
    (hz : z ∈ abstractSecant (segre 10 10 10) 11) (u v w : Axis → ℂ)
    (h : (z.1 i).rep = tensor u v w) :
    ∃ e : ℂ, (modeEnd m z.2.rep).mulVec (axisFactor m u v w) = e • axisFactor m u v w := by
  have hN (n : Fin 3) : axisFactor n u v w ≠ 0 := by
    intro hn
    apply (z.1 i).rep_nonzero
    rw [h]
    funext l
    fin_cases n <;> simp_all [tensor, axisFactor]
  obtain ⟨j,hj⟩ : ∃ j, axisFactor (m+1) u v w j ≠ 0 := by
    by_contra! H
    exact hN _ (funext H)
  obtain ⟨k,hk⟩ : ∃ k, axisFactor (m+2) u v w k ≠ 0 := by
    by_contra! H
    exact hN _ (funext H)
  have H (a b : Axis) := closure_modeEigen m i j k a b hz
  have hx : axisColumn m (z.1 i).rep j k =
      (axisFactor (m+1) u v w j * axisFactor (m+2) u v w k) • axisFactor m u v w := by
    funext a
    simp [axisColumn, h, axis_tensor, mul_left_comm, mul_comm, mul_assoc]
  apply proportional_of_cross (hN _)
  intro a b
  have hh := H a b
  rw [hx, ← one_smul ℂ (modeEnd m z.2.rep), eigenCross_smul, one_mul, mul_eq_zero] at hh
  exact sub_eq_zero.mp (hh.resolve_left (pow_ne_zero _ (mul_ne_zero hj hk)))

private def cyclic {R : Type} [CommRing R] (A : Matrix Axis Axis R) :
    Matrix Axis Axis R :=
  Matrix.of fun i j => ∑ k, (A ^ i.val) k j

private theorem map_cyclic {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix Axis Axis R) : φ.mapMatrix (cyclic A) = cyclic (φ.mapMatrix A) := by
  ext i j
  change φ (∑ k, (A ^ i.val) k j) = ∑ k, (φ.mapMatrix A ^ i.val) k j
  rw [map_sum, ← map_pow]
  rfl

private theorem cyclic_smul (d : ℂ) (A : Matrix Axis Axis ℂ) :
    cyclic (d • A) = diagonal (fun i : Axis => d^i.val) * cyclic A := by
  ext i j
  simp [cyclic, Matrix.diagonal_mul, smul_pow, Finset.mul_sum]

private theorem mode_good_open (m : Fin 3) :
    IsOpen[projectiveZariski SpecialIndex]
      {p | (cyclic (modeEnd m p.rep)).det ≠ 0} := by
  letI := projectiveZariski SpecialIndex
  have hclosed : IsClosed {p : Projective SpecialIndex | (cyclic (modeEnd m p.rep)).det = 0} := by
    apply projectiveClosed _ (cyclic (modeEnd m MvPolynomial.X)).det
    intro v hv
    obtain ⟨d,hd,h⟩ := rep_eq_smul v hv
    change (cyclic (modeEnd m (Projectivization.mk ℂ v hv).rep)).det = 0 ↔ _
    rw [h, modeEnd_smul, cyclic_smul, Matrix.det_mul, Matrix.det_diagonal,
      mul_eq_zero, or_iff_right, RingHom.map_det, map_cyclic, map_modeEnd]
    · simp [Function.comp_def]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (pow_ne_zero _ hd))
  simpa only [compl_setOf] using hclosed.isOpen_compl

private theorem pow_mulVec_eigen (A : Matrix Axis Axis ℂ) (u : Axis → ℂ) (e : ℂ)
    (h : A.mulVec u = e • u) (n : ℕ) : (A^n).mulVec u = e^n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih,
      smul_smul, pow_succ']

private theorem cyclic_mulVec_eigen (A : Matrix Axis Axis ℂ) (u : Axis → ℂ) (e : ℂ)
    (h : A.mulVec u = e • u) :
    (cyclic A).mulVec u = (∑ j, u j) • (fun i => e^i.val) := by
  funext i
  simp only [cyclic, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  have hp (k : Axis) := congrFun (pow_mulVec_eigen A u e h i.val) k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hp
  simpa only [hp, ← Finset.mul_sum, mul_comm (e^i.val)] using
    (Finset.sum_mul Finset.univ u (e^i.val)).symm

private noncomputable def eigenDirection (A : Matrix Axis Axis ℂ) (e : ℂ) : Axis → ℂ :=
  (cyclic A)⁻¹.mulVec (fun i => e^i.val)

private theorem normalize_eigen (A : Matrix Axis Axis ℂ)
    (hA : (cyclic A).det ≠ 0) (u : Axis → ℂ) (e : ℂ)
    (h : A.mulVec u = e • u) :
    u = (∑ j, u j) • eigenDirection A e := by
  have he := congrArg (fun v => (cyclic A)⁻¹.mulVec v) (cyclic_mulVec_eigen A u e h)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec,
    Matrix.mulVec_smul] at he
  exact he

private theorem eigen_root (A : Matrix Axis Axis ℂ) (u : Axis → ℂ)
    (hu : u ≠ 0) (e : ℂ) (h : A.mulVec u = e • u) :
    e ∈ A.charpoly.roots.toFinset := by
  classical
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero,
    Polynomial.IsRoot, Matrix.eval_charpoly]
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! H
    exact hu (funext H)
  refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors ?_
    (mem_nonZeroDivisors_of_ne_zero hi)
  rw [Matrix.sub_mulVec, h]
  have hs : Matrix.scalar Axis e = e • (1 : Matrix Axis Axis ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]
  rw [hs, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

private def diagonalTensor : SpecialIndex → ℂ :=
  fun j => if j.1 = j.2.1 ∧ j.2.1 = j.2.2 then 1 else 0

private theorem diagonalTensor_ne : diagonalTensor ≠ 0 := by
  intro h
  have hh := congrFun h ((0,0,0) : SpecialIndex)
  simp [diagonalTensor] at hh

private theorem diagonal_modes (m : Fin 3) (f : Axis → ℂ) :
    modeMat m f diagonalTensor = diagonal f := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [modeMat, diagonalTensor, axis_diag, mul_ite, eq_comm]
  · simp [modeMat, diagonalTensor, axis_diag, h, Matrix.diagonal_apply_ne _ h]

private theorem diagonal_cyclic (m : Fin 3) :
    (cyclic (modeEnd m diagonalTensor)).det ≠ 0 := by
  have he : modeEnd m diagonalTensor = Matrix.diagonal weights := by
    simp [modeEnd, diagonal_modes, Matrix.diagonal_one]
  rw [he, show cyclic (Matrix.diagonal (weights : Axis → ℂ)) = (vandermonde weights)ᵀ by
    ext i j
    simp [cyclic, Matrix.diagonal_pow, Matrix.diagonal_apply, Matrix.vandermonde_apply, eq_comm]]
  rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

private noncomputable def diagonalPoint : Projective SpecialIndex :=
  Projectivization.mk ℂ _ diagonalTensor_ne

private def diagonalTerm (i : Axis) : SpecialIndex → ℂ :=
  tensor (indicator i) (indicator i) (indicator i)

private theorem diagonalTerm_ne (i : Axis) : diagonalTerm i ≠ 0 := by
  intro h
  have hh := congrFun h ((i,i,i) : SpecialIndex)
  simp [diagonalTerm, tensor, indicator] at hh

private theorem diagonal_raw :
    ((fun i => Projectivization.mk ℂ _ (diagonalTerm_ne i)),diagonalPoint) ∈
      rawIncidence (segre 10 10 10) 11 := by
  refine raw_of_sum (fun i => mk_segre (diagonalTerm_ne i)) diagonalTensor diagonalTensor_ne
    rfl diagonalTerm diagonalTerm_ne (fun _ => rfl) (fun _ => 1) ?_
  funext ⟨a,b,c⟩
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl,rfl⟩ := h
    simp [diagonalTerm, diagonalTensor, Finset.sum_apply, tensor, indicator]
  · simp only [one_smul, Finset.sum_apply, diagonalTensor, h, if_false]
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ (a = i ∧ b = i ∧ c = i) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact h ⟨rfl,rfl⟩
    simp only [diagonalTerm, tensor, indicator]
    split_ifs <;> simp_all

private theorem diagonal_good (m : Fin 3) : (cyclic (modeEnd m diagonalPoint.rep)).det ≠ 0 := by
  obtain ⟨u,hu,he⟩ := rep_eq_smul diagonalTensor diagonalTensor_ne
  change diagonalPoint.rep = _ at he
  rw [he, modeEnd_smul, cyclic_smul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (pow_ne_zero _ hu)))
    (diagonal_cyclic m)

private noncomputable def eigenCandidates (p : Projective SpecialIndex) :=
  ∀ m : Fin 3, {e : ℂ // e ∈ (modeEnd m p.rep).charpoly.roots.toFinset}

private noncomputable def candidateTensor (p : Projective SpecialIndex) (e : eigenCandidates p) :
    SpecialIndex → ℂ :=
  tensor (eigenDirection (modeEnd 0 p.rep) (e 0).val)
    (eigenDirection (modeEnd 1 p.rep) (e 1).val)
    (eigenDirection (modeEnd 2 p.rep) (e 2).val)

private noncomputable def candidatePoint (p : Projective SpecialIndex) (e : eigenCandidates p) :
    Projective SpecialIndex := by
  classical
  exact if h : candidateTensor p e ≠ 0 then Projectivization.mk ℂ _ h else specPoint

private theorem generic_fiber_finite {p : Projective SpecialIndex}
    (hp : ∀ m : Fin 3, (cyclic (modeEnd m p.rep)).det ≠ 0) :
    (secantFiber (segre 10 10 10) 11 p).Finite := by
  classical
  letI : Finite (eigenCandidates p) := by
    unfold eigenCandidates
    infer_instance
  have hr : (Set.range (candidatePoint p)).Finite := Set.finite_range _
  refine (Set.Finite.pi' fun _ : Axis => hr).subset ?_
  intro t ht
  intro i
  obtain ⟨u,v,w,h⟩ := segre_vertices ht i
  change (t i).rep = tensor u v w at h
  have hN (m : Fin 3) : axisFactor m u v w ≠ 0 := by
    intro hm
    apply (t i).rep_nonzero
    rw [h]
    funext l
    fin_cases m <;> simp_all [axisFactor, tensor]
  choose e he using fun m => factor_modeEigen m i ht u v w h
  let f : eigenCandidates p := fun m => ⟨e m,eigen_root _ _ (hN m) _ (he m)⟩
  have hf (m : Fin 3) := normalize_eigen _ (hp m) _ _ (he m)
  have hu := hf 0
  have hv := hf 1
  have hw := hf 2
  change u = (∑ j, u j) • _ at hu
  change v = (∑ j, v j) • _ at hv
  change w = (∑ j, w j) • _ at hw
  have htensor : (t i).rep =
      ((∑ j, u j) * (∑ j, v j) * (∑ j, w j)) • candidateTensor p f := by
    rw [h]
    funext l
    conv_lhs =>
      unfold tensor
      rw [congrFun hu l.1, congrFun hv l.2.1, congrFun hw l.2.2]
    simp only [candidateTensor, f, tensor, Pi.smul_apply, smul_eq_mul]
    ring
  have hn : candidateTensor p f ≠ 0 := by
    intro hz
    exact (t i).rep_nonzero (by simp [htensor,hz])
  refine ⟨f,?_⟩
  rw [candidatePoint, dif_pos hn, ← Projectivization.mk_rep (t i)]
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,htensor.symm⟩).symm

private theorem special_generic : genericallyFinite (segre 10 10 10) 11 := by
  letI := incidenceZariski SpecialIndex 11
  letI := projectiveZariski SpecialIndex
  have hh := secant_irreducible (a := 10) (b := 10) (c := 10) (r := 11) ⟨_, diagonal_raw⟩
  letI : IrreducibleSpace (actualSecant (segre 10 10 10) 11) :=
    isIrreducible_iff_irreducibleSpace.mp hh
  let U : Set (actualSecant (segre 10 10 10) 11) :=
    Subtype.val ⁻¹' (⋂ m : Fin 3, {p | (cyclic (modeEnd m p.rep)).det ≠ 0})
  have ho : IsOpen U := (isOpen_iInter_of_finite mode_good_open).preimage continuous_subtype_val
  have hd : diagonalPoint ∈ actualSecant (segre 10 10 10) 11 :=
    ⟨_, subset_closure diagonal_raw, rfl⟩
  have hU : U.Nonempty := ⟨⟨diagonalPoint,hd⟩,mem_iInter.mpr diagonal_good⟩
  exact ⟨U,ho,ho.dense hU,fun p hp => generic_fiber_finite (mem_iInter.mp hp)⟩

end OMA.SecantProof

theorem OMA.solution : type_of% @OMA.S_mo_115639.main := by
  refine ⟨10,10,10,11,by decide,?_,OMA.SecantProof.specPoint,OMA.SecantProof.special_actual,
    OMA.SecantProof.special_mixed⟩
  exact OMA.SecantProof.special_generic
