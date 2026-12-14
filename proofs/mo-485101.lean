import OMAStatements.S_mo_485101

/-
Crux. For every universe u, let A be the rational CDGA with basis 1, x, y, z
in degrees 0, 2, 3, 4. The only nonzero product of positive-degree basis
elements is x * x = z, and d y = z with d 1 = d x = d z = 0.
For every f g : A.carrier →ₐ[ℚ] A.carrier and every H : PathHomotopy f g
with source and target A, one has f x = g x.
-/

open OMA.S_mo_485101
universe u

namespace MO485101Counterexample

-- The parameter c gives the product x * x = c • z in the same graded vector space.
private def V (_c : ℚ) : Type u := ULift.{u} (ℚ × ℚ × ℚ × ℚ)

private instance (c : ℚ) : AddCommGroup (V.{u} c) :=
  inferInstanceAs (AddCommGroup (ULift (ℚ × ℚ × ℚ × ℚ)))

private instance (c : ℚ) : Module ℚ (V.{u} c) :=
  inferInstanceAs (Module ℚ (ULift (ℚ × ℚ × ℚ × ℚ)))

private def vec {c : ℚ} (a b e f : ℚ) : V.{u} c := ⟨(a, b, e, f)⟩
private def c0 {c : ℚ} (a : V c) : ℚ := a.down.1
private def c2 {c : ℚ} (a : V c) : ℚ := a.down.2.1
private def c3 {c : ℚ} (a : V c) : ℚ := a.down.2.2.1
private def c4 {c : ℚ} (a : V c) : ℚ := a.down.2.2.2

private theorem veq {c : ℚ} {a b : V.{u} c} (h0 : c0 a = c0 b) (h2 : c2 a = c2 b)
    (h3 : c3 a = c3 b) (h4 : c4 a = c4 b) : a = b :=
  ULift.ext _ _ (Prod.ext h0 (Prod.ext h2 (Prod.ext h3 h4)))

private instance (c : ℚ) : One (V.{u} c) := ⟨vec 1 0 0 0⟩

private instance (c : ℚ) : Mul (V.{u} c) :=
  ⟨fun a b => vec (c0 a * c0 b) (c0 a * c2 b + c2 a * c0 b)
    (c0 a * c3 b + c3 a * c0 b) (c0 a * c4 b + c4 a * c0 b + c * c2 a * c2 b)⟩

private theorem cmul {c : ℚ} (a b : V c) :
    c0 (a * b) = c0 a * c0 b ∧
    c2 (a * b) = c0 a * c2 b + c2 a * c0 b ∧
    c3 (a * b) = c0 a * c3 b + c3 a * c0 b ∧
    c4 (a * b) = c0 a * c4 b + c4 a * c0 b + c * c2 a * c2 b :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem cadd {c : ℚ} (a b : V c) :
    c0 (a + b) = c0 a + c0 b ∧ c2 (a + b) = c2 a + c2 b ∧
    c3 (a + b) = c3 a + c3 b ∧ c4 (a + b) = c4 a + c4 b :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem csmul {c : ℚ} (k : ℚ) (a : V c) :
    c0 (k • a) = k * c0 a ∧ c2 (k • a) = k * c2 a ∧
    c3 (k • a) = k * c3 a ∧ c4 (k • a) = k * c4 a :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem czero {c : ℚ} :
    c0 (0 : V.{u} c) = 0 ∧ c2 (0 : V.{u} c) = 0 ∧ c3 (0 : V.{u} c) = 0 ∧ c4 (0 : V.{u} c) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem cone {c : ℚ} :
    c0 (1 : V.{u} c) = 1 ∧ c2 (1 : V.{u} c) = 0 ∧ c3 (1 : V.{u} c) = 0 ∧ c4 (1 : V.{u} c) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private instance (c : ℚ) : CommRing (V.{u} c) where
  __ := (inferInstance : AddCommGroup (V c))
  __ := (inferInstance : One (V c))
  __ := (inferInstance : Mul (V c))
  mul_assoc a b e := by
    apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2] <;> ring
  one_mul a := by
    apply veq <;> simp [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (cone.{u} (c := c)).1, (cone.{u} (c := c)).2.1, (cone.{u} (c := c)).2.2.1, (cone.{u} (c := c)).2.2.2]
  mul_one a := by
    apply veq <;> simp [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (cone.{u} (c := c)).1, (cone.{u} (c := c)).2.1, (cone.{u} (c := c)).2.2.1, (cone.{u} (c := c)).2.2.2]
  zero_mul a := by
    apply veq <;> simp [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (czero.{u} (c := c)).1, (czero.{u} (c := c)).2.1, (czero.{u} (c := c)).2.2.1, (czero.{u} (c := c)).2.2.2]
  mul_zero a := by
    apply veq <;> simp [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (czero.{u} (c := c)).1, (czero.{u} (c := c)).2.1, (czero.{u} (c := c)).2.2.1, (czero.{u} (c := c)).2.2.2]
  left_distrib a b e := by
    apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (cadd _ _).1, (cadd _ _).2.1, (cadd _ _).2.2.1,
      (cadd _ _).2.2.2] <;> ring
  right_distrib a b e := by
    apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2, (cadd _ _).1, (cadd _ _).2.1, (cadd _ _).2.2.1,
      (cadd _ _).2.2.2] <;> ring
  mul_comm a b := by
    apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
      (cmul _ _).2.2.2] <;> ring

private instance (c : ℚ) : Algebra ℚ (V.{u} c) :=
  Algebra.ofModule (R := ℚ) (A := V.{u} c)
    (fun k a b => by
      apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
        (cmul _ _).2.2.2, (csmul _ _).1, (csmul _ _).2.1, (csmul _ _).2.2.1,
        (csmul _ _).2.2.2] <;> ring)

    (fun k a b => by
      apply veq <;> simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1,
        (cmul _ _).2.2.2, (csmul _ _).1, (csmul _ _).2.1, (csmul _ _).2.2.1,
        (csmul _ _).2.2.2] <;> ring)

private def grade (c : ℚ) (n : ℕ) : Submodule ℚ (V.{u} c) where
  carrier := {a | (n ≠ 0 → c0 a = 0) ∧ (n ≠ 2 → c2 a = 0) ∧
    (n ≠ 3 → c3 a = 0) ∧ (n ≠ 4 → c4 a = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha0, ha2, ha3, ha4⟩ ⟨hb0, hb2, hb3, hb4⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals simp [(cadd a b).1, (cadd a b).2.1, (cadd a b).2.2.1,
      (cadd a b).2.2.2, ha0, ha2, ha3, ha4, hb0, hb2, hb3, hb4, h]
  smul_mem' := by
    rintro k a ⟨ha0, ha2, ha3, ha4⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals simp [(csmul k a).1, (csmul k a).2.1, (csmul k a).2.2.1,
      (csmul k a).2.2.2, ha0, ha2, ha3, ha4, h]

private theorem grade_iff {c : ℚ} {n : ℕ} {a : V c} :
    a ∈ grade c n ↔ (n ≠ 0 → c0 a = 0) ∧ (n ≠ 2 → c2 a = 0) ∧
      (n ≠ 3 → c3 a = 0) ∧ (n ≠ 4 → c4 a = 0) := Iff.rfl

private def c0Lin (c : ℚ) : V.{u} c →ₗ[ℚ] ℚ :=
  ⟨⟨c0, fun a b => (cadd a b).1⟩, fun k a => (csmul k a).1⟩

private def c2Lin (c : ℚ) : V.{u} c →ₗ[ℚ] ℚ :=
  ⟨⟨c2, fun a b => (cadd a b).2.1⟩, fun k a => (csmul k a).2.1⟩

private def c3Lin (c : ℚ) : V.{u} c →ₗ[ℚ] ℚ :=
  ⟨⟨c3, fun a b => (cadd a b).2.2.1⟩, fun k a => (csmul k a).2.2.1⟩

private def c4Lin (c : ℚ) : V.{u} c →ₗ[ℚ] ℚ :=
  ⟨⟨c4, fun a b => (cadd a b).2.2.2⟩, fun k a => (csmul k a).2.2.2⟩

private theorem vanishes_on_other_grades {c : ℚ} (k : ℕ) (l : V.{u} c →ₗ[ℚ] ℚ)
    (h : ∀ n, n ≠ k → grade c n ≤ LinearMap.ker l) :
    (⨆ i : ℕ, ⨆ (_ : i ≠ k), grade c i) ≤ LinearMap.ker l :=
  iSup_le fun n => iSup_le fun hn => h n hn

private theorem grade_internal (c : ℚ) : DirectSum.IsInternal (grade.{u} c) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro a ha hb
    obtain ⟨ha0, ha2, ha3, ha4⟩ := grade_iff.mp ha
    apply veq
    · by_cases hi : i = 0
      · subst i
        exact vanishes_on_other_grades 0 (c0Lin c) (fun n hn _ hz => (grade_iff.mp hz).1 hn) hb
      · exact ha0 hi
    · by_cases hi : i = 2
      · subst i
        exact vanishes_on_other_grades 2 (c2Lin c) (fun n hn _ hz => (grade_iff.mp hz).2.1 hn) hb
      · exact ha2 hi
    · by_cases hi : i = 3
      · subst i
        exact vanishes_on_other_grades 3 (c3Lin c) (fun n hn _ hz => (grade_iff.mp hz).2.2.1 hn) hb
      · exact ha3 hi
    · by_cases hi : i = 4
      · subst i
        exact vanishes_on_other_grades 4 (c4Lin c) (fun n hn _ hz => (grade_iff.mp hz).2.2.2 hn) hb
      · exact ha4 hi
  · apply top_unique
    intro a _
    have h0 : vec (c0 a) 0 0 0 ∈ (⨆ n, grade c n) :=
      le_iSup (grade c) 0 (grade_iff.mpr ⟨fun h => (h rfl).elim, fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩)
    have h2 : vec 0 (c2 a) 0 0 ∈ (⨆ n, grade c n) :=
      le_iSup (grade c) 2 (grade_iff.mpr ⟨fun _ => rfl, fun h => (h rfl).elim,
        fun _ => rfl, fun _ => rfl⟩)
    have h3 : vec 0 0 (c3 a) 0 ∈ (⨆ n, grade c n) :=
      le_iSup (grade c) 3 (grade_iff.mpr ⟨fun _ => rfl, fun _ => rfl,
        fun h => (h rfl).elim, fun _ => rfl⟩)
    have h4 : vec 0 0 0 (c4 a) ∈ (⨆ n, grade c n) :=
      le_iSup (grade c) 4 (grade_iff.mpr ⟨fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun h => (h rfl).elim⟩)
    have hsum := (⨆ n, grade c n : Submodule ℚ (V c)).add_mem
      ((⨆ n, grade c n : Submodule ℚ (V c)).add_mem
        ((⨆ n, grade c n : Submodule ℚ (V c)).add_mem h0 h2) h3) h4
    convert hsum using 1
    apply veq <;> simp only [(cadd _ _).1, (cadd _ _).2.1, (cadd _ _).2.2.1,
      (cadd _ _).2.2.2] <;>
      change _ = (_ + _ + _ + _ : ℚ) <;>
      first
      | change c0 a = c0 a + 0 + 0 + 0; simp
      | change c2 a = 0 + c2 a + 0 + 0; simp
      | change c3 a = 0 + 0 + c3 a + 0; simp
      | change c4 a = 0 + 0 + 0 + c4 a; simp

private theorem coord_mul_zero {i j k l : ℕ} {a b : ℚ}
    (ha : i ≠ k → a = 0) (hb : j ≠ l → b = 0) (h : i + j ≠ k + l) : a * b = 0 := by
  by_cases hi : i = k
  · rw [hb (by omega), mul_zero]
  · rw [ha hi, zero_mul]

private theorem grade_mul {c : ℚ} {i j : ℕ} {a b : V.{u} c}
    (ha : a ∈ grade c i) (hb : b ∈ grade c j) : a * b ∈ grade c (i + j) := by
  obtain ⟨a0, a2, a3, a4⟩ := grade_iff.mp ha
  obtain ⟨b0, b2, b3, b4⟩ := grade_iff.mp hb
  apply grade_iff.mpr
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact coord_mul_zero a0 b0 h
  · rw [(cmul a b).2.1, coord_mul_zero a0 b2 h, coord_mul_zero a2 b0 h, add_zero]
  · rw [(cmul a b).2.2.1, coord_mul_zero a0 b3 h, coord_mul_zero a3 b0 h, add_zero]
  · rw [(cmul a b).2.2.2, coord_mul_zero a0 b4 h, coord_mul_zero a4 b0 h,
      mul_assoc, coord_mul_zero a2 b2 h, mul_zero, add_zero, add_zero]

private theorem grade_comm {c : ℚ} {i j : ℕ} {a b : V.{u} c}
    (ha : a ∈ grade c i) (hb : b ∈ grade c j) :
    a * b = (-1 : ℚ) ^ (i * j) • (b * a) := by
  by_cases hi : i = 0 ∨ i = 2
  · obtain rfl | rfl := hi
    · simp [mul_comm a b]
    · simp [pow_mul, mul_comm a b]
  by_cases hj : j = 0 ∨ j = 2
  · obtain rfl | rfl := hj
    · simp [mul_comm a b]
    · rw [Nat.mul_comm, pow_mul]
      norm_num [mul_comm a b]
  obtain ⟨a0, a2, _, _⟩ := grade_iff.mp ha
  obtain ⟨b0, b2, _, _⟩ := grade_iff.mp hb
  have hab : a * b = 0 := by
    apply veq <;> simp [(cmul a b).1, (cmul a b).2.1, (cmul a b).2.2.1,
      (cmul a b).2.2.2, a0 (fun h => hi (Or.inl h)), a2 (fun h => hi (Or.inr h)),
      b0 (fun h => hj (Or.inl h)), (czero.{u} (c := c)).1, (czero.{u} (c := c)).2.1,
      (czero.{u} (c := c)).2.2.1, (czero.{u} (c := c)).2.2.2]
  rw [hab, mul_comm b a, hab, smul_zero]

private def differential (c : ℚ) : V.{u} c →ₗ[ℚ] V.{u} c where
  toFun a := vec 0 0 0 (c3 a)
  map_add' a b := by
    apply veq <;> change _ = (_ + _ : ℚ)
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
    · rfl
  map_smul' k a := by
    apply veq
    · exact (mul_zero k).symm
    · exact (mul_zero k).symm
    · exact (mul_zero k).symm
    · rfl

private theorem dcoord {c : ℚ} (a : V c) :
    c0 (differential c a) = 0 ∧ c2 (differential c a) = 0 ∧
    c3 (differential c a) = 0 ∧ c4 (differential c a) = c3 a :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem grade_leibniz {c : ℚ} {i : ℕ} {a : V c}
    (ha : a ∈ grade c i) (b : V c) :
    differential c (a * b) =
      differential c a * b + (-1 : ℚ) ^ i • (a * differential c b) := by
  apply veq <;>
    simp only [(cmul _ _).1, (cmul _ _).2.1, (cmul _ _).2.2.1, (cmul _ _).2.2.2,
      (cadd _ _).1, (cadd _ _).2.1, (cadd _ _).2.2.1, (cadd _ _).2.2.2,
      (csmul _ _).1, (csmul _ _).2.1, (csmul _ _).2.2.1, (csmul _ _).2.2.2,
      (dcoord _).1, (dcoord _).2.1, (dcoord _).2.2.1, (dcoord _).2.2.2,
      mul_zero, zero_mul, add_zero, zero_add]
  by_cases hi : i = 0
  · subst i
    simp [add_comm]
  · rw [(grade_iff.mp ha).1 hi]
    simp

private abbrev exampleAlgebra (c : ℚ) : CDGA.{u} where
  carrier := V c
  grade := grade c
  directSum := grade_internal c
  one_mem := grade_iff.mpr ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem := grade_mul
  graded_comm := grade_comm
  d := differential c
  d_mem := by
    intro i a ha
    apply grade_iff.mpr
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun h => (grade_iff.mp ha).2.2.1 (by omega)⟩
  d_sq := fun a => rfl
  leibniz := grade_leibniz

-- The projection kills the acyclic pair y, z and preserves 1 and x.
private def project (a : V.{u} 1) : V.{u} 0 := vec (c0 a) (c2 a) 0 0

private def projectionLinear : V.{u} 1 →ₗ[ℚ] V.{u} 0 where
  toFun := project
  map_add' := by
    intro a b
    apply veq
    · rfl
    · rfl
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
  map_smul' := by
    intro k a
    apply veq
    · rfl
    · rfl
    · exact (mul_zero k).symm
    · exact (mul_zero k).symm

private def projectionAlg : V.{u} 1 →ₐ[ℚ] V.{u} 0 :=
  AlgHom.ofLinearMap projectionLinear rfl fun a b => by
    apply veq
    · rfl
    · rfl
    · change 0 = c0 a * 0 + 0 * c0 b
      simp
    · change 0 = c0 a * 0 + 0 * c0 b + 0 * c2 a * c2 b
      simp

private theorem project_grade (n : ℕ) (a : V.{u} 1) (ha : a ∈ grade 1 n) :
    project a ∈ grade 0 n :=
  grade_iff.mpr ⟨(grade_iff.mp ha).1, (grade_iff.mp ha).2.1, fun _ => rfl, fun _ => rfl⟩

private def projection : Hom (exampleAlgebra.{u} 1) (exampleAlgebra.{u} 0) where
  alg := projectionAlg
  graded := project_grade
  comm_d := fun _ => rfl

private theorem boundary_iff {c : ℚ} {n : ℕ} {a : V.{u} c} :
    IsBoundary (exampleAlgebra c) n a ↔
      c0 a = 0 ∧ c2 a = 0 ∧ c3 a = 0 ∧ (n ≠ 4 → c4 a = 0) := by
  constructor
  · rintro (rfl | ⟨m, b, rfl, hb, rfl⟩)
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, fun h => (grade_iff.mp hb).2.2.1 (by omega)⟩
  · rintro ⟨h0, h2, h3, h4⟩
    by_cases hn : n = 4
    · right
      exact ⟨3, vec 0 0 (c4 a) 0, hn.symm,
        grade_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl⟩,
        veq h0.symm h2.symm h3.symm rfl⟩
    · exact Or.inl (veq h0 h2 h3 (h4 hn))

private theorem closed_c3 {c : ℚ} {a : V.{u} c}
    (h : differential c a = 0) : c3 a = 0 :=
  congrArg c4 h

private theorem projection_quasi : QuasiIso projection.{u} := by
  constructor
  · intro n a ha hclosed hb
    change a ∈ grade 1 n at ha
    change differential 1 a = 0 at hclosed
    change IsBoundary (exampleAlgebra 0) n (project a) at hb
    obtain ⟨h0, h2, _, _⟩ := boundary_iff.mp hb
    exact boundary_iff.mpr ⟨h0, h2, closed_c3 hclosed, (grade_iff.mp ha).2.2.2⟩
  · intro n b hb hclosed
    change V.{u} 0 at b
    change b ∈ grade 0 n at hb
    change differential 0 b = 0 at hclosed
    refine ⟨vec (c0 b) (c2 b) 0 0,
      grade_iff.mpr ⟨(grade_iff.mp hb).1, (grade_iff.mp hb).2.1, fun _ => rfl,
        fun _ => rfl⟩, rfl, ?_⟩
    apply boundary_iff.mpr
    refine ⟨?_, ?_, ?_, fun hn => ?_⟩
    · change c0 b - c0 b = 0
      exact sub_self _
    · change c2 b - c2 b = 0
      exact sub_self _
    · change c3 b - 0 = 0
      rw [sub_zero, closed_c3 hclosed]
    · change c4 b - 0 = 0
      rw [sub_zero, (grade_iff.mp hb).2.2.2 hn]

private def idHom (A : CDGA) : Hom A A where
  alg := AlgHom.id ℚ A.carrier
  graded := fun _ _ h => h
  comm_d := fun _ => rfl

private theorem id_sullivan (A : CDGA.{u}) : IsSullivanExtension (idHom A) := by
  refine ⟨PEmpty.{u+1}, fun _ _ => False, PEmpty.elim, PEmpty.elim, ?_,
    (fun j => nomatch j), (fun j => nomatch j), ?_⟩
  · exact { wf := ⟨fun a => nomatch a⟩, trichotomous := fun a => nomatch a }
  · intro C g w hg _
    refine ⟨g, ⟨hg, AlgHom.comp_id g, (fun j => nomatch j)⟩, ?_⟩
    rintro h ⟨_, hcomp, _⟩
    simpa only [idHom, AlgHom.comp_id] using hcomp

private theorem projection_model : HasModelRetraction projection.{u} := by
  exact ⟨exampleAlgebra 1, idHom _, projection, idHom _, id_sullivan _,
    projection_quasi, AlgHom.comp_id _, AlgHom.comp_id _⟩

private def x : V.{u} 1 := vec 0 1 0 0

private theorem x_grade : x.{u} ∈ (exampleAlgebra.{u} 1).grade 2 :=
  grade_iff.mpr ⟨fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl⟩

private theorem degree_one_vanishes (a : (exampleAlgebra.{u} 1).carrier)
    (ha : a ∈ (exampleAlgebra 1).grade 1) : a = 0 := by
  obtain ⟨h0, h2, h3, h4⟩ := grade_iff.mp ha
  exact veq (h0 (by decide)) (h2 (by decide)) (h3 (by decide)) (h4 (by decide))

private theorem x_path_constant {f g : (exampleAlgebra.{u} 1).carrier →ₐ[ℚ]
    (exampleAlgebra.{u} 1).carrier} (H : PathHomotopy f g) : f x = g x := by
  have hq (n : ℕ) : H.q x n = 0 :=
    degree_one_vanishes _ (H.q_grade 1 n x x_grade)
  have hxclosed : (exampleAlgebra.{u} 1).d x = 0 := rfl
  have hpos (n : ℕ) : H.p x (n + 1) = 0 := by
    have hz : ((-1 : ℚ) ^ 2 * (n + 1 : ℚ)) • H.p x (n + 1) = 0 := by
      simpa only [hxclosed, map_zero, Finsupp.zero_apply, hq, zero_add] using
        (H.q_d 2 n x x_grade).symm
    have hnz : (-1 : ℚ) ^ 2 * (n + 1 : ℚ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hz).resolve_left hnz
  rw [← H.at_zero x, ← H.at_one x]
  symm
  apply Finsupp.sum_eq_single 0
  · intro n _ hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact hpos n
  · intro _
    rfl

private theorem projection_no_path : ¬ HasPathRetraction projection.{u} := by
  rintro ⟨r, ⟨H⟩⟩
  have hret : r.alg (projection.alg x) = x := x_path_constant H
  have hzero : projection.{u}.alg x * projection.{u}.alg x = 0 := by
    change project x * project x = (0 : V.{u} 0)
    apply veq
    · change (0 : ℚ) * 0 = 0
      norm_num
    · change (0 : ℚ) * 1 + 1 * 0 = 0
      norm_num
    · change (0 : ℚ) * 0 + 0 * 0 = 0
      norm_num
    · change (0 : ℚ) * 0 + 0 * 0 + 0 * 1 * 1 = 0
      norm_num
  have hsq : (x : (exampleAlgebra.{u} 1).carrier) * x = 0 := calc
    x * x = r.alg (projection.alg x) * r.alg (projection.alg x) :=
      congrArg (fun a : (exampleAlgebra.{u} 1).carrier => a * a) hret.symm
    _ = r.alg (projection.alg x * projection.alg x) := (r.alg.map_mul _ _).symm
    _ = 0 := by rw [hzero, map_zero]
  have h := congrArg (c4 (c := 1)) hsq
  change (0 : ℚ) * 0 + 0 * 0 + 1 * 1 * 1 = 0 at h
  norm_num at h

end MO485101Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485101.main) := by
  intro h
  exact MO485101Counterexample.projection_no_path
    ((h MO485101Counterexample.projection).mp MO485101Counterexample.projection_model)
