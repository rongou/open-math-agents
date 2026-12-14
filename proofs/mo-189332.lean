import OMAStatements.S_mo_189332

-- Crux. For every pair of universes u and v, let F be ULift.{u} (ZMod 2),
-- and E the lift to universe v of the square-zero extension of ZMod 2 by itself.
-- Give E the grading with scalars in degree 0 and the square-zero ideal in degree
-- -1, and let G be this grading with zero differential. Let c : FreeChains G →ₗ[F] F
-- take a tensor word [a, b] to the product of the square-zero coordinates of a and b,
-- and every word of any other length to zero.
-- Then ∀ w : Words G, c (hochschildBoundary G w) = 0.

open OMA.S_mo_189332

namespace OMA
namespace Mo189332

open scoped BigOperators

universe u v

private abbrev Base := ZMod 2
private abbrev Dual := TrivSqZeroExt Base Base
private abbrev F := ULift.{u} Base
private abbrev E := ULift.{v} Dual

private instance : Algebra F.{u} E.{v} where
  smul r a := ⟨r.down • a.down⟩
  algebraMap := ULift.ringEquiv.symm.toRingHom.comp
    ((algebraMap Base Dual).comp ULift.ringEquiv.toRingHom)
  commutes' _ _ := mul_comm _ _
  smul_def' r a := by
    apply ULift.ext
    exact Algebra.smul_def r.down a.down

private def fst (a : E.{v}) : F.{u} := ⟨a.down.fst⟩
private def snd (a : E.{v}) : F.{u} := ⟨a.down.snd⟩

@[simp] private theorem fst_zero : fst (0 : E.{v}) = (0 : F.{u}) := rfl
@[simp] private theorem snd_zero : snd (0 : E.{v}) = (0 : F.{u}) := rfl
@[simp] private theorem snd_one : snd (1 : E.{v}) = (0 : F.{u}) := rfl

@[simp] private theorem fst_mul (a b : E.{v}) :
    fst (a * b) = (fst a : F.{u}) * fst b := rfl

private theorem snd_mul (a b : E.{v}) :
    snd (a * b) = (fst a : F.{u}) * snd b + fst b * snd a := by
  apply ULift.ext
  change (a.down * b.down).snd = a.down.fst * b.down.snd + b.down.fst * a.down.snd
  rw [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, smul_eq_mul,
    MulOpposite.unop_op, mul_comm a.down.snd]

private theorem E_ext {a b : E.{v}} (hfst : (fst a : F.{u}) = fst b)
    (hsnd : (snd a : F.{u}) = snd b) : a = b := by
  apply ULift.ext
  exact TrivSqZeroExt.ext (congrArg ULift.down hfst) (congrArg ULift.down hsnd)

private def fstCoord : E.{v} →ₗ[F.{u}] F.{u} where
  toFun := fst
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def sndCoord : E.{v} →ₗ[F.{u}] F.{u} where
  toFun := snd
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] private theorem snd_add (a b : E.{v}) : snd (a + b) = (snd a : F.{u}) + snd b := rfl
@[simp] private theorem snd_smul (r : Base) (a : E.{v}) :
    snd (r • a) = (ULift.up r : F.{u}) * snd a := rfl

private def grade (i : ℤ) : Submodule F.{u} E.{v} :=
  if i = 0 then sndCoord.ker else if i = -1 then fstCoord.ker else ⊥

@[simp] private theorem fstCoord_apply (a : E.{v}) : fstCoord a = (fst a : F.{u}) := rfl
@[simp] private theorem sndCoord_apply (a : E.{v}) : sndCoord a = (snd a : F.{u}) := rfl

private theorem grade_disjoint : Disjoint (grade.{u,v} 0) (grade.{u,v} (-1)) := by
  rw [Submodule.disjoint_def]
  intro a ha hb
  apply E_ext.{u,v}
  · simpa [grade] using hb
  · simpa [grade] using ha

private theorem grade_mul {i j : ℤ} {a b : E.{v}}
    (ha : a ∈ grade.{u,v} i) (hb : b ∈ grade.{u,v} j) : a * b ∈ grade.{u,v} (i + j) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp_all [grade, snd_mul]
    · by_cases h : j = -1
      · subst j
        simp_all [grade, fst_mul]
      · have : b = 0 := by simpa [grade, hj, h] using hb
        simp [this]
  · by_cases h : i = -1
    · subst i
      by_cases hj : j = 0
      · subst j
        simp_all [grade, fst_mul]
      · by_cases h : j = -1
        · subst j
          have hprod : a * b = 0 := by
            apply E_ext.{u,v} <;>
              simp_all [grade, snd_mul, fst_mul]
          simp [hprod]
        · have : b = 0 := by simpa [grade, hj, h] using hb
          simp [this]
    · have : a = 0 := by simpa [grade, hi, h] using ha
      simp [this]

private def squareZero : GradedOperations F.{u} E.{v} where
  piece := grade.{u,v}
  one_mem := by simp [grade]
  mul_mem := grade_mul
  d := 0
  d_mem := by simp
  d_one := by simp
  d_squared := by simp
  leibniz := by simp

private theorem squareZero_internal : DirectSum.IsInternal (squareZero.{u,v}).piece := by
  change DirectSum.IsInternal grade.{u,v}
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    by_cases h0 : i = 0
    · subst i
      apply grade_disjoint.mono_right
      refine iSup_le fun j => iSup_le fun hj => ?_
      by_cases h : j = -1
      · subst j
        exact le_rfl
      · simp [grade, hj, h]
    · by_cases h1 : i = -1
      · subst i
        apply grade_disjoint.symm.mono_right
        refine iSup_le fun j => iSup_le fun hj => ?_
        by_cases h : j = 0
        · subst j
          exact le_rfl
        · simp [grade, hj, h]
      · have : grade.{u,v} i = ⊥ := by simp [grade, h0, h1]
        rw [this]
        exact disjoint_bot_left
  · apply top_unique
    intro a _
    have ha : (ULift.up (TrivSqZeroExt.inl a.down.fst)) ∈ grade.{u,v} 0 := by simp [grade, snd] <;> rfl
    have hb : (ULift.up (TrivSqZeroExt.inr a.down.snd)) ∈ grade.{u,v} (-1) := by simp [grade, fst] <;> rfl
    have hab : (ULift.up (TrivSqZeroExt.inl a.down.fst)) + (ULift.up (TrivSqZeroExt.inr a.down.snd)) = a := by
      apply E_ext.{u,v} <;> simp [fst, snd]
    rw [← hab]
    exact Submodule.add_mem _ (le_iSup grade.{u,v} 0 ha) (le_iSup grade.{u,v} (-1) hb)

private theorem squareZero_positive (n : ℤ) (hn : 0 < n) :
    cycles squareZero.{u,v} n = boundaries squareZero.{u,v} n := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  simp [cycles, boundaries, squareZero, grade, h0, h1]

private theorem sign_eq_one (i : ℤ) : koszulSign F.{u} i = 1 := by
  by_cases h : i % 2 = 0 <;> simp [koszulSign, h, CharTwo.neg_eq]

private theorem word_zero {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (G : GradedOperations K A) (pre post : Words G) (i : ℤ) :
    tensorWord G (pre ++ ⟨i, 0, (G.piece i).zero_mem⟩ :: post) ∈ tensorRelations G := by
  have h : tensorWord G (pre ++ ⟨i, ((0 : K) • (0 : G.piece i)).val,
      ((0 : K) • (0 : G.piece i)).property⟩ :: post) -
      (0 : K) • tensorWord G (pre ++ ⟨i, (0 : G.piece i).val, (0 : G.piece i).property⟩ :: post)
      ∈ tensorRelations G :=
    Submodule.subset_span (Or.inr (Or.inl ⟨pre, post, i, (0 : G.piece i), 0, rfl⟩))
  simpa using h

private theorem word_scalar {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (G : GradedOperations K A) (pre post : Words G) (hpre : pre ≠ [])
    (r : K) :
    tensorWord G (pre ++ ⟨0, r • (1 : A), (G.piece 0).smul_mem r G.one_mem⟩ :: post)
      ∈ tensorRelations G := by
  have hu : tensorWord G (pre ++ gradedUnit G :: post) ∈ tensorRelations G :=
    Submodule.subset_span (Or.inr (Or.inr ⟨pre, post, hpre, rfl⟩))
  have h : tensorWord G
      (pre ++ ⟨0, r • (1 : A), (G.piece 0).smul_mem r G.one_mem⟩ :: post) -
        r • tensorWord G (pre ++ gradedUnit G :: post) ∈ tensorRelations G :=
    Submodule.subset_span (Or.inr (Or.inl ⟨pre, post, 0, ⟨1, G.one_mem⟩, r, rfl⟩))
  exact (Submodule.sub_mem_iff_left _ ((tensorRelations G).smul_mem r hu)).mp h

private def wordCoeff : Words squareZero.{u,v} → F.{u}
  | [a, b] => snd a.value * snd b.value
  | _ => 0

private noncomputable def detect : FreeChains squareZero.{u,v} →ₗ[F] F.{u} :=
  Finsupp.linearCombination F.{u} wordCoeff

@[simp] private theorem detect_word (w : Words squareZero.{u,v}) :
    detect (tensorWord squareZero.{u,v} w) = wordCoeff w := by
  simp [detect, tensorWord, Finsupp.linearCombination_single]

private theorem wordCoeff_of_length_ne (w : Words squareZero.{u,v}) (h : w.length ≠ 2) :
    wordCoeff w = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases w with
      | nil => exact (h rfl).elim
      | cons c w => rfl

private theorem wordCoeff_unit (w : Words squareZero.{u,v}) :
    wordCoeff (gradedUnit squareZero.{u,v} :: w) = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases w <;> simp [wordCoeff, gradedUnit]

private theorem detect_relations : tensorRelations squareZero.{u,v} ≤ LinearMap.ker detect := by
  apply Submodule.span_le.mpr
  rintro z (⟨pre, post, i, a, b, rfl⟩ | ⟨pre, post, i, a, r, rfl⟩ | ⟨pre, post, hpre, rfl⟩)
  · change detect _ = 0
    simp only [map_sub, detect_word]
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;>
      rcases post with _ | ⟨s, _ | ⟨t, post⟩⟩ <;>
      simp [wordCoeff, add_mul, mul_add]
  · change detect _ = 0
    simp only [map_sub, map_smul, detect_word, smul_eq_mul]
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;>
      rcases post with _ | ⟨s, _ | ⟨t, post⟩⟩ <;>
      simp [wordCoeff, mul_assoc, mul_left_comm]
  · change detect _ = 0
    rw [detect_word]
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;>
      cases post <;> simp_all [wordCoeff, gradedUnit]

@[simp] private theorem diff_value (a : HomogeneousElement squareZero.{u,v}) :
    (gradedDiff squareZero.{u,v} a).value = 0 := rfl

@[simp] private theorem mul_value (a b : HomogeneousElement squareZero.{u,v}) :
    (gradedMul squareZero.{u,v} a b).value = a.value * b.value := rfl

private theorem detect_hochschild (w : Words squareZero.{u,v}) :
    detect (hochschildBoundary squareZero.{u,v} w) = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  · simp [hochschildBoundary]
  · simp [hochschildBoundary, Finset.sum_range_succ, wordCoeff, List.set]
  · simp [hochschildBoundary, Finset.sum_range_succ, wordCoeff, List.set,
      List.getD, sign_eq_one]
  · simp [hochschildBoundary, Finset.sum_range_succ, wordCoeff, List.set,
      List.getD, sign_eq_one, snd_mul]
    have htwo : (2 : F.{u}) = 0 := CharP.cast_eq_zero _ 2
    linear_combination
      (fst a.value * snd b.value * snd c.value +
       fst b.value * snd a.value * snd c.value +
       fst c.value * snd a.value * snd b.value) * htwo
  · let w : Words squareZero.{u,v} := a :: b :: c :: d :: tail
    change detect (hochschildBoundary squareZero.{u,v} w) = 0
    have hw : 4 ≤ w.length := by simp [w]
    unfold hochschildBoundary
    dsimp only
    rw [if_neg (by omega : ¬ w.length ≤ 1), map_add, map_add, map_sum, map_sum]
    simp only [map_smul, detect_word]
    have hI (i : ℕ) (e : HomogeneousElement squareZero.{u,v}) :
        (w.set i e).length ≠ 2 := by rw [List.length_set]; omega
    have hA (i : ℕ) (hi : i ∈ Finset.range (w.length - 1))
        (e : HomogeneousElement squareZero.{u,v}) :
        (w.take i ++ e :: w.drop (i + 2)).length ≠ 2 := by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      have := Finset.mem_range.mp hi
      omega
    have hC (e : HomogeneousElement squareZero.{u,v}) :
        (e :: (w.take (w.length - 1)).drop 1).length ≠ 2 := by
      simp only [List.length_cons, List.length_drop, List.length_take]
      omega
    rw [Finset.sum_eq_zero (fun i _ => by rw [wordCoeff_of_length_ne _ (hI i _), smul_zero]),
      Finset.sum_eq_zero (fun i hi => by rw [wordCoeff_of_length_ne _ (hA i hi _), smul_zero])]
    rw [wordCoeff_of_length_ne _ (hC _), smul_zero, add_zero, add_zero]

private theorem detect_connes (w : Words squareZero.{u,v}) :
    detect (connesBoundary squareZero.{u,v} w) = 0 := by
  simp [connesBoundary, map_sum, wordCoeff_unit]

private theorem detect_linear (f : Words squareZero.{u,v} → FreeChains squareZero.{u,v})
    (hf : ∀ w, detect (f w) = 0) (z : FreeChains squareZero.{u,v}) :
    detect (Finsupp.linearCombination F.{u} f z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c => simp [Finsupp.linearCombination_single, hf]

private theorem boundary_apply {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (G : GradedOperations K A) (z : LaurentCoefficients G) (j : ℤ) :
    periodicBoundary G z j =
      Finsupp.linearCombination K (hochschildBoundary G) (z j) +
      Finsupp.linearCombination K (connesBoundary G) (z (j - 1)) := rfl

private theorem detect_boundary (z : LaurentCoefficients squareZero.{u,v}) :
    detect (periodicBoundary squareZero.{u,v} z 0) = 0 := by
  rw [boundary_apply, map_add, detect_linear _ detect_hochschild,
    detect_linear _ detect_connes, add_zero]

private def x : HomogeneousElement squareZero.{u,v} :=
  ⟨-1, ⟨TrivSqZeroExt.inr 1⟩, by simp [squareZero, grade, fst] <;> rfl⟩

private noncomputable def witness : LaurentCoefficients squareZero.{u,v} :=
  fun j => if j = 0 then tensorWord squareZero.{u,v} [x.{u,v}, x.{u,v}] else 0

private theorem witness_hochschild :
    hochschildBoundary squareZero.{u,v} [x.{u,v}, x.{u,v}] ∈ tensorRelations squareZero.{u,v} := by
  let z : HomogeneousElement squareZero.{u,v} := ⟨-2, 0, (grade (-2)).zero_mem⟩
  have hd : gradedDiff squareZero.{u,v} x = z := by rfl
  have hm : gradedMul squareZero.{u,v} x x = z := by rfl
  have h0 : tensorWord squareZero.{u,v} [z, x] ∈ tensorRelations squareZero.{u,v} :=
    word_zero squareZero.{u,v} [] [x] (-2)
  have h1 : tensorWord squareZero.{u,v} [x, z] ∈ tensorRelations squareZero.{u,v} :=
    word_zero squareZero.{u,v} [x] [] (-2)
  have h2 : tensorWord squareZero.{u,v} [z] ∈ tensorRelations squareZero.{u,v} :=
    word_zero squareZero.{u,v} [] [] (-2)
  simpa [hochschildBoundary, Finset.sum_range_succ, sign_eq_one, List.set, List.getD, hd, hm] using
    (tensorRelations squareZero.{u,v}).add_mem
      ((tensorRelations squareZero.{u,v}).add_mem
        ((tensorRelations squareZero.{u,v}).add_mem h0 h1) h2) h2

private theorem witness_connes : connesBoundary squareZero.{u,v} [x.{u,v}, x.{u,v}] = 0 := by
  simp only [connesBoundary, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, sign_eq_one, one_smul, zero_add]
  change tensorWord squareZero.{u,v} [gradedUnit squareZero, x, x] +
    tensorWord squareZero.{u,v} [gradedUnit squareZero, x, x] = 0
  have htwo : (2 : F.{u}) = 0 := CharP.cast_eq_zero _ 2
  rw [← two_smul F.{u}, htwo, zero_smul]

private theorem witness_cycle : witness.{u,v} ∈ periodicCycles squareZero.{u,v} (-1) := by
  constructor
  · constructor
    · refine ⟨0, fun j hj => ?_⟩
      have hj' : j ≠ 0 := by omega
      simp [witness, hj']
    · intro j _
      change witness.{u,v} j ∈ chainsOfDegree squareZero.{u,v} (-1 + 2 * j)
      by_cases hj : j = 0
      · subst j
        apply Submodule.subset_span
        refine ⟨[x, x], ⟨by simp, ?_⟩, by simp [witness]⟩
        norm_num [internalDegree, x]
      · simp [witness, hj]
  · intro j _
    change periodicBoundary squareZero.{u,v} witness.{u,v} j ∈ tensorRelations squareZero.{u,v}
    rw [boundary_apply]
    apply Submodule.add_mem
    · by_cases hj : j = 0
      · subst j
        simpa [witness, tensorWord, Finsupp.linearCombination_single] using witness_hochschild.{u,v}
      · simp [witness, hj]
    · by_cases hj : j - 1 = 0
      · simp [witness, hj, tensorWord, Finsupp.linearCombination_single, witness_connes]
      · simp [witness, hj]

private theorem left_nonzero :
    ∃ c : periodicHomology squareZero.{u,v} (-1), c ≠ 0 := by
  let t : periodicCycles squareZero.{u,v} (-1) := ⟨witness.{u,v}, witness_cycle⟩
  refine ⟨Submodule.Quotient.mk t, ?_⟩
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero _).mp h
  change witness.{u,v} ∈ (periodicChains squareZero.{u,v} 0).map (periodicBoundary squareZero.{u,v}) ⊔
    periodicRelations squareZero.{u,v} at hm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp ha
  have hb0 : b 0 ∈ tensorRelations squareZero.{u,v} := hb 0 (Set.mem_univ 0)
  have hb' : detect (b 0) = 0 := detect_relations hb0
  have hval := congrArg (fun c : LaurentCoefficients squareZero.{u,v} => detect (c 0)) hab
  change detect (periodicBoundary squareZero.{u,v} z 0 + b 0) = detect (witness.{u,v} 0) at hval
  have hone : detect (witness.{u,v} 0) = 1 := by simp [witness, wordCoeff, x, snd] <;> rfl
  rw [map_add, detect_boundary, hb', hone, add_zero] at hval
  exact zero_ne_one hval

private abbrev H := zeroHomology squareZero.{u,v}
private abbrev D : GradedOperations F.{u} H.{u,v} := discreteOperations

private theorem H_scalar (a : H.{u,v}) : ∃ r : F.{u}, a = r • (1 : H.{u,v}) := by
  obtain ⟨y, rfl⟩ := (zeroBoundaries squareZero.{u,v}).ringCon.mk'_surjective a
  refine ⟨fst (y : E.{v}), ?_⟩
  refine Eq.trans ?_ (Algebra.algebraMap_eq_smul_one (A := H.{u,v}) (fst (y : E.{v})))
  change (zeroBoundaries squareZero.{u,v}).ringCon.mk' y =
    (zeroBoundaries squareZero.{u,v}).ringCon.mk'
      (algebraMap F.{u} (zeroCycles squareZero.{u,v}) (fst (y : E.{v})))
  congr 1
  apply Subtype.ext
  apply E_ext.{u,v}
  · rfl
  · have hy : snd (y : E.{v}) = 0 := by
      have hy := y.property.1
      simpa [squareZero, grade] using hy
    exact hy

private theorem oddWord (w : Words D.{u,v})
    (hw : w ≠ [] ∧ (w.length : ℤ) - 1 + internalDegree D.{u,v} w ≠ 0) :
    tensorWord D.{u,v} w ∈ tensorRelations D.{u,v} := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact (hw.1 rfl).elim
  · have h : a.degree ≠ 0 := by
      have heq := hw.2
      simp [internalDegree] at heq
      omega
    have ha : a.value = 0 := by simpa [D, discreteOperations, discretePiece, h] using a.mem_piece
    rcases a with ⟨i, av, hap⟩
    change av = 0 at ha
    subst av
    exact word_zero D.{u,v} [] [] i
  · by_cases h : b.degree = 0
    · obtain ⟨r, hr⟩ := H_scalar b.value
      rcases b with ⟨i, bv, hbp⟩
      change i = 0 at h
      change bv = r • (1 : H.{u,v}) at hr
      subst i
      subst bv
      exact word_scalar D.{u,v} [a] rest (by simp) r
    · have hb : b.value = 0 := by simpa [D, discreteOperations, discretePiece, h] using b.mem_piece
      rcases b with ⟨i, bv, hbp⟩
      change bv = 0 at hb
      subst bv
      exact word_zero D.{u,v} [a] rest i

private theorem right_zero (c : periodicHomology D.{u,v} (-1)) : c = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change z.val ∈ (periodicChains D.{u,v} 0).map (periodicBoundary D.{u,v}) ⊔ periodicRelations D.{u,v}
  apply (show periodicRelations D.{u,v} ≤ _ from le_sup_right)
  intro j hj
  have hz := z.property.1.2 j hj
  change z.val j ∈ chainsOfDegree D.{u,v} (-1 + 2 * j) at hz
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨w, hw, rfl⟩
  apply oddWord
  refine ⟨hw.1, ?_⟩
  have heq : (w.length : ℤ) - 1 + internalDegree D.{u,v} w = -1 + 2 * j := hw.2
  omega

end Mo189332
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189332.main) := by
  open OMA.Mo189332 in
  intro h
  obtain ⟨e⟩ := h _ _ squareZero squareZero_internal squareZero_positive (-1)
  obtain ⟨c, hc⟩ := left_nonzero
  exact hc (e.injective (by simpa only [map_zero] using right_zero (e c)))
