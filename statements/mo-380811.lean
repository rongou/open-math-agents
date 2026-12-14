import Mathlib

/-!
# Functorial lift of certain vector bundles to the ambient projective space

Source https://mathoverflow.net/questions/380811, asked by user127776.
Credit @evnsnclr.

For a projective variety X with a hyperplane section Z, does restriction
from the formal completion of X along Z have a functorial section on
the categories of finite sums of nonnegative twists? The third paragraph
asks for the composite with restriction to equal the identity functor.

The opening paragraph chooses a projective embedding with the very ample
line bundle given by the ambient O(1). We use total degree in homogeneous
coordinates over a field, with varieties taken to be integral schemes.
The second paragraph takes Z to be a hyperplane section. We cut it out
scheme-theoretically by a linear form t that does not vanish identically
on X. The saturation condition allows the hyperplane equations to need
saturation at the irrelevant ideal and requires Z to be nonempty and
integral.

A list of natural numbers presents the indicated finite direct sum in the
opening paragraph. We include the empty sum. All module maps are allowed,
as the asker clarifies in comment 977108. The matrix entry from O(a) to
O(b) is a section of O(b-a), expressed as compatible homogeneous fractions
on the standard charts. Thus negative differences are allowed even though
the individual twists are nonnegative. Restriction keeps the chosen
presentations, so its composite with the lift is a literal functor equality
in this model.

For the formal completion in the third paragraph we use compatible
sections on every thickening cut out by t^(k+1). Level zero is Z, and
restriction forgets the higher levels.

Numerical controls over F_3 used the quadrics xy = z^2 + e*t^2 with e = 0
and e = 1, and the hyperplane t = 0. Comparing the x and y chart expressions
for O(1) modulo t, t^2, and t^3 gave dimensions 3, 4, and 4 in the tested
range, with exponents of z/y from zero through six. Modulo t^3 we compared
the lifted compositions xy and z^2. Of the 81 choices of t-coefficients
for the four degree-one lifts in these compositions, exactly one preserved
the equality for e = 0 and none did for the smooth quadric e = 1.

Not stated here: lifting individual morphisms, lifting to a neighborhood,
the section-ring reformulation, criteria for equivalence or isomorphism,
and special cases where lifting works. The assertion is the functorial
section on the formal completion asked for in the third paragraph.
-/

namespace OMA.S_mo_380811

abbrev Coordinates (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin (n + 1)) K

abbrev degreePiece {K : Type*} [Field K] {n : ℕ} (d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d

noncomputable abbrev thickIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coordinates K n)) (t : Coordinates K n) (k : ℕ) :=
  I ⊔ Ideal.span {t ^ (k + 1)}

def IsHomogeneousIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coordinates K n)) : Prop :=
  ∀ f ∈ I, ∀ d, MvPolynomial.homogeneousComponent d f ∈ I

structure HyperplaneSection {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coordinates K n)) (t : Coordinates K n) : Prop where
  homogeneousX : IsHomogeneousIdeal I
  primeX : I.IsPrime
  linear : t ∈ degreePiece 1
  proper : t ∉ I
  integralZ : ∃ J : Ideal (Coordinates K n),
    IsHomogeneousIdeal J ∧ J.IsPrime ∧
    (∃ i : Fin (n + 1), MvPolynomial.X i ∉ J) ∧
    ∀ f : Coordinates K n, f ∈ J ↔
      ∀ i : Fin (n + 1), ∃ m : ℕ,
        MvPolynomial.X i ^ m * f ∈ thickIdeal I t 0

abbrev Thick {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coordinates K n)) (t : Coordinates K n) (k : ℕ) :=
  Coordinates K n ⧸ thickIdeal I t k

variable {K : Type*} [Field K] {n : ℕ}
variable (I : Ideal (Coordinates K n)) (t : Coordinates K n)

noncomputable abbrev coordinate (k : ℕ) (i : Fin (n + 1)) : Thick I t k :=
  Ideal.Quotient.mk (thickIdeal I t k) (MvPolynomial.X i)

noncomputable abbrev Chart (k : ℕ) (i : Fin (n + 1)) := Localization.Away (coordinate I t k i)

noncomputable abbrev Overlap (k : ℕ) (i j : Fin (n + 1)) :=
  Localization.Away (coordinate I t k i * coordinate I t k j)

noncomputable def restrictLeft (k : ℕ) (i j : Fin (n + 1)) :
    Chart I t k i →+* Overlap I t k i j :=
  IsLocalization.Away.awayToAwayRight (coordinate I t k i) (coordinate I t k j)

noncomputable def restrictRight (k : ℕ) (i j : Fin (n + 1)) :
    Chart I t k j →+* Overlap I t k i j :=
  IsLocalization.Away.awayToAwayLeft (coordinate I t k j) (coordinate I t k i)

noncomputable abbrev reduceThick (k : ℕ) : Thick I t (k + 1) →+* Thick I t k :=
  Ideal.Quotient.factor (by
    apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    rw [pow_succ' t (k + 1)]
    apply Ideal.mul_mem_left
    exact (show Ideal.span {t ^ (k + 1)} ≤ thickIdeal I t k from le_sup_right) (Ideal.subset_span rfl))

noncomputable def reduceChart (k : ℕ) (i : Fin (n + 1)) :
    Chart I t (k + 1) i →+* Chart I t k i := by
  have h : reduceThick I t k (coordinate I t (k + 1) i) = coordinate I t k i := by
    simp only [coordinate, Ideal.Quotient.factor_mk]
  letI : IsLocalization.Away (reduceThick I t k (coordinate I t (k + 1) i)) (Chart I t k i) := by
    rw [h]
    infer_instance
  exact IsLocalization.Away.map _ _ (reduceThick I t k) (coordinate I t (k + 1) i)

abbrev Level (depth : WithTop ℕ) := {k : ℕ // (k : WithTop ℕ) ≤ depth}

abbrev ChartFamily (depth : WithTop ℕ) :=
  ∀ (k : Level depth) (i : Fin (n + 1)), Chart I t k.1 i

noncomputable def polynomialOnChart (k : ℕ) (i : Fin (n + 1)) :
    Coordinates K n →+* Chart I t k i :=
  (algebraMap (Thick I t k) (Chart I t k i)).comp (Ideal.Quotient.mk (thickIdeal I t k))

def HasDegree (depth : WithTop ℕ) (d : ℤ) (s : ChartFamily I t depth) : Prop :=
  (∀ (k : Level depth) i j, restrictLeft I t k.1 i j (s k i) = restrictRight I t k.1 i j (s k j)) ∧
  (∀ (k : Level depth) (h : ((k.1 + 1 : ℕ) : WithTop ℕ) ≤ depth) i,
    reduceChart I t k.1 i (s ⟨k.1 + 1, h⟩ i) = s k i) ∧
  ∀ (k : Level depth) i, ∃ (m e : ℕ) (f : Coordinates K n), (e : ℤ) = d + (m : ℤ) ∧
    f.IsHomogeneous e ∧
    s k i * polynomialOnChart I t k.1 i (MvPolynomial.X i) ^ m =
      polynomialOnChart I t k.1 i f

noncomputable def degreeSections (depth : WithTop ℕ) (d : ℤ) :
    AddSubgroup (ChartFamily I t depth) where
  carrier := {s | HasDegree I t depth d s}
  zero_mem' := by
    refine ⟨by simp, by simp, ?_⟩
    intro k i
    refine ⟨(-d).toNat, d.toNat, 0, by omega, ?_, by simp⟩
    exact (degreePiece d.toNat).zero_mem
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro k i j
      simp only [Pi.add_apply, map_add, ha.1 k i j, hb.1 k i j]
    · intro k h i
      simp only [Pi.add_apply, map_add, ha.2.1 k h i, hb.2.1 k h i]
    · intro k i
      obtain ⟨m, e, f, hm, hf, haf⟩ := ha.2.2 k i
      obtain ⟨p, g, q, hp, hq, hbq⟩ := hb.2.2 k i
      refine ⟨m + p, e + p, f * MvPolynomial.X i ^ p + q * MvPolynomial.X i ^ m,
        by omega, ?_, ?_⟩
      · have he : g + m = e + p := by omega
        exact (hf.mul (MvPolynomial.isHomogeneous_X_pow i p)).add
          (he ▸ hq.mul (MvPolynomial.isHomogeneous_X_pow i m))
      · simp only [Pi.add_apply, map_add, map_mul, map_pow]
        let x := polynomialOnChart I t k.1 i (MvPolynomial.X i)
        calc
          (a k i + b k i) * x ^ (m + p) =
              a k i * x ^ m * x ^ p + b k i * x ^ p * x ^ m := by
            rw [pow_add x m p]
            ring
          _ = _ := by rw [haf, hbq]
  neg_mem' := by
    intro a ha
    refine ⟨?_, ?_, ?_⟩
    · intro k i j
      simp only [Pi.neg_apply, map_neg, ha.1 k i j]
    · intro k h i
      simp only [Pi.neg_apply, map_neg, ha.2.1 k h i]
    · intro k i
      obtain ⟨m, e, f, hm, hf, haf⟩ := ha.2.2 k i
      refine ⟨m, e, -f, hm, hf.neg, ?_⟩
      change (-a k i) * _ = _
      rw [neg_mul, haf, map_neg]

def oneHasDegree (depth : WithTop ℕ) : HasDegree I t depth 0 1 := by
  refine ⟨by simp, by simp, ?_⟩
  intro k i
  exact ⟨0, 0, 1, by simp, MvPolynomial.isHomogeneous_one _ _, by simp⟩

def mulHasDegree {depth : WithTop ℕ} {d e : ℤ} {a b : ChartFamily I t depth}
    (ha : HasDegree I t depth d a) (hb : HasDegree I t depth e b) :
    HasDegree I t depth (d + e) (a * b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j
    simp only [Pi.mul_apply, map_mul, ha.1 k i j, hb.1 k i j]
  · intro k h i
    simp only [Pi.mul_apply, map_mul, ha.2.1 k h i, hb.2.1 k h i]
  · intro k i
    obtain ⟨m, r, f, hm, hf, haf⟩ := ha.2.2 k i
    obtain ⟨p, g, q, hp, hq, hbq⟩ := hb.2.2 k i
    refine ⟨m + p, r + g, f * q, by omega, hf.mul hq, ?_⟩
    change (a k i * b k i) * polynomialOnChart I t k.1 i (MvPolynomial.X i) ^ (m + p) = _
    rw [pow_add, mul_mul_mul_comm, haf, hbq, map_mul]

structure SplitBundles (I : Ideal (Coordinates K n)) (t : Coordinates K n) (depth : WithTop ℕ) where
  twists : List ℕ

abbrev BundleMatrix {depth : WithTop ℕ} (E F : SplitBundles I t depth) :=
  Matrix (Fin E.twists.length) (Fin F.twists.length) (ChartFamily I t depth)

abbrev BundleHom {depth : WithTop ℕ} (E F : SplitBundles I t depth) :=
  {m : BundleMatrix I t E F //
    ∀ i j, HasDegree I t depth ((F.twists.get j : ℤ) - (E.twists.get i : ℤ)) (m i j)}

open CategoryTheory

noncomputable instance (depth : WithTop ℕ) : Category (SplitBundles I t depth) where
  Hom := BundleHom I t
  id E := ⟨1, by
    intro i j
    by_cases h : i = j
    · subst j
      simpa [Matrix.one_apply] using oneHasDegree I t depth
    · rw [Matrix.one_apply, if_neg h]
      exact (degreeSections I t depth ((E.twists.get j : ℤ) - (E.twists.get i : ℤ))).zero_mem⟩
  comp {E F G} a b := ⟨a.1 * b.1, by
    intro i j
    change (∑ h : Fin F.twists.length, a.1 i h * b.1 h j) ∈
      degreeSections I t depth ((G.twists.get j : ℤ) - (E.twists.get i : ℤ))
    refine AddSubgroup.sum_mem _ (fun h _ => ?_)
    have hd : (F.twists.get h : ℤ) - (E.twists.get i : ℤ) +
        ((G.twists.get j : ℤ) - (F.twists.get h : ℤ)) =
        (G.twists.get j : ℤ) - (E.twists.get i : ℤ) := by omega
    rw [← hd]
    exact mulHasDegree I t (a.2 i h) (b.2 h j)⟩
  id_comp a := Subtype.ext (Matrix.one_mul a.1)
  comp_id a := Subtype.ext (Matrix.mul_one a.1)
  assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)

noncomputable def forgetDepth : ChartFamily I t ⊤ →+* ChartFamily I t 0 where
  toFun s k i := s ⟨k.1, le_top⟩ i
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def restriction : SplitBundles I t ⊤ ⥤ SplitBundles I t 0 where
  obj E := ⟨E.twists⟩
  map a := ⟨a.1.map (forgetDepth I t), by
    intro i j
    obtain ⟨overlap, _, degree⟩ := a.2 i j
    refine ⟨fun k => overlap ⟨k.1, le_top⟩, ?_, fun k => degree ⟨k.1, le_top⟩⟩
    intro k hk
    simp at hk⟩
  map_id E := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_comp a b := Subtype.ext Matrix.map_mul

theorem main :
    ∀ (K : Type*) [Field K] (n : ℕ) (I : Ideal (Coordinates K n))
      (t : Coordinates K n), HyperplaneSection I t →
      ∃ lift : SplitBundles I t 0 ⥤ SplitBundles I t ⊤,
        lift ⋙ restriction I t = 𝟭 (SplitBundles I t 0) := by
  sorry

end OMA.S_mo_380811
