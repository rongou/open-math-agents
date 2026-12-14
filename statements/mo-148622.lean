import Mathlib

/-!
# Bar construction and twisted tensor product

Source: https://mathoverflow.net/questions/148622

For an augmented differential graded algebra `A` over a commutative ring `R`, a right DG
`A`-module `M` and a left DG `A`-module `N`, the proposed natural chain isomorphism is
`B(M,A,N) ≅ M ⊗_φ B(R,A,N)`. Here `R` has the action through the augmentation, and
`φ : B(A) → A` is the universal cobar twisting cochain followed by the bar–cobar counit.
The question asks whether the isomorphism holds without connectivity restrictions.

Use the reduced (direct-sum) bar construction and homological grading. The middle letters
are elements of the augmentation ideal `I`, suspended by one. The composite `φ` sends a
one-letter word to its letter in `I ⊆ A` and all other lengths to zero. The comodule coaction
on `B(R,A,N)` is deconcatenation. In the right-hand complex, expand the ordinary tensor
with the direct sum and use right-associated tensors. In these coordinates both complexes
have the same graded modules. The theorem identifies their differential maps in every degree.
This is the canonical degreewise identity chain isomorphism in the expanded coordinates,
so it is natural for the coordinate maps induced by DG algebra and module maps.

The comparison of the two differential formulas only needs the graded linear operations
from the algebra and modules. We quantify over these operations, which in particular allows
the operations of every augmented DG algebra and its DG modules.
-/

namespace OMA.S_mo_148622

open scoped TensorProduct DirectSum

universe u
variable {R : Type u} [CommRing R]

/-- The operations of the augmentation ideal and the two modules used in the bar formulas. -/
structure Operations (I M N : ℤ → ModuleCat.{u} R) where
  dI : ∀ i, I i →ₗ[R] I (i - 1)
  dM : ∀ p, M p →ₗ[R] M (p - 1)
  dN : ∀ q, N q →ₗ[R] N (q - 1)
  mul : ∀ i j, (I i ⊗[R] I j) →ₗ[R] I (i + j)
  right : ∀ p i, (M p ⊗[R] I i) →ₗ[R] M (p + i)
  left : ∀ i q, (I i ⊗[R] N q) →ₗ[R] N (i + q)

/-- The degree of a suspended word followed by a module element of degree `q`. -/
def tailDegree (q : ℤ) : List ℤ → ℤ
  | [] => q
  | i :: is => i + 1 + tailDegree q is

/-- The degree of a prefix after applying the degree-minus-one twisting cochain. -/
def twistingDegree : List ℤ → ℤ
  | [] => -1
  | [i] => i
  | i :: j :: is => i + tailDegree 0 (j :: is)

/-- The right-associated tensor word ending in a homogeneous module component. -/
def Tail (I N : ℤ → ModuleCat.{u} R) (q : ℤ) : List ℤ → ModuleCat.{u} R
  | [] => N q
  | i :: is => ModuleCat.of R (I i ⊗[R] Tail I N q is)

abbrev Scalars (R : Type u) [CommRing R] : ℤ → ModuleCat.{u} R :=
  fun _ => ModuleCat.of R R

/-- A homogeneous word has a left degree, middle degrees, and a right degree. -/
structure WordIndex where
  p : ℤ
  middle : List ℤ
  q : ℤ
  deriving DecidableEq

def WordIndex.degree (w : WordIndex) : ℤ :=
  w.p + tailDegree w.q w.middle

abbrev Word (I M N : ℤ → ModuleCat.{u} R) (w : WordIndex) :=
  M w.p ⊗[R] Tail I N w.q w.middle

abbrev InDegree (n : ℤ) := {w : WordIndex // w.degree = n}

abbrev Words (I M N : ℤ → ModuleCat.{u} R) (n : ℤ) :=
  ⨁ w : InDegree n, Word I M N w.val

noncomputable def includeWord (I M N : ℤ → ModuleCat.{u} R)
    (w : WordIndex) {n : ℤ} (hw : w.degree = n) :
    Word I M N w →ₗ[R] Words I M N n :=
  DirectSum.lof R (InDegree n) (fun i => Word I M N i.val) ⟨w, hw⟩

variable {I M N : ℤ → ModuleCat.{u} R}

/-- A term of the differential of the one-sided bar, including its target degrees. -/
structure TailTerm (I N : ℤ → ModuleCat.{u} R) (q : ℤ) (is : List ℤ) where
  q' : ℤ
  middle : List ℤ
  lower : tailDegree q' middle = tailDegree q is - 1
  hom : Tail I N q is →ₗ[R] Tail I N q' middle

/-- The first adjacent multiplication in a nonempty tail, or the final left action
if there is only one middle letter. -/
noncomputable def contractHead (D : Operations I M N) (q i : ℤ) :
    (is : List ℤ) → TailTerm I N q (i :: is)
  | [] =>
      ⟨i + q, [], by simp [tailDegree]; omega, -D.left i q⟩
  | j :: js =>
      ⟨q, (i + j) :: js, by simp [tailDegree]; omega,
        (i + 1).negOnePow •
          (TensorProduct.map (D.mul i j) LinearMap.id).comp
            (TensorProduct.assoc R (I i) (I j) (Tail I N q js)).symm.toLinearMap⟩

/-- The differential of `B(R,A,N)` on one summand. It includes the internal
differentials, neighboring multiplication, and the final left module action. -/
noncomputable def tailTerms (D : Operations I M N) (q : ℤ) :
    (is : List ℤ) → List (TailTerm I N q is)
  | [] => [⟨q - 1, [], rfl, D.dN q⟩]
  | i :: is =>
      ⟨q, (i - 1) :: is, by simp [tailDegree]; omega,
        TensorProduct.map (-D.dI i) LinearMap.id⟩ ::
      contractHead D q i is ::
      (tailTerms D q is).map (fun t =>
        ⟨t.q', i :: t.middle, by
            simp only [tailDegree]
            have h := t.lower
            omega,
          (i + 1).negOnePow • TensorProduct.map LinearMap.id t.hom⟩)

/-- The terms common to the two formulas. These are the ordinary graded tensor differential
of the first module and the one-sided bar. -/
noncomputable def tensorPart (D : Operations I M N) (w : WordIndex) {n : ℤ}
    (hw : w.degree = n) : Word I M N w →ₗ[R] Words I M N (n - 1) :=
  (includeWord I M N ⟨w.p - 1, w.middle, w.q⟩ (by
      simp only [WordIndex.degree] at hw ⊢
      omega)).comp (TensorProduct.map (D.dM w.p) LinearMap.id) +
  ((tailTerms D w.q w.middle).map (fun t =>
    w.p.negOnePow • (includeWord I M N ⟨w.p, t.middle, t.q'⟩ (by
      simp only [WordIndex.degree] at hw ⊢
      have h := t.lower
      omega)).comp (TensorProduct.map LinearMap.id t.hom))).sum

/-- The initial face of the ordinary two-sided bar differential. -/
noncomputable def firstFace (D : Operations I M N) (p q : ℤ) :
    (is : List ℤ) → {n : ℤ} → (⟨p, is, q⟩ : WordIndex).degree = n →
      Word I M N ⟨p, is, q⟩ →ₗ[R] Words I M N (n - 1)
  | [], _, _ => 0
  | i :: is, _, h =>
      p.negOnePow •
        (includeWord I M N ⟨p + i, is, q⟩ (by
          simp only [WordIndex.degree, tailDegree] at h ⊢
          omega)).comp
          ((TensorProduct.map (D.right p i) LinearMap.id).comp
            (TensorProduct.assoc R (M p) (I i) (Tail I N q is)).symm.toLinearMap)

/-- One component of the left comodule coaction: split after `k` middle letters. -/
noncomputable def deconcat (q : ℤ) : (is : List ℤ) → (k : ℕ) →
    Tail I N q is →ₗ[R]
      (Tail I (Scalars R) 0 (is.take k) ⊗[R] Tail I N q (is.drop k))
  | is, 0 => (TensorProduct.lid R (Tail I N q is)).symm.toLinearMap
  | [], _ + 1 => (TensorProduct.lid R (N q)).symm.toLinearMap
  | i :: is, k + 1 =>
      (TensorProduct.assoc R (I i) (Tail I (Scalars R) 0 (is.take k))
        (Tail I N q (is.drop k))).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id (deconcat q is k))

/-- The composite of the universal twisting cochain with the bar–cobar counit. -/
noncomputable def twistingCochain : (is : List ℤ) →
    Tail I (Scalars R) 0 is →ₗ[R] I (twistingDegree is)
  | [] => 0
  | [i] => (TensorProduct.rid R (I i)).toLinearMap
  | _ :: _ :: _ => 0

/-- Apply the twisting cochain after a split, then act on the first module. -/
noncomputable def twistTerm (D : Operations I M N) (w : WordIndex) {n : ℤ}
    (hw : w.degree = n) (k : ℕ) : Word I M N w →ₗ[R] Words I M N (n - 1) :=
  let pre := w.middle.take k
  let post := w.middle.drop k
  let a := twistingDegree pre
  w.p.negOnePow •
    (includeWord I M N ⟨w.p + a, post, w.q⟩ (by
      have appendDegree (as bs : List ℤ) :
          tailDegree w.q (as ++ bs) = tailDegree 0 as + tailDegree w.q bs := by
        induction as with
        | nil => simp [tailDegree]
        | cons i is ih => simp [tailDegree, ih, add_assoc]
      have h := appendDegree (w.middle.take k) (w.middle.drop k)
      rw [List.take_append_drop] at h
      have ht : twistingDegree pre = tailDegree 0 pre - 1 := by
        generalize pre = xs
        rcases xs with _ | ⟨i, _ | ⟨j, is⟩⟩ <;> simp [twistingDegree, tailDegree] <;> omega
      simp only [WordIndex.degree] at hw ⊢
      dsimp only [a]
      rw [ht]
      dsimp only [pre, post]
      omega)).comp
      ((TensorProduct.map (D.right w.p a) LinearMap.id).comp
        ((TensorProduct.assoc R (M w.p) (I a) (Tail I N w.q post)).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id
            ((TensorProduct.map (twistingCochain pre) LinearMap.id).comp
              (deconcat w.q w.middle k)))))

/-- The differential of the reduced two-sided bar construction. -/
noncomputable def barDifferential (D : Operations I M N) (n : ℤ) :
    Words I M N n →ₗ[R] Words I M N (n - 1) :=
  DirectSum.toModule R (InDegree n) (Words I M N (n - 1)) fun w =>
    tensorPart D w.val w.property + firstFace D w.val.p w.val.q w.val.middle w.property

/-- The differential of the twisted tensor product in expanded coordinates. -/
noncomputable def twistedDifferential (D : Operations I M N) (n : ℤ) :
    Words I M N n →ₗ[R] Words I M N (n - 1) :=
  DirectSum.toModule R (InDegree n) (Words I M N (n - 1)) fun w =>
    tensorPart D w.val w.property +
      ∑ k ∈ Finset.range (w.val.middle.length + 1), twistTerm D w.val w.property k

/-- The canonical identification on homogeneous tensor words is a natural chain
isomorphism. In the common coordinates this is equality of the two differential maps. -/
theorem main : ∀ (D : Operations I M N) (n : ℤ),
    barDifferential D n = twistedDifferential D n := by
  sorry

end OMA.S_mo_148622
