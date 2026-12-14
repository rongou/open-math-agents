import Mathlib

/-!
# Splitting for Subsequence of Automorphism Sequence for Algebraic Groups

MathOverflow question by user1437, https://mathoverflow.net/questions/160470

For every split reductive algebraic group over a field, every split maximal
torus, and every algebraic automorphism preserving that torus, does the
quotient of the automorphism centralizer by its inner subgroup admit a group
section whose image preserves the same torus?

The opening sentence allows an arbitrary field. A faithful matrix embedding
presents the group by its geometric points in a general linear group, with
the vanishing ideal descending to the base field. These ideals give the
geometrically reduced closed subgroup structure. For a reduced algebraic
group over an algebraically closed field, connectedness is equivalent to
irreducibility. Reductivity excludes a nontrivial connected normal closed
unipotent subgroup over the algebraic closure. The specified split maximal
torus makes the reductive group split. Maximality is tested over the
algebraic closure, where every torus is split.

Automorphisms and their inverses are regular over the base field. The
sentence defining the inner group as `Gᵃᵈ(k)` is implemented by taking
base-field automorphisms that are conjugations by geometric points. The
sentence defining the inner centralizer by commutation with theta gives
the full intersection with the automorphism centralizer. This follows the
wording of the question body, with the choice of inner centralizer raised
in the two comments. The outer group is the quotient by this intersection.
The short exact sequence of groups calls for a group-homomorphic section.
The assumption theta(T) = T and the requested preservation by the section
are both setwise equality.

Controls. For the two diagonal blocks of `GL₂ × GL₂`, exact rational
matrix arithmetic checked that the coordinate swap matrix and
`diag(1,-1)` are conjugate by the matrix with rows `(1,1)` and `(1,-1)`.
The resulting conjugated factor switch commuted with the two-factor inner
automorphism on nine sample inputs. On `diag(2,3)` the two torus actions
were a coordinate switch and the identity. Modulo 5, the torus actions
excluded all 1024 pairs of monomial factors for a torus-preserving lift
of that switch class.

Not stated here: The final paragraph invites results under unspecified
extra hypotheses. The statement is the general splitting question.
-/

namespace OMA.S_mo_160470

open Matrix

variable {k K : Type*} [Field k] [Field K]

abbrev GLn (n : ℕ) (K : Type*) [Field K] :=
  Matrix.GeneralLinearGroup (Fin n) K

abbrev MatrixCoordinates (n : ℕ) := Option (Fin n × Fin n)

def matrixCoordinates {n : ℕ} (g : GLn n K) : MatrixCoordinates n → K
  | none => (g.det⁻¹ : Kˣ).val
  | some (i, j) => g.val i j

noncomputable def vanishingIdeal {n : ℕ} (ι : k →+* K) (S : Set (GLn n K)) :
    Ideal (MvPolynomial (MatrixCoordinates n) k) :=
  ⨅ x : S, RingHom.ker (MvPolynomial.eval₂Hom ι (matrixCoordinates x.val))

def IsZariskiClosed {n : ℕ} (S : Set (GLn n K)) : Prop :=
  ∀ x : GLn n K,
    (∀ p ∈ vanishingIdeal (RingHom.id K) S,
      MvPolynomial.eval (matrixCoordinates x) p = 0) → x ∈ S

def IsDefinedOver {n : ℕ} (ι : k →+* K) (S : Set (GLn n K)) : Prop :=
  (vanishingIdeal ι S).map (MvPolynomial.map ι) =
    vanishingIdeal (RingHom.id K) S

def IsReductive {n : ℕ} (G : Subgroup (GLn n K)) : Prop :=
  IsZariskiClosed (G : Set (GLn n K)) ∧
    (vanishingIdeal (RingHom.id K) (G : Set (GLn n K))).IsPrime ∧
    ∀ N : Subgroup G, N.Normal →
      IsZariskiClosed (N.map G.subtype : Set (GLn n K)) →
      (vanishingIdeal (RingHom.id K) (N.map G.subtype : Set (GLn n K))).IsPrime →
      (∀ x : N, IsNilpotent (x.val.val.val - 1)) → N = ⊥

def IsRegular {A B σ τ : Type*} (ι : k →+* K) (a : A → σ → K)
    (b : B → τ → K) (f : A → B) : Prop :=
  ∀ p : MvPolynomial τ k, ∃ q : MvPolynomial σ k,
    ∀ x : A, MvPolynomial.eval₂ ι (a x) q = MvPolynomial.eval₂ ι (b (f x)) p

def torusCoordinates {r : ℕ} (t : Fin r → Kˣ) : Fin r ⊕ Fin r → K
  | Sum.inl i => (t i).val
  | Sum.inr i => ((t i)⁻¹).val

def IsSplitTorus {n : ℕ} (ι : k →+* K) (T : Subgroup (GLn n K)) : Prop :=
  IsZariskiClosed (T : Set (GLn n K)) ∧
    IsDefinedOver ι (T : Set (GLn n K)) ∧
    ∃ (r : ℕ) (e : (Fin r → Kˣ) ≃* T),
      IsRegular ι torusCoordinates (fun x : T => matrixCoordinates x.val) e ∧
      IsRegular ι (fun x : T => matrixCoordinates x.val) torusCoordinates e.symm

def IsSplitMaximalTorus {n : ℕ} (ι : k →+* K) (G T : Subgroup (GLn n K)) :
    Prop :=
  T ≤ G ∧ IsSplitTorus ι T ∧
    ∀ U : Subgroup (GLn n K),
      IsSplitTorus (RingHom.id K) U → T ≤ U → U ≤ G → U = T

def algebraicAut {n : ℕ} (ι : k →+* K) (G : Subgroup (GLn n K)) :
    Subgroup (MulAut G) where
  carrier := {e | IsRegular ι (fun x : G => matrixCoordinates x.val)
                      (fun x : G => matrixCoordinates x.val) e ∧
                  IsRegular ι (fun x : G => matrixCoordinates x.val)
                      (fun x : G => matrixCoordinates x.val) e.symm}
  one_mem' := ⟨fun p => ⟨p, fun _ => rfl⟩, fun p => ⟨p, fun _ => rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨ha, haInv⟩ ⟨hb, hbInv⟩
    constructor
    · intro p
      obtain ⟨q, hq⟩ := ha p
      obtain ⟨r, hr⟩ := hb q
      exact ⟨r, fun x => (hr x).trans (hq (b x))⟩
    · intro p
      obtain ⟨q, hq⟩ := hbInv p
      obtain ⟨r, hr⟩ := haInv q
      exact ⟨r, fun x => (hr x).trans (hq (a.symm x))⟩
  inv_mem' := fun h => ⟨h.2, h.1⟩

def innerCentralizer {H : Type*} [Group H] {A : Subgroup (MulAut H)} (θ : A) :
    Subgroup (Subgroup.centralizer ({θ} : Set A)) :=
  (MulAut.conj (G := H)).range.comap
    (A.subtype.comp (Subgroup.centralizer ({θ} : Set A)).subtype)

instance {H : Type*} [Group H] {A : Subgroup (MulAut H)} (θ : A) :
    (innerCentralizer θ).Normal := by
  apply Subgroup.Normal.comap
  constructor
  rintro _ ⟨h, rfl⟩ a
  refine ⟨a h, ?_⟩
  ext x
  simp

def PreservesTorus {n : ℕ} {G : Subgroup (GLn n K)}
    (T : Subgroup (GLn n K)) (a : MulAut G) : Prop :=
  a '' {x : G | x.val ∈ T} = {x : G | x.val ∈ T}

def HasTorusPreservingSection {n : ℕ} {G : Subgroup (GLn n K)}
    {ι : k →+* K} (T : Subgroup (GLn n K)) (θ : algebraicAut ι G) : Prop :=
  let C := Subgroup.centralizer ({θ} : Set (algebraicAut ι G))
  let I := innerCentralizer θ
  ∃ s : (C ⧸ I) →* C,
    Function.RightInverse s (QuotientGroup.mk' I) ∧
    ∀ q, PreservesTorus T (s q).val.val

theorem main :
    ∀ (k : Type*) [Field k] (n : ℕ) (G T : Subgroup (GLn n (AlgebraicClosure k))),
      IsDefinedOver (algebraMap k (AlgebraicClosure k))
        (G : Set (GLn n (AlgebraicClosure k))) →
      IsReductive G →
      IsSplitMaximalTorus (algebraMap k (AlgebraicClosure k)) G T →
      ∀ θ : algebraicAut (algebraMap k (AlgebraicClosure k)) G,
        PreservesTorus T θ.val → HasTorusPreservingSection T θ := by
  sorry

end OMA.S_mo_160470
