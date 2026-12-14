import Mathlib

/-!
# K-theory of a coconnective dga

Source: https://mathoverflow.net/questions/386292
Asked by Let.

In the paragraph beginning Suppose that A is a differential graded algebra, Let asks
whether the Grothendieck group of a coconnective DGA A is isomorphic to the
Grothendieck group of its degree-zero cohomology ring.

As in that sentence and the grading convention explained in
https://mathoverflow.net/a/412834, degrees are integers, the differential raises
degree by one, and coconnectivity means vanishing cohomology in negative degrees.
A DGA is unital and associative. Its underlying ring is used, so a choice of
commutative coefficient ring is immaterial. The answer uses perfect right
modules, as in its induction formula M ⊗_A B. Their K₀ uses the triangle
relations, presented by graded-split short exact sequences of dg modules and
homotopy equivalences. Perfect representatives are homotopy retracts of
finite semifree modules. For the ordinary ring H⁰(A) the equivalent
presentation uses finitely generated right projectives and direct-sum relations.
The equality in the question is read as existence of an additive isomorphism.
The doubled-origin example has K₀(A) ≅ ℤ ⊕ ℤ and K₀(H⁰(A)) ≅ ℤ,
so it refutes this group-level reading. See https://mathoverflow.net/a/412804.

Controls over the field with two elements:
* For a field concentrated in degree zero, enumerated idempotent matrices of
  sizes one through three and compared the rank of every block sum with
  the sum of the individual ranks. All 4624 ordered pairs agreed.
* For the doubled affine line from the first answer, cut the polynomial
  exponents off at m and the Laurent exponents at -m and m. For m from one
  through four, the rank of the difference of the two inclusions was m + 1.
  The kernel matched the diagonal polynomials and the cokernel matched the
  negative Laurent powers. The answer computes the Grothendieck groups.

Not stated here: the opening sentence gives the homologically connective result
as background, and the last sentence supplies terminology.
-/

namespace OMA.S_mo_386292

universe u

def degreeSign (n : ℤ) : ℤ := (-1) ^ n.natAbs

structure DGA where
  carrier : Type u
  [ring : Ring carrier]
  grade : ℤ → AddSubgroup carrier
  graded : DirectSum.IsInternal grade
  one_mem : (1 : carrier) ∈ grade 0
  mul_mem : ∀ {i j : ℤ} {a b : carrier},
    a ∈ grade i → b ∈ grade j → a * b ∈ grade (i + j)
  d : carrier →+ carrier
  d_mem : ∀ {i : ℤ} {a : carrier}, a ∈ grade i → d a ∈ grade (i + 1)
  d_sq : ∀ a, d (d a) = 0
  leibniz : ∀ {i : ℤ} {a : carrier}, a ∈ grade i → ∀ b : carrier,
    d (a * b) = d a * b + degreeSign i • (a * d b)

instance (A : DGA) : Ring A.carrier := A.ring

def Coconnective (A : DGA) : Prop :=
  ∀ (i : ℤ), i < 0 → ∀ a ∈ A.grade i, A.d a = 0 →
    ∃ b ∈ A.grade (i - 1), A.d b = a

def zeroCycles (A : DGA) : Subring A.carrier where
  carrier := {a | a ∈ A.grade 0 ∧ A.d a = 0}
  zero_mem' := ⟨(A.grade 0).zero_mem, A.d.map_zero⟩
  one_mem' := ⟨A.one_mem, by
    simpa [degreeSign] using A.leibniz A.one_mem (1 : A.carrier)⟩
  add_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨(A.grade 0).add_mem ha hb, by simp [hda, hdb]⟩
  neg_mem' := by
    rintro a ⟨ha, hda⟩
    exact ⟨(A.grade 0).neg_mem ha, by simp [hda]⟩
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨by simpa using A.mul_mem ha hb, by simp [A.leibniz ha b, hda, hdb]⟩

/-- The boundary relation on zero cycles is already a ring congruence. -/
def Hzero (A : DGA) : Type u :=
  RingQuot (fun a b : zeroCycles A =>
    ∃ y ∈ A.grade (-1), A.d y = (a : A.carrier) - (b : A.carrier))

instance (A : DGA) : Ring (Hzero A) := by
  unfold Hzero
  infer_instance

structure DGModule (A : DGA.{u}) where
  carrier : Type u
  [addGroup : AddCommGroup carrier]
  [module : Module A.carrierᵐᵒᵖ carrier]
  grade : ℤ → AddSubgroup carrier
  graded : DirectSum.IsInternal grade
  smul_mem : ∀ {i j : ℤ} {a : A.carrier} {x : carrier},
    a ∈ A.grade i → x ∈ grade j → MulOpposite.op a • x ∈ grade (j + i)
  d : carrier →+ carrier
  d_mem : ∀ {i : ℤ} {x : carrier}, x ∈ grade i → d x ∈ grade (i + 1)
  d_sq : ∀ x, d (d x) = 0
  leibniz : ∀ {i : ℤ} {x : carrier}, x ∈ grade i → ∀ a : A.carrier,
    d (MulOpposite.op a • x) =
      MulOpposite.op a • d x + degreeSign i • (MulOpposite.op (A.d a) • x)

instance {A : DGA} (M : DGModule A) : AddCommGroup M.carrier := M.addGroup

instance {A : DGA} (M : DGModule A) : Module A.carrierᵐᵒᵖ M.carrier := M.module

structure GradedMap {A : DGA} (M N : DGModule A) where
  hom : M.carrier →ₗ[A.carrierᵐᵒᵖ] N.carrier
  grade_mem : ∀ {i : ℤ} {x : M.carrier}, x ∈ M.grade i → hom x ∈ N.grade i

structure DGMap {A : DGA} (M N : DGModule A) extends GradedMap M N where
  comm_d : ∀ x, hom (M.d x) = N.d (hom x)

def Homotopic {A : DGA} {M N : DGModule A} (f g : M.carrier →+ N.carrier) : Prop :=
  ∃ h : M.carrier →ₗ[A.carrierᵐᵒᵖ] N.carrier,
    (∀ i : ℤ, ∀ x ∈ M.grade i, h x ∈ N.grade (i - 1)) ∧
    (∀ x, f x - g x = N.d (h x) + h (M.d x))

def HomotopyEquiv {A : DGA} (M N : DGModule A) : Prop :=
  ∃ (f : DGMap M N) (g : DGMap N M),
    Homotopic (g.hom.toAddMonoidHom.comp f.hom.toAddMonoidHom) (AddMonoidHom.id _) ∧
    Homotopic (f.hom.toAddMonoidHom.comp g.hom.toAddMonoidHom) (AddMonoidHom.id _)

/-- A homogeneous free basis whose generators can be attached in the indicated order. -/
def FiniteSemifree {A : DGA} (M : DGModule A) : Prop :=
  ∃ (n : ℕ) (basis : Module.Basis (Fin n) A.carrierᵐᵒᵖ M.carrier) (degree : Fin n → ℤ),
    (∀ j, basis j ∈ M.grade (degree j)) ∧
    (∀ j, M.d (basis j) ∈ Submodule.span A.carrierᵐᵒᵖ (basis '' {i | i < j}))

def Perfect {A : DGA} (M : DGModule A) : Prop :=
  ∃ (F : DGModule A) (_ : FiniteSemifree F) (i : DGMap M F) (r : DGMap F M),
    Homotopic (r.hom.toAddMonoidHom.comp i.hom.toAddMonoidHom) (AddMonoidHom.id _)

def GradedSplitExact {A : DGA} {L M N : DGModule A}
    (i : DGMap L M) (p : DGMap M N) : Prop :=
  Function.Injective i.hom ∧
    Function.Exact i.hom p.hom ∧
    ∃ s : GradedMap N M, ∀ x, p.hom (s.hom x) = x

abbrev PerfectModule (A : DGA) := {M : DGModule A // Perfect M}

inductive DgaRelation (A : DGA) : FreeAbelianGroup (PerfectModule A) → Prop where
  | equiv (M N : PerfectModule A) (h : HomotopyEquiv M.val N.val) :
      DgaRelation A (FreeAbelianGroup.of M - FreeAbelianGroup.of N)
  | exact (L M N : PerfectModule A) (i : DGMap L.val M.val) (p : DGMap M.val N.val)
      (h : GradedSplitExact i p) :
      DgaRelation A (FreeAbelianGroup.of M - FreeAbelianGroup.of L - FreeAbelianGroup.of N)

abbrev DgaKzero (A : DGA) :=
  FreeAbelianGroup (PerfectModule A) ⧸ AddSubgroup.closure {x | DgaRelation A x}

structure FiniteProjective (R : Type u) [Ring R] where
  carrier : Type u
  [addGroup : AddCommGroup carrier]
  [module : Module Rᵐᵒᵖ carrier]
  finite : Module.Finite Rᵐᵒᵖ carrier
  projective : Module.Projective Rᵐᵒᵖ carrier

instance {R : Type u} [Ring R] (P : FiniteProjective R) : AddCommGroup P.carrier :=
  P.addGroup

instance {R : Type u} [Ring R] (P : FiniteProjective R) : Module Rᵐᵒᵖ P.carrier :=
  P.module

inductive RingRelation (R : Type u) [Ring R] : FreeAbelianGroup (FiniteProjective R) → Prop where
  | equiv (P Q : FiniteProjective R) (e : P.carrier ≃ₗ[Rᵐᵒᵖ] Q.carrier) :
      RingRelation R (FreeAbelianGroup.of P - FreeAbelianGroup.of Q)
  | sum (P Q S : FiniteProjective R) (e : P.carrier × Q.carrier ≃ₗ[Rᵐᵒᵖ] S.carrier) :
      RingRelation R (FreeAbelianGroup.of S - FreeAbelianGroup.of P - FreeAbelianGroup.of Q)

abbrev RingKzero (R : Type u) [Ring R] :=
  FreeAbelianGroup (FiniteProjective R) ⧸ AddSubgroup.closure {x | RingRelation R x}

theorem main : ∀ (A : DGA.{u}), Coconnective A →
    Nonempty (DgaKzero A ≃+ RingKzero (Hzero A)) := by
  sorry

end OMA.S_mo_386292
