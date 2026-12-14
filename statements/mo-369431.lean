import Mathlib

namespace OMA.S_mo_369431

section

variable {p : ℕ} [Fact p.Prime]
variable {A R S k : Type*} [CommRing A] [CommRing R] [CommRing S] [Field k]

/-- The presentation of Zink’s subring for an Artinian local ring with residue map q. -/
structure ZinkRing (p : ℕ) [Fact p.Prime] (q : A →+* k) where
  ring : Subring (WittVector p A)
  sectionMap : WittVector p k →+* WittVector p A
  section_spec : (WittVector.map q).comp sectionMap = RingHom.id _
  section_frobenius :
    WittVector.frobenius.comp sectionMap = sectionMap.comp WittVector.frobenius
  mem_ring : ∀ w, w ∈ ring ↔
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      (w - sectionMap (WittVector.map q w)).coeff i = 0
  frobenius_mem : ∀ w ∈ ring, WittVector.frobenius w ∈ ring
  verschiebung_mem : ∀ w ∈ ring, WittVector.verschiebung w ∈ ring

noncomputable def ZinkRing.first {q : A →+* k} (Z : ZinkRing p q) : Z.ring →+* A :=
  WittVector.constantCoeff.comp Z.ring.subtype

noncomputable def ZinkRing.frob {q : A →+* k} (Z : ZinkRing p q) : Z.ring →+* Z.ring :=
  WittVector.frobenius.restrict Z.ring Z.ring Z.frobenius_mem

noncomputable def coordMap {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ) :
    (Fin n → A) →ₛₗ[f] (Fin n → B) where
  toFun x i := f (x i)
  map_add' x y := funext fun i => f.map_add (x i) (y i)
  map_smul' a x := funext fun i => f.map_mul a (x i)

noncomputable def displaySubmodule {q : A →+* k} (Z : ZinkRing p q) {n : ℕ}
    (L : Submodule A (Fin n → A)) : Submodule Z.ring (Fin n → Z.ring) :=
  L.comap (coordMap Z.first n)

noncomputable def verschiebungSmul {q : A →+* k} (Z : ZinkRing p q) {n : ℕ}
    (L : Submodule A (Fin n → A)) (w : Z.ring) (x : Fin n → Z.ring) :
    displaySubmodule Z L :=
  let v : Z.ring := ⟨WittVector.verschiebung w.val, Z.verschiebung_mem w.val w.property⟩
  ⟨v • x, by
    change (fun i => Z.first (v * x i)) ∈ L
    have hzero : Z.first v = 0 :=
      WittVector.verschiebung_coeff_zero w.val
    simp only [map_mul, hzero, zero_mul]
    change (0 : Fin n → A) ∈ L
    exact L.zero_mem⟩

/-- A display on a finite free module in coordinates, with specified Hodge filtration L. -/
structure Display {q : A →+* k} (Z : ZinkRing p q) {n : ℕ}
    (L : Submodule A (Fin n → A)) where
  frobenius : (Fin n → Z.ring) →ₛₗ[Z.frob] (Fin n → Z.ring)
  dividedFrobenius : displaySubmodule Z L →ₛₗ[Z.frob] (Fin n → Z.ring)
  generates : Submodule.span Z.ring (Set.range dividedFrobenius) = ⊤
  relation : ∀ (w : Z.ring) (x : Fin n → Z.ring),
    dividedFrobenius (verschiebungSmul Z L w x) = w • frobenius x

/-- Compatibility with reduction of both display operators along the Witt ring map. -/
def ReducesTo {qS : S →+* k} {qR : R →+* k}
    {ZS : ZinkRing p qS} {ZR : ZinkRing p qR}
    (fW : ZS.ring →+* ZR.ring) {n : ℕ}
    {L : Submodule S (Fin n → S)} {Lbar : Submodule R (Fin n → R)}
    (D : Display ZS L) (Dbar : Display ZR Lbar) : Prop :=
  (∀ x, coordMap fW n (D.frobenius x) = Dbar.frobenius (coordMap fW n x)) ∧
  ∃ hQ : ∀ x : displaySubmodule ZS L,
      coordMap fW n x.val ∈ displaySubmodule ZR Lbar,
    ∀ x : displaySubmodule ZS L,
      coordMap fW n (D.dividedFrobenius x) =
        Dbar.dividedFrobenius ⟨coordMap fW n x.val, hQ x⟩

end

/--
Qirui Li, Deformation of Display on Zink’s paper.
https://mathoverflow.net/questions/369431

Every lift of a display’s Hodge filtration to the thickening is realized by a
display on the lifted free Witt module whose reduction is the given display.

The question’s phrase pd-thickening as above refers to Zink’s setup before
Theorem 3. The two rings are Artinian local with common perfect residue field
of characteristic p. Lemma 2 allows p odd or 2 = 0 in the upper ring. The
p-nilpotence in the upper ring follows from the Artinian local setting. The
nilpotence condition is that the divided powers of indices p^j eventually
vanish on each kernel element. The residue maps and their kernels exhibit
the common residue field. The membership condition for the Witt subrings
is the finite support condition in Section 2 of Zink’s paper, using the
Frobenius-equivariant section of residue reduction. Frobenius, Verschiebung
and reduction restrict to the indicated subrings, as in Lemma 2 and the
exact sequence preceding equation (7).

The question calls P a base change of Pbar. In coordinates P is free of the
same finite rank as Pbar and reduces to it by the coefficientwise Witt map.
The first ghost map in the question gives P modulo the initial ghost ideal
as S^n. As in the paper’s Theorem 4, a lift of the filtration is a direct
summand. Over these local rings this is equivalent to the quotient being
free, as in the question’s first display axiom. The display submodule is
the preimage of the filtration under the initial ghost map. Semilinear
epimorphism means that the image generates the target, using the normal
decomposition following Definition 1. The relation uses Verschiebung
applied to w as in the displayed formula in the question.

Not stated here: uniqueness up to an isomorphism reducing to the identity,
the other part of the question. Theorem 3 concerns comparison of already
existing lifts. The existence part uses lifting a normal decomposition and
its invertible matrix and takes no comparison theorem as a hypothesis.

Controls. For the rank two map ℤ/9ℤ → 𝔽₃, enumeration of primitive
generators gave twelve rank one direct summands, three over each of the
four residue lines. Enumeration of invertible matrices gave 81 lifts per
residue matrix, as predicted by the four independent choices of entries.
For each fixed lifted line and compatible ordered residue basis the
enumeration gave 27 adapted bases, with the first vector spanning the line.
These checks concern the filtration and basis lifting steps.
-/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (S R k : Type*) [CommRing S] [CommRing R]
    [IsLocalRing S] [IsLocalRing R] [IsArtinianRing S] [IsArtinianRing R]
    [Field k] [CharP k p] [PerfectRing k p]
    (f : S →+* R) (hf : Function.Surjective f) (hp : p ≠ 2 ∨ (2 : S) = 0)
    (qR : R →+* k) (hqR : Function.Surjective qR)
    (hresR : RingHom.ker qR = IsLocalRing.maximalIdeal R)
    (hresS : RingHom.ker (qR.comp f) = IsLocalRing.maximalIdeal S)
    (pd : DividedPowers (RingHom.ker f))
    (hnil : ∀ a ∈ RingHom.ker f, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → pd.dpow (p ^ j) a = 0)
    (ZS : ZinkRing p (qR.comp f)) (ZR : ZinkRing p qR)
    (hW : ∀ w ∈ ZS.ring, WittVector.map f w ∈ ZR.ring)
    (n : ℕ) (Lbar : Submodule R (Fin n → R)) (hLbar : ∃ C, IsCompl Lbar C)
    (Dbar : Display ZR Lbar)
    (L : Submodule S (Fin n → S)) (hL : ∃ C, IsCompl L C)
    (hLred : (coordMap f n '' (L : Set (Fin n → S))) = (Lbar : Set (Fin n → R))),
    ∃ D : Display ZS L,
      ReducesTo ((WittVector.map f).restrict ZS.ring ZR.ring hW) D Dbar := by
  sorry

end OMA.S_mo_369431
