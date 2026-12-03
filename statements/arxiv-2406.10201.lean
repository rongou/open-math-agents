import Mathlib

/-!
# The even Frobenius homomorphism

Serina Hu, *Representation Theory of General Linear Supergroups in Characteristic 2*,
Proposition 4.29, using the matrix description in Proposition 3.10.
https://arxiv.org/abs/2406.10201

On algebra-valued points the even Frobenius squares the entries of the even
upper-left block. It is a group homomorphism to the invertible matrices over
the kernel of the square-zero derivation. The hypotheses on the algebra encode
the Leibniz rule and braided commutativity from Section 2.3.
-/

namespace OMA.S_arxiv_2406_10201

abbrev Indices (m n : ℕ) := Fin m ⊕ (Fin n ⊕ Fin n)

def blockForm {A : Type*} [Ring A] (d : A →+ A) {m n : ℕ}
    (M : Matrix (Indices m n) (Indices m n) A) : Prop :=
  ∃ (F : Matrix (Fin m) (Fin m) A) (C : Matrix (Fin m) (Fin n) A)
    (B : Matrix (Fin n) (Fin m) A) (D E : Matrix (Fin n) (Fin n) A),
    (∀ i j, d (F i j) = 0) ∧
    M = Matrix.fromBlocks F
      (Matrix.of fun i j => Sum.elim (C i) (fun k => d (C i k)) j)
      (Matrix.of fun i j => Sum.elim (fun k => d (B k j)) (fun k => B k j) i)
      (Matrix.fromBlocks D (D.map d) E (D + E.map d))

def fixedRing {A : Type*} [Ring A] (d : A →+ A) (h1 : d 1 = 0)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b) : Subring A where
  carrier := {a | d a = 0}
  zero_mem' := d.map_zero
  one_mem' := h1
  add_mem' := fun {a b} ha hb =>
    show d (a + b) = 0 by simp [show d a = 0 from ha, show d b = 0 from hb]
  neg_mem' := fun {a} ha => show d (-a) = 0 by simp [show d a = 0 from ha]
  mul_mem' := fun {a b} ha hb =>
    show d (a * b) = 0 by simp [hprod, show d a = 0 from ha, show d b = 0 from hb]

theorem main : ∀ {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (h1 : d 1 = 0) (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (_hdd : ∀ a, d (d a) = 0) (_hcomm : ∀ a b, a * b = b * a + d a * d b)
    (m n : ℕ) (G : Subgroup (Matrix (Indices m n) (Indices m n) A)ˣ),
    (∀ g, g ∈ G ↔ blockForm d g.val) →
    ∃ f : G →* (Matrix (Fin m) (Fin m) (fixedRing d h1 hprod))ˣ,
      ∀ (g : G) (i j : Fin m),
        ((f g).val i j : A) = (g.val.val (Sum.inl i) (Sum.inl j)) ^ 2 := by
  sorry

end OMA.S_arxiv_2406_10201
