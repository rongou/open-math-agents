import Mathlib

/-!
# Signed tabloids for the hyperoctahedral permutation representation

Source: https://mathoverflow.net/questions/291405

A signed tabloid has labeled rows of prescribed sizes. The rows from
the first partition distinguish one of the two signs of each entry,
and the rows from the second partition forget the signs. The stabilizer
of the reference tabloid is the product of symmetric groups on the
first rows and hyperoctahedral groups on the second rows.
The equivariant bijection with the coset space identifies the two
permutation representations on taking the free complex vector spaces.
-/

namespace OMA.S_mo_291405

abbrev Atom (n : ℕ) := Fin n × Bool

def flip (n : ℕ) : Equiv.Perm (Atom n) where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv i := by simp
  right_inv i := by simp

abbrev SignedPerm (n : ℕ) :=
  Subgroup.centralizer ({flip n} : Set (Equiv.Perm (Atom n)))

abbrev Labels (n k : ℕ) := Atom n → Fin k × Bool

instance labelAction (n k : ℕ) : MulAction (SignedPerm n) (Labels n k) where
  smul g t := fun i => t (g.val.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def reference {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool) :
    Labels n k :=
  fun i => (row i.1, if signed (row i.1) then i.2 else false)

def IsTabloid {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool)
    (t : Labels n k) : Prop :=
  (∀ i : Fin n,
    (t (i, false)).1 = (t (i, true)).1 ∧
    (if signed (t (i, false)).1
      then (t (i, true)).2 = !(t (i, false)).2
      else (t (i, false)).2 = false ∧ (t (i, true)).2 = false)) ∧
  ∀ j : Fin k,
    (Finset.univ.filter (fun i : Fin n => (t (i, false)).1 = j)).card =
      (Finset.univ.filter (fun i : Fin n => row i = j)).card

theorem main :
    ∀ (n k : ℕ) (row : Fin n → Fin k) (signed : Fin k → Bool),
      let H := MulAction.stabilizer (SignedPerm n) (reference row signed)
      (∀ g : SignedPerm n, g ∈ H ↔
        ∀ i : Fin n,
          row (g.val (i, false)).1 = row i ∧
          (signed (row i) = true → (g.val (i, false)).2 = false)) ∧
      ∃ e : (SignedPerm n ⧸ H) ≃ {t : Labels n k // IsTabloid row signed t},
        ∀ (g : SignedPerm n) (q : SignedPerm n ⧸ H), (e (g • q)).val = g • (e q).val := by
  sorry

end OMA.S_mo_291405
