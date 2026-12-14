import Mathlib

/-! Analogues of power sum polynomials for symmetric Laurent polynomials.
Source: https://mathoverflow.net/questions/87770 -/

namespace OMA.S_mo_87770

abbrev Laurent (N : ℕ) := AddMonoidAlgebra ℚ (Fin N → ℤ)
abbrev Partition := Multiset ℕ+

noncomputable def powerSum (N : ℕ) (r : ℕ+) : Laurent N :=
  ∑ i : Fin N,
    (AddMonoidAlgebra.single (Pi.single i (r.val : ℤ)) 1 +
      AddMonoidAlgebra.single (Pi.single i (-(r.val : ℤ))) 1)

noncomputable def powerProduct (N : ℕ) (p : Partition) : Laurent N :=
  (p.map (powerSum N)).prod

def Symmetric {N : ℕ} (f : Laurent N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (a : Fin N → ℤ), f.coeff (a ∘ σ) = f.coeff a

def InversionInvariant {N : ℕ} (f : Laurent N) : Prop :=
  ∀ (S : Finset (Fin N)) (a : Fin N → ℤ),
    f.coeff (fun i => if i ∈ S then -a i else a i) = f.coeff a

def IsBasisOf {N : ℕ} (P : Laurent N → Prop) : Prop :=
  LinearIndependent ℚ (powerProduct N) ∧
    ∀ f, f ∈ Submodule.span ℚ (Set.range (powerProduct N)) ↔ P f

/-- Neither the original basis claim nor its inversion-invariant variant holds
as a statement for arbitrary positive finite numbers of variables. -/
theorem main :
    (¬ ∀ N : ℕ, 0 < N → IsBasisOf (N := N) Symmetric) ∧
    (¬ ∀ N : ℕ, 0 < N → IsBasisOf (N := N) (fun f => Symmetric f ∧ InversionInvariant f)) := by
  sorry

end OMA.S_mo_87770
