import OMAStatements.S_mo_231681
import Mathlib

-- The monomial basis of the restricted-support subspace is indexed by the balanced exponents,
-- and an exponent with total degree d has every entry below d + 1.
theorem OMA.solution : type_of% @OMA.S_mo_231681.main := fun k _ n d =>
  (Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport k _)).trans (Nat.card_congr
    { toFun := fun a => ⟨fun i => ⟨a.1 i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := (a.1 ·))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq a.2.1)⟩, a.2⟩
      invFun := fun a => ⟨Finsupp.equivFunOnFinite.symm fun i => a.1 i, a.2⟩
      left_inv := fun _ => Subtype.ext (Finsupp.ext fun _ => rfl)
      right_inv := fun _ => rfl })
