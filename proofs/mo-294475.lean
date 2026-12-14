import OMAStatements.S_mo_294475

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294475.main) := by
  intro h
  let a : AddMonoidAlgebra ℂ (ZMod 4) := AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 2 1
  let b : AddMonoidAlgebra ℂ (ZMod 4) := AddMonoidAlgebra.single 0 1 - AddMonoidAlgebra.single 2 1
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h22 : (2 : ZMod 4) + 2 = 0 := by decide
  have ha : a ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x : AddMonoidAlgebra ℂ (ZMod 4) => x.coeff 0) h0
    simp [a, h20] at h1
  have hb : b ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x : AddMonoidAlgebra ℂ (ZMod 4) => x.coeff 0) h0
    simp [b, h20] at h1
  have hab : a * b = 0 := by
    simp [a, b, add_mul, mul_sub, AddMonoidAlgebra.single_mul_single, h22]
    abel
  have hcard : ∀ (f : AddMonoidAlgebra ℂ (ZMod 4)),
      (∀ x : ZMod 4, x ≠ 0 → x ≠ 2 → f.coeff x = 0) → f.coeff.support.card ≤ 2 := by
    intro f hf
    have hsub : f.coeff.support ⊆ ({0, 2} : Finset (ZMod 4)) := fun x hx => by
      simp
      by_contra hne; push Not at hne
      exact (Finsupp.mem_support_iff.mp hx) (hf x hne.1 hne.2)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hca := hcard a fun x h0 h2 => by
    simp [a, Ne.symm h0, Ne.symm h2]
  have hcb := hcard b fun x h0 h2 => by
    simp [b, Ne.symm h0, Ne.symm h2]
  have hle := h 4 (by decide) a b ha hb hab
  omega
