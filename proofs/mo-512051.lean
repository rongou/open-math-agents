import OMAStatements.S_mo_512051
theorem OMA.solution : type_of% @OMA.S_mo_512051.main := by
  intro n N _ r M hgen hrel hdet
  classical
  let ψ : (Fin N → ℤ) →+ Additive (ZMod n)ˣ :=
    { toFun := fun e => Additive.ofMul (∏ i, r i ^ e i)
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨e, he⟩ := hgen (Additive.toMul y)
    exact ⟨e, he⟩
  have hL : ψ.ker.index = n.totient := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
    change Nat.card (ZMod n)ˣ = _
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let Hsp : Submodule ℤ (Fin N → ℤ) := Submodule.span ℤ (Set.range fun i => M i)
  have hidx := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin N)) Hsp (Module.Basis.span hli)
  rw [show ((↑) ∘ Module.Basis.span hli : Fin N → Fin N → ℤ) = fun i => M i from
      funext (Module.Basis.coe_span_apply hli), Pi.basisFun_det] at hidx
  change M.det.natAbs = _ at hidx
  have hle' : Hsp ≤ ψ.ker.toIntSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact hrel j
  have hdvd := AddSubgroup.index_dvd_of_le (show Hsp.toAddSubgroup ≤ ψ.ker from fun x hx => hle' hx)
  rw [hL] at hdvd
  rw [show Hsp.toAddSubgroup.index = M.det.natAbs from by rw [hidx]; rfl] at hdvd
  exact Int.natCast_dvd.mpr hdvd
