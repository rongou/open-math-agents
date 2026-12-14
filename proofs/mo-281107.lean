import OMAStatements.S_mo_281107

namespace Aux281107
open OMA.S_mo_281107

theorem rad_le {k n i : ℕ} (B : Matrix (Fin k) (Fin n) ℤ)
    (hi : i ≤ Module.finrank ℚ (Submodule.span ℚ
      (Set.range (fun a : Fin k => fun j : Fin n => (B a j : ℚ))))) :
    minimumRadius i (Submodule.span ℤ (Set.range (fun a : Fin k => B a)) : Set (Fin n → ℤ))
      ≤ Finset.univ.sup (fun a : Fin k => Finset.univ.sup (fun j : Fin n => (B a j).natAbs)) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (K := ℚ) (fun a : Fin k => fun j : Fin n => (B a j : ℚ))
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli] at hi
  let e : Fin i → κ := fun t => (Fintype.equivFin κ).symm (Fin.castLE hi t)
  have he : Function.Injective e := (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective hi)
  unfold minimumRadius
  apply Nat.sInf_le
  refine ⟨fun t => B (a (e t)), ?_, ?_⟩
  · exact hli.comp e he
  · intro t
    refine ⟨Submodule.subset_span ⟨a (e t), rfl⟩, fun j => ?_⟩
    exact (Finset.le_sup (f := fun j : Fin n => (B (a (e t)) j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun a : Fin k => Finset.univ.sup (fun j : Fin n => (B a j).natAbs)) (Finset.mem_univ (a (e t))))

end Aux281107

open OMA.S_mo_281107

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  refine ⟨1, one_pos, ?_⟩
  intro r k n i B hrk hkn hi1 hir V hV M LZ LQ
  have hir' : i ≤ Module.finrank ℚ V := hV ▸ hir
  have h1 : minimumRadius i LZ ≤ M := Aux281107.rad_le B hir'
  have h2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h3 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (1 * (i + Nat.log 2 M)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.sub_le _ _).trans (h1.trans (h2.le.trans h3))
