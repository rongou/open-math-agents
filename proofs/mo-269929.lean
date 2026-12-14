import OMAStatements.S_mo_269929

open OMA.S_mo_269929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269929.main) := by
  intro H
  have := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 3) (L := GaloisField 2 6)
    (by norm_num [GaloisField.finrank])
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) (GaloisField.finrank 2 (by norm_num))
  apply (H 2 6 2 _ (GaloisField.card 2 6 (by norm_num)) (by norm_num) ![1, 3] (by unfold colExp; decide)
    (ZMod 2) (by rw [Nat.card_zmod]; decide) _).mp _ (b.linearIndependent.map' φ.toLinearMap
      (LinearMap.ker_eq_bot.mpr φ.toRingHom.injective))
  exact Matrix.det_zero_of_column_eq (i := 0) (j := 2) (by decide) fun i =>
    show φ (b i) ^ 2 ^ 0 = φ (b i) ^ 2 ^ 3 by
      rw [pow_zero, pow_one, ← map_pow, ← GaloisField.card 2 3 (by norm_num), ← Fintype.card_eq_nat_card,
        FiniteField.pow_card]

