import OMAStatements.S_mo_87770

open OMA.S_mo_87770

namespace OMA.P_mo_87770

lemma key : powerProduct 1 ({1, 1} : Multiset ℕ+) =
    powerProduct 1 ({2} : Multiset ℕ+) + (2 : ℚ) • powerProduct 1 (0 : Multiset ℕ+) := by
  have hs : ∀ r : ℕ+, powerSum 1 r =
      AddMonoidAlgebra.single (Pi.single (0 : Fin 1) (r.val : ℤ)) 1 +
        AddMonoidAlgebra.single (Pi.single (0 : Fin 1) (-(r.val : ℤ))) 1 := by
    intro r
    simp [powerSum]
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) + Pi.single 0 1 = Pi.single 0 2 := by
    rw [← Pi.single_add]; norm_num
  have h2 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) + Pi.single 0 (-1) = 0 := by
    rw [← Pi.single_add]; simp
  have h3 : (Pi.single (0 : Fin 1) (-1 : ℤ) : Fin 1 → ℤ) + Pi.single 0 1 = 0 := by
    rw [← Pi.single_add]; simp
  have h4 : (Pi.single (0 : Fin 1) (-1 : ℤ) : Fin 1 → ℤ) + Pi.single 0 (-1) = Pi.single 0 (-2) := by
    rw [← Pi.single_add]; norm_num
  have hpp1 : powerProduct 1 ({1, 1} : Multiset ℕ+) = powerSum 1 1 * powerSum 1 1 := by
    simp [powerProduct]
  have hpp2 : powerProduct 1 ({2} : Multiset ℕ+) = powerSum 1 2 := by
    simp [powerProduct]
  have hpp0 : powerProduct 1 (0 : Multiset ℕ+) = AddMonoidAlgebra.single 0 1 := by
    simp [powerProduct, AddMonoidAlgebra.one_def]
  rw [hpp1, hpp2, hpp0, hs, hs]
  simp only [PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat]
  simp only [add_mul, mul_add, AddMonoidAlgebra.single_mul_single, h1, h2, h3, h4, mul_one]
  rw [two_smul]
  abel

lemma not_li : ¬ LinearIndependent ℚ (powerProduct 1) := by
  intro hli
  let v : Fin 3 → Multiset ℕ+ := ![{1, 1}, {2}, 0]
  have hv : Function.Injective v := by
    intro i j h
    have hc := congrArg Multiset.card h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [v] at hc)
  have hl := hli.comp v hv
  have := Fintype.linearIndependent_iff.mp hl ![1, -1, -2] (by
    simp [Fin.sum_univ_three, v]
    rw [show (1 ::ₘ {1} : Multiset ℕ+) = {1, 1} from rfl, key]
    module) 0
  simp at this

end OMA.P_mo_87770

theorem OMA.solution : type_of% @OMA.S_mo_87770.main := by
  refine ⟨fun h => OMA.P_mo_87770.not_li (h 1 one_pos).1,
    fun h => OMA.P_mo_87770.not_li (h 1 one_pos).1⟩
