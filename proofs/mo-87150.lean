import OMAStatements.S_mo_87150
import Mathlib

namespace OMA.P_mo_87150

open IsLocalRing

instance i : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem r : (residue ℤ_[2] (2 : ℤ_[2])) = 0 := by
  rw [residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p]
  exact_mod_cast Ideal.subset_span (Set.mem_singleton _)

theorem d (D : Derivation ℤ ℤ_[2] (ResidueField ℤ_[2])) : D = 0 := by
  ext x
  obtain ⟨n, -, m⟩ := PadicInt.exists_mem_range x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  obtain ⟨y, z⟩ := m
  have w : x = (n : ℤ_[2]) + 2 * y := by
    have e : x = (n : ℤ_[2]) + (x - n) := by ring
    rw [e, z]; push_cast; ring
  rw [w, D.map_add, D.leibniz]
  have a : D (n : ℤ_[2]) = 0 := D.map_natCast n
  have b : D (2 : ℤ_[2]) = 0 := by simpa using D.map_natCast 2
  rw [a, b, smul_zero, add_zero, zero_add, Algebra.smul_def]
  show (algebraMap ℤ_[2] (ResidueField ℤ_[2])) 2 * D y = 0
  rw [ResidueField.algebraMap_eq, r, zero_mul]

theorem f : ¬ IsField ℤ_[2] := by
  intro g
  have n : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  obtain ⟨b, e⟩ := g.mul_inv_cancel n
  have u : IsUnit (2 : ℤ_[2]) := ⟨⟨2, b, e, by rw [mul_comm]; exact e⟩, rfl⟩
  have m : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [← residue_eq_zero_iff]; exact r
  exact (mem_maximalIdeal _).mp m u

end OMA.P_mo_87150

open OMA.P_mo_87150 in
theorem OMA.solution : type_of% @OMA.S_mo_87150.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, d, ?_⟩
  rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_cotangentSpace_iff]
  exact f
