import OMAStatements.S_mo_386920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386920.main := by
  intro p _ G _ _ _ _ U hU f
  have hfin : Finite (G ⧸ U) := AddSubgroup.quotient_finite_of_isOpen U hU
  have hFI : U.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  set n := U.index with hn
  have hn0 : (n : ℚ_[p]) ≠ 0 := by
    exact_mod_cast hFI.index_ne_zero
  have hmem : ∀ g : G, n • g ∈ U := fun g => U.nsmul_index_mem g
  let F : G →+ ℚ_[p] :=
    { toFun := fun g => f ⟨n • g, hmem g⟩ / n
      map_zero' := by
        have : (⟨n • (0 : G), hmem 0⟩ : U) = 0 := by ext; simp
        simp only [this, map_zero, zero_div]
      map_add' := by
        intro a b
        have : (⟨n • (a + b), hmem (a + b)⟩ : U) = ⟨n • a, hmem a⟩ + ⟨n • b, hmem b⟩ := by
          ext; simp [smul_add]
        rw [this, map_add, add_div] }
  refine ⟨F, ?_, ?_⟩
  · intro u
    show f ⟨n • (u : G), hmem u⟩ / n = f u
    have : (⟨n • (u : G), hmem u⟩ : U) = n • u := by ext; simp
    rw [this, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ hn0]
  · intro F' hF'
    ext g
    show F' g = f ⟨n • g, hmem g⟩ / n
    rw [eq_div_iff hn0, ← hF', mul_comm, ← nsmul_eq_mul]
    simp [map_nsmul]
