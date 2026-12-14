import OMAStatements.S_mo_392985

open OMA.S_mo_392985

namespace OMA.P_mo_392985

lemma mod_lt_iff_le_add_mod {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    b % d < a % d ↔ d ≤ a % d + (b - a) % d := by
  have h1 : a % d < d := Nat.mod_lt a hd
  have h2 : (b - a) % d < d := Nat.mod_lt (b - a) hd
  have hb : b % d = (a % d + (b - a) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hab]
  rw [hb]
  by_cases h : d ≤ a % d + (b - a) % d
  · have hsub : (a % d + (b - a) % d) % d = a % d + (b - a) % d - d := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : (a % d + (b - a) % d) % d = a % d + (b - a) % d :=
      Nat.mod_eq_of_lt (by omega)
    omega

end OMA.P_mo_392985

theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hB
  haveI : Fact q.Prime := ⟨hq⟩
  unfold totalDescents totalValuations
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hprime_lt : primeAt i < primeAt (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self i)
  have hle : primeAt i - 1 ≤ primeAt (i + 1) - 1 := by omega
  rw [padicValNat_choose hle (hB i hi_lt), Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hd : 0 < q ^ m := pow_pos hq.pos m
  simp only [OMA.P_mo_392985.mod_lt_iff_le_add_mod hle hd]
