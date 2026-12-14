import OMAStatements.S_oeis_a060715

open OMA.S_oeis_a060715

/-!
For a prime p the divisor process produces exactly 1, ..., p - 1: proper divisors of p + d with
d < p are below p, and each 1 < d < p divides p + (d - p % d) with d - p % d < d (strong induction).
Translation by p (a preimage under an injective map) then identifies the two sets counted.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a060715.main := fun p hp => by
  have k : ∀ e d, e ∣ p + d → e < p + d → d < p → 0 < e ∧ e < p := by
    rintro e d ⟨_ | _ | k, h⟩ h1 h2 <;> constructor <;> nlinarith
  have h : D p = Set.Ioo 0 p := by
    refine subset_antisymm (fun d hd => hd _ ⟨fun _ h1 h2 => k _ 1 h1 h2 hp.one_lt, fun d hd e h1 h2 => k _ _ h1 h2 hd.2⟩) ?_
    rintro d ⟨h1, h2⟩ S ⟨hb, hc⟩
    induction d using Nat.strongRecOn with
    | _ d ih =>
    by_cases h3 : d ∣ p
    · rcases hp.eq_one_or_self_of_dvd d h3 with rfl | rfl
      exacts [hb 1 (one_dvd _) (by omega), by omega]
    have : _ ∧ _ ∧ _ ∧ _ := ⟨Nat.emod_pos_of_not_dvd h3, Nat.mod_lt p h1, Nat.div_add_mod p d, mul_add_one d (p / d)⟩
    refine hc (d - p % d) (ih _ ?_ ?_ ?_) d ⟨p / d + 1, ?_⟩ ?_ <;> omega
  rw [primeSums, a, h, ← Set.ncard_coe_finset, ← Set.ncard_preimage_of_injective_subset_range (add_right_injective p)]
  · simp [two_mul]
  · exact fun n hn => ⟨n - p, by simp at *; omega⟩
