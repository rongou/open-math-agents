import OMAStatements.S_mo_359309
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace OMA.P_mo_359309

private lemma neg_one_ne_one_of_odd_card {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (-1 : F) ≠ 1 := by
  intro h
  have h2 : (2 : F) = 0 := by
    have : (1 : F) + 1 = 0 := by
      calc
        (1 : F) + 1 = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hchar : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using h2)
  obtain ⟨n, hn⟩ := FiniteField.card F 2
  have hn1 : 1 ≤ n.val := n.prop
  have heven : Even (Fintype.card F) := by
    rw [hn.2]
    refine ⟨2 ^ (n.val - 1), ?_⟩
    have hpow : 2 ^ n.val = 2 * 2 ^ (n.val - 1) := by
      cases hk : n.val with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    omega
  rcases hodd with ⟨a, ha⟩
  rcases heven with ⟨b, hb⟩
  omega

end OMA.P_mo_359309

theorem OMA.solution : type_of% @OMA.S_mo_359309.main := by
  intro F _ _ _ hodd
  have hneg1 : (-1 : F) ≠ 1 := OMA.P_mo_359309.neg_one_ne_one_of_odd_card hodd
  let squaresF : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  let squaresP1 : Finset (Option F) := Finset.univ.image (Option.map (fun x : F => x ^ 2))
  have h0_mem : (0 : F) ∈ squaresF := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by ring⟩
  have hnz_card : 2 * (squaresF.erase 0).card = Fintype.card F - 1 := by
    have hmaps : ∀ x ∈ (Finset.univ.erase (0 : F)), x ^ 2 ∈ squaresF.erase 0 := by
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨pow_ne_zero 2 hx.1, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib2 : ∀ y ∈ squaresF.erase 0,
        ((Finset.univ.erase (0 : F)).filter (fun x => x ^ 2 = y)).card = 2 := by
      intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hy.2
      have ha0 : a ≠ 0 := by
        intro h; apply hy.1; rw [← ha, h]; ring
      have hane : a ≠ -a := by
        intro h
        have h' : (1 : F) = -1 := by
          apply mul_right_cancel₀ ha0
          simpa [one_mul, neg_mul] using h
        exact hneg1 h'.symm
      have hset : (Finset.univ.erase (0 : F)).filter (fun x => x ^ 2 = y) = {a, -a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩
          rw [← ha] at hx
          exact sq_eq_sq_iff_eq_or_eq_neg.1 hx
        · rintro (rfl | rfl)
          · exact ⟨ha0, ha⟩
          · exact ⟨neg_ne_zero.2 ha0, by rw [neg_sq, ha]⟩
      rw [hset, Finset.card_pair hane]
    have hsum : (Finset.univ.erase (0 : F)).card = (squaresF.erase 0).card * 2 := by
      rw [hfib, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at hsum
    omega
  have h1 : (squaresF.erase 0).card = (Fintype.card F - 1) / 2 := by omega
  have h2 : squaresF.card = (Fintype.card F + 1) / 2 := by
    have hcard := Finset.card_erase_add_one h0_mem
    rcases hodd with ⟨k, hk⟩
    omega
  have hP1 : squaresP1 = insert none (squaresF.image some) := by
    ext o
    simp only [squaresP1, squaresF, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert]
    cases o with
    | none =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨none, rfl⟩
    | some y =>
      constructor
      · rintro ⟨o', ho'⟩
        cases o' with
        | none => cases ho'
        | some x =>
          right
          exact ⟨y, ⟨x, by simpa using ho'⟩, rfl⟩
      · rintro (h | ⟨_, ⟨x, rfl⟩, h⟩)
        · cases h
        · cases h
          exact ⟨some x, rfl⟩
  have h3 : squaresP1.card = (Fintype.card F - 1) / 2 + 2 := by
    rw [hP1, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective F)]
    rcases hodd with ⟨k, hk⟩
    omega
  exact ⟨h1, h2, h3⟩
