import OMAStatements.S_mo_408513
import Mathlib

open OMA.S_mo_408513 Finset

lemma P2 (m n q : ℕ) (hm : 1 < m) (hq : q.Prime) (hmq : m ≤ q) (hmqn : m * q ≤ n) :
    ∃ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F ∧ F.card = q ^ 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hq.pos
  have := Fact.mk hq
  let e : Fin m × ZMod (q + 1) → Fin n := fun p => Fin.castLE hmqn (finProdFinEquiv p)
  have he : e.Injective := (Fin.castLE_injective _).comp finProdFinEquiv.injective
  let L : ZMod (q + 1) × ZMod (q + 1) → Finset (Fin n) :=
    fun ab => univ.image fun i : Fin m => e (i, ab.1 * i.val + ab.2)
  have key : ∀ a b a' b' : ZMod (q + 1), ∀ i j : Fin m, i ≠ j → a * i.val + b = a' * i.val + b' →
      a * j.val + b = a' * j.val + b' → (a, b) = (a', b') := by
    intro a b a' b' i j hij h1 h2
    obtain h | h := mul_eq_zero.1 (show (a - a') * ((i.val : ZMod (q + 1)) - j.val) = 0 by
      linear_combination h1 - h2)
    · obtain rfl := sub_eq_zero.1 h; simp_all
    · rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      exact (hij (Fin.ext h)).elim
  have mem : ∀ a b a' b' (i : Fin m), e (i, a * i.val + b) ∈ L (a', b') →
      a * i.val + b = a' * i.val + b' := fun a b a' b' i h => by
    obtain ⟨i', -, h⟩ := Finset.mem_image.1 h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (he h); exact h.symm
  refine ⟨univ.image L, ⟨fun A hA => ?_, fun A hA B hB hAB => ?_⟩, ?_⟩
  · obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hA
    rw [card_image_of_injective _ fun i j h => congrArg Prod.fst (he h)]; simp
  · obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨⟨a', b'⟩, -, rfl⟩ := Finset.mem_image.1 hB
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.1 hx
    obtain ⟨hy, hy'⟩ := Finset.mem_inter.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    by_cases hij : i = j
    · rw [hij]
    · exact (hAB (by rw [key _ _ _ _ _ _ hij (mem _ _ _ _ _ hx') (mem _ _ _ _ _ hy')])).elim
  · rw [card_image_of_injective _ fun ⟨a, b⟩ ⟨a', b'⟩ h => key _ _ _ _ ⟨0, by omega⟩ ⟨1, hm⟩
      (by simp [Fin.ext_iff]) (mem _ _ _ _ _ (by rw [← h]; exact mem_image_of_mem _ (mem_univ _)))
      (mem _ _ _ _ _ (by rw [← h]; exact mem_image_of_mem _ (mem_univ _)))]
    simp [sq]

theorem OMA.solution : type_of% @OMA.S_mo_408513.main := by
  refine ⟨fun m n _ _ F ⟨hc, hi⟩ => ?_, P2, fun m n hm hn => ?_⟩
  · have e (s : Finset (Fin n)) : s.offDiag.card = s.card * (s.card - 1) := by
      rw [offDiag_card, Nat.mul_sub_one]
    calc F.card * (m * (m - 1)) = (F.biUnion offDiag).card := by
          rw [card_biUnion fun A hA B hB h => disjoint_left.2 fun ⟨x, y⟩ h1 h2 => by
            simp only [mem_offDiag] at h1 h2
            have := card_le_card (show {x, y} ⊆ A ∩ B by intro z; simp; rintro (rfl | rfl) <;> tauto)
            rw [card_pair h1.2.2] at this; linarith [hi A hA B hB h],
            sum_congr rfl fun A hA => by rw [e, hc A hA]]
          simp
      _ ≤ (univ : Finset (Fin n)).offDiag.card := card_le_card fun p hp => by
        simp only [mem_biUnion, mem_offDiag] at hp ⊢; obtain ⟨_, _, h⟩ := hp; exact ⟨mem_univ _, mem_univ _, h.2.2⟩
      _ = _ := by rw [e]; simp
  · have hk := (Nat.le_div_iff_mul_le (show 0 < m by omega)).2 (show 2 * m * m ≤ n by nlinarith)
    obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / m / 2) (by omega)
    obtain ⟨F, hF, hc⟩ := P2 m n q hm hq (by omega)
      ((Nat.mul_le_mul_left m (show q ≤ n / m by omega)).trans (Nat.mul_div_le n m))
    refine ⟨F, hF, ?_⟩
    have := Nat.div_add_mod n m
    have := Nat.mod_lt n (show 0 < m by omega)
    have := Nat.mul_le_mul_left m (show n / m + 1 ≤ 2 * q by omega)
    have : n < 2 * m * q := by nlinarith
    rw [hc]; nlinarith
