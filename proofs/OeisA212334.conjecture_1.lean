import FormalConjectures.OEIS.«212334»

/-!
Proof of Peter Bala's conjecture `a p ≡ 1 (mod p ^ 5)` for primes `p ≥ 5`.
-/

open Finset

theorem OMA.solution : type_of% @OeisA212334.conjecture_1 := by
  intro p hp hp5
  have hp57 : p = 5 ∨ 7 ≤ p := by
    by_contra h
    have hp6 : p = 6 := by omega
    subst hp6
    exact absurd hp (by decide)
  rcases hp57 with rfl | hp7
  · decide
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  let s (k : ℕ) : ℕ := p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2
  have hP : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hcop {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : k.Coprime (p ^ 5) :=
    Nat.Coprime.pow_right 5 (Nat.coprime_of_lt_prime (by omega) hkp hp).symm
  have hs : ∀ k, 1 ≤ k → k < p →
      (k : ZMod (p ^ 5)) ^ 4 * (s k : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) ^ 4 - p ^ 3 * k := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _; have h : s 1 = p * (p - 1) * p ^ 2 := by simp [s]
      rw [h]; push_cast [Nat.cast_sub hp.one_le]; ring
    | succ k hk1 ih =>
      intro hkp
      have ih := ih (by omega)
      have h1 := Nat.choose_succ_right_eq p k
      have h2 := Nat.choose_succ_right_eq (p - 1) k
      have h3 : (p + k) * (p + k - 1).choose k = (p + k).choose (k + 1) * (k + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p + k)] using Nat.add_one_mul_choose_eq (p + k - 1) k
      have hrecN : (k + 1) ^ 4 * s (k + 1) = (p - k) * (p - 1 - k) * (p + k) ^ 2 * s k := by
        dsimp [s]
        calc (k + 1) ^ 4 * (p.choose (k + 1) * (p - 1).choose (k + 1) * (p + k).choose (k + 1) ^ 2)
            = (p.choose (k + 1) * (k + 1)) * ((p - 1).choose (k + 1) * (k + 1)) *
                ((p + k).choose (k + 1) * (k + 1)) ^ 2 := by ring
          _ = _ := by rw [h1, h2, ← h3]; ring
      have hrec := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) hrecN
      rw [Nat.sub_sub] at hrec
      push_cast [Nat.cast_sub (show k ≤ p by omega), Nat.cast_sub (show 1 + k ≤ p by omega)] at hrec
      refine (((ZMod.isUnit_iff_coprime k (p ^ 5)).2 (hcop hk1 (by omega))).pow 4).mul_left_cancel ?_
      push_cast
      linear_combination (k : ZMod (p ^ 5)) ^ 4 * hrec +
        ((p : ZMod (p ^ 5)) - k) * (p - (1 + k)) * (p + k) ^ 2 * ih +
        ((p : ZMod (p ^ 5)) ^ 3 - (k + 1) * p ^ 2 - 2 * k ^ 2 * p + 2 * k ^ 2 * (k + 1)) * hP
  have hinv : ∀ k ∈ Ico 1 p, (k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹ = 1 := fun k hk =>
    ZMod.coe_mul_inv_eq_one k (hcop (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
  have hpair : ∀ k ∈ Ico 1 p, (s k : ZMod (p ^ 5)) + s (p - k) =
      5 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 := fun k hk => by
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have h1 := hs k hk1 hkp
    have h2 := hs (p - k) (by omega) (by omega)
    have hu := (ZMod.isUnit_iff_coprime (p - k) (p ^ 5)).2 (hcop (by omega) (by omega))
    rw [Nat.cast_sub hkp.le] at h2 hu
    have hadd : (k : ZMod (p ^ 5)) ^ 4 * ((s k : ZMod (p ^ 5)) + s (p - k)) = 5 * p ^ 4 :=
      (hu.pow 4).mul_left_cancel <| by
        linear_combination ((p : ZMod (p ^ 5)) - k) ^ 4 * h1 + (k : ZMod (p ^ 5)) ^ 4 * h2 +
          (-4 * (p : ZMod (p ^ 5)) ^ 3 + 15 * p ^ 2 * k - 20 * p * k ^ 2 + 10 * k ^ 3) * hP
    have hinv4 : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 1 := by
      rw [← mul_pow, hinv k hk, one_pow]
    linear_combination ((k : ZMod (p ^ 5))⁻¹) ^ 4 * hadd - ((s k : ZMod (p ^ 5)) + s (p - k)) * hinv4
  let φ := ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)
  have hsum0 : φ (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4) = 0 := by
    have hφ : ∀ k ∈ Ico 1 p, φ (((k : ZMod (p ^ 5))⁻¹) ^ 4) = ((k : ZMod p)⁻¹) ^ 4 := fun k hk => by
      have h := congrArg φ (hinv k hk)
      rw [map_mul, map_natCast, map_one] at h
      rw [map_pow, eq_inv_of_mul_eq_one_right h]
    rw [map_sum, sum_congr rfl hφ]
    have h1 : ∑ x : ZMod p, x⁻¹ ^ 4 = 0 := by
      rw [← FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by rw [ZMod.card]; omega)]
      exact Equiv.sum_comp (Equiv.inv (ZMod p)) (· ^ 4)
    have h2 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 4 = ∑ x : ZMod p, x⁻¹ ^ 4 :=
      sum_nbij' (fun k => (k : ZMod p)) ZMod.val (by simp)
        (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk))
        (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos, h1] at h2
    simpa using h2
  have hzero : (p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 0 := by
    set x := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4
    have h : ((x.val : ℕ) : ZMod p) = 0 := by rw [← hsum0, ← map_natCast φ, ZMod.natCast_zmod_val]
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h
    rw [← ZMod.natCast_zmod_val x, hm]; push_cast; linear_combination (m : ZMod (p ^ 5)) * hP
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 5)).2
      (Nat.Coprime.pow_right 5 ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)))
  have hS : ∑ k ∈ Ico 1 p, (s k : ZMod (p ^ 5)) = 0 := h2u.mul_left_cancel <| by
    rw [two_mul, mul_zero]
    nth_rw 2 [← show ∑ k ∈ Ico 1 p, (s (p - k) : ZMod (p ^ 5)) = ∑ k ∈ Ico 1 p, (s k : ZMod (p ^ 5)) by
      simpa using sum_Ico_reflect (fun k => (s k : ZMod (p ^ 5))) 1 (Nat.le_succ p)]
    rw [← sum_add_distrib, sum_congr rfl hpair, ← mul_sum, mul_assoc, hzero, mul_zero]
  have ha : OeisA212334.a p = 1 + ∑ k ∈ Ico 1 p, s k := by
    rw [OeisA212334.a, if_neg hp.ne_zero, range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos]; simp [s]
  have h := (ZMod.natCast_eq_natCast_iff' (OeisA212334.a p) 1 (p ^ 5)).1 (by
    rw [ha]; push_cast; rw [hS, add_zero])
  rwa [Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt)] at h
