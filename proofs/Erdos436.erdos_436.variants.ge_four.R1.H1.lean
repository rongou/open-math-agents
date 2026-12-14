import OMAReductions.R_Erdos436_erdos_436_variants_ge_four_R1

/-!
Let `2k+1` be the product of the odd numbers below `2M`, and by Dirichlet take a prime `p > B`
with `p ≡ 1 + 4(2k+1) (mod 8(2k+1))`. The Jacobi symbol `J(a | p)` depends only on `p` modulo
`4a`: `J(2 | p) = J(2 | 5) = -1`, and `J(q | p) = J(q | 1) = 1` for every odd prime `q ≤ M`.
-/

theorem OMA.solution : OMA.R_Erdos436_erdos_436_variants_ge_four_R1.H1 := by
  intro M B
  obtain ⟨k, hk⟩ : Odd (∏ i ∈ Finset.range M, (2 * i + 1)) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ => odd_two_mul_add_one i
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B + 2) (q := 8 * (2 * k + 1))
    (by omega) (Nat.isCoprime_iff_coprime.1 ⟨-8 * k - 3, 4 * k + 2, by push_cast; ring⟩ :
      Nat.Coprime (8 * k + 5) _)
  have := Fact.mk hp
  have ho := hp.odd_of_ne_two (by omega)
  refine ⟨p, by omega, hp, fun ⟨x, hx⟩ => ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := 2).1 ?_
    ⟨x, by push_cast; rw [← hx, sq]⟩, fun q hq hq2 hqM => ?_⟩
  · have h8 := hmod.of_dvd (dvd_mul_right 8 (2 * k + 1))
    unfold Nat.ModEq at h8
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, jacobiSym.mod_right' 2 ho, show p % (4 * 2) = 5 by omega]
    norm_num
  · have := Nat.odd_iff.1 hq2
    have := hq.two_le
    obtain ⟨t, ht⟩ : q ∣ 2 * k + 1 := by
      rw [← hk, show q = 2 * (q / 2) + 1 by omega]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    have h1 : p % (4 * q) = 1 := by
      rw [show p % (4 * q) = (8 * k + 5) % (4 * q) from hmod.of_dvd (mul_dvd_mul (by norm_num : 4 ∣ 8) ⟨t, ht⟩),
        show 8 * k + 5 = 1 + 4 * q * t by rw [mul_assoc, ← ht]; ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨y, hy⟩ := ZMod.isSquare_of_jacobiSym_eq_one (a := q)
      (by rw [jacobiSym.mod_right' q ho, h1, jacobiSym.one_right])
    exact ⟨y, by rw [sq]; exact_mod_cast hy.symm⟩
