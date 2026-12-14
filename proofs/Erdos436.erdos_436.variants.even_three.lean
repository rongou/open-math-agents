import FormalConjectures.ErdosProblems.«436»

/-!
# `Λ(k, 3) = ∞` for even `k`

Take a prime `p ≡ 3` modulo `4 * ∏ m` over the `m ≤ N + 2` with `m ≡ 2 (mod 3)` (Dirichlet).
For such `m`, the Jacobi symbol `J(m | p)` depends only on `p` modulo `4 * m`, so
`J(m | p) = J(m | 3) = J(2 | 3) = -1`: `m` is not even a square modulo `p`. One of any three
consecutive integers is `≡ 2 (mod 3)`, so no run of three `k`th power residues starts below `N`.
-/

open Filter Erdos436

theorem OMA.solution : type_of% @Erdos436.erdos_436.variants.even_three := by
  rintro k - ⟨j, rfl⟩
  refine ENat.eq_top_iff_forall_ge.2 fun N => le_limsup_of_frequently_le' ?_
  rw [frequently_inf_principal, frequently_atTop]
  intro a
  have hc : Nat.Coprime 3 (4 * ∏ m ∈ (Finset.range (N + 3)).filter (· % 3 = 2), m) :=
    Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.prod_right fun m hm => by
      rw [Nat.Coprime, Nat.gcd_rec, (Finset.mem_filter.1 hm).2]; rfl)
  obtain ⟨p, hpa, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (a + 2) (fun h => by simp [h] at hc) hc
  have := Fact.mk hp
  refine ⟨p, by omega, hp, le_iInf₂ fun n ⟨hn, h⟩ => Nat.cast_le.2 (not_lt.1 fun hlt => ?_)⟩
  obtain ⟨i, hi, h3⟩ : ∃ i < 3, (n + i) % 3 = 2 := by
    rcases (by omega : n % 3 = 2 ∨ (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2) with c | c | c
    exacts [⟨0, by omega, c⟩, ⟨1, by omega, c⟩, ⟨2, by omega, c⟩]
  obtain ⟨-, x, hx⟩ := h i hi
  have h4 := hmod.of_dvd (mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem (fun m => m)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega : n + i < N + 3), h3⟩)))
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 3 < 4 * (n + i))] at h4
  refine ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := (n + i : ℕ)).1 ?_ ⟨x ^ j, by rw [← pow_add, hx]; simp⟩
  rw [jacobiSym.mod_right' _ (hp.odd_of_ne_two (by omega)), h4,
    jacobiSym.mod_left' (a₂ := 2) (by push_cast; omega), jacobiSym.at_two (by decide)]
  rfl
