import OMAReductions.R_oeis_a398403_R1

-- Step oeis-a398403.R1.H1: hypothesis H1 of reduction oeis-a398403.R1
-- Credit: @absane

/-!
One witness works for every `bound ≤ 104850`: `r = 104851`, `s = (r^2 + 2) / 3 = 3664577401`.
The runs factor as `r^2 = r * r`, `r^2 + 1 = 2 * 5496866101`, `r^2 + 2 = 3 * s`, and
`s^2 = s * s`, `s^2 + 1 = 2 * 6714563763959957401`, `s^2 + 2 = 3 * 4476375842639971601`.
The large primes are certified by Lucas' test (`lucas_primality`); every prime factor of `n - 1`
is below `2 * 10^5` and checked by `norm_num`.
-/

namespace OMA.A398403H1

open OMA.S_oeis_a398403

theorem prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n - 1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n) ^ (n - 1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n) ^ ((n - 1) / x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

theorem p_r : Nat.Prime 104851 := by norm_num

theorem p_s : Nat.Prime 3664577401 := by
  refine prime_of_lucas_list 3664577401 23
    [(2, 3), (3, 1), (5, 2), (11, 1), (233, 1), (2383, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem p_u : Nat.Prime 5496866101 := by
  refine prime_of_lucas_list 5496866101 7
    [(2, 2), (3, 2), (5, 2), (11, 1), (233, 1), (2383, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem p_t : Nat.Prime 4476375842639971601 := by
  refine prime_of_lucas_list 4476375842639971601 3
    [(2, 4), (5, 2), (11, 1), (29, 1), (233, 1), (463, 1), (2383, 1), (136463, 1)]
    (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem p_v : Nat.Prime 6714563763959957401 := by
  refine prime_of_lucas_list 6714563763959957401 14
    [(2, 3), (3, 1), (5, 2), (11, 1), (29, 1), (233, 1), (463, 1), (2383, 1), (136463, 1)]
    (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem run_r : BeginsSemiprimeRun 104851 :=
  ⟨⟨104851, 104851, p_r, p_r, by norm_num⟩, ⟨2, 5496866101, Nat.prime_two, p_u, by norm_num⟩,
    ⟨3, 3664577401, Nat.prime_three, p_s, by norm_num⟩⟩

theorem run_s : BeginsSemiprimeRun 3664577401 :=
  ⟨⟨3664577401, 3664577401, p_s, p_s, by norm_num⟩,
    ⟨2, 6714563763959957401, Nat.prime_two, p_v, by norm_num⟩,
    ⟨3, 4476375842639971601, Nat.prime_three, p_t, by norm_num⟩⟩

end OMA.A398403H1

open OMA.A398403H1 in
theorem OMA.solution : OMA.R_oeis_a398403_R1.H1 := fun bound hb =>
  ⟨104851, 3664577401, by omega, p_r, by norm_num, run_r, run_s⟩
