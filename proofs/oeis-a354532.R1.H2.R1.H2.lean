import OMAReductions.R_oeis_a354532_R1_H2_R1

-- Credit: @GearoidDC
-- OEIS A354532, step H2. The sieve below only uses finite residue sets.
namespace A354532Sieve

-- The quotient after removing a single factor of three.
private def D (t : ℕ) := (64 * 1024 ^ t + 29) / 3
private def B : ℕ := 628266038400
private def primes : List ℕ := [2,3,5,7,11,13,19,31]

private theorem period (u : ℕ) :
    (64 * 1024 ^ (u + 1 + 18)) % (3*B) = (64 * 1024 ^ (u+1)) % (3*B) := by
  have h : 64 * 1024 ^ 19 ≡ 64 * 1024 ^ 1 [MOD 3*B] := by decide
  rw [show u+1+18 = 19+u by omega, show u+1 = 1+u by omega, pow_add, pow_add 1024 1 u,
      ← mul_assoc, ← mul_assoc]
  exact h.mul_right _

private theorem reduceD (u : ℕ) : D (u+1) % B = D (u%18+1) % B := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u < 18
    · rw [Nat.mod_eq_of_lt hu]
    have he : D (u+1) % B = D (u-18+1) % B := by
      unfold D
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
        show u+1 = u-18+1+18 by omega, Nat.add_mod, period, ← Nat.add_mod]
    rw [he, ih (u-18) (by omega), Nat.mod_eq_sub_mod (show 18 ≤ u by omega) |>.symm]

-- A certificate is a list containing 1, stable under all possible prime
-- factors, and missing the proposed quotient residue.
private def cert (v m : ℕ) (s : List ℕ) : Bool :=
  decide (m ∣ B) && s.contains (1 % m) && !(s.contains (v % m)) &&
  primes.all (fun p => decide (v % p ≠ 0) || s.all (fun x => s.contains (p*x%m)))

private theorem exclude {d v m : ℕ} {s : List ℕ}
    (hd : d ≠ 0) (hv : d % B = v)
    (hp : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ primes)
    (hc : cert v m s = true) : False := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hm, h1⟩, hn⟩, hs⟩ := hc
  have aux (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ p ∣ d) : l.prod % m ∈ s := by
    induction l with
    | nil => exact h1
    | cons p l ih =>
      obtain ⟨hpr, hpd⟩ := hl p (by simp)
      have hmem := hp p hpr hpd
      have hb : p ∣ B := by
        simp [primes] at hmem
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hz : v % p = 0 := by rw [← hv, Nat.mod_mod_of_dvd _ hb, Nat.mod_eq_zero_of_dvd hpd]
      have h := (hs p hmem).resolve_left (not_not.mpr hz)
      have hx := h _ (ih (fun q hq => hl q (by simp [hq])))
      rwa [Nat.mul_mod_mod, ← List.prod_cons] at hx
  have a := aux d.primeFactorsList (fun p => (Nat.mem_primeFactorsList hd).mp)
  rw [Nat.prod_primeFactorsList hd, ← Nat.mod_mod_of_dvd d hm, hv] at a
  simp [a] at hn


set_option maxHeartbeats 4000000 in
private theorem sieve (u : ℕ) (hp : ∀ p : ℕ, p.Prime → p ∣ D (u+1) → p ∈ primes) : False := by
  have hd : D (u+1) ≠ 0 := by unfold D; omega
  have hv := reduceD u
  have hu := Nat.mod_lt u (by decide : 0 < 18)
  interval_cases u % 18
  · exact exclude (m := 76) (s := [1, 3, 5, 9, 15, 17, 25, 27, 31, 45, 49, 51, 59, 61, 67, 71, 73, 75]) hd hv hp (by decide +kernel)
  · exact exclude (m := 3) (s := [1]) hd hv hp (by decide +kernel)
  · exact exclude (m := 13) (s := [1, 5, 8, 12]) hd hv hp (by decide +kernel)
  · exact exclude (m := 308) (s := [1, 3, 9, 13, 17, 25, 27, 31, 37, 39, 41, 43, 47, 51, 53, 59, 61, 73, 75, 79, 81, 93, 95, 101, 103, 107, 111, 113, 115, 117, 123, 127, 129, 137, 141, 145, 151, 153, 159, 169, 173, 177, 183, 199, 211, 219, 221, 223, 225, 237, 239, 241, 243, 251, 263, 279, 285, 289, 293, 303]) hd hv hp (by decide +kernel)
  · exact exclude (m := 13) (s := [1, 5, 8, 12]) hd hv hp (by decide +kernel)
  · exact exclude (m := 148) (s := [1, 31, 43, 73]) hd hv hp (by decide +kernel)
  · exact exclude (m := 200) (s := [1, 3, 5, 9, 13, 15, 25, 27, 31, 37, 39, 41, 43, 45, 49, 53, 65, 67, 71, 75, 77, 79, 81, 83, 89, 93, 107, 111, 117, 119, 121, 123, 125, 129, 133, 135, 147, 151, 155, 157, 159, 161, 163, 169, 173, 175, 185, 187, 191, 195, 197, 199]) hd hv hp (by decide +kernel)
  · exact exclude (m := 3) (s := [1]) hd hv hp (by decide +kernel)
  · exact exclude (m := 13) (s := [1, 5, 8, 12]) hd hv hp (by decide +kernel)
  · exact exclude (m := 308) (s := [1, 3, 9, 13, 17, 25, 27, 31, 37, 39, 41, 43, 47, 51, 53, 59, 61, 73, 75, 79, 81, 93, 95, 101, 103, 107, 111, 113, 115, 117, 123, 127, 129, 137, 141, 145, 151, 153, 159, 169, 173, 177, 183, 199, 211, 219, 221, 223, 225, 237, 239, 241, 243, 251, 263, 279, 285, 289, 293, 303]) hd hv hp (by decide +kernel)
  · exact exclude (m := 200) (s := [1, 5, 19, 25, 29, 31, 41, 59, 69, 71, 75, 81, 95, 99, 109, 111, 121, 125, 139, 145, 149, 151, 155, 161, 175, 179, 189, 191]) hd hv hp (by decide +kernel)
  · exact exclude (m := 37) (s := [1, 6, 31, 36]) hd hv hp (by decide +kernel)
  · exact exclude (m := 76) (s := [1, 3, 5, 9, 15, 17, 25, 27, 31, 45, 49, 51, 59, 61, 67, 71, 73, 75]) hd hv hp (by decide +kernel)
  · exact exclude (m := 3) (s := [1]) hd hv hp (by decide +kernel)
  · exact exclude (m := 13) (s := [1, 5, 8, 12]) hd hv hp (by decide +kernel)
  · exact exclude (m := 9) (s := [0, 1, 3, 4, 7]) hd hv hp (by decide +kernel)
  · exact exclude (m := 13) (s := [1, 5, 8, 12]) hd hv hp (by decide +kernel)
  · exact exclude (m := 1664) (s := [1, 31, 961, 1503]) hd hv hp (by decide +kernel)

end A354532Sieve
open A354532Sieve

theorem oma_aux_169b63fdaa : OMA.R_oeis_a354532_R1.H2 := by
  intro k hk hk5 smooth
  obtain ⟨j,hj⟩ := hk
  obtain ⟨a,ha⟩ := hk5
  by_contra h
  let u := (k-15)/10
  have he : k+1 = 6 + 10*(u+1) := by unfold u; omega
  have eqn : 2^(k+1) + 29 = 64 * 1024^(u+1) + 29 := by
    rw [he, pow_add, pow_mul]
    rfl
  have hd : D (u+1) ∣ 2^(k+1) + 29 := by
    have ht : 3 ∣ 64 * 1024^(u+1) + 29 := by
      have ht : 1024^(u+1) ≡ 1 [MOD 3] := by
        simpa using (show 1024 ≡ 1 [MOD 3] by decide).pow (u+1)
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, show 1024^(u+1)%3 = 1%3 from ht]
    rw [eqn]
    exact ⟨3, (Nat.div_mul_cancel ht).symm⟩
  apply sieve u
  intro p pp pd
  have pn := dvd_trans pd hd
  have pb := smooth p pp pn
  have sq : 2^(k+1) = (2^(j+1))^2 := by rw [← pow_mul, show k+1 = (j+1)*2 by omega]
  have h29 : p ≠ 29 := by
    rintro rfl
    have he' := (Nat.dvd_add_iff_left (dvd_refl 29)).mpr pn
    exact (by decide : ¬ 29 ∣ 2) (pp.dvd_of_dvd_pow he')
  have hsq : ∃ x : Fin p, (x.val ^ 2 + 29) % p = 0 := by
    refine ⟨⟨2^(j+1)%p, Nat.mod_lt _ pp.pos⟩, ?_⟩
    rw [sq] at pn
    change ((2^(j+1)%p)^2 + 29)%p = 0
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd pn
  have table : ∀ q : Fin 32, q.val.Prime → q.val ≠ 29 →
      (∃ x : Fin q.val, (x.val ^ 2 + 29) % q.val = 0) → q.val ∈ primes := by decide
  exact table ⟨p, by omega⟩ pp h29 hsq

theorem OMA.solution : OMA.R_oeis_a354532_R1_H2_R1.H2 := by
  dsimp only [OMA.R_oeis_a354532_R1_H2_R1.H2]
  intros
  have aux2 := oma_aux_169b63fdaa
  dsimp only [OMA.R_oeis_a354532_R1.H2] at aux2
  apply aux2
  all_goals assumption
