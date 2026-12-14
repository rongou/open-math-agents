import OMAStatements.S_oeis_a287799

namespace OMA.A287799

/-- Square-and-multiply: `pm a m f e` is `a ^ e` modulo `m` when `e < 2 ^ f`. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e => (if e % 2 = 1 then a else 1) * pm a m f (e/2) ^ 2 % m

theorem pm_eq (a m : ℕ) : ∀ f e, e < 2^f → pm a m f e ≡ a^e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by
      simpa using h
    rfl
  | f+1, e, h => by
    have ih := pm_eq a m f (e/2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a^(e%2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a^e = a^(e%2) * (a^(e/2))^2 by rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

/-- Lucas primality test with witness `a` and the list `l` of the primes dividing `p - 1`. -/
theorem L (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 1 < p ∧ p < 2^60 ∧ l.prod ^ 60 % (p-1) = 0 ∧ pm a p 60 (p-1) = 1 ∧
      l.all (fun q => pm a p 60 ((p-1)/q) ≠ 1) := by decide +kernel) : p.Prime := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k (e) (he : e ≤ p - 1) : (a : ZMod p)^e = 1 ↔ pm a p 60 e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p 60 e (by omega),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p 60 e % p = pm a p 60 e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h2)))
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  simpa using List.all_eq_true.mp h4 r hr

theorem prime_403163 : Nat.Prime 403163 := by norm_num
theorem prime_19667388952853 : Nat.Prime 19667388952853 := L _ 2 [2,373,1693,7786117] (by norm_num)
theorem prime_195753197 : Nat.Prime 195753197 := L _ 2 [2,677,72287] (by norm_num)
theorem prime_9030022597 : Nat.Prime 9030022597 := L _ 2 [2,3,7,109,547,601] (by norm_num)
theorem prime_1280966411 : Nat.Prime 1280966411 := L _ 6 [2,5,149,859709] (by norm_num)
theorem prime_783214604317 : Nat.Prime 783214604317 := L _ 2 [2,3,31,211,1108697] (by norm_num)

open OMA.S_oeis_a287799

/-- `13304379 = 3 * 11 * 403163` is in the sequence: all eight values `x^2 + 2*y^2` are prime. -/
theorem inSeq : InSeq 13304379 := by
  refine ⟨by norm_num, fun x y hx hy h => ?_⟩
  have hxd : x ∣ 3 * (11 * 403163) := ⟨y, by omega⟩
  obtain rfl : y = 13304379 / x := (Nat.div_eq_of_eq_mul_right hx h.symm).symm
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hxd
  obtain ⟨c, d, hc, hd, rfl⟩ := (Nat.dvd_mul).mp hb
  rcases (Nat.dvd_prime (by norm_num)).mp ha with rfl | rfl <;>
  rcases (Nat.dvd_prime (by norm_num)).mp hc with rfl | rfl <;>
  rcases (Nat.dvd_prime prime_403163).mp hd with rfl | rfl
  · exact (L _ 5 [2,3,11,403163] (by norm_num))
  · exact (L _ 2 [2,3,9030022597] (by simp [prime_9030022597]; norm_num))
  · exact (L _ 5 [2,3,47,53,195753197] (by simp [prime_195753197]; norm_num))
  · exact (L _ 2 [2,3,229,1429,1523,6577] (by norm_num))
  · exact (L _ 2 [2,19667388952853] (by simp [prime_19667388952853]; norm_num))
  · exact (L _ 2 [2,571,1280966411] (by simp [prime_1280966411]; norm_num))
  · exact (L _ 2 [2,167,2383,408433] (by norm_num))
  · exact (L _ 2 [2,113,783214604317] (by simp [prime_783214604317]; norm_num))

end OMA.A287799

open OMA.S_oeis_a287799 OMA.A287799

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287799.main) := by
  intro h
  obtain ⟨p, hp, he⟩ := h 13304379 inSeq (by norm_num) (by norm_num)
  obtain rfl : p = 4434793 := by omega
  exact absurd hp (by norm_num)
