import OMAReductions.R_oeis_a259226_R1
import Mathlib

-- Step oeis-a259226.R1.H2: hypothesis H2 of reduction oeis-a259226.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a259226


namespace OMA.AuxStep

open OMA.S_oeis_a259226

theorem fac_eq : Nat.factorial 321 = 6792691744573800470287851701859191869473079153788737947175048348000566996201075565883634067117697871971951788620081790897833975117872915098411594472966982434784667390565661825534997069369223181107508369736925738136722506332041830092581043853551806637709746119945430430888089110650345057107426224932943371803396277440074116196619232116926339614128696341204992520108400256503261237155571285404597604616847357620275685214063161701206402885960985439459427543149541465184526566990650415696495063334653541359881356653476671738544347224622640956514758437414180328510235242923530479206058818535424000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

theorem prime_iff_gcd {n : ℕ} (hl : 321 < n) (hu : n ≤ 103171) :
    n.Prime ↔ Nat.gcd n (Nat.factorial 321) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hp
    exact hp.coprime_factorial_of_lt hl
  · intro hc
    by_contra hn
    have hmin : 321 < n.minFac := (Nat.coprime_factorial_iff (by omega)).mp hc
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsq' : 322 * 322 ≤ n.minFac * n.minFac :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [pow_two] at hsq
    omega

theorem count_small : Nat.count Nat.Prime 322 = 66 := by decide +kernel

theorem count_large : Nat.count (fun k => Nat.gcd (322 + k) 6792691744573800470287851701859191869473079153788737947175048348000566996201075565883634067117697871971951788620081790897833975117872915098411594472966982434784667390565661825534997069369223181107508369736925738136722506332041830092581043853551806637709746119945430430888089110650345057107426224932943371803396277440074116196619232116926339614128696341204992520108400256503261237155571285404597604616847357620275685214063161701206402885960985439459427543149541465184526566990650415696495063334653541359881356653476671738544347224622640956514758437414180328510235242923530479206058818535424000000000000000000000000000000000000000000000000000000000000000000000000000000 = 1) 102849 = 9800 :=
  by decide +kernel

theorem prime_count : Nat.count Nat.Prime 103171 = 9866 := by
  have he : Nat.count (fun k => Nat.Prime (322 + k)) 102849 =
      Nat.count (fun k => Nat.gcd (322 + k) (Nat.factorial 321) = 1) 102849 := by
    apply le_antisymm <;> apply Nat.count_mono_left
    · intro k hk hp
      exact (prime_iff_gcd (by omega) (by omega)).mp hp
    · intro k hk hp
      exact (prime_iff_gcd (by omega) (by omega)).mpr hp
  calc
    Nat.count Nat.Prime 103171 = Nat.count Nat.Prime 322 +
        Nat.count (fun k => Nat.Prime (322 + k)) 102849 :=
      Nat.count_add Nat.Prime 322 102849
    _ = Nat.count Nat.Prime 322 +
        Nat.count (fun k => Nat.gcd (322 + k) (Nat.factorial 321) = 1) 102849 :=
      congrArg (Nat.count Nat.Prime 322 + ·) he
    _ = Nat.count Nat.Prime 322 + 9800 := by
      exact congrArg (Nat.count Nat.Prime 322 + ·)
        ((congrArg (fun f => Nat.count (fun k => Nat.gcd (322 + k) f = 1) 102849) fac_eq).trans
          count_large)
    _ = 9866 := congrArg (· + 9800) count_small

theorem nth_eq : nthPrime 9867 = 103171 := by
  unfold nthPrime
  change Nat.nth Nat.Prime 9866 = 103171
  exact (congrArg (Nat.nth Nat.Prime) prime_count.symm).trans
    (Nat.nth_count (by norm_num : Nat.Prime 103171))

theorem gcd_ne_one_fin : ∀ k : Fin 140,
    Nat.gcd ((322 + (k : ℕ)) * (322 + (k : ℕ)) - 103171) 6792691744573800470287851701859191869473079153788737947175048348000566996201075565883634067117697871971951788620081790897833975117872915098411594472966982434784667390565661825534997069369223181107508369736925738136722506332041830092581043853551806637709746119945430430888089110650345057107426224932943371803396277440074116196619232116926339614128696341204992520108400256503261237155571285404597604616847357620275685214063161701206402885960985439459427543149541465184526566990650415696495063334653541359881356653476671738544347224622640956514758437414180328510235242923530479206058818535424000000000000000000000000000000000000000000000000000000000000000000000000000000 ≠ 1 :=
  by decide +kernel

theorem gcd_ne_one (r : ℕ) (hl : 322 ≤ r) (hu : r < 462) :
    Nat.gcd (r * r - 103171) (Nat.factorial 321) ≠ 1 := by
  rw [fac_eq]
  have h := gcd_ne_one_fin
  have hh := h ⟨r - 322, by omega⟩
  have hr : 322 + (r - 322) = r := by omega
  simpa only [Fin.val_mk, hr] using hh

theorem least_candidate {p : ℕ} (hp : p.Prime) (hs : IsSquare (p + 103171)) :
    110273 ≤ p := by
  obtain ⟨r, hr⟩ := hs
  by_contra hn
  have hrlo : 322 ≤ r := by
    by_contra hn'
    have hm : r * r ≤ 321 * 321 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hrhi : r < 462 := by
    by_contra hn'
    have hm : 462 * 462 ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpbig : 321 < p := by
    have hm : 322 * 322 ≤ r * r := Nat.mul_le_mul hrlo hrlo
    omega
  have hq : r * r - 103171 = p := by omega
  exact gcd_ne_one r hrlo hrhi (hq.symm ▸
    (Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_factorial_of_lt hpbig)))

end OMA.AuxStep

open OMA.S_oeis_a259226 OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a259226_R1.H2 := by
  unfold OMA.R_oeis_a259226_R1.H2 InA259226 A157480 A259232
  rw [nth_eq]
  have hp : Nat.Prime 110273 := by norm_num
  have hs : IsSquare (110273 + 103171 : ℕ) := ⟨462, by norm_num⟩
  refine ⟨by decide, ⟨110273, hp, hs⟩, ?_⟩
  have h1 : IsLeast {p : ℕ | p.Prime ∧ IsSquare (p + 103171)} 110273 :=
    ⟨⟨hp, hs⟩, fun p h => least_candidate h.1 h.2⟩
  have h2 : IsLeast {q : ℕ | q.Prime ∧ 103171 < q ∧ IsSquare (q + 103171)} 110273 :=
    ⟨⟨hp, by decide, hs⟩, fun p h => least_candidate h.1 h.2.2⟩
  rw [h1.csInf_eq, h2.csInf_eq]
