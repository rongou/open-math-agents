import OMAReductions.R_erdos_796_R1
import Mathlib

/-!
# Proof of `erdos-796.R1.H1`: Structural Reduction `g_3(n) = G(n) + o(n / log n)`

Following Sections 2–4 of R. Gajjala (2026), *On Erdős's Multiplicative Representation Problem*
(initial proofs by OpenAI GPT 5.6 Sol; refining Erdős 1964), we prove that
`(g 3 n - G n) / (n / log n) → 0` as `n → ∞`, using only elementary combinatorics,
the Kővári–Sós–Turán `C_4`-free bound, the unbalanced `K_{2,2,2}^{(3)}` complete-box bound,
and Chebyshev's upper bound `π(x) ≪ x / log x` (no Prime Number Theorem is needed).

Structure:
1. Chebyshev upper bound `π(m) ≤ 10 * m / log m` (from Mathlib's `Chebyshev.pi_le_log4_mul_div`).
2. Model lower bound `G(n) ≤ g_3(n)` via the large-prime lifting construction `A_n(U)`.
3. Kővári–Sós–Turán `C_4`-free bound and unbalanced `K_{2,2,2}^{(3)}` complete-box bound.
4. Dyadic pruning to normal forms `(S)` (large prime × `Z`-smooth cofactor `< R`) and
   `(P)` (small multiplier `< W` × two primes `q > r > Z`, `q > Y`).
5. `C_4`-overlap Bonferroni bound on `(P)` and internal collision cleaning on `(S)`
   lifting to a compatible family `U_j = S_j ∪ {Z < p ≤ j prime}`.
-/

namespace OMA.P_erdos_796_R1_H1

open Filter Finset OMA.S_erdos_796
open scoped Topology Classical

private def compatible (U : ℕ → Finset ℕ) : Prop :=
  (∀ j, U j ⊆ Finset.Icc 1 j) ∧
    ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2

private def N_j (n j : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card

private noncomputable def G (n : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
    s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}

private def admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ ∀ m : ℕ, (factorPairs A m).card < 3

private def primesIcc (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter Nat.Prime

private lemma primeCounting_eq_card_primesIcc (n : ℕ) :
    Nat.primeCounting n = (primesIcc n).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, primesIcc]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  exact ⟨fun ⟨h1, hp⟩ => ⟨⟨hp.one_lt.le, Nat.le_of_lt_succ h1⟩, hp⟩,
         fun ⟨⟨_, h2⟩, hp⟩ => ⟨Nat.lt_succ_of_le h2, hp⟩⟩

/-! ### Part 1: Chebyshev Upper Bound `π(m) ≤ 10 * m / log m` -/

private lemma cheb_pi_upper (m : ℕ) (hm : 2 ≤ m) :
    (Nat.primeCounting m : ℝ) ≤ 10 * ((m : ℝ) / Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have h1 := Chebyshev.pi_le_log4_mul_div hm1
  rw [Nat.floor_natCast] at h1
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hsqrt_log : Real.log (Real.sqrt (m : ℝ)) = Real.log (m : ℝ) / 2 :=
    Real.log_sqrt hm_pos.le
  have hterm1 : Real.log 4 * (m : ℝ) / Real.log (Real.sqrt (m : ℝ)) ≤ 4 * ((m : ℝ) / Real.log (m : ℝ)) := by
    rw [hsqrt_log]
    have heq : Real.log 4 * (m : ℝ) / (Real.log (m : ℝ) / 2) = 2 * Real.log 4 * ((m : ℝ) / Real.log (m : ℝ)) := by
      field_simp [hlog_pos.ne']
    rw [heq]
    have : 0 ≤ (m : ℝ) / Real.log (m : ℝ) := by positivity
    nlinarith
  have hterm2 : Real.sqrt (m : ℝ) ≤ 6 * ((m : ℝ) / Real.log (m : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_sq : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    have hmul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc Real.sqrt (m : ℝ) * Real.log (m : ℝ)
        = 2 * (Real.sqrt (m : ℝ) * Real.log (Real.sqrt (m : ℝ))) := by rw [hsqrt_log]; ring
      _ ≤ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by gcongr
      _ = 2 * (m : ℝ) := by rw [hmul]
      _ ≤ 6 * (m : ℝ) := by linarith
  have hpi_cast : ((Nat.primeCounting m : ℕ) : ℝ) ≤ Real.log 4 * (m : ℝ) / Real.log (Real.sqrt (m : ℝ)) + Real.sqrt (m : ℝ) := h1
  linarith

/-! ### Part 2: Model Lower Bound `G(n) ≤ g_3(n)` -/

private lemma unique_large_prime_factor {n q₁ q₂ u₁ u₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hqq₁ : n < q₁ * q₁) (hqq₂ : n < q₂ * q₂)
    (hu₁_pos : 1 ≤ u₁) (_hu₁ : u₁ ≤ n / q₁) (hu₂ : u₂ ≤ n / q₂) (heq : q₁ * u₁ = q₂ * u₂) :
    q₁ = q₂ ∧ u₁ = u₂ := by
  have hq₁_dvd : q₁ ∣ q₂ * u₂ := ⟨u₁, heq.symm⟩
  rcases hq₁.dvd_mul.mp hq₁_dvd with h | h
  · have hqeq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp h
    subst hqeq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq₁.pos heq⟩
  · exfalso
    have hu₂_pos : 0 < u₂ := by
      by_contra h0; push Not at h0
      have hu₂0 : u₂ = 0 := by omega
      rw [hu₂0, mul_zero] at heq
      rcases mul_eq_zero.mp heq with h1 | h1
      · exact hq₁.ne_zero h1
      · omega
    have hle : q₁ ≤ u₂ := Nat.le_of_dvd hu₂_pos h
    have hq₂u₂ : q₂ * u₂ ≤ n := by
      have := Nat.mul_div_le n q₂
      nlinarith
    have hq₁q₂ : q₁ * q₂ ≤ n := by nlinarith
    -- Since q₁ * q₁ > n and q₂ * q₂ > n, we get q₁ * q₂ > n, contradiction!
    have : n * n < (q₁ * q₂) * (q₁ * q₂) := by
      have : (q₁ * q₂) * (q₁ * q₂) = (q₁ * q₁) * (q₂ * q₂) := by ring
      rw [this]
      exact Nat.mul_lt_mul'' hqq₁ hqq₂
    nlinarith

private lemma model_lift_admissible (n : ℕ) (U : ℕ → Finset ℕ) (hU : compatible U) :
    let Qn : Finset ℕ := (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q
    let A : Finset ℕ := Qn.biUnion fun q => (U (n / q)).image (fun u => q * u)
    ∀ m : ℕ, (factorPairs A m).card < 3 := by
  intro Qn A m
  by_contra hge; push Not at hge
  have hne : (factorPairs A m).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hne
  have hab₀' := mem_filter.mp hab₀
  rcases mem_biUnion.mp (mem_product.mp hab₀'.1).1 with ⟨q₁, hq₁, ha₁⟩
  rcases mem_image.mp ha₁ with ⟨u₁, hu₁, rfl⟩
  rcases mem_biUnion.mp (mem_product.mp hab₀'.1).2 with ⟨q₂, hq₂, hb₂⟩
  rcases mem_image.mp hb₂ with ⟨u₂, hu₂, rfl⟩
  have hq₁' := mem_filter.mp hq₁; have hq₂' := mem_filter.mp hq₂
  have hu₁' := mem_Icc.mp (hU.1 (n / q₁) hu₁); have hu₂' := mem_Icc.mp (hU.1 (n / q₂) hu₂)
  have hnot_dvd : ∀ {p q u : ℕ}, p.Prime → n < p * p → q.Prime → n < q * q → 1 ≤ u → u ≤ n / q → ¬ (p ∣ u) := by
    intro p q u hp hpp hq hqq hu1 huq hdvd
    have hpu : p ≤ u := Nat.le_of_dvd (by omega) hdvd
    have hqu : q * u ≤ n := (Nat.mul_le_mul_left q huq).trans (Nat.mul_div_le n q)
    have hpq : p * q ≤ n := by nlinarith
    have : n * n < (p * q) * (p * q) := by
      have : (p * q) * (p * q) = (p * p) * (q * q) := by ring
      rw [this]; exact Nat.mul_lt_mul'' hpp hqq
    nlinarith
  have hpair_primes : ∀ x ∈ factorPairs A m,
      ∃ (p₁ p₂ v₁ v₂ : ℕ), p₁ ∈ Qn ∧ p₂ ∈ Qn ∧ v₁ ∈ U (n / p₁) ∧ v₂ ∈ U (n / p₂) ∧
        x = (p₁ * v₁, p₂ * v₂) ∧ ((p₁ = q₁ ∧ p₂ = q₂) ∨ (p₁ = q₂ ∧ p₂ = q₁)) := by
    rintro ⟨a, b⟩ hx
    have hx' := mem_filter.mp hx
    rcases mem_biUnion.mp (mem_product.mp hx'.1).1 with ⟨p₁, hp₁, ha⟩
    rcases mem_image.mp ha with ⟨v₁, hv₁, rfl⟩
    rcases mem_biUnion.mp (mem_product.mp hx'.1).2 with ⟨p₂, hp₂, hb⟩
    rcases mem_image.mp hb with ⟨v₂, hv₂, rfl⟩
    have hp₁' := mem_filter.mp hp₁; have hp₂' := mem_filter.mp hp₂
    have hprod : (p₁ * v₁) * (p₂ * v₂) = (q₁ * u₁) * (q₂ * u₂) := hx'.2.2.trans hab₀'.2.2.symm
    have hp₁_dvd : p₁ ∣ (q₁ * u₁) * (q₂ * u₂) := ⟨v₁ * (p₂ * v₂), by linarith⟩
    have hp₁_eq : p₁ = q₁ ∨ p₁ = q₂ := by
      rcases hp₁'.2.1.dvd_mul.mp hp₁_dvd with h | h
      · rcases hp₁'.2.1.dvd_mul.mp h with h' | h'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₁'.2.1 hq₁'.2.1).mp h')
        · exact False.elim (hnot_dvd hp₁'.2.1 hp₁'.2.2 hq₁'.2.1 hq₁'.2.2 hu₁'.1 hu₁'.2 h')
      · rcases hp₁'.2.1.dvd_mul.mp h with h' | h'
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₁'.2.1 hq₂'.2.1).mp h')
        · exact False.elim (hnot_dvd hp₁'.2.1 hp₁'.2.2 hq₂'.2.1 hq₂'.2.2 hu₂'.1 hu₂'.2 h')
    refine ⟨p₁, p₂, v₁, v₂, hp₁, hp₂, hv₁, hv₂, rfl, ?_⟩
    rcases hp₁_eq with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hprod' : v₁ * (p₂ * v₂) = u₁ * (q₂ * u₂) :=
        Nat.eq_of_mul_eq_mul_left hp₁'.2.1.pos (by linarith)
      have hp₂_dvd : p₂ ∣ u₁ * (q₂ * u₂) := ⟨v₁ * v₂, by linarith⟩
      rcases hp₂'.2.1.dvd_mul.mp hp₂_dvd with h | h
      · exact False.elim (hnot_dvd hp₂'.2.1 hp₂'.2.2 hq₁'.2.1 hq₁'.2.2 hu₁'.1 hu₁'.2 h)
      · rcases hp₂'.2.1.dvd_mul.mp h with h' | h'
        · exact (Nat.prime_dvd_prime_iff_eq hp₂'.2.1 hq₂'.2.1).mp h'
        · exact False.elim (hnot_dvd hp₂'.2.1 hp₂'.2.2 hq₂'.2.1 hq₂'.2.2 hu₂'.1 hu₂'.2 h')
    · right; refine ⟨rfl, ?_⟩
      have hprod' : v₁ * (p₂ * v₂) = (q₁ * u₁) * u₂ :=
        Nat.eq_of_mul_eq_mul_left hp₁'.2.1.pos (by linarith)
      have hp₂_dvd : p₂ ∣ (q₁ * u₁) * u₂ := ⟨v₁ * v₂, by linarith⟩
      rcases hp₂'.2.1.dvd_mul.mp hp₂_dvd with h | h
      · rcases hp₂'.2.1.dvd_mul.mp h with h' | h'
        · exact (Nat.prime_dvd_prime_iff_eq hp₂'.2.1 hq₁'.2.1).mp h'
        · exact False.elim (hnot_dvd hp₂'.2.1 hp₂'.2.2 hq₁'.2.1 hq₁'.2.2 hu₁'.1 hu₁'.2 h')
      · exact False.elim (hnot_dvd hp₂'.2.1 hp₂'.2.2 hq₂'.2.1 hq₂'.2.2 hu₂'.1 hu₂'.2 h)
  -- Inject factorPairs A m into (U (n / q₁) ×ˢ U (n / q₂)).filter (p.1 * p.2 = u₁ * u₂)
  let f : ℕ × ℕ → ℕ × ℕ := fun x =>
    if q₁ ∣ x.1 then (x.1 / q₁, x.2 / q₂) else (x.2 / q₁, x.1 / q₂)
  have hcard_le : (factorPairs A m).card ≤
      ((U (n / q₁) ×ˢ U (n / q₂)).filter fun p => p.1 * p.2 = u₁ * u₂).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx
      obtain ⟨p₁, p₂, v₁, v₂, _, _, hv₁, hv₂, hxeq, hcases⟩ := hpair_primes x hx
      have hprod : (p₁ * v₁) * (p₂ * v₂) = (q₁ * u₁) * (q₂ * u₂) := by
        have := (mem_filter.mp hx).2.2; rw [hxeq] at this; exact this.trans hab₀'.2.2.symm
      rw [hxeq]; dsimp only [f]
      rcases hcases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rw [hp1] at hv₁ hprod ⊢; rw [hp2] at hv₂ hprod ⊢
        rw [if_pos (dvd_mul_right q₁ v₁), Nat.mul_div_cancel_left _ hq₁'.2.1.pos,
            Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hv₁, hv₂⟩,
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq₁'.2.1.pos hq₂'.2.1.pos) (by linarith)⟩
      · rw [hp1] at hv₁ hprod ⊢; rw [hp2] at hv₂ hprod ⊢
        by_cases hqeq : q₁ = q₂
        · rw [hqeq] at hv₂ hprod hq₁' ⊢
          rw [if_pos (dvd_mul_right q₂ v₁), Nat.mul_div_cancel_left _ hq₂'.2.1.pos,
              Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hv₁, hv₂⟩,
            Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq₂'.2.1.pos hq₂'.2.1.pos) (by linarith)⟩
        · have hnd : ¬ (q₁ ∣ q₂ * v₁) := by
            intro hd; rcases hq₁'.2.1.dvd_mul.mp hd with h | h
            · exact hqeq ((Nat.prime_dvd_prime_iff_eq hq₁'.2.1 hq₂'.2.1).mp h)
            · have hv₁' := mem_Icc.mp (hU.1 (n / q₂) hv₁)
              exact hnot_dvd hq₁'.2.1 hq₁'.2.2 hq₂'.2.1 hq₂'.2.2 hv₁'.1 hv₁'.2 h
          rw [if_neg hnd, Nat.mul_div_cancel_left _ hq₁'.2.1.pos,
              Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hv₂, hv₁⟩,
            Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq₁'.2.1.pos hq₂'.2.1.pos) (by linarith)⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      obtain ⟨px₁, px₂, vx₁, vx₂, _, _, hvx₁, _, hxeq, hxcases⟩ := hpair_primes x hx
      obtain ⟨py₁, py₂, vy₁, vy₂, _, _, hvy₁, _, hyeq, hycases⟩ := hpair_primes y hy
      have hxlt : px₁ * vx₁ < px₂ * vx₂ := by have := (mem_filter.mp hx).2.1; rw [hxeq] at this; exact this
      have hylt : py₁ * vy₁ < py₂ * vy₂ := by have := (mem_filter.mp hy).2.1; rw [hyeq] at this; exact this
      rw [hxeq, hyeq] at hxy ⊢; dsimp only [f] at hxy
      have hdiv2 : ∀ {a b v : ℕ}, (a = q₁ ∧ b = q₂ ∨ a = q₂ ∧ b = q₁) → v ∈ U (n / a) → q₁ ∣ a * v → q₂ ∣ b := by
        intro a b v hc hv hd
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hb]
        · rw [ha] at hv hd; rw [hb]
          by_cases hqeq : q₁ = q₂
          · rw [hqeq]
          · exfalso; rcases hq₁'.2.1.dvd_mul.mp hd with h | h
            · exact hqeq ((Nat.prime_dvd_prime_iff_eq hq₁'.2.1 hq₂'.2.1).mp h)
            · have := mem_Icc.mp (hU.1 (n / q₂) hv)
              exact hnot_dvd hq₁'.2.1 hq₁'.2.2 hq₂'.2.1 hq₂'.2.2 this.1 this.2 h
      split_ifs at hxy with h1 h2 h2
      · rcases Prod.mk.inj hxy with ⟨ha, hb⟩
        have hx1 := Nat.mul_div_cancel' h1; have hy1 := Nat.mul_div_cancel' h2
        have hx2 := Nat.mul_div_cancel' ((hdiv2 hxcases hvx₁ h1).mul_right vx₂)
        have hy2 := Nat.mul_div_cancel' ((hdiv2 hycases hvy₁ h2).mul_right vy₂)
        exact Prod.ext (by rw [← hx1, ← hy1, ha]) (by rw [← hx2, ← hy2, hb])
      · rcases Prod.mk.inj hxy with ⟨ha, hb⟩
        have hyc : py₁ = q₂ ∧ py₂ = q₁ := hycases.resolve_left (fun h => h2 (h.1 ▸ dvd_mul_right _ _))
        have hx1 := Nat.mul_div_cancel' h1
        have hy2 : q₁ * (py₂ * vy₂ / q₁) = py₂ * vy₂ := by rw [hyc.2, Nat.mul_div_cancel_left _ hq₁'.2.1.pos]
        have hx2 := Nat.mul_div_cancel' ((hdiv2 hxcases hvx₁ h1).mul_right vx₂)
        have hy1 : q₂ * (py₁ * vy₁ / q₂) = py₁ * vy₁ := by rw [hyc.1, Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
        have h_eq1 : px₁ * vx₁ = py₂ * vy₂ := by rw [← hx1, ← hy2, ha]
        have h_eq2 : px₂ * vx₂ = py₁ * vy₁ := by rw [← hx2, ← hy1, hb]
        omega
      · rcases Prod.mk.inj hxy with ⟨ha, hb⟩
        have hxc : px₁ = q₂ ∧ px₂ = q₁ := hxcases.resolve_left (fun h => h1 (h.1 ▸ dvd_mul_right _ _))
        have hy1 := Nat.mul_div_cancel' h2
        have hx2 : q₁ * (px₂ * vx₂ / q₁) = px₂ * vx₂ := by rw [hxc.2, Nat.mul_div_cancel_left _ hq₁'.2.1.pos]
        have hy2 := Nat.mul_div_cancel' ((hdiv2 hycases hvy₁ h2).mul_right vy₂)
        have hx1 : q₂ * (px₁ * vx₁ / q₂) = px₁ * vx₁ := by rw [hxc.1, Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
        have h_eq1 : px₂ * vx₂ = py₁ * vy₁ := by rw [← hx2, ← hy1, ha]
        have h_eq2 : px₁ * vx₁ = py₂ * vy₂ := by rw [← hx1, ← hy2, hb]
        omega
      · rcases Prod.mk.inj hxy with ⟨ha, hb⟩
        have hxc : px₁ = q₂ ∧ px₂ = q₁ := hxcases.resolve_left (fun h => h1 (h.1 ▸ dvd_mul_right _ _))
        have hyc : py₁ = q₂ ∧ py₂ = q₁ := hycases.resolve_left (fun h => h2 (h.1 ▸ dvd_mul_right _ _))
        have hx2 : q₁ * (px₂ * vx₂ / q₁) = px₂ * vx₂ := by rw [hxc.2, Nat.mul_div_cancel_left _ hq₁'.2.1.pos]
        have hy2 : q₁ * (py₂ * vy₂ / q₁) = py₂ * vy₂ := by rw [hyc.2, Nat.mul_div_cancel_left _ hq₁'.2.1.pos]
        have hx1 : q₂ * (px₁ * vx₁ / q₂) = px₁ * vx₁ := by rw [hxc.1, Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
        have hy1 : q₂ * (py₁ * vy₁ / q₂) = py₁ * vy₁ := by rw [hyc.1, Nat.mul_div_cancel_left _ hq₂'.2.1.pos]
        exact Prod.ext (by rw [← hx1, ← hy1, hb]) (by rw [← hx2, ← hy2, ha])
  have hle2 := hU.2 (n / q₁) (n / q₂) (u₁ * u₂)
  omega

private lemma model_lower_bound (n : ℕ) : G n ≤ g 3 n := by
  -- Show the set in `G n` is bounded above (by `n`) and every element is `≤ g 3 n`.
  have hG_bdd : BddAbove {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
      s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card} := by
    refine ⟨n * n, ?_⟩
    rintro s ⟨U, hU, rfl⟩
    calc ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card
        ≤ ∑ j ∈ Finset.Icc 1 n, N_j n j * n := by
          refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
          have h1 : (U j).card ≤ j := (card_le_card (hU.1 j)).trans (by simp)
          exact h1.trans (mem_Icc.mp hj).2
      _ = (∑ j ∈ Finset.Icc 1 n, N_j n j) * n := (Finset.sum_mul _ _ _).symm
      _ ≤ n * n := by
          apply Nat.mul_le_mul_right
          have hpw : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
              (fun j => (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
            intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
          simp only [N_j]
          rw [← Finset.card_biUnion hpw]
          refine (card_le_card ?_).trans (by simp : (Finset.Icc 1 n).card ≤ n)
          intro q hq; rcases mem_biUnion.mp hq with ⟨_, _, hq'⟩; exact (mem_filter.mp hq').1
  have hg_bdd : BddAbove {a : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
      ∀ m : ℕ, (factorPairs A m).card < 3} := by
    refine ⟨n, ?_⟩
    rintro a ⟨A, hA, rfl, _⟩
    exact (card_le_card hA).trans (by simp)
  have hG_ne : ({s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
      s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}).Nonempty := by
    refine ⟨0, fun _ => ∅, ⟨fun _ => empty_subset _, fun _ _ _ => by simp⟩, by simp⟩
  apply csSup_le hG_ne
  rintro s ⟨U, hU, rfl⟩
  -- Build A = ⋃_{q ∈ Q_n} {q * u | u ∈ U (n / q)}
  let Qn : Finset ℕ := (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q
  let A : Finset ℕ := Qn.biUnion fun q => (U (n / q)).image (fun u => q * u)
  have hA_sub : A ⊆ Finset.Icc 1 n := by
    intro a ha
    rcases mem_biUnion.mp ha with ⟨q, hq, haq⟩
    rcases mem_image.mp haq with ⟨u, hu, rfl⟩
    have hq' := mem_filter.mp hq
    have hu' := mem_Icc.mp (hU.1 (n / q) hu)
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · have : 1 ≤ q := hq'.2.1.one_lt.le
      nlinarith
    · calc q * u ≤ q * (n / q) := Nat.mul_le_mul_left q hu'.2
        _ ≤ n := Nat.mul_div_le n q
  have hA_card : A.card = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card := by
    have hpw : Set.PairwiseDisjoint (Qn : Set ℕ) (fun q => (U (n / q)).image (fun u => q * u)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases mem_image.mp ha₁ with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp ha₂ with ⟨u₂, hu₂, heq⟩
      have hq₁' := mem_filter.mp hq₁
      have hq₂' := mem_filter.mp hq₂
      have hu₁' := mem_Icc.mp (hU.1 (n / q₁) hu₁)
      have hu₂' := mem_Icc.mp (hU.1 (n / q₂) hu₂)
      exact hne (unique_large_prime_factor hq₁'.2.1 hq₂'.2.1 hq₁'.2.2 hq₂'.2.2 hu₁'.1 hu₁'.2 hu₂'.2 heq.symm).1
    rw [Finset.card_biUnion hpw]
    have hstep : ∀ q ∈ Qn, ((U (n / q)).image (fun u => q * u)).card = (U (n / q)).card := fun q hq => by
      have hqpos : 0 < q := (mem_filter.mp hq).2.1.pos
      exact Finset.card_image_of_injective _ (fun u₁ u₂ h => Nat.eq_of_mul_eq_mul_left hqpos h)
    rw [Finset.sum_congr rfl hstep]
    -- Group Qn by j = n / q ∈ Icc 1 n
    have hQn_eq : Qn = (Finset.Icc 1 n).biUnion (fun j => (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
      ext q; simp only [Qn, mem_biUnion, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hq1, hqn⟩, hp, hqq⟩
        exact ⟨n / q, ⟨Nat.div_pos hqn hp.pos, Nat.div_le_self n q⟩, ⟨hq1, hqn⟩, hp, hqq, rfl⟩
      · rintro ⟨_, _, h1, hp, hqq, _⟩; exact ⟨h1, hp, hqq⟩
    have hpw2 : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
        (fun j => (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
    rw [hQn_eq, Finset.sum_biUnion hpw2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ n < q * q ∧ n / q = j), (U (n / q)).card =
        ∑ _q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ n < q * q ∧ n / q = j), (U j).card :=
      Finset.sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2.2.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, N_j]
  exact le_csSup hg_bdd ⟨A, hA_sub, hA_card, model_lift_admissible n U hU⟩

/-! ### Part 3: Kővári–Sós–Turán `C_4`-Free Bound and Unbalanced `K_{2,2,2}^{(3)}` Box Bound -/

private lemma kst_pair_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {E : Finset (α × β)} (hE : E ⊆ A ×ˢ B)
    (hc4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E → (u₁, v₂) ∈ E → (u₂, v₁) ∈ E → (u₂, v₂) ∈ E → False) :
    ∑ u ∈ A, (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1) ≤
      B.card * (B.card - 1) := by
  let N (u : α) : Finset β := (E.filter fun p => p.1 = u).image Prod.snd
  have hN_card : ∀ u, (N u).card = (E.filter fun p => p.1 = u).card := fun u =>
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h =>
      Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h
  have hN_sub : ∀ u, N u ⊆ B := fun u v hv => by
    rcases mem_image.mp hv with ⟨p, hp, rfl⟩
    exact (mem_product.mp (hE (mem_filter.mp hp).1)).2
  let P (u : α) : Finset (β × β) := (N u).offDiag
  have hP_card : ∀ u, (P u).card = (N u).card * ((N u).card - 1) := fun u => by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  have hdisj : Set.PairwiseDisjoint (A : Set α) P := by
    intro u₁ _ u₂ _ hne
    change Disjoint (P u₁) (P u₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [P, mem_offDiag, N, mem_image, mem_filter] at hq₁ hq₂
    rcases hq₁.1 with ⟨⟨a₁, b₁⟩, ⟨h₁₁E, ha₁⟩, hb₁⟩
    rcases hq₁.2.1 with ⟨⟨a₂, b₂⟩, ⟨h₁₂E, ha₂⟩, hb₂⟩
    rcases hq₂.1 with ⟨⟨a₃, b₃⟩, ⟨h₂₁E, ha₃⟩, hb₃⟩
    rcases hq₂.2.1 with ⟨⟨a₄, b₄⟩, ⟨h₂₂E, ha₄⟩, hb₄⟩
    dsimp at ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
    rw [ha₁, hb₁] at h₁₁E; rw [ha₂, hb₂] at h₁₂E; rw [ha₃, hb₃] at h₂₁E; rw [ha₄, hb₄] at h₂₂E
    exact hc4 u₁ u₂ q.1 q.2 hne hq₁.2.2 h₁₁E h₁₂E h₂₁E h₂₂E
  have hsub : A.biUnion P ⊆ B.offDiag := by
    intro q hq
    rcases mem_biUnion.mp hq with ⟨u, _, hqu⟩
    simp only [P, mem_offDiag] at hqu ⊢
    exact ⟨hN_sub u hqu.1, hN_sub u hqu.2.1, hqu.2.2⟩
  calc ∑ u ∈ A, (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1)
      = ∑ u ∈ A, (P u).card := Finset.sum_congr rfl fun u _ => by rw [hP_card, hN_card]
    _ = (A.biUnion P).card := (card_biUnion hdisj).symm
    _ ≤ B.offDiag.card := card_le_card hsub
    _ = B.card * (B.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

private lemma kst_edge_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {E : Finset (α × β)} (hE : E ⊆ A ×ˢ B)
    (hc4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E → (u₁, v₂) ∈ E → (u₂, v₁) ∈ E → (u₂, v₂) ∈ E → False) :
    (E.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) * Real.sqrt (A.card : ℝ) := by
  have hsum_deg : ∑ u ∈ A, (E.filter fun p => p.1 = u).card = E.card := by
    rw [← card_biUnion]
    · apply congrArg Finset.card; ext p; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.1, (mem_product.mp (hE hp)).1, hp, rfl⟩⟩
    · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp₁ hp₂; exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
  have hpair := kst_pair_sum hE hc4
  have hsq_nat : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 ≤
      E.card + B.card * (B.card - 1) := by
    have hsplit : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 =
        ∑ u ∈ A, ((E.filter fun p => p.1 = u).card +
          (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      cases (E.filter fun p => p.1 = u).card with
      | zero => simp
      | succ k => simp; ring
    rw [hsplit, Finset.sum_add_distrib, hsum_deg]
    exact Nat.add_le_add_left hpair _
  have hcs : ((E.card : ℝ)) ^ 2 ≤ (A.card : ℝ) * ((E.card : ℝ) + (B.card : ℝ) ^ 2) := by
    have h1 : (E.card : ℝ) ^ 2 ≤
        (A.card : ℝ) * ∑ u ∈ A, ((E.filter fun p => p.1 = u).card : ℝ) ^ 2 := by
      rw [← hsum_deg, Nat.cast_sum]
      exact sq_sum_le_card_mul_sum_sq
    have h2 : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card : ℝ) ^ 2 ≤
        (E.card : ℝ) + (B.card : ℝ) ^ 2 := by
      have hcast : (∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 : ℝ) ≤
          (E.card : ℝ) + (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) := by exact_mod_cast hsq_nat
      have hb : ((B.card - 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Nat.sub_le B.card 1
      have hbm : (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) ≤ (B.card : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  set eR : ℝ := (E.card : ℝ)
  set aR : ℝ := (A.card : ℝ)
  set bR : ℝ := (B.card : ℝ)
  have ha0 : 0 ≤ aR := Nat.cast_nonneg _
  have hb0 : 0 ≤ bR := Nat.cast_nonneg _
  by_contra hlt; push Not at hlt
  have hdiff : bR * Real.sqrt aR < eR - aR := by linarith
  have hsq1 : bR ^ 2 * aR < (eR - aR) ^ 2 := by
    have h1 : (bR * Real.sqrt aR) ^ 2 < (eR - aR) ^ 2 :=
      pow_lt_pow_left₀ hdiff (by positivity) (by norm_num)
    rwa [mul_pow, Real.sq_sqrt ha0] at h1
  have hpos : 0 ≤ bR * Real.sqrt aR := by positivity
  nlinarith

/-- Unbalanced `K_{2,2,2}^{(3)}`-free tripartite hypergraph bound (ordered part sizes `|V₁| ≤ |V₂| ≤ |V₃|`):
`|H| ≤ 3 * |V₁|^(3/4) * |V₂| * |V₃|`. -/
private lemma box_bound_ordered {V₁ V₂ V₃ : Finset ℕ} {H : Finset (ℕ × ℕ × ℕ)}
    (hH : H ⊆ V₁ ×ˢ (V₂ ×ˢ V₃))
    (hord12 : V₁.card ≤ V₂.card) (hord23 : V₂.card ≤ V₃.card)
    (hno : ∀ x₀ x₁ y₀ y₁ z₀ z₁, x₀ ≠ x₁ → y₀ ≠ y₁ → z₀ ≠ z₁ →
      (x₀, y₀, z₀) ∈ H → (x₀, y₀, z₁) ∈ H → (x₀, y₁, z₀) ∈ H → (x₀, y₁, z₁) ∈ H →
      (x₁, y₀, z₀) ∈ H → (x₁, y₀, z₁) ∈ H → (x₁, y₁, z₀) ∈ H → (x₁, y₁, z₁) ∈ H → False) :
    (H.card : ℝ) ≤ 3 * (V₁.card : ℝ) ^ (3 / 4 : ℝ) * (V₂.card : ℝ) * (V₃.card : ℝ) := by
  by_cases hV1 : V₁.card = 0
  · have hH0 : H = ∅ := by
      ext t; simp only [notMem_empty, iff_false]
      intro ht; have := (mem_product.mp (hH ht)).1
      rw [Finset.card_eq_zero.mp hV1] at this; exact notMem_empty _ this
    simp [hH0, hV1]
  have hV1pos : 1 ≤ V₁.card := Nat.pos_of_ne_zero hV1
  have hV2pos : 1 ≤ V₂.card := hV1pos.trans hord12
  have hV3pos : 1 ≤ V₃.card := hV2pos.trans hord23
  -- Codegree d(v, w) = #{u ∈ V₁ | (u, v, w) ∈ H}
  let deg (vw : ℕ × ℕ) : ℕ := (H.filter fun t => t.2 = vw).card
  have hsum_deg : ∑ vw ∈ V₂ ×ˢ V₃, deg vw = H.card := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card; ext t; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, ht, _⟩ => ht, fun ht => ⟨t.2, (mem_product.mp (hH ht)).2, ht, rfl⟩⟩
    · intro vw₁ _ vw₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro t h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Double-count ordered pairs (u₁, u₂) ∈ V₁.offDiag sharing (v, w)
  let link (u₁ u₂ : ℕ) : Finset (ℕ × ℕ) :=
    (V₂ ×ˢ V₃).filter fun vw => (u₁, vw) ∈ H ∧ (u₂, vw) ∈ H
  have hdouble : ∑ vw ∈ V₂ ×ˢ V₃, deg vw * (deg vw - 1) =
      ∑ uu ∈ V₁.offDiag, (link uu.1 uu.2).card := by
    -- Both sides count triples ((u₁, u₂), vw) with u₁ ≠ u₂, (u₁, vw) ∈ H, (u₂, vw) ∈ H
    let T := (V₁.offDiag ×ˢ (V₂ ×ˢ V₃)).filter fun p => (p.1.1, p.2) ∈ H ∧ (p.1.2, p.2) ∈ H
    have hL : ∑ vw ∈ V₂ ×ˢ V₃, deg vw * (deg vw - 1) = T.card := by
      have hstep : ∀ vw ∈ V₂ ×ˢ V₃, deg vw * (deg vw - 1) = (T.filter fun p => p.2 = vw).card := by
        intro vw hvw
        let Nvw := (H.filter fun t => t.2 = vw).image Prod.fst
        have hNcard : Nvw.card = deg vw :=
          Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ h =>
            Prod.ext h ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm)
        rw [← hNcard, Nat.mul_sub_one, ← Finset.offDiag_card]
        refine Finset.card_bij (fun uu _ => (uu, vw)) ?_ ?_ ?_
        · intro uu huu
          simp only [mem_offDiag, Nvw, mem_image, mem_filter] at huu
          rcases huu.1 with ⟨⟨u₁, vw₁⟩, ⟨h1H, h1e⟩, hu1⟩
          rcases huu.2.1 with ⟨⟨u₂, vw₂⟩, ⟨h2H, h2e⟩, hu2⟩
          dsimp at h1e h2e hu1 hu2
          rw [h1e, hu1] at h1H; rw [h2e, hu2] at h2H
          have hu1V : uu.1 ∈ V₁ := (mem_product.mp (hH h1H)).1
          have hu2V : uu.2 ∈ V₁ := (mem_product.mp (hH h2H)).1
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨hu1V, hu2V, huu.2.2⟩, hvw⟩, h1H, h2H⟩, rfl⟩
        · intro uu₁ _ uu₂ _ h; exact (Prod.mk.inj h).1
        · rintro ⟨uu, vw'⟩ hp
          simp only [T, mem_filter, mem_product, mem_offDiag] at hp
          rcases hp with ⟨⟨⟨⟨_, _, hne⟩, _⟩, h1H, h2H⟩, hvw'⟩
          subst hvw'
          refine ⟨uu, mem_offDiag.mpr ⟨mem_image.mpr ⟨(uu.1, vw'), mem_filter.mpr ⟨h1H, rfl⟩, rfl⟩,
            mem_image.mpr ⟨(uu.2, vw'), mem_filter.mpr ⟨h2H, rfl⟩, rfl⟩, hne⟩, rfl⟩
      rw [Finset.sum_congr rfl hstep, ← Finset.card_biUnion]
      · apply congrArg Finset.card; ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2, hp, rfl⟩⟩
      · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hR : ∑ uu ∈ V₁.offDiag, (link uu.1 uu.2).card = T.card := by
      have hstep : ∀ uu ∈ V₁.offDiag, (link uu.1 uu.2).card = (T.filter fun p => p.1 = uu).card := by
        intro uu huu
        refine Finset.card_bij (fun vw _ => (uu, vw)) ?_ ?_ ?_
        · intro vw hvw
          simp only [link, mem_filter] at hvw
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨huu, hvw.1⟩, hvw.2⟩, rfl⟩
        · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
        · rintro ⟨uu', vw⟩ hp
          simp only [T, mem_filter, mem_product] at hp
          rcases hp with ⟨⟨⟨_, hvw⟩, h1H, h2H⟩, rfl⟩
          exact ⟨vw, mem_filter.mpr ⟨mem_product.mpr hvw, h1H, h2H⟩, rfl⟩
      rw [Finset.sum_congr rfl hstep, ← Finset.card_biUnion]
      · apply congrArg Finset.card; ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.1, (mem_product.mp (mem_filter.mp hp).1).1, hp, rfl⟩⟩
      · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hL, hR]
  -- Each link(u₁, u₂) for u₁ ≠ u₂ is C₄-free, so |link| ≤ |V₂| + |V₃| √|V₂| ≤ 2 |V₃| √|V₂|
  have hlink_le : ∀ uu ∈ V₁.offDiag, (link uu.1 uu.2).card ≤ 2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ) := by
    intro uu huu
    have hne : uu.1 ≠ uu.2 := (mem_offDiag.mp huu).2.2
    have hc4 : ∀ y₀ y₁ z₀ z₁, y₀ ≠ y₁ → z₀ ≠ z₁ →
        (y₀, z₀) ∈ link uu.1 uu.2 → (y₀, z₁) ∈ link uu.1 uu.2 →
        (y₁, z₀) ∈ link uu.1 uu.2 → (y₁, z₁) ∈ link uu.1 uu.2 → False := by
      intro y₀ y₁ z₀ z₁ hy hz h00 h01 h10 h11
      simp only [link, mem_filter] at h00 h01 h10 h11
      exact hno uu.1 uu.2 y₀ y₁ z₀ z₁ hne hy hz h00.2.1 h01.2.1 h10.2.1 h11.2.1 h00.2.2 h01.2.2 h10.2.2 h11.2.2
    have hkst := kst_edge_bound (filter_subset _ _) hc4
    have hV2_le : (V₂.card : ℝ) ≤ (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (V₂.card : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hV2pos)
      have h2 : (V₂.card : ℝ) ≤ (V₃.card : ℝ) := by exact_mod_cast hord23
      nlinarith
    linarith
  -- Sum over V₁.offDiag: ∑ deg*(deg-1) ≤ 2 * |V₁|^2 * |V₃| * √|V₂|
  have h2S : (∑ vw ∈ V₂ ×ˢ V₃, ((deg vw * (deg vw - 1) : ℕ) : ℝ)) ≤
      2 * (V₁.card : ℝ) ^ 2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ) := by
    have heq : (∑ vw ∈ V₂ ×ˢ V₃, ((deg vw * (deg vw - 1) : ℕ) : ℝ)) =
        ∑ uu ∈ V₁.offDiag, ((link uu.1 uu.2).card : ℝ) := by exact_mod_cast hdouble
    rw [heq]
    calc ∑ uu ∈ V₁.offDiag, ((link uu.1 uu.2).card : ℝ)
        ≤ ∑ _uu ∈ V₁.offDiag, (2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ)) := Finset.sum_le_sum hlink_le
      _ = (V₁.offDiag.card : ℝ) * (2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((V₁.card : ℝ) ^ 2) * (2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ)) := by
          gcongr
          have h1 : V₁.offDiag.card ≤ V₁.card * V₁.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
          have : (V₁.offDiag.card : ℝ) ≤ (V₁.card : ℝ) * (V₁.card : ℝ) := by exact_mod_cast h1
          linarith [sq (V₁.card : ℝ)]
      _ = 2 * (V₁.card : ℝ) ^ 2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ) := by ring
  -- Cauchy–Schwarz: |H|^2 ≤ |V₂| |V₃| (|H| + 2 S)
  have hcs : (H.card : ℝ) ^ 2 ≤
      (V₂.card : ℝ) * (V₃.card : ℝ) * ((H.card : ℝ) + 2 * (V₁.card : ℝ) ^ 2 * (V₃.card : ℝ) * Real.sqrt (V₂.card : ℝ)) := by
    have h1 : (H.card : ℝ) ^ 2 ≤ ((V₂ ×ˢ V₃).card : ℝ) * ∑ vw ∈ V₂ ×ˢ V₃, (deg vw : ℝ) ^ 2 := by
      rw [← hsum_deg, Nat.cast_sum]
      exact sq_sum_le_card_mul_sum_sq
    rw [Finset.card_product, Nat.cast_mul] at h1
    have h2 : ∑ vw ∈ V₂ ×ˢ V₃, (deg vw : ℝ) ^ 2 =
        (H.card : ℝ) + ∑ vw ∈ V₂ ×ˢ V₃, ((deg vw * (deg vw - 1) : ℕ) : ℝ) := by
      rw [← hsum_deg, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun vw _ => ?_
      cases deg vw with
      | zero => simp
      | succ k => push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2S) (by positivity))
  -- Deduce |H| ≤ 3 * |V₁|^(3/4) * |V₂| * |V₃|
  set x : ℝ := (V₁.card : ℝ)
  set y : ℝ := (V₂.card : ℝ)
  set z : ℝ := (V₃.card : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hV1pos
  have hxy : x ≤ y := by dsimp [x, y]; exact_mod_cast hord12
  have hyz : y ≤ z := by dsimp [y, z]; exact_mod_cast hord23
  have hx34 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  by_contra hlt; push Not at hlt
  have hH_ge : y * z ≤ (H.card : ℝ) := by nlinarith [show 0 ≤ y * z by positivity]
  have hH_mul : y * z * (H.card : ℝ) ≤ (H.card : ℝ) ^ 2 / 3 := by
    have : 3 * (y * z) ≤ (H.card : ℝ) := by nlinarith [show 0 ≤ y * z by positivity]
    nlinarith [show (0 : ℝ) ≤ (H.card : ℝ) by positivity]
  have hpow : x ^ 2 * (y * Real.sqrt y) ≤ (x ^ (3 / 4 : ℝ) * y) ^ 2 := by
    have h1 : x ^ 2 * (y * Real.sqrt y) = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by
      have hx0 : 0 < x := by linarith
      have hy0 : 0 < y := by linarith
      rw [Real.sqrt_eq_rpow]
      have hx2 : x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ (2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have hy32 : y * y ^ (1 / 2 : ℝ) = y ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]; norm_num
      rw [hx2, Real.rpow_two, hy32]
    have h2 : x ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hxy (by norm_num)
    have h3 : (x ^ (3 / 4 : ℝ) * y) ^ 2 = x ^ (3 / 2 : ℝ) * y ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num
    have h4 : y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) = y ^ 2 := by
      rw [← Real.rpow_add (by linarith : 0 < y)]; norm_num
    rw [h1, h3]
    calc x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)
        ≤ y ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by gcongr
      _ = x ^ (3 / 2 : ℝ) * (y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by ring
      _ = x ^ (3 / 2 : ℝ) * y ^ 2 := by rw [h4]
  have h2bound : 2 * (y * z) * (x ^ 2 * z * Real.sqrt y) ≤ 2 * (x ^ (3 / 4 : ℝ) * y * z) ^ 2 := by
    have : 2 * (y * z) * (x ^ 2 * z * Real.sqrt y) = 2 * z ^ 2 * (x ^ 2 * (y * Real.sqrt y)) := by ring
    have h2 : 2 * (x ^ (3 / 4 : ℝ) * y * z) ^ 2 = 2 * z ^ 2 * (x ^ (3 / 4 : ℝ) * y) ^ 2 := by ring
    rw [this, h2]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcs' : (H.card : ℝ) ^ 2 ≤ y * z * (H.card : ℝ) + 2 * (y * z) * (x ^ 2 * z * Real.sqrt y) := by
    linarith
  have hfinal : (H.card : ℝ) ^ 2 ≤ 3 * (x ^ (3 / 4 : ℝ) * y * z) ^ 2 := by linarith
  have hsq_lt : 9 * (x ^ (3 / 4 : ℝ) * y * z) ^ 2 < (H.card : ℝ) ^ 2 := by
    have h := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith [show (3 * x ^ (3 / 4 : ℝ) * y * z) ^ 2 = 9 * (x ^ (3 / 4 : ℝ) * y * z) ^ 2 by ring]
  nlinarith [show (0 : ℝ) < (x ^ (3 / 4 : ℝ) * y * z) ^ 2 by positivity]

/-- Unordered + monotone version of the `K_{2,2,2}^{(3)}` box bound:
for any ambient upper bounds `|V_i| ≤ N_i` with `0 < N_i`,
`|H| ≤ 3 * (N₁ * N₂ * N₃) / (min N₁ (min N₂ N₃))^(1/4)`. -/
private lemma box_bound {V₁ V₂ V₃ : Finset ℕ} {H : Finset (ℕ × ℕ × ℕ)}
    (hH : H ⊆ V₁ ×ˢ (V₂ ×ˢ V₃))
    (hno : ∀ x₀ x₁ y₀ y₁ z₀ z₁, x₀ ≠ x₁ → y₀ ≠ y₁ → z₀ ≠ z₁ →
      (x₀, y₀, z₀) ∈ H → (x₀, y₀, z₁) ∈ H → (x₀, y₁, z₀) ∈ H → (x₀, y₁, z₁) ∈ H →
      (x₁, y₀, z₀) ∈ H → (x₁, y₀, z₁) ∈ H → (x₁, y₁, z₀) ∈ H → (x₁, y₁, z₁) ∈ H → False)
    {N₁ N₂ N₃ : ℝ} (hN1 : (V₁.card : ℝ) ≤ N₁) (hN2 : (V₂.card : ℝ) ≤ N₂) (hN3 : (V₃.card : ℝ) ≤ N₃)
    (hpos1 : 0 < N₁) (hpos2 : 0 < N₂) (hpos3 : 0 < N₃) :
    (H.card : ℝ) ≤ 3 * (N₁ * N₂ * N₃) / (min N₁ (min N₂ N₃)) ^ (1 / 4 : ℝ) := by
  -- Helper to bound `3 * a^(3/4) * b * c` for any permutation `(a, b, c)` of `(N₁, N₂, N₃)`
  have hmono : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
      min N₁ (min N₂ N₃) ≤ a → a * b * c = N₁ * N₂ * N₃ →
      3 * a ^ (3 / 4 : ℝ) * b * c ≤ 3 * (N₁ * N₂ * N₃) / (min N₁ (min N₂ N₃)) ^ (1 / 4 : ℝ) := by
    intro a b c ha hb hc hmin hprod
    have hmpos : 0 < min N₁ (min N₂ N₃) := lt_min hpos1 (lt_min hpos2 hpos3)
    have h1 : a ^ (3 / 4 : ℝ) = a / a ^ (1 / 4 : ℝ) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos ha _).ne', ← Real.rpow_add ha]; norm_num
    rw [h1]
    have h2 : 3 * (a / a ^ (1 / 4 : ℝ)) * b * c = 3 * (a * b * c) / a ^ (1 / 4 : ℝ) := by ring
    rw [h2, hprod]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hmpos _)
      (Real.rpow_le_rpow hmpos.le hmin (by norm_num))
  -- Permute (V₁, V₂, V₃) into sorted order of cardinalities
  have h123 : ∀ {A B C : Finset ℕ} {K : Finset (ℕ × ℕ × ℕ)} {M₁ M₂ M₃ : ℝ},
      K ⊆ A ×ˢ (B ×ˢ C) → A.card ≤ B.card → B.card ≤ C.card →
      (∀ x₀ x₁ y₀ y₁ z₀ z₁, x₀ ≠ x₁ → y₀ ≠ y₁ → z₀ ≠ z₁ →
        (x₀, y₀, z₀) ∈ K → (x₀, y₀, z₁) ∈ K → (x₀, y₁, z₀) ∈ K → (x₀, y₁, z₁) ∈ K →
        (x₁, y₀, z₀) ∈ K → (x₁, y₀, z₁) ∈ K → (x₁, y₁, z₀) ∈ K → (x₁, y₁, z₁) ∈ K → False) →
      (A.card : ℝ) ≤ M₁ → (B.card : ℝ) ≤ M₂ → (C.card : ℝ) ≤ M₃ →
      0 < M₁ → 0 < M₂ → 0 < M₃ → min N₁ (min N₂ N₃) ≤ M₁ → M₁ * M₂ * M₃ = N₁ * N₂ * N₃ →
      (K.card : ℝ) ≤ 3 * (N₁ * N₂ * N₃) / (min N₁ (min N₂ N₃)) ^ (1 / 4 : ℝ) := by
    intro A B C K M₁ M₂ M₃ hK hAB hBC hnoK hA hB hC hM1 hM2 hM3 hmin hprod
    calc (K.card : ℝ) ≤ 3 * (A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) * (C.card : ℝ) :=
          box_bound_ordered hK hAB hBC hnoK
      _ ≤ 3 * M₁ ^ (3 / 4 : ℝ) * M₂ * M₃ := by
          gcongr
      _ ≤ 3 * (N₁ * N₂ * N₃) / (min N₁ (min N₂ N₃)) ^ (1 / 4 : ℝ) := hmono M₁ M₂ M₃ hM1 hM2 hM3 hmin hprod
  -- 6-way case split on ordering of V₁.card, V₂.card, V₃.card
  rcases le_total V₁.card V₂.card with h12 | h21
  · rcases le_total V₂.card V₃.card with h23 | h32
    · exact h123 hH h12 h23 hno hN1 hN2 hN3 hpos1 hpos2 hpos3 (min_le_left _ _) rfl
    · rcases le_total V₁.card V₃.card with h13 | h31
      · -- V₁ ≤ V₃ ≤ V₂
        let K := H.image fun t => (t.1, t.2.2, t.2.1)
        have hKcard : K.card = H.card := Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
        rw [← hKcard]
        refine h123 (A := V₁) (B := V₃) (C := V₂) (M₁ := N₁) (M₂ := N₃) (M₃ := N₂) ?_ h13 h32 ?_ hN1 hN3 hN2 hpos1 hpos3 hpos2 (min_le_left _ _) (by ring)
        · intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs' := hH hs; simp only [mem_product] at hs' ⊢; exact ⟨hs'.1, hs'.2.2, hs'.2.1⟩
        · intro x₀ x₁ z₀ z₁ y₀ y₁ hx hz hy h1 h2 h3 h4 h5 h6 h7 h8
          have memK : ∀ {a b c}, (a, c, b) ∈ K → (a, b, c) ∈ H := fun h => by
            rcases mem_image.mp h with ⟨⟨a', b', c'⟩, hs, heq⟩
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hs
          exact hno x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz (memK h1) (memK h3) (memK h2) (memK h4) (memK h5) (memK h7) (memK h6) (memK h8)
      · -- V₃ ≤ V₁ ≤ V₂
        let K := H.image fun t => (t.2.2, t.1, t.2.1)
        have hKcard : K.card = H.card := Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
        rw [← hKcard]
        refine h123 (A := V₃) (B := V₁) (C := V₂) (M₁ := N₃) (M₂ := N₁) (M₃ := N₂) ?_ h31 h12 ?_ hN3 hN1 hN2 hpos3 hpos1 hpos2 ((min_le_right _ _).trans (min_le_right _ _)) (by ring)
        · intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs' := hH hs; simp only [mem_product] at hs' ⊢; exact ⟨hs'.2.2, hs'.1, hs'.2.1⟩
        · intro z₀ z₁ x₀ x₁ y₀ y₁ hz hx hy h1 h2 h3 h4 h5 h6 h7 h8
          have memK : ∀ {a b c}, (c, a, b) ∈ K → (a, b, c) ∈ H := fun h => by
            rcases mem_image.mp h with ⟨⟨a', b', c'⟩, hs, heq⟩
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hs
          exact hno x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz (memK h1) (memK h5) (memK h2) (memK h6) (memK h3) (memK h7) (memK h4) (memK h8)
  · rcases le_total V₁.card V₃.card with h13 | h31
    · -- V₂ ≤ V₁ ≤ V₃
      let K := H.image fun t => (t.2.1, t.1, t.2.2)
      have hKcard : K.card = H.card := Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
      rw [← hKcard]
      refine h123 (A := V₂) (B := V₁) (C := V₃) (M₁ := N₂) (M₂ := N₁) (M₃ := N₃) ?_ h21 h13 ?_ hN2 hN1 hN3 hpos2 hpos1 hpos3 ((min_le_right _ _).trans (min_le_left _ _)) (by ring)
      · intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
        have hs' := hH hs; simp only [mem_product] at hs' ⊢; exact ⟨hs'.2.1, hs'.1, hs'.2.2⟩
      · intro y₀ y₁ x₀ x₁ z₀ z₁ hy hx hz h1 h2 h3 h4 h5 h6 h7 h8
        have memK : ∀ {a b c}, (b, a, c) ∈ K → (a, b, c) ∈ H := fun h => by
          rcases mem_image.mp h with ⟨⟨a', b', c'⟩, hs, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hs
        exact hno x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz (memK h1) (memK h2) (memK h5) (memK h6) (memK h3) (memK h4) (memK h7) (memK h8)
    · rcases le_total V₂.card V₃.card with h23 | h32
      · -- V₂ ≤ V₃ ≤ V₁
        let K := H.image fun t => (t.2.1, t.2.2, t.1)
        have hKcard : K.card = H.card := Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
        rw [← hKcard]
        refine h123 (A := V₂) (B := V₃) (C := V₁) (M₁ := N₂) (M₂ := N₃) (M₃ := N₁) ?_ h23 h31 ?_ hN2 hN3 hN1 hpos2 hpos3 hpos1 ((min_le_right _ _).trans (min_le_left _ _)) (by ring)
        · intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs' := hH hs; simp only [mem_product] at hs' ⊢; exact ⟨hs'.2.1, hs'.2.2, hs'.1⟩
        · intro y₀ y₁ z₀ z₁ x₀ x₁ hy hz hx h1 h2 h3 h4 h5 h6 h7 h8
          have memK : ∀ {a b c}, (b, c, a) ∈ K → (a, b, c) ∈ H := fun h => by
            rcases mem_image.mp h with ⟨⟨a', b', c'⟩, hs, heq⟩
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hs
          exact hno x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz (memK h1) (memK h3) (memK h5) (memK h7) (memK h2) (memK h4) (memK h6) (memK h8)
      · -- V₃ ≤ V₂ ≤ V₁
        let K := H.image fun t => (t.2.2, t.2.1, t.1)
        have hKcard : K.card = H.card := Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
        rw [← hKcard]
        refine h123 (A := V₃) (B := V₂) (C := V₁) (M₁ := N₃) (M₂ := N₂) (M₃ := N₁) ?_ h32 h21 ?_ hN3 hN2 hN1 hpos3 hpos2 hpos1 ((min_le_right _ _).trans (min_le_right _ _)) (by ring)
        · intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs' := hH hs; simp only [mem_product] at hs' ⊢; exact ⟨hs'.2.2, hs'.2.1, hs'.1⟩
        · intro z₀ z₁ y₀ y₁ x₀ x₁ hz hy hx h1 h2 h3 h4 h5 h6 h7 h8
          have memK : ∀ {a b c}, (c, b, a) ∈ K → (a, b, c) ∈ H := fun h => by
            rcases mem_image.mp h with ⟨⟨a', b', c'⟩, hs, heq⟩
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hs
          exact hno x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz (memK h1) (memK h5) (memK h3) (memK h7) (memK h2) (memK h6) (memK h4) (memK h8)

/-- Key observation: if `H ⊆ V₁ × V₂ × V₃` injects into an admissible `A` via `(x, y, z) ↦ x * y * z`,
then `H` is `K_{2,2,2}^{(3)}`-free! -/
private lemma admissible_no_box {n : ℕ} {A : Finset ℕ} (hA : admissible n A)
    {H : Finset (ℕ × ℕ × ℕ)}
    (hmap : ∀ t ∈ H, t.1 * t.2.1 * t.2.2 ∈ A)
    (hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) (H : Set (ℕ × ℕ × ℕ))) :
    ∀ x₀ x₁ y₀ y₁ z₀ z₁, x₀ ≠ x₁ → y₀ ≠ y₁ → z₀ ≠ z₁ →
      (x₀, y₀, z₀) ∈ H → (x₀, y₀, z₁) ∈ H → (x₀, y₁, z₀) ∈ H → (x₀, y₁, z₁) ∈ H →
      (x₁, y₀, z₀) ∈ H → (x₁, y₀, z₁) ∈ H → (x₁, y₁, z₀) ∈ H → (x₁, y₁, z₁) ∈ H → False := by
  intro x₀ x₁ y₀ y₁ z₀ z₁ hx hy hz h000 h001 h010 h011 h100 h101 h110 h111
  let e : Fin 8 → ℕ × ℕ × ℕ :=
    ![(x₀, y₀, z₀), (x₀, y₀, z₁), (x₀, y₁, z₀), (x₀, y₁, z₁),
      (x₁, y₀, z₀), (x₁, y₀, z₁), (x₁, y₁, z₀), (x₁, y₁, z₁)]
  let v : Fin 8 → ℕ := fun i => (e i).1 * (e i).2.1 * (e i).2.2
  have heH : ∀ i : Fin 8, e i ∈ H := fun i => by fin_cases i <;> assumption
  have hvA : ∀ i : Fin 8, v i ∈ A := fun i => hmap _ (heH i)
  have hv_inj : Function.Injective v := fun i j hij => by
    have heq := hinj (heH i) (heH j) hij
    fin_cases i <;> fin_cases j <;> simp [e] at heq ⊢ <;> tauto
  let m : ℕ := x₀ * x₁ * y₀ * y₁ * z₀ * z₁
  -- 4 complementary unordered pairs: (0,7), (1,6), (2,5), (3,4)
  let mkP (a b : ℕ) : ℕ × ℕ := if a < b then (a, b) else (b, a)
  let P4 : Finset (ℕ × ℕ) := {mkP (v 0) (v 7), mkP (v 1) (v 6), mkP (v 2) (v 5), mkP (v 3) (v 4)}
  have hmk_mem : ∀ i j : Fin 8, i ≠ j → v i * v j = m → mkP (v i) (v j) ∈ factorPairs A m := by
    intro i j hij hprod
    have hne : v i ≠ v j := fun h => hij (hv_inj h)
    dsimp [mkP]
    split_ifs with hlt
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hvA i, hvA j⟩, hlt, hprod⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hvA j, hvA i⟩, by omega, by linarith⟩
  have hP4_sub : P4 ⊆ factorPairs A m := by
    intro p hp
    simp only [P4, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hmk_mem 0 7 (by decide) (by dsimp [v, e, m]; ring)
    · exact hmk_mem 1 6 (by decide) (by dsimp [v, e, m]; ring)
    · exact hmk_mem 2 5 (by decide) (by dsimp [v, e, m]; ring)
    · exact hmk_mem 3 4 (by decide) (by dsimp [v, e, m]; ring)
  have hmk_ne : ∀ {i₁ j₁ i₂ j₂ : Fin 8}, i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      mkP (v i₁) (v j₁) ≠ mkP (v i₂) (v j₂) := by
    intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 heq
    dsimp [mkP] at heq
    split_ifs at heq with ha hb hb
    · exact h1 (hv_inj (Prod.mk.inj heq).1)
    · exact h2 (hv_inj (Prod.mk.inj heq).1)
    · exact h3 (hv_inj (Prod.mk.inj heq).1)
    · exact h4 (hv_inj (Prod.mk.inj heq).1)
  have hP4_card : P4.card = 4 := by
    dsimp [P4]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      exact hmk_ne (by decide) (by decide) (by decide) (by decide)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hmk_ne (by decide) (by decide) (by decide) (by decide),
             hmk_ne (by decide) (by decide) (by decide) (by decide)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hmk_ne (by decide) (by decide) (by decide) (by decide),
             hmk_ne (by decide) (by decide) (by decide) (by decide),
             hmk_ne (by decide) (by decide) (by decide) (by decide)⟩
  have hlt3 := hA.2 m
  have hle := card_le_card hP4_sub
  omega

/-! ### Part 4: Smoothness, Greedy Factorization, and Pruning to `(S)` and `(P)` -/

private def isSmooth (B a : ℕ) : Prop :=
  ∀ p ∈ a.primeFactors, p ≤ B

private noncomputable def lpf (a : ℕ) : ℕ :=
  if h : a.primeFactors.Nonempty then a.primeFactors.max' h else 1

private lemma lpf_gt_one_imp_two_le {a : ℕ} (h : 1 < lpf a) : 2 ≤ a := by
  by_contra hlt; push Not at hlt
  have hpf : a.primeFactors = ∅ := by
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have : lpf a = 1 := by simp [lpf, hpf]
  omega

private lemma lpf_prime {a : ℕ} (ha : 2 ≤ a) : (lpf a).Prime := by
  have hne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  simp only [lpf, dif_pos hne]
  exact Nat.prime_of_mem_primeFactors (Finset.max'_mem _ hne)

private lemma lpf_dvd {a : ℕ} (ha : 2 ≤ a) : lpf a ∣ a := by
  have hne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  simp only [lpf, dif_pos hne]
  exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne)

private lemma lpf_le_iff_isSmooth {a B : ℕ} (hB : 1 ≤ B) :
    lpf a ≤ B ↔ isSmooth B a := by
  by_cases hne : a.primeFactors.Nonempty
  · simp only [lpf, dif_pos hne, isSmooth, Finset.max'_le_iff]
  · simp only [lpf, dif_neg hne, isSmooth]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne, hB]

private lemma isSmooth_of_dvd {B a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) (hsm : isSmooth B b) :
    isSmooth B a := fun p hp =>
  hsm p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans hdvd, hb⟩)

private lemma greedy_divisor {B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∀ a : ℕ, isSmooth B a → B * D < a → ∃ d, d ∣ a ∧ D < d ∧ d ≤ B * D := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro hsm hgt
    have ha2 : 2 ≤ a := by nlinarith
    set p := lpf a
    have hp : p.Prime := lpf_prime ha2
    have hpdvd : p ∣ a := lpf_dvd ha2
    have hpB : p ≤ B := (lpf_le_iff_isSmooth hB).mpr hsm
    set a' := a / p
    have ha'_mul : p * a' = a := Nat.mul_div_cancel' hpdvd
    have ha'_lt : a' < a := Nat.div_lt_self (by omega) hp.one_lt
    have ha'_gtD : D < a' := by nlinarith
    by_cases hle : a' ≤ B * D
    · exact ⟨a', ⟨p, by linarith⟩, ha'_gtD, hle⟩
    · have hsm' : isSmooth B a' := isSmooth_of_dvd (by omega) ⟨p, by linarith⟩ hsm
      obtain ⟨d, hd, hDlt, hdle⟩ := ih a' ha'_lt hsm' (by omega)
      exact ⟨d, hd.trans ⟨p, by linarith⟩, hDlt, hdle⟩

private lemma smooth_gt_pow6_three_factors {Y a : ℕ} (hY : 1 ≤ Y) (hsm : isSmooth Y a) (hgt : Y ^ 6 < a) :
    ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a := by
  have h1 : Y * Y < a := by
    have : Y * Y ≤ Y ^ 6 := by
      have : Y ^ 2 ≤ Y ^ 6 := Nat.pow_le_pow_right hY (by omega)
      linarith [sq Y]
    omega
  obtain ⟨d₁, hd₁, hY1, hd₁le⟩ := greedy_divisor hY hY a hsm h1
  set b := a / d₁
  have hb_mul : d₁ * b = a := Nat.mul_div_cancel' hd₁
  have hb_gt : Y ^ 4 < b := by
    by_contra hle; push Not at hle
    have : d₁ * b ≤ (Y * Y) * Y ^ 4 := Nat.mul_le_mul hd₁le hle
    have : (Y * Y) * Y ^ 4 = Y ^ 6 := by ring
    omega
  have hb_gt2 : Y * Y < b := by
    have : Y * Y ≤ Y ^ 4 := by
      have : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
      linarith [sq Y]
    omega
  have hsm_b : isSmooth Y b := isSmooth_of_dvd (by omega) ⟨d₁, by linarith⟩ hsm
  obtain ⟨d₂, hd₂, hY2, hd₂le⟩ := greedy_divisor hY hY b hsm_b hb_gt2
  set c := b / d₂
  have hc_mul : d₂ * c = b := Nat.mul_div_cancel' hd₂
  have hc_gt : Y < c := by
    by_contra hle; push Not at hle
    have : d₂ * c ≤ (Y * Y) * Y := Nat.mul_le_mul hd₂le hle
    have : (Y * Y) * Y ≤ Y ^ 4 := by
      have : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
      linarith [pow_succ Y 2, sq Y]
    omega
  exact ⟨d₁, d₂, c, hY1, hY2, hc_gt, by nlinarith⟩

private lemma sum_two_pow (M : ℕ) :
    ∑ c ∈ Finset.range (M + 1), 2 ^ c + 1 = 2 ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Dyadic sum helper: `∑_{c ≤ C} 2^c / ((c + 1) * log 2) ≤ 6 * X / log X` when `2^C ≤ X` and `X ≥ 16`. -/
private lemma dyadic_prime_sum_le {C : ℕ} {X : ℝ} (hX : 16 ≤ X) (hCX : ((2 ^ C : ℕ) : ℝ) ≤ X) :
    ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) ≤
      6 * X / Real.log X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have h2split : ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) =
      ((∑ c ∈ (Finset.range (C + 1)).filter (fun c => ((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X),
          ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)) +
       (∑ c ∈ (Finset.range (C + 1)).filter (fun c => ¬ (((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)),
          ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Bound the small-c part: each 2^c ≤ √X / 2, and ∑ 2^c ≤ 2 * (√X / 2) = √X? Even simpler:
  -- For c with 2^(c+1) ≤ √X, 1 / log(2^(c+1)) ≤ 1 / log 2 ≤ 2, and ∑ 2^c ≤ ∑_{c ≤ M} 2^c < 2 * 2^M ≤ √X!
  have hsmall : ∑ c ∈ (Finset.range (C + 1)).filter (fun c => ((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X),
      ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) ≤ 2 * X / Real.log X := by
    let S_sm := (Finset.range (C + 1)).filter (fun c => ((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)
    by_cases hne : S_sm.Nonempty
    · let M := S_sm.max' hne
      have hM_mem : M ∈ S_sm := Finset.max'_mem S_sm hne
      have hM_le : ((2 ^ (M + 1) : ℕ) : ℝ) ≤ Real.sqrt X := (mem_filter.mp hM_mem).2
      have hsub : S_sm ⊆ Finset.range (M + 1) := fun c hc =>
        mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_sm c hc))
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
      have hterm : ∀ c ∈ S_sm, ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) ≤ 2 * ((2 ^ c : ℕ) : ℝ) := by
        intro c _
        have hlc : Real.log 2 ≤ Real.log ((2 ^ (c + 1) : ℕ) : ℝ) := by
          apply Real.log_le_log (by norm_num)
          have : 2 ≤ 2 ^ (c + 1) := Nat.le_self_pow (by omega) 2
          exact_mod_cast this
        rw [div_le_iff₀ (hlog2.trans_le hlc)]
        have : (0 : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by positivity
        nlinarith
      have hsum2 : ∑ c ∈ Finset.range (M + 1), ((2 ^ c : ℕ) : ℝ) ≤ ((2 ^ (M + 1) : ℕ) : ℝ) := by
        have hnat : ∑ c ∈ Finset.range (M + 1), 2 ^ c + 1 = 2 ^ (M + 1) := by
          induction M with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have : (∑ c ∈ Finset.range (M + 1), 2 ^ c : ℕ) ≤ 2 ^ (M + 1) := by omega
        exact_mod_cast this
      have hsqrt_le : Real.sqrt X ≤ X / Real.log X := by
        rw [le_div_iff₀ hlogX]
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
        have hu2 : 2 ≤ X ^ (1 / 4 : ℝ) := by
          have : (2 : ℝ) ^ (4 : ℝ) ≤ X := by norm_num; linarith
          calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        have hu_sq : (X ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt X := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
          norm_num
        have hlog4 : Real.log X = 4 * Real.log (X ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow (by linarith)]; ring
        have hlog_u : Real.log (X ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        have hlog_le_sq : Real.log X ≤ Real.sqrt X := by nlinarith [sq_nonneg (X ^ (1 / 4 : ℝ) - 2)]
        nlinarith [Real.sqrt_nonneg X]
      calc ∑ c ∈ S_sm, ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)
          ≤ ∑ c ∈ S_sm, 2 * ((2 ^ c : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ ≤ ∑ c ∈ Finset.range (M + 1), 2 * ((2 ^ c : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 2 * ∑ c ∈ Finset.range (M + 1), ((2 ^ c : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((2 ^ (M + 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum2 (by norm_num)
        _ ≤ 2 * Real.sqrt X := by linarith
        _ ≤ 2 * (X / Real.log X) := by linarith
        _ = 2 * X / Real.log X := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [S_sm] at hne
      rw [hne, Finset.sum_empty]
      positivity
  have hbig : ∑ c ∈ (Finset.range (C + 1)).filter (fun c => ¬ (((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)),
      ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) ≤ 4 * X / Real.log X := by
    have hterm : ∀ c ∈ (Finset.range (C + 1)).filter (fun c => ¬ (((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)),
        ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) ≤ (2 / Real.log X) * ((2 ^ c : ℕ) : ℝ) := by
      intro c hc
      have hgt : Real.sqrt X < ((2 ^ (c + 1) : ℕ) : ℝ) := lt_of_not_ge (mem_filter.mp hc).2
      have hlc : Real.log X / 2 ≤ Real.log ((2 ^ (c + 1) : ℕ) : ℝ) := by
        rw [← Real.log_sqrt (by linarith)]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hgt.le
      calc ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)
          ≤ ((2 ^ c : ℕ) : ℝ) / (Real.log X / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlc
        _ = (2 / Real.log X) * ((2 ^ c : ℕ) : ℝ) := by ring
    have hsum2 : ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) ≤ 2 * X := by
      have hnat := sum_two_pow C
      have : (∑ c ∈ Finset.range (C + 1), 2 ^ c : ℕ) ≤ 2 * 2 ^ C := by rw [← pow_succ']; omega
      have hR : ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) ≤ 2 * ((2 ^ C : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc ∑ c ∈ (Finset.range (C + 1)).filter (fun c => ¬ (((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)),
          ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)
        ≤ ∑ c ∈ (Finset.range (C + 1)).filter (fun c => ¬ (((2 ^ (c + 1) : ℕ) : ℝ) ≤ Real.sqrt X)),
          (2 / Real.log X) * ((2 ^ c : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ c ∈ Finset.range (C + 1), (2 / Real.log X) * ((2 ^ c : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (2 / Real.log X) * ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / Real.log X) * (2 * X) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 4 * X / Real.log X := by ring
  rw [h2split]
  linarith [show 2 * X / Real.log X + 4 * X / Real.log X = 6 * X / Real.log X by ring]

/-- Harmonic sum bound: `∑_{b ∈ range B} 1 / (b + 1) ≤ Real.log (B + 1) + 1`. -/
private lemma harmonic_le_log (B : ℕ) :
    ∑ b ∈ Finset.range B, (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) + 1 := by
  induction B with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, div_one, Nat.cast_one]
      have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      norm_num; linarith
    | succ m =>
      -- Bound ∑_{b < m+2} 1/(b+1) ≤ 1 + log(m+2) ≤ 1 + log(m+3)
      have h1 : ∀ N : ℕ, 1 ≤ N → ∑ b ∈ Finset.range N, (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.log (N : ℝ) + 1 := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ r hr ih' =>
          rw [Finset.sum_range_succ]
          have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hstep : (1 : ℝ) / ((r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
            rw [← Real.log_div hr1.ne' hr0.ne']
            have h := Real.one_sub_inv_le_log_of_pos (div_pos hr1 hr0)
            have heq : 1 - (((r : ℝ) + 1) / (r : ℝ))⁻¹ = 1 / ((r : ℝ) + 1) := by
              field_simp [hr0.ne', hr1.ne']; ring
            linarith
          have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
      have h2 := h1 (m + 2) (by omega)
      have h3 : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log (((m + 1 + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      exact h2.trans (by linarith)

/-- Elements of an admissible `A ⊆ Icc 1 n` admitting a factorization `x * y * z` with `x, y, z > Y`
have cardinality at most `48 * (Nat.log 2 n + 1)^3 * n / Y^(1/4)`. -/
private lemma bound_A_3fac {n Y : ℕ} (hn : 4 ≤ n) (hY : 4 ≤ Y)
    {A : Finset ℕ} (hA : admissible n A) :
    ((A.filter fun a => ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a).card : ℝ) ≤
      48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) := by
  let S := A.filter fun a => ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a
  -- For each a ∈ S, choose one triple (x, y, z)
  let trip : ℕ → ℕ × ℕ × ℕ := fun a =>
    if h : ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a then
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
    else (0, 0, 0)
  have htrip_spec : ∀ a ∈ S, Y < (trip a).1 ∧ Y < (trip a).2.1 ∧ Y < (trip a).2.2 ∧
      (trip a).1 * (trip a).2.1 * (trip a).2.2 = a := fun a ha => by
    have h := (mem_filter.mp ha).2
    simp only [trip, dif_pos h]
    exact h.choose_spec.choose_spec.choose_spec
  let K := Nat.log 2 n + 1
  -- Partition S by dyadic scales (i, j, k) ∈ (range K)^3 where 2^i ≤ x < 2^(i+1), etc.
  let box (ijk : ℕ × ℕ × ℕ) : Finset ℕ :=
    S.filter fun a =>
      Nat.log 2 (trip a).1 = ijk.1 ∧ Nat.log 2 (trip a).2.1 = ijk.2.1 ∧ Nat.log 2 (trip a).2.2 = ijk.2.2
  have hS_sub : S ⊆ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)).biUnion box := by
    intro a ha
    have haA := (mem_filter.mp ha).1
    have han : a ≤ n := (mem_Icc.mp (hA.1 haA)).2
    obtain ⟨hxY, hyY, hzY, hprod⟩ := htrip_spec a ha
    have hx_le : (trip a).1 ≤ n := by
      have hy1 : 1 ≤ (trip a).2.1 := by omega
      have hz1 : 1 ≤ (trip a).2.2 := by omega
      calc (trip a).1 = (trip a).1 * 1 * 1 := by ring
        _ ≤ (trip a).1 * (trip a).2.1 * (trip a).2.2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hy1) hz1
        _ = a := hprod
        _ ≤ n := han
    have hy_le : (trip a).2.1 ≤ n := by
      have hx1 : 1 ≤ (trip a).1 := by omega
      have hz1 : 1 ≤ (trip a).2.2 := by omega
      calc (trip a).2.1 = 1 * (trip a).2.1 * 1 := by ring
        _ ≤ (trip a).1 * (trip a).2.1 * (trip a).2.2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) hz1
        _ = a := hprod
        _ ≤ n := han
    have hz_le : (trip a).2.2 ≤ n := by
      have hx1 : 1 ≤ (trip a).1 := by omega
      have hy1 : 1 ≤ (trip a).2.1 := by omega
      calc (trip a).2.2 = 1 * 1 * (trip a).2.2 := by ring
        _ ≤ (trip a).1 * (trip a).2.1 * (trip a).2.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx1 hy1)
        _ = a := hprod
        _ ≤ n := han
    refine mem_biUnion.mpr ⟨(Nat.log 2 (trip a).1, Nat.log 2 (trip a).2.1, Nat.log 2 (trip a).2.2), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hx_le)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hy_le)),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz_le))⟩⟩
    · exact mem_filter.mpr ⟨ha, rfl, rfl, rfl⟩
  have hbox_bound : ∀ ijk ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K),
      ((box ijk).card : ℝ) ≤ 48 * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) := by
    intro ⟨i, j, k⟩ _
    by_cases hne : (box (i, j, k)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀S := (mem_filter.mp ha₀).1
      have ha₀n : a₀ ≤ n := (mem_Icc.mp (hA.1 (mem_filter.mp ha₀S).1)).2
      obtain ⟨hxY, hyY, hzY, hprod₀⟩ := htrip_spec a₀ ha₀S
      obtain ⟨hi, hj, hk⟩ := (mem_filter.mp ha₀).2
      dsimp only at hi hj hk
      have h2i_gt : Y < 2 ^ (i + 1) := by rw [← hi]; exact hxY.trans (Nat.lt_pow_succ_log_self (by decide) _)
      have h2j_gt : Y < 2 ^ (j + 1) := by rw [← hj]; exact hyY.trans (Nat.lt_pow_succ_log_self (by decide) _)
      have h2k_gt : Y < 2 ^ (k + 1) := by rw [← hk]; exact hzY.trans (Nat.lt_pow_succ_log_self (by decide) _)
      have h2i_le : 2 ^ i ≤ (trip a₀).1 := by rw [← hi]; exact Nat.pow_log_le_self 2 (by omega)
      have h2j_le : 2 ^ j ≤ (trip a₀).2.1 := by rw [← hj]; exact Nat.pow_log_le_self 2 (by omega)
      have h2k_le : 2 ^ k ≤ (trip a₀).2.2 := by rw [← hk]; exact Nat.pow_log_le_self 2 (by omega)
      have hprod_2 : 2 ^ i * 2 ^ j * 2 ^ k ≤ n := by
        calc 2 ^ i * 2 ^ j * 2 ^ k ≤ (trip a₀).1 * (trip a₀).2.1 * (trip a₀).2.2 :=
              Nat.mul_le_mul (Nat.mul_le_mul h2i_le h2j_le) h2k_le
          _ = a₀ := hprod₀
          _ ≤ n := ha₀n
      -- Map box (i, j, k) injectively via trip into H ⊆ [2^i, 2^(i+1)) × [2^j, 2^(j+1)) × [2^k, 2^(k+1))
      let H := (box (i, j, k)).image trip
      have hH_card : H.card = (box (i, j, k)).card :=
        Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq => by
          have h1 := (htrip_spec a₁ (mem_filter.mp ha₁).1).2.2.2
          have h2 := (htrip_spec a₂ (mem_filter.mp ha₂).1).2.2.2
          rw [← h1, ← h2, heq]
      have hH_sub : H ⊆ Finset.Ico (2 ^ i) (2 ^ (i + 1)) ×ˢ
          (Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
        intro t ht
        rcases mem_image.mp ht with ⟨a, ha, rfl⟩
        have haS := (mem_filter.mp ha).1
        obtain ⟨hx, hy, hz, _⟩ := htrip_spec a haS
        obtain ⟨hli, hlj, hlk⟩ := (mem_filter.mp ha).2
        dsimp only at hli hlj hlk
        refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_Ico.mpr ⟨?_, ?_⟩⟩⟩
        · rw [← hli]; exact Nat.pow_log_le_self 2 (by omega)
        · rw [← hli]; exact Nat.lt_pow_succ_log_self (by decide) _
        · rw [← hlj]; exact Nat.pow_log_le_self 2 (by omega)
        · rw [← hlj]; exact Nat.lt_pow_succ_log_self (by decide) _
        · rw [← hlk]; exact Nat.pow_log_le_self 2 (by omega)
        · rw [← hlk]; exact Nat.lt_pow_succ_log_self (by decide) _
      have hH_no := admissible_no_box hA (H := H)
        (fun t ht => by
          rcases mem_image.mp ht with ⟨a, ha, rfl⟩
          rw [(htrip_spec a (mem_filter.mp ha).1).2.2.2]
          exact (mem_filter.mp (mem_filter.mp ha).1).1)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          rcases mem_image.mp ht₁ with ⟨a₁, ha₁, rfl⟩
          rcases mem_image.mp ht₂ with ⟨a₂, ha₂, rfl⟩
          have h1 := (htrip_spec a₁ (mem_filter.mp ha₁).1).2.2.2
          have h2 := (htrip_spec a₂ (mem_filter.mp ha₂).1).2.2.2
          dsimp only at heq; rw [h1, h2] at heq; subst heq; rfl)
      have hIco_card : ∀ m : ℕ, ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := fun m => by
        rw [Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega]
      have hbb := box_bound hH_sub hH_no (hIco_card i) (hIco_card j) (hIco_card k)
        (by positivity) (by positivity) (by positivity)
      rw [hH_card] at hbb
      have hmin_ge : (Y : ℝ) / 2 ≤ min ((2 ^ i : ℕ) : ℝ) (min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ)) := by
        have hiR : (Y : ℝ) / 2 ≤ ((2 ^ i : ℕ) : ℝ) := by
          have : (Y : ℝ) < 2 * ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast (show Y < 2 * 2 ^ i by rw [← pow_succ']; exact h2i_gt)
          linarith
        have hjR : (Y : ℝ) / 2 ≤ ((2 ^ j : ℕ) : ℝ) := by
          have : (Y : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (show Y < 2 * 2 ^ j by rw [← pow_succ']; exact h2j_gt)
          linarith
        have hkR : (Y : ℝ) / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
          have : (Y : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (show Y < 2 * 2 ^ k by rw [← pow_succ']; exact h2k_gt)
          linarith
        exact le_min hiR (le_min hjR hkR)
      have hprodR : ((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprod_2
      have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
      calc ((box (i, j, k)).card : ℝ)
          ≤ 3 * (((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) /
              (min ((2 ^ i : ℕ) : ℝ) (min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ))) ^ (1 / 4 : ℝ) := hbb
        _ ≤ 3 * (n : ℝ) / ((Y : ℝ) / 2) ^ (1 / 4 : ℝ) := by
            apply div_le_div₀ (by positivity) (by linarith) (by positivity)
            exact Real.rpow_le_rpow (by positivity) hmin_ge (by norm_num)
        _ = 3 * (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.div_rpow hYpos.le (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [(Real.rpow_pos_of_pos hYpos _).ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
        _ ≤ 48 * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_le : S.card ≤ ∑ ijk ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K), (box ijk).card :=
    (card_le_card hS_sub).trans Finset.card_biUnion_le
  calc (S.card : ℝ) ≤ ∑ ijk ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K), ((box ijk).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ _ijk ∈ Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K), (48 * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum hbox_bound
    _ = ((Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)).card : ℝ) * (48 * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 48 * ((K : ℝ) ^ 3) * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) := by
        simp only [Finset.card_product, Finset.card_range, Nat.cast_mul]; ring

/-- Elements of form `s * q * r` with `q = lpf a > Y`, `r = lpf (a/q) > Z`, `q > r`, `W ≤ s < R`
have cardinality `O((n / log n) * W^(-1/4) * (log log n + 1)^2)`. -/
private lemma x_div_log_mono {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu
  have hlv : 1 ≤ Real.log v := hlu.trans (Real.log_le_log hu0 huv)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv0.ne' hu0.ne').symm
  have hlog_le : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  have hmul : u * (v / u - 1) = v - u := by field_simp [hu0.ne']
  have h1 : u * (Real.log v - Real.log u) ≤ v - u := by
    rw [hdiff]
    calc u * Real.log (v / u) ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_left hlog_le hu0.le
      _ = v - u := hmul
  nlinarith

private lemma bound_A_mid_s_box_c {n W Z Y R : ℕ}
    (hW : 4 ≤ W) (hWZ : W ≤ Z) (hZY : Z ≤ Y)
    (hZ_cheb : (W : ℝ) / 2 ≤ 10 * ((Z : ℝ) / Real.log (Z : ℝ)))
    {A : Finset ℕ} (hA : admissible n A)
    {a b c : ℕ} (h2a_gt : W ≤ 2 ^ (a + 1)) (h2b_gt : Z < 2 ^ (b + 1)) :
    let S_mid := A.filter fun x =>
      let q := lpf x; let r := lpf (x / q); let s := (x / q) / r
      Y < q ∧ Z < r ∧ r < q ∧ W ≤ s ∧ s < R
    let trip (x : ℕ) : ℕ × ℕ × ℕ := ((x / lpf x) / lpf (x / lpf x), lpf (x / lpf x), lpf x)
    let box := S_mid.filter fun x =>
      Nat.log 2 (trip x).1 = a ∧ Nat.log 2 (trip x).2.1 = b ∧ Nat.log 2 (trip x).2.2 = c
    (box.card : ℝ) ≤
      3 * (((2 ^ a : ℕ) : ℝ) * (10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ)) *
        (10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ))) /
      ((W : ℝ) / 2) ^ (1 / 4 : ℝ) := by
  intro S_mid trip box
  have htrip_mul : ∀ x ∈ S_mid, (trip x).1 * (trip x).2.1 * (trip x).2.2 = x := by
    intro x hx
    obtain ⟨_, hqY, hrZ, _, _, _⟩ := mem_filter.mp hx
    have ha2 : 2 ≤ x := lpf_gt_one_imp_two_le (by omega)
    have haq2 : 2 ≤ x / lpf x := lpf_gt_one_imp_two_le (by omega)
    dsimp only [trip]
    rw [Nat.div_mul_cancel (lpf_dvd haq2), Nat.div_mul_cancel (lpf_dvd ha2)]
  by_cases hne_c : box.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne_c
    have hx₁S := (mem_filter.mp hx₁).1
    obtain ⟨_, hqY₁, _, _, _, _⟩ := mem_filter.mp hx₁S
    obtain ⟨_, _, hc₁⟩ := (mem_filter.mp hx₁).2
    have h2c_gt : Y < 2 ^ (c + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (trip x₁).2.2
      rw [hc₁] at this; dsimp only [trip] at this; omega
    let H := box.image trip
    have hH_card : H.card = box.card :=
      Finset.card_image_of_injOn fun x hx y hy heq => by
        have h1 := htrip_mul x (mem_filter.mp hx).1
        have h2 := htrip_mul y (mem_filter.mp hy).1
        rw [← h1, ← h2, heq]
    let V₁ := Finset.Ico (2 ^ a) (2 ^ (a + 1))
    let V₂ := (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Nat.Prime
    let V₃ := (Finset.Ico (2 ^ c) (2 ^ (c + 1))).filter Nat.Prime
    have hH_sub : H ⊆ V₁ ×ˢ (V₂ ×ˢ V₃) := by
      intro t ht
      rcases mem_image.mp ht with ⟨x, hx, rfl⟩
      have hxS := (mem_filter.mp hx).1
      obtain ⟨hxA, hqY, hrZ, _, hsW, _⟩ := mem_filter.mp hxS
      obtain ⟨hxa, hxb, hxc⟩ := (mem_filter.mp hx).2
      have ha2 : 2 ≤ x := lpf_gt_one_imp_two_le (by omega)
      have hq_pr : (trip x).2.2.Prime := lpf_prime ha2
      have haq2 : 2 ≤ x / lpf x := lpf_gt_one_imp_two_le (by omega)
      have hr_pr : (trip x).2.1.Prime := lpf_prime haq2
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hr_pr⟩,
        mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hq_pr⟩⟩⟩
      · rw [← hxa]; exact Nat.pow_log_le_self 2 (by dsimp only [trip]; omega)
      · rw [← hxa]; exact Nat.lt_pow_succ_log_self (by decide) _
      · rw [← hxb]; exact Nat.pow_log_le_self 2 (by dsimp only [trip]; omega)
      · rw [← hxb]; exact Nat.lt_pow_succ_log_self (by decide) _
      · rw [← hxc]; exact Nat.pow_log_le_self 2 (by dsimp only [trip]; omega)
      · rw [← hxc]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hH_no := admissible_no_box hA (H := H)
      (fun t ht => by
        rcases mem_image.mp ht with ⟨x, hx, rfl⟩
        rw [htrip_mul x (mem_filter.mp hx).1]
        exact (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        rcases mem_image.mp ht₁ with ⟨x₁, hx₁, rfl⟩
        rcases mem_image.mp ht₂ with ⟨x₂, hx₂, rfl⟩
        dsimp only at heq
        rw [htrip_mul x₁ (mem_filter.mp hx₁).1, htrip_mul x₂ (mem_filter.mp hx₂).1] at heq
        subst heq; rfl)
    have hN1 : (V₁.card : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      simp only [V₁, Nat.card_Ico, show 2 ^ (a + 1) - 2 ^ a = 2 ^ a by rw [pow_succ]; omega, le_refl]
    have hN2 : (V₂.card : ℝ) ≤ 10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ) := by
      have hle : V₂.card ≤ Nat.primeCounting (2 ^ (b + 1)) := by
        rw [primeCounting_eq_card_primesIcc]
        refine card_le_card fun p hp => ?_
        have hp' := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.2.one_lt.le, (mem_Ico.mp hp'.1).2.le⟩, hp'.2⟩
      have hcheb := cheb_pi_upper (2 ^ (b + 1)) (Nat.le_self_pow (by omega) 2)
      have : (V₂.card : ℝ) ≤ (Nat.primeCounting (2 ^ (b + 1)) : ℝ) := by exact_mod_cast hle
      linarith [show 10 * (((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ)) =
        10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ) by ring]
    have hN3 : (V₃.card : ℝ) ≤ 10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) := by
      have hle : V₃.card ≤ Nat.primeCounting (2 ^ (c + 1)) := by
        rw [primeCounting_eq_card_primesIcc]
        refine card_le_card fun p hp => ?_
        have hp' := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.2.one_lt.le, (mem_Ico.mp hp'.1).2.le⟩, hp'.2⟩
      have hcheb := cheb_pi_upper (2 ^ (c + 1)) (Nat.le_self_pow (by omega) 2)
      have : (V₃.card : ℝ) ≤ (Nat.primeCounting (2 ^ (c + 1)) : ℝ) := by exact_mod_cast hle
      linarith [show 10 * (((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)) =
        10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) by ring]
    have hlog_b : 0 < Real.log ((2 ^ (b + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 ^ (b + 1) by
        have : 2 ≤ 2 ^ (b + 1) := Nat.le_self_pow (by omega) 2; omega))
    have hlog_c : 0 < Real.log ((2 ^ (c + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 ^ (c + 1) by
        have : 2 ≤ 2 ^ (c + 1) := Nat.le_self_pow (by omega) 2; omega))
    have hbb := box_bound hH_sub hH_no hN1 hN2 hN3 (by positivity) (by positivity) (by positivity)
    rw [hH_card] at hbb
    have hZ_exp : Real.exp 1 ≤ (Z : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (3 : ℝ) ≤ (Z : ℝ) by exact_mod_cast (show 3 ≤ Z by omega)])
    have hN1_ge : (W : ℝ) / 2 ≤ ((2 ^ a : ℕ) : ℝ) := by
      have : (W : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast (show W ≤ 2 * 2 ^ a by rw [← pow_succ']; exact h2a_gt)
      linarith
    have hN2_ge : (W : ℝ) / 2 ≤ 10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ) := by
      have h1 := x_div_log_mono hZ_exp (by exact_mod_cast h2b_gt.le : (Z : ℝ) ≤ ((2 ^ (b + 1) : ℕ) : ℝ))
      linarith [show 10 * (((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ)) =
        10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ) by ring]
    have hN3_ge : (W : ℝ) / 2 ≤ 10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) := by
      have h1 := x_div_log_mono hZ_exp (by exact_mod_cast (hZY.trans h2c_gt.le) : (Z : ℝ) ≤ ((2 ^ (c + 1) : ℕ) : ℝ))
      linarith [show 10 * (((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ)) =
        10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) by ring]
    have hmin_ge : (W : ℝ) / 2 ≤ min ((2 ^ a : ℕ) : ℝ)
        (min (10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ))
          (10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ))) :=
      le_min hN1_ge (le_min hN2_ge hN3_ge)
    exact hbb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hmin_ge (by norm_num)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_c
    rw [hne_c, Finset.card_empty, Nat.cast_zero]
    have hlog_b : 0 < Real.log ((2 ^ (b + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 ^ (b + 1) by
        have : 2 ≤ 2 ^ (b + 1) := Nat.le_self_pow (by omega) 2; omega))
    have hlog_c : 0 < Real.log ((2 ^ (c + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 ^ (c + 1) by
        have : 2 ≤ 2 ^ (c + 1) := Nat.le_self_pow (by omega) 2; omega))
    positivity

private lemma bound_A_mid_s {n W Z Y R : ℕ}
    (hn : 256 ≤ n) (hW : 4 ≤ W) (hWZ : 4 * W ≤ Z) (hZY : Z ≤ Y) (hR : 2 * R * R ≤ n)
    (hZ_cheb : (W : ℝ) / 2 ≤ 10 * ((Z : ℝ) / Real.log (Z : ℝ)))
    {A : Finset ℕ} (hA : admissible n A) :
    ((A.filter fun a =>
        let q := lpf a
        let r := lpf (a / q)
        let s := (a / q) / r
        Y < q ∧ Z < r ∧ r < q ∧ W ≤ s ∧ s < R).card : ℝ) ≤
      120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
        ((Nat.log 2 R + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) := by
  let S_mid := A.filter fun a =>
    let q := lpf a
    let r := lpf (a / q)
    let s := (a / q) / r
    Y < q ∧ Z < r ∧ r < q ∧ W ≤ s ∧ s < R
  let trip (a : ℕ) : ℕ × ℕ × ℕ := ((a / lpf a) / lpf (a / lpf a), lpf (a / lpf a), lpf a)
  have htrip_mul : ∀ a ∈ S_mid, (trip a).1 * (trip a).2.1 * (trip a).2.2 = a := by
    intro a ha
    obtain ⟨_, hqY, hrZ, _, _, _⟩ := mem_filter.mp ha
    have ha2 : 2 ≤ a := lpf_gt_one_imp_two_le (by omega)
    have hqdvd : lpf a ∣ a := lpf_dvd ha2
    have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (by omega)
    have hrdvd : lpf (a / lpf a) ∣ a / lpf a := lpf_dvd haq2
    dsimp [trip]
    calc (a / lpf a) / lpf (a / lpf a) * lpf (a / lpf a) * lpf a
        = (a / lpf a) * lpf a := by rw [Nat.div_mul_cancel hrdvd]
      _ = a := Nat.div_mul_cancel hqdvd
  let Ka := Nat.log 2 R + 1
  let Kb := Nat.log 2 n + 1
  let box (a b c : ℕ) : Finset ℕ :=
    S_mid.filter fun x =>
      Nat.log 2 (trip x).1 = a ∧ Nat.log 2 (trip x).2.1 = b ∧ Nat.log 2 (trip x).2.2 = c
  -- For fixed (a, b), sum over c ≤ Nat.log 2 (n / (2^a * 2^b))
  have hbox_ab : ∀ a ∈ Finset.range Ka, ∀ b ∈ Finset.range Kb,
      ((S_mid.filter fun x => Nat.log 2 (trip x).1 = a ∧ Nat.log 2 (trip x).2.1 = b).card : ℝ) ≤
        120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
          (1 / ((b : ℝ) + 1)) := by
    intro a ha b hb
    let Sab := S_mid.filter fun x => Nat.log 2 (trip x).1 = a ∧ Nat.log 2 (trip x).2.1 = b
    by_cases hne_ab : Sab.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne_ab
      have hx₀S := (mem_filter.mp hx₀).1
      obtain ⟨hx₀A, hqY₀, hrZ₀, hrq₀, hsW₀, hsR₀⟩ := mem_filter.mp hx₀S
      obtain ⟨ha₀, hb₀⟩ := (mem_filter.mp hx₀).2
      dsimp only [trip] at hqY₀ hrZ₀ hrq₀ hsW₀ hsR₀ ha₀ hb₀ ⊢
      have hmul₀ := htrip_mul x₀ hx₀S
      have hx₀n : x₀ ≤ n := (mem_Icc.mp (hA.1 hx₀A)).2
      have h2a_le : 2 ^ a ≤ (trip x₀).1 := by dsimp only [trip]; rw [← ha₀]; exact Nat.pow_log_le_self 2 (by omega)
      have h2a_gt : W ≤ 2 ^ (a + 1) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((x₀ / lpf x₀) / lpf (x₀ / lpf x₀))
        rw [ha₀] at this; omega
      have h2b_le : 2 ^ b ≤ (trip x₀).2.1 := by dsimp only [trip]; rw [← hb₀]; exact Nat.pow_log_le_self 2 (by omega)
      have h2b_gt : Z < 2 ^ (b + 1) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (lpf (x₀ / lpf x₀))
        rw [hb₀] at this; omega
      have h2a_ltR : 2 ^ a < R := h2a_le.trans_lt hsR₀
      -- Since r < q and s * r * q = x₀ ≤ n, we have 2^a * 2^b * 2^b ≤ x₀ ≤ n
      set X : ℝ := (n : ℝ) / (((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ))
      have h2ab_pos : 0 < 2 ^ a * 2 ^ b := by positivity
      have h2ab_le_n : 2 ^ a * 2 ^ b ≤ n := by
        have h1 : 2 ^ a * 2 ^ b ≤ (trip x₀).1 * (trip x₀).2.1 := Nat.mul_le_mul h2a_le h2b_le
        have h2 : 1 ≤ (trip x₀).2.2 := by dsimp only [trip]; omega
        calc 2 ^ a * 2 ^ b = (2 ^ a * 2 ^ b) * 1 := by ring
          _ ≤ ((trip x₀).1 * (trip x₀).2.1) * (trip x₀).2.2 := Nat.mul_le_mul h1 h2
          _ = x₀ := hmul₀
          _ ≤ n := hx₀n
      have hX_sq : (n : ℝ) / ((2 ^ a : ℕ) : ℝ) ≤ X ^ 2 := by
        have h1 : 2 ^ a * (2 ^ b * 2 ^ b) ≤ n := by
          have h2b_le_q : 2 ^ b ≤ (trip x₀).2.2 := h2b_le.trans hrq₀.le
          calc 2 ^ a * (2 ^ b * 2 ^ b) = 2 ^ a * 2 ^ b * 2 ^ b := by ring
            _ ≤ (trip x₀).1 * (trip x₀).2.1 * (trip x₀).2.2 :=
              Nat.mul_le_mul (Nat.mul_le_mul h2a_le h2b_le) h2b_le_q
            _ = x₀ := hmul₀
            _ ≤ n := hx₀n
        have h1R : ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
          have h1' : ((2 ^ a * (2 ^ b * 2 ^ b) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_mul, Nat.cast_mul, ← sq] at h1'
          exact h1'
        dsimp [X]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (n : ℝ) * (((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)) ^ 2 =
            (n : ℝ) * ((2 ^ a : ℕ) : ℝ) * (((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ 2) := by ring
        rw [this]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) * ((2 ^ a : ℕ) : ℝ) by positivity]
      have hX_ge16 : 16 ≤ X := by
        dsimp [X]
        rw [le_div_iff₀ (by positivity)]
        have h1 : 16 * (2 ^ a * 2 ^ b) ≤ n := by
          have hq16 : 16 ≤ (trip x₀).2.2 := by dsimp only [trip]; omega
          calc 16 * (2 ^ a * 2 ^ b) = 2 ^ a * 2 ^ b * 16 := by ring
            _ ≤ (trip x₀).1 * (trip x₀).2.1 * (trip x₀).2.2 :=
              Nat.mul_le_mul (Nat.mul_le_mul h2a_le h2b_le) hq16
            _ = x₀ := hmul₀
            _ ≤ n := hx₀n
        have h1R : ((16 * (2 ^ a * 2 ^ b) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h1R
        exact h1R
      have hlogX_ge : Real.log (n : ℝ) / 4 ≤ Real.log X := by
        -- X^2 ≥ n / 2^a ≥ √n ⇒ X^4 ≥ n ⇒ 4 log X ≥ log n!
        have h1 : (n : ℝ) ≤ X ^ 4 := by
          have h2asq : ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
            have h2a_sq : 2 ^ a * 2 ^ a ≤ n :=
              (Nat.mul_le_mul h2a_ltR.le h2a_ltR.le).trans ((by nlinarith : R * R ≤ 2 * R * R).trans hR)
            rw [sq]; exact_mod_cast h2a_sq
          have h2a_le_sq : ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le h2asq
          have hge_sq : Real.sqrt (n : ℝ) ≤ X ^ 2 := by
            have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / ((2 ^ a : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              calc Real.sqrt (n : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
                _ = (n : ℝ) := Real.mul_self_sqrt (by positivity)
            exact this.trans hX_sq
          calc (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge_sq 2
            _ = X ^ 4 := by ring
        have h2 : Real.log (n : ℝ) ≤ Real.log (X ^ 4) := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        norm_num at h2
        linarith
      -- Cover Sab by c ∈ range (C + 1) where C = Nat.log 2 (n / (2^a * 2^b))
      let C := Nat.log 2 (n / (2 ^ a * 2 ^ b))
      have h2C_le : ((2 ^ C : ℕ) : ℝ) ≤ X := by
        have h1 : 2 ^ C ≤ n / (2 ^ a * 2 ^ b) := Nat.pow_log_le_self 2 (by
          have : 1 ≤ n / (2 ^ a * 2 ^ b) := Nat.div_pos h2ab_le_n h2ab_pos
          omega)
        have h2 : 2 ^ C * (2 ^ a * 2 ^ b) ≤ n := (Nat.le_div_iff_mul_le h2ab_pos).mp h1
        dsimp [X]
        rw [le_div_iff₀ (by positivity)]
        have h2R : ((2 ^ C * (2 ^ a * 2 ^ b) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_mul, Nat.cast_mul] at h2R
        exact h2R
      have hSab_sub : Sab ⊆ (Finset.range (C + 1)).biUnion (fun c => box a b c) := by
        intro x hx
        have hxS := (mem_filter.mp hx).1
        obtain ⟨hxA, hqY, hrZ, hrq, hsW, hsR⟩ := mem_filter.mp hxS
        obtain ⟨hxa, hxb⟩ := (mem_filter.mp hx).2
        have hmul := htrip_mul x hxS
        have hxn : x ≤ n := (mem_Icc.mp (hA.1 hxA)).2
        have hq_le : (trip x).2.2 ≤ n / (2 ^ a * 2 ^ b) := by
          rw [Nat.le_div_iff_mul_le h2ab_pos]
          have h1 : 2 ^ a ≤ (trip x).1 := by rw [← hxa]; exact Nat.pow_log_le_self 2 (by dsimp only [trip]; omega)
          have h2 : 2 ^ b ≤ (trip x).2.1 := by rw [← hxb]; exact Nat.pow_log_le_self 2 (by dsimp only [trip]; omega)
          calc (trip x).2.2 * (2 ^ a * 2 ^ b) = 2 ^ a * 2 ^ b * (trip x).2.2 := by ring
            _ ≤ (trip x).1 * (trip x).2.1 * (trip x).2.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
            _ = x := hmul
            _ ≤ n := hxn
        refine mem_biUnion.mpr ⟨Nat.log 2 (trip x).2.2,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hq_le)),
          mem_filter.mpr ⟨hxS, hxa, hxb, rfl⟩⟩
      -- Bound each box a b c via bound_A_mid_s_box_c
      have hbox_c : ∀ c ∈ Finset.range (C + 1),
          ((box a b c).card : ℝ) ≤
            3 * (((2 ^ a : ℕ) : ℝ) * (10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ)) *
              (10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ))) /
            ((W : ℝ) / 2) ^ (1 / 4 : ℝ) := fun c _ =>
        bound_A_mid_s_box_c hW (by omega) hZY hZ_cheb hA h2a_gt h2b_gt
      -- Sum hbox_c over c ∈ range (C + 1) and apply dyadic_prime_sum_le!
      have hcard_ab : (Sab.card : ℝ) ≤ ∑ c ∈ Finset.range (C + 1), ((box a b c).card : ℝ) := by
        exact_mod_cast (card_le_card hSab_sub).trans Finset.card_biUnion_le
      have hlog_b_eq : Real.log ((2 ^ (b + 1) : ℕ) : ℝ) = ((b : ℝ) + 1) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
      have hdyad := dyadic_prime_sum_le hX_ge16 h2C_le
      calc (Sab.card : ℝ)
          ≤ ∑ c ∈ Finset.range (C + 1),
              3 * (((2 ^ a : ℕ) : ℝ) * (10 * ((2 ^ (b + 1) : ℕ) : ℝ) / Real.log ((2 ^ (b + 1) : ℕ) : ℝ)) *
                (10 * ((2 ^ (c + 1) : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ))) /
              ((W : ℝ) / 2) ^ (1 / 4 : ℝ) := hcard_ab.trans (Finset.sum_le_sum hbox_c)
        _ = (1200 * ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) /
              (Real.log ((2 ^ (b + 1) : ℕ) : ℝ) * ((W : ℝ) / 2) ^ (1 / 4 : ℝ))) *
            ∑ c ∈ Finset.range (C + 1), ((2 ^ c : ℕ) : ℝ) / Real.log ((2 ^ (c + 1) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hb2 : ((2 ^ (b + 1) : ℕ) : ℝ) = 2 * ((2 ^ b : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
            have hc2 : ((2 ^ (c + 1) : ℕ) : ℝ) = 2 * ((2 ^ c : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
            rw [hb2, hc2]; ring
        _ ≤ (1200 * ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) /
              (Real.log ((2 ^ (b + 1) : ℕ) : ℝ) * ((W : ℝ) / 2) ^ (1 / 4 : ℝ))) * (6 * X / Real.log X) := by
            have hlog_b : 0 < Real.log ((2 ^ (b + 1) : ℕ) : ℝ) := by rw [hlog_b_eq]; positivity
            exact mul_le_mul_of_nonneg_left hdyad (by positivity)
        _ = 7200 * (n : ℝ) / (Real.log X * Real.log ((2 ^ (b + 1) : ℕ) : ℝ) * ((W : ℝ) / 2) ^ (1 / 4 : ℝ)) := by
            dsimp [X]; field_simp [show ((2 ^ a : ℕ) : ℝ) ≠ 0 by positivity, show ((2 ^ b : ℕ) : ℝ) ≠ 0 by positivity]; ring
        _ ≤ 7200 * (n : ℝ) / ((Real.log (n : ℝ) / 4) * (((b : ℝ) + 1) * (1 / 2)) * ((W : ℝ) / 2) ^ (1 / 4 : ℝ)) := by
            have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [hlog_b_eq]
            have : (Real.log (n : ℝ) / 4) * (((b : ℝ) + 1) * (1 / 2)) ≤ Real.log X * (((b : ℝ) + 1) * Real.log 2) :=
              mul_le_mul hlogX_ge (mul_le_mul_of_nonneg_left hlog2_ge (by positivity)) (by positivity) (by linarith)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = 57600 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1)) := by
            have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            field_simp [hln.ne', show (0 : ℝ) < (b : ℝ) + 1 by positivity,
              show (0 : ℝ) < ((W : ℝ) / 2) ^ (1 / 4 : ℝ) by positivity]
            ring
        _ ≤ 120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1)) := by
            have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            have hnn : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1)) := by positivity
            have h1 : 57600 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1)) =
                57600 * (((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1))) := by ring
            have h2 : 120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1)) =
                120000 * (((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((b : ℝ) + 1))) := by ring
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_ab
      change (Sab.card : ℝ) ≤ _
      rw [hne_ab, Finset.card_empty, Nat.cast_zero]
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
  -- Sum over (a, b) ∈ range Ka × range Kb
  have hS_sub : S_mid ⊆ (Finset.range Ka ×ˢ Finset.range Kb).biUnion
      (fun ab => S_mid.filter fun x => Nat.log 2 (trip x).1 = ab.1 ∧ Nat.log 2 (trip x).2.1 = ab.2) := by
    intro x hx
    obtain ⟨hxA, _, _, _, _, hsR⟩ := mem_filter.mp hx
    have hmul := htrip_mul x hx
    have hxn : x ≤ n := (mem_Icc.mp (hA.1 hxA)).2
    have hr_le : (trip x).2.1 ≤ n := by
      have h1 : 1 ≤ (trip x).1 := by dsimp only [trip]; have := (mem_filter.mp hx).2.2.2.2.1; omega
      have h2 : 1 ≤ (trip x).2.2 := by dsimp only [trip]; have := (mem_filter.mp hx).2.1; omega
      have h3 : (trip x).2.1 ≤ (trip x).1 * (trip x).2.1 := Nat.le_mul_of_pos_left _ h1
      have h4 : (trip x).1 * (trip x).2.1 ≤ (trip x).1 * (trip x).2.1 * (trip x).2.2 := Nat.le_mul_of_pos_right _ h2
      omega
    refine mem_biUnion.mpr ⟨(Nat.log 2 (trip x).1, Nat.log 2 (trip x).2.1),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hsR.le)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hr_le))⟩,
      mem_filter.mpr ⟨hx, rfl, rfl⟩⟩
  have hcard : (S_mid.card : ℝ) ≤ ∑ ab ∈ Finset.range Ka ×ˢ Finset.range Kb,
      ((S_mid.filter fun x => Nat.log 2 (trip x).1 = ab.1 ∧ Nat.log 2 (trip x).2.1 = ab.2).card : ℝ) := by
    exact_mod_cast (card_le_card hS_sub).trans Finset.card_biUnion_le
  calc (S_mid.card : ℝ)
      ≤ ∑ ab ∈ Finset.range Ka ×ˢ Finset.range Kb,
          120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) * (1 / ((ab.2 : ℝ) + 1)) :=
        hcard.trans (Finset.sum_le_sum fun ab hab => hbox_ab ab.1 (mem_product.mp hab).1 ab.2 (mem_product.mp hab).2)
    _ = 120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
          ((Ka : ℝ) * ∑ b ∈ Finset.range Kb, (1 : ℝ) / ((b : ℝ) + 1)) := by
        rw [Finset.sum_product]
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
          ((Ka : ℝ) * (Real.log ((Kb : ℝ) + 1) + 1)) := by
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        gcongr
        exact harmonic_le_log Kb
    _ = 120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
          ((Nat.log 2 R + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) := by
        have hKb : (Kb : ℝ) + 1 = ((Nat.log 2 n + 2 : ℕ) : ℝ) := by dsimp [Kb]; push_cast; ring
        rw [hKb]; ring

/-! ### Part 5: Semiprime Form `(P)` and `C_4`-Overlap Bonferroni Bound -/

/-- Pairwise overlap bound for `I_s = {q * r | s * q * r ∈ A_sp}` (`s ≠ t < W`):
`|I_s ∩ I_t| ≤ 200 * (n / (log n * √Z) + √n)`. -/
private lemma overlap_bound {n W Z Y : ℕ}
    (hn : 16 ≤ n) (hW : 1 ≤ W) (hWZ : W ≤ Z) (hZY : Z ≤ Y)
    {A : Finset ℕ} (hA : admissible n A)
    {s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsW : s < W) (htW : t < W) (hst : s ≠ t) :
    let A_sp := A.filter fun a =>
      let q := lpf a; let r := lpf (a / q); let u := (a / q) / r
      Y < q ∧ Z < r ∧ r < q ∧ 1 ≤ u ∧ u < W
    let I (u : ℕ) : Finset ℕ := (A_sp.filter fun a => (a / lpf a) / lpf (a / lpf a) = u).image (fun a => a / u)
    (((I s ∩ I t).card : ℝ) ≤ 400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ)) := by
  intro A_sp I
  -- Every m ∈ I s ∩ I t has unique prime factorization m = q * r with q = lpf m > r = m / q > Z, q * r ≤ n,
  -- and BOTH s * q * r ∈ A and t * q * r ∈ A.
  have hmem_I : ∀ {u m : ℕ}, 1 ≤ u → u < W → m ∈ I u →
      let q := lpf m; let r := m / q
      q.Prime ∧ r.Prime ∧ Y < q ∧ Z < r ∧ r < q ∧ q * r = m ∧ u * m ∈ A ∧ m ≤ n := by
    intro u m hu1 huW hm
    rcases mem_image.mp hm with ⟨a, ha, rfl⟩
    have ha_sp := (mem_filter.mp ha).1
    have hu_eq : (a / lpf a) / lpf (a / lpf a) = u := (mem_filter.mp ha).2
    obtain ⟨haA, hqY, hrZ, hrq, _, _⟩ := mem_filter.mp ha_sp
    have ha2 : 2 ≤ a := lpf_gt_one_imp_two_le (by omega)
    have hq_pr : (lpf a).Prime := lpf_prime ha2
    have hqdvd : lpf a ∣ a := lpf_dvd ha2
    have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (by omega)
    have hr_pr : (lpf (a / lpf a)).Prime := lpf_prime haq2
    have hrdvd : lpf (a / lpf a) ∣ a / lpf a := lpf_dvd haq2
    have ha_eq : u * (lpf a * lpf (a / lpf a)) = a := by
      rw [← hu_eq]
      calc (a / lpf a) / lpf (a / lpf a) * (lpf a * lpf (a / lpf a))
          = ((a / lpf a) / lpf (a / lpf a) * lpf (a / lpf a)) * lpf a := by ring
        _ = (a / lpf a) * lpf a := by rw [Nat.div_mul_cancel hrdvd]
        _ = a := Nat.div_mul_cancel hqdvd
    have hm_eq : a / u = lpf a * lpf (a / lpf a) := by
      calc a / u = (u * (lpf a * lpf (a / lpf a))) / u := by rw [ha_eq]
        _ = lpf a * lpf (a / lpf a) := Nat.mul_div_cancel_left _ (show 0 < u by omega)
    have hlpf_m : lpf (a / u) = lpf a := by
      have hpf : (lpf a * lpf (a / lpf a)).primeFactors = {lpf a, lpf (a / lpf a)} := by
        ext p; simp only [Nat.mem_primeFactors, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          rcases hp.dvd_mul.mp hdvd with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp h)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr_pr).mp h)
        · rintro (rfl | rfl)
          · exact ⟨hq_pr, dvd_mul_right _ _, Nat.mul_ne_zero hq_pr.ne_zero hr_pr.ne_zero⟩
          · exact ⟨hr_pr, dvd_mul_left _ _, Nat.mul_ne_zero hq_pr.ne_zero hr_pr.ne_zero⟩
      have hne : (lpf a * lpf (a / lpf a)).primeFactors.Nonempty := ⟨lpf a, by rw [hpf]; simp⟩
      conv_lhs => rw [hm_eq, lpf, dif_pos hne]
      apply le_antisymm
      · rw [Finset.max'_le_iff]; intro p hp; rw [hpf] at hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
      · exact Finset.le_max' _ _ (by rw [hpf]; simp)
    have hdiv_m : (a / u) / lpf (a / u) = lpf (a / lpf a) := by
      rw [hlpf_m, hm_eq, Nat.mul_div_cancel_left _ hq_pr.pos]
    refine ⟨hlpf_m ▸ hq_pr, hdiv_m ▸ hr_pr, hlpf_m ▸ hqY, hdiv_m ▸ hrZ,
      by rw [hdiv_m, hlpf_m]; exact hrq, by rw [hdiv_m, hlpf_m, hm_eq],
      by rw [hm_eq, ha_eq]; exact haA, (Nat.div_le_self a u).trans (mem_Icc.mp (hA.1 haA)).2⟩
  -- Build bipartite edge set E = {(r, q) | q * r ∈ I s ∩ I t, q > r}
  let E : Finset (ℕ × ℕ) := (I s ∩ I t).image fun m => (m / lpf m, lpf m)
  have hE_card : E.card = (I s ∩ I t).card :=
    Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq => by
      have h1 := (hmem_I hs1 hsW (mem_inter.mp hm₁).1).2.2.2.2.2.1
      have h2 := (hmem_I hs1 hsW (mem_inter.mp hm₂).1).2.2.2.2.2.1
      rcases Prod.mk.inj heq with ⟨hr, hq⟩
      rw [← h1, ← h2, hr, hq]
  -- E is C₄-free!
  have hE_c4 : ∀ r₁ r₂ q₁ q₂, r₁ ≠ r₂ → q₁ ≠ q₂ →
      (r₁, q₁) ∈ E → (r₁, q₂) ∈ E → (r₂, q₁) ∈ E → (r₂, q₂) ∈ E → False := by
    intro r₁ r₂ q₁ q₂ hr hq h11 h12 h21 h22
    have hmemE : ∀ {r q}, (r, q) ∈ E → q.Prime ∧ r.Prime ∧ Z < r ∧ r < q ∧ s * (q * r) ∈ A ∧ t * (q * r) ∈ A := by
      intro r q h
      rcases mem_image.mp h with ⟨m, hm, heq⟩
      have hs' := hmem_I hs1 hsW (mem_inter.mp hm).1
      have ht' := hmem_I ht1 htW (mem_inter.mp hm).2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hs'.1, hs'.2.1, hs'.2.2.2.1, hs'.2.2.2.2.1, hs'.2.2.2.2.2.1.symm ▸ hs'.2.2.2.2.2.2.1,
        ht'.2.2.2.2.2.1.symm ▸ ht'.2.2.2.2.2.2.1⟩
    have e11 := hmemE h11; have e12 := hmemE h12; have e21 := hmemE h21; have e22 := hmemE h22
    -- Note s, t < W ≤ Z < r₁, r₂ < q₁, q₂, so all 8 products {s, t} × {q₁, q₂} × {r₁, r₂} are distinct!
    let H : Finset (ℕ × ℕ × ℕ) := ({s, t} : Finset ℕ) ×ˢ (({q₁, q₂} : Finset ℕ) ×ˢ ({r₁, r₂} : Finset ℕ))
    have hH_map : ∀ x ∈ H, x.1 * x.2.1 * x.2.2 ∈ A := by
      rintro ⟨u, q, r⟩ hx
      simp only [H, mem_product, mem_insert, mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩
      · simpa [mul_assoc] using e11.2.2.2.2.1
      · simpa [mul_assoc] using e21.2.2.2.2.1
      · simpa [mul_assoc] using e12.2.2.2.2.1
      · simpa [mul_assoc] using e22.2.2.2.2.1
      · simpa [mul_assoc] using e11.2.2.2.2.2
      · simpa [mul_assoc] using e21.2.2.2.2.2
      · simpa [mul_assoc] using e12.2.2.2.2.2
      · simpa [mul_assoc] using e22.2.2.2.2.2
    have hH_inj : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2) (H : Set (ℕ × ℕ × ℕ)) := by
      rintro ⟨u₁, a₁, b₁⟩ hx₁ ⟨u₂, a₂, b₂⟩ hx₂ heq
      simp only [Finset.mem_coe, H, mem_product, mem_insert, mem_singleton] at hx₁ hx₂
      -- Every element in H has q = lpf (u*a*b), r = lpf ((u*a*b)/q), u = remainder!
      have ha1p : a₁.Prime := by rcases hx₁.2.1 with rfl | rfl; exact e11.1; exact e12.1
      have ha2p : a₂.Prime := by rcases hx₂.2.1 with rfl | rfl; exact e11.1; exact e12.1
      have hb1p : b₁.Prime := by rcases hx₁.2.2 with rfl | rfl; exact e11.2.1; exact e21.2.1
      have hb2p : b₂.Prime := by rcases hx₂.2.2 with rfl | rfl; exact e11.2.1; exact e21.2.1
      have hu1lt : u₁ < Z := by rcases hx₁.1 with rfl | rfl <;> omega
      have hu2lt : u₂ < Z := by rcases hx₂.1 with rfl | rfl <;> omega
      have hb1gt : Z < b₁ := by rcases hx₁.2.2 with rfl | rfl; exact e11.2.2.1; exact e21.2.2.1
      have hb2gt : Z < b₂ := by rcases hx₂.2.2 with rfl | rfl; exact e11.2.2.1; exact e21.2.2.1
      have ha1gt : b₁ < a₁ ∧ b₂ < a₁ := by
        rcases hx₁.2.1 with rfl | rfl <;> rcases hx₁.2.2 with rfl | rfl <;> rcases hx₂.2.2 with rfl | rfl <;>
          exact ⟨by first | exact e11.2.2.2.1 | exact e12.2.2.2.1 | exact e21.2.2.2.1 | exact e22.2.2.2.1,
                 by first | exact e11.2.2.2.1 | exact e12.2.2.2.1 | exact e21.2.2.2.1 | exact e22.2.2.2.1⟩
      have ha2gt : b₁ < a₂ ∧ b₂ < a₂ := by
        rcases hx₂.2.1 with rfl | rfl <;> rcases hx₁.2.2 with rfl | rfl <;> rcases hx₂.2.2 with rfl | rfl <;>
          exact ⟨by first | exact e11.2.2.2.1 | exact e12.2.2.2.1 | exact e21.2.2.2.1 | exact e22.2.2.2.1,
                 by first | exact e11.2.2.2.1 | exact e12.2.2.2.1 | exact e21.2.2.2.1 | exact e22.2.2.2.1⟩
      -- a₁ ∣ u₂ * a₂ * b₂; since a₁ > b₂ > Z > u₂, a₁ = a₂!
      have ha_eq : a₁ = a₂ := by
        have hdvd : a₁ ∣ u₂ * a₂ * b₂ := ⟨u₁ * b₁, by linarith⟩
        rcases ha1p.dvd_mul.mp hdvd with h | h
        · rcases ha1p.dvd_mul.mp h with h' | h'
          · exfalso; have hu2p : 0 < u₂ := by rcases hx₂.1 with rfl | rfl <;> omega
            have := Nat.le_of_dvd hu2p h'; omega
          · exact (Nat.prime_dvd_prime_iff_eq ha1p ha2p).mp h'
        · exfalso; have := (Nat.prime_dvd_prime_iff_eq ha1p hb2p).mp h; omega
      subst ha_eq
      -- Cancel a₁: u₁ * b₁ = u₂ * b₂; since b₁ > Z > u₂, b₁ = b₂!
      have hub : u₁ * b₁ = u₂ * b₂ := by
        have : a₁ * (u₁ * b₁) = a₁ * (u₂ * b₂) := by linarith
        exact Nat.eq_of_mul_eq_mul_left ha1p.pos this
      have hb_eq : b₁ = b₂ := by
        have hdvd : b₁ ∣ u₂ * b₂ := ⟨u₁, by linarith⟩
        rcases hb1p.dvd_mul.mp hdvd with h | h
        · exfalso; have hu2p : 0 < u₂ := by rcases hx₂.1 with rfl | rfl <;> omega
          have := Nat.le_of_dvd hu2p h; omega
        · exact (Nat.prime_dvd_prime_iff_eq hb1p hb2p).mp h
      subst hb_eq
      have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hb1p.pos hub
      subst hu_eq; rfl
    exact admissible_no_box hA hH_map hH_inj s t q₁ q₂ r₁ r₂ hst hq hr
      (by simp [H]) (by simp [H]) (by simp [H]) (by simp [H])
      (by simp [H]) (by simp [H]) (by simp [H]) (by simp [H])
  -- Dyadic decomposition on r ∈ [2^b, 2^(b+1)) for b from Nat.log 2 Z to Nat.log 2 (Nat.sqrt n)
  let B0 := Nat.log 2 Z
  let B1 := Nat.log 2 (Nat.sqrt n)
  let Eb (b : ℕ) := E.filter fun rq => Nat.log 2 rq.1 = b
  have hE_sub : E ⊆ (Finset.Icc B0 B1).biUnion Eb := by
    intro rq hrq
    rcases mem_image.mp hrq with ⟨m, hm, rfl⟩
    have hs' := hmem_I hs1 hsW (mem_inter.mp hm).1
    have hr_gtZ : Z < m / lpf m := hs'.2.2.2.1
    have hr_ltq : m / lpf m < lpf m := hs'.2.2.2.2.1
    have hmul : lpf m * (m / lpf m) = m := hs'.2.2.2.2.2.1
    have hmn : m ≤ n := hs'.2.2.2.2.2.2.2
    have hr_le_sq : m / lpf m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    refine mem_biUnion.mpr ⟨Nat.log 2 (m / lpf m),
      mem_Icc.mpr ⟨Nat.log_mono_right hr_gtZ.le, Nat.log_mono_right hr_le_sq⟩,
      mem_filter.mpr ⟨hrq, rfl⟩⟩
  have hEb_bound : ∀ b ∈ Finset.Icc B0 B1,
      ((Eb b).card : ℝ) ≤
        ((2 ^ b : ℕ) : ℝ) +
        40 * (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ)) := by
    intro b hb
    let Vr := (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Nat.Prime
    let Vq := (Finset.Icc 1 (n / 2 ^ b)).filter Nat.Prime
    have hEb_sub : Eb b ⊆ Vr ×ˢ Vq := by
      intro rq hrq
      have h1 := (mem_filter.mp hrq).1
      have h2 := (mem_filter.mp hrq).2
      rcases mem_image.mp h1 with ⟨m, hm, rfl⟩
      have hs' := hmem_I hs1 hsW (mem_inter.mp hm).1
      have hr1 : 1 ≤ m / lpf m := by have := hs'.2.1.one_lt; omega
      have h2b_le : 2 ^ b ≤ m / lpf m := by rw [← h2]; exact Nat.pow_log_le_self 2 (by omega)
      have hq_le : lpf m ≤ n / 2 ^ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
        have hmul := hs'.2.2.2.2.2.1; have hmn := hs'.2.2.2.2.2.2.2; nlinarith)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨h2b_le, by rw [← h2]; exact Nat.lt_pow_succ_log_self (by decide) _⟩, hs'.2.1⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hs'.1.one_lt.le, hq_le⟩, hs'.1⟩⟩
    have hEb_c4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
        (u₁, v₁) ∈ Eb b → (u₁, v₂) ∈ Eb b → (u₂, v₁) ∈ Eb b → (u₂, v₂) ∈ Eb b → False :=
      fun u₁ u₂ v₁ v₂ hu hv h1 h2 h3 h4 =>
        hE_c4 u₁ u₂ v₁ v₂ hu hv (mem_filter.mp h1).1 (mem_filter.mp h2).1 (mem_filter.mp h3).1 (mem_filter.mp h4).1
    have hkst := kst_edge_bound hEb_sub hEb_c4
    -- Bound |Vr| ≤ 2^b
    have hVr_le : (Vr.card : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      have hle : Vr.card ≤ 2 ^ b := by
        calc Vr.card ≤ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).card := card_filter_le _ _
          _ = 2 ^ b := by rw [Nat.card_Ico, pow_succ]; omega
      exact_mod_cast hle
    -- Bound |Vq| ≤ π(n / 2^b) ≤ 40 * n / (2^b * log n) since n / 2^b ≥ Nat.sqrt n ≥ √n / 2
    have h2b_le_sq : 2 ^ b ≤ Nat.sqrt n := by
      have hb1 : b ≤ Nat.log 2 (Nat.sqrt n) := (mem_Icc.mp hb).2
      have hsq_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      calc 2 ^ b ≤ 2 ^ (Nat.log 2 (Nat.sqrt n)) := Nat.pow_le_pow_right (by omega) hb1
        _ ≤ Nat.sqrt n := Nat.pow_log_le_self 2 (by omega)
    have hnq_ge : Nat.sqrt n ≤ n / 2 ^ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have := Nat.sqrt_le n; nlinarith)
    have hnq_ge4 : 4 ≤ n / 2 ^ b := (Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ n)).trans hnq_ge
    have hVq_le : (Vq.card : ℝ) ≤ 40 * (n : ℝ) / (((2 ^ b : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      have hVq_eq : Vq.card = Nat.primeCounting (n / 2 ^ b) := (primeCounting_eq_card_primesIcc _).symm
      rw [hVq_eq]
      have hcheb := cheb_pi_upper (n / 2 ^ b) (by omega)
      have hdiv_le : ((n / 2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (2 ^ b)
      have hlog_ge : Real.log (n : ℝ) / 4 ≤ Real.log ((n / 2 ^ b : ℕ) : ℝ) := by
        have hN_ge : Real.sqrt (n : ℝ) / 2 ≤ (Nat.sqrt n : ℝ) := by
          have h1 : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity)]
            exact_mod_cast (show n < (Nat.sqrt n + 1) ^ 2 by rw [sq]; exact Nat.lt_succ_sqrt n)
          have h2 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) :=
            (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
          linarith
        have h1 : Real.log (n : ℝ) / 2 - Real.log 2 ≤ Real.log (Nat.sqrt n : ℝ) := by
          calc Real.log (n : ℝ) / 2 - Real.log 2
              = Real.log (Real.sqrt (n : ℝ) / 2) := by
                rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity)]
            _ ≤ Real.log (Nat.sqrt n : ℝ) := Real.log_le_log (by positivity) hN_ge
        have h2 : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
          have : (2 : ℝ) ^ 4 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
          calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; ring
            _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) this
        have h3 : Real.log (Nat.sqrt n : ℝ) ≤ Real.log ((n / 2 ^ b : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < Nat.sqrt n by have := Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ n); omega))
            (by exact_mod_cast hnq_ge)
        linarith
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      calc (Nat.primeCounting (n / 2 ^ b) : ℝ)
          ≤ 10 * (((n / 2 ^ b : ℕ) : ℝ) / Real.log ((n / 2 ^ b : ℕ) : ℝ)) := hcheb
        _ ≤ 10 * (((n : ℝ) / ((2 ^ b : ℕ) : ℝ)) / (Real.log (n : ℝ) / 4)) := by
            gcongr
        _ = 40 * (n : ℝ) / (((2 ^ b : ℕ) : ℝ) * Real.log (n : ℝ)) := by ring
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsq2b : Real.sqrt ((2 ^ b : ℕ) : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hprod : (Vq.card : ℝ) * Real.sqrt (Vr.card : ℝ) ≤
        40 * (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ)) := by
      calc (Vq.card : ℝ) * Real.sqrt (Vr.card : ℝ)
          ≤ (40 * (n : ℝ) / (((2 ^ b : ℕ) : ℝ) * Real.log (n : ℝ))) * Real.sqrt ((2 ^ b : ℕ) : ℝ) :=
            mul_le_mul hVq_le (Real.sqrt_le_sqrt hVr_le) (Real.sqrt_nonneg _) (by positivity)
        _ = 40 * (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ)) := by
            have hsqne : Real.sqrt ((2 ^ b : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hln.ne', hsqne, show ((2 ^ b : ℕ) : ℝ) ≠ 0 by positivity]
            nlinarith
    have h1 : ((Eb b).card : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) + 40 * (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ)) :=
      hkst.trans (add_le_add hVr_le hprod)
    exact h1
  -- Sum hEb_bound over b ∈ Icc B0 B1
  have hcard : ((I s ∩ I t).card : ℝ) ≤ ∑ b ∈ Finset.Icc B0 B1, ((Eb b).card : ℝ) := by
    rw [← hE_card]
    exact_mod_cast (card_le_card hE_sub).trans Finset.card_biUnion_le
  have hsum_2b : ∑ b ∈ Finset.Icc B0 B1, ((2 ^ b : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsub : Finset.Icc B0 B1 ⊆ Finset.range (B1 + 1) := fun b hb => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hb).2)
    have hnat : ∑ b ∈ Finset.range (B1 + 1), 2 ^ b ≤ 2 * 2 ^ B1 := by
      have := sum_two_pow B1
      rw [pow_succ'] at this; omega
    have h2B1 : 2 ^ B1 ≤ Nat.sqrt n := Nat.pow_log_le_self 2 (by have := Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ n); omega)
    calc ∑ b ∈ Finset.Icc B0 B1, ((2 ^ b : ℕ) : ℝ)
        ≤ ∑ b ∈ Finset.range (B1 + 1), ((2 ^ b : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * ((2 ^ B1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 h2B1
      _ ≤ 2 * Real.sqrt (n : ℝ) := by
          gcongr; exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  have hsum_inv_sq : ∑ b ∈ Finset.Icc B0 B1, (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ) ≤
      6 / Real.sqrt (Z : ℝ) := by
    have hr : (1 : ℝ) / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((3 / 4 : ℝ) ^ k) ≤ 4 := by
      intro m
      have h1 := geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) m
      have hden : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
      rw [hden] at h1
      have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
      linarith
    have hsqrt_pow2 : ∀ k : ℕ, Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]; norm_num
    have hshift : ∑ b ∈ Finset.Icc B0 B1, (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ) ≤
        (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (B1 + 1), ((3 / 4 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Finset.Icc B0 B1, (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ)
          ≤ ∑ b ∈ Finset.Icc B0 B1, (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * ((3 / 4 : ℝ) ^ (b - B0)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb0 : B0 ≤ b := (mem_Icc.mp hb).1
            have heq : 2 ^ b = 2 ^ B0 * 2 ^ (b - B0) := by rw [← pow_add, Nat.add_sub_cancel' hb0]
            have hlhs : (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ) =
                (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * (1 / Real.sqrt 2) ^ (b - B0) := by
              rw [heq, Nat.cast_mul, Real.sqrt_mul (by positivity), hsqrt_pow2 (b - B0), ← one_div_mul_one_div, ← one_div_pow]
            rw [hlhs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity) hr _)
              (one_div_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ ∑ k ∈ Finset.range (B1 + 1), (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * ((3 / 4 : ℝ) ^ k) := by
            have hbij : ∑ b ∈ Finset.Icc B0 B1, (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * ((3 / 4 : ℝ) ^ (b - B0)) =
                ∑ k ∈ (Finset.Icc B0 B1).image (fun b => b - B0),
                  (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * ((3 / 4 : ℝ) ^ k) := by
              rw [Finset.sum_image]
              intro b₁ hb₁ b₂ hb₂ h
              simp only [Finset.mem_coe, mem_Icc] at hb₁ hb₂
              dsimp only at h; omega
            rw [hbij]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk; rcases mem_image.mp hk with ⟨b, hb, rfl⟩
            exact mem_range.mpr (by have := (mem_Icc.mp hb).2; omega)
    have h2B0_ge : (Z : ℝ) / 2 ≤ ((2 ^ B0 : ℕ) : ℝ) := by
      have h1 : Z < 2 ^ (B0 + 1) := Nat.lt_pow_succ_log_self (by decide) Z
      have h2 : (Z : ℝ) < 2 * ((2 ^ B0 : ℕ) : ℝ) := by exact_mod_cast (show Z < 2 * 2 ^ B0 by rw [← pow_succ']; exact h1)
      linarith
    have hsq_Z : (1 : ℝ) / Real.sqrt ((2 ^ B0 : ℕ) : ℝ) ≤ Real.sqrt 2 / Real.sqrt (Z : ℝ) := by
      have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
      have h1 : Real.sqrt ((Z : ℝ) / 2) ≤ Real.sqrt ((2 ^ B0 : ℕ) : ℝ) := Real.sqrt_le_sqrt h2B0_ge
      rw [Real.sqrt_div hZpos.le] at h1
      calc (1 : ℝ) / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)
          ≤ 1 / (Real.sqrt (Z : ℝ) / Real.sqrt 2) :=
            one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.mpr hZpos) (Real.sqrt_pos.mpr (by norm_num))) h1
        _ = Real.sqrt 2 / Real.sqrt (Z : ℝ) := by rw [one_div_div]
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    calc ∑ b ∈ Finset.Icc B0 B1, (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ)
        ≤ (1 / Real.sqrt ((2 ^ B0 : ℕ) : ℝ)) * 4 := hshift.trans (mul_le_mul_of_nonneg_left (hgeom _) (by positivity))
      _ ≤ (Real.sqrt 2 / Real.sqrt (Z : ℝ)) * 4 := mul_le_mul_of_nonneg_right hsq_Z (by norm_num)
      _ ≤ ((3 / 2) / Real.sqrt (Z : ℝ)) * 4 := by
          have : 0 ≤ Real.sqrt (Z : ℝ) := Real.sqrt_nonneg _
          gcongr
      _ = 6 / Real.sqrt (Z : ℝ) := by ring
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  calc ((I s ∩ I t).card : ℝ)
      ≤ ∑ b ∈ Finset.Icc B0 B1, (((2 ^ b : ℕ) : ℝ) + 40 * (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ))) :=
        hcard.trans (Finset.sum_le_sum hEb_bound)
    _ = (∑ b ∈ Finset.Icc B0 B1, ((2 ^ b : ℕ) : ℝ)) +
        (40 * (n : ℝ) / Real.log (n : ℝ)) * ∑ b ∈ Finset.Icc B0 B1, (1 : ℝ) / Real.sqrt ((2 ^ b : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ 2 * Real.sqrt (n : ℝ) + (40 * (n : ℝ) / Real.log (n : ℝ)) * (6 / Real.sqrt (Z : ℝ)) :=
        add_le_add hsum_2b (mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity))
    _ = 240 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 2 * Real.sqrt (n : ℝ) := by ring
    _ ≤ 400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ) := by
        have : 0 ≤ (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ)) := by positivity
        have : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        linarith

/-- Bonferroni inequality on a finite indexed family of Finsets:
`∑_{s ∈ S} |I s| ≤ |(S.biUnion I)| + ∑_{s ∈ S} ∑_{t ∈ S, s ≠ t} |I s ∩ I t|`. -/
private lemma bonferroni_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (I : α → Finset β) :
    ∑ s ∈ S, (I s).card ≤
      (S.biUnion I).card + ∑ s ∈ S, ∑ t ∈ S.filter (fun t => t ≠ s), (I s ∩ I t).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    have hU := Finset.card_union_add_card_inter (I a) (S.biUnion I)
    have hinter : (I a ∩ S.biUnion I).card ≤ ∑ t ∈ S, (I a ∩ I t).card := by
      have hsub : I a ∩ S.biUnion I ⊆ S.biUnion (fun t => I a ∩ I t) := by
        intro x hx; simp only [mem_inter, mem_biUnion] at hx ⊢
        rcases hx.2 with ⟨t, ht, hxt⟩; exact ⟨t, ht, hx.1, hxt⟩
      exact (card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_ins : ∑ s ∈ insert a S, ∑ t ∈ (insert a S).filter (fun t => t ≠ s), (I s ∩ I t).card ≥
        (∑ t ∈ S, (I a ∩ I t).card) + ∑ s ∈ S, ∑ t ∈ S.filter (fun t => t ≠ s), (I s ∩ I t).card := by
      rw [Finset.sum_insert ha]
      have ha_filt : (insert a S).filter (fun t => t ≠ a) = S := by
        ext t; simp only [mem_filter, mem_insert]; constructor
        · rintro ⟨rfl | ht, hne⟩; exact False.elim (hne rfl); exact ht
        · intro ht; exact ⟨Or.inr ht, fun h => ha (h ▸ ht)⟩
      rw [ha_filt]
      apply Nat.add_le_add_left
      refine Finset.sum_le_sum fun s hs => ?_
      refine Finset.sum_le_sum_of_subset ?_
      intro t ht; simp only [mem_filter, mem_insert] at ht ⊢; exact ⟨Or.inr ht.1, ht.2⟩
    omega

/-- Bound on `A_sp`: `|A_sp| ≤ ∑_j N_j(n) (π(j) - π(min j Z)) + 1600 * n / (log n)^2 + W^2 * (400 * n / (log n * √Z) + 40 * √n)`. -/
private lemma bound_A_sp {n W Z Y : ℕ}
    (hn : 16 ≤ n) (hW : 1 ≤ W) (hWZ : W ≤ Z) (hZY : Z ≤ Y)
    {A : Finset ℕ} (hA : admissible n A) :
    let A_sp := A.filter fun a =>
      let q := lpf a; let r := lpf (a / q); let u := (a / q) / r
      Y < q ∧ Z < r ∧ r < q ∧ 1 ≤ u ∧ u < W
    (A_sp.card : ℝ) ≤
      ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) : ℕ) : ℝ) +
      1600 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
      ((W : ℝ) ^ 2) * (400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ)) := by
  intro A_sp
  let I (u : ℕ) : Finset ℕ := (A_sp.filter fun a => (a / lpf a) / lpf (a / lpf a) = u).image (fun a => a / u)
  -- |A_sp| = ∑_{u ∈ Ico 1 W} |I u|
  have hAsp_eq : A_sp.card = ∑ u ∈ Finset.Ico 1 W, (I u).card := by
    have hpw : Set.PairwiseDisjoint (Finset.Ico 1 W : Set ℕ)
        (fun u => A_sp.filter fun a => (a / lpf a) / lpf (a / lpf a) = u) := by
      intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro a h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hbiU : A_sp = (Finset.Ico 1 W).biUnion (fun u => A_sp.filter fun a => (a / lpf a) / lpf (a / lpf a) = u) := by
      ext a; simp only [mem_biUnion, mem_Ico, mem_filter]
      exact ⟨fun ha => ⟨(a / lpf a) / lpf (a / lpf a), ⟨(mem_filter.mp ha).2.2.2.2.1, (mem_filter.mp ha).2.2.2.2.2⟩, ha, rfl⟩,
             fun ⟨_, _, ha, _⟩ => ha⟩
    conv_lhs => rw [hbiU]
    rw [Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
    symm
    refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq => ?_
    have hdiv : ∀ a ∈ A_sp.filter (fun a => (a / lpf a) / lpf (a / lpf a) = u), u * (a / u) = a := by
      intro a ha
      have ha_sp := (mem_filter.mp ha).1
      have hueq : (a / lpf a) / lpf (a / lpf a) = u := (mem_filter.mp ha).2
      obtain ⟨haA, hqY, hrZ, _, _, _⟩ := mem_filter.mp ha_sp
      have ha2 : 2 ≤ a := lpf_gt_one_imp_two_le (by omega)
      have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (by omega)
      have hudvd : u ∣ a := by
        refine ⟨lpf a * lpf (a / lpf a), ?_⟩
        rw [← hueq]
        calc a = (a / lpf a) * lpf a := (Nat.div_mul_cancel (lpf_dvd ha2)).symm
          _ = ((a / lpf a) / lpf (a / lpf a) * lpf (a / lpf a)) * lpf a := by rw [Nat.div_mul_cancel (lpf_dvd haq2)]
          _ = (a / lpf a) / lpf (a / lpf a) * (lpf a * lpf (a / lpf a)) := by ring
      exact Nat.mul_div_cancel' hudvd
    rw [← hdiv a₁ ha₁, ← hdiv a₂ ha₂, heq]
  -- Apply Bonferroni
  have hbonf := bonferroni_card (Finset.Ico 1 W) I
  -- Bound the union U = (Ico 1 W).biUnion I
  let U := (Finset.Ico 1 W).biUnion I
  have hU_bound : (U.card : ℝ) ≤
      ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) : ℕ) : ℝ) +
      1600 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    -- Split U into m with lpf m > √n vs lpf m ≤ √n
    let U_big := U.filter fun m => n < (lpf m) * (lpf m)
    let U_sm := U.filter fun m => ¬ (n < (lpf m) * (lpf m))
    have hUsplit : U.card = U_big.card + U_sm.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    -- Every m ∈ U is q * r ≤ n with q = lpf m > r = m / q > Z primes
    have hm_spec : ∀ m ∈ U, (lpf m).Prime ∧ (m / lpf m).Prime ∧ Z < m / lpf m ∧ m / lpf m < lpf m ∧
        lpf m * (m / lpf m) = m ∧ m ≤ n := by
      intro m hm
      rcases mem_biUnion.mp hm with ⟨u, hu, hmu⟩
      rcases mem_image.mp hmu with ⟨a, ha, rfl⟩
      have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
      have ha_sp := (mem_filter.mp ha).1
      have hueq : (a / lpf a) / lpf (a / lpf a) = u := (mem_filter.mp ha).2
      obtain ⟨haA, hqY, hrZ, hrq, _, _⟩ := mem_filter.mp ha_sp
      have ha2 : 2 ≤ a := lpf_gt_one_imp_two_le (by omega)
      have hq_pr : (lpf a).Prime := lpf_prime ha2
      have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (by omega)
      have hr_pr : (lpf (a / lpf a)).Prime := lpf_prime haq2
      have ha_eq : u * (lpf a * lpf (a / lpf a)) = a := by
        rw [← hueq]
        calc (a / lpf a) / lpf (a / lpf a) * (lpf a * lpf (a / lpf a))
            = ((a / lpf a) / lpf (a / lpf a) * lpf (a / lpf a)) * lpf a := by ring
          _ = (a / lpf a) * lpf a := by rw [Nat.div_mul_cancel (lpf_dvd haq2)]
          _ = a := Nat.div_mul_cancel (lpf_dvd ha2)
      have hm_eq : a / u = lpf a * lpf (a / lpf a) := by
        calc a / u = (u * (lpf a * lpf (a / lpf a))) / u := by rw [ha_eq]
          _ = lpf a * lpf (a / lpf a) := Nat.mul_div_cancel_left _ (show 0 < u by omega)
      have hlpf_m : lpf (a / u) = lpf a := by
        have hpf : (lpf a * lpf (a / lpf a)).primeFactors = {lpf a, lpf (a / lpf a)} := by
          ext p; simp only [Nat.mem_primeFactors, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hp, hdvd, _⟩
            rcases hp.dvd_mul.mp hdvd with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp h)
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr_pr).mp h)
          · rintro (rfl | rfl)
            · exact ⟨hq_pr, dvd_mul_right _ _, Nat.mul_ne_zero hq_pr.ne_zero hr_pr.ne_zero⟩
            · exact ⟨hr_pr, dvd_mul_left _ _, Nat.mul_ne_zero hq_pr.ne_zero hr_pr.ne_zero⟩
        have hne : (lpf a * lpf (a / lpf a)).primeFactors.Nonempty := ⟨lpf a, by rw [hpf]; simp⟩
        conv_lhs => rw [hm_eq, lpf, dif_pos hne]
        apply le_antisymm
        · rw [Finset.max'_le_iff]; intro p hp; rw [hpf] at hp; simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> omega
        · exact Finset.le_max' _ _ (by rw [hpf]; simp)
      have hdiv_m : (a / u) / lpf (a / u) = lpf (a / lpf a) := by
        rw [hlpf_m, hm_eq, Nat.mul_div_cancel_left _ hq_pr.pos]
      exact ⟨hlpf_m ▸ hq_pr, hdiv_m ▸ hr_pr, hdiv_m ▸ hrZ, by rw [hdiv_m, hlpf_m]; exact hrq,
        by rw [hdiv_m, hlpf_m, hm_eq], (Nat.div_le_self a u).trans (mem_Icc.mp (hA.1 haA)).2⟩
    -- Bound U_big by ∑_j N_j(n) * (π(j) - π(min j Z))
    have hUbig_le : U_big.card ≤ ∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) := by
      -- Map m ∈ U_big injectively to (lpf m, m / lpf m)
      have hpi_Ioc : ∀ j : ℕ, ((Finset.Ioc Z j).filter Nat.Prime).card =
          Nat.primeCounting j - Nat.primeCounting (min j Z) := by
        intro j
        apply Nat.eq_sub_of_add_eq
        rw [primeCounting_eq_card_primesIcc, primeCounting_eq_card_primesIcc]
        have hdisj : Disjoint ((Finset.Ioc Z j).filter Nat.Prime) (primesIcc (min j Z)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [primesIcc, mem_filter, mem_Ioc, mem_Icc] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        apply congrArg Finset.card; ext p
        simp only [primesIcc, mem_union, mem_filter, mem_Ioc, mem_Icc]
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
          · exact ⟨⟨h1, h2.trans (min_le_left _ _)⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : p ≤ Z
          · exact Or.inr ⟨⟨h1, le_min h2 hle⟩, hp⟩
          · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
      let T : Finset (ℕ × ℕ) := (Finset.Icc 1 n).biUnion fun j =>
        ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) ×ˢ ((Finset.Ioc Z j).filter Nat.Prime)
      have hT_card : T.card = ∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) := by
        have hpw : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun j =>
            ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) ×ˢ ((Finset.Ioc Z j).filter Nat.Prime)) := by
          intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro p h1 h2
          have h1' := (mem_filter.mp (mem_product.mp h1).1).2.2.2
          have h2' := (mem_filter.mp (mem_product.mp h2).1).2.2.2
          exact hne (h1'.symm.trans h2')
        rw [Finset.card_biUnion hpw]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_product, hpi_Ioc, N_j]
      rw [← hT_card]
      refine Finset.card_le_card_of_injOn (fun m => (lpf m, m / lpf m)) ?_ ?_
      · intro m hm
        have hmU := (mem_filter.mp hm).1
        have hqq := (mem_filter.mp hm).2
        obtain ⟨hq, hr, hrZ, hrq, hmul, hmn⟩ := hm_spec m hmU
        have hqn : lpf m ≤ n := by have : 1 ≤ m / lpf m := hr.one_lt.le; nlinarith
        have hdiv_pos : 1 ≤ n / lpf m := Nat.div_pos hqn hq.pos
        have hr_le : m / lpf m ≤ n / lpf m := (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
        exact mem_biUnion.mpr ⟨n / lpf m, mem_Icc.mpr ⟨hdiv_pos, Nat.div_le_self n _⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le, hqn⟩, hq, hqq, rfl⟩,
            mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrZ, hr_le⟩, hr⟩⟩⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (hm_spec m₁ (mem_filter.mp hm₁).1).2.2.2.2.1
        have h2 := (hm_spec m₂ (mem_filter.mp hm₂).1).2.2.2.2.1
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨hq, hr⟩
        rw [← h1, ← h2, hr, hq]
    -- Bound U_sm by π(√n)^2 ≤ 1600 * n / (log n)^2
    have hUsm_le : (U_sm.card : ℝ) ≤ 1600 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have hsub : U_sm.card ≤ (primesIcc (Nat.sqrt n) ×ˢ primesIcc (Nat.sqrt n)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (lpf m, m / lpf m)) ?_ ?_
        · intro m hm
          have hmU := (mem_filter.mp hm).1
          have hqq : lpf m * lpf m ≤ n := by have := (mem_filter.mp hm).2; omega
          obtain ⟨hq, hr, _, hrq, _, _⟩ := hm_spec m hmU
          have hqsq : lpf m ≤ Nat.sqrt n := Nat.le_sqrt.mpr hqq
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le, hqsq⟩, hq⟩,
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.one_lt.le, hrq.le.trans hqsq⟩, hr⟩⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (hm_spec m₁ (mem_filter.mp hm₁).1).2.2.2.2.1
          have h2 := (hm_spec m₂ (mem_filter.mp hm₂).1).2.2.2.2.1
          dsimp only at heq
          rcases Prod.mk.inj heq with ⟨hq, hr⟩; rw [← h1, ← h2, hr, hq]
      rw [Finset.card_product, ← primeCounting_eq_card_primesIcc] at hsub
      set N := Nat.sqrt n
      have hN4 : 4 ≤ N := Nat.le_sqrt.mpr (by omega)
      have hcheb := cheb_pi_upper N (by omega)
      have hN_le : (N : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
      have hlN_ge : Real.log (n : ℝ) / 4 ≤ Real.log (N : ℝ) := by
        have hN_ge : Real.sqrt (n : ℝ) / 2 ≤ (N : ℝ) := by
          have h1 : Real.sqrt (n : ℝ) < (N : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity)]
            exact_mod_cast (show n < (N + 1) ^ 2 by rw [sq]; exact Nat.lt_succ_sqrt n)
          have h2 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) :=
            (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
          linarith
        have h1 : Real.log (n : ℝ) / 2 - Real.log 2 ≤ Real.log (N : ℝ) := by
          calc Real.log (n : ℝ) / 2 - Real.log 2 = Real.log (Real.sqrt (n : ℝ) / 2) := by
                rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity)]
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge
        have h2 : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
          have : (2 : ℝ) ^ 4 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
          calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; ring
            _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) this
        linarith
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hpiN : (Nat.primeCounting N : ℝ) ≤ 40 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
        calc (Nat.primeCounting N : ℝ) ≤ 10 * ((N : ℝ) / Real.log (N : ℝ)) := hcheb
          _ ≤ 10 * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ) / 4)) := by
              gcongr
          _ = 40 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by ring
      have hsubR : (U_sm.card : ℝ) ≤ (Nat.primeCounting N : ℝ) * (Nat.primeCounting N : ℝ) := by exact_mod_cast hsub
      calc (U_sm.card : ℝ) ≤ (Nat.primeCounting N : ℝ) ^ 2 := by rw [sq]; exact hsubR
        _ ≤ (40 * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hpiN 2
        _ = 1600 * (Real.sqrt (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
        _ = 1600 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have hUsplitR : (U.card : ℝ) = (U_big.card : ℝ) + (U_sm.card : ℝ) := by exact_mod_cast hUsplit
    have hUbigR : (U_big.card : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) : ℕ) : ℝ) := by
      exact_mod_cast hUbig_le
    linarith
  -- Bound the overlap double sum
  have hov_sum : ((∑ s ∈ Finset.Ico 1 W, ∑ t ∈ (Finset.Ico 1 W).filter (fun t => t ≠ s), (I s ∩ I t).card : ℕ) : ℝ) ≤
      ((W : ℝ) ^ 2) * (400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ)) := by
    push_cast
    set M := 400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ)
    have hM0 : 0 ≤ M := by
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    calc ∑ s ∈ Finset.Ico 1 W, ∑ t ∈ (Finset.Ico 1 W).filter (fun t => t ≠ s), ((I s ∩ I t).card : ℝ)
        ≤ ∑ s ∈ Finset.Ico 1 W, ∑ _t ∈ (Finset.Ico 1 W).filter (fun t => t ≠ s), M := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
          have hs' := mem_Ico.mp hs
          have ht' := mem_Ico.mp (mem_filter.mp ht).1
          exact overlap_bound hn hW hWZ hZY hA hs'.1 ht'.1 hs'.2 ht'.2 (mem_filter.mp ht).2.symm
      _ ≤ ∑ _s ∈ Finset.Ico 1 W, ((W : ℝ) * M) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have hle : ((Finset.Ico 1 W).filter (fun t => t ≠ s)).card ≤ W :=
            (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          exact_mod_cast hle
      _ ≤ (W : ℝ) * ((W : ℝ) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (Finset.Ico 1 W).card ≤ W := by rw [Nat.card_Ico]; omega
          exact_mod_cast hle
      _ = (W : ℝ) ^ 2 * M := by ring
  have hbonfR : (A_sp.card : ℝ) ≤ (U.card : ℝ) +
      ((∑ s ∈ Finset.Ico 1 W, ∑ t ∈ (Finset.Ico 1 W).filter (fun t => t ≠ s), (I s ∩ I t).card : ℕ) : ℝ) := by
    rw [hAsp_eq]; exact_mod_cast hbonf
  linarith

/-! ### Part 6: Smooth Form `(S)`, Internal Collision Cleaning, and Lift to `U_j` -/

/-- Generic prime-lift compatibility lemma: appending all primes in `(Z, j]` to any
compatible family `Sj` of `Z`-smooth subsets of `Icc 1 j` preserves `compatible`. -/
private lemma lift_U_compatible {Z : ℕ} (Sj : ℕ → Finset ℕ)
    (hSj_sub : ∀ j, Sj j ⊆ Finset.Icc 1 j)
    (hSj_smooth : ∀ j t, t ∈ Sj j → isSmooth Z t)
    (hSj_compat : ∀ i j m, ((Sj i ×ˢ Sj j).filter fun p => p.1 * p.2 = m).card ≤ 2) :
    compatible (fun j => Sj j ∪ (Finset.Ioc Z j).filter Nat.Prime) := by
  let U (j : ℕ) : Finset ℕ := Sj j ∪ (Finset.Ioc Z j).filter Nat.Prime
  constructor
  · intro j u hu
    rcases mem_union.mp hu with h | h
    · exact hSj_sub j h
    · have h' := mem_filter.mp h
      exact mem_Icc.mpr ⟨h'.2.one_lt.le, (mem_Ioc.mp h'.1).2⟩
  · intro i j m
    let P := (U i ×ˢ U j).filter fun p => p.1 * p.2 = m
    let P0 := P.filter fun p => p.1 ∈ Sj i ∧ p.2 ∈ Sj j
    let P2 := P.filter fun p => p.1 ∉ Sj i ∧ p.2 ∉ Sj j
    have hP0_sm : ∀ p ∈ P0, isSmooth Z m := by
      intro p hp
      have hm := (mem_filter.mp (mem_filter.mp hp).1).2
      have h1 := hSj_smooth i p.1 (mem_filter.mp hp).2.1
      have h2 := hSj_smooth j p.2 (mem_filter.mp hp).2.2
      intro r hr; rw [← hm] at hr
      have hne_prod : p.1 * p.2 ≠ 0 := (Nat.mem_primeFactors.mp hr).2.2
      rcases (Nat.prime_of_mem_primeFactors hr).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h | h
      · exact h1 r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, h, left_ne_zero_of_mul hne_prod⟩)
      · exact h2 r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, h, right_ne_zero_of_mul hne_prod⟩)
    have hnotS_prime : ∀ {k u : ℕ}, u ∈ U k → u ∉ Sj k → u.Prime ∧ Z < u := by
      intro k u hu hns
      rcases mem_union.mp hu with h | h
      · exact False.elim (hns h)
      · have h' := mem_filter.mp h; exact ⟨h'.2, (mem_Ioc.mp h'.1).1⟩
    have hU_pos : ∀ {k u : ℕ}, u ∈ U k → 1 ≤ u := fun hu => by
      rcases mem_union.mp hu with h | h
      · exact (mem_Icc.mp (hSj_sub _ h)).1
      · exact (mem_filter.mp h).2.one_lt.le
    by_cases h0 : P0.Nonempty
    · obtain ⟨p₀, hp₀⟩ := h0
      have hm_sm : isSmooth Z m := hP0_sm p₀ hp₀
      have hPP0 : P = P0 := by
        ext p; simp only [P0, mem_filter]
        refine ⟨fun hp => ⟨hp, ?_, ?_⟩, fun h => h.1⟩
        · by_contra hns
          obtain ⟨hpr, hgt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp hp).1).1 hns
          have hp2_pos := hU_pos (mem_product.mp (mem_filter.mp hp).1).2
          have hm0 : m ≠ 0 := by
            rw [← (mem_filter.mp hp).2]; exact Nat.mul_ne_zero hpr.ne_zero (by omega)
          have := hm_sm p.1 (Nat.mem_primeFactors.mpr ⟨hpr, ⟨p.2, (mem_filter.mp hp).2.symm⟩, hm0⟩); omega
        · by_contra hns
          obtain ⟨hpr, hgt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp hp).1).2 hns
          have hp1_pos := hU_pos (mem_product.mp (mem_filter.mp hp).1).1
          have hm0 : m ≠ 0 := by
            rw [← (mem_filter.mp hp).2]; exact Nat.mul_ne_zero (by omega) hpr.ne_zero
          have := hm_sm p.2 (Nat.mem_primeFactors.mpr ⟨hpr, ⟨p.1, by linarith [(mem_filter.mp hp).2]⟩, hm0⟩); omega
      change P.card ≤ 2
      rw [hPP0]
      have hP0_sub : P0 ⊆ (Sj i ×ˢ Sj j).filter (fun p => p.1 * p.2 = m) := fun p hp =>
        mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2⟩
      exact (card_le_card hP0_sub).trans (hSj_compat i j m)
    · by_cases h2 : P2.Nonempty
      · obtain ⟨⟨p₁, p₂⟩, hp₂⟩ := h2
        obtain ⟨hp1_pr, hp1_gt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).1 (mem_filter.mp hp₂).2.1
        obtain ⟨hp2_pr, hp2_gt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2 (mem_filter.mp hp₂).2.2
        have hm_eq : p₁ * p₂ = m := (mem_filter.mp (mem_filter.mp hp₂).1).2
        have hP_sub : P ⊆ {(p₁, p₂), (p₂, p₁)} := by
          intro ⟨u, v⟩ hp
          have huv : u * v = p₁ * p₂ := (mem_filter.mp hp).2.trans hm_eq.symm
          have hu_gt1 : 1 < u := by
            by_contra hle; push Not at hle
            have hu1 : u = 1 := by have := hU_pos (mem_product.mp (mem_filter.mp hp).1).1; omega
            rw [hu1, one_mul] at huv
            rcases mem_union.mp (mem_product.mp (mem_filter.mp hp).1).2 with hs | hp'
            · have hsm := hSj_smooth j v hs
              have := hsm p₁ (Nat.mem_primeFactors.mpr ⟨hp1_pr, ⟨p₂, huv⟩, by rw [huv]; exact Nat.mul_ne_zero hp1_pr.ne_zero hp2_pr.ne_zero⟩); omega
            · have hvpr := (mem_filter.mp hp').2; rw [huv] at hvpr
              rcases hvpr.eq_one_or_self_of_dvd p₁ (dvd_mul_right p₁ p₂) with h | h
              · exact hp1_pr.ne_one h
              · exact hp2_pr.ne_one (Nat.eq_of_mul_eq_mul_left hp1_pr.pos (by linarith : p₁ * p₂ = p₁ * 1))
          have hv_gt1 : 1 < v := by
            by_contra hle; push Not at hle
            have hv1 : v = 1 := by have := hU_pos (mem_product.mp (mem_filter.mp hp).1).2; omega
            rw [hv1, mul_one] at huv
            rcases mem_union.mp (mem_product.mp (mem_filter.mp hp).1).1 with hs | hp'
            · have hsm := hSj_smooth i u hs
              have := hsm p₁ (Nat.mem_primeFactors.mpr ⟨hp1_pr, ⟨p₂, huv⟩, by rw [huv]; exact Nat.mul_ne_zero hp1_pr.ne_zero hp2_pr.ne_zero⟩); omega
            · have hupr := (mem_filter.mp hp').2; rw [huv] at hupr
              rcases hupr.eq_one_or_self_of_dvd p₁ (dvd_mul_right p₁ p₂) with h | h
              · exact hp1_pr.ne_one h
              · exact hp2_pr.ne_one (Nat.eq_of_mul_eq_mul_left hp1_pr.pos (by linarith : p₁ * p₂ = p₁ * 1))
          rcases hp1_pr.dvd_mul.mp ⟨p₂, huv⟩ with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have hkv : k * v = p₂ := Nat.eq_of_mul_eq_mul_left hp1_pr.pos (by linarith)
            rcases hp2_pr.eq_one_or_self_of_dvd k ⟨v, hkv.symm⟩ with rfl | rfl
            · simp only [mul_one, one_mul] at hkv ⊢; simp [hkv]
            · have : v = 1 := by nlinarith [hp2_pr.pos]
              omega
          · have hku : u * k = p₂ := Nat.eq_of_mul_eq_mul_left hp1_pr.pos (by linarith)
            rcases hp2_pr.eq_one_or_self_of_dvd k ⟨u, by linarith⟩ with rfl | rfl
            · simp only [mul_one] at hku ⊢; simp [hku]
            · have : u = 1 := by nlinarith [hp2_pr.pos]
              omega
        exact (card_le_card hP_sub).trans (card_insert_le _ _ |>.trans (by simp))
      · have hP_sub : P ⊆ {(lpf m, m / lpf m), (m / lpf m, lpf m)} := by
          intro ⟨u, v⟩ hp
          have huv : u * v = m := (mem_filter.mp hp).2
          have hnot0 : ¬ (u ∈ Sj i ∧ v ∈ Sj j) := fun h => h0 ⟨(u, v), mem_filter.mpr ⟨hp, h⟩⟩
          have hnot2 : ¬ (u ∉ Sj i ∧ v ∉ Sj j) := fun h => h2 ⟨(u, v), mem_filter.mpr ⟨hp, h⟩⟩
          by_cases huS : u ∈ Sj i
          · have hvNS : v ∉ Sj j := fun h => hnot0 ⟨huS, h⟩
            obtain ⟨hv_pr, hv_gt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp hp).1).2 hvNS
            have hu_sm := hSj_smooth i u huS
            have hu_pos : 1 ≤ u := (mem_Icc.mp (hSj_sub i huS)).1
            have hlpf : lpf m = v := by
              have hm_ne : m ≠ 0 := by rw [← huv]; exact Nat.mul_ne_zero (by omega) hv_pr.ne_zero
              have hne : m.primeFactors.Nonempty := ⟨v, Nat.mem_primeFactors.mpr ⟨hv_pr, ⟨u, by linarith⟩, hm_ne⟩⟩
              simp only [lpf, dif_pos hne]
              apply le_antisymm
              · rw [Finset.max'_le_iff]; intro r hr; rw [← huv] at hr
                rcases (Nat.prime_of_mem_primeFactors hr).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h | h
                · exact (hu_sm r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, h, by omega⟩)).trans hv_gt.le
                · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hv_pr).mp h)
              · exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hv_pr, ⟨u, by linarith⟩, hm_ne⟩)
            have hdiv : m / lpf m = u := by rw [hlpf, ← huv, Nat.mul_div_cancel _ hv_pr.pos]
            simp only [mem_insert, mem_singleton]
            exact Or.inr (Prod.ext hdiv.symm hlpf.symm)
          · have hvS : v ∈ Sj j := by tauto
            obtain ⟨hu_pr, hu_gt⟩ := hnotS_prime (mem_product.mp (mem_filter.mp hp).1).1 huS
            have hv_sm := hSj_smooth j v hvS
            have hv_pos : 1 ≤ v := (mem_Icc.mp (hSj_sub j hvS)).1
            have hlpf : lpf m = u := by
              have hm_ne : m ≠ 0 := by rw [← huv]; exact Nat.mul_ne_zero hu_pr.ne_zero (by omega)
              have hne : m.primeFactors.Nonempty := ⟨u, Nat.mem_primeFactors.mpr ⟨hu_pr, ⟨v, by linarith⟩, hm_ne⟩⟩
              simp only [lpf, dif_pos hne]
              apply le_antisymm
              · rw [Finset.max'_le_iff]; intro r hr; rw [← huv] at hr
                rcases (Nat.prime_of_mem_primeFactors hr).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h | h
                · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hu_pr).mp h)
                · exact (hv_sm r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, h, by omega⟩)).trans hu_gt.le
              · exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hu_pr, ⟨v, by linarith⟩, hm_ne⟩)
            have hdiv : m / lpf m = v := by rw [hlpf, ← huv, Nat.mul_div_cancel_left _ hu_pr.pos]
            simp only [mem_insert, mem_singleton]
            exact Or.inl (Prod.ext hlpf.symm hdiv.symm)
        exact (card_le_card hP_sub).trans (card_insert_le _ _ |>.trans (by simp))

private lemma bound_A_sm_and_lift {n Z R : ℕ}
    (_hZ : 1 ≤ Z) (_hR : 1 ≤ R) (hRsq : R * R < n)
    {A : Finset ℕ} (hA : admissible n A) :
    let A_sm := A.filter fun a => n < (lpf a) * (lpf a) ∧ a / lpf a < R ∧ isSmooth Z (a / lpf a)
    A_sm.card + ∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) ≤
      G n + R ^ 4 := by
  intro A_sm
  let Qn : Finset ℕ := (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q
  let T (q : ℕ) : Finset ℕ := (Finset.Icc 1 (min (n / q) R)).filter fun t => q * t ∈ A_sm
  -- Every a ∈ A_sm has q = lpf a ∈ Qn and t = a / q ∈ T q
  have hAsm_card : A_sm.card = ∑ q ∈ Qn, (T q).card := by
    have hpw : Set.PairwiseDisjoint (Qn : Set ℕ) (fun q => (T q).image (fun t => q * t)) := by
      intro q₁ hq₁ q₂ hq₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro a h1 h2
      rcases mem_image.mp h1 with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp h2 with ⟨t₂, ht₂, heq⟩
      have hq₁' := mem_filter.mp hq₁; have hq₂' := mem_filter.mp hq₂
      have ht₁' := mem_Icc.mp (mem_filter.mp ht₁).1
      have ht₂' := mem_Icc.mp (mem_filter.mp ht₂).1
      exact hne (unique_large_prime_factor hq₁'.2.1 hq₂'.2.1 hq₁'.2.2 hq₂'.2.2 ht₁'.1
        (ht₁'.2.trans (min_le_left _ _)) (ht₂'.2.trans (min_le_left _ _)) heq.symm).1
    have hbiU : A_sm = Qn.biUnion (fun q => (T q).image (fun t => q * t)) := by
      ext a; simp only [mem_biUnion, mem_image, mem_filter, T, Qn, mem_Icc]
      constructor
      · intro ha
        obtain ⟨haA, hqq, htR, htsm⟩ := mem_filter.mp ha
        have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 haA)).1
        have han : a ≤ n := (mem_Icc.mp (hA.1 haA)).2
        have ha2 : 2 ≤ a := by
          by_contra hlt; push Not at hlt; have : a = 1 := by omega
          rw [this] at hqq; simp [lpf] at hqq; nlinarith
        have hq : (lpf a).Prime := lpf_prime ha2
        have hqdvd : lpf a ∣ a := lpf_dvd ha2
        have hqn : lpf a ≤ n := (Nat.le_of_dvd (by omega) hqdvd).trans han
        have ht1 : 1 ≤ a / lpf a := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq.pos
        have htmul : lpf a * (a / lpf a) = a := Nat.mul_div_cancel' hqdvd
        have htle : a / lpf a ≤ n / lpf a := (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
        exact ⟨lpf a, ⟨⟨hq.one_lt.le, hqn⟩, hq, hqq⟩, a / lpf a, ⟨⟨ht1, le_min htle htR.le⟩, htmul.symm ▸ ha⟩, htmul⟩
      · rintro ⟨_, _, _, ⟨_, h⟩, rfl⟩; exact h
    conv_lhs => rw [hbiU]
    rw [Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact Finset.card_image_of_injective _ (fun t₁ t₂ h => Nat.eq_of_mul_eq_mul_left (mem_filter.mp hq).2.1.pos h)
  -- Cross-compatibility: for q ≠ Q in Qn, r_{T q, T Q}(m) ≤ 2
  have hcross : ∀ q ∈ Qn, ∀ Q ∈ Qn, q ≠ Q → ∀ m, ((T q ×ˢ T Q).filter fun p => p.1 * p.2 = m).card ≤ 2 := by
    intro q hq Q hQ hne m
    have hq' := mem_filter.mp hq; have hQ' := mem_filter.mp hQ
    -- Inject (T q ×ˢ T Q).filter (p.1 * p.2 = m) into factorPairs A (q * Q * m)
    let mkP (a b : ℕ) : ℕ × ℕ := if a < b then (a, b) else (b, a)
    have hle : ((T q ×ˢ T Q).filter fun p => p.1 * p.2 = m).card ≤ (factorPairs A (q * Q * m)).card := by
      refine Finset.card_le_card_of_injOn (fun p => mkP (q * p.1) (Q * p.2)) ?_ ?_
      · rintro ⟨u, v⟩ hp
        have hp' := mem_filter.mp hp
        have hu := (mem_product.mp hp'.1).1; have hv := (mem_product.mp hp'.1).2
        have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
        have hu2 := (mem_Icc.mp (mem_filter.mp hu).1).2.trans (min_le_left _ _)
        have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
        have hv2 := (mem_Icc.mp (mem_filter.mp hv).1).2.trans (min_le_left _ _)
        have hquA : q * u ∈ A := (mem_filter.mp (mem_filter.mp hu).2).1
        have hQvA : Q * v ∈ A := (mem_filter.mp (mem_filter.mp hv).2).1
        have hne_uv : q * u ≠ Q * v := fun h =>
          hne (unique_large_prime_factor hq'.2.1 hQ'.2.1 hq'.2.2 hQ'.2.2 hu1 hu2 hv2 h).1
        have hprod : (q * u) * (Q * v) = q * Q * m := by rw [← hp'.2]; ring
        dsimp [mkP]
        split_ifs with hlt
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hquA, hQvA⟩, hlt, hprod⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hQvA, hquA⟩, by omega, by linarith⟩
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
        simp only [Finset.mem_coe] at hp₁ hp₂
        have hu₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).1).1)
        have hv₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).2).1)
        have hu₂ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).1).1)
        have hv₂ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).2).1)
        dsimp [mkP] at heq
        split_ifs at heq with h1 h2 h2
        · rcases Prod.mk.inj heq with ⟨ha, hb⟩
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq'.2.1.pos ha) (Nat.eq_of_mul_eq_mul_left hQ'.2.1.pos hb)
        · rcases Prod.mk.inj heq with ⟨ha, _⟩
          exact False.elim (hne (unique_large_prime_factor hq'.2.1 hQ'.2.1 hq'.2.2 hQ'.2.2 hu₁.1
            (hu₁.2.trans (min_le_left _ _)) (hv₂.2.trans (min_le_left _ _)) ha).1)
        · rcases Prod.mk.inj heq with ⟨ha, _⟩
          exact False.elim (hne (unique_large_prime_factor hq'.2.1 hQ'.2.1 hq'.2.2 hQ'.2.2 hu₂.1
            (hu₂.2.trans (min_le_left _ _)) (hv₁.2.trans (min_le_left _ _)) ha.symm).1)
        · rcases Prod.mk.inj heq with ⟨hb, ha⟩
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq'.2.1.pos ha) (Nat.eq_of_mul_eq_mul_left hQ'.2.1.pos hb)
    have hlt3 := hA.2 (q * Q * m)
    omega
  -- Internal collisions: a 4-tuple (a, b, c, d) ∈ (Icc 1 R)^4 with a ≤ b, c ≤ d, (a, b) ≠ (c, d), a * b = c * d
  -- Each collision occurs in at most ONE fiber T q!
  let Col := ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R)).filter fun x =>
    x.1.1 ≤ x.1.2 ∧ x.2.1 ≤ x.2.2 ∧ x.1 ≠ x.2 ∧ x.1.1 * x.1.2 = x.2.1 * x.2.2
  have hcol_unique : ∀ x ∈ Col, ∀ q₁ ∈ Qn, ∀ q₂ ∈ Qn,
      x.1.1 ∈ T q₁ → x.1.2 ∈ T q₁ → x.2.1 ∈ T q₁ → x.2.2 ∈ T q₁ →
      x.1.1 ∈ T q₂ → x.1.2 ∈ T q₂ → x.2.1 ∈ T q₂ → x.2.2 ∈ T q₂ → q₁ = q₂ := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx q₁ hq₁ q₂ hq₂ ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
    by_contra hne
    obtain ⟨_, hab, hcd, hneq, hprod⟩ := mem_filter.mp hx
    dsimp only at hab hcd hneq hprod
    -- In T q₁ × T q₂, we have (a, b), (b, a), (c, d), (d, c) all with product a * b!
    -- Since a ≤ b, c ≤ d, (a, b) ≠ (c, d), the set {(a, b), (b, a), (c, d), (d, c)} has ≥ 3 elements!
    let P := ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℕ × ℕ))
    have hP_sub : P ⊆ (T q₁ ×ˢ T q₂).filter (fun p => p.1 * p.2 = a * b) := by
      intro p hp; simp only [P, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha1, hb2⟩, rfl⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb1, ha2⟩, by ring⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hc1, hd2⟩, hprod.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hc2⟩, by linarith⟩
    have hP_ge3 : 3 ≤ P.card := by
      by_cases hab_eq : a = b
      · -- a = b ⇒ c < d (else c = d ⇒ a^2 = c^2 ⇒ a = c ⇒ (a,b) = (c,d))
        subst hab_eq
        have hcltd : c < d := by
          by_contra h; push Not at h; have : c = d := by omega
          subst this; have : a = c := by nlinarith
          exact hneq (by simp [this])
        have h1 : (a, a) ≠ (c, d) := fun h => hcltd.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
        have h2 : (a, a) ≠ (d, c) := fun h => hcltd.ne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
        have h3 : (c, d) ≠ (d, c) := fun h => hcltd.ne (Prod.mk.inj h).1
        have hsub3 : ({(a, a), (c, d), (d, c)} : Finset (ℕ × ℕ)) ⊆ P := by
          intro p hp; simp only [P, mem_insert, mem_singleton] at hp ⊢; tauto
        have hc3 : ({(a, a), (c, d), (d, c)} : Finset (ℕ × ℕ)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [h1, h2, h3]
        exact hc3 ▸ card_le_card hsub3
      · -- a < b: then (a, b) ≠ (b, a), and (c, d) ∉ {(a, b), (b, a)}!
        have h1 : (a, b) ≠ (b, a) := fun h => hab_eq (Prod.mk.inj h).1
        have h2 : (a, b) ≠ (c, d) := hneq
        have h3 : (b, a) ≠ (c, d) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
        have hsub3 : ({(a, b), (b, a), (c, d)} : Finset (ℕ × ℕ)) ⊆ P := by
          intro p hp; simp only [P, mem_insert, mem_singleton] at hp ⊢; tauto
        have hc3 : ({(a, b), (b, a), (c, d)} : Finset (ℕ × ℕ)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [h1, h2, h3]
        exact hc3 ▸ card_le_card hsub3
    have hle2 := hcross q₁ hq₁ q₂ hq₂ hne (a * b)
    have hle := card_le_card hP_sub
    omega
  -- Clean each T q by deleting `del q = {a ∈ T q | ∃ x ∈ Col, x.1.1 = a ∧ x occurs in T q}`
  let del (q : ℕ) : Finset ℕ :=
    (T q).filter fun a => ∃ x ∈ Col, x.1.1 = a ∧ x.1.1 ∈ T q ∧ x.1.2 ∈ T q ∧ x.2.1 ∈ T q ∧ x.2.2 ∈ T q
  let S (q : ℕ) : Finset ℕ := (T q).filter fun a => a ∉ del q
  have hdel_sum : ∑ q ∈ Qn, (del q).card ≤ R ^ 4 := by
    -- Inject Σ_{q ∈ Qn} del q into Col via choosing a witnessing collision x ∈ Col!
    let pairs := Qn.biUnion fun q => (del q).image (fun a => (q, a))
    have hpairs_card : pairs.card = ∑ q ∈ Qn, (del q).card := by
      have hpw : Set.PairwiseDisjoint (Qn : Set ℕ) (fun q => (del q).image (fun a => (q, a))) := by
        intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      rw [Finset.card_biUnion hpw]
      refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    rw [← hpairs_card]
    have hcol_card : Col.card ≤ R ^ 4 := by
      have hle := card_filter_le ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R))
        (fun x => x.1.1 ≤ x.1.2 ∧ x.2.1 ≤ x.2.2 ∧ x.1 ≠ x.2 ∧ x.1.1 * x.1.2 = x.2.1 * x.2.2)
      simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hle
      rw [show R * R * (R * R) = R ^ 4 by ring] at hle
      exact hle
    refine (Finset.card_le_card_of_injOn (fun qa =>
      if h : ∃ x ∈ Col, x.1.1 = qa.2 ∧ x.1.1 ∈ T qa.1 ∧ x.1.2 ∈ T qa.1 ∧ x.2.1 ∈ T qa.1 ∧ x.2.2 ∈ T qa.1 then
        h.choose else ((0, 0), (0, 0))) ?_ ?_).trans hcol_card
    · rintro ⟨q, a⟩ hqa
      rcases mem_biUnion.mp hqa with ⟨q', _, hq'⟩
      rcases mem_image.mp hq' with ⟨a', ha', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hex := (mem_filter.mp ha').2
      simp only [dif_pos hex]
      exact hex.choose_spec.1
    · rintro ⟨q₁, a₁⟩ h₁ ⟨q₂, a₂⟩ h₂ heq
      simp only [Finset.mem_coe] at h₁ h₂
      rcases mem_biUnion.mp h₁ with ⟨q₁', hq₁', h₁'⟩
      rcases mem_image.mp h₁' with ⟨a₁', ha₁', heq₁⟩
      rcases Prod.mk.inj heq₁ with ⟨hq1e, ha1e⟩
      subst hq1e; subst ha1e
      rcases mem_biUnion.mp h₂ with ⟨q₂', hq₂', h₂'⟩
      rcases mem_image.mp h₂' with ⟨a₂', ha₂', heq₂⟩
      rcases Prod.mk.inj heq₂ with ⟨hq2e, ha2e⟩
      subst hq2e; subst ha2e
      have hex₁ := (mem_filter.mp ha₁').2
      have hex₂ := (mem_filter.mp ha₂').2
      simp only [dif_pos hex₁, dif_pos hex₂] at heq
      set x := hex₁.choose
      obtain ⟨hxCol, hxa1, hx11, hx12, hx21, hx22⟩ := hex₁.choose_spec
      obtain ⟨_, hxa2, hy11, hy12, hy21, hy22⟩ := hex₂.choose_spec
      rw [← heq] at hxa2 hy11 hy12 hy21 hy22
      have hqeq : q₁' = q₂' := hcol_unique x hxCol q₁' hq₁' q₂' hq₂' hx11 hx12 hx21 hx22 hy11 hy12 hy21 hy22
      exact Prod.ext hqeq (hxa1.symm.trans hxa2)
  -- Each cleaned S q has r_{S q, S q}(m) ≤ 2!
  have hS_self : ∀ q ∈ Qn, ∀ m, ((S q ×ˢ S q).filter fun p => p.1 * p.2 = m).card ≤ 2 := by
    intro q hq m
    by_contra hge; push Not at hge
    -- Pick 3 distinct ordered pairs in (S q × S q).filter (p.1 * p.2 = m); two must have different unordered {u, v}!
    have hne1 : ((S q ×ˢ S q).filter fun p => p.1 * p.2 = m).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨a, b⟩, hab⟩ := hne1
    let P := (S q ×ˢ S q).filter fun p => p.1 * p.2 = m
    have hrem : (P.filter fun p => p ≠ (a, b) ∧ p ≠ (b, a)).Nonempty := by
      have hle : P.card ≤ (P.filter fun p => p ≠ (a, b) ∧ p ≠ (b, a)).card + ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card := by
        have hsub : P ⊆ (P.filter fun p => p ≠ (a, b) ∧ p ≠ (b, a)) ∪ {(a, b), (b, a)} := by
          intro p hp; simp only [mem_union, mem_filter, mem_insert, mem_singleton]; tauto
        exact (card_le_card hsub).trans (card_union_le _ _)
      have h2 : ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card ≤ 2 := card_insert_le _ _ |>.trans (by simp)
      change 3 ≤ P.card at hge
      exact Finset.card_pos.mp (by omega)
    obtain ⟨⟨c, d⟩, hcd⟩ := hrem
    have hcdP := (mem_filter.mp hcd).1
    have hcd_ne := (mem_filter.mp hcd).2
    have haS := (mem_product.mp (mem_filter.mp hab).1).1
    have hbS := (mem_product.mp (mem_filter.mp hab).1).2
    have hcS := (mem_product.mp (mem_filter.mp hcdP).1).1
    have hdS := (mem_product.mp (mem_filter.mp hcdP).1).2
    have hprod : a * b = c * d := (mem_filter.mp hab).2.trans (mem_filter.mp hcdP).2.symm
    let a' := min a b; let b' := max a b
    let c' := min c d; let d' := max c d
    have hcol_mem : ((a', b'), (c', d')) ∈ Col := by
      have hmemR : ∀ u ∈ S q, u ∈ Finset.Icc 1 R := fun u hu => by
        have hu' := mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1
        exact mem_Icc.mpr ⟨hu'.1, hu'.2.trans (min_le_right _ _)⟩
      have ha'R : a' ∈ Finset.Icc 1 R := by dsimp [a']; rcases min_choice a b with h | h <;> rw [h] <;> exact hmemR _ (by assumption)
      have hb'R : b' ∈ Finset.Icc 1 R := by dsimp [b']; rcases max_choice a b with h | h <;> rw [h] <;> exact hmemR _ (by assumption)
      have hc'R : c' ∈ Finset.Icc 1 R := by dsimp [c']; rcases min_choice c d with h | h <;> rw [h] <;> exact hmemR _ (by assumption)
      have hd'R : d' ∈ Finset.Icc 1 R := by dsimp [d']; rcases max_choice c d with h | h <;> rw [h] <;> exact hmemR _ (by assumption)
      have hne' : (a', b') ≠ (c', d') := by
        intro heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩
        dsimp [a', b', c', d'] at h1 h2
        rcases le_total a b with hle1 | hle1 <;> rcases le_total c d with hle2 | hle2
        · rw [min_eq_left hle1, min_eq_left hle2] at h1; rw [max_eq_right hle1, max_eq_right hle2] at h2
          exact hcd_ne.1 (Prod.ext h1.symm h2.symm)
        · rw [min_eq_left hle1, min_eq_right hle2] at h1; rw [max_eq_right hle1, max_eq_left hle2] at h2
          exact hcd_ne.2 (Prod.ext h2.symm h1.symm)
        · rw [min_eq_right hle1, min_eq_left hle2] at h1; rw [max_eq_left hle1, max_eq_right hle2] at h2
          exact hcd_ne.2 (Prod.ext h1.symm h2.symm)
        · rw [min_eq_right hle1, min_eq_right hle2] at h1; rw [max_eq_left hle1, max_eq_left hle2] at h2
          exact hcd_ne.1 (Prod.ext h2.symm h1.symm)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha'R, hb'R⟩, mem_product.mpr ⟨hc'R, hd'R⟩⟩,
        min_le_max, min_le_max, hne', ?_⟩
      dsimp [a', b', c', d']
      rw [min_mul_max, min_mul_max]; exact hprod
    have ha'_S : a' ∈ S q := by dsimp [a']; rcases min_choice a b with h | h <;> rw [h] <;> assumption
    have ha'_del : a' ∈ del q := by
      refine mem_filter.mpr ⟨(mem_filter.mp ha'_S).1, ((a', b'), (c', d')), hcol_mem, rfl,
        (mem_filter.mp ha'_S).1, ?_, ?_, ?_⟩
      · dsimp [b']; rcases max_choice a b with h | h <;> rw [h] <;> exact (mem_filter.mp (by assumption)).1
      · dsimp [c']; rcases min_choice c d with h | h <;> rw [h] <;> exact (mem_filter.mp (by assumption)).1
      · dsimp [d']; rcases max_choice c d with h | h <;> rw [h] <;> exact (mem_filter.mp (by assumption)).1
    exact (mem_filter.mp ha'_S).2 ha'_del
  -- Choose max-card cleaned fiber S_j in each nonempty bucket Q_j = {q ∈ Qn | n / q = j}
  let Q_bucket (j : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j
  let q_star (j : ℕ) : ℕ :=
    if h : (Q_bucket j).Nonempty then
      ((Q_bucket j).exists_max_image (fun q => (S q).card) h).choose
    else 0
  let Sj (j : ℕ) : Finset ℕ := if (Q_bucket j).Nonempty then S (q_star j) else ∅
  let U (j : ℕ) : Finset ℕ := Sj j ∪ ((Finset.Ioc Z j).filter Nat.Prime)
  -- Show U is compatible!
  have hSj_smooth : ∀ j t, t ∈ Sj j → isSmooth Z t := by
    intro j t ht
    dsimp [Sj] at ht
    split_ifs at ht with hne
    · have htT := (mem_filter.mp ht).1
      have hqt_sm := (mem_filter.mp htT).2
      have hq_mem : q_star j ∈ Q_bucket j := by
        dsimp [q_star]; rw [dif_pos hne]
        exact ((Q_bucket j).exists_max_image (fun q => (S q).card) hne).choose_spec.1
      have hq_pr : (q_star j).Prime := (mem_filter.mp hq_mem).2.1
      have hq_qq : n < (q_star j) * (q_star j) := (mem_filter.mp hq_mem).2.2.1
      have ht_le : t ≤ n / q_star j := (mem_Icc.mp (mem_filter.mp htT).1).2.trans (min_le_left _ _)
      have ht_1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp htT).1).1
      -- lpf (q * t) = q since q > √n > t!
      have hlpf_qt : lpf (q_star j * t) = q_star j := by
        have hlt_tq : t < q_star j := by
          have : q_star j * t ≤ n := (Nat.mul_le_mul_left _ ht_le).trans (Nat.mul_div_le n _)
          nlinarith
        have hne_pf : (q_star j * t).primeFactors.Nonempty :=
          ⟨q_star j, Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_mul_right _ _, Nat.mul_ne_zero hq_pr.ne_zero (by omega)⟩⟩
        simp only [lpf, dif_pos hne_pf]
        apply le_antisymm
        · rw [Finset.max'_le_iff]; intro p hp
          rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
          · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hq_pr).mp h)
          · exact (Nat.le_of_dvd (by omega) h).trans hlt_tq.le
        · exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_mul_right _ _, Nat.mul_ne_zero hq_pr.ne_zero (by omega)⟩)
      have hsm := (mem_filter.mp hqt_sm).2.2.2
      rw [hlpf_qt, Nat.mul_div_cancel_left _ hq_pr.pos] at hsm
      exact hsm
    · exact False.elim (notMem_empty _ ht)
  have hSj_sub : ∀ j, Sj j ⊆ Finset.Icc 1 j := by
    intro j u hu
    dsimp [Sj] at hu; split_ifs at hu with hne
    · have hq_mem : q_star j ∈ Q_bucket j := by
        dsimp [q_star]; rw [dif_pos hne]
        exact ((Q_bucket j).exists_max_image (fun q => (S q).card) hne).choose_spec.1
      have hdiv : n / q_star j = j := (mem_filter.mp hq_mem).2.2.2
      have hu' := mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1
      exact mem_Icc.mpr ⟨hu'.1, hdiv ▸ (hu'.2.trans (min_le_left _ _))⟩
    · exact False.elim (notMem_empty _ hu)
  have hSj_compat : ∀ i j m, ((Sj i ×ˢ Sj j).filter fun p => p.1 * p.2 = m).card ≤ 2 := by
    intro i j m
    dsimp [Sj]; split_ifs with hi hj hj
    · have hqi : q_star i ∈ Qn := by
        have h := ((Q_bucket i).exists_max_image (fun q => (S q).card) hi).choose_spec.1
        dsimp [q_star]; rw [dif_pos hi]
        have h' := mem_filter.mp h; exact mem_filter.mpr ⟨h'.1, h'.2.1, h'.2.2.1⟩
      have hqj : q_star j ∈ Qn := by
        have h := ((Q_bucket j).exists_max_image (fun q => (S q).card) hj).choose_spec.1
        dsimp [q_star]; rw [dif_pos hj]
        have h' := mem_filter.mp h; exact mem_filter.mpr ⟨h'.1, h'.2.1, h'.2.2.1⟩
      by_cases hqeq : q_star i = q_star j
      · rw [hqeq]; exact hS_self (q_star j) hqj m
      · refine (card_le_card ?_).trans (hcross (q_star i) hqi (q_star j) hqj hqeq m)
        intro p hp; have hp' := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp'.1).1).1,
          (mem_filter.mp (mem_product.mp hp'.1).2).1⟩, hp'.2⟩
    · simp
    · simp
    · simp
  have hU_compat : compatible U := lift_U_compatible Sj hSj_sub hSj_smooth hSj_compat
  -- Compute |U j| = |Sj j| + (π(j) - π(min j Z))
  have hU_card : ∀ j : ℕ, (U j).card = (Sj j).card + (Nat.primeCounting j - Nat.primeCounting (min j Z)) := by
    intro j
    have hdisj : Disjoint (Sj j) ((Finset.Ioc Z j).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hsm := hSj_smooth j p h1
      have h2' := mem_filter.mp h2
      have := hsm p (Nat.mem_primeFactors.mpr ⟨h2'.2, dvd_refl p, h2'.2.ne_zero⟩)
      have := (mem_Ioc.mp h2'.1).1; omega
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    apply Nat.eq_sub_of_add_eq
    rw [primeCounting_eq_card_primesIcc, primeCounting_eq_card_primesIcc]
    have hd2 : Disjoint ((Finset.Ioc Z j).filter Nat.Prime) (primesIcc (min j Z)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [primesIcc, mem_filter, mem_Ioc, mem_Icc] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hd2]
    apply congrArg Finset.card; ext p
    simp only [primesIcc, mem_union, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
      · exact ⟨⟨h1, h2.trans (min_le_left _ _)⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ Z
      · exact Or.inr ⟨⟨h1, le_min h2 hle⟩, hp⟩
      · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
  -- Relate A_sm.card ≤ (∑ j, N_j n j * |Sj j|) + R^4
  have hS_sum : A_sm.card ≤ (∑ j ∈ Finset.Icc 1 n, N_j n j * (Sj j).card) + R ^ 4 := by
    have hTq_split : ∀ q ∈ Qn, (T q).card ≤ (S q).card + (del q).card := fun q _ => by
      have := Finset.card_filter_add_card_filter_not (s := T q) (p := fun a => a ∈ del q)
      have h1 : ((T q).filter fun a => a ∈ del q).card ≤ (del q).card :=
        card_le_card fun a ha => (mem_filter.mp ha).2
      dsimp [S]; omega
    have hsum1 : A_sm.card ≤ (∑ q ∈ Qn, (S q).card) + ∑ q ∈ Qn, (del q).card := by
      rw [hAsm_card, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hTq_split
    have hQn_eq : Qn = (Finset.Icc 1 n).biUnion Q_bucket := by
      ext q; simp only [Qn, Q_bucket, mem_biUnion, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hq1, hqn⟩, hp, hqq⟩
        exact ⟨n / q, ⟨Nat.div_pos hqn hp.pos, Nat.div_le_self n q⟩, ⟨hq1, hqn⟩, hp, hqq, rfl⟩
      · rintro ⟨_, _, h1, hp, hqq, _⟩; exact ⟨h1, hp, hqq⟩
    have hpw : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) Q_bucket := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
    have hsum2 : ∑ q ∈ Qn, (S q).card ≤ ∑ j ∈ Finset.Icc 1 n, N_j n j * (Sj j).card := by
      rw [hQn_eq, Finset.sum_biUnion hpw]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hne : (Q_bucket j).Nonempty
      · have hmax : ∀ q ∈ Q_bucket j, (S q).card ≤ (Sj j).card := fun q hq => by
          dsimp [Sj]; rw [if_pos hne]; dsimp [q_star]; rw [dif_pos hne]
          exact ((Q_bucket j).exists_max_image (fun q => (S q).card) hne).choose_spec.2 q hq
        calc ∑ q ∈ Q_bucket j, (S q).card ≤ ∑ _q ∈ Q_bucket j, (Sj j).card := Finset.sum_le_sum hmax
          _ = (Q_bucket j).card * (Sj j).card := by rw [Finset.sum_const, smul_eq_mul]
          _ = N_j n j * (Sj j).card := rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    omega
  -- Conclude via G n ≥ ∑ j, N_j n j * |U j|
  have hG_bdd : BddAbove {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
      s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card} := by
    refine ⟨n * n, ?_⟩
    rintro s ⟨U', hU', rfl⟩
    calc ∑ j ∈ Finset.Icc 1 n, N_j n j * (U' j).card
        ≤ ∑ j ∈ Finset.Icc 1 n, N_j n j * n := Finset.sum_le_sum fun j hj =>
          Nat.mul_le_mul_left _ (((card_le_card (hU'.1 j)).trans (by simp)).trans (mem_Icc.mp hj).2)
      _ = (∑ j ∈ Finset.Icc 1 n, N_j n j) * n := (Finset.sum_mul _ _ _).symm
      _ ≤ n * n := by
          apply Nat.mul_le_mul_right
          have hpw : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) Q_bucket := by
            intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
          change (∑ j ∈ Finset.Icc 1 n, (Q_bucket j).card) ≤ n
          rw [← Finset.card_biUnion hpw]
          refine (card_le_card ?_).trans (by simp : (Finset.Icc 1 n).card ≤ n)
          intro q hq; rcases mem_biUnion.mp hq with ⟨_, _, hq'⟩; exact (mem_filter.mp hq').1
  have hU_le_G : ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card ≤ G n :=
    le_csSup hG_bdd ⟨U, hU_compat, rfl⟩
  have hU_sum_eq : ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card =
      (∑ j ∈ Finset.Icc 1 n, N_j n j * (Sj j).card) +
      ∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU_card j, mul_add]
  omega

/-! ### Part 7: Assembly of Main Theorem `OMA.R_erdos_796_R1.H1` -/

private noncomputable def Yf (n : ℕ) : ℕ := ⌊(Real.log (n : ℝ)) ^ (24 : ℕ)⌋₊
private noncomputable def Zf (n : ℕ) : ℕ := ⌊Real.log (n : ℝ)⌋₊
private noncomputable def Wf (n : ℕ) : ℕ := ⌊(Real.log (n : ℝ)) ^ (1 / 8 : ℝ)⌋₊
private noncomputable def Rf (n : ℕ) : ℕ := (Yf n) ^ 4

private noncomputable def err (n : ℕ) : ℝ :=
  (48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * (n : ℝ) / (Yf n : ℝ) ^ (1 / 4 : ℝ) +
   ((Yf n : ℝ) ^ 6) +
   2 * ((Rf n : ℝ) * Real.sqrt (n : ℝ)) +
   120000 * ((n : ℝ) / Real.log (n : ℝ)) / ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) *
     ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) +
   1600 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
   ((Wf n : ℝ) ^ 2) * (400 * ((n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (Zf n : ℝ))) + 40 * Real.sqrt (n : ℝ)) +
   ((Rf n : ℝ) ^ 4)) /
  ((n : ℝ) / Real.log (n : ℝ))

private lemma log_pow_div_n_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).pow k
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (-(1 / ((k : ℝ) + 1)))) ) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h3 := h1.mul h2
  simp only [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / ((k : ℝ) + 1))) k, ← Real.rpow_mul hn0.le,
      div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
  have hexp : -(1 / ((k : ℝ) + 1) * (k : ℝ)) + -(1 / ((k : ℝ) + 1)) = -1 := by
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hexp, Real.rpow_neg_one, ← div_eq_mul_inv]

private lemma log_pow_div_sqrt_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have h1 := ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)))).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).pow k
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (2 * ((k : ℝ) + 1))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h3 := h1.mul h2
  simp only [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))) k, ← Real.rpow_mul hn0.le,
      div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0, Real.sqrt_eq_rpow]
  have hexp : -(1 / (2 * ((k : ℝ) + 1)) * (k : ℝ)) + -(1 / (2 * ((k : ℝ) + 1))) = -(1 / 2) := by
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hexp, Real.rpow_neg hn0.le, ← div_eq_mul_inv]

private lemma err_hp6_bound {n : ℕ} (hn : 16 ≤ n) (hL : (2 : ℝ) ^ 16 ≤ Real.log (n : ℝ)) :
    let L := Real.log (n : ℝ)
    (((Wf n : ℝ) ^ 2) * (400 * ((n : ℝ) / (L * Real.sqrt (Zf n : ℝ))) + 40 * Real.sqrt (n : ℝ))) /
      ((n : ℝ) / L) ≤ 400 * 2 / L ^ (1 / 4 : ℝ) + 40 * (L ^ 2 / Real.sqrt (n : ℝ)) := by
  intro L
  have hL16 : (65536 : ℝ) ≤ L := by norm_num at hL; exact hL
  have hLpos : 0 < L := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hZ_ge : L / 2 ≤ (Zf n : ℝ) := by
    have : L - 1 < (Zf n : ℝ) := Nat.sub_one_lt_floor L
    linarith
  have hW_le : (Wf n : ℝ) ≤ L ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hZsq : Real.sqrt (L / 2) ≤ Real.sqrt (Zf n : ℝ) := Real.sqrt_le_sqrt hZ_ge
  have hZsq' : L ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt (Zf n : ℝ) := by
    rw [Real.sqrt_div hLpos.le, Real.sqrt_eq_rpow] at hZsq
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have : L ^ (1 / 2 : ℝ) / 2 ≤ L ^ (1 / 2 : ℝ) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsq2
    linarith
  have hW2 : (Wf n : ℝ) ^ 2 ≤ L ^ (1 / 4 : ℝ) := by
    calc (Wf n : ℝ) ^ 2 ≤ (L ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le 2
      _ = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; norm_num
  have hW2_leL : (Wf n : ℝ) ^ 2 ≤ L := by
    have : L ^ (1 / 4 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hsplit : (((Wf n : ℝ) ^ 2) * (400 * ((n : ℝ) / (L * Real.sqrt (Zf n : ℝ))) + 40 * Real.sqrt (n : ℝ))) /
      ((n : ℝ) / L) =
      400 * (Wf n : ℝ) ^ 2 / Real.sqrt (Zf n : ℝ) + 40 * ((Wf n : ℝ) ^ 2 * L / Real.sqrt (n : ℝ)) := by
    set zR := Real.sqrt (Zf n : ℝ)
    set w2 := (Wf n : ℝ) ^ 2
    have hZpos : zR ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have ht1 : (w2 * (400 * ((n : ℝ) / (L * zR)))) / ((n : ℝ) / L) = 400 * w2 / zR := by
      field_simp [hn0.ne', hLpos.ne', hZpos]
    have ht2 : (w2 * (40 * Real.sqrt (n : ℝ))) / ((n : ℝ) / L) = 40 * (w2 * L / Real.sqrt (n : ℝ)) := by
      field_simp [hn0.ne', hLpos.ne', hsqne]; nlinarith [hsq]
    rw [mul_add, add_div, ht1, ht2]
  rw [hsplit]
  have ha : 400 * (Wf n : ℝ) ^ 2 / Real.sqrt (Zf n : ℝ) ≤ 400 * 2 / L ^ (1 / 4 : ℝ) := by
    calc 400 * (Wf n : ℝ) ^ 2 / Real.sqrt (Zf n : ℝ)
        ≤ 400 * L ^ (1 / 4 : ℝ) / (L ^ (1 / 2 : ℝ) / 2) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hZsq'
      _ = 400 * 2 / L ^ (1 / 4 : ℝ) := by
          have h14 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hLpos]; norm_num
          field_simp [(Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ)).ne', (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ)).ne']
          nlinarith
  have hb : 40 * ((Wf n : ℝ) ^ 2 * L / Real.sqrt (n : ℝ)) ≤ 40 * (L ^ 2 / Real.sqrt (n : ℝ)) := by
    gcongr; nlinarith
  linarith

private lemma err_tendsto_zero : Tendsto err atTop (𝓝 0) := by
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_pow_inf : ∀ {p : ℝ}, 0 < p → Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ p) atTop atTop := fun hp =>
    (tendsto_rpow_atTop hp).comp hlog_inf
  have hlog_pow_div_n := log_pow_div_n_tendsto
  have hlog_pow_div_sqrt := log_pow_div_sqrt_tendsto
  -- Show each of the 7 pieces of err(n) tends to 0!
  -- For large n, L = log n ≥ 2^16, so Y ≥ L^24/2, Z ≥ L/2, W ≥ L^(1/8)/2, R ≤ L^96, Nat.log 2 n ≤ 2 L
  have hL_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ 16 ≤ Real.log (n : ℝ) :=
    hlog_inf.eventually (eventually_ge_atTop _)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
  have hNatlog_le : ∀ n : ℕ, 2 ≤ n → ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := fun n hn => by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    nlinarith
  -- Upper bound err(n) eventually by a sum of 7 simple explicit terms each → 0
  have hup : Tendsto (fun n : ℕ =>
      (3000 * (Real.log (n : ℝ)) ^ 4 / (Real.log (n : ℝ)) ^ 6) +
      ((Real.log (n : ℝ)) ^ 145 / (n : ℝ)) +
      (2 * ((Real.log (n : ℝ)) ^ 97 / Real.sqrt (n : ℝ))) +
      (120000 * 4 * 400 * (Real.log (Real.log (n : ℝ)) + 4) ^ 2 / (Real.log (n : ℝ)) ^ (1 / 32 : ℝ)) +
      (1600 / Real.log (n : ℝ)) +
      (400 * 2 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) +
      (40 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) +
      ((Real.log (n : ℝ)) ^ 385 / (n : ℝ))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => 3000 * (Real.log (n : ℝ)) ^ 4 / (Real.log (n : ℝ)) ^ 6) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => 3000 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hlog_inf)
      refine h.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      field_simp [hln]
    have t2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 145 / (n : ℝ)) atTop (𝓝 0) := hlog_pow_div_n 145
    have t3 : Tendsto (fun n : ℕ => 2 * ((Real.log (n : ℝ)) ^ 97 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog_pow_div_sqrt 97).const_mul 2
    have t4 : Tendsto (fun n : ℕ =>
        120000 * 4 * 400 * (Real.log (Real.log (n : ℝ)) + 4) ^ 2 / (Real.log (n : ℝ)) ^ (1 / 32 : ℝ)) atTop (𝓝 0) := by
      have hlo := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).tendsto_div_nhds_zero.comp hlog_inf)
      have h20 : Tendsto (fun n : ℕ => 4 / (Real.log (n : ℝ)) ^ (1 / 64 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hL_pow_inf (by norm_num))
      have hsq := ((hlo.add h20).pow 2).const_mul (120000 * 4 * 400)
      simp only [add_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hsq
      refine hsq.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrp : ((Real.log (n : ℝ)) ^ (1 / 64 : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ (1 / 32 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hln.le]; norm_num
      dsimp only [Function.comp_apply]
      rw [← add_div, div_pow, hrp]; ring
    have t5 : Tendsto (fun n : ℕ => 1600 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    have t6 : Tendsto (fun n : ℕ => 400 * 2 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hL_pow_inf (by norm_num))
    have t7 : Tendsto (fun n : ℕ => 40 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog_pow_div_sqrt 2).const_mul 40
    have t8 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 385 / (n : ℝ)) atTop (𝓝 0) := hlog_pow_div_n 385
    simpa using ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogn2 : 0 ≤ Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.log 2 n + 2 by omega))
    dsimp [err]; positivity
  · filter_upwards [hL_ge, eventually_ge_atTop 16] with n hL hn
    set L := Real.log (n : ℝ)
    have hL16 : (65536 : ℝ) ≤ L := by norm_num at hL; exact hL
    have hLpos : 0 < L := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hden : 0 < (n : ℝ) / L := div_pos hn0 hLpos
    -- Floor lower/upper bounds
    have hY_ge : L ^ 24 / 2 ≤ (Yf n : ℝ) := by
      have h1 : L ^ 24 - 1 < (Yf n : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ L ^ 24 := by
        calc (2 : ℝ) ≤ L := by linarith
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 24 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hY_le : (Yf n : ℝ) ≤ L ^ 24 := Nat.floor_le (by positivity)
    have hZ_ge : L / 2 ≤ (Zf n : ℝ) := by
      have h1 : L - 1 < (Zf n : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hW_ge : L ^ (1 / 8 : ℝ) / 2 ≤ (Wf n : ℝ) := by
      have h1 : L ^ (1 / 8 : ℝ) - 1 < (Wf n : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (4 : ℝ) ≤ L ^ (1 / 8 : ℝ) := by
        have : (4 : ℝ) ^ (8 : ℝ) ≤ L := by norm_num; linarith
        calc (4 : ℝ) = ((4 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ L ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
      linarith
    have hW_le : (Wf n : ℝ) ≤ L ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hR_le : (Rf n : ℝ) ≤ L ^ 96 := by
      dsimp [Rf]; push_cast
      calc (Yf n : ℝ) ^ 4 ≤ (L ^ 24) ^ 4 := pow_le_pow_left₀ (by positivity) hY_le 4
        _ = L ^ 96 := by ring
    -- Bound each of the 7 numerators divided by (n / L)
    have hnl : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * L := by
      have := hNatlog_le n (by omega); push_cast; linarith
    have hp1 : (48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * (n : ℝ) / (Yf n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) / L) ≤
        3000 * L ^ 4 / L ^ 6 := by
      have hY14 : L ^ 6 / 2 ≤ (Yf n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (L ^ 24 / 2) ^ (1 / 4 : ℝ) ≤ (Yf n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hY_ge (by norm_num)
        have h2 : (L ^ 24 / 2) ^ (1 / 4 : ℝ) = L ^ 6 / (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast L 24, ← Real.rpow_mul hLpos.le]
          norm_num
        have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
        have h3 : L ^ 6 / 2 ≤ L ^ 6 / (2 : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
        linarith
      have heq : (48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * (n : ℝ) / (Yf n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) / L) =
          48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * L / (Yf n : ℝ) ^ (1 / 4 : ℝ) := by
        field_simp [hn0.ne', hLpos.ne']
      rw [heq]
      calc 48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * L / (Yf n : ℝ) ^ (1 / 4 : ℝ)
          ≤ 48 * ((3 * L) ^ 3) * L / (L ^ 6 / 2) := by
            apply div_le_div₀ (by positivity) _ (by positivity) hY14
            have : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ (by positivity) hnl 3
            nlinarith
        _ = 2592 * L ^ 4 / L ^ 6 := by ring
        _ ≤ 3000 * L ^ 4 / L ^ 6 := by gcongr; norm_num
    have hp2 : ((Yf n : ℝ) ^ 6) / ((n : ℝ) / L) ≤ L ^ 145 / (n : ℝ) := by
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hn0.le
      calc (Yf n : ℝ) ^ 6 * L ≤ (L ^ 24) ^ 6 * L := by gcongr
        _ = L ^ 145 := by ring
    have hp3 : (2 * ((Rf n : ℝ) * Real.sqrt (n : ℝ))) / ((n : ℝ) / L) ≤ 2 * (L ^ 97 / Real.sqrt (n : ℝ)) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
      have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      have heq : (2 * ((Rf n : ℝ) * Real.sqrt (n : ℝ))) / ((n : ℝ) / L) = 2 * ((Rf n : ℝ) * L / Real.sqrt (n : ℝ)) := by
        field_simp [hn0.ne', hLpos.ne', hsqne]; nlinarith
      rw [heq]
      gcongr
      calc (Rf n : ℝ) * L ≤ L ^ 96 * L := by gcongr
        _ = L ^ 97 := by ring
    have hp4 : (120000 * ((n : ℝ) / L) / ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) *
          ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1)) / ((n : ℝ) / L) ≤
        120000 * 4 * 400 * (Real.log L + 4) ^ 2 / L ^ (1 / 32 : ℝ) := by
      have heq : (120000 * ((n : ℝ) / L) / ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) *
            ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1)) / ((n : ℝ) / L) =
          120000 * ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) /
            ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) := by
        field_simp [hden.ne']
      rw [heq]
      have hW14 : L ^ (1 / 32 : ℝ) / 4 ≤ ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) := by
        have h1 : (L ^ (1 / 8 : ℝ) / 4) ^ (1 / 4 : ℝ) ≤ ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        have h2 : (L ^ (1 / 8 : ℝ) / 4) ^ (1 / 4 : ℝ) = L ^ (1 / 32 : ℝ) / (4 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hLpos.le]; norm_num
        have h4le : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
        have h3 : L ^ (1 / 32 : ℝ) / 4 ≤ L ^ (1 / 32 : ℝ) / (4 : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h4le
        linarith
      have hlogR : ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) ≤ 400 * (Real.log L + 4) := by
        have hR2 : 2 ≤ Rf n := by
          have : (2 : ℝ) ≤ (Rf n : ℝ) := by
            dsimp [Rf]; push_cast
            have hL24_ge : (4 : ℝ) ≤ L ^ 24 := by
              calc (4 : ℝ) ≤ L := by linarith
                _ = L ^ 1 := (pow_one L).symm
                _ ≤ L ^ 24 := pow_le_pow_right₀ (by linarith) (by omega)
            have : (2 : ℝ) ≤ (Yf n : ℝ) := by linarith
            calc (2 : ℝ) ≤ (Yf n : ℝ) := this
              _ = (Yf n : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (Yf n : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
          exact_mod_cast this
        have h1 := hNatlog_le (Rf n) hR2
        have h2 : Real.log (Rf n : ℝ) ≤ 96 * Real.log L := by
          calc Real.log (Rf n : ℝ) ≤ Real.log (L ^ 96) := Real.log_le_log (by positivity) hR_le
            _ = 96 * Real.log L := by rw [Real.log_pow]; norm_num
        have hll : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        push_cast; linarith
      have hlogn : Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1 ≤ Real.log L + 4 := by
        have hle : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 4 * L := by
          have := hNatlog_le n (by omega); push_cast; linarith
        have h1 : Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ Real.log (4 * L) :=
          Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) hLpos.ne'] at h1
        have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hll4 : 0 ≤ Real.log L + 4 := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L); linarith
      calc 120000 * ((Nat.log 2 (Rf n) + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) /
            ((Wf n : ℝ) / 2) ^ (1 / 4 : ℝ)
          ≤ 120000 * (400 * (Real.log L + 4)) * (Real.log L + 4) / (L ^ (1 / 32 : ℝ) / 4) := by
            apply div_le_div₀ (by positivity) _ (by positivity) hW14
            have hnn : 0 ≤ Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1 := by
              have : 0 ≤ Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.log 2 n + 2 by omega))
              linarith
            have := mul_le_mul hlogR hlogn hnn (by positivity)
            nlinarith
        _ = 120000 * 4 * 400 * (Real.log L + 4) ^ 2 / L ^ (1 / 32 : ℝ) := by ring
    have hp5 : (1600 * (n : ℝ) / L ^ 2) / ((n : ℝ) / L) ≤ 1600 / L := by
      have : (1600 * (n : ℝ) / L ^ 2) / ((n : ℝ) / L) = 1600 / L := by field_simp [hn0.ne', hLpos.ne']
      linarith
    have hp6 := err_hp6_bound hn hL
    have hp7 : ((Rf n : ℝ) ^ 4) / ((n : ℝ) / L) ≤ L ^ 385 / (n : ℝ) := by
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hn0.le
      calc (Rf n : ℝ) ^ 4 * L ≤ (L ^ 96) ^ 4 * L := by gcongr
        _ = L ^ 385 := by ring
    dsimp [err]
    simp only [add_div]
    linarith

/-- Helper bounding the `q ≤ √n` and `r = q` remainder pieces `A3` and `A4`. -/
private lemma bound_A3_A4 {n R : ℕ} {A : Finset ℕ} (hA : admissible n A) :
    let A3 := A.filter fun a => lpf a * lpf a ≤ n ∧ a / lpf a < R
    let A4 := A.filter fun a => 2 ≤ a ∧ lpf (a / lpf a) = lpf a ∧ (a / lpf a) / lpf a < R
    (A3.card : ℝ) ≤ (R : ℝ) * Real.sqrt (n : ℝ) ∧
    (A4.card : ℝ) ≤ (R : ℝ) * Real.sqrt (n : ℝ) := by
  intro A3 A4
  constructor
  · have hle : A3.card ≤ (Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.Icc 1 R).card := by
      refine Finset.card_le_card_of_injOn (fun a => (lpf a, a / lpf a)) ?_ ?_
      · intro a ha
        have haA := (mem_filter.mp ha).1
        have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 haA)).1
        have hqq := (mem_filter.mp ha).2.1
        have htR := (mem_filter.mp ha).2.2
        have hq1 : 1 ≤ lpf a := by
          by_cases hne : a.primeFactors.Nonempty
          · simp only [lpf, dif_pos hne]; exact (Nat.prime_of_mem_primeFactors (Finset.max'_mem _ hne)).one_lt.le
          · simp only [lpf, dif_neg hne, le_refl]
        have ht1 : 1 ≤ a / lpf a := by
          by_cases ha2 : 2 ≤ a
          · exact Nat.div_pos (Nat.le_of_dvd (by omega) (lpf_dvd ha2)) (lpf_prime ha2).pos
          · have : a = 1 := by omega
            subst this; have hl1 : lpf 1 = 1 := by simp [lpf]
            rw [hl1]
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hq1, Nat.le_sqrt.mpr hqq⟩, mem_Icc.mpr ⟨ht1, htR.le⟩⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        rcases Prod.mk.inj heq with ⟨hq, ht⟩
        have hmul : ∀ a ∈ A3, lpf a * (a / lpf a) = a := fun a ha => by
          have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 (mem_filter.mp ha).1)).1
          by_cases ha2 : 2 ≤ a
          · exact Nat.mul_div_cancel' (lpf_dvd ha2)
          · have : a = 1 := by omega
            subst this; have hl1 : lpf 1 = 1 := by simp [lpf]
            rw [hl1]
        rw [← hmul a₁ ha₁, ← hmul a₂ ha₂, ht, hq]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hle
    have hR' : (A3.card : ℝ) ≤ (Nat.sqrt n : ℝ) * (R : ℝ) := by exact_mod_cast hle
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    nlinarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]
  · have hle : A4.card ≤ (Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.Icc 1 R).card := by
      refine Finset.card_le_card_of_injOn (fun a => (lpf a, (a / lpf a) / lpf a)) ?_ ?_
      · intro a ha
        obtain ⟨haA, ha2, hrq, hsR⟩ := mem_filter.mp ha
        have hq_pr : (lpf a).Prime := lpf_prime ha2
        have hqdvd : lpf a ∣ a := lpf_dvd ha2
        have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (hrq.symm ▸ hq_pr.one_lt)
        have hq2dvd : lpf a ∣ a / lpf a := by convert lpf_dvd haq2 using 1; exact hrq.symm
        have hmul : lpf a * lpf a * ((a / lpf a) / lpf a) = a := by
          calc lpf a * lpf a * ((a / lpf a) / lpf a) = lpf a * (lpf a * ((a / lpf a) / lpf a)) := by ring
            _ = lpf a * (a / lpf a) := by rw [Nat.mul_div_cancel' hq2dvd]
            _ = a := Nat.mul_div_cancel' hqdvd
        have hs1 : 1 ≤ (a / lpf a) / lpf a := Nat.div_pos (Nat.le_of_dvd (by omega) hq2dvd) hq_pr.pos
        have hqq : lpf a * lpf a ≤ n := by
          have han : a ≤ n := (mem_Icc.mp (hA.1 haA)).2; nlinarith
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hq_pr.one_lt.le, Nat.le_sqrt.mpr hqq⟩, mem_Icc.mpr ⟨hs1, hsR.le⟩⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        rcases Prod.mk.inj heq with ⟨hq, hs⟩
        have hmul : ∀ a ∈ A4, lpf a * lpf a * ((a / lpf a) / lpf a) = a := fun a ha => by
          obtain ⟨_, ha2, hrq, _⟩ := mem_filter.mp ha
          have hq_pr : (lpf a).Prime := lpf_prime ha2
          have haq2 : 2 ≤ a / lpf a := lpf_gt_one_imp_two_le (hrq.symm ▸ hq_pr.one_lt)
          have hq2dvd : lpf a ∣ a / lpf a := by convert lpf_dvd haq2 using 1; exact hrq.symm
          calc lpf a * lpf a * ((a / lpf a) / lpf a) = lpf a * (lpf a * ((a / lpf a) / lpf a)) := by ring
            _ = lpf a * (a / lpf a) := by rw [Nat.mul_div_cancel' hq2dvd]
            _ = a := Nat.mul_div_cancel' (lpf_dvd ha2)
        rw [← hmul a₁ ha₁, ← hmul a₂ ha₂, hs, hq]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hle
    have hR' : (A4.card : ℝ) ≤ (Nat.sqrt n : ℝ) * (R : ℝ) := by exact_mod_cast hle
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    nlinarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]

theorem main : OMA.R_erdos_796_R1.H1 := by
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_pow_div_n := log_pow_div_n_tendsto
  have herr_zero : Tendsto err atTop (𝓝 0) := err_tendsto_zero
  -- Step 2: Uniform upper bound (g 3 n : ℝ) ≤ (G n : ℝ) + err n * (n / log n) eventually!
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((g 3 n : ℝ) - (G n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) ≤ err n := by
    -- Eventually n ≥ 256, L ≥ 2^16, 2 * R^2 < n, and W / 2 ≤ 10 * Z / log Z
    have hL_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ 16 ≤ Real.log (n : ℝ) :=
      hlog_inf.eventually (eventually_ge_atTop _)
    have hR2_lt : ∀ᶠ n : ℕ in atTop, 2 * ((Real.log (n : ℝ)) ^ 96) ^ 2 < (n : ℝ) := by
      have h0 := (hlog_pow_div_n 192).const_mul 2
      rw [mul_zero] at h0
      have hev := (tendsto_order.mp h0).2 1 (by norm_num)
      filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : 2 * ((Real.log (n : ℝ)) ^ 192 / (n : ℝ)) < 1 := hn
      rw [← mul_div_assoc, div_lt_one hn0] at h1
      linarith [show ((Real.log (n : ℝ)) ^ 96) ^ 2 = (Real.log (n : ℝ)) ^ 192 by ring]
    filter_upwards [hL_ge, hR2_lt, eventually_ge_atTop 256] with n hL hR2 hn
    set L := Real.log (n : ℝ)
    set Y := Yf n; set Z := Zf n; set W := Wf n; set R := Rf n
    have hL16 : (65536 : ℝ) ≤ L := by norm_num at hL; exact hL
    have hLpos : 0 < L := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hden : 0 < (n : ℝ) / L := div_pos hn0 hLpos
    -- Parameter inequalities for n in this range
    have hW4 : 4 ≤ W := by
      have h1 : (4 : ℝ) ≤ L ^ (1 / 8 : ℝ) := by
        have : (4 : ℝ) ^ (8 : ℝ) ≤ L := by norm_num; linarith
        calc (4 : ℝ) = ((4 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ L ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
      exact Nat.le_floor h1
    have hWZ : 4 * W ≤ Z := by
      have hWle : (W : ℝ) ≤ L ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
      have h4W : 4 * L ^ (1 / 8 : ℝ) ≤ L / 2 := by
        have h1 : L ^ (1 / 8 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : 8 ≤ L ^ (1 / 2 : ℝ) := by
          have : (8 : ℝ) ^ (2 : ℝ) ≤ L := by norm_num; linarith
          calc (8 : ℝ) = ((8 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        have h3 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hLpos]; norm_num
        nlinarith
      have hZge : L - 1 < (Z : ℝ) := Nat.sub_one_lt_floor _
      have : ((4 * W : ℕ) : ℝ) ≤ (Z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hZY : Z ≤ Y := Nat.floor_mono (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 24 := pow_le_pow_right₀ (by linarith) (by omega))
    have hY4 : 4 ≤ Y := by omega
    have hR1 : 1 ≤ R := by dsimp [R, Rf]; exact Nat.one_le_pow 4 Y (by omega)
    have hR_le : (R : ℝ) ≤ L ^ 96 := by
      dsimp [R, Rf]; push_cast
      calc (Y : ℝ) ^ 4 ≤ (L ^ 24) ^ 4 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 4
        _ = L ^ 96 := by ring
    have h2R2 : 2 * R * R ≤ n := by
      have : (2 * R * R : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]
      exact_mod_cast this.le
    have hRsq : R * R < n := by
      have : (R * R : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]
      exact_mod_cast this
    have hZ_cheb : (W : ℝ) / 2 ≤ 10 * ((Z : ℝ) / Real.log (Z : ℝ)) := by
      have hZge : L / 2 ≤ (Z : ℝ) := by
        have h1 : L - 1 < (Z : ℝ) := Nat.sub_one_lt_floor L
        linarith
      have hZpos : (0 : ℝ) < (Z : ℝ) := by linarith
      have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
      have hlogZ_le : Real.log (Z : ℝ) ≤ 2 * Real.sqrt (Z : ℝ) := by
        have h1 : Real.log (Real.sqrt (Z : ℝ)) ≤ Real.sqrt (Z : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hZpos)
        have h2 : Real.log (Z : ℝ) = 2 * Real.log (Real.sqrt (Z : ℝ)) := by
          rw [Real.log_sqrt hZpos.le]; ring
        linarith
      have hdiv_ge : Real.sqrt (Z : ℝ) / 2 ≤ (Z : ℝ) / Real.log (Z : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlogZ_pos]
        have hsq : Real.sqrt (Z : ℝ) * Real.sqrt (Z : ℝ) = (Z : ℝ) := Real.mul_self_sqrt hZpos.le
        nlinarith [Real.sqrt_nonneg (Z : ℝ)]
      have hW_le_sq : (W : ℝ) ≤ Real.sqrt (Z : ℝ) := by
        have hWle : (W : ℝ) ≤ L ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
        have h1 : L ^ (1 / 8 : ℝ) ≤ Real.sqrt (L / 2) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h2 : (L ^ (1 / 8 : ℝ)) ^ 2 = L ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; norm_num
          rw [h2]
          have h3 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h4 : 2 ≤ L ^ (1 / 2 : ℝ) := by
            have : (2 : ℝ) ^ (2 : ℝ) ≤ L := by norm_num; linarith
            calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
          have h5 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hLpos]; norm_num
          nlinarith
        exact hWle.trans (h1.trans (Real.sqrt_le_sqrt hZge))
      linarith
    -- Show every admissible A ⊆ Icc 1 n satisfies A.card ≤ G n + err n * (n / L)!
    rw [div_le_iff₀ hden]
    have hg_ne : ({a : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
        ∀ m : ℕ, (factorPairs A m).card < 3}).Nonempty :=
      ⟨0, ∅, empty_subset _, rfl, fun m => by simp [factorPairs]⟩
    have hg_le : ∀ a ∈ {a : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
        ∀ m : ℕ, (factorPairs A m).card < 3},
        (a : ℝ) ≤ (G n : ℝ) + err n * ((n : ℝ) / L) := by
      rintro _ ⟨A, hAsub, rfl, hAadm⟩
      have hA : admissible n A := ⟨hAsub, hAadm⟩
      -- Decompose A into 7 pieces:
      -- 1. A_3fac: ∃ x y z > Y, x * y * z = a
      -- 2. A_smooth: isSmooth Y a ∧ a ≤ Y^6
      -- 3. A_small_q: lpf a > Y, isSmooth Z (a / lpf a), a / lpf a < R, (lpf a)^2 ≤ n
      -- 4. A_sq_q: lpf a > Y, lpf (a / lpf a) = lpf a, (a / lpf a) / lpf a < R
      -- 5. A_mid_s: lpf a > Y, lpf (a / lpf a) > Z, r < q, W ≤ s < R
      -- 6. A_sp: form (P)
      -- 7. A_sm: form (S)
      let A1 := A.filter fun a => ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a
      let A2 := A.filter fun a => a ≤ Y ^ 6
      let A3 := A.filter fun a => (lpf a) * (lpf a) ≤ n ∧ a / lpf a < R
      let A4 := A.filter fun a => 2 ≤ a ∧ lpf (a / lpf a) = lpf a ∧ (a / lpf a) / lpf a < R
      let A5 := A.filter fun a =>
        let q := lpf a; let r := lpf (a / q); let s := (a / q) / r
        Y < q ∧ Z < r ∧ r < q ∧ W ≤ s ∧ s < R
      let A_sp := A.filter fun a =>
        let q := lpf a; let r := lpf (a / q); let u := (a / q) / r
        Y < q ∧ Z < r ∧ r < q ∧ 1 ≤ u ∧ u < W
      let A_sm := A.filter fun a => n < (lpf a) * (lpf a) ∧ a / lpf a < R ∧ isSmooth Z (a / lpf a)
      have hcover : A ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A_sp ∪ A_sm := by
        intro a ha
        simp only [mem_union, A1, A2, A3, A4, A5, A_sp, A_sm, mem_filter]
        have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 ha)).1
        by_cases h1 : ∃ x y z, Y < x ∧ Y < y ∧ Y < z ∧ x * y * z = a
        · left; left; left; left; left; left; exact ⟨ha, h1⟩
        by_cases hsmY : isSmooth Y a
        · -- Not in A1 and Y-smooth ⇒ a ≤ Y^6!
          have hle : a ≤ Y ^ 6 := by
            by_contra hgt; push Not at hgt
            exact h1 (smooth_gt_pow6_three_factors (by omega) hsmY hgt)
          left; left; left; left; left; right; exact ⟨ha, hle⟩
        -- So a is NOT Y-smooth ⇒ q := lpf a > Y ≥ 4, hence a ≥ 2!
        have hqY : Y < lpf a := by
          by_contra hle; push Not at hle
          exact hsmY ((lpf_le_iff_isSmooth (by omega)).mp hle)
        have ha2 : 2 ≤ a := by
          by_contra hlt; push Not at hlt; have : a = 1 := by omega
          rw [this] at hqY; simp [lpf] at hqY; omega
        set q := lpf a
        set t := a / q
        have hq_pr : q.Prime := lpf_prime ha2
        have hqdvd : q ∣ a := lpf_dvd ha2
        have hqt : q * t = a := Nat.mul_div_cancel' hqdvd
        have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq_pr.pos
        by_cases htsmZ : isSmooth Z t
        · -- t is Z-smooth ⇒ t < R = Y^4 (else greedy_divisor gives d ∈ (Y, Y * Z] ⊆ (Y, Y^2] and q, d, t/d > Y!)
          have hR_eq : R = Y ^ 4 := rfl
          have htR : t < R := by
            by_contra hge; push Not at hge
            rw [hR_eq] at hge
            have hgt : Z * Y < t := by
              have hZY_le : Z * Y ≤ Y * Y := Nat.mul_le_mul_right Y hZY
              have hY2_lt : Y * Y < Y ^ 4 := by
                have : Y ^ 2 < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
                linarith [sq Y]
              omega
            obtain ⟨d, hd, hYd, hdle⟩ := greedy_divisor (by omega : 1 ≤ Z) (by omega : 1 ≤ Y) t htsmZ hgt
            have htd_gt : Y < t / d := by
              by_contra hle; push Not at hle
              have hmul : d * (t / d) = t := Nat.mul_div_cancel' hd
              have : d * (t / d) ≤ (Z * Y) * Y := Nat.mul_le_mul hdle hle
              have : (Z * Y) * Y ≤ Y ^ 3 := by
                have : Z * Y * Y ≤ Y * Y * Y := Nat.mul_le_mul_right Y (Nat.mul_le_mul_right Y hZY)
                linarith [pow_succ Y 2, sq Y]
              have : Y ^ 3 < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            exact h1 ⟨q, d, t / d, hqY, hYd, htd_gt, by
              calc q * d * (t / d) = q * (d * (t / d)) := by ring
                _ = q * t := by rw [Nat.mul_div_cancel' hd]
                _ = a := hqt⟩
          by_cases hqq : n < q * q
          · right; exact ⟨ha, hqq, htR, htsmZ⟩
          · left; left; left; left; right; exact ⟨ha, by omega, htR⟩
        · -- t is NOT Z-smooth ⇒ r := lpf t > Z, t ≥ 2, s := t / r ≥ 1
          have hrZ : Z < lpf t := by
            by_contra hle; push Not at hle
            exact htsmZ ((lpf_le_iff_isSmooth (by omega)).mp hle)
          have ht2 : 2 ≤ t := lpf_gt_one_imp_two_le (by omega)
          set r := lpf t
          set s := t / r
          have hr_pr : r.Prime := lpf_prime ht2
          have hrdvd : r ∣ t := lpf_dvd ht2
          have hrs : r * s = t := Nat.mul_div_cancel' hrdvd
          have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) hr_pr.pos
          have hr_le_q : r ≤ q := by
            have hr_mem : r ∈ a.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr_pr, hrdvd.trans ⟨q, by linarith⟩, by omega⟩
            have hne_pf : a.primeFactors.Nonempty := ⟨r, hr_mem⟩
            dsimp [q, lpf]; rw [dif_pos hne_pf]; exact Finset.le_max' _ _ hr_mem
          -- Show s < R = Y^4!
          have hR_eq : R = Y ^ 4 := rfl
          have hsR : s < R := by
            by_contra hge; push Not at hge
            rw [hR_eq] at hge
            by_cases hrY : Y < r
            · have hsY : Y < s := by
                have : Y < Y ^ 4 := by
                  calc Y = Y ^ 1 := (pow_one Y).symm
                    _ < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
                omega
              exact h1 ⟨q, r, s, hqY, hrY, hsY, by nlinarith⟩
            · push Not at hrY
              have hsm_s : isSmooth Y s := by
                intro p hp
                have hp_t : p ∈ t.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
                    (Nat.dvd_of_mem_primeFactors hp).trans ⟨r, by linarith⟩, by omega⟩
                have hp_le_r : p ≤ r := by
                  have hne_pf : t.primeFactors.Nonempty := ⟨p, hp_t⟩
                  dsimp [r, lpf]; rw [dif_pos hne_pf]; exact Finset.le_max' _ _ hp_t
                exact hp_le_r.trans hrY
              have hgt : Y * Y < s := by
                have : Y ^ 2 < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
                have : Y * Y = Y ^ 2 := (sq Y).symm
                omega
              obtain ⟨d, hd, hYd, hdle⟩ := greedy_divisor (by omega) (by omega) s hsm_s hgt
              have hsd_gt : Y < r * (s / d) := by
                have hsd1 : Y < s / d := by
                  by_contra hle; push Not at hle
                  have hmul : d * (s / d) = s := Nat.mul_div_cancel' hd
                  have : d * (s / d) ≤ (Y * Y) * Y := Nat.mul_le_mul hdle hle
                  have : (Y * Y) * Y = Y ^ 3 := by ring
                  have : Y ^ 3 < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
                  omega
                have hr1 : 1 ≤ r := hr_pr.one_lt.le
                exact hsd1.trans_le (Nat.le_mul_of_pos_left _ hr1)
              exact h1 ⟨q, d, r * (s / d), hqY, hYd, hsd_gt, by
                calc q * d * (r * (s / d)) = q * (r * (d * (s / d))) := by ring
                  _ = q * (r * s) := by rw [Nat.mul_div_cancel' hd]
                  _ = q * t := by rw [hrs]
                  _ = a := hqt⟩
          by_cases hrq : r = q
          · left; left; left; right; exact ⟨ha, ha2, hrq, hrq ▸ hsR⟩
          · have hr_lt_q : r < q := by omega
            by_cases hsW : W ≤ s
            · left; left; right; exact ⟨ha, hqY, hrZ, hr_lt_q, hsW, hsR⟩
            · left; right; exact ⟨ha, hqY, hrZ, hr_lt_q, hs1, by omega⟩
      -- Bound each of the 7 pieces
      have hcard_tot : A.card ≤ A1.card + A2.card + A3.card + A4.card + A5.card + A_sp.card + A_sm.card := by
        have h0 := card_le_card hcover
        have h1 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A_sp) A_sm
        have h2 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A_sp
        have h3 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
        have h4 := card_union_le (A1 ∪ A2 ∪ A3) A4
        have h5 := card_union_le (A1 ∪ A2) A3
        have h6 := card_union_le A1 A2
        omega
      have b1 := bound_A_3fac (by omega) hY4 hA
      have b2 : (A2.card : ℝ) ≤ (Y : ℝ) ^ 6 := by
        have hsub : A2 ⊆ Finset.Icc 1 (Y ^ 6) := fun a ha =>
          mem_Icc.mpr ⟨(mem_Icc.mp (hA.1 (mem_filter.mp ha).1)).1, (mem_filter.mp ha).2⟩
        have hle : A2.card ≤ Y ^ 6 := (card_le_card hsub).trans (by simp)
        exact_mod_cast hle
      obtain ⟨b3, b4⟩ := bound_A3_A4 (R := R) hA
      have b5 := bound_A_mid_s hn hW4 hWZ hZY h2R2 hZ_cheb hA
      have b6 := bound_A_sp (W := W) (Z := Z) (Y := Y) (by omega) (by omega) (by omega) hZY hA
      have b7 := bound_A_sm_and_lift (Z := Z) (R := R) (by omega) hR1 hRsq hA
      have b7R : (A_sm.card : ℝ) + ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Nat.primeCounting j - Nat.primeCounting (min j Z)) : ℕ) : ℝ) ≤
          (G n : ℝ) + (R : ℝ) ^ 4 := by exact_mod_cast b7
      have hcardR : (A.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) + (A4.card : ℝ) +
          (A5.card : ℝ) + (A_sp.card : ℝ) + (A_sm.card : ℝ) := by exact_mod_cast hcard_tot
      have herr_mul : err n * ((n : ℝ) / L) =
          48 * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) * (n : ℝ) / (Y : ℝ) ^ (1 / 4 : ℝ) +
          ((Y : ℝ) ^ 6) +
          2 * ((R : ℝ) * Real.sqrt (n : ℝ)) +
          120000 * ((n : ℝ) / L) / ((W : ℝ) / 2) ^ (1 / 4 : ℝ) *
            ((Nat.log 2 R + 1 : ℕ) : ℝ) * (Real.log ((Nat.log 2 n + 2 : ℕ) : ℝ) + 1) +
          1600 * (n : ℝ) / L ^ 2 +
          ((W : ℝ) ^ 2) * (400 * ((n : ℝ) / (L * Real.sqrt (Z : ℝ))) + 40 * Real.sqrt (n : ℝ)) +
          ((R : ℝ) ^ 4) := by
        dsimp [err, Y, Z, W, R, L]; exact div_mul_cancel₀ _ hden.ne'
      linarith
    -- Take sSup over a ∈ {...}: since the set is nonempty and bounded above by `n`, g 3 n is attained by some a!
    have hg_bdd : BddAbove {a : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
        ∀ m : ℕ, (factorPairs A m).card < 3} := ⟨n, fun _ ⟨A, hA, ha, _⟩ => ha ▸ (card_le_card hA).trans (by simp)⟩
    have hg_mem : g 3 n ∈ {a : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
        ∀ m : ℕ, (factorPairs A m).card < 3} := Nat.sSup_mem hg_ne hg_bdd
    linarith [hg_le (g 3 n) hg_mem]
  -- Step 3: Lower bound 0 ≤ (g 3 n : ℝ) - (G n : ℝ) from model_lower_bound!
  refine squeeze_zero' ?_ hupper herr_zero
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : (G n : ℝ) ≤ (g 3 n : ℝ) := by exact_mod_cast model_lower_bound n
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

end OMA.P_erdos_796_R1_H1

theorem OMA.solution : OMA.R_erdos_796_R1.H1 :=
  OMA.P_erdos_796_R1_H1.main
