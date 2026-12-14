import OMAReductions.R_oeis_a069137_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a069137.R1.H1.R1 of step oeis-a069137.R1.H1
-- Credit: @pankovpv

namespace OMA.R_oeis_a069137_R1_H1_R1

open scoped Classical

private lemma cube_mod_six (x : ℕ) : x ^ 3 ≡ x [MOD 6] := by
  change x ^ 3 % 6 = x % 6
  rw [Nat.pow_mod]
  have hlt : x % 6 < 6 := Nat.mod_lt x (by decide)
  interval_cases (x % 6) <;> rfl

private lemma zmod_cube_inj_of_mod_six_eq_five {p : ℕ} [hp : Fact p.Prime] (hp6 : p % 6 = 5)
    {x y : ZMod p} (h : x ^ 3 = y ^ 3) : x = y := by
  have hpow : ∀ z : ZMod p, z ^ (2 * p - 1) = z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hne : 2 * p - 1 ≠ 0 := by have := hp.out.two_le; omega
      exact zero_pow hne
    · have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz
      have hexp : 2 * p - 1 = (p - 1) * 2 + 1 := by have := hp.out.two_le; omega
      rw [hexp, pow_succ, pow_mul, hflt, one_pow, one_mul]
  have hdvd : 3 * ((2 * p - 1) / 3) = 2 * p - 1 := by omega
  calc x = x ^ (2 * p - 1) := (hpow x).symm
    _ = x ^ (3 * ((2 * p - 1) / 3)) := by rw [hdvd]
    _ = (x ^ 3) ^ ((2 * p - 1) / 3) := pow_mul x 3 _
    _ = (y ^ 3) ^ ((2 * p - 1) / 3) := by rw [h]
    _ = y ^ (3 * ((2 * p - 1) / 3)) := (pow_mul y 3 _).symm
    _ = y ^ (2 * p - 1) := by rw [hdvd]
    _ = y := hpow y

private lemma cube_mod_six_mul_prime_inj {p u a : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5)
    (h : u ^ 3 ≡ a ^ 3 [MOD 6 * p]) : u ≡ a [MOD 6 * p] := by
  have h6 : u ≡ a [MOD 6] := by
    have h6' : u ^ 3 ≡ a ^ 3 [MOD 6] := h.of_dvd (dvd_mul_right 6 p)
    exact (cube_mod_six u).symm.trans (h6'.trans (cube_mod_six a))
  have hp_mod : u ≡ a [MOD p] := by
    have hp' : u ^ 3 ≡ a ^ 3 [MOD p] := h.of_dvd (dvd_mul_left p 6)
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff] at hp' ⊢
    push_cast at hp'
    exact zmod_cube_inj_of_mod_six_eq_five hp6 hp'
  have hcop : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hp5 : p = 5 := by omega
    subst hp5
    norm_num at hd
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h6, hp_mod⟩

private lemma s_upper_bound {p M L s : ℕ}
    (hM_lo : 2 * p ^ 3 ≤ M) (hM_hi : M ≤ 11 * p ^ 3)
    (hL_ge : p ≤ L) (hL_min : ∀ k : ℕ, p ≤ k → 4 * M ≤ k ^ 3 + 24 * p ^ 3 → L ≤ k)
    (hs_lt : s < L + p / 2) :
    s ^ 3 + 3 * s * p ^ 2 ≤ 4 * M := by
  by_cases hLp : L = p
  · rw [hLp] at hs_lt
    have hs2 : 2 * s ≤ 3 * p := by omega
    have h1 : 8 * (s ^ 3 + 3 * s * p ^ 2) = (2 * s) ^ 3 + 12 * (2 * s) * p ^ 2 := by ring
    have h2 : (2 * s) ^ 3 ≤ (3 * p) ^ 3 := Nat.pow_le_pow_left hs2 3
    have h3 : (3 * p) ^ 3 + 12 * (3 * p) * p ^ 2 = 63 * p ^ 3 := by ring
    have h4 : 12 * (2 * s) * p ^ 2 ≤ 12 * (3 * p) * p ^ 2 :=
      Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 12 hs2)
    have h5 : 8 * (s ^ 3 + 3 * s * p ^ 2) ≤ 63 * p ^ 3 := by linarith
    omega
  · have hL_gt : p < L := lt_of_le_of_ne hL_ge (Ne.symm hLp)
    set u := L - 1
    have hu_ge : p ≤ u := by omega
    have hu_lt : u ^ 3 + 24 * p ^ 3 < 4 * M := by
      by_contra hge
      have := hL_min u hu_ge (not_lt.mp hge)
      omega
    have hu3 : u ^ 3 < 20 * p ^ 3 := by omega
    have hu_lin : 10 * u ≤ 28 * p := by
      by_contra hgt
      have h2 : (28 * p) ^ 3 ≤ (10 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h3 : (28 * p) ^ 3 = 21952 * p ^ 3 := by ring
      have h4 : (10 * u) ^ 3 = 1000 * u ^ 3 := by ring
      omega
    have hs_le : 2 * s ≤ 2 * u + p := by omega
    have hmul8 : 8 * (s ^ 3 + 3 * s * p ^ 2) ≤ (2 * u + p) ^ 3 + 12 * (2 * u + p) * p ^ 2 := by
      have h1 : 8 * (s ^ 3 + 3 * s * p ^ 2) = (2 * s) ^ 3 + 12 * (2 * s) * p ^ 2 := by ring
      have h2 : (2 * s) ^ 3 ≤ (2 * u + p) ^ 3 := Nat.pow_le_pow_left hs_le 3
      have h3 : 12 * (2 * s) * p ^ 2 ≤ 12 * (2 * u + p) * p ^ 2 :=
        Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 12 hs_le)
      linarith
    have hexpand : (2 * u + p) ^ 3 + 12 * (2 * u + p) * p ^ 2 =
        8 * u ^ 3 + 12 * u ^ 2 * p + 30 * u * p ^ 2 + 13 * p ^ 3 := by ring
    have hrem : 12 * u ^ 2 * p + 30 * u * p ^ 2 + 13 * p ^ 3 ≤ 192 * p ^ 3 := by
      have hu2_pow : (10 * u) ^ 2 ≤ (28 * p) ^ 2 := Nat.pow_le_pow_left hu_lin 2
      have hu2 : 100 * u ^ 2 ≤ 784 * p ^ 2 := by
        have e1 : (10 * u) ^ 2 = 100 * u ^ 2 := by ring
        have e2 : (28 * p) ^ 2 = 784 * p ^ 2 := by ring
        linarith
      have hA : 100 * (12 * u ^ 2 * p) ≤ 12 * 784 * p ^ 3 := by
        have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 12 hu2)
        have e1 : 12 * (100 * u ^ 2) * p = 100 * (12 * u ^ 2 * p) := by ring
        have e2 : 12 * (784 * p ^ 2) * p = 12 * 784 * p ^ 3 := by ring
        linarith
      have hB : 100 * (30 * u * p ^ 2) ≤ 300 * 28 * p ^ 3 := by
        have h := Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 300 hu_lin)
        have e1 : 300 * (10 * u) * p ^ 2 = 100 * (30 * u * p ^ 2) := by ring
        have e2 : 300 * (28 * p) * p ^ 2 = 300 * 28 * p ^ 3 := by ring
        linarith
      omega
    have hfin : 8 * (s ^ 3 + 3 * s * p ^ 2) ≤ 8 * (u ^ 3 + 24 * p ^ 3) := by linarith
    omega

/-- At least four primes congruent to 5 mod 6 lie in `[x, 4*x/3]` for all sufficiently large `x`. -/
def H1 : Prop :=
  ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    4 ≤ (Finset.filter (fun p => p.Prime ∧ p % 6 = 5) (Finset.Icc x (4 * x / 3))).card

/-- For every sufficiently large prime `p ≡ 5 (mod 6)` and `M` not divisible by `p`,
every interval `[L, L + p/2)` contains `s ≡ M (mod 6)` not divisible by `p`
such that `3 * s * (4 * M - s^3)` is a square in `ZMod p`. -/
def H2 : Prop :=
  ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime → p % 6 = 5 →
    ∀ M L : ℕ, ¬ p ∣ M →
      ∃ s : ℕ, L ≤ s ∧ s < L + p / 2 ∧ s % 6 = M % 6 ∧ ¬ p ∣ s ∧
        ∃ x : ZMod p, x ^ 2 = 3 * (s : ZMod p) * (4 * (M : ZMod p) - (s : ZMod p) ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a069137_R1.H1 := by
  rintro ⟨X₀, hH1⟩ ⟨P₀, hH2⟩
  set X1 := max (max X₀ P₀) 60
  refine ⟨15 * X1 ^ 3, fun n hn => ?_⟩
  have hex_x : ∃ x : ℕ, n ≤ 15 * x ^ 3 := ⟨n, by
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
    omega⟩
  set x := Nat.find hex_x
  have hx_ge_n : n ≤ 15 * x ^ 3 := Nat.find_spec hex_x
  have hx_gt_X1 : X1 < x := by
    by_contra hle
    have hx_le : x ≤ X1 := not_lt.mp hle
    have : 15 * x ^ 3 ≤ 15 * X1 ^ 3 := Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hx_le 3)
    omega
  have hx_ge_X0 : X₀ ≤ x := by omega
  have hx_ge_P0 : P₀ ≤ x := by omega
  have hx_ge_60 : 60 ≤ x := by omega
  have hx_min : 15 * (x - 1) ^ 3 < n := by
    have hlt : x - 1 < x := by omega
    exact not_le.mp (Nat.find_min hex_x hlt)
  set S := Finset.filter (fun p => p.Prime ∧ p % 6 = 5) (Finset.Icc x (4 * x / 3))
  have hS_card : 4 ≤ S.card := hH1 x hx_ge_X0
  have hn_pos : 0 < n := by omega
  obtain ⟨p, hpS, hp_ndvd⟩ : ∃ p ∈ S, ¬ p ∣ n := by
    by_contra hall
    push Not at hall
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS_card
    have hprod_dvd : (∏ q ∈ T, q) ∣ n :=
      Finset.prod_primes_dvd n (fun q hq => (Finset.mem_filter.mp (hTS hq)).2.1.prime)
        (fun q hq => hall q (hTS hq))
    have hprod_ge : x ^ 4 ≤ ∏ q ∈ T, q := by
      calc x ^ 4 = ∏ _q ∈ T, x := by rw [Finset.prod_const, hTcard]
        _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod' fun q hq =>
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTS hq)).1).1
    have hle : ∏ q ∈ T, q ≤ n := Nat.le_of_dvd hn_pos hprod_dvd
    have hx3_pos : 0 < x ^ 3 := pow_pos (by omega) 3
    have hgt : 15 * x ^ 3 < x ^ 4 := by
      have h1 : 16 * x ^ 3 ≤ x * x ^ 3 := Nat.mul_le_mul_right (x ^ 3) (by omega)
      have h2 : x * x ^ 3 = x ^ 4 := by ring
      omega
    omega
  have hp_mem := Finset.mem_filter.mp hpS
  have hp_icc := Finset.mem_Icc.mp hp_mem.1
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_mod6 : p % 6 = 5 := hp_mem.2.2
  have hp_ge_x : x ≤ p := hp_icc.1
  have hp_le_4x3 : 3 * p ≤ 4 * x := by omega
  have hn_le_15p3 : n ≤ 15 * p ^ 3 :=
    le_trans hx_ge_n (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hp_ge_x 3))
  have h6p3_le_n : 6 * p ^ 3 ≤ n := by
    have h1 : 27 * (6 * p ^ 3) = 6 * (3 * p) ^ 3 := by ring
    have h2 : (3 * p) ^ 3 ≤ (4 * x) ^ 3 := Nat.pow_le_pow_left hp_le_4x3 3
    have h3 : 6 * (4 * x) ^ 3 = 384 * x ^ 3 := by ring
    have h4 : 384 * x ^ 3 ≤ 27 * (15 * (x - 1) ^ 3) := by
      set y := x - 1
      have hxy : x = y + 1 := by omega
      have hy : 59 ≤ y := by omega
      rw [hxy]
      have hy2 : 59 * y ≤ y ^ 2 := by
        have := Nat.mul_le_mul_right y hy
        simpa [pow_two] using this
      have hy3 : 59 * y ^ 2 ≤ y ^ 3 := by
        have := Nat.mul_le_mul_right (y ^ 2) hy
        have e : y * y ^ 2 = y ^ 3 := by ring
        linarith
      have hexp : 384 * (y + 1) ^ 3 = 384 * y ^ 3 + 1152 * y ^ 2 + 1152 * y + 384 := by ring
      have h27 : 27 * (15 * y ^ 3) = 405 * y ^ 3 := by ring
      omega
    omega
  set M := n - 4 * p ^ 3
  have hM_lo : 2 * p ^ 3 ≤ M := by omega
  have hM_hi : M ≤ 11 * p ^ 3 := by omega
  have hp_ndvd_M : ¬ p ∣ M := by
    intro hdiv
    have hadd : n = M + 4 * p ^ 3 := by omega
    rw [hadd] at hp_ndvd
    exact hp_ndvd (dvd_add hdiv (dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) 4))
  have hex_L : ∃ k : ℕ, p ≤ k ∧ 4 * M ≤ k ^ 3 + 24 * p ^ 3 :=
    ⟨4 * M + p, by omega, by
      have h1 : 4 * M + p ≤ (4 * M + p) ^ 3 := Nat.le_self_pow (by decide) (4 * M + p)
      omega⟩
  set L := Nat.find hex_L
  have hL_spec := Nat.find_spec hex_L
  have hL_ge : p ≤ L := hL_spec.1
  have hL_lb : 4 * M ≤ L ^ 3 + 24 * p ^ 3 := hL_spec.2
  have hL_min : ∀ k : ℕ, p ≤ k → 4 * M ≤ k ^ 3 + 24 * p ^ 3 → L ≤ k :=
    fun k hk1 hk2 => Nat.find_min' hex_L ⟨hk1, hk2⟩
  obtain ⟨s, hs_ge, hs_lt, hs_mod6, hp_ndvd_s, z, hz⟩ :=
    hH2 p (le_trans hx_ge_P0 hp_ge_x) hp_prime hp_mod6 M L hp_ndvd_M
  have hs_ub : s ^ 3 + 3 * s * p ^ 2 ≤ 4 * M := s_upper_bound hM_lo hM_hi hL_ge hL_min hs_lt
  have hs_lb : 4 * M ≤ s ^ 3 + 24 * p ^ 3 :=
    le_trans hL_lb (Nat.add_le_add_right (Nat.pow_le_pow_left hs_ge 3) _)
  have hs_ge_p : p ≤ s := le_trans hL_ge hs_ge
  have : Fact p.Prime := ⟨hp_prime⟩
  have h3s_ne : (3 * (s : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h30
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
      have := Nat.le_of_dvd (by decide) hd
      omega
    · exact fun hs0 => hp_ndvd_s ((ZMod.natCast_eq_zero_iff s p).mp hs0)
  let y : ZMod p := z * (3 * (s : ZMod p))⁻¹
  have hy_sq : 3 * (s : ZMod p) * y ^ 2 = 4 * (M : ZMod p) - (s : ZMod p) ^ 3 := by
    have hcalc : 3 * (s : ZMod p) * y ^ 2 = z ^ 2 * (3 * (s : ZMod p))⁻¹ := by
      calc 3 * (s : ZMod p) * y ^ 2
          = z ^ 2 * ((3 * (s : ZMod p)) * (3 * (s : ZMod p))⁻¹) * (3 * (s : ZMod p))⁻¹ := by
            dsimp only [y]; ring
        _ = z ^ 2 * (3 * (s : ZMod p))⁻¹ := by rw [mul_inv_cancel₀ h3s_ne, mul_one]
    rw [hcalc, hz, mul_comm (3 * (s : ZMod p)), mul_assoc, mul_inv_cancel₀ h3s_ne, mul_one]
  set d0 := y.val
  have hd0_lt : d0 < p := ZMod.val_lt y
  set d := if d0 % 2 = s % 2 then d0 else p - d0
  have hd_le_p : d ≤ p := by
    dsimp only [d]; split_ifs <;> omega
  have hd_parity : d % 2 = s % 2 := by
    dsimp only [d]
    split_ifs with hpar
    · exact hpar
    · have hp_odd : p % 2 = 1 := by omega
      omega
  have hd_sq_mod : ((d : ZMod p) ^ 2) = y ^ 2 := by
    dsimp only [d]
    split_ifs with hpar
    · simp [d0]
    · have hcast : ((p - d0 : ℕ) : ZMod p) = -y := by
        rw [Nat.cast_sub hd0_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq]
  have hd_le_s : d ≤ s := le_trans hd_le_p hs_ge_p
  set v := (s + d) / 2
  set a := (s - d) / 2
  have hva_sum : v + a = s := by omega
  have hpoly : 4 * (v ^ 3 + a ^ 3) = s ^ 3 + 3 * s * d ^ 2 := by
    have h2v : 2 * v = s + d := by omega
    have h2a : 2 * a = s - d := by omega
    have h1 : 8 * (v ^ 3 + a ^ 3) = (2 * v) ^ 3 + (2 * a) ^ 3 := by ring
    have h2 : (2 * v) ^ 3 + (2 * a) ^ 3 = (s + d) ^ 3 + (s - d) ^ 3 := by rw [h2v, h2a]
    have h3 : (s + d) ^ 3 + (s - d) ^ 3 = 2 * (s ^ 3 + 3 * s * d ^ 2) := by
      zify [hd_le_s]
      ring
    linarith
  have hva_le_M : v ^ 3 + a ^ 3 ≤ M := by
    have h1 : s ^ 3 + 3 * s * d ^ 2 ≤ s ^ 3 + 3 * s * p ^ 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (3 * s) (Nat.pow_le_pow_left hd_le_p 2)) _
    omega
  have hM_le_va : M ≤ v ^ 3 + a ^ 3 + 6 * p ^ 3 := by
    have h1 : s ^ 3 ≤ 4 * (v ^ 3 + a ^ 3) := by omega
    omega
  have hva_mod_p : v ^ 3 + a ^ 3 ≡ M [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcast : (4 : ZMod p) * ((v ^ 3 + a ^ 3 : ℕ) : ZMod p) =
        (s : ZMod p) ^ 3 + 3 * (s : ZMod p) * (d : ZMod p) ^ 2 := by
      have h1 : ((4 * (v ^ 3 + a ^ 3) : ℕ) : ZMod p) = ((s ^ 3 + 3 * s * d ^ 2 : ℕ) : ZMod p) :=
        congrArg Nat.cast hpoly
      push_cast at h1
      simpa [mul_assoc] using h1
    have h4 : (4 : ZMod p) * ((v ^ 3 + a ^ 3 : ℕ) : ZMod p) = (4 : ZMod p) * (M : ZMod p) := by
      rw [hcast, hd_sq_mod, hy_sq]
      ring
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h40
      have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h40)
      have := Nat.le_of_dvd (by decide) hd
      omega
    exact mul_left_cancel₀ h4ne h4
  have hva_mod_6 : v ^ 3 + a ^ 3 ≡ M [MOD 6] := by
    have h1 : v ^ 3 + a ^ 3 ≡ v + a [MOD 6] := (cube_mod_six v).add (cube_mod_six a)
    rw [hva_sum] at h1
    exact h1.trans hs_mod6
  have hcop6p : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm]
    refine hp_prime.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hp5 : p = 5 := by omega
    subst hp5
    norm_num at hd
  have hva_mod_6p : v ^ 3 + a ^ 3 ≡ M [MOD 6 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop6p).mp ⟨hva_mod_6, hva_mod_p⟩
  refine ⟨p, v, hp_prime, hp_mod6, by omega, ?_⟩
  dsimp only
  intro u hu_lt hu_mod
  set R := n - (4 * p ^ 3 + v ^ 3)
  have hR_eq : R = M - v ^ 3 := by omega
  have ha_le_R : a ^ 3 ≤ R := by omega
  have hR_le_a : R ≤ a ^ 3 + 6 * p ^ 3 := by omega
  have ha_mod_R : a ^ 3 ≡ R [MOD 6 * p] := by
    have hadd : v ^ 3 + R = M := by omega
    have h1 : v ^ 3 + a ^ 3 ≡ v ^ 3 + R [MOD 6 * p] := by rw [hadd]; exact hva_mod_6p
    exact Nat.ModEq.add_left_cancel' (v ^ 3) h1
  have hu_eq_a_mod : u ≡ a [MOD 6 * p] :=
    cube_mod_six_mul_prime_inj hp_prime hp_mod6 (hu_mod.trans ha_mod_R.symm)
  have hu_eq : u = a % (6 * p) := by
    change u % (6 * p) = a % (6 * p) at hu_eq_a_mod
    rwa [Nat.mod_eq_of_lt hu_lt] at hu_eq_a_mod
  refine ⟨a / (6 * p), ?_⟩
  have ha_decomp : u + 6 * p * (a / (6 * p)) = a := by
    rw [hu_eq, add_comm]
    exact Nat.div_add_mod a (6 * p)
  simpa only [ha_decomp] using And.intro ha_le_R hR_le_a

end OMA.R_oeis_a069137_R1_H1_R1
