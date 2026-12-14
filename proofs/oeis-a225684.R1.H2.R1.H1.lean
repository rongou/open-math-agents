import OMAReductions.R_oeis_a225684_R1_H2_R1
import Mathlib

-- Proof of oeis-a225684.R1.H2.R1.H1:
-- No odd square with exactly four distinct prime factors is quasi-perfect.

namespace OMA.Proof_oeis_a225684_R1_H2_R1_H1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def gSum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | s, k + 1 => s * gSum s k + 1

private def sVal (p a : ℕ) : ℕ :=
  (p ^ (2 * a + 1) - 1) / (p - 1)

private theorem gSum_mul_sub (s k : ℕ) (hs : 1 ≤ s) :
    gSum s k * (s - 1) = s ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    simp [gSum]
  | succ k ih =>
    have h1 : 1 ≤ s ^ (k + 1) := Nat.one_le_pow (k + 1) s (by omega)
    have h2 : s ≤ s * s ^ (k + 1) := Nat.le_mul_of_pos_right s h1
    change (s * gSum s k + 1) * (s - 1) = s ^ (k + 2) - 1
    calc
      (s * gSum s k + 1) * (s - 1) = s * (gSum s k * (s - 1)) + (s - 1) := by ring
      _ = s * (s ^ (k + 1) - 1) + (s - 1) := by rw [ih]
      _ = s * s ^ (k + 1) - s + (s - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = s * s ^ (k + 1) - 1 := by omega
      _ = s ^ (k + 2) - 1 := by rw [pow_succ' s (k + 1)]

private theorem sVal_eq_gSum (p a : ℕ) (hp : 2 ≤ p) :
    sVal p a = gSum p (2 * a) := by
  unfold sVal
  rw [← gSum_mul_sub p (2 * a) (by omega)]
  exact Nat.mul_div_cancel (gSum p (2 * a)) (by omega)

private theorem sVal_mul_sub (p a : ℕ) (hp : 2 ≤ p) :
    sVal p a * (p - 1) = p ^ (2 * a + 1) - 1 := by
  rw [sVal_eq_gSum p a hp]
  exact gSum_mul_sub p (2 * a) (by omega)

private theorem sigma_eq_sVal (p a : ℕ) (hp : p.Prime) :
    σ 1 (p ^ (2 * a)) = sVal p a := by
  have h1 := OMA.R_oeis_a225684_R1_H2_R1.sigma_pp_mul p (2 * a) hp
  have h2 := sVal_mul_sub p a hp.two_le
  have h2z : (sVal p a : ℤ) * ((p : ℤ) - 1) = (p : ℤ) * (p : ℤ) ^ (2 * a) - 1 := by
    have hge : 1 ≤ p ^ (2 * a + 1) := Nat.one_le_pow _ p (by have := hp.two_le; omega)
    have hcast := congrArg (fun t : ℕ => (t : ℤ)) h2
    rw [Nat.cast_mul, Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_sub hge,
      Nat.cast_pow, Nat.cast_one, pow_succ'] at hcast
    exact hcast
  have hne : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  have heq : (σ 1 (p ^ (2 * a)) : ℤ) = (sVal p a : ℤ) :=
    mul_right_cancel₀ hne (h1.trans h2z.symm)
  exact_mod_cast heq

private theorem sVal_mono_exp {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    sVal p a * p ^ (2 * b) ≤ sVal p b * p ^ (2 * a) := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p - 1)
  have h1 := sVal_mul_sub p a hp
  have h2 := sVal_mul_sub p b hp
  have hle : p ^ (2 * a) ≤ p ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  have lhs : sVal p a * p ^ (2 * b) * (p - 1) = p ^ (2 * a + 2 * b + 1) - p ^ (2 * b) := by
    calc
      sVal p a * p ^ (2 * b) * (p - 1) = (sVal p a * (p - 1)) * p ^ (2 * b) := by ring
      _ = (p ^ (2 * a + 1) - 1) * p ^ (2 * b) := by rw [h1]
      _ = p ^ (2 * a + 1) * p ^ (2 * b) - 1 * p ^ (2 * b) := Nat.mul_sub_right_distrib ..
      _ = p ^ (2 * a + 2 * b + 1) - p ^ (2 * b) := by
        rw [one_mul, ← pow_add, show 2 * a + 1 + 2 * b = 2 * a + 2 * b + 1 by omega]
  have rhs : sVal p b * p ^ (2 * a) * (p - 1) = p ^ (2 * a + 2 * b + 1) - p ^ (2 * a) := by
    calc
      sVal p b * p ^ (2 * a) * (p - 1) = (sVal p b * (p - 1)) * p ^ (2 * a) := by ring
      _ = (p ^ (2 * b + 1) - 1) * p ^ (2 * a) := by rw [h2]
      _ = p ^ (2 * b + 1) * p ^ (2 * a) - 1 * p ^ (2 * a) := Nat.mul_sub_right_distrib ..
      _ = p ^ (2 * a + 2 * b + 1) - p ^ (2 * a) := by
        rw [one_mul, ← pow_add, show 2 * b + 1 + 2 * a = 2 * a + 2 * b + 1 by omega]
  rw [lhs, rhs]
  exact Nat.sub_le_sub_left hle _

private theorem gSum_anti_base {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (k : ℕ) :
    gSum s₂ k * s₁ ^ k ≤ gSum s₁ k * s₂ ^ k := by
  induction k with
  | zero => simp [gSum]
  | succ k ih =>
    have hpow : s₁ ^ (k + 1) ≤ s₂ ^ (k + 1) := Nat.pow_le_pow_left h12 (k + 1)
    have hmul : s₁ * s₂ * (gSum s₂ k * s₁ ^ k) ≤ s₁ * s₂ * (gSum s₁ k * s₂ ^ k) :=
      Nat.mul_le_mul_left (s₁ * s₂) ih
    have lhs : gSum s₂ (k + 1) * s₁ ^ (k + 1) = s₁ * s₂ * (gSum s₂ k * s₁ ^ k) + s₁ ^ (k + 1) := by
      change (s₂ * gSum s₂ k + 1) * s₁ ^ (k + 1) = _
      rw [pow_succ']
      ring
    have rhs : gSum s₁ (k + 1) * s₂ ^ (k + 1) = s₁ * s₂ * (gSum s₁ k * s₂ ^ k) + s₂ ^ (k + 1) := by
      change (s₁ * gSum s₁ k + 1) * s₂ ^ (k + 1) = _
      rw [pow_succ']
      ring
    rw [lhs, rhs]
    exact Nat.add_le_add hmul hpow

private theorem sVal_anti_base {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (h12 : s₁ ≤ s₂) (m : ℕ) :
    sVal s₂ m * s₁ ^ (2 * m) ≤ sVal s₁ m * s₂ ^ (2 * m) := by
  rw [sVal_eq_gSum s₂ m (by omega), sVal_eq_gSum s₁ m hs₁]
  exact gSum_anti_base h12 (2 * m)

private theorem sVal_lt_ratio {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    sVal p a * (p - 1) < p * p ^ (2 * a) := by
  rw [sVal_mul_sub p a hp, pow_succ']
  have hpos : 1 ≤ p * p ^ (2 * a) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  omega

private theorem sVal_gt_pow {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    p ^ (2 * a) < sVal p a := by
  have h1 : 2 ≤ p ^ (2 * a) := by
    calc
      2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ (2 * a) * (p - 1) = p ^ (2 * a + 1) - p ^ (2 * a) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
  have h3 : p ^ (2 * a) ≤ p ^ (2 * a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : p ^ (2 * a) * (p - 1) < sVal p a * (p - 1) := by
    rw [h2, sVal_mul_sub p a hp]
    omega
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem ratio_anti {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (h12 : s₁ ≤ s₂) :
    s₂ * (s₁ - 1) ≤ s₁ * (s₂ - 1) := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one]
  have h1 : s₂ ≤ s₂ * s₁ := Nat.le_mul_of_pos_right s₂ (by omega)
  have h2 : s₁ ≤ s₁ * s₂ := Nat.le_mul_of_pos_right s₁ (by omega)
  have h3 : s₂ * s₁ = s₁ * s₂ := mul_comm s₂ s₁
  omega

private theorem mul_le_mul4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℕ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private theorem mul_lt_mul_nat {a b c d : ℕ} (h1 : a < b) (h2 : c < d) :
    a * c < b * d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right c (le_of_lt h1))
    (Nat.mul_lt_mul_of_pos_left h2 (Nat.lt_of_le_of_lt (Nat.zero_le a) h1))

private inductive Idx where
  | i0 | i1 | i2 | i3

private inductive Cert where
  | np (d : ℕ)
  | cp (idx : Idx) (g : ℕ)
  | lb
  | ub
  | ss (mid : ℕ) (lo hi : Cert)
  | se (idx : Idx) (eqC geC : Cert)

private def checkCert : Cert → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool
  | .np d, _, _, _, sLo, sHi, _, _, _, _, _, _, _, _ =>
      (sHi != 0) && (sLo == sHi) && Nat.ble 2 d && Nat.ble (d + 1) sLo && (sLo % d == 0)
  | .cp idx g, p, q, r, sLo, sHi, m0, m1, m2, m3, f0, f1, f2, f3 =>
      let gOk := (g == p) || (g == q) || (g == r) || ((sHi != 0) && (sLo == sHi) && (g == sLo))
      let vOk := match idx with
        | .i0 => f0 && (sVal p m0 % g == 0)
        | .i1 => f1 && (sVal q m1 % g == 0)
        | .i2 => f2 && (sVal r m2 % g == 0)
        | .i3 => f3 && (sHi != 0) && (sLo == sHi) && (sVal sLo m3 % g == 0)
      gOk && vOk
  | .lb, p, q, r, sLo, 0, m0, m1, m2, m3, _, _, _, _ =>
      let P0 := p ^ (2 * m0) * q ^ (2 * m1) * r ^ (2 * m2)
      let S0 := sVal p m0 * sVal q m1 * sVal r m2
      let sLoPow := sLo ^ (2 * m3)
      Nat.ble (2 * P0 * sLoPow + 1) (S0 * sLoPow)
  | .lb, p, q, r, sLo, sHi' + 1, m0, m1, m2, m3, _, _, _, _ =>
      let sHi := sHi' + 1
      let P0 := p ^ (2 * m0) * q ^ (2 * m1) * r ^ (2 * m2)
      let S0 := sVal p m0 * sVal q m1 * sVal r m2
      let sLoPow := sLo ^ (2 * m3)
      let sHiPow := sHi ^ (2 * m3)
      Nat.ble ((2 * P0 * sLoPow + 1) * sHiPow + 1) (S0 * sVal sHi m3 * sLoPow)
  | .ub, p, q, r, sLo, _, m0, m1, m2, m3, f0, f1, f2, f3 =>
      let n0 := if f0 then sVal p m0 else p
      let d0 := if f0 then p ^ (2 * m0) else p - 1
      let n1 := if f1 then sVal q m1 else q
      let d1 := if f1 then q ^ (2 * m1) else q - 1
      let n2 := if f2 then sVal r m2 else r
      let d2 := if f2 then r ^ (2 * m2) else r - 1
      let n3 := if f3 then sVal sLo m3 else sLo
      let d3 := if f3 then sLo ^ (2 * m3) else sLo - 1
      Nat.ble (n0 * n1 * n2 * n3) (2 * (d0 * d1 * d2 * d3))
  | .ss mid lo hi, p, q, r, sLo, sHi, m0, m1, m2, m3, f0, f1, f2, f3 =>
      Nat.ble sLo mid && ((sHi == 0) || Nat.ble (mid + 1) sHi) &&
        checkCert lo p q r sLo mid m0 m1 m2 m3 f0 f1 f2 f3 &&
        checkCert hi p q r (mid + 1) sHi m0 m1 m2 m3 f0 f1 f2 f3
  | .se idx eqC geC, p, q, r, sLo, sHi, m0, m1, m2, m3, f0, f1, f2, f3 =>
      match idx with
      | .i0 =>
          checkCert eqC p q r sLo sHi m0 m1 m2 m3 true f1 f2 f3 &&
          checkCert geC p q r sLo sHi (m0 + 1) m1 m2 m3 f0 f1 f2 f3
      | .i1 =>
          checkCert eqC p q r sLo sHi m0 m1 m2 m3 f0 true f2 f3 &&
          checkCert geC p q r sLo sHi m0 (m1 + 1) m2 m3 f0 f1 f2 f3
      | .i2 =>
          checkCert eqC p q r sLo sHi m0 m1 m2 m3 f0 f1 true f3 &&
          checkCert geC p q r sLo sHi m0 m1 (m2 + 1) m3 f0 f1 f2 f3
      | .i3 =>
          checkCert eqC p q r sLo sHi m0 m1 m2 m3 f0 f1 f2 true &&
          checkCert geC p q r sLo sHi m0 m1 m2 (m3 + 1) f0 f1 f2 f3

private theorem checkCert_sound
    (cert : Cert) {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hEq : sVal p a * sVal q b * sVal r c * sVal s d =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)) + 1) :
    ∀ {sLo sHi m0 m1 m2 m3 : ℕ} {f0 f1 f2 f3 : Bool},
      2 ≤ sLo → sLo ≤ s → (sHi ≠ 0 → s ≤ sHi) →
      1 ≤ m0 → 1 ≤ m1 → 1 ≤ m2 → 1 ≤ m3 →
      m0 ≤ a → m1 ≤ b → m2 ≤ c → m3 ≤ d →
      (f0 = true → a = m0) → (f1 = true → b = m1) →
      (f2 = true → c = m2) → (f3 = true → d = m3) →
      checkCert cert p q r sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 = true → False := by
  induction cert with
  | np dv =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 _ hsLo hsHi _ _ _ _ _ _ _ _ _ _ _ _ hC
    simp only [checkCert, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Nat.ble_eq] at hC
    obtain ⟨⟨⟨⟨hHi0, hEqS⟩, hdv2⟩, hdvLt⟩, hmod⟩ := hC
    have hsEq : s = sLo := by have := hsHi hHi0; omega
    have hdvd : dv ∣ s := by rw [hsEq]; exact Nat.dvd_of_mod_eq_zero hmod
    rcases hs.eq_one_or_self_of_dvd dv hdvd with h1 | hself <;> omega
  | cp idx g =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 _ hsLo hsHi hm0 hm1 hm2 hm3 ha hb hc hd hf0 hf1 hf2 hf3 hC
    simp only [checkCert, Bool.and_eq_true] at hC
    obtain ⟨hgOk, hvOk⟩ := hC
    set K := p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)
    set S := sVal p a * sVal q b * sVal r c * sVal s d
    have hnot : g.Prime → g ∣ K → g ∣ S → False := by
      intro hg hgk hgs
      rw [hEq] at hgs
      have h1 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hgk 2)).mp hgs
      exact hg.not_dvd_one h1
    have hgp : g.Prime ∧ g ∣ K := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hgOk
      rcases hgOk with ((hg | hg) | hg) | ⟨⟨hHi0, hEqS⟩, hg⟩ <;> subst g
      · exact ⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self p (by omega)) _) _) _⟩
      · exact ⟨hq, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self q (by omega)) _) _) _⟩
      · exact ⟨hr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _) _⟩
      · have hsEq : s = sLo := by have := hsHi hHi0; omega
        rw [← hsEq]
        exact ⟨hs, dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) _⟩
    have hgs : g ∣ S := by
      cases idx
      · simp only [Bool.and_eq_true, beq_iff_eq] at hvOk
        have hdiv : g ∣ sVal p a := by rw [hf0 hvOk.1]; exact Nat.dvd_of_mod_eq_zero hvOk.2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) _
      · simp only [Bool.and_eq_true, beq_iff_eq] at hvOk
        have hdiv : g ∣ sVal q b := by rw [hf1 hvOk.1]; exact Nat.dvd_of_mod_eq_zero hvOk.2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _) _
      · simp only [Bool.and_eq_true, beq_iff_eq] at hvOk
        have hdiv : g ∣ sVal r c := by rw [hf2 hvOk.1]; exact Nat.dvd_of_mod_eq_zero hvOk.2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _
      · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hvOk
        obtain ⟨⟨⟨hf3t, hHi0⟩, hEqS⟩, hmod⟩ := hvOk
        have hsEq : s = sLo := by have := hsHi hHi0; omega
        have hdiv : g ∣ sVal s d := by
          rw [hsEq, hf3 hf3t]; exact Nat.dvd_of_mod_eq_zero hmod
        exact dvd_mul_of_dvd_right hdiv _
    exact hnot hgp.1 hgp.2 hgs
  | lb =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha hb hc hd _ _ _ _ hC
    set K := p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)
    set S := sVal p a * sVal q b * sVal r c * sVal s d
    set P0 := p ^ (2 * m0) * q ^ (2 * m1) * r ^ (2 * m2)
    set S0 := sVal p m0 * sVal q m1 * sVal r m2
    set sLoPow := sLo ^ (2 * m3)
    have hKge : P0 * sLoPow ≤ K := by
      have h1 : p ^ (2 * m0) ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : q ^ (2 * m1) ≤ q ^ (2 * b) := Nat.pow_le_pow_right hq.pos (by omega)
      have h3 : r ^ (2 * m2) ≤ r ^ (2 * c) := Nat.pow_le_pow_right hr.pos (by omega)
      have h4 : sLo ^ (2 * m3) ≤ s ^ (2 * d) :=
        (Nat.pow_le_pow_left hsLo (2 * m3)).trans (Nat.pow_le_pow_right hs.pos (by omega))
      exact mul_le_mul4 h1 h2 h3 h4
    have hpM := sVal_mono_exp hp.two_le ha
    have hqM := sVal_mono_exp hq.two_le hb
    have hrM := sVal_mono_exp hr.two_le hc
    have h3 : S0 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) ≤
        (sVal p a * sVal q b * sVal r c) * P0 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hpM hqM) hrM
      calc
        S0 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c))
            = (sVal p m0 * p ^ (2 * a)) * (sVal q m1 * q ^ (2 * b)) * (sVal r m2 * r ^ (2 * c)) := by ring
        _ ≤ (sVal p a * p ^ (2 * m0)) * (sVal q b * q ^ (2 * m1)) * (sVal r c * r ^ (2 * m2)) := hm
        _ = (sVal p a * sVal q b * sVal r c) * P0 := by ring
    have hsLoPos : 0 < sLoPow := Nat.pow_pos (by omega)
    cases sHi with
    | zero =>
      simp only [checkCert, Nat.ble_eq] at hC
      have hsM : s ^ (2 * d) < sVal s d := sVal_gt_pow hs.two_le (by omega)
      have hpos3 : 0 < sVal p a * sVal q b * sVal r c := by
        have hpa : 0 < sVal p a := Nat.lt_of_le_of_lt (Nat.zero_le _) (sVal_gt_pow hp.two_le (by omega))
        have hqb : 0 < sVal q b := Nat.lt_of_le_of_lt (Nat.zero_le _) (sVal_gt_pow hq.two_le (by omega))
        have hrc : 0 < sVal r c := Nat.lt_of_le_of_lt (Nat.zero_le _) (sVal_gt_pow hr.two_le (by omega))
        positivity
      have hP0pos : 0 < P0 := by
        have : 0 < p ^ (2 * m0) := Nat.pow_pos hp.pos
        have : 0 < q ^ (2 * m1) := Nat.pow_pos hq.pos
        have : 0 < r ^ (2 * m2) := Nat.pow_pos hr.pos
        positivity
      have hSK : S0 * K < S * P0 := by
        have hmul1 : S0 * K ≤ (sVal p a * sVal q b * sVal r c) * P0 * s ^ (2 * d) := by
          calc
            S0 * K = S0 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) * s ^ (2 * d) := by ring
            _ ≤ (sVal p a * sVal q b * sVal r c) * P0 * s ^ (2 * d) := Nat.mul_le_mul_right _ h3
        have hmul2 : (sVal p a * sVal q b * sVal r c) * P0 * s ^ (2 * d) < S * P0 := by
          have hlt := Nat.mul_lt_mul_of_pos_left hsM (Nat.mul_pos hpos3 hP0pos)
          calc
            (sVal p a * sVal q b * sVal r c) * P0 * s ^ (2 * d)
                < (sVal p a * sVal q b * sVal r c) * P0 * sVal s d := hlt
            _ = S * P0 := by ring
        exact lt_of_le_of_lt hmul1 hmul2
      have hstep : (2 * K + 1) * P0 * sLoPow ≤ S0 * K * sLoPow := by
        have hm := Nat.mul_le_mul_right K hC
        calc
          (2 * K + 1) * P0 * sLoPow = 2 * P0 * sLoPow * K + P0 * sLoPow := by ring
          _ ≤ 2 * P0 * sLoPow * K + K := Nat.add_le_add_left hKge _
          _ = (2 * P0 * sLoPow + 1) * K := by ring
          _ ≤ S0 * sLoPow * K := hm
          _ = S0 * K * sLoPow := by ring
      have hstep2 : (2 * K + 1) * P0 ≤ S0 * K := Nat.le_of_mul_le_mul_right hstep hsLoPos
      rw [hEq] at hSK
      omega
    | succ sHi' =>
      simp only [checkCert, Nat.ble_eq] at hC
      set sHiPow := (sHi' + 1) ^ (2 * m3)
      have hsLe : s ≤ sHi' + 1 := hsHi (Nat.succ_ne_zero sHi')
      have hsM1 := sVal_mono_exp hs.two_le hd
      have hsM2 := sVal_anti_base hs.two_le hsLe m3
      have hsM : sVal (sHi' + 1) m3 * s ^ (2 * d) ≤ sVal s d * sHiPow := by
        have hsp : 0 < s ^ (2 * m3) := Nat.pow_pos hs.pos
        apply Nat.le_of_mul_le_mul_right _ hsp
        calc
          sVal (sHi' + 1) m3 * s ^ (2 * d) * s ^ (2 * m3)
              = (sVal (sHi' + 1) m3 * s ^ (2 * m3)) * s ^ (2 * d) := by ring
          _ ≤ (sVal s m3 * sHiPow) * s ^ (2 * d) := Nat.mul_le_mul_right _ hsM2
          _ = (sVal s m3 * s ^ (2 * d)) * sHiPow := by ring
          _ ≤ (sVal s d * s ^ (2 * m3)) * sHiPow := Nat.mul_le_mul_right _ hsM1
          _ = sVal s d * sHiPow * s ^ (2 * m3) := by ring
      have hSK : S0 * sVal (sHi' + 1) m3 * K ≤ S * P0 * sHiPow := by
        have hm := Nat.mul_le_mul h3 hsM
        calc
          S0 * sVal (sHi' + 1) m3 * K
              = (S0 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c))) * (sVal (sHi' + 1) m3 * s ^ (2 * d)) := by ring
          _ ≤ ((sVal p a * sVal q b * sVal r c) * P0) * (sVal s d * sHiPow) := hm
          _ = S * P0 * sHiPow := by ring
      have hKpos : 0 < K := by
        have : 0 < p ^ (2 * a) := Nat.pow_pos hp.pos
        have : 0 < q ^ (2 * b) := Nat.pow_pos hq.pos
        have : 0 < r ^ (2 * c) := Nat.pow_pos hr.pos
        have : 0 < s ^ (2 * d) := Nat.pow_pos hs.pos
        positivity
      have hstep : (2 * K + 1) * P0 * sHiPow * sLoPow < S0 * sVal (sHi' + 1) m3 * K * sLoPow := by
        have hm := Nat.mul_le_mul_right K hC
        have h1 : P0 * sLoPow * sHiPow ≤ K * sHiPow := Nat.mul_le_mul_right sHiPow hKge
        have hcalc : (2 * K + 1) * P0 * sHiPow * sLoPow + 1 ≤
            ((2 * P0 * sLoPow + 1) * sHiPow + 1) * K := by
          calc
            (2 * K + 1) * P0 * sHiPow * sLoPow + 1
                = 2 * P0 * sLoPow * sHiPow * K + P0 * sLoPow * sHiPow + 1 := by ring
            _ ≤ 2 * P0 * sLoPow * sHiPow * K + K * sHiPow + K :=
                Nat.add_le_add (Nat.add_le_add_left h1 _) hKpos
            _ = ((2 * P0 * sLoPow + 1) * sHiPow + 1) * K := by ring
        have hfinal : (2 * K + 1) * P0 * sHiPow * sLoPow + 1 ≤
            S0 * sVal (sHi' + 1) m3 * K * sLoPow := by
          calc
            (2 * K + 1) * P0 * sHiPow * sLoPow + 1
                ≤ ((2 * P0 * sLoPow + 1) * sHiPow + 1) * K := hcalc
            _ ≤ S0 * sVal (sHi' + 1) m3 * sLoPow * K := hm
            _ = S0 * sVal (sHi' + 1) m3 * K * sLoPow := by ring
        omega
      have hstep2 : (2 * K + 1) * P0 * sHiPow < S0 * sVal (sHi' + 1) m3 * K :=
        Nat.lt_of_mul_lt_mul_right hstep
      rw [hEq] at hSK
      omega
  | ub =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 hsLo2 hsLo _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hC
    simp only [checkCert, Nat.ble_eq] at hC
    set n0 := if f0 then sVal p m0 else p
    set d0 := if f0 then p ^ (2 * m0) else p - 1
    set n1 := if f1 then sVal q m1 else q
    set d1 := if f1 then q ^ (2 * m1) else q - 1
    set n2 := if f2 then sVal r m2 else r
    set d2 := if f2 then r ^ (2 * m2) else r - 1
    set n3 := if f3 then sVal sLo m3 else sLo
    set d3 := if f3 then sLo ^ (2 * m3) else sLo - 1
    have h0 : sVal p a * d0 ≤ n0 * p ^ (2 * a) ∧ 0 < d0 := by
      cases f0
      · exact ⟨le_of_lt (sVal_lt_ratio hp.two_le a), Nat.sub_pos_of_lt hp.one_lt⟩
      · rw [hf0 rfl]; exact ⟨le_rfl, Nat.pow_pos hp.pos⟩
    have h1 : sVal q b * d1 ≤ n1 * q ^ (2 * b) ∧ 0 < d1 := by
      cases f1
      · exact ⟨le_of_lt (sVal_lt_ratio hq.two_le b), Nat.sub_pos_of_lt hq.one_lt⟩
      · rw [hf1 rfl]; exact ⟨le_rfl, Nat.pow_pos hq.pos⟩
    have h2 : sVal r c * d2 ≤ n2 * r ^ (2 * c) ∧ 0 < d2 := by
      cases f2
      · exact ⟨le_of_lt (sVal_lt_ratio hr.two_le c), Nat.sub_pos_of_lt hr.one_lt⟩
      · rw [hf2 rfl]; exact ⟨le_rfl, Nat.pow_pos hr.pos⟩
    have h3 : sVal s d * d3 ≤ n3 * s ^ (2 * d) ∧ 0 < d3 := by
      cases f3
      · refine ⟨?_, Nat.sub_pos_of_lt (by omega : 1 < sLo)⟩
        apply Nat.le_of_mul_le_mul_right _ (by have := hs.two_le; omega : 0 < s - 1)
        have hu1 := le_of_lt (sVal_lt_ratio hs.two_le d)
        have hu2 := ratio_anti hsLo2 hsLo
        calc
          sVal s d * (sLo - 1) * (s - 1) = (sVal s d * (s - 1)) * (sLo - 1) := by ring
          _ ≤ (s * s ^ (2 * d)) * (sLo - 1) := Nat.mul_le_mul_right _ hu1
          _ = (s * (sLo - 1)) * s ^ (2 * d) := by ring
          _ ≤ (sLo * (s - 1)) * s ^ (2 * d) := Nat.mul_le_mul_right _ hu2
          _ = sLo * s ^ (2 * d) * (s - 1) := by ring
      · rw [hf3 rfl]
        exact ⟨sVal_anti_base hsLo2 hsLo m3, Nat.pow_pos (by omega : 0 < sLo)⟩
    set K := p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)
    set S := sVal p a * sVal q b * sVal r c * sVal s d
    set D := d0 * d1 * d2 * d3
    have hDpos : 0 < D := by
      have := h0.2; have := h1.2; have := h2.2; have := h3.2; positivity
    have hprod : S * D ≤ (n0 * n1 * n2 * n3) * K := by
      have hm := mul_le_mul4 h0.1 h1.1 h2.1 h3.1
      calc
        S * D = (sVal p a * d0) * (sVal q b * d1) * (sVal r c * d2) * (sVal s d * d3) := by ring
        _ ≤ (n0 * p ^ (2 * a)) * (n1 * q ^ (2 * b)) * (n2 * r ^ (2 * c)) * (n3 * s ^ (2 * d)) := hm
        _ = (n0 * n1 * n2 * n3) * K := by ring
    have hle : S * D ≤ 2 * D * K := hprod.trans (Nat.mul_le_mul_right K hC)
    rw [hEq] at hle
    nlinarith [hDpos]
  | ss mid lo hi ihLo ihHi =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha hb hc hd hf0 hf1 hf2 hf3 hC
    simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hC
    obtain ⟨⟨⟨hmidLo, _⟩, hLo⟩, hHi⟩ := hC
    rcases le_or_gt s mid with hle | hgt
    · exact ihLo hsLo2 hsLo (fun _ => hle) hm0 hm1 hm2 hm3 ha hb hc hd hf0 hf1 hf2 hf3 hLo
    · exact ihHi (by omega) (by omega) hsHi hm0 hm1 hm2 hm3 ha hb hc hd hf0 hf1 hf2 hf3 hHi
  | se idx eqC geC ihEq ihGe =>
    intro sLo sHi m0 m1 m2 m3 f0 f1 f2 f3 hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha hb hc hd hf0 hf1 hf2 hf3 hC
    cases idx
    · simp only [checkCert, Bool.and_eq_true] at hC
      rcases Nat.eq_or_lt_of_le ha with rfl | hlt
      · exact ihEq hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 le_rfl hb hc hd (fun _ => rfl) hf1 hf2 hf3 hC.1
      · exact ihGe hsLo2 hsLo hsHi (by omega) hm1 hm2 hm3 hlt hb hc hd
          (fun h => by have := hf0 h; omega) hf1 hf2 hf3 hC.2
    · simp only [checkCert, Bool.and_eq_true] at hC
      rcases Nat.eq_or_lt_of_le hb with rfl | hlt
      · exact ihEq hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha le_rfl hc hd hf0 (fun _ => rfl) hf2 hf3 hC.1
      · exact ihGe hsLo2 hsLo hsHi hm0 (by omega) hm2 hm3 ha hlt hc hd
          hf0 (fun h => by have := hf1 h; omega) hf2 hf3 hC.2
    · simp only [checkCert, Bool.and_eq_true] at hC
      rcases Nat.eq_or_lt_of_le hc with rfl | hlt
      · exact ihEq hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha hb le_rfl hd hf0 hf1 (fun _ => rfl) hf3 hC.1
      · exact ihGe hsLo2 hsLo hsHi hm0 hm1 (by omega) hm3 ha hb hlt hd
          hf0 hf1 (fun h => by have := hf2 h; omega) hf3 hC.2
    · simp only [checkCert, Bool.and_eq_true] at hC
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact ihEq hsLo2 hsLo hsHi hm0 hm1 hm2 hm3 ha hb hc le_rfl hf0 hf1 hf2 (fun _ => rfl) hC.1
      · exact ihGe hsLo2 hsLo hsHi hm0 hm1 hm2 (by omega) ha hb hc hlt
          hf0 hf1 hf2 (fun h => by have := hf3 h; omega) hC.2

private def c357 : Cert := .lb

private theorem c357_ok : checkCert c357 3 5 7 11 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3511 : Cert := .se .i0 (.ss 143 (.ss 78 (.ss 45 .lb (.ss 62 .lb (.se .i1 (.ss 70 (.ss 66 (.se .i2 (.ss 64 (.ss 63 (.np 3) (.np 2)) .ub) .lb) (.se .i2 .ub (.ss 68 (.ss 67 .lb (.np 2)) .ub))) .ub) .lb))) (.se .i1 .ub (.ss 111 .lb (.ss 127 (.ss 119 .lb (.se .i2 (.ss 123 .lb (.se .i1 (.cp .i1 11) .lb)) .lb)) (.ss 135 (.se .i2 (.ss 131 (.se .i1 (.cp .i1 11) (.ss 129 .lb (.ss 130 (.np 2) .ub))) .ub) .lb) (.se .i2 .ub (.ss 139 (.se .i1 (.cp .i1 11) .lb) (.se .i1 (.cp .i1 11) .lb)))))))) .ub) .lb

private theorem c3511_ok : checkCert c3511 3 5 11 13 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3513 : Cert := .se .i0 (.cp .i0 13) .lb

private theorem c3513_ok : checkCert c3513 3 5 13 17 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3517a : Cert := .ss 49 (.se .i0 (.ss 34 (.ss 26 (.ss 22 (.se .i1 (.ss 20 .lb .ub) .lb) (.se .i1 .ub (.ss 24 .lb .ub))) .ub) .ub) .lb) (.se .i0 .ub (.se .i1 (.ss 65 (.ss 57 .lb (.se .i0 (.ss 61 .lb (.ss 63 (.ss 62 (.np 2) (.np 3)) .ub)) .lb)) (.se .i0 .ub (.ss 73 .lb (.ss 77 .lb (.se .i0 (.ss 79 .lb (.np 2)) .lb))))) .lb))

private theorem c3517a_ok : checkCert c3517a 3 5 17 19 80 1 1 1 1 false false false false = true := by decide +kernel

private def c3517b : Cert := .se .i0 .ub (.se .i1 (.ss 115 (.se .i0 .ub (.ss 98 (.ss 89 (.ss 85 (.ss 83 (.se .i0 (.ss 82 (.se .i2 .ub (.ss 81 (.np 3) (.np 2))) .ub) (.ss 82 .lb (.se .i2 .ub .lb))) (.se .i0 .ub (.se .i2 .ub (.ss 84 (.np 2) (.np 5))))) .ub) .ub) .ub)) .ub) (.ss 115 .lb (.se .i0 (.ss 133 (.ss 124 (.ss 120 (.se .i1 (.ss 118 (.se .i2 (.ss 117 .lb (.np 2)) .lb) (.se .i2 .ub .lb)) .lb) (.se .i1 .ub (.se .i2 (.ss 122 (.ss 121 (.np 11) (.np 2)) .ub) .lb))) .ub) .ub) .lb)))

private theorem c3517b_ok : checkCert c3517b 3 5 17 81 150 1 1 1 1 false false false false = true := by decide +kernel

private def c3517c : Cert := .se .i0 .ub (.se .i1 .ub (.se .i0 .ub (.ss 180 .lb (.ss 195 .lb (.se .i0 (.ss 203 .lb (.se .i1 (.se .i2 (.ss 207 (.ss 205 (.ss 204 (.np 2) (.np 5)) .ub) .ub) .lb) .lb)) .lb)))))

private theorem c3517c_ok : checkCert c3517c 3 5 17 151 210 1 1 1 1 false false false false = true := by decide +kernel

private def c3517d : Cert := .se .i0 .ub (.se .i1 .ub (.se .i0 .ub (.ss 223 (.se .i0 (.se .i1 (.ss 217 (.se .i2 .ub (.ss 214 (.ss 212 .lb (.ss 213 (.np 3) (.np 2))) .ub)) .ub) (.ss 217 .lb (.se .i2 (.ss 220 (.ss 219 (.ss 218 (.np 2) (.np 3)) (.np 2)) .ub) .lb))) .lb) (.se .i0 (.se .i1 .ub (.ss 229 (.se .i2 .ub (.ss 226 .lb (.ss 228 .lb (.se .i1 .ub .lb)))) .ub)) (.se .i1 (.ss 229 (.se .i2 (.ss 226 (.se .i0 .ub (.ss 225 .lb (.np 2))) .ub) .lb) (.se .i2 .ub (.ss 232 .lb (.se .i0 (.ss 234 (.ss 233 .lb (.np 2)) (.np 5)) .lb)))) .lb)))))

private theorem c3517d_ok : checkCert c3517d 3 5 17 211 235 1 1 1 1 false false false false = true := by decide +kernel

private def c3517e : Cert := .ss 255 (.se .i0 .ub (.se .i1 .ub (.se .i0 .ub (.se .i0 .ub (.se .i1 (.ss 245 (.se .i2 .ub (.ss 240 (.ss 238 (.se .i0 .ub (.ss 237 (.ss 236 (.np 2) (.np 3)) (.np 2))) .ub) .ub)) .ub) (.ss 245 (.se .i2 (.ss 240 (.ss 238 .lb (.se .i0 (.ss 239 .lb (.np 2)) .lb)) (.ss 243 (.se .i0 .ub (.ss 242 .lb (.np 3))) .ub)) .lb) (.se .i2 .ub (.ss 250 .lb (.ss 253 (.se .i0 (.ss 252 (.ss 251 .lb (.np 2)) (.np 11)) .lb) (.se .i0 .ub (.ss 254 (.np 2) (.np 3)))))))))))) .ub

private theorem c3517e_ok : checkCert c3517e 3 5 17 236 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3519a : Cert := .se .i0 .ub (.ss 41 .lb (.se .i1 (.ss 51 (.ss 46 (.se .i0 (.ss 44 .lb .ub) .lb) (.se .i0 .ub .lb)) (.se .i0 .ub (.ss 56 (.ss 54 (.ss 53 (.se .i0 (.ss 52 (.np 2) (.se .i2 (.cp .i2 3) .lb)) .lb) (.np 2)) .ub) .ub))) .lb))

private theorem c3519a_ok : checkCert c3519a 3 5 19 23 60 1 1 1 1 false false false false = true := by decide +kernel

private def c3519b : Cert := .ss 95 (.se .i0 .ub (.se .i1 .ub (.ss 78 (.se .i0 (.ss 69 (.ss 65 .lb (.ss 67 (.se .i1 (.ss 66 (.np 2) (.se .i2 (.cp .i2 3) .lb)) .lb) (.se .i1 .ub (.ss 68 (.np 2) (.np 3))))) .ub) .lb) (.se .i0 .ub (.ss 87 .lb (.ss 91 (.se .i0 (.ss 89 (.se .i1 (.se .i2 (.cp .i2 3) .lb) .lb) (.se .i1 .ub (.se .i2 (.cp .i2 3) .lb))) .lb) (.se .i0 (.ss 93 (.se .i1 .ub (.se .i2 (.cp .i2 3) (.ss 92 (.np 2) (.np 3)))) .ub) (.ss 93 (.se .i1 (.se .i2 (.cp .i2 3) (.ss 92 (.np 2) (.np 3))) .lb) (.se .i1 .ub (.se .i2 (.cp .i2 3) .lb)))))))))) .ub

private theorem c3519b_ok : checkCert c3519b 3 5 19 61 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3523 : Cert := .ss 50 (.se .i0 .ub (.ss 39 (.ss 34 (.se .i1 (.ss 31 .lb (.se .i0 .ub .lb)) .lb) (.se .i1 (.se .i0 .ub (.ss 37 (.ss 36 (.ss 35 (.np 5) (.np 2)) .ub) .ub)) .lb)) (.se .i1 .ub (.ss 45 (.se .i0 (.ss 42 (.ss 41 .lb (.np 2)) .ub) .lb) (.se .i0 .ub (.ss 48 .lb (.se .i0 (.ss 49 (.np 7) (.np 2)) (.ss 49 (.np 7) (.np 2))))))))) .ub

private theorem c3523_ok : checkCert c3523 3 5 23 29 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3529 : Cert := .ss 34 (.se .i0 .ub (.se .i1 .ub (.se .i0 .ub (.ss 32 .lb (.ss 33 (.np 3) (.np 2)))))) .ub

private theorem c3529_ok : checkCert c3529 3 5 29 31 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3711 : Cert := .ss 26 (.ss 19 (.se .i0 (.ss 16 (.ss 14 (.ss 13 (.cp .i0 13) (.np 2)) .ub) .ub) .lb) (.se .i0 .ub (.ss 23 (.ss 21 .lb (.se .i0 (.cp .i0 11) .lb)) (.se .i0 (.cp .i0 11) (.ss 25 (.se .i1 (.cp .i1 3) .lb) (.np 2)))))) .ub

private theorem c3711_ok : checkCert c3711 3 7 11 13 0 1 1 1 1 false false false false = true := by decide +kernel

private def c3713 : Cert := .ss 19 (.se .i0 (.cp .i0 13) (.ss 18 (.se .i0 (.ss 17 (.se .i1 (.cp .i1 3) .lb) (.np 2)) (.ss 17 .lb (.np 2))) (.se .i0 .ub (.se .i1 (.cp .i1 3) (.se .i0 (.se .i2 (.cp .i2 3) (.se .i3 (.cp .i3 3) .lb)) (.se .i2 (.cp .i2 3) .lb)))))) .ub

private theorem c3713_ok : checkCert c3713 3 7 13 17 0 1 1 1 1 false false false false = true := by decide +kernel

private theorem upper_bound_primes {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hEq : sVal p a * sVal q b * sVal r c * sVal s d =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)) + 1) :
    2 * (p - 1) * (q - 1) * (r - 1) * (s - 1) < p * q * r * s := by
  have h1 := sVal_lt_ratio hp.two_le a
  have h2 := sVal_lt_ratio hq.two_le b
  have h3 := sVal_lt_ratio hr.two_le c
  have h4 := sVal_lt_ratio hs.two_le d
  have hmul : (sVal p a * (p - 1)) * (sVal q b * (q - 1)) * (sVal r c * (r - 1)) * (sVal s d * (s - 1)) <
      (p * p ^ (2 * a)) * (q * q ^ (2 * b)) * (r * r ^ (2 * c)) * (s * s ^ (2 * d)) := by
    have h12 := mul_lt_mul_nat h1 h2
    have h34 := mul_lt_mul_nat h3 h4
    have h := mul_lt_mul_nat h12 h34
    linarith
  set K := p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)
  have hlt : (2 * K + 1) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) < (p * q * r * s) * K := by
    calc
      (2 * K + 1) * ((p - 1) * (q - 1) * (r - 1) * (s - 1))
          = (sVal p a * (p - 1)) * (sVal q b * (q - 1)) * (sVal r c * (r - 1)) * (sVal s d * (s - 1)) := by
            rw [← hEq]; ring
      _ < (p * p ^ (2 * a)) * (q * q ^ (2 * b)) * (r * r ^ (2 * c)) * (s * s ^ (2 * d)) := hmul
      _ = (p * q * r * s) * K := by ring
  have hlt2 : 2 * (p - 1) * (q - 1) * (r - 1) * (s - 1) * K < (p * q * r * s) * K := by
    calc
      2 * (p - 1) * (q - 1) * (r - 1) * (s - 1) * K
          = 2 * K * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) := by ring
      _ ≤ (2 * K + 1) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ < (p * q * r * s) * K := hlt
  exact Nat.lt_of_mul_lt_mul_right hlt2

private theorem ratio_bound_contra {p q r s p0 q0 r0 s0 : ℕ}
    (hp0 : 2 ≤ p0) (hq0 : 2 ≤ q0) (hr0 : 2 ≤ r0) (hs0 : 2 ≤ s0)
    (hp : p0 ≤ p) (hq : q0 ≤ q) (hr : r0 ≤ r) (hs : s0 ≤ s)
    (hnum : p0 * q0 * r0 * s0 ≤ 2 * (p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1))
    (hlt : 2 * (p - 1) * (q - 1) * (r - 1) * (s - 1) < p * q * r * s) : False := by
  have h1 := ratio_anti hp0 hp
  have h2 := ratio_anti hq0 hq
  have h3 := ratio_anti hr0 hr
  have h4 := ratio_anti hs0 hs
  have hm := mul_le_mul4 h1 h2 h3 h4
  have hstep : (p * q * r * s) * ((p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) ≤
      (p0 * q0 * r0 * s0) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) := by
    calc
      (p * q * r * s) * ((p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1))
          = (p * (p0 - 1)) * (q * (q0 - 1)) * (r * (r0 - 1)) * (s * (s0 - 1)) := by ring
      _ ≤ (p0 * (p - 1)) * (q0 * (q - 1)) * (r0 * (r - 1)) * (s0 * (s - 1)) := hm
      _ = (p0 * q0 * r0 * s0) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) := by ring
  have hpos0 : 0 < (p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1) := by
    have : 0 < p0 - 1 := by omega
    have : 0 < q0 - 1 := by omega
    have : 0 < r0 - 1 := by omega
    have : 0 < s0 - 1 := by omega
    positivity
  have hmul1 : (2 * (p - 1) * (q - 1) * (r - 1) * (s - 1)) * ((p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) <
      (p * q * r * s) * ((p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) :=
    Nat.mul_lt_mul_of_pos_right hlt hpos0
  have hmul2 : (p0 * q0 * r0 * s0) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) ≤
      (2 * (p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) :=
    Nat.mul_le_mul_right _ hnum
  have heq : (2 * (p - 1) * (q - 1) * (r - 1) * (s - 1)) * ((p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) =
      (2 * (p0 - 1) * (q0 - 1) * (r0 - 1) * (s0 - 1)) * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) := by ring
  omega

private theorem exists_sorted_four {S : Finset ℕ} (hS : S.card = 4) :
    ∃ p q r s, p < q ∧ q < r ∧ r < s ∧ S = {p, q, r, s} := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let p := S.min' hne0
  have hpS : p ∈ S := Finset.min'_mem S hne0
  let S1 := S.erase p
  have hS1 : S1.card = 3 := by rw [Finset.card_erase_of_mem hpS, hS]
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let q := S1.min' hne1
  have hqS1 : q ∈ S1 := Finset.min'_mem S1 hne1
  have hpq : p < q := by
    have hqS : q ∈ S := Finset.mem_of_mem_erase hqS1
    have hne : q ≠ p := Finset.ne_of_mem_erase hqS1
    exact lt_of_le_of_ne (Finset.min'_le S q hqS) hne.symm
  let S2 := S1.erase q
  have hS2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hqS1, hS1]
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  let r := S2.min' hne2
  have hrS2 : r ∈ S2 := Finset.min'_mem S2 hne2
  have hqr : q < r := by
    have hrS1 : r ∈ S1 := Finset.mem_of_mem_erase hrS2
    have hne : r ≠ q := Finset.ne_of_mem_erase hrS2
    exact lt_of_le_of_ne (Finset.min'_le S1 r hrS1) hne.symm
  let S3 := S2.erase r
  have hS3 : S3.card = 1 := by rw [Finset.card_erase_of_mem hrS2, hS2]
  obtain ⟨s, hs3⟩ := Finset.card_eq_one.mp hS3
  have hsS3 : s ∈ S3 := by rw [hs3]; exact Finset.mem_singleton_self s
  have hrs : r < s := by
    have hsS2 : s ∈ S2 := Finset.mem_of_mem_erase hsS3
    have hne : s ≠ r := Finset.ne_of_mem_erase hsS3
    exact lt_of_le_of_ne (Finset.min'_le S2 s hsS2) hne.symm
  refine ⟨p, q, r, s, hpq, hqr, hrs, ?_⟩
  have h2 : S2 = insert r {s} := by rw [← hs3, Finset.insert_erase hrS2]
  have h1 : S1 = insert q (insert r {s}) := by rw [← h2, Finset.insert_erase hqS1]
  rw [← h1, Finset.insert_erase hpS]

private theorem core (p q r s a b c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r) (hso : Odd s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hEq : sVal p a * sVal q b * sVal r c * sVal s d =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)) + 1) : False := by
  have hub := upper_bound_primes hp hq hr hs hEq
  have hp2 := Nat.odd_iff.1 hpo
  have hq2 := Nat.odd_iff.1 hqo
  have hr2 := Nat.odd_iff.1 hro
  have hs2 := Nat.odd_iff.1 hso
  have hp_eq : p = 3 := by
    by_contra hne
    have hp5 : 5 ≤ p := by omega
    have hq7 : 7 ≤ q := by omega
    have hr11 : 11 ≤ r := by
      have : r ≠ 9 := by rintro rfl; exact absurd hr (by norm_num)
      omega
    have hs13 : 13 ≤ s := by omega
    exact ratio_bound_contra (by omega) (by omega) (by omega) (by omega)
      hp5 hq7 hr11 hs13 (by norm_num) hub
  subst hp_eq
  have hq_le : q = 5 ∨ q = 7 := by
    by_contra hne
    have hq11 : 11 ≤ q := by
      have : q ≠ 9 := by rintro rfl; exact absurd hq (by norm_num)
      omega
    have hr13 : 13 ≤ r := by omega
    have hs17 : 17 ≤ s := by
      have : s ≠ 15 := by rintro rfl; exact absurd hs (by norm_num)
      omega
    exact ratio_bound_contra (by omega) (by omega) (by omega) (by omega)
      le_rfl hq11 hr13 hs17 (by norm_num) hub
  rcases hq_le with rfl | rfl
  · have hr_le : r ≤ 29 := by
      by_contra hlt
      have hr31 : 31 ≤ r := by omega
      have hs37 : 37 ≤ s := by
        have : s ≠ 33 := by rintro rfl; exact absurd hs (by norm_num)
        have : s ≠ 35 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      exact ratio_bound_contra (by omega) (by omega) (by omega) (by omega)
        le_rfl le_rfl hr31 hs37 (by norm_num) hub
    have hr_cases : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
      have h9 : r ≠ 9 := by rintro rfl; exact absurd hr (by norm_num)
      have h15 : r ≠ 15 := by rintro rfl; exact absurd hr (by norm_num)
      have h21 : r ≠ 21 := by rintro rfl; exact absurd hr (by norm_num)
      have h25 : r ≠ 25 := by rintro rfl; exact absurd hr (by norm_num)
      have h27 : r ≠ 27 := by rintro rfl; exact absurd hr (by norm_num)
      omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs11 : 11 ≤ s := by
        have : s ≠ 9 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      exact checkCert_sound c357 hp hq hr hs hEq (by omega) hs11 (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c357_ok
    · exact checkCert_sound c3511 hp hq hr hs hEq (by omega) (by omega) (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3511_ok
    · have hs17 : 17 ≤ s := by
        have : s ≠ 15 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      exact checkCert_sound c3513 hp hq hr hs hEq (by omega) hs17 (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3513_ok
    · rcases (by omega : s ≤ 80 ∨ (81 ≤ s ∧ s ≤ 150) ∨ (151 ≤ s ∧ s ≤ 210) ∨
        (211 ≤ s ∧ s ≤ 235) ∨ 236 ≤ s) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
      · exact checkCert_sound c3517a hp hq hr hs hEq (by omega) (by omega) (fun _ => h1)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3517a_ok
      · exact checkCert_sound c3517b hp hq hr hs hEq (by omega) h1 (fun _ => h2)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3517b_ok
      · exact checkCert_sound c3517c hp hq hr hs hEq (by omega) h1 (fun _ => h2)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3517c_ok
      · exact checkCert_sound c3517d hp hq hr hs hEq (by omega) h1 (fun _ => h2)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3517d_ok
      · exact checkCert_sound c3517e hp hq hr hs hEq (by omega) h1 (fun h => absurd rfl h)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3517e_ok
    · have hs23 : 23 ≤ s := by
        have : s ≠ 21 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      rcases (by omega : s ≤ 60 ∨ 61 ≤ s) with h1 | h1
      · exact checkCert_sound c3519a hp hq hr hs hEq (by omega) hs23 (fun _ => h1)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3519a_ok
      · exact checkCert_sound c3519b hp hq hr hs hEq (by omega) h1 (fun h => absurd rfl h)
          le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3519b_ok
    · have hs29 : 29 ≤ s := by
        have : s ≠ 25 := by rintro rfl; exact absurd hs (by norm_num)
        have : s ≠ 27 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      exact checkCert_sound c3523 hp hq hr hs hEq (by omega) hs29 (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3523_ok
    · exact checkCert_sound c3529 hp hq hr hs hEq (by omega) (by omega) (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3529_ok
  · have hr_cases : r = 11 ∨ r = 13 := by
      by_contra hne
      have hr17 : 17 ≤ r := by
        have h9 : r ≠ 9 := by rintro rfl; exact absurd hr (by norm_num)
        have h15 : r ≠ 15 := by rintro rfl; exact absurd hr (by norm_num)
        omega
      have hs19 : 19 ≤ s := by omega
      exact ratio_bound_contra (by omega) (by omega) (by omega) (by omega)
        le_rfl le_rfl hr17 hs19 (by norm_num) hub
    rcases hr_cases with rfl | rfl
    · exact checkCert_sound c3711 hp hq hr hs hEq (by omega) (by omega) (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3711_ok
    · have hs17 : 17 ≤ s := by
        have : s ≠ 15 := by rintro rfl; exact absurd hs (by norm_num)
        omega
      exact checkCert_sound c3713 hp hq hr hs hEq (by omega) hs17 (fun h => absurd rfl h)
        le_rfl le_rfl le_rfl le_rfl ha hb hc hd (by simp) (by simp) (by simp) (by simp) c3713_ok

end OMA.Proof_oeis_a225684_R1_H2_R1_H1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_oeis_a225684_R1_H2_R1.H1 := by
  intro k hk hsq hc h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨m, rfl⟩ := hsq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk0
  have hpf : (m * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul hm0 hm0, Finset.union_self]
  obtain ⟨p, q, r, s, hpq, hqr, hrs, hset⟩ :=
    OMA.Proof_oeis_a225684_R1_H2_R1_H1.exists_sorted_four hc
  have hfac : ∀ u, (m * m).factorization u = 2 * m.factorization u := by
    intro u; rw [Nat.factorization_mul hm0 hm0]; simp [two_mul]
  have hdecomp := Nat.prod_primeFactors_pow_factorization hk0
  have hpq' : p ≠ q := ne_of_lt hpq
  have hpr' : p ≠ r := ne_of_lt (lt_trans hpq hqr)
  have hps' : p ≠ s := ne_of_lt (lt_trans (lt_trans hpq hqr) hrs)
  have hqr' : q ≠ r := ne_of_lt hqr
  have hqs' : q ≠ s := ne_of_lt (lt_trans hqr hrs)
  have hrs' : r ≠ s := ne_of_lt hrs
  rw [hset, Finset.prod_insert (by simp [hpq', hpr', hps']),
    Finset.prod_insert (by simp [hqr', hqs']),
    Finset.prod_insert (by simp [hrs']),
    Finset.prod_singleton, hfac p, hfac q, hfac r, hfac s, ← mul_assoc, ← mul_assoc] at hdecomp
  have mem : ∀ u ∈ ({p, q, r, s} : Finset ℕ), u.Prime ∧ Odd u ∧ 1 ≤ m.factorization u := by
    intro u hu
    rw [← hset] at hu
    have hup := Nat.prime_of_mem_primeFactors hu
    refine ⟨hup, hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hu), ?_⟩
    rw [hpf] at hu
    exact hup.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hu)
  obtain ⟨hp, hpo, ha⟩ := mem p (by simp)
  obtain ⟨hq, hqo, hb⟩ := mem q (by simp)
  obtain ⟨hr, hro, hc'⟩ := mem r (by simp)
  obtain ⟨hs, hso, hd⟩ := mem s (by simp)
  set a := m.factorization p
  set b := m.factorization q
  set c := m.factorization r
  set d := m.factorization s
  have hcop : ∀ {u v : ℕ} (e f : ℕ), u.Prime → v.Prime → u ≠ v → Nat.Coprime (u ^ e) (v ^ f) :=
    fun e f hu hv huv => Nat.Coprime.pow e f ((Nat.coprime_primes hu hv).2 huv)
  have hσ : σ 1 (m * m) =
      σ 1 (p ^ (2 * a)) * σ 1 (q ^ (2 * b)) * σ 1 (r ^ (2 * c)) * σ 1 (s ^ (2 * d)) := by
    rw [hdecomp,
      isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (hcop _ _ hp hs hps') (hcop _ _ hq hs hqs'))
          (hcop _ _ hr hs hrs')),
      isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.mul_left (hcop _ _ hp hr hpr') (hcop _ _ hq hr hqr')),
      isMultiplicative_sigma.map_mul_of_coprime (hcop _ _ hp hq hpq')]
  have hE : OMA.Proof_oeis_a225684_R1_H2_R1_H1.sVal p a *
      OMA.Proof_oeis_a225684_R1_H2_R1_H1.sVal q b *
      OMA.Proof_oeis_a225684_R1_H2_R1_H1.sVal r c *
      OMA.Proof_oeis_a225684_R1_H2_R1_H1.sVal s d =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) * s ^ (2 * d)) + 1 := by
    rw [← OMA.Proof_oeis_a225684_R1_H2_R1_H1.sigma_eq_sVal p a hp,
      ← OMA.Proof_oeis_a225684_R1_H2_R1_H1.sigma_eq_sVal q b hq,
      ← OMA.Proof_oeis_a225684_R1_H2_R1_H1.sigma_eq_sVal r c hr,
      ← OMA.Proof_oeis_a225684_R1_H2_R1_H1.sigma_eq_sVal s d hs,
      ← hσ, ← hdecomp]
    exact h
  have hp3 : 3 ≤ p := by
    have := Nat.odd_iff.1 hpo; have := hp.two_le; omega
  exact OMA.Proof_oeis_a225684_R1_H2_R1_H1.core p q r s a b c d hp hq hr hs
    hp3 hpq hqr hrs hpo hqo hro hso ha hb hc' hd hE
