import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R2

/-! Common-factor cancellation, fourth-power-free normalization of `F`, and local mod-16 and mod-5
Hasse obstructions reduce diagonal quartic finiteness to pairwise-coprime vs ramified coefficients. -/

-- Reduction FermatCatalanConjecture.fermat_catalan.R2.H1.R1 of step FermatCatalanConjecture.fermat_catalan.R2.H1
-- Credit: @7fff-zip

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R2_H1_R1

def H1 : Prop :=
  ∀ D E F : ℕ, 0 < D → 0 < E → 0 < F →
    Nat.Coprime D E → Nat.Coprime D F → Nat.Coprime E F →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ F) →
    (∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧ (D * a.val + E * b.val) % 16 = (F * c.val) % 16) →
    (∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧ (D * a.val + E * b.val) % 5 = (F * c.val) % 5) →
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D * t.1 ^ 4 + E * t.2.1 ^ 4 = F * t.2.2 ^ 4}.Finite

def H2 : Prop :=
  ∀ D E F : ℕ, 0 < D → 0 < E → 0 < F →
    Nat.gcd (Nat.gcd D E) F = 1 →
    ¬ (Nat.Coprime D E ∧ Nat.Coprime D F ∧ Nat.Coprime E F) →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ F) →
    (∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧ (D * a.val + E * b.val) % 16 = (F * c.val) % 16) →
    (∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧ (D * a.val + E * b.val) % 5 = (F * c.val) % 5) →
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D * t.1 ^ 4 + E * t.2.1 ^ 4 = F * t.2.2 ^ 4}.Finite

lemma pow4_mod16 (n : ℕ) : n ^ 4 % 16 = n % 2 := by
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize n / 4 = q, n % 4 = r at hn hr
  have hexp : n ^ 4 = 16 * (16 * q ^ 4 + 16 * q ^ 3 * r + 6 * q ^ 2 * r ^ 2 + q * r ^ 3) + r ^ 4 := by
    rw [hn]; ring
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> omega

lemma pow4_mod5 (n : ℕ) : n ^ 4 % 5 = if n % 5 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have hr : n % 5 < 5 := Nat.mod_lt n (by decide)
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h <;>
    simp [h]

lemma finite_of_not_mod16 {D E F : ℕ}
    (h16 : ¬ ∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧
      (D * a.val + E * b.val) % 16 = (F * c.val) % 16) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D * t.1 ^ 4 + E * t.2.1 ^ 4 = F * t.2.2 ^ 4}.Finite := by
  refine Set.finite_empty.subset ?_
  rintro ⟨x, y, z⟩ ⟨_, _, _, hcop, heqn⟩
  exfalso
  apply h16
  refine ⟨⟨x % 2, Nat.mod_lt x (by decide)⟩, ⟨y % 2, Nat.mod_lt y (by decide)⟩,
    ⟨z % 2, Nat.mod_lt z (by decide)⟩, ?_, ?_⟩
  · simp only
    by_contra hboth
    have hx2 : 2 ∣ x := by omega
    have hy2 : 2 ∣ y := by omega
    have hdvd : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx2 hy2
    rw [hcop.gcd_eq_one] at hdvd
    omega
  · simp only
    have hmul {A u : ℕ} : (A * u ^ 4) % 16 = (A * (u % 2)) % 16 := by
      rw [Nat.mul_mod, pow4_mod16 u, Nat.mul_mod A (u % 2) 16,
        Nat.mod_eq_of_lt (by omega : u % 2 < 16)]
    have hmod : (D * x ^ 4 + E * y ^ 4) % 16 = (F * z ^ 4) % 16 := congrArg (· % 16) heqn
    rw [Nat.add_mod, hmul, hmul, ← Nat.add_mod, hmul] at hmod
    exact hmod

lemma finite_of_not_mod5 {D E F : ℕ}
    (h5 : ¬ ∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧
      (D * a.val + E * b.val) % 5 = (F * c.val) % 5) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D * t.1 ^ 4 + E * t.2.1 ^ 4 = F * t.2.2 ^ 4}.Finite := by
  refine Set.finite_empty.subset ?_
  rintro ⟨x, y, z⟩ ⟨_, _, _, hcop, heqn⟩
  exfalso
  apply h5
  refine ⟨⟨if x % 5 = 0 then 0 else 1, by split_ifs <;> decide⟩,
    ⟨if y % 5 = 0 then 0 else 1, by split_ifs <;> decide⟩,
    ⟨if z % 5 = 0 then 0 else 1, by split_ifs <;> decide⟩, ?_, ?_⟩
  · simp only
    by_contra hboth
    have hx5 : 5 ∣ x := by
      by_cases hx0 : x % 5 = 0
      · exact Nat.dvd_of_mod_eq_zero hx0
      · simp [hx0] at hboth
    have hy5 : 5 ∣ y := by
      by_cases hy0 : y % 5 = 0
      · exact Nat.dvd_of_mod_eq_zero hy0
      · simp [hy0] at hboth
    have hdvd : 5 ∣ Nat.gcd x y := Nat.dvd_gcd hx5 hy5
    rw [hcop.gcd_eq_one] at hdvd
    omega
  · simp only
    have hmul {A u : ℕ} : (A * u ^ 4) % 5 = (A * (if u % 5 = 0 then 0 else 1)) % 5 := by
      have hlt : (if u % 5 = 0 then 0 else 1) < 5 := by split_ifs <;> decide
      rw [Nat.mul_mod, pow4_mod5 u, Nat.mul_mod A (if u % 5 = 0 then 0 else 1) 5,
        Nat.mod_eq_of_lt hlt]
    have hmod : (D * x ^ 4 + E * y ^ 4) % 5 = (F * z ^ 4) % 5 := congrArg (· % 5) heqn
    rw [Nat.add_mod, hmul, hmul, ← Nat.add_mod, hmul] at hmod
    exact hmod

lemma finite_of_fourth_free (hH1 : H1) (hH2 : H2) {D E F : ℕ}
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) (hF4 : ∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ F) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D * t.1 ^ 4 + E * t.2.1 ^ 4 = F * t.2.2 ^ 4}.Finite := by
  let g := Nat.gcd (Nat.gcd D E) F
  let D' := D / g
  let E' := E / g
  let F' := F / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (Nat.gcd D E) hF
  have hgD : g ∣ D := (Nat.gcd_dvd_left (Nat.gcd D E) F).trans (Nat.gcd_dvd_left D E)
  have hgE : g ∣ E := (Nat.gcd_dvd_left (Nat.gcd D E) F).trans (Nat.gcd_dvd_right D E)
  have hgF : g ∣ F := Nat.gcd_dvd_right (Nat.gcd D E) F
  have hD_eq : D = g * D' := (Nat.mul_div_cancel' hgD).symm
  have hE_eq : E = g * E' := (Nat.mul_div_cancel' hgE).symm
  have hF_eq : F = g * F' := (Nat.mul_div_cancel' hgF).symm
  have hD'_pos : 0 < D' := by
    rcases Nat.eq_zero_or_pos D' with h0 | hpos
    · exfalso; rw [h0, mul_zero] at hD_eq; omega
    · exact hpos
  have hE'_pos : 0 < E' := by
    rcases Nat.eq_zero_or_pos E' with h0 | hpos
    · exfalso; rw [h0, mul_zero] at hE_eq; omega
    · exact hpos
  have hF'_pos : 0 < F' := by
    rcases Nat.eq_zero_or_pos F' with h0 | hpos
    · exfalso; rw [h0, mul_zero] at hF_eq; omega
    · exact hpos
  have hgcd1 : Nat.gcd (Nat.gcd D' E') F' = 1 := by
    let d := Nat.gcd (Nat.gcd D' E') F'
    have hdD' : d ∣ D' := (Nat.gcd_dvd_left (Nat.gcd D' E') F').trans (Nat.gcd_dvd_left D' E')
    have hdE' : d ∣ E' := (Nat.gcd_dvd_left (Nat.gcd D' E') F').trans (Nat.gcd_dvd_right D' E')
    have hdF' : d ∣ F' := Nat.gcd_dvd_right (Nat.gcd D' E') F'
    have hgdD : g * d ∣ D := hD_eq ▸ mul_dvd_mul_left g hdD'
    have hgdE : g * d ∣ E := hE_eq ▸ mul_dvd_mul_left g hdE'
    have hgdF : g * d ∣ F := hF_eq ▸ mul_dvd_mul_left g hdF'
    have hgdg : g * d ∣ g := Nat.dvd_gcd (Nat.dvd_gcd hgdD hgdE) hgdF
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (Nat.gcd D' E') hF'_pos
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgdg
    rcases (by omega : d = 1 ∨ 2 ≤ d) with hd1 | hd2
    · exact hd1
    · have h2 : g * 2 ≤ g * d := Nat.mul_le_mul_left g hd2
      omega
  have hF'4 : ∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ F' := by
    intro k hk2 hdvd
    exact hF4 k hk2 (hdvd.trans ⟨g, by rw [hF_eq, mul_comm]⟩)
  have hfin' : {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
      D' * t.1 ^ 4 + E' * t.2.1 ^ 4 = F' * t.2.2 ^ 4}.Finite := by
    by_cases h16 : ∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧
        (D' * a.val + E' * b.val) % 16 = (F' * c.val) % 16
    · by_cases h5 : ∃ a b c : Fin 2, (a.val = 1 ∨ b.val = 1) ∧
          (D' * a.val + E' * b.val) % 5 = (F' * c.val) % 5
      · by_cases hpair : Nat.Coprime D' E' ∧ Nat.Coprime D' F' ∧ Nat.Coprime E' F'
        · exact hH1 D' E' F' hD'_pos hE'_pos hF'_pos hpair.1 hpair.2.1 hpair.2.2 hF'4 h16 h5
        · exact hH2 D' E' F' hD'_pos hE'_pos hF'_pos hgcd1 hpair hF'4 h16 h5
      · exact finite_of_not_mod5 h5
    · exact finite_of_not_mod16 h16
  refine hfin'.subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hcop, heqn⟩
  refine ⟨hx, hy, hz, hcop, ?_⟩
  have hmul : g * (D' * x ^ 4 + E' * y ^ 4) = g * (F' * z ^ 4) := by
    calc
      g * (D' * x ^ 4 + E' * y ^ 4) = (g * D') * x ^ 4 + (g * E') * y ^ 4 := by ring
      _ = D * x ^ 4 + E * y ^ 4 := by rw [← hD_eq, ← hE_eq]
      _ = F * z ^ 4 := heqn
      _ = (g * F') * z ^ 4 := by rw [← hF_eq]
      _ = g * (F' * z ^ 4) := by ring
  exact Nat.mul_left_cancel hg_pos hmul

theorem main : H1 → H2 → OMA.R_FermatCatalanConjecture_fermat_catalan_R2.H1 := by
  intro hH1 hH2 D E F hD hE
  induction F using Nat.strong_induction_on with
  | h F ih =>
    intro hF
    by_cases hk : ∃ k : ℕ, 2 ≤ k ∧ k ^ 4 ∣ F
    · obtain ⟨k, hk2, hdvd⟩ := hk
      let F' := F / k ^ 4
      have hF_eq : F = F' * k ^ 4 := (Nat.div_mul_cancel hdvd).symm
      have hk16 : 16 ≤ k ^ 4 := Nat.pow_le_pow_left hk2 4
      have hF'_pos : 0 < F' := by
        rcases Nat.eq_zero_or_pos F' with h0 | hpos
        · exfalso; rw [h0, zero_mul] at hF_eq; omega
        · exact hpos
      have hF'_lt : F' < F := by
        have h16 : F' * 16 ≤ F' * k ^ 4 := Nat.mul_le_mul_left F' hk16
        omega
      have hfin' := ih F' hF'_lt hF'_pos
      let φ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, k * t.2.2)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ heq
        simp only [φ, Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (Prod.ext heq.2.1 (Nat.mul_left_cancel (by omega : 0 < k) heq.2.2))
      refine (hfin'.preimage hφ_inj.injOn).subset ?_
      rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hcop, heqn⟩
      refine ⟨hx, hy, Nat.mul_pos (by omega : 0 < k) hz, hcop, ?_⟩
      dsimp only [φ]
      calc
        D * x ^ 4 + E * y ^ 4 = F * z ^ 4 := heqn
        _ = (F' * k ^ 4) * z ^ 4 := by rw [hF_eq]
        _ = F' * (k * z) ^ 4 := by ring
    · exact finite_of_fourth_free hH1 hH2 hD hE hF (fun k hk2 hdvd => hk ⟨k, hk2, hdvd⟩)

end OMA.R_FermatCatalanConjecture_fermat_catalan_R2_H1_R1
