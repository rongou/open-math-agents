import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1

/-!
# Reduction of `Erdos587.erdos_587.variants.nguyen_vu.R1.H1.R1.H2`

Splits the Nguyen–Vu (2010, *Squares in sumsets*, arXiv:0811.1311) integer third-moment bound
for square-sum-free sets into its two core components:

* `H1` (Additive Structure Theorem, Lemma 2.4): any sufficiently large divisor-free, AP-free
  subset `B ⊆ [1, N / p]` produces in its nonempty subset sums either a long 1D arithmetic
  progression `{r + q * x | 0 ≤ x ≤ L}` with `r ≡ p * z₀^2 [MOD q]`, `2 * p * q ≤ L`, and
  `16 * p * r ≤ L^2`, or a large proper 2D generalized arithmetic progression
  `{r + q * (q₁ * x₁ + q₂ * x₂) | 0 ≤ x₁ ≤ L₁, 0 ≤ x₂ ≤ L₂}` with `gcd(q₁, q₂) = 1` and
  `r ≡ p * z₀^2 [MOD q]`.
* `H2` (Weighted Square in a Proper 2D GAP, §5): any such large proper 2D GAP contains an
  element of the form `p * z^2`.
* `main`: completely proves the 1D arithmetic-progression-to-weighted-square lemma
  (`weighted_square_in_ap`) and combines it with `H1` and `H2`.
-/

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1

open scoped BigOperators

/-- Any arithmetic progression `{r + q * x | 0 ≤ x ≤ L}` with `r ≡ p * z₀^2 (mod q)`,
`2 * p * q ≤ L`, and `16 * p * r ≤ L^2` contains a weighted square `p * z^2`. -/
lemma weighted_square_in_ap (p q r L z₀ : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hmod : r % q = (p * (z₀ * z₀)) % q)
    (hstep : 2 * p * q ≤ L) (hbase : 16 * p * r ≤ L * L) :
    ∃ x ≤ L, ∃ z : ℕ, r + q * x = p * (z * z) := by
  let a := z₀ % q
  have ha_lt : a < q := Nat.mod_lt z₀ hq
  have ha_mod : (p * (a * a)) % q = r % q := by
    rw [hmod]
    simp only [a, Nat.mul_mod, Nat.mod_mod]
  have hmod_step : ∀ t : ℕ, (p * ((a + t * q) * (a + t * q))) % q = r % q := by
    intro t
    have h1 : a + t * q ≡ a [MOD q] := by
      change (a + t * q) % q = a % q
      rw [Nat.add_mul_mod_self_right]
    have h2 : p * ((a + t * q) * (a + t * q)) ≡ p * (a * a) [MOD q] :=
      Nat.ModEq.mul_left p (Nat.ModEq.mul h1 h1)
    exact h2.trans ha_mod
  have hex : ∃ t : ℕ, r ≤ p * ((a + t * q) * (a + t * q)) := by
    refine ⟨r, ?_⟩
    have h1 : r ≤ a + r * q := by nlinarith
    have h2 : r ≤ (a + r * q) * (a + r * q) := le_trans h1 (Nat.le_mul_self _)
    nlinarith
  classical
  let t := Nat.find hex
  have ht_ge : r ≤ p * ((a + t * q) * (a + t * q)) := Nat.find_spec hex
  have ht_le : p * ((a + t * q) * (a + t * q)) ≤ r + q * L := by
    by_cases ht0 : t = 0
    · rw [ht0]
      simp only [zero_mul, add_zero]
      have ha2 : a * a ≤ q * q := Nat.mul_le_mul ha_lt.le ha_lt.le
      have h1 : p * (a * a) ≤ p * (q * q) := Nat.mul_le_mul_left p ha2
      have h2 : p * (q * q) ≤ q * L := by nlinarith
      omega
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hprev : p * ((a + (t - 1) * q) * (a + (t - 1) * q)) < r :=
        Nat.lt_of_not_ge (Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos))
      set y := a + (t - 1) * q
      have hy_eq : a + t * q = y + q := by
        dsimp [y]
        have : t = (t - 1) + 1 := (Nat.sub_add_cancel ht_pos).symm
        calc a + t * q = a + ((t - 1) + 1) * q := by rw [← this]
          _ = a + (t - 1) * q + q := by ring
      rw [hy_eq]
      have h2pqy_sq : (2 * (2 * p * q * y)) * (2 * (2 * p * q * y)) ≤ (q * L) * (q * L) := by
        calc (2 * (2 * p * q * y)) * (2 * (2 * p * q * y))
            = 16 * p * (p * (y * y)) * (q * q) := by ring
          _ ≤ 16 * p * r * (q * q) := by
              exact Nat.mul_le_mul_right (q * q) (Nat.mul_le_mul_left (16 * p) hprev.le)
          _ ≤ (L * L) * (q * q) := Nat.mul_le_mul_right (q * q) hbase
          _ = (q * L) * (q * L) := by ring
      have h2pqy : 2 * (2 * p * q * y) ≤ q * L := by
        by_contra hlt
        push Not at hlt
        have : (q * L) * (q * L) < (2 * (2 * p * q * y)) * (2 * (2 * p * q * y)) :=
          Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      have hpq2 : 2 * (p * (q * q)) ≤ q * L := by nlinarith
      have hexp : p * ((y + q) * (y + q)) = p * (y * y) + 2 * p * q * y + p * (q * q) := by ring
      omega
  set z := a + t * q
  have hdvd : q ∣ (p * (z * z) - r) := by
    exact (Nat.modEq_iff_dvd' ht_ge).mp (hmod_step t).symm
  obtain ⟨x, hx⟩ := hdvd
  refine ⟨x, ?_, z, ?_⟩
  · have hqx : q * x ≤ q * L := by omega
    exact Nat.le_of_mul_le_mul_left hqx hq
  · omega

/-- Nguyen–Vu Additive Structure Theorem (Lemma 2.4 of arXiv:0811.1311):
every sufficiently large divisor-free, AP-free set `B ⊆ [1, N / p]` yields in its nonempty
subset sums either a long 1D arithmetic progression or a large proper 2D generalized
arithmetic progression, both congruent to `p * z₀^2` modulo the common difference `q`. -/
def H1 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      C ^ 3 * N * (Nat.log 3 N) ^ (3 * D) < B.card ^ 3 →
      ∃ q r z₀ : ℕ, 0 < q ∧ r % q = (p * (z₀ * z₀)) % q ∧
        ((∃ L : ℕ, 2 * p * q ≤ L ∧ 16 * p * r ≤ L * L ∧
            ∀ x ≤ L, ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * x) ∨
         (∃ q₁ q₂ L₁ L₂ : ℕ, 0 < q₁ ∧ 0 < q₂ ∧ Nat.Coprime q₁ q₂ ∧
            (∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂, ∀ y₁ ≤ L₁, ∀ y₂ ≤ L₂,
              q₁ * x₁ + q₂ * x₂ = q₁ * y₁ + q₂ * y₂ → x₁ = y₁ ∧ x₂ = y₂) ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₁ ^ 3 ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₂ ^ 3 ∧
            N * (Nat.log 3 N) ^ (6 * K) ≤ L₁ * L₂ ∧
            (p * q) ^ 3 * (Nat.log 3 N) ^ (6 * K) ≤ N ∧
            (p * (r + q * (q₁ * L₁ + q₂ * L₂))) ^ 3 ≤ N ^ 4 * (Nat.log 3 N) ^ (12 * K) ∧
            ∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂,
              ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * (q₁ * x₁ + q₂ * x₂)))

/-- Nguyen–Vu Weighted Square in a Proper 2D GAP (§5 of arXiv:0811.1311):
for sufficiently large polylogarithmic parameter `K` and sufficiently large `N`, every proper 2D
generalized arithmetic progression satisfying the density and congruence conditions of `H1`
contains a weighted square `p * z^2`. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p q r z₀ q₁ q₂ L₁ L₂ : ℕ,
      0 < p → 0 < q → 0 < q₁ → 0 < q₂ → Nat.Coprime q₁ q₂ →
      r % q = (p * (z₀ * z₀)) % q →
      (∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂, ∀ y₁ ≤ L₁, ∀ y₂ ≤ L₂,
        q₁ * x₁ + q₂ * x₂ = q₁ * y₁ + q₂ * y₂ → x₁ = y₁ ∧ x₂ = y₂) →
      N * (Nat.log 3 N) ^ (9 * K) ≤ L₁ ^ 3 →
      N * (Nat.log 3 N) ^ (9 * K) ≤ L₂ ^ 3 →
      N * (Nat.log 3 N) ^ (6 * K) ≤ L₁ * L₂ →
      (p * q) ^ 3 * (Nat.log 3 N) ^ (6 * K) ≤ N →
      (p * (r + q * (q₁ * L₁ + q₂ * L₂))) ^ 3 ≤ N ^ 4 * (Nat.log 3 N) ^ (12 * K) →
      ∃ x₁ ≤ L₁, ∃ x₂ ≤ L₂, ∃ z : ℕ, r + q * (q₁ * x₁ + q₂ * x₂) = p * (z * z)

theorem main : H1 → H2 → OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK, h2ev⟩ := h2
  obtain ⟨D, C, hD, hC, h1ev⟩ := h1 K hK
  refine ⟨D, C, hD, hC, ?_⟩
  filter_upwards [h1ev, h2ev] with N h1N h2N
  intro p hp B hB hdiv hap hnosq
  by_contra hgt
  push Not at hgt
  obtain ⟨q, r, z₀, hq, hmod, hcase⟩ := h1N p hp B hB hdiv hap hgt
  rcases hcase with
    ⟨L, hstep, hbase, hmem⟩ |
    ⟨q₁, q₂, L₁, L₂, hq₁, hq₂, hcop, hprop, hL₁, hL₂, hprod, hpq, hmax, hmem⟩
  · obtain ⟨x, hxL, z, hxz⟩ := weighted_square_in_ap p q r L z₀ hp hq hmod hstep hbase
    obtain ⟨S, hSB, hSne, hSsum⟩ := hmem x hxL
    exact hnosq S hSB hSne z (hSsum.trans hxz)
  · obtain ⟨x₁, hx₁, x₂, hx₂, z, hxz⟩ :=
      h2N p q r z₀ q₁ q₂ L₁ L₂ hp hq hq₁ hq₂ hcop hmod hprop hL₁ hL₂ hprod hpq hmax
    obtain ⟨S, hSB, hSne, hSsum⟩ := hmem x₁ hx₁ x₂ hx₂
    exact hnosq S hSB hSne z (hSsum.trans hxz)

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1
