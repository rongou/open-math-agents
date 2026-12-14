import OMAReductions.R_Grimm_grimm_conjecture_weak_R1

/-!
Reduction `Grimm.grimm_conjecture_weak.R1.H2.R2` of the logarithmic-power prime-gap step
of the weak Grimm conjecture (`k ^ 2 ≤ (Nat.log 2 n) ^ 5` for `k ≥ 8` consecutive composites).

Unconditionally proves:
1. Three-stage prime-ladder bootstrapping:
   - `8 ≤ k` forces `114 ≤ n`, hence `6 ≤ Nat.log 2 n`, eliminating all `k ≤ 88`;
   - `89 ≤ k` forces `1032 ≤ n`, hence `10 ≤ Nat.log 2 n`, eliminating all `k ≤ 316`;
   - `317 ≤ k` forces `4112 ≤ n`, hence `12 ≤ Nat.log 2 n`, eliminating all `k ≤ 498`.
2. Reduction from arbitrary composite runs `[n, n + k - 1]` to maximal prime gaps between
   consecutive primes `p < q` with `4111 ≤ p` and `500 ≤ q - p`.
3. Elimination of all Cramer-respecting gaps `q - p - 1 ≤ (Nat.log 2 (p + 1)) ^ 2`.

Splits the remaining Cramer-exceeding consecutive-prime gaps into sub-Legendre gaps
`q - p ≤ 2 * p.sqrt` (`H1`) and super-Legendre gaps `2 * p.sqrt < q - p` (`H2`).
-/

-- Reduction Grimm.grimm_conjecture_weak.R1.H2.R2 of step Grimm.grimm_conjecture_weak.R1.H2
-- Credit: @danwahl

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2

private lemma step_prime {n k p : ℕ} (h : ∀ i : Fin k, (n + i).Composite)
    (hp : p.Prime) (hlt : p < n + k) : p + 1 ≤ n := by
  by_contra hle
  have hnp : n ≤ p := by omega
  have hcomp := h ⟨p - n, by omega⟩
  have heq : n + (p - n) = p := by omega
  rw [heq] at hcomp
  exact hcomp.2 hp

private lemma lower_bound_114 {n k : ℕ} (hk : 8 ≤ k) (h : ∀ i : Fin k, (n + i).Composite) :
    114 ≤ n := by
  have h4 : 4 ≤ n := (OMA.R_Grimm_grimm_conjecture_weak_R1.bertrand_lt_of_composite n k (by omega) h).2
  have h6 : 6 ≤ n := step_prime h (by norm_num) (by omega)
  have h12 : 12 ≤ n := step_prime h (by norm_num) (by omega)
  have h20 : 20 ≤ n := step_prime h (by norm_num) (by omega)
  have h24 : 24 ≤ n := step_prime h (by norm_num) (by omega)
  have h32 : 32 ≤ n := step_prime h (by norm_num) (by omega)
  have h38 : 38 ≤ n := step_prime h (by norm_num) (by omega)
  have h44 : 44 ≤ n := step_prime h (by norm_num) (by omega)
  have h48 : 48 ≤ n := step_prime h (by norm_num) (by omega)
  have h54 : 54 ≤ n := step_prime h (by norm_num) (by omega)
  have h62 : 62 ≤ n := step_prime h (by norm_num) (by omega)
  have h68 : 68 ≤ n := step_prime h (by norm_num) (by omega)
  have h74 : 74 ≤ n := step_prime h (by norm_num) (by omega)
  have h80 : 80 ≤ n := step_prime h (by norm_num) (by omega)
  have h84 : 84 ≤ n := step_prime h (by norm_num) (by omega)
  have h90 : 90 ≤ n := step_prime h (by norm_num) (by omega)
  have h98 : 98 ≤ n := step_prime h (by norm_num) (by omega)
  have h104 : 104 ≤ n := step_prime h (by norm_num) (by omega)
  have h110 : 110 ≤ n := step_prime h (by norm_num) (by omega)
  exact step_prime h (by norm_num) (by omega)

private lemma lower_bound_1032 {n k : ℕ} (hk : 89 ≤ k) (hn : 114 ≤ n)
    (h : ∀ i : Fin k, (n + i).Composite) : 1032 ≤ n := by
  have h1 : 200 ≤ n := step_prime h (by norm_num) (by omega)
  have h2 : 284 ≤ n := step_prime h (by norm_num) (by omega)
  have h3 : 368 ≤ n := step_prime h (by norm_num) (by omega)
  have h4 : 450 ≤ n := step_prime h (by norm_num) (by omega)
  have h5 : 524 ≤ n := step_prime h (by norm_num) (by omega)
  have h6 : 608 ≤ n := step_prime h (by norm_num) (by omega)
  have h7 : 692 ≤ n := step_prime h (by norm_num) (by omega)
  have h8 : 774 ≤ n := step_prime h (by norm_num) (by omega)
  have h9 : 860 ≤ n := step_prime h (by norm_num) (by omega)
  have h10 : 948 ≤ n := step_prime h (by norm_num) (by omega)
  exact step_prime h (by norm_num) (by omega)

private lemma lower_bound_4112 {n k : ℕ} (hk : 317 ≤ k) (hn : 1032 ≤ n)
    (h : ∀ i : Fin k, (n + i).Composite) : 4112 ≤ n := by
  have h1 : 1328 ≤ n := step_prime h (by norm_num) (by omega)
  have h2 : 1638 ≤ n := step_prime h (by norm_num) (by omega)
  have h3 : 1952 ≤ n := step_prime h (by norm_num) (by omega)
  have h4 : 2268 ≤ n := step_prime h (by norm_num) (by omega)
  have h5 : 2580 ≤ n := step_prime h (by norm_num) (by omega)
  have h6 : 2888 ≤ n := step_prime h (by norm_num) (by omega)
  have h7 : 3192 ≤ n := step_prime h (by norm_num) (by omega)
  have h8 : 3500 ≤ n := step_prime h (by norm_num) (by omega)
  have h9 : 3804 ≤ n := step_prime h (by norm_num) (by omega)
  exact step_prime h (by norm_num) (by omega)

private lemma log_two_ge_of_pow_le {n m : ℕ} (h : 2 ^ m ≤ n) : m ≤ Nat.log 2 n := by
  exact (Nat.le_log_iff_pow_le (by omega) (by have := Nat.one_le_two_pow (n := m); omega)).mpr h

/-- Sub-Legendre Cramer-exceeding consecutive-prime gaps (`4111 ≤ p`, `500 ≤ q - p`,
`(Nat.log 2 (p + 1)) ^ 2 < q - p - 1`, `q - p ≤ 2 * p.sqrt`). -/
def H1 : Prop :=
  ∀ p q : ℕ, 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

/-- Super-Legendre consecutive-prime gaps (`4111 ≤ p`, `2 * p.sqrt < q - p`). -/
def H2 : Prop :=
  ∀ p q : ℕ, 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    2 * p.sqrt < q - p →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1.H2 := by
  intro h1 h2 n k hk8 hcomp
  have hn114 : 114 ≤ n := lower_bound_114 hk8 hcomp
  by_cases hk88 : k ≤ 88
  · have hlog6 : 6 ≤ Nat.log 2 n := log_two_ge_of_pow_le (m := 6) (by omega)
    calc k ^ 2 ≤ 88 ^ 2 := Nat.pow_le_pow_left hk88 2
      _ ≤ 6 ^ 5 := by decide
      _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog6 5
  · have hn1032 : 1032 ≤ n := lower_bound_1032 (by omega) hn114 hcomp
    by_cases hk316 : k ≤ 316
    · have hlog10 : 10 ≤ Nat.log 2 n := log_two_ge_of_pow_le (m := 10) (by omega)
      calc k ^ 2 ≤ 316 ^ 2 := Nat.pow_le_pow_left hk316 2
        _ ≤ 10 ^ 5 := by decide
        _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog10 5
    · have hn4112 : 4112 ≤ n := lower_bound_4112 (by omega) hn1032 hcomp
      by_cases hk498 : k ≤ 498
      · have hlog12 : 12 ≤ Nat.log 2 n := log_two_ge_of_pow_le (m := 12) (by omega)
        calc k ^ 2 ≤ 498 ^ 2 := Nat.pow_le_pow_left hk498 2
          _ ≤ 12 ^ 5 := by decide
          _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog12 5
      · have hk499 : 499 ≤ k := by omega
        -- Bracket [n, n + k - 1] between consecutive primes p < n and q ≥ n + k
        let primesBelow : Finset ℕ := (Finset.range n).filter Nat.Prime
        have h4111_mem : 4111 ∈ primesBelow :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
        let p := primesBelow.max' ⟨4111, h4111_mem⟩
        have hp_mem : p ∈ primesBelow := Finset.max'_mem _ _
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
        have hp_ge : 4111 ≤ p := Finset.le_max' primesBelow 4111 h4111_mem
        have hex_q : ∃ m : ℕ, n + k ≤ m ∧ m.Prime := Nat.exists_infinite_primes (n + k)
        let q := Nat.find hex_q
        have hq_spec := Nat.find_spec hex_q
        have hq_ge : n + k ≤ q := hq_spec.1
        have hq_prime : q.Prime := hq_spec.2
        have hgap_np : ∀ m : ℕ, p < m → m < q → ¬ m.Prime := by
          intro m hpm hmq hmp
          by_cases hmn : m < n
          · have hm_mem : m ∈ primesBelow := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hmp⟩
            have hle : m ≤ p := Finset.le_max' primesBelow m hm_mem
            omega
          · by_cases hmnk : m < n + k
            · have hc := hcomp ⟨m - n, by omega⟩
              have heq : n + (m - n) = m := by omega
              rw [heq] at hc
              exact hc.2 hmp
            · exact Nat.find_min hex_q hmq ⟨by omega, hmp⟩
        have hgap_bound : (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5 := by
          by_cases hcramer : q - p - 1 ≤ (Nat.log 2 (p + 1)) ^ 2
          · have hlog1 : 1 ≤ Nat.log 2 (p + 1) := log_two_ge_of_pow_le (m := 1) (by omega)
            have h1' : (q - p - 1) ^ 2 ≤ ((Nat.log 2 (p + 1)) ^ 2) ^ 2 := Nat.pow_le_pow_left hcramer 2
            have h2' : ((Nat.log 2 (p + 1)) ^ 2) ^ 2 = (Nat.log 2 (p + 1)) ^ 4 := by ring
            have h3' : (Nat.log 2 (p + 1)) ^ 4 ≤ (Nat.log 2 (p + 1)) ^ 5 :=
              Nat.pow_le_pow_right hlog1 (by omega)
            omega
          · by_cases hleg : q - p ≤ 2 * p.sqrt
            · exact h1 p q hp_ge hp_prime hq_prime (by omega) hgap_np (by omega) (by omega) hleg
            · exact h2 p q hp_ge hp_prime hq_prime (by omega) hgap_np (by omega)
        have hk_le : k ≤ q - p - 1 := by omega
        have hlog_mono : Nat.log 2 (p + 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        calc k ^ 2 ≤ (q - p - 1) ^ 2 := Nat.pow_le_pow_left hk_le 2
          _ ≤ (Nat.log 2 (p + 1)) ^ 5 := hgap_bound
          _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog_mono 5

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2
