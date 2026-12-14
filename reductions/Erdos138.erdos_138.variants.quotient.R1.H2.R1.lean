import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1

/-!
Reduction `Erdos138.erdos_138.variants.quotient.R1.H2.R1` of the coloring-blowup core of
Erdős Problem 138 (`W(k + 1) / W(k) -> infinity`).

Unconditionally eliminates the trivial cases `M = 0` (empty interval) and `M = 1` (extending any
`k`-AP-free 2-coloring of `[1, W(k) - 1]` to `[1, W(k)]` avoids `(k + 1)`-APs because the first
`k` terms of any `(k + 1)`-AP in `[1, W(k)]` lie in `[1, W(k) - 1]`), and reduces arbitrary
`M ≥ 3` to dyadic factors `M = 2 ^ r` (`2 ≤ r`) via restriction monotonicity. Splits the
remaining open frontier into the minimal doubling case `M = 2` (`H1`) and super-doubling dyadic
blowups `M = 2 ^ r` (`2 ≤ r`, `H2`).
-/

-- Reduction Erdos138.erdos_138.variants.quotient.R1.H2.R1 of step Erdos138.erdos_138.variants.quotient.R1.H2
-- Credit: @danwahl

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1

private lemma avoid_zero {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : Finset.Icc 1 0 → Fin 2, ¬ ContainsMonoAPofLength c r := by
  refine ⟨fun x => (by have := Finset.mem_Icc.mp x.2; omega : False).elim, ?_⟩
  rintro ⟨_, ap, ⟨a, d, hcard, _⟩, _⟩
  have hemp : (Subtype.val '' ap : Set ℕ) = ∅ := by
    ext n
    simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x _ _
    have := Finset.mem_Icc.mp x.2
    omega
  rw [hemp] at hcard
  have h0 : (0 : ℕ) = r := by
    have : ENat.card (∅ : Set ℕ) = 0 := by simp
    rw [this] at hcard
    exact_mod_cast hcard
  omega

private lemma extend_one_avoid {N k : ℕ} (hk : 1 ≤ k)
    (c : Finset.Icc 1 (N - 1) → Fin 2) (hc : ¬ ContainsMonoAPofLength c k) :
    ∃ c' : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1) := by
  by_cases hN : N = 0
  · subst hN
    exact avoid_zero (by omega)
  · let c' : Finset.Icc 1 N → Fin 2 := fun x =>
      if h : x.val ≤ N - 1 then c ⟨x.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.2).1, h⟩⟩
      else 0
    refine ⟨c', ?_⟩
    rintro ⟨col, ap, ⟨a, d, hcard, hset⟩, hcol⟩
    have hterms : ∀ j : ℕ, j ≤ k → a + j * d ∈ Subtype.val '' ap := by
      intro j hj
      rw [hset]
      exact ⟨j, by exact_mod_cast (show j < k + 1 by omega), by simp⟩
    have hinfo : ∀ j : ℕ, j ≤ k →
        1 ≤ a + j * d ∧ a + j * d ≤ N ∧
        ∃ hx : a + j * d ∈ Finset.Icc 1 N, c' ⟨a + j * d, hx⟩ = col := by
      intro j hj
      obtain ⟨x, hx, he⟩ := hterms j hj
      have hmem := Finset.mem_Icc.mp x.2
      have hx_mem : a + j * d ∈ Finset.Icc 1 N := he ▸ x.2
      refine ⟨by omega, by omega, hx_mem, ?_⟩
      have hxeq : (⟨a + j * d, hx_mem⟩ : Finset.Icc 1 N) = x := Subtype.ext he.symm
      rw [hxeq]
      exact hcol x hx
    have hd : 0 < d := by
      by_contra hle
      have hd0 : d = 0 := by omega
      subst hd0
      have hsing : (Subtype.val '' ap : Set ℕ) = {a} := by
        ext n
        constructor
        · intro hn
          rw [hset] at hn
          rcases hn with ⟨j, _, rfl⟩
          simp
        · intro hn
          rw [Set.mem_singleton_iff.mp hn]
          simpa using hterms 0 (by omega)
      rw [hsing] at hcard
      have hcard1 : ENat.card ({a} : Set ℕ) = 1 := by simp
      rw [hcard1] at hcard
      have h1 : (1 : ℕ) = k + 1 := by exact_mod_cast hcard
      omega
    have ha1 : 1 ≤ a := by simpa using (hinfo 0 (by omega)).1
    have hlast : a + k * d ≤ N := (hinfo k le_rfl).2.1
    let f : Fin k → Finset.Icc 1 (N - 1) := fun j =>
      ⟨a + j.val * d, Finset.mem_Icc.mpr ⟨by omega, by
        have hjlt : j.val + 1 ≤ k := j.isLt
        have hmul : (j.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hjlt
        have hstep : j.val * d + d = (j.val + 1) * d := by ring
        omega⟩⟩
    apply hc
    refine ⟨col, Set.range f, ?_, ?_⟩
    · refine ⟨a, d, ?_, ?_⟩
      · have hinj : Function.Injective (fun j : Fin k => (f j).val) := by
          intro i j hij
          dsimp only [f] at hij
          have hmul : i.val * d = j.val * d := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
        rw [← Set.range_comp]
        have hinj' : Function.Injective ((fun x : Finset.Icc 1 (N - 1) => (x : ℕ)) ∘ f) := hinj
        exact (ENat.card_congr (Equiv.ofInjective _ hinj').symm).trans (by
          rw [ENat.card_eq_coe_natCard, Nat.card_fin])
      · ext n
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, f]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j.val, by exact_mod_cast j.isLt, by simp⟩
        · rintro ⟨j, hj, rfl⟩
          have hjk : j < k := by exact_mod_cast hj
          exact ⟨⟨j, hjk⟩, by simp⟩
    · rintro _ ⟨j, rfl⟩
      have hjle : j.val ≤ k := by omega
      obtain ⟨hx_mem, hceq⟩ := (hinfo j.val hjle).2.2
      have hle_N1 : a + j.val * d ≤ N - 1 := (Finset.mem_Icc.mp (f j).2).2
      have hc'_eq : c' ⟨a + j.val * d, hx_mem⟩ = c (f j) := by
        dsimp only [c']
        rw [dif_pos hle_N1]
      rw [← hc'_eq, hceq]

private lemma exists_pow_two_ge (M : ℕ) (hM : 3 ≤ M) : ∃ r : ℕ, 2 ≤ r ∧ M ≤ 2 ^ r := by
  refine ⟨M, by omega, ?_⟩
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

/-- Minimal open doubling case (`M = 2`): for all sufficiently large `k ≥ 2`, any `k`-AP-free
2-coloring of `[1, W(k) - 1]` yields a `(k + 1)`-AP-free 2-coloring of `[1, 2 * W(k)]`. -/
def H1 : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

/-- Super-doubling dyadic blowup (`M = 2 ^ r`, `2 ≤ r`): for every `r ≥ 2`, for all sufficiently
large `k ≥ 2`, any `k`-AP-free 2-coloring of `[1, W(k) - 1]` yields a `(k + 1)`-AP-free
2-coloring of `[1, 2 ^ r * W(k)]`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ r * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1.H2 := by
  intro h1 h2 M
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨1, fun k hk _ => ?_⟩
    rw [zero_mul]
    exact avoid_zero (by omega : 1 ≤ k + 1)
  · by_cases hM1 : M = 1
    · subst hM1
      refine ⟨1, fun k hk ⟨c, hc⟩ => ?_⟩
      rw [one_mul]
      exact extend_one_avoid hk c hc
    · by_cases hM2 : M = 2
      · subst hM2
        obtain ⟨K, _, hK⟩ := h1
        exact ⟨K, hK⟩
      · have hM3 : 3 ≤ M := by omega
        obtain ⟨r, hr2, hMr⟩ := exists_pow_two_ge M hM3
        obtain ⟨K, _, hK⟩ := h2 r hr2
        refine ⟨K, fun k hk hex => ?_⟩
        obtain ⟨c', hc'⟩ := hK k hk hex
        exact OMA.R_Erdos138_erdos_138_variants_quotient_R1.coloring_restrict_avoid
          (Nat.mul_le_mul_right (Erdos138.W k) hMr) c' hc'

end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1
