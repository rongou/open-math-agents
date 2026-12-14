import OMAReductions.R_arxiv_2101_03537_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2101.03537.R1.H1` (1-Row / 1-Column Ordered Star-Forest Family)

We prove `OMA.R_arxiv_2101_03537_R1.H1`: every `1 × b` or `a × 1` ordered bigraph `H`
satisfies the ordered Erdős-Hajnal property with explicit linear constant
`ε = 1 / (2 * max a b)`.

The proof is completely elementary:
1. For `a = 1` and `b ≥ 1`, partition the first `b * (n / b)` columns into `b` consecutive
   blocks `I k` of length `q = n / b` (`k : Fin b`).
2. Because `G` avoids `H : Bigraph 1 b`, every row `i : Fin m` must miss `H 0 k` on some
   block `I k`, hence be identically `!(H 0 k)` on `I k` (otherwise picking one witness per
   block yields a strictly increasing embedding of `H`).
3. By pigeonhole across the `m` rows over `Fin b`, some block `I k0` is monochromatic of color
   `!(H 0 k0)` across at least `m / b ≥ N / (2 * b)` rows, while `(I k0).card = q ≥ N / (2 * b)`
   whenever `2 * b < N` (and `N ≤ 2 * b` is closed by the small-`N` fallback from `R1`).
4. The `b = 1` case follows immediately from `R1`'s transpose symmetry, and the degenerate
   cases `b = 0` or `a = 0` follow from `R1`'s zero-dimension theorems.
-/

namespace OMAProof.OrderedEH

open scoped Classical
open OMA.S_arxiv_2101_03537 (Bigraph bicomplement Contains)
open OMA.R_arxiv_2101_03537_R1

/-- Every `1 × b` ordered bigraph with `1 ≤ b` satisfies the linear monochromatic submatrix
property with explicit constant `ε = 1 / (2 * b)`. -/
private theorem exists_linear_mono_one_row {b : ℕ} (hb : 1 ≤ b) (H : Bigraph 1 b) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine ⟨1 / (2 * (b : ℝ)), by positivity, fun m n N G hm hn hnoH _ => ?_⟩
  by_cases hNle : N ≤ 2 * b
  · apply exists_mono_of_mul_le_one G _ hm hn
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    exact_mod_cast hNle
  · have hNgt : 2 * b < N := by omega
    let q : ℕ := n / b
    have hbq_le : b * q ≤ n := Nat.mul_div_le n b
    have hN_le_2bq : N ≤ 2 * b * q := by
      have hdiv : b * q + n % b = n := Nat.div_add_mod n b
      have hmod : n % b < b := Nat.mod_lt n (by omega)
      have h2 : N ≤ 2 * (b * q) := by omega
      rwa [← Nat.mul_assoc] at h2
    let I : Fin b → Finset (Fin n) :=
      fun k => Finset.univ.filter (fun j : Fin n => k.val * q ≤ j.val ∧ j.val < (k.val + 1) * q)
    have hI_card : ∀ k : Fin b, (I k).card = q := by
      intro k
      let idx : Fin q → Fin n := fun r =>
        ⟨k.val * q + r.val, by
          have hk1 : (k.val + 1) * q ≤ b * q := Nat.mul_le_mul_right q k.isLt
          have hkr : k.val * q + r.val < (k.val + 1) * q := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left r.isLt (k.val * q)
          exact lt_of_lt_of_le hkr (le_trans hk1 hbq_le)⟩
      have hinj : Function.Injective idx := by
        intro r1 r2 h
        have hv : k.val * q + r1.val = k.val * q + r2.val := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hv)
      have himg : Finset.image idx Finset.univ = I k := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, I, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨Nat.le_add_right _ _, ?_⟩
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left r.isLt (k.val * q)
        · rintro ⟨hlo, hhi⟩
          rw [Nat.add_mul, one_mul] at hhi
          refine ⟨⟨j.val - k.val * q, by omega⟩, Fin.ext ?_⟩
          change k.val * q + (j.val - k.val * q) = j.val
          omega
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hrow : ∀ i : Fin m, ∃ k : Fin b, ∀ j ∈ I k, G i j = !(H 0 k) := by
      intro i
      by_contra hnot
      push Not at hnot
      have hex : ∀ k : Fin b, ∃ j ∈ I k, G i j = H 0 k := by
        intro k
        obtain ⟨j, hj, hne⟩ := hnot k
        refine ⟨j, hj, ?_⟩
        cases h1 : G i j <;> cases h2 : H 0 k <;> simp_all
      let g : Fin b → Fin n := fun k => Classical.choose (hex k)
      have hg_mem : ∀ k : Fin b, g k ∈ I k := fun k => (Classical.choose_spec (hex k)).1
      have hg_val : ∀ k : Fin b, G i (g k) = H 0 k := fun k => (Classical.choose_spec (hex k)).2
      have hg_mono : StrictMono g := by
        intro k1 k2 hk
        have h1 : (g k1).val < (k1.val + 1) * q := (Finset.mem_filter.mp (hg_mem k1)).2.2
        have h2 : (k1.val + 1) * q ≤ k2.val * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hk)
        have h3 : k2.val * q ≤ (g k2).val := (Finset.mem_filter.mp (hg_mem k2)).2.1
        exact Fin.lt_def.mpr (lt_of_lt_of_le h1 (le_trans h2 h3))
      apply hnoH
      refine ⟨fun _ => i, g, ?_, hg_mono, fun x k => ?_⟩
      · intro x1 x2 hx
        rw [Subsingleton.elim x1 x2] at hx
        exact (lt_irrefl _ hx).elim
      · rw [Subsingleton.elim x 0]
        exact hg_val k
    let chooseK : Fin m → Fin b := fun i => Classical.choose (hrow i)
    have hchooseK : ∀ (i : Fin m) (j : Fin n), j ∈ I (chooseK i) → G i j = !(H 0 (chooseK i)) :=
      fun i => Classical.choose_spec (hrow i)
    have hfib : ∃ k0 : Fin b,
        m ≤ b * (Finset.univ.filter (fun i : Fin m => chooseK i = k0)).card := by
      by_contra hlt
      push Not at hlt
      have hsum_eq :
          ∑ k : Fin b, (Finset.univ.filter (fun i : Fin m => chooseK i = k)).card = m := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin b)))
          (f := chooseK) (fun _ _ => Finset.mem_univ _)
        simpa using h.symm
      have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
      have hsum_lt :
          ∑ k : Fin b, b * (Finset.univ.filter (fun i : Fin m => chooseK i = k)).card <
          ∑ _k : Fin b, m :=
        Finset.sum_lt_sum_of_nonempty hne (fun k _ => hlt k)
      rw [← Finset.mul_sum, hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hsum_lt
      exact lt_irrefl _ hsum_lt
    obtain ⟨k0, hk0⟩ := hfib
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => chooseK i = k0)
    refine ⟨S, I k0, !(H 0 k0), ?_, ?_, ?_⟩
    · have hN_le : N ≤ 2 * b * S.card := by
        calc N ≤ m := hm
          _ ≤ b * S.card := hk0
          _ ≤ 2 * (b * S.card) := Nat.le_mul_of_pos_left _ (by norm_num)
          _ = 2 * b * S.card := (Nat.mul_assoc 2 b S.card).symm
      have hR : (N : ℝ) ≤ 2 * (b : ℝ) * (S.card : ℝ) := by exact_mod_cast hN_le
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    · rw [hI_card k0]
      have hR : (N : ℝ) ≤ 2 * (b : ℝ) * (q : ℝ) := by exact_mod_cast hN_le_2bq
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    · intro i hi j hj
      have hki : chooseK i = k0 := (Finset.mem_filter.mp hi).2
      rw [← hki] at hj ⊢
      exact hchooseK i j hj

/-- Proof of `OMA.R_arxiv_2101_03537_R1.H1` for all `a = 1 ∨ b = 1`. -/
private theorem h1_solution : OMA.R_arxiv_2101_03537_R1.H1 := by
  intro a b H h1
  rcases h1 with rfl | rfl
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact exists_linear_mono_of_right_zero H
    · exact exists_linear_mono_one_row hb H
  · apply has_linear_mono_of_transpose
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact exists_linear_mono_of_right_zero (fun j i => H i j)
    · exact exists_linear_mono_one_row ha (fun j i => H i j)

end OMAProof.OrderedEH

theorem OMA.solution : OMA.R_arxiv_2101_03537_R1.H1 :=
  OMAProof.OrderedEH.h1_solution
