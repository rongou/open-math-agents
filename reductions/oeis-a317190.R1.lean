import OMAStatements.S_oeis_a317190
import Mathlib

-- Reduction oeis-a317190.R1 of A317190: Main diagonal of infinite Sudoku-type array A274528.
-- Credit: @Dub-Cee
-- Discrete Telescoping Sum-of-Squares Knife-Edge Reduction (golden-ratio dual weights
-- 1/phi, 1/phi^4, 1/phi^6, 2/phi^5; exact universal constant v + 5/2; zero ray assumptions).
-- H1: even/odd parity balance on lower v-queens.
-- H2: positive overlap density among the three off-diagonal blocking families.

namespace OMA.R_oeis_a317190_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T,
      (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) ≤
        (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) + ε * (t : ℝ)

def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ t ≥ T,
      c * (t : ℝ) +
        (((Finset.Icc 1 t).filter (fun n =>
          (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a (2 * n - k) k = v)).card : ℝ)


lemma exists_array :
    ∃ a : ℕ → ℕ → ℕ, ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c) := by
  let wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  let forbSet :
      ∀ p : ℕ × ℕ, (∀ q : ℕ × ℕ, Prod.Lex (· < ·) (· < ·) q p → ℕ) → Finset ℕ :=
    fun p g =>
      ((Finset.range p.2).attach.image fun s =>
        g (p.1, s.1) (Prod.Lex.right p.1 (Finset.mem_range.mp s.2))) ∪
      ((Finset.range p.1).attach.image fun t =>
        g (t.1, p.2) (Prod.Lex.left _ _ (Finset.mem_range.mp t.2))) ∪
      ((Finset.Icc 1 (min p.2 p.1)).attach.image fun d =>
        g (p.1 - d.1, p.2 - d.1)
          (Prod.Lex.left _ _ (by have hd := Finset.mem_Icc.mp d.2; omega))) ∪
      ((Finset.Icc 1 p.1).attach.image fun d =>
        g (p.1 - d.1, p.2 + d.1)
          (Prod.Lex.left _ _ (by have hd := Finset.mem_Icc.mp d.2; omega)))
  let aFix : ℕ × ℕ → ℕ :=
    wf.fix fun p g => sInf {v : ℕ | v ∉ forbSet p g}
  let a : ℕ → ℕ → ℕ := fun r c => aFix (c, r)
  refine ⟨a, fun r c => ?_⟩
  have ha : a r c = sInf {v : ℕ | v ∉ forbSet (c, r) (fun q _ => aFix q)} :=
    WellFounded.fix_eq wf _ (c, r)
  have hmem : ∀ v, v ∈ forbSet (c, r) (fun q _ => aFix q) ↔
      OMA.S_oeis_a317190.Forbidden a r c v := by
    intro v
    simp only [forbSet, OMA.S_oeis_a317190.Forbidden, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (((⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨d, by omega, by omega, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨d, by omega, by omega, rfl⟩))
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨d, hd0, hdr, hdc, rfl⟩ | ⟨d, hd0, hdc, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
      · exact Or.inl (Or.inr ⟨d, by omega, rfl⟩)
      · exact Or.inr ⟨d, by omega, rfl⟩
  have hset : {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} =
      {v : ℕ | v ∉ forbSet (c, r) (fun q _ => aFix q)} := by
    ext v
    exact (hmem v).not.symm
  have hne : {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v}.Nonempty := by
    rw [hset]
    exact Infinite.exists_notMem_finset _
  rw [hset] at hne
  rw [ha, hset]
  exact ⟨Nat.sInf_mem hne, fun _ hv => Nat.sInf_le hv⟩

lemma col_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r₁ r₂ c : ℕ} (h : a r₁ c = a r₂ c) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hlt
  · exfalso
    exact (ha r₂ c).1 (Or.inl ⟨r₁, hlt, h⟩)
  · exact heq
  · exfalso
    exact (ha r₁ c).1 (Or.inl ⟨r₂, hlt, h.symm⟩)

lemma row_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r c₁ c₂ : ℕ} (h : a r c₁ = a r c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hlt
  · exfalso
    exact (ha r c₂).1 (Or.inr (Or.inl ⟨c₁, hlt, h⟩))
  · exact heq
  · exfalso
    exact (ha r c₁).1 (Or.inr (Or.inl ⟨c₂, hlt, h.symm⟩))

lemma diag_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r₁ c₁ r₂ c₂ : ℕ} (hd : r₁ + c₂ = r₂ + c₁) (h : a r₁ c₁ = a r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hlt
  · exfalso
    refine (ha r₂ c₂).1 (Or.inr (Or.inr (Or.inl ⟨r₂ - r₁, by omega, by omega, by omega, ?_⟩)))
    have hr : r₂ - (r₂ - r₁) = r₁ := by omega
    have hc : c₂ - (r₂ - r₁) = c₁ := by omega
    rw [hr, hc, h]
  · exact ⟨heq, by omega⟩
  · exfalso
    refine (ha r₁ c₁).1 (Or.inr (Or.inr (Or.inl ⟨r₁ - r₂, by omega, by omega, by omega, ?_⟩)))
    have hr : r₁ - (r₁ - r₂) = r₂ := by omega
    have hc : c₁ - (r₁ - r₂) = c₂ := by omega
    rw [hr, hc, h]

lemma main_diag_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) :
    Function.Injective (fun n : ℕ => a n n) :=
  fun x y h => (diag_inj ha (add_comm x y) h).1

lemma anti_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r₁ c₁ r₂ c₂ : ℕ} (hd : r₁ + c₁ = r₂ + c₂) (h : a r₁ c₁ = a r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hlt
  · exfalso
    refine (ha r₂ c₂).1 (Or.inr (Or.inr (Or.inr ⟨c₂ - c₁, by omega, by omega, ?_⟩)))
    have hr : r₂ + (c₂ - c₁) = r₁ := by omega
    have hc : c₂ - (c₂ - c₁) = c₁ := by omega
    rw [hr, hc, h]
  · exact ⟨by omega, heq⟩
  · exfalso
    refine (ha r₁ c₁).1 (Or.inr (Or.inr (Or.inr ⟨c₁ - c₂, by omega, by omega, ?_⟩)))
    have hr : r₁ + (c₁ - c₂) = r₂ := by omega
    have hc : c₁ - (c₁ - c₂) = c₂ := by omega
    rw [hr, hc, h]

lemma diag_uncov_le_v
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {v : ℕ} (hmiss : ∀ n, a n n ≠ v) (t : ℕ) :
    t ≤ v + ((Finset.Icc 1 t).filter (fun n =>
      (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card := by
  have hsplit : ((Finset.Icc 1 t).filter (fun n =>
      (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card +
      ((Finset.Icc 1 t).filter (fun n => ¬ ((∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨
        (∃ k < n, a (2 * n - k) k = v)))).card = (Finset.Icc 1 t).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : (∃ r < x, a r x = v) ∨ (∃ k < x, a x k = v) ∨ ∃ k < x, a (2 * x - k) k = v <;>
        simp [h]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
  have hcard : (Finset.Icc 1 t).card = t := by simp
  have hle : ((Finset.Icc 1 t).filter (fun n => ¬ ((∃ r < n, a r n = v) ∨
      (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v)))).card ≤ v := by
    have hinj : Set.InjOn (fun n => a n n)
        (↑((Finset.Icc 1 t).filter (fun n => ¬ ((∃ r < n, a r n = v) ∨
          (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v)))) : Set ℕ) :=
      fun _ _ _ _ h => main_diag_inj ha h
    have hmap : ∀ n ∈ (Finset.Icc 1 t).filter (fun n => ¬ ((∃ r < n, a r n = v) ∨
        (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))), a n n ∈ Finset.range v := by
      intro n hn
      have hnP : ¬ ((∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨
          (∃ k < n, a (2 * n - k) k = v)) := (Finset.mem_filter.mp hn).2
      have hnotforb : ¬ OMA.S_oeis_a317190.Forbidden a n n v := by
        rintro (⟨r, hr, hrv⟩ | ⟨k, hk, hkv⟩ | ⟨d, hd0, hdn, _, hdv⟩ | ⟨d, hd0, hdn, hdv⟩)
        · exact hnP (Or.inl ⟨r, hr, hrv⟩)
        · exact hnP (Or.inr (Or.inl ⟨k, hk, hkv⟩))
        · exact hmiss (n - d) hdv
        · refine hnP (Or.inr (Or.inr ⟨n - d, by omega, ?_⟩))
          have h2 : 2 * n - (n - d) = n + d := by omega
          rw [h2]
          exact hdv
      have hle_v : a n n ≤ v := (ha n n).2 hnotforb
      have hlt_v : a n n < v := lt_of_le_of_ne hle_v (hmiss n)
      exact Finset.mem_range.mpr hlt_v
    calc
      ((Finset.Icc 1 t).filter (fun n => ¬ ((∃ r < n, a r n = v) ∨
          (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v)))).card
          ≤ (Finset.range v).card := Finset.card_le_card_of_injOn (fun n => a n n) hmap hinj
      _ = v := Finset.card_range v
  omega

lemma telescoping_sum (x N : ℕ) (hx : 1 ≤ x) (hxN : x ≤ N) :
    ∑ t ∈ Finset.Ico x N, (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) = 1 / (x : ℝ) - 1 / (N : ℝ) := by
  induction N, hxN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_le_iff.mp hx) hk)
    push_cast
    field_simp
    ring

lemma telescoping_sum_indicator (x N : ℕ) (hx : 1 ≤ x) :
    ∑ t ∈ Finset.Ico 1 N, (if x ≤ t then (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) else 0) =
      if x < N then 1 / (x : ℝ) - 1 / (N : ℝ) else 0 := by
  split_ifs with hxN
  · have hsum : ∑ t ∈ Finset.Ico 1 N, (if x ≤ t then (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) else 0) =
        ∑ t ∈ Finset.Ico x N, (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hsum, telescoping_sum x N hx (le_of_lt hxN)]
  · apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [if_neg]
    omega

lemma T_nonneg (x N : ℕ) (hx : 1 ≤ x) :
    0 ≤ if x < N then (1 : ℝ) / (x : ℝ) - 1 / (N : ℝ) else 0 := by
  split_ifs with hxN
  · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
    have hxN_r : (x : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hxN)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hx_pos hxN_r
  · exact le_rfl

lemma T_le_one (x N : ℕ) (hx : 1 ≤ x) (hN : 1 ≤ N) :
    (if x < N then (1 : ℝ) / (x : ℝ) - 1 / (N : ℝ) else 0) ≤ 1 := by
  split_ifs with hxN
  · have hx_ge : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : (1 : ℝ) / (x : ℝ) ≤ 1 := by simpa using one_div_le_one_div_of_le one_pos hx_ge
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · norm_num

lemma sos_upper {φ : ℝ} (hφ_sq : φ ^ 2 = φ + 1) (hφ_pos : 0 < φ)
    {r c N : ℕ} (hr : 1 ≤ r) (hrc : r < c) (hN : 2 ≤ N) :
    (if c < N then (1 : ℝ) / (c : ℝ) - 1 / (N : ℝ) else 0) ≤
      (1 / φ) * (if c < N then (1 : ℝ) / (c : ℝ) - 1 / (N : ℝ) else 0) +
      (1 / φ ^ 4) * (if r < N then (1 : ℝ) / (r : ℝ) - 1 / (N : ℝ) else 0) +
      (1 / φ ^ 6) * (if c - r < N then (1 : ℝ) / ((c - r : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
  have hc1 : 1 ≤ c := le_trans hr (le_of_lt hrc)
  have hcr1 : 1 ≤ c - r := by omega
  by_cases hcN : c < N
  · have hrN : r < N := lt_trans hrc hcN
    have hcrN : c - r < N := lt_of_le_of_lt (Nat.sub_le c r) hcN
    rw [if_pos hcN, if_pos hrN, if_pos hcrN]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcr_pos : (0 : ℝ) < ((c : ℝ) - (r : ℝ)) := by
      have : (r : ℝ) < (c : ℝ) := Nat.cast_lt.mpr hrc
      linarith
    have hsub : ((c - r : ℕ) : ℝ) = (c : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrc)
    rw [hsub]
    have hφ3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hφ_sq
    have hφ4 : φ ^ 4 = 3 * φ + 2 := by linear_combination φ * hφ3 + 2 * hφ_sq
    have hφ5 : φ ^ 5 = 5 * φ + 3 := by linear_combination φ * hφ4 + 3 * hφ_sq
    have hφ6 : φ ^ 6 = 8 * φ + 5 := by linear_combination φ * hφ5 + 5 * hφ_sq
    have hdiff :
        (1 / φ) * (1 / (c : ℝ) - 1 / (N : ℝ)) +
          (1 / φ ^ 4) * (1 / (r : ℝ) - 1 / (N : ℝ)) +
          (1 / φ ^ 6) * (1 / ((c : ℝ) - (r : ℝ)) - 1 / (N : ℝ)) -
          (1 / (c : ℝ) - 1 / (N : ℝ)) =
        (2 / φ ^ 5) / (N : ℝ) +
          (φ ^ 2 * (r : ℝ) - φ * (c : ℝ)) ^ 2 /
            ((c : ℝ) * φ ^ 6 * (r : ℝ) * ((c : ℝ) - (r : ℝ))) := by
      field_simp
      ring_nf
      simp only [hφ6, hφ5, hφ4, hφ3, hφ_sq]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  · rw [if_neg hcN]
    have h1 := T_nonneg r N hr
    have h2 := T_nonneg (c - r) N hcr1
    positivity

lemma sos_lower {φ : ℝ} (hφ_sq : φ ^ 2 = φ + 1) (hφ_pos : 0 < φ) (hφ_lt : φ < 2)
    {r c N : ℕ} (hc : 1 ≤ c) (hcr : c < r) (hN : 2 ≤ N) :
    (if r < N then (1 : ℝ) / (r : ℝ) - 1 / (N : ℝ) else 0) +
      (1 / 2 : ℝ) * (if (r + c + 1) / 2 < N then (1 : ℝ) / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) ≤
      (1 / φ) * (if c < N then (1 : ℝ) / (c : ℝ) - 1 / (N : ℝ) else 0) +
      (1 / φ ^ 4) * (if r < N then (1 : ℝ) / (r : ℝ) - 1 / (N : ℝ) else 0) +
      (2 / φ ^ 5) * (if r - c < N then (1 : ℝ) / ((r - c : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
  have hr1 : 1 ≤ r := le_trans hc (le_of_lt hcr)
  have hrc1 : 1 ≤ r - c := by omega
  have hcm : c < (r + c + 1) / 2 := by omega
  have hmr : (r + c + 1) / 2 ≤ r := by omega
  have hm1 : 1 ≤ (r + c + 1) / 2 := le_trans hc (le_of_lt hcm)
  by_cases hmN : (r + c + 1) / 2 < N
  · by_cases hrN : r < N
    · have hcN : c < N := lt_trans hcr hrN
      have hrcN : r - c < N := lt_of_le_of_lt (Nat.sub_le r c) hrN
      rw [if_pos hrN, if_pos hmN, if_pos hcN, if_pos hrcN]
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hm_pos : (0 : ℝ) < (((r + c + 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrc_pos : (0 : ℝ) < ((r : ℝ) - (c : ℝ)) := by
        have : (c : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hcr
        linarith
      have hsub : ((r - c : ℕ) : ℝ) = (r : ℝ) - (c : ℝ) := Nat.cast_sub (le_of_lt hcr)
      rw [hsub]
      have h2m : (r : ℝ) + (c : ℝ) ≤ 2 * (((r + c + 1) / 2 : ℕ) : ℝ) := by
        have hnat : r + c ≤ 2 * ((r + c + 1) / 2) := by omega
        exact_mod_cast hnat
      have hm_bound : (1 : ℝ) / (((r + c + 1) / 2 : ℕ) : ℝ) ≤ 2 / ((r : ℝ) + (c : ℝ)) := by
        rw [div_le_div_iff₀ hm_pos (by positivity)]
        linarith
      have hφ3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hφ_sq
      have hφ4 : φ ^ 4 = 3 * φ + 2 := by linear_combination φ * hφ3 + 2 * hφ_sq
      have hφ5 : φ ^ 5 = 5 * φ + 3 := by linear_combination φ * hφ4 + 3 * hφ_sq
      have hφ6 : φ ^ 6 = 8 * φ + 5 := by linear_combination φ * hφ5 + 5 * hφ_sq
      have hφ7 : φ ^ 7 = 13 * φ + 8 := by linear_combination φ * hφ6 + 8 * hφ_sq
      have hdiff :
          (1 / φ) * (1 / (c : ℝ) - 1 / (N : ℝ)) +
            (1 / φ ^ 4) * (1 / (r : ℝ) - 1 / (N : ℝ)) +
            (2 / φ ^ 5) * (1 / ((r : ℝ) - (c : ℝ)) - 1 / (N : ℝ)) -
            ((1 / (r : ℝ) - 1 / (N : ℝ)) + (1 / 2 : ℝ) * (2 / ((r : ℝ) + (c : ℝ)) - 1 / (N : ℝ))) =
          (1 / 2 + 1 / φ ^ 6) / (N : ℝ) +
            ((r : ℝ) - φ * (c : ℝ)) ^ 2 * (φ ^ 4 * (r : ℝ) + (φ + 2) * (c : ℝ)) /
              ((c : ℝ) * φ ^ 5 * (r : ℝ) * (((r : ℝ) - (c : ℝ)) * ((r : ℝ) + (c : ℝ)))) := by
        field_simp
        ring_nf
        simp only [hφ7, hφ6, hφ5, hφ4, hφ3, hφ_sq]
        ring
      have hnonneg :
          0 ≤ (1 / 2 + 1 / φ ^ 6) / (N : ℝ) +
            ((r : ℝ) - φ * (c : ℝ)) ^ 2 * (φ ^ 4 * (r : ℝ) + (φ + 2) * (c : ℝ)) /
              ((c : ℝ) * φ ^ 5 * (r : ℝ) * (((r : ℝ) - (c : ℝ)) * ((r : ℝ) + (c : ℝ)))) := by
        positivity
      rw [← hdiff] at hnonneg
      linarith
    · have hcN : c < N := lt_trans hcm hmN
      rw [if_neg hrN, if_pos hmN, if_pos hcN]
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have hcm_r : (c : ℝ) ≤ (((r + c + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hcm)
      have h1 : (1 : ℝ) / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ) ≤ 1 / (c : ℝ) - 1 / (N : ℝ) := by
        linarith [one_div_le_one_div_of_le hc_pos hcm_r]
      have h2 : (1 / 2 : ℝ) ≤ 1 / φ :=
        one_div_le_one_div_of_le hφ_pos (le_of_lt hφ_lt)
      have hm_pos_diff : 0 ≤ (1 : ℝ) / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ) := by
        have := T_nonneg ((r + c + 1) / 2) N hm1
        simpa [hmN] using this
      have h3 : (1 / 2 : ℝ) * (1 / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ)) ≤
          (1 / φ) * (1 / (c : ℝ) - 1 / (N : ℝ)) := by
        calc
          (1 / 2 : ℝ) * (1 / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ))
              ≤ (1 / φ) * (1 / (((r + c + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hm_pos_diff
          _ ≤ (1 / φ) * (1 / (c : ℝ) - 1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 := mul_nonneg (by positivity : 0 ≤ 2 / φ ^ 5) (T_nonneg (r - c) N hrc1)
      linarith
  · have hrN : ¬ (r < N) := by omega
    rw [if_neg hrN, if_neg hmN]
    have h1 := mul_nonneg (by positivity : 0 ≤ 1 / φ) (T_nonneg c N hc)
    have h2 := mul_nonneg (by positivity : 0 ≤ 1 / φ ^ 4) (T_nonneg r N hr1)
    have h3 := mul_nonneg (by positivity : 0 ≤ 2 / φ ^ 5) (T_nonneg (r - c) N hrc1)
    linarith

lemma discrete_thm3 (a : ℕ → ℕ → ℕ)
    (hcol : ∀ {r₁ r₂ c : ℕ}, a r₁ c = a r₂ c → r₁ = r₂)
    (hrow : ∀ {r c₁ c₂ : ℕ}, a r c₁ = a r c₂ → c₁ = c₂)
    (hdiag : ∀ {r₁ c₁ r₂ c₂ : ℕ}, r₁ + c₂ = r₂ + c₁ → a r₁ c₁ = a r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)
    (hanti : ∀ {r₁ c₁ r₂ c₂ : ℕ}, r₁ + c₁ = r₂ + c₂ → a r₁ c₁ = a r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)
    (v N : ℕ) (hN : 2 ≤ N) :
    ∑ t ∈ Finset.Ico 1 N,
      ((((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
       (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
       (1 / 2 : ℝ) * (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
       (1 / 2 : ℝ) * (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) -
       (t : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) ≤ 5 / 2 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    ring_nf
    rw [h5]
    ring
  have hφ_pos : 0 < φ := by positivity
  have hφ_lt : φ < 2 := by
    have hsqrt_lt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp only [φ]
    linarith
  have hφ3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hφ_sq
  have hφ4 : φ ^ 4 = 3 * φ + 2 := by linear_combination φ * hφ3 + 2 * hφ_sq
  have hφ5 : φ ^ 5 = 5 * φ + 3 := by linear_combination φ * hφ4 + 3 * hφ_sq
  have hφ6 : φ ^ 6 = 8 * φ + 5 := by linear_combination φ * hφ5 + 5 * hφ_sq
  have hweight_sum : 1 / φ + 1 / φ ^ 4 + 1 / φ ^ 6 + 2 / φ ^ 5 = 1 := by
    field_simp
    linarith
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * N)) ×ˢ (Finset.range N)).filter (fun p => p.1 ≠ p.2 ∧ a p.1 p.2 = v)
  have hC_eq : ∀ t ∈ Finset.Ico 1 N,
      ((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card =
      (S.filter (fun p => p.1 < p.2 ∧ p.2 ≤ t)).card := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    symm
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.2.2⟩, p.1, hp.2.1, hp.1.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have h1 : a p₁.1 p₁.2 = v := hp₁.1.2.2
      have h2 : a p₂.1 p₂.2 = v := hp₂.1.2.2
      have hr : p₁.1 = p₂.1 := hcol (by rw [← heq] at h2; exact h1.trans h2.symm)
      exact Prod.ext hr heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨r, hrn, har⟩
      refine ⟨(r, n), ?_, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, har⟩, hrn, hn.1.2⟩
  have hR_eq : ∀ t ∈ Finset.Ico 1 N,
      ((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card =
      (S.filter (fun p => p.2 < p.1 ∧ p.1 ≤ t)).card := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    symm
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.2.2⟩, p.2, hp.2.1, hp.1.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have h1 : a p₁.1 p₁.2 = v := hp₁.1.2.2
      have h2 : a p₂.1 p₂.2 = v := hp₂.1.2.2
      have hc : p₁.2 = p₂.2 := hrow (by rw [← heq] at h2; exact h1.trans h2.symm)
      exact Prod.ext heq hc
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨k, hkn, hak⟩
      refine ⟨(n, k), ?_, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hak⟩, hkn, hn.1.2⟩
  have hA_eq : ∀ t ∈ Finset.Ico 1 N,
      ((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card =
      ((S.filter (fun p => p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t)).filter
        (fun p => (p.1 + p.2) % 2 = 0)).card := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    symm
    refine Finset.card_bij (fun p _ => (p.1 + p.2) / 2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      have h2m : 2 * ((p.1 + p.2) / 2) = p.1 + p.2 := by omega
      have ha_eq : 2 * ((p.1 + p.2) / 2) - p.2 = p.1 := by omega
      refine ⟨⟨by omega, by omega⟩, p.2, by omega, ?_⟩
      rw [ha_eq]
      exact hp.1.1.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by omega
      have ha : a p₁.1 p₁.2 = a p₂.1 p₂.2 := hp₁.1.1.2.2.trans hp₂.1.1.2.2.symm
      rcases hanti hsum ha with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨c, hcm, hac⟩
      refine ⟨(2 * m - c, c), ?_, by omega⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, hac⟩, by omega, by omega⟩, by omega⟩
  have hO_eq : ∀ t ∈ Finset.Ico 1 N,
      ((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card =
      ((S.filter (fun p => p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t)).filter
        (fun p => (p.1 + p.2) % 2 ≠ 0)).card := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    symm
    refine Finset.card_bij (fun p _ => (p.1 + p.2) / 2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hp ⊢
      have ha_eq : 2 * ((p.1 + p.2) / 2) + 1 - p.2 = p.1 := by omega
      refine ⟨by omega, p.2, by omega, ?_⟩
      rw [ha_eq]
      exact hp.1.1.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by omega
      have ha : a p₁.1 p₁.2 = a p₂.1 p₂.2 := hp₁.1.1.2.2.trans hp₂.1.1.2.2.symm
      rcases hanti hsum ha with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨c, hcm, hac⟩
      refine ⟨(2 * m + 1 - c, c), ?_, by omega⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, hac⟩, by omega, by omega⟩, by omega⟩
  have hAO_eq : ∀ t ∈ Finset.Ico 1 N,
      (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
      (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) =
      ((S.filter (fun p => p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t)).card : ℝ) := by
    intro t ht
    rw [hA_eq t ht, hO_eq t ht, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  let w : ℕ → ℝ := fun t => (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  have hLHS_rewrite :
      ∑ t ∈ Finset.Ico 1 N,
        ((((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
         (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
         (1 / 2 : ℝ) * (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
         (1 / 2 : ℝ) * (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) -
         (t : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) =
      (∑ p ∈ S, ∑ t ∈ Finset.Ico 1 N,
        ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
         (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
         (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0))) -
      ∑ t ∈ Finset.Ico 1 N, (t : ℝ) * w t := by
    have hsum_t :
        ∑ t ∈ Finset.Ico 1 N,
          ((((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
           (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
           (1 / 2 : ℝ) * (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
           (1 / 2 : ℝ) * (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) -
           (t : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) =
        ∑ t ∈ Finset.Ico 1 N,
          (((S.filter (fun p => p.1 < p.2 ∧ p.2 ≤ t)).card : ℝ) * w t +
           ((S.filter (fun p => p.2 < p.1 ∧ p.1 ≤ t)).card : ℝ) * w t +
           ((S.filter (fun p => p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t)).card : ℝ) * ((1 / 2 : ℝ) * w t) -
           (t : ℝ) * w t) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hAO := hAO_eq t ht
      rw [hC_eq t ht, hR_eq t ht]
      dsimp only [w]
      linear_combination (1 / ((t : ℝ) * ((t : ℝ) + 1))) * ((1 / 2 : ℝ) * hAO)
    rw [hsum_t, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have h1 : ((S.filter (fun p => p.1 < p.2 ∧ p.2 ≤ t)).card : ℝ) * w t =
        ∑ p ∈ S, if p.1 < p.2 ∧ p.2 ≤ t then w t else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp
    have h2 : ((S.filter (fun p => p.2 < p.1 ∧ p.1 ≤ t)).card : ℝ) * w t =
        ∑ p ∈ S, if p.2 < p.1 ∧ p.1 ≤ t then w t else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp
    have h3 : ((S.filter (fun p => p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t)).card : ℝ) * ((1 / 2 : ℝ) * w t) =
        ∑ p ∈ S, if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hRHS_bound :
      ∑ t ∈ Finset.Ico 1 N, (t : ℝ) * w t ≥
      ∑ p ∈ S, ∑ t ∈ Finset.Ico 1 N,
        ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
         (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
         (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
         (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun t ht => ?_)
    rw [Finset.mem_Ico] at ht
    have hw_nonneg : 0 ≤ w t := by
      dsimp only [w]
      positivity
    have h_card1 : (S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ t)).card ≤ t := by
      calc (S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ t)).card
          ≤ (Finset.Icc 1 t).card := by
            refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_coe, Finset.mem_Icc] at hp ⊢
              exact hp.2
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_coe, S] at hp₁ hp₂
              dsimp only at heq
              exact Prod.ext (hcol (by rw [← heq] at hp₂; exact hp₁.1.2.2.trans hp₂.1.2.2.symm)) heq
        _ = t := by simp
    have h_card2 : (S.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ t)).card ≤ t := by
      calc (S.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ t)).card
          ≤ (Finset.Icc 1 t).card := by
            refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_coe, Finset.mem_Icc] at hp ⊢
              exact hp.2
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_coe, S] at hp₁ hp₂
              dsimp only at heq
              exact Prod.ext heq (hrow (by rw [← heq] at hp₂; exact hp₁.1.2.2.trans hp₂.1.2.2.symm))
        _ = t := by simp
    have h_card3 : (S.filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ t)).card ≤ t := by
      calc (S.filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ t)).card
          ≤ (Finset.Icc 1 t).card := by
            refine Finset.card_le_card_of_injOn (fun p => p.2 - p.1) ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_coe, Finset.mem_Icc] at hp ⊢
              omega
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_coe, S] at hp₁ hp₂
              dsimp only at heq
              have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by omega
              have ha : a p₁.1 p₁.2 = a p₂.1 p₂.2 := hp₁.1.2.2.trans hp₂.1.2.2.symm
              rcases hdiag hsum ha with ⟨h1, h2⟩
              exact Prod.ext h1 h2
        _ = t := by simp
    have h_card4 : (S.filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ t)).card ≤ t := by
      calc (S.filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ t)).card
          ≤ (Finset.Icc 1 t).card := by
            refine Finset.card_le_card_of_injOn (fun p => p.1 - p.2) ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_coe, Finset.mem_Icc] at hp ⊢
              omega
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_coe, S] at hp₁ hp₂
              dsimp only at heq
              have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by omega
              have ha : a p₁.1 p₁.2 = a p₂.1 p₂.2 := hp₁.1.2.2.trans hp₂.1.2.2.symm
              rcases hdiag hsum ha with ⟨h1, h2⟩
              exact Prod.ext h1 h2
        _ = t := by simp
    have hsum_split :
        ∑ p ∈ S,
          ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
           (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
           (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
           (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) =
        ((S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ t)).card : ℝ) * ((1 / φ) * w t) +
        ((S.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ t)).card : ℝ) * ((1 / φ ^ 4) * w t) +
        ((S.filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ t)).card : ℝ) * ((1 / φ ^ 6) * w t) +
        ((S.filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ t)).card : ℝ) * ((2 / φ ^ 5) * w t) := by
      simp only [Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
      · refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
      · refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
      · refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
    rw [hsum_split]
    have hc1r : ((S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ t)).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h_card1
    have hc2r : ((S.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ t)).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h_card2
    have hc3r : ((S.filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ t)).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h_card3
    have hc4r : ((S.filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ t)).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h_card4
    calc
      ((S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ t)).card : ℝ) * ((1 / φ) * w t) +
        ((S.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ t)).card : ℝ) * ((1 / φ ^ 4) * w t) +
        ((S.filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ t)).card : ℝ) * ((1 / φ ^ 6) * w t) +
        ((S.filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ t)).card : ℝ) * ((2 / φ ^ 5) * w t)
          ≤ (t : ℝ) * ((1 / φ) * w t) + (t : ℝ) * ((1 / φ ^ 4) * w t) +
            (t : ℝ) * ((1 / φ ^ 6) * w t) + (t : ℝ) * ((2 / φ ^ 5) * w t) := by
          gcongr
      _ = (1 / φ + 1 / φ ^ 4 + 1 / φ ^ 6 + 2 / φ ^ 5) * ((t : ℝ) * w t) := by ring
      _ = (t : ℝ) * w t := by rw [hweight_sum, one_mul]
  have hpointwise : ∀ p ∈ S,
      ∑ t ∈ Finset.Ico 1 N,
        ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
         (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
         (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0)) ≤
      ∑ t ∈ Finset.Ico 1 N,
        ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
         (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
         (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
         (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) +
      (if p.1 = 0 then (1 : ℝ) else 0) + (if p.2 = 0 then (3 / 2 : ℝ) else 0) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
    have hN1 : 1 ≤ N := by omega
    have hRHS_nonneg : 0 ≤ ∑ t ∈ Finset.Ico 1 N,
        ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
         (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
         (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
         (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) := by
      refine Finset.sum_nonneg (fun t _ => ?_)
      have hw : 0 ≤ w t := by dsimp only [w]; positivity
      positivity
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hp2_ge : 1 ≤ p.2 := by omega
      have hnot21 : ¬ (p.2 < p.1) := by omega
      have hLHS_p :
          ∑ t ∈ Finset.Ico 1 N,
            ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
             (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
             (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0)) =
          if p.2 < N then (1 : ℝ) / (p.2 : ℝ) - 1 / (N : ℝ) else 0 := by
        have h_eq :
            ∑ t ∈ Finset.Ico 1 N,
              ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
               (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
               (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0)) =
            ∑ t ∈ Finset.Ico 1 N, (if p.2 ≤ t then w t else 0) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp [h12, hnot21]
        rw [h_eq]
        exact telescoping_sum_indicator p.2 N hp2_ge
      rw [hLHS_p]
      by_cases hp1_zero : p.1 = 0
      · have hle1 := T_le_one p.2 N hp2_ge hN1
        rw [if_pos hp1_zero]
        have h3 : (0 : ℝ) ≤ if p.2 = 0 then (3 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have hp1_ge : 1 ≤ p.1 := Nat.pos_of_ne_zero hp1_zero
        have hp21_ge : 1 ≤ p.2 - p.1 := by omega
        have hRHS_p :
            ∑ t ∈ Finset.Ico 1 N,
              ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
               (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
               (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
               (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) =
            (1 / φ) * (if p.2 < N then (1 : ℝ) / (p.2 : ℝ) - 1 / (N : ℝ) else 0) +
            (1 / φ ^ 4) * (if p.1 < N then (1 : ℝ) / (p.1 : ℝ) - 1 / (N : ℝ) else 0) +
            (1 / φ ^ 6) * (if p.2 - p.1 < N then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
          have hs1 : ∑ t ∈ Finset.Ico 1 N, (if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) =
              (1 / φ) * (if p.2 < N then (1 : ℝ) / (p.2 : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator p.2 N hp2_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [hp2_ge, true_and]
              split_ifs <;> ring)
          have hs2 : ∑ t ∈ Finset.Ico 1 N, (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) =
              (1 / φ ^ 4) * (if p.1 < N then (1 : ℝ) / (p.1 : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator p.1 N hp1_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [hp1_ge, true_and]
              split_ifs <;> ring)
          have hs3 : ∑ t ∈ Finset.Ico 1 N, (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) =
              (1 / φ ^ 6) * (if p.2 - p.1 < N then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator (p.2 - p.1) N hp21_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [h12, true_and]
              split_ifs <;> ring)
          have hs4 : ∑ t ∈ Finset.Ico 1 N, (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            simp [hnot21]
          simp only [Finset.sum_add_distrib, hs1, hs2, hs3, hs4, add_zero]
        rw [hRHS_p]
        have hsos := sos_upper hφ_sq hφ_pos hp1_ge h12 hN
        have hzero1 : (0 : ℝ) ≤ if p.1 = 0 then (1 : ℝ) else 0 := by rw [if_neg hp1_zero]
        have hzero2 : (0 : ℝ) ≤ if p.2 = 0 then (3 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    · have hp1_ge : 1 ≤ p.1 := by omega
      have hnot12 : ¬ (p.1 < p.2) := by omega
      have hm_ge : 1 ≤ (p.1 + p.2 + 1) / 2 := by omega
      have hLHS_p :
          ∑ t ∈ Finset.Ico 1 N,
            ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
             (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
             (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0)) =
          (if p.1 < N then (1 : ℝ) / (p.1 : ℝ) - 1 / (N : ℝ) else 0) +
          (1 / 2 : ℝ) * (if (p.1 + p.2 + 1) / 2 < N then (1 : ℝ) / (((p.1 + p.2 + 1) / 2 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
        have h_eq1 :
            ∑ t ∈ Finset.Ico 1 N,
              ((if p.1 < p.2 ∧ p.2 ≤ t then w t else 0) +
               (if p.2 < p.1 ∧ p.1 ≤ t then w t else 0) +
               (if p.2 < p.1 ∧ (p.1 + p.2 + 1) / 2 ≤ t then (1 / 2 : ℝ) * w t else 0)) =
            (∑ t ∈ Finset.Ico 1 N, (if p.1 ≤ t then w t else 0)) +
            (1 / 2 : ℝ) * (∑ t ∈ Finset.Ico 1 N, (if (p.1 + p.2 + 1) / 2 ≤ t then w t else 0)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp [h21, hnot12]
        rw [h_eq1, telescoping_sum_indicator p.1 N hp1_ge,
            telescoping_sum_indicator ((p.1 + p.2 + 1) / 2) N hm_ge]
      rw [hLHS_p]
      by_cases hp2_zero : p.2 = 0
      · have hle1 := T_le_one p.1 N hp1_ge hN1
        have hle2 := T_le_one ((p.1 + p.2 + 1) / 2) N hm_ge hN1
        rw [if_pos hp2_zero]
        have hzero1 : (0 : ℝ) ≤ if p.1 = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have hp2_ge : 1 ≤ p.2 := Nat.pos_of_ne_zero hp2_zero
        have hp12_ge : 1 ≤ p.1 - p.2 := by omega
        have hRHS_p :
            ∑ t ∈ Finset.Ico 1 N,
              ((if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) +
               (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) +
               (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) +
               (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0)) =
            (1 / φ) * (if p.2 < N then (1 : ℝ) / (p.2 : ℝ) - 1 / (N : ℝ) else 0) +
            (1 / φ ^ 4) * (if p.1 < N then (1 : ℝ) / (p.1 : ℝ) - 1 / (N : ℝ) else 0) +
            (2 / φ ^ 5) * (if p.1 - p.2 < N then (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
          have hs1 : ∑ t ∈ Finset.Ico 1 N, (if 1 ≤ p.2 ∧ p.2 ≤ t then (1 / φ) * w t else 0) =
              (1 / φ) * (if p.2 < N then (1 : ℝ) / (p.2 : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator p.2 N hp2_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [hp2_ge, true_and]
              split_ifs <;> ring)
          have hs2 : ∑ t ∈ Finset.Ico 1 N, (if 1 ≤ p.1 ∧ p.1 ≤ t then (1 / φ ^ 4) * w t else 0) =
              (1 / φ ^ 4) * (if p.1 < N then (1 : ℝ) / (p.1 : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator p.1 N hp1_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [hp1_ge, true_and]
              split_ifs <;> ring)
          have hs3 : ∑ t ∈ Finset.Ico 1 N, (if p.1 < p.2 ∧ p.2 - p.1 ≤ t then (1 / φ ^ 6) * w t else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            simp [hnot12]
          have hs4 : ∑ t ∈ Finset.Ico 1 N, (if p.2 < p.1 ∧ p.1 - p.2 ≤ t then (2 / φ ^ 5) * w t else 0) =
              (2 / φ ^ 5) * (if p.1 - p.2 < N then (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) - 1 / (N : ℝ) else 0) := by
            rw [← telescoping_sum_indicator (p.1 - p.2) N hp12_ge, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by
              simp only [h21, true_and]
              split_ifs <;> ring)
          simp only [Finset.sum_add_distrib, hs1, hs2, hs3, hs4, add_zero]
        rw [hRHS_p]
        have hsos := sos_lower hφ_sq hφ_pos hφ_lt hp2_ge h21 hN
        have hzero1 : (0 : ℝ) ≤ if p.1 = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hzero2 : (0 : ℝ) ≤ if p.2 = 0 then (3 / 2 : ℝ) else 0 := by rw [if_neg hp2_zero]
        linarith
  have hsum_pointwise := Finset.sum_le_sum (fun p hp => hpointwise p hp)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pointwise
  have hrow0 : ∑ p ∈ S, (if p.1 = 0 then (1 : ℝ) else 0) ≤ 1 := by
    have hcard : (S.filter (fun p => p.1 = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have hc : p₁.2 = p₂.2 := hrow (by
        have h1 : a 0 p₁.2 = v := by rw [← hp₁.2]; exact hp₁.1.2.2
        have h2 : a 0 p₂.2 = v := by rw [← hp₂.2]; exact hp₂.1.2.2
        exact h1.trans h2.symm)
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) hc
    have h_eq : ∑ p ∈ S, (if p.1 = 0 then (1 : ℝ) else 0) = ((S.filter (fun p => p.1 = 0)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
    rw [h_eq]
    exact_mod_cast hcard
  have hcol0 : ∑ p ∈ S, (if p.2 = 0 then (3 / 2 : ℝ) else 0) ≤ 3 / 2 := by
    have hcard : (S.filter (fun p => p.2 = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      simp only [Finset.mem_filter, S] at hp₁ hp₂
      have hr : p₁.1 = p₂.1 := hcol (by
        have h1 : a p₁.1 0 = v := by rw [← hp₁.2]; exact hp₁.1.2.2
        have h2 : a p₂.1 0 = v := by rw [← hp₂.2]; exact hp₂.1.2.2
        exact h1.trans h2.symm)
      exact Prod.ext hr (hp₁.2.trans hp₂.2.symm)
    have h_eq : ∑ p ∈ S, (if p.2 = 0 then (3 / 2 : ℝ) else 0) =
        ((S.filter (fun p => p.2 = 0)).card : ℝ) * (3 / 2 : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)
    rw [h_eq]
    have hcard_r : ((S.filter (fun p => p.2 = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  linarith

lemma dyadic_harmonic (T k : ℕ) (hT : 1 ≤ T) :
    (k : ℝ) / 2 ≤ ∑ t ∈ Finset.Ico T (T * 2 ^ k), (1 : ℝ) / ((t : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : T ≤ T * 2 ^ k := Nat.le_mul_of_pos_right T (pow_pos (by norm_num) k)
    have hle2 : T * 2 ^ k ≤ T * 2 ^ (k + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.le_mul_of_pos_right (T * 2 ^ k) (by norm_num)
    rw [← Finset.sum_Ico_consecutive _ hle1 hle2]
    have hblock : (1 / 2 : ℝ) ≤ ∑ t ∈ Finset.Ico (T * 2 ^ k) (T * 2 ^ (k + 1)), (1 : ℝ) / ((t : ℝ) + 1) := by
      have hterm : ∀ t ∈ Finset.Ico (T * 2 ^ k) (T * 2 ^ (k + 1)),
          (1 : ℝ) / ((T * 2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((t : ℝ) + 1) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have h2 : (t : ℝ) + 1 ≤ ((T * 2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast ht.2
        exact one_div_le_one_div_of_le h1 h2
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
      have hlen : T * 2 ^ (k + 1) - T * 2 ^ k = T * 2 ^ k := by
        rw [pow_succ, mul_two, mul_add]
        omega
      rw [hlen] at hsum_ge
      have hT_pos : (0 : ℝ) < ((T * 2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hT (pow_pos (by norm_num) k)
      have heq : ((T * 2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((T * 2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        field_simp
      linarith
    push_cast
    linarith

lemma surj_of_H1_H2 {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    (hcol : ∀ {r₁ r₂ c : ℕ}, a r₁ c = a r₂ c → r₁ = r₂)
    (hrow : ∀ {r c₁ c₂ : ℕ}, a r c₁ = a r c₂ → c₁ = c₂)
    (hdiag : ∀ {r₁ c₁ r₂ c₂ : ℕ}, r₁ + c₂ = r₂ + c₁ → a r₁ c₁ = a r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)
    (hanti : ∀ {r₁ c₁ r₂ c₂ : ℕ}, r₁ + c₁ = r₂ + c₂ → a r₁ c₁ = a r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)
    (huncov : ∀ {v : ℕ}, (∀ n, a n n ≠ v) → ∀ t : ℕ,
      t ≤ v + ((Finset.Icc 1 t).filter (fun n =>
        (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card)
    (h1 : H1) (h2 : H2) :
    Function.Surjective (fun n : ℕ => a n n) := by
  by_contra hnsurj
  rw [Function.Surjective] at hnsurj
  push Not at hnsurj
  rcases hnsurj with ⟨v, hmiss⟩
  rcases h2 a ha v with ⟨c, hc_pos, T₂, hT₂⟩
  rcases h1 a ha v c hc_pos with ⟨T₁, hT₁⟩
  let T₀ : ℕ := max (max T₁ T₂) 1
  have hT₀_1 : T₁ ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀_2 : T₂ ≤ T₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₀_pos : 1 ≤ T₀ := le_max_right _ _
  let f : ℕ → ℝ := fun t =>
    ((((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
     (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
     (1 / 2 : ℝ) * (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
     (1 / 2 : ℝ) * (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) -
     (t : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1))
  have h_pt_high : ∀ t ≥ T₀,
      (c / 2) / ((t : ℝ) + 1) - (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) ≤ f t := by
    intro t ht
    have ht1 : T₁ ≤ t := le_trans hT₀_1 ht
    have ht2 : T₂ ≤ t := le_trans hT₀_2 ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hT₀_pos ht)
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have h1_t := hT₁ t ht1
    have h2_t := hT₂ t ht2
    have hu_t : (t : ℝ) ≤ (v : ℝ) +
        (((Finset.Icc 1 t).filter (fun n =>
          (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card : ℝ) := by
      exact_mod_cast huncov hmiss t
    have hnum : (c / 2) * (t : ℝ) - (v : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
        (1 / 2 : ℝ) * (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) +
        (1 / 2 : ℝ) * (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) -
        (t : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) + 1))
    have h_lhs_eq : ((c / 2) * (t : ℝ) - (v : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) =
        (c / 2) / ((t : ℝ) + 1) - (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
      field_simp
    dsimp only [f]
    linarith
  have h_pt_low : ∀ t ∈ Finset.Ico 1 T₀, (-1 : ℝ) ≤ f t := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht.1
    have ht1_ge : (1 : ℝ) ≤ (t : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
      linarith
    have h1 : (-1 : ℝ) ≤ -(t : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
      have heq : -(t : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) := by
        field_simp
      rw [heq]
      have hle : 1 / ((t : ℝ) + 1) ≤ 1 := by simpa using one_div_le_one_div_of_le one_pos ht1_ge
      linarith
    have h2 : -(t : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) ≤ f t := by
      dsimp only [f]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hc1 : (0 : ℝ) ≤ (((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) := Nat.cast_nonneg _
      have hc2 : (0 : ℝ) ≤ (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) := Nat.cast_nonneg _
      have hc3 : (0 : ℝ) ≤ (((Finset.Icc 1 t).filter (fun m => ∃ c < m, a (2 * m - c) c = v)).card : ℝ) := Nat.cast_nonneg _
      have hc4 : (0 : ℝ) ≤ (((Finset.range t).filter (fun m => ∃ c ≤ m, a (2 * m + 1 - c) c = v)).card : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  obtain ⟨k0, hk0⟩ := exists_nat_gt (4 * ((v : ℝ) + (T₀ : ℝ) + 5 / 2) / c)
  let k : ℕ := max k0 1
  have hk_ge1 : 1 ≤ k := le_max_right _ _
  have hk_gt : 4 * ((v : ℝ) + (T₀ : ℝ) + 5 / 2) / c < (k : ℝ) := by
    have : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  let N : ℕ := T₀ * 2 ^ k
  have hN_ge2 : 2 ≤ N := by
    have hpow : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge1
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ T₀ * 2 ^ k := Nat.mul_le_mul hT₀_pos hpow
  have hT₀_le_N : T₀ ≤ N := Nat.le_mul_of_pos_right T₀ (pow_pos (by norm_num) k)
  have h_upper : ∑ t ∈ Finset.Ico 1 N, f t ≤ 5 / 2 :=
    discrete_thm3 a hcol hrow hdiag hanti v N hN_ge2
  have h_split : ∑ t ∈ Finset.Ico 1 N, f t =
      (∑ t ∈ Finset.Ico 1 T₀, f t) + (∑ t ∈ Finset.Ico T₀ N, f t) :=
    (Finset.sum_Ico_consecutive f hT₀_pos hT₀_le_N).symm
  have h_low_sum : -(T₀ : ℝ) ≤ ∑ t ∈ Finset.Ico 1 T₀, f t := by
    have hsum := Finset.sum_le_sum h_pt_low
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hT₀_cast : ((T₀ - 1 : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast Nat.sub_le T₀ 1
    linarith
  have h_high_sum : (c / 2) * ((k : ℝ) / 2) - (v : ℝ) ≤ ∑ t ∈ Finset.Ico T₀ N, f t := by
    have hsum :
        ∑ t ∈ Finset.Ico T₀ N, ((c / 2) / ((t : ℝ) + 1) - (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) ≤
        ∑ t ∈ Finset.Ico T₀ N, f t :=
      Finset.sum_le_sum (fun t ht => h_pt_high t (Finset.mem_Ico.mp ht).1)
    rw [Finset.sum_sub_distrib] at hsum
    have hharm : (c / 2) * ((k : ℝ) / 2) ≤ ∑ t ∈ Finset.Ico T₀ N, (c / 2) / ((t : ℝ) + 1) := by
      have hdy := dyadic_harmonic T₀ k hT₀_pos
      have heq : ∑ t ∈ Finset.Ico T₀ N, (c / 2) / ((t : ℝ) + 1) =
          (c / 2) * ∑ t ∈ Finset.Ico T₀ N, (1 : ℝ) / ((t : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdy (by positivity)
    have htail : ∑ t ∈ Finset.Ico T₀ N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) ≤ (v : ℝ) := by
      have hsub : ∑ t ∈ Finset.Ico T₀ N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) ≤
          ∑ t ∈ Finset.Ico 1 N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => by positivity)
        intro t ht
        rw [Finset.mem_Ico] at ht ⊢
        exact ⟨le_trans hT₀_pos ht.1, ht.2⟩
      have heq : ∑ t ∈ Finset.Ico 1 N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) =
          (v : ℝ) * ∑ t ∈ Finset.Ico 1 N, (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      have htel := telescoping_sum 1 N le_rfl (by omega)
      simp only [Nat.cast_one] at htel
      have hle1 : (1 : ℝ) / (1 : ℝ) - 1 / (N : ℝ) ≤ 1 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
      have hv_nonneg : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      calc ∑ t ∈ Finset.Ico T₀ N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
          ≤ ∑ t ∈ Finset.Ico 1 N, (v : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := hsub
        _ = (v : ℝ) * (1 / (1 : ℝ) - 1 / (N : ℝ)) := by rw [heq, htel]
        _ ≤ (v : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hv_nonneg
        _ = (v : ℝ) := mul_one _
    linarith
  have h_contra : (c / 2) * ((k : ℝ) / 2) ≤ (v : ℝ) + (T₀ : ℝ) + 5 / 2 := by linarith
  have h_strict : (v : ℝ) + (T₀ : ℝ) + 5 / 2 < (c / 2) * ((k : ℝ) / 2) := by
    have hmul : 4 * ((v : ℝ) + (T₀ : ℝ) + 5 / 2) < (k : ℝ) * c :=
      (div_lt_iff₀ hc_pos).mp hk_gt
    linarith
  linarith


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317190.main := by
  intro h1 h2
  rcases exists_array with ⟨a, ha⟩
  exact ⟨a, ha, main_diag_inj ha,
    surj_of_H1_H2 ha (col_inj ha) (row_inj ha) (diag_inj ha) (anti_inj ha)
      (diag_uncov_le_v ha) h1 h2⟩

end OMA.R_oeis_a317190_R1
