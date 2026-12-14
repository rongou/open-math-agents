import OMAStatements.S_mo_137760
import Mathlib

namespace OMA_mo_137760_aux

open OMA.S_mo_137760

/-! ### 1. Basic properties of Young diagrams -/

lemma row_filter_eq_image {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D) (b : ℕ) :
    D.filter (fun p => p.2 = b) = (Finset.range (rowLen D b)).image (fun a => (a, b)) := by
  have hdown : ∀ a a', (a, b) ∈ D → a' ≤ a → (a', b) ∈ D :=
    fun a a' h ha => hD a b a' b h ha le_rfl
  set S := (D.filter (fun p => p.2 = b)).image Prod.fst
  have hS_down : ∀ a ∈ S, ∀ a' ≤ a, a' ∈ S := by
    intro a ha a' ha'
    simp only [S, Finset.mem_image, Finset.mem_filter] at ha ⊢
    rcases ha with ⟨⟨x, y⟩, ⟨hmem, rfl⟩, rfl⟩
    exact ⟨(a', y), ⟨hdown x a' hmem ha', rfl⟩, rfl⟩
  have hS_eq : S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rw [Finset.mem_range]
      have hsub : Finset.range (a + 1) ⊆ S := by
        intro x hx
        exact hS_down a ha x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
    · rw [Finset.card_range]
  have hcard : S.card = rowLen D b := by
    rw [rowLen]
    apply Finset.card_image_of_injOn
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Prod.ext heq (h₁.2.trans h₂.2.symm)
  rw [← hcard, ← hS_eq]
  ext ⟨x, y⟩
  simp only [S, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem, rfl⟩
    exact ⟨x, ⟨(x, y), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
  · rintro ⟨a, ⟨⟨x', y'⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmem, rfl⟩

lemma col_filter_eq_image {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D) (a : ℕ) :
    D.filter (fun p => p.1 = a) = (Finset.range (colLen D a)).image (fun b => (a, b)) := by
  have hdown : ∀ b b', (a, b) ∈ D → b' ≤ b → (a, b') ∈ D :=
    fun b b' h hb => hD a b a b' h le_rfl hb
  set S := (D.filter (fun p => p.1 = a)).image Prod.snd
  have hS_down : ∀ b ∈ S, ∀ b' ≤ b, b' ∈ S := by
    intro b hb b' hb'
    simp only [S, Finset.mem_image, Finset.mem_filter] at hb ⊢
    rcases hb with ⟨⟨x, y⟩, ⟨hmem, rfl⟩, rfl⟩
    exact ⟨(x, b'), ⟨hdown y b' hmem hb', rfl⟩, rfl⟩
  have hS_eq : S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rw [Finset.mem_range]
      have hsub : Finset.range (b + 1) ⊆ S := by
        intro y hy
        exact hS_down b hb y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
    · rw [Finset.card_range]
  have hcard : S.card = colLen D a := by
    rw [colLen]
    apply Finset.card_image_of_injOn
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) heq
  rw [← hcard, ← hS_eq]
  ext ⟨x, y⟩
  simp only [S, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem, rfl⟩
    exact ⟨y, ⟨(x, y), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
  · rintro ⟨b, ⟨⟨x', y'⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmem, rfl⟩

lemma mem_iff_lt_rowLen {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D) (a b : ℕ) :
    (a, b) ∈ D ↔ a < rowLen D b := by
  have h := congrArg (fun s => (a, b) ∈ s) (row_filter_eq_image hD b)
  simpa [Finset.mem_filter, Finset.mem_image, Finset.mem_range] using h

lemma mem_iff_lt_colLen {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D) (a b : ℕ) :
    (a, b) ∈ D ↔ b < colLen D a := by
  have h := congrArg (fun s => (a, b) ∈ s) (col_filter_eq_image hD a)
  simpa [Finset.mem_filter, Finset.mem_image, Finset.mem_range] using h

lemma exists_corner {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D) (hne : D.Nonempty) :
    ∃ p ∈ D, IsYoungDiagram (D.erase p) := by
  obtain ⟨p, hp, hmax⟩ := D.exists_max_image (fun q => q.1 + q.2) hne
  refine ⟨p, hp, ?_⟩
  intro a b a' b' hmem ha hb
  rw [Finset.mem_erase] at hmem ⊢
  refine ⟨?_, hD a b a' b' hmem.2 ha hb⟩
  intro heq
  have hle : a + b ≤ p.1 + p.2 := hmax (a, b) hmem.2
  have heq1 : a' = p.1 := congrArg Prod.fst heq
  have heq2 : b' = p.2 := congrArg Prod.snd heq
  have hab : (a, b) = p := Prod.ext (by omega) (by omega)
  exact hmem.1 hab

/-! ### 2. Telescoping geometric sums -/

lemma geom_telescope {t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    (1 - t) * ∑ k ∈ Finset.range n, t ^ (k : ℤ) = 1 - t ^ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [zpow_add_one₀ ht]
    ring

lemma geom_telescope_Ico {t : ℂ} (ht : t ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    (1 - t) * ∑ k ∈ Finset.Ico a b, t ^ (k : ℤ) = t ^ (a : ℤ) - t ^ (b : ℤ) := by
  have h := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => t ^ (k : ℤ)) hab
  have h1 := geom_telescope ht a
  have h2 := geom_telescope ht b
  rw [← h, mul_add, h1] at h2
  linear_combination h2

/-! ### 3. Key identity for `(1 - t₁)(1 - t₂) Q(D')` at a corner `(a₀, b₀)` -/

lemma Q_corner_identity {D' : Finset (ℕ × ℕ)} (hD' : IsYoungDiagram D')
    {a₀ b₀ : ℕ} (hnot : (a₀, b₀) ∉ D')
    (hD : IsYoungDiagram (insert (a₀, b₀) D'))
    (t₁ t₂ : ℂ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    (1 - t₁) * (1 - t₂) * (∑ p ∈ D', t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) =
      1 - t₁ ^ (a₀ : ℤ) * t₂ ^ (b₀ : ℤ) -
        (1 - t₁) * (∑ a ∈ Finset.range a₀, t₁ ^ (a : ℤ) * t₂ ^ (colLen D' a : ℤ)) -
        (1 - t₂) * (∑ b ∈ Finset.range b₀, t₁ ^ (rowLen D' b : ℤ) * t₂ ^ (b : ℤ)) := by
  -- Split D' into {p ∈ D' | p.1 < a₀} and {p ∈ D' | a₀ ≤ p.1}
  have hsplit : ∑ p ∈ D', t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ) =
      (∑ p ∈ D'.filter (fun p => p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) +
      (∑ p ∈ D'.filter (fun p => ¬ p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not D' (fun p => p.1 < a₀) _).symm
  -- First part: ∑_{a < a₀} ∑_{b < colLen D' a} t₁^a t₂^b
  have hpart1 : (1 - t₂) * (∑ p ∈ D'.filter (fun p => p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) =
      ∑ a ∈ Finset.range a₀, t₁ ^ (a : ℤ) * (1 - t₂ ^ (colLen D' a : ℤ)) := by
    have hset : D'.filter (fun p => p.1 < a₀) =
        (Finset.range a₀).biUnion (fun a => (Finset.range (colLen D' a)).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, ha⟩
        exact ⟨a, ha, b, (mem_iff_lt_colLen hD' a b).mp hmem, rfl, rfl⟩
      · rintro ⟨a', ha', b', hb', rfl, rfl⟩
        exact ⟨(mem_iff_lt_colLen hD' a' b').mpr hb', ha'⟩
    rw [hset, Finset.sum_biUnion, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2)]
      simp only [← Finset.mul_sum]
      rw [mul_left_comm, geom_telescope ht₂ (colLen D' a)]
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨b₁, _, rfl⟩
      rcases h₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Second part: ∑_{b < b₀} ∑_{a₀ ≤ a < rowLen D' b} t₁^a t₂^b
  have hpart2 : (1 - t₁) * (∑ p ∈ D'.filter (fun p => ¬ p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) =
      ∑ b ∈ Finset.range b₀, (t₁ ^ (a₀ : ℤ) - t₁ ^ (rowLen D' b : ℤ)) * t₂ ^ (b : ℤ) := by
    have hset : D'.filter (fun p => ¬ p.1 < a₀) =
        (Finset.range b₀).biUnion (fun b => (Finset.Ico a₀ (rowLen D' b)).image (fun a => (a, b))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, ha⟩
        have hb : b < b₀ := by
          by_contra hge
          exact hnot (hD' a b a₀ b₀ hmem (Nat.le_of_not_lt ha) (Nat.le_of_not_lt hge))
        exact ⟨b, hb, a, ⟨Nat.le_of_not_lt ha, (mem_iff_lt_rowLen hD' a b).mp hmem⟩, rfl, rfl⟩
      · rintro ⟨b', hb', a', ⟨ha1, ha2⟩, rfl, rfl⟩
        exact ⟨(mem_iff_lt_rowLen hD' a' b').mpr ha2, not_lt.mpr ha1⟩
    rw [hset, Finset.sum_biUnion, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1)]
      have ha_le : a₀ ≤ rowLen D' b := by
        by_cases ha0 : a₀ = 0
        · omega
        · have hmem : (a₀ - 1, b) ∈ D' := by
            have h1 : (a₀ - 1, b) ∈ insert (a₀, b₀) D' :=
              hD a₀ b₀ (a₀ - 1) b (Finset.mem_insert_self _ _) (by omega) (by
                have := Finset.mem_range.mp hb; omega)
            rcases Finset.mem_insert.mp h1 with heq | hmem'
            · exfalso; have := (Prod.mk.inj heq).1; omega
            · exact hmem'
          have hlt := (mem_iff_lt_rowLen hD' (a₀ - 1) b).mp hmem
          omega
      simp only [← Finset.sum_mul, ← mul_assoc, geom_telescope_Ico ht₁ ha_le]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨a₁, _, rfl⟩
      rcases h₂ with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  rw [hsplit, mul_add]
  have hA : (1 - t₁) * (1 - t₂) *
      (∑ p ∈ D'.filter (fun p => p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) =
      (1 - t₁ ^ (a₀ : ℤ)) -
        (1 - t₁) * (∑ a ∈ Finset.range a₀, t₁ ^ (a : ℤ) * t₂ ^ (colLen D' a : ℤ)) := by
    rw [mul_assoc, hpart1]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, geom_telescope ht₁ a₀]
  have hB : (1 - t₁) * (1 - t₂) *
      (∑ p ∈ D'.filter (fun p => ¬ p.1 < a₀), t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) =
      t₁ ^ (a₀ : ℤ) * (1 - t₂ ^ (b₀ : ℤ)) -
        (1 - t₂) * (∑ b ∈ Finset.range b₀, t₁ ^ (rowLen D' b : ℤ) * t₂ ^ (b : ℤ)) := by
    rw [mul_comm (1 - t₁) (1 - t₂), mul_assoc, hpart2]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [← Finset.mul_sum]
    linear_combination t₁ ^ (a₀ : ℤ) * geom_telescope ht₂ b₀
  rw [hA, hB]
  ring

/-! ### 4. Main induction on `D.card` -/

lemma nakajima_aux : ∀ (n : ℕ) (D : Finset (ℕ × ℕ)), D.card = n → IsYoungDiagram D →
    ∀ (t₁ t₂ : ℂ), t₁ ≠ 0 → t₂ ≠ 0 →
      (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) +
        t₁ * t₂ * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) -
        (1 - t₁) * (1 - t₂) * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) *
          (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) =
      ∑ p ∈ D, (t₁ ^ ((rowLen D p.2 : ℤ) - p.1) * t₂ ^ ((p.2 : ℤ) - colLen D p.1 + 1) +
        t₁ ^ ((p.1 : ℤ) - rowLen D p.2 + 1) * t₂ ^ ((colLen D p.1 : ℤ) - p.2)) := by
  intro n
  induction n with
  | zero =>
    intro D hcard _ t₁ t₂ _ _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro D hcard hD t₁ t₂ ht₁ ht₂
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨a₀, b₀⟩, hmem, hD'⟩ := exists_corner hD hne
    set D' := D.erase (a₀, b₀)
    have hnot : (a₀, b₀) ∉ D' := Finset.notMem_erase _ _
    have hD_eq : D = insert (a₀, b₀) D' := (Finset.insert_erase hmem).symm
    have hcard' : D'.card = n := by
      have h1 : D'.card = D.card - 1 := Finset.card_erase_of_mem hmem
      omega
    have hIH := ih D' hcard' hD' t₁ t₂ ht₁ ht₂
    -- Row and column lengths of D vs D'
    have hrow_eq : ∀ b, rowLen D b = if b = b₀ then rowLen D' b + 1 else rowLen D' b := by
      intro b
      by_cases hb : b = b₀
      · subst hb
        simp only [rowLen, hD_eq, Finset.filter_insert, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hnot])]
      · simp only [rowLen, hD_eq, Finset.filter_insert, if_neg hb, if_neg (Ne.symm hb)]
    have hcol_eq : ∀ a, colLen D a = if a = a₀ then colLen D' a + 1 else colLen D' a := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp only [colLen, hD_eq, Finset.filter_insert, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hnot])]
      · simp only [colLen, hD_eq, Finset.filter_insert, if_neg ha, if_neg (Ne.symm ha)]
    have hrow_b0 : rowLen D' b₀ = a₀ := by
      have h1 : a₀ ≤ rowLen D' b₀ := by
        by_cases ha0 : a₀ = 0
        · omega
        · have hm : (a₀ - 1, b₀) ∈ D' := by
            rw [Finset.mem_erase]
            refine ⟨by intro h; have := (Prod.mk.inj h).1; omega,
              hD a₀ b₀ (a₀ - 1) b₀ hmem (by omega) le_rfl⟩
          have := (mem_iff_lt_rowLen hD' (a₀ - 1) b₀).mp hm
          omega
      have h2 : ¬ a₀ < rowLen D' b₀ := fun h => hnot ((mem_iff_lt_rowLen hD' a₀ b₀).mpr h)
      omega
    have hcol_a0 : colLen D' a₀ = b₀ := by
      have h1 : b₀ ≤ colLen D' a₀ := by
        by_cases hb0 : b₀ = 0
        · omega
        · have hm : (a₀, b₀ - 1) ∈ D' := by
            rw [Finset.mem_erase]
            refine ⟨by intro h; have := (Prod.mk.inj h).2; omega,
              hD a₀ b₀ a₀ (b₀ - 1) hmem le_rfl (by omega)⟩
          have := (mem_iff_lt_colLen hD' a₀ (b₀ - 1)).mp hm
          omega
      have h2 : ¬ b₀ < colLen D' a₀ := fun h => hnot ((mem_iff_lt_colLen hD' a₀ b₀).mpr h)
      omega
    -- Telescoping identities for Q(D', t₁, t₂) and Q(D', t₁⁻¹, t₂⁻¹)
    have hQ := Q_corner_identity hD' hnot (hD_eq ▸ hD) t₁ t₂ ht₁ ht₂
    have hQinv := Q_corner_identity hD' hnot (hD_eq ▸ hD) t₁⁻¹ t₂⁻¹ (inv_ne_zero ht₁) (inv_ne_zero ht₂)
    -- Rewrite LHS(D) - LHS(D')
    set Q := ∑ p ∈ D', t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)
    set Qbar := ∑ p ∈ D', t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))
    set m := t₁ ^ (a₀ : ℤ) * t₂ ^ (b₀ : ℤ)
    set mbar := t₁ ^ (-(a₀ : ℤ)) * t₂ ^ (-(b₀ : ℤ))
    have hm_inv : m * mbar = 1 := by
      simp only [m, mbar]
      rw [mul_mul_mul_comm, ← zpow_add₀ ht₁, ← zpow_add₀ ht₂, add_neg_cancel, add_neg_cancel]
      simp
    have hQbar_eq : (1 - t₁) * (1 - t₂) * Qbar =
        t₁ * t₂ - t₁ * t₂ * mbar -
        (t₁ - 1) * (∑ a ∈ Finset.range a₀, t₁ ^ (-(a : ℤ)) * t₂ ^ (1 - (colLen D' a : ℤ))) -
        (t₂ - 1) * (∑ b ∈ Finset.range b₀, t₁ ^ (1 - (rowLen D' b : ℤ)) * t₂ ^ (-(b : ℤ))) := by
      have h1 : (1 - t₁) * (1 - t₂) = t₁ * t₂ * ((1 - t₁⁻¹) * (1 - t₂⁻¹)) := by
        field_simp [ht₁, ht₂]; ring
      have hQbar_sum : ∑ p ∈ D', (t₁⁻¹) ^ (p.1 : ℤ) * (t₂⁻¹) ^ (p.2 : ℤ) = Qbar := by
        apply Finset.sum_congr rfl; intro p _; rw [inv_zpow', inv_zpow']
      rw [hQbar_sum] at hQinv
      rw [h1, mul_assoc, hQinv]
      have hA : t₁ * t₂ * ((1 - t₁⁻¹) * ∑ a ∈ Finset.range a₀, (t₁⁻¹) ^ (a : ℤ) * (t₂⁻¹) ^ (colLen D' a : ℤ)) =
          (t₁ - 1) * ∑ a ∈ Finset.range a₀, t₁ ^ (-(a : ℤ)) * t₂ ^ (1 - (colLen D' a : ℤ)) := by
        have hcoeff : t₁ * t₂ * (1 - t₁⁻¹) = (t₁ - 1) * t₂ := by field_simp [ht₁]
        rw [← mul_assoc, hcoeff, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro a _
        rw [inv_zpow', inv_zpow', sub_eq_add_neg, zpow_add₀ ht₂, zpow_one]
        ring
      have hB : t₁ * t₂ * ((1 - t₂⁻¹) * ∑ b ∈ Finset.range b₀, (t₁⁻¹) ^ (rowLen D' b : ℤ) * (t₂⁻¹) ^ (b : ℤ)) =
          (t₂ - 1) * ∑ b ∈ Finset.range b₀, t₁ ^ (1 - (rowLen D' b : ℤ)) * t₂ ^ (-(b : ℤ)) := by
        have hcoeff : t₁ * t₂ * (1 - t₂⁻¹) = (t₂ - 1) * t₁ := by field_simp [ht₂]
        rw [← mul_assoc, hcoeff, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro b _
        rw [inv_zpow', inv_zpow', sub_eq_add_neg, zpow_add₀ ht₁, zpow_one]
        ring
      have hC : t₁ * t₂ * ((t₁⁻¹) ^ (a₀ : ℤ) * (t₂⁻¹) ^ (b₀ : ℤ)) = t₁ * t₂ * mbar := by
        rw [inv_zpow', inv_zpow']
      rw [mul_sub, mul_sub, mul_sub, mul_one, hA, hB, hC]
    -- Compute RHS(D) - RHS(D')
    let F : Finset (ℕ × ℕ) → ℕ × ℕ → ℂ := fun E p =>
      t₁ ^ ((rowLen E p.2 : ℤ) - p.1) * t₂ ^ ((p.2 : ℤ) - colLen E p.1 + 1) +
      t₁ ^ ((p.1 : ℤ) - rowLen E p.2 + 1) * t₂ ^ ((colLen E p.1 : ℤ) - p.2)
    have hRHS_diff : (∑ p ∈ D, F D p) - (∑ p ∈ D', F D' p) =
        (t₁ + t₂) +
        (∑ a ∈ Finset.range a₀, (F D (a, b₀) - F D' (a, b₀))) +
        (∑ b ∈ Finset.range b₀, (F D (a₀, b) - F D' (a₀, b))) := by
      rw [hD_eq, Finset.sum_insert hnot, add_sub_assoc, ← Finset.sum_sub_distrib]
      have hcorner : F (insert (a₀, b₀) D') (a₀, b₀) = t₁ + t₂ := by
        simp only [F, ← hD_eq, hrow_eq b₀, hcol_eq a₀, ↓reduceIte, hrow_b0, hcol_a0]
        push_cast
        ring_nf
        simp
      rw [hcorner]
      -- Split D' into (row b₀), (col a₀), and the rest (where F D p = F D' p)
      have hrest : ∀ p ∈ D', p.1 ≠ a₀ → p.2 ≠ b₀ → F D p - F D' p = 0 := by
        intro p _ h1 h2
        simp only [F, hrow_eq p.2, hcol_eq p.1, if_neg h1, if_neg h2, sub_self]
      have hrow_sub : (Finset.range a₀).image (fun a => (a, b₀)) ⊆ D' := by
        intro p hp
        simp only [Finset.mem_image, Finset.mem_range] at hp
        rcases hp with ⟨a, ha, rfl⟩
        exact (mem_iff_lt_rowLen hD' a b₀).mpr (by omega)
      have hcol_sub : (Finset.range b₀).image (fun b => (a₀, b)) ⊆ D' := by
        intro p hp
        simp only [Finset.mem_image, Finset.mem_range] at hp
        rcases hp with ⟨b, hb, rfl⟩
        exact (mem_iff_lt_colLen hD' a₀ b).mpr (by omega)
      have hdisj : Disjoint ((Finset.range a₀).image (fun a => (a, b₀)))
          ((Finset.range b₀).image (fun b => (a₀, b))) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨a, ha, rfl⟩
        rcases h2 with ⟨b, hb, heq⟩
        have := (Prod.mk.inj heq).1
        omega
      have hsum_eq : ∑ p ∈ D', (F D p - F D' p) =
          ∑ p ∈ ((Finset.range a₀).image (fun a => (a, b₀))) ∪
                ((Finset.range b₀).image (fun b => (a₀, b))), (F D p - F D' p) := by
        symm
        apply Finset.sum_subset (Finset.union_subset hrow_sub hcol_sub)
        intro p hp hnotu
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
          not_and] at hnotu
        apply hrest p hp
        · intro ha
          have hlt := (mem_iff_lt_colLen hD' p.1 p.2).mp hp
          rw [ha, hcol_a0] at hlt
          exact hnotu.2 p.2 hlt (Prod.ext ha.symm rfl)
        · intro hb
          have hlt := (mem_iff_lt_rowLen hD' p.1 p.2).mp hp
          rw [hb, hrow_b0] at hlt
          exact hnotu.1 p.1 hlt (Prod.ext rfl hb.symm)
      rw [← hD_eq, hsum_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1),
        Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2)]
      ring
    -- Simplify the two sums in hRHS_diff
    have hrow_diff : ∑ a ∈ Finset.range a₀, (F D (a, b₀) - F D' (a, b₀)) =
        m * ((t₁ - 1) * ∑ a ∈ Finset.range a₀, t₁ ^ (-(a : ℤ)) * t₂ ^ (1 - (colLen D' a : ℤ))) +
        mbar * ((1 - t₁) * ∑ a ∈ Finset.range a₀, t₁ ^ (a : ℤ) * t₂ ^ (colLen D' a : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have hne_a : a ≠ a₀ := ne_of_lt (Finset.mem_range.mp ha)
      simp only [F, hrow_eq b₀, hcol_eq a, ↓reduceIte, if_neg hne_a, hrow_b0, m, mbar]
      push_cast
      have h1 : t₁ ^ ((a₀ : ℤ) + 1 - a) = t₁ * (t₁ ^ (a₀ : ℤ) * t₁ ^ (-(a : ℤ))) := by
        rw [← zpow_add₀ ht₁, ← zpow_one_add₀ ht₁]; congr 1; ring
      have h2 : t₁ ^ ((a₀ : ℤ) - a) = t₁ ^ (a₀ : ℤ) * t₁ ^ (-(a : ℤ)) := by
        rw [← zpow_add₀ ht₁]; congr 1
      have h3 : t₂ ^ ((b₀ : ℤ) - colLen D' a + 1) = t₂ ^ (b₀ : ℤ) * t₂ ^ (1 - (colLen D' a : ℤ)) := by
        rw [← zpow_add₀ ht₂]; congr 1; ring
      have h4 : t₁ ^ ((a : ℤ) - (a₀ + 1) + 1) = t₁ ^ (-(a₀ : ℤ)) * t₁ ^ (a : ℤ) := by
        rw [← zpow_add₀ ht₁]; congr 1; ring
      have h5 : t₁ ^ ((a : ℤ) - a₀ + 1) = t₁ * (t₁ ^ (-(a₀ : ℤ)) * t₁ ^ (a : ℤ)) := by
        rw [← zpow_add₀ ht₁, ← zpow_one_add₀ ht₁]; congr 1; ring
      have h6 : t₂ ^ ((colLen D' a : ℤ) - b₀) = t₂ ^ (-(b₀ : ℤ)) * t₂ ^ (colLen D' a : ℤ) := by
        rw [← zpow_add₀ ht₂]; congr 1; ring
      rw [h1, h2, h3, h4, h5, h6]
      ring
    have hcol_diff : ∑ b ∈ Finset.range b₀, (F D (a₀, b) - F D' (a₀, b)) =
        m * ((t₂ - 1) * ∑ b ∈ Finset.range b₀, t₁ ^ (1 - (rowLen D' b : ℤ)) * t₂ ^ (-(b : ℤ))) +
        mbar * ((1 - t₂) * ∑ b ∈ Finset.range b₀, t₁ ^ (rowLen D' b : ℤ) * t₂ ^ (b : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have hne_b : b ≠ b₀ := ne_of_lt (Finset.mem_range.mp hb)
      simp only [F, hrow_eq b, hcol_eq a₀, ↓reduceIte, if_neg hne_b, hcol_a0, m, mbar]
      push_cast
      have h1 : t₁ ^ ((rowLen D' b : ℤ) - a₀) = t₁ ^ (-(a₀ : ℤ)) * t₁ ^ (rowLen D' b : ℤ) := by
        rw [← zpow_add₀ ht₁]; congr 1; ring
      have h2 : t₂ ^ ((b : ℤ) - (b₀ + 1) + 1) = t₂ ^ (-(b₀ : ℤ)) * t₂ ^ (b : ℤ) := by
        rw [← zpow_add₀ ht₂]; congr 1; ring
      have h3 : t₂ ^ ((b : ℤ) - b₀ + 1) = t₂ * (t₂ ^ (-(b₀ : ℤ)) * t₂ ^ (b : ℤ)) := by
        rw [← zpow_add₀ ht₂, ← zpow_one_add₀ ht₂]; congr 1; ring
      have h4 : t₁ ^ ((a₀ : ℤ) - rowLen D' b + 1) = t₁ ^ (a₀ : ℤ) * t₁ ^ (1 - (rowLen D' b : ℤ)) := by
        rw [← zpow_add₀ ht₁]; congr 1; ring
      have h5 : t₂ ^ ((b₀ : ℤ) + 1 - b) = t₂ * (t₂ ^ (b₀ : ℤ) * t₂ ^ (-(b : ℤ))) := by
        rw [← zpow_add₀ ht₂, ← zpow_one_add₀ ht₂]; congr 1; ring
      have h6 : t₂ ^ ((b₀ : ℤ) - b) = t₂ ^ (b₀ : ℤ) * t₂ ^ (-(b : ℤ)) := by
        rw [← zpow_add₀ ht₂]; congr 1
      rw [h1, h2, h3, h4, h5, h6]
      ring
    -- Now combine everything!
    have hLHS_D : (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) +
        t₁ * t₂ * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) -
        (1 - t₁) * (1 - t₂) * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) *
          (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) =
        (Qbar + mbar) + t₁ * t₂ * (Q + m) - (1 - t₁) * (1 - t₂) * (Q + m) * (Qbar + mbar) := by
      rw [hD_eq, Finset.sum_insert hnot, Finset.sum_insert hnot]
      simp only [Q, Qbar, m, mbar]
      ring
    rw [hLHS_D]
    change _ = ∑ p ∈ D, F D p
    have hIH' : Qbar + t₁ * t₂ * Q - (1 - t₁) * (1 - t₂) * Q * Qbar = ∑ p ∈ D', F D' p := hIH
    linear_combination hIH' - hRHS_diff - hrow_diff - hcol_diff - mbar * hQ - m * hQbar_eq +
      (t₁ + t₂) * hm_inv

end OMA_mo_137760_aux

open OMA_mo_137760_aux in
theorem OMA.solution : type_of% @OMA.S_mo_137760.main := by
  intro D hD t₁ t₂ ht₁ ht₂
  exact nakajima_aux D.card D rfl hD t₁ t₂ ht₁ ht₂
