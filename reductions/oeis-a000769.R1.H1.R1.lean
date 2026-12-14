import OMAReductions.R_oeis_a000769_R1

/-!
Reduction `oeis-a000769.R1.H1.R1` of step `H1` of `oeis-a000769.R1`:
  4-cycle no-three-in-line configurations on an `n × n` grid.

1. The relative permutation `π = σ.symm * τ` is a fixed-point-free involution on `Fin n`,
   partitioning `Fin n` into `A = {i | i < π i}` and `B = {i | π i < i}` of equal size,
   which unconditionally forces `Even n` (`n = 2 * m`) and eliminates all odd `n`.
2. Sorting `A` via `Finset.orderEmbOfFin` yields `m` disjoint axis-parallel rectangles
   `{x₁ r, x₂ r} × {y₁ r, y₂ r}` partitioning rows and columns, with `StrictMono x₁`,
   `x₁ 0 = 0`, `x₁ r < x₂ r`, and `y₁ r < y₂ r`.
3. Reflecting columns (`y ↦ Fin.rev y`, which preserves `NoThreeInLine`) normalizes
   `(y₁ 0).val + (y₂ 0).val ≤ 2 * m - 1`.
4. Splits the remaining `m` rectangles by `Even m` vs `Odd m` (`n % 4`) and `y₁ 0 = 0` vs `0 < y₁ 0`.
-/

namespace OMA.R_oeis_a000769_R1_H1_R1

open Finset Filter OMA.S_oeis_a000769

/-- `Even m` (`4 ∣ n`), normalized rectangles with `(0, 0)` occupied (`(y₁ ⟨0, hm⟩).val = 0`). -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m), Even m → ∀ x₁ x₂ y₁ y₂ : Fin m → Fin (2 * m),
    StrictMono x₁ → (x₁ ⟨0, hm⟩).val = 0 → (y₁ ⟨0, hm⟩).val = 0 →
    (y₁ ⟨0, hm⟩).val + (y₂ ⟨0, hm⟩).val ≤ 2 * m - 1 →
    (∀ r, x₁ r < x₂ r ∧ y₁ r < y₂ r) →
    (∀ r s, r ≠ s → x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s) →
    ¬ NoThreeInLine (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))})

/-- `Even m` (`4 ∣ n`), normalized rectangles with `0 < (y₁ ⟨0, hm⟩).val`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m), Even m → ∀ x₁ x₂ y₁ y₂ : Fin m → Fin (2 * m),
    StrictMono x₁ → (x₁ ⟨0, hm⟩).val = 0 → 0 < (y₁ ⟨0, hm⟩).val →
    (y₁ ⟨0, hm⟩).val + (y₂ ⟨0, hm⟩).val ≤ 2 * m - 1 →
    (∀ r, x₁ r < x₂ r ∧ y₁ r < y₂ r) →
    (∀ r s, r ≠ s → x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s) →
    ¬ NoThreeInLine (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))})

/-- `Odd m` (`n % 4 = 2`), normalized rectangles with `(0, 0)` occupied (`(y₁ ⟨0, hm⟩).val = 0`). -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m), Odd m → ∀ x₁ x₂ y₁ y₂ : Fin m → Fin (2 * m),
    StrictMono x₁ → (x₁ ⟨0, hm⟩).val = 0 → (y₁ ⟨0, hm⟩).val = 0 →
    (y₁ ⟨0, hm⟩).val + (y₂ ⟨0, hm⟩).val ≤ 2 * m - 1 →
    (∀ r, x₁ r < x₂ r ∧ y₁ r < y₂ r) →
    (∀ r s, r ≠ s → x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s) →
    ¬ NoThreeInLine (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))})

/-- `Odd m` (`n % 4 = 2`), normalized rectangles with `0 < (y₁ ⟨0, hm⟩).val`. -/
def H4 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m), Odd m → ∀ x₁ x₂ y₁ y₂ : Fin m → Fin (2 * m),
    StrictMono x₁ → (x₁ ⟨0, hm⟩).val = 0 → 0 < (y₁ ⟨0, hm⟩).val →
    (y₁ ⟨0, hm⟩).val + (y₂ ⟨0, hm⟩).val ≤ 2 * m - 1 →
    (∀ r, x₁ r < x₂ r ∧ y₁ r < y₂ r) →
    (∀ r s, r ≠ s → x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s) →
    ¬ NoThreeInLine (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))})

section Helpers

private lemma collinear3_reflY {N : ℤ} {p q r : ℤ × ℤ} :
    Collinear3 (p.1, N - p.2) (q.1, N - q.2) (r.1, N - r.2) ↔ Collinear3 p q r := by
  unfold Collinear3
  constructor <;> intro h <;> linear_combination -h

private lemma noThreeInLine_reflY {N : ℤ} {S : Finset (ℤ × ℤ)} (hS : NoThreeInLine S) :
    NoThreeInLine (S.image fun p => (p.1, N - p.2)) := by
  intro a ha b hb c hc hab hac hbc hcol
  rw [mem_image] at ha hb hc
  rcases ha with ⟨p, hpS, rfl⟩
  rcases hb with ⟨q, hqS, rfl⟩
  rcases hc with ⟨r, hrS, rfl⟩
  have hpq : p ≠ q := fun h => hab (by subst h; rfl)
  have hpr : p ≠ r := fun h => hac (by subst h; rfl)
  have hqr : q ≠ r := fun h => hbc (by subst h; rfl)
  exact hS p hpS q hqS r hrS hpq hpr hqr (collinear3_reflY.mp hcol)

private lemma even_of_fpf_involution {n : ℕ} (π : Equiv.Perm (Fin n))
    (hinv : ∀ i, π (π i) = i) (hfpf : ∀ i, π i ≠ i) :
    ∃ A : Finset (Fin n), (∀ i ∈ A, i < π i) ∧ (∀ j, j ∈ A ∨ π j ∈ A) ∧ n = 2 * A.card := by
  let A : Finset (Fin n) := univ.filter (fun i => i < π i)
  let B : Finset (Fin n) := univ.filter (fun i => π i < i)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, mem_filter, mem_univ, true_and] at hiA hiB
    exact absurd hiA (not_lt.mpr hiB.le)
  have hunion : A ∪ B = univ := by
    ext i
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hfpf i).symm
  have himg : A.image π = B := by
    ext j
    simp only [A, B, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rwa [hinv]
    · intro hj
      refine ⟨π j, ?_, hinv j⟩
      rwa [hinv]
  have hBcard : B.card = A.card := by
    rw [← himg, card_image_of_injective _ π.injective]
  have hncard : n = 2 * A.card := by
    calc n = (univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (A ∪ B).card := by rw [hunion]
      _ = A.card + B.card := card_union_of_disjoint hdisj
      _ = 2 * A.card := by rw [hBcard]; ring
  refine ⟨A, fun i hi => (mem_filter.mp hi).2, fun j => ?_, hncard⟩
  have hj : j ∈ A ∪ B := by rw [hunion]; exact mem_univ j
  rcases mem_union.mp hj with h | h
  · exact Or.inl h
  · right
    rw [← himg, mem_image] at h
    rcases h with ⟨i, hi, hij⟩
    have : π j = i := by rw [← hij, hinv]
    rwa [this]

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000769_R1.H1 := by
  intro h1 h2 h3 h4
  dsimp [H1] at h1
  dsimp [H2] at h2
  dsimp [H3] at h3
  dsimp [H4] at h4
  dsimp [OMA.R_oeis_a000769_R1.H1]
  rw [eventually_atTop] at h1 h2 h3 h4 ⊢
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  obtain ⟨N3, hN3⟩ := h3
  obtain ⟨N4, hN4⟩ := h4
  refine ⟨2 * (max (max N1 N2) (max N3 N4) + 1), fun n hn σ τ hdisj hinv hno3 => ?_⟩
  let π : Equiv.Perm (Fin n) := σ.symm * τ
  have hπ_inv : ∀ i, π (π i) = i := fun i => hinv i
  have hπ_fpf : ∀ i, π i ≠ i := by
    intro i hi
    have : σ (π i) = σ i := congrArg σ hi
    change σ (σ.symm (τ i)) = σ i at this
    rw [σ.apply_symm_apply] at this
    exact hdisj i this.symm
  obtain ⟨A0, hA0_lt, hA0_cov, hn_eq⟩ := even_of_fpf_involution π hπ_inv hπ_fpf
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨A0.card, hn_eq⟩
  have hm_ge : max (max N1 N2) (max N3 N4) + 1 ≤ m := by omega
  have hm1 : N1 ≤ m := by omega
  have hm2 : N2 ≤ m := by omega
  have hm3 : N3 ≤ m := by omega
  have hm4 : N4 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hστ_swap : ∀ i, σ (π i) = τ i ∧ τ (π i) = σ i := by
    intro i
    refine ⟨σ.apply_symm_apply (τ i), ?_⟩
    have := congrArg σ (hπ_inv i)
    change σ (σ.symm (τ (π i))) = σ i at this
    rwa [σ.apply_symm_apply] at this
  have hA0_card : A0.card = m := by omega
  let emb := A0.orderEmbOfFin hA0_card
  let x₁ : Fin m → Fin (2 * m) := fun r => emb r
  let x₂ : Fin m → Fin (2 * m) := fun r => π (x₁ r)
  let y₁ : Fin m → Fin (2 * m) := fun r => min (σ (x₁ r)) (τ (x₁ r))
  let y₂ : Fin m → Fin (2 * m) := fun r => max (σ (x₁ r)) (τ (x₁ r))
  have hx1_mono : StrictMono x₁ := emb.strictMono
  have hx1_mem : ∀ r, x₁ r ∈ A0 := fun r => orderEmbOfFin_mem A0 hA0_card r
  have hxy_lt : ∀ r, x₁ r < x₂ r ∧ y₁ r < y₂ r := by
    intro r
    refine ⟨hA0_lt (x₁ r) (hx1_mem r), ?_⟩
    exact min_lt_max.mpr (hdisj (x₁ r))
  have hx_disj : ∀ r s, r ≠ s → x₁ r ≠ x₂ s := by
    intro r s hrs heq
    have h1lt : x₁ r < π (x₁ r) := (hxy_lt r).1
    have h2lt : x₁ s < π (x₁ s) := (hxy_lt s).1
    dsimp [x₂] at heq
    rw [heq, hπ_inv] at h1lt
    exact absurd h1lt (not_lt.mpr h2lt.le)
  have hx2_inj : ∀ r s, r ≠ s → x₂ r ≠ x₂ s := by
    intro r s hrs heq
    exact hrs (hx1_mono.injective (π.injective heq))
  have hy_pair_disj : ∀ r s, r ≠ s →
      y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s := by
    intro r s hrs
    have hsub : ∀ {a : Fin (2 * m)}, (a = y₁ r ∨ a = y₂ r) →
        (a = σ (x₁ r) ∨ a = σ (x₂ r)) := by
      intro a ha
      rcases ha with rfl | rfl
      · dsimp [y₁, x₂]
        rcases min_choice (σ (x₁ r)) (τ (x₁ r)) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, (hστ_swap (x₁ r)).1])
      · dsimp [y₂, x₂]
        rcases max_choice (σ (x₁ r)) (τ (x₁ r)) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, (hστ_swap (x₁ r)).1])
    have hsub' : ∀ {a : Fin (2 * m)}, (a = y₁ s ∨ a = y₂ s) →
        (a = σ (x₁ s) ∨ a = σ (x₂ s)) := by
      intro a ha
      rcases ha with rfl | rfl
      · dsimp [y₁, x₂]
        rcases min_choice (σ (x₁ s)) (τ (x₁ s)) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, (hστ_swap (x₁ s)).1])
      · dsimp [y₂, x₂]
        rcases max_choice (σ (x₁ s)) (τ (x₁ s)) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, (hστ_swap (x₁ s)).1])
    have hneq_set : ∀ {a b : Fin (2 * m)},
        (a = y₁ r ∨ a = y₂ r) → (b = y₁ s ∨ b = y₂ s) → a ≠ b := by
      intro a b ha hb hab
      rw [hab] at ha
      rcases hsub ha with hxr | hxr <;> rcases hsub' hb with hxs | hxs
      · exact hrs (hx1_mono.injective (σ.injective (hxr.symm.trans hxs)))
      · exact hx_disj r s hrs (σ.injective (hxr.symm.trans hxs))
      · exact (hx_disj s r hrs.symm) (σ.injective (hxs.symm.trans hxr))
      · exact hx2_inj r s hrs (σ.injective (hxr.symm.trans hxs))
    refine ⟨hneq_set (Or.inl rfl) (Or.inl rfl),
      hneq_set (Or.inr rfl) (Or.inr rfl),
      hneq_set (Or.inl rfl) (Or.inr rfl)⟩
  have hrel : ∀ r s, r ≠ s →
      x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁ r ≠ y₁ s ∧ y₂ r ≠ y₂ s ∧ y₁ r ≠ y₂ s := by
    intro r s hrs
    have hy := hy_pair_disj r s hrs
    exact ⟨hx_disj r s hrs, hx2_inj r s hrs, hy.1, hy.2.1, hy.2.2⟩
  have hzero_x1 : (x₁ ⟨0, hm0⟩).val = 0 := by
    have hsurj : ∀ a ∈ A0, ∃ r : Fin m, x₁ r = a := by
      intro a ha
      have hcard : (univ.image x₁).card = A0.card := by
        rw [card_image_of_injective _ hx1_mono.injective, card_univ, Fintype.card_fin, hA0_card]
      have hsub : univ.image x₁ ⊆ A0 := by
        intro z hz
        rcases mem_image.mp hz with ⟨r, _, rfl⟩
        exact hx1_mem r
      have heq : univ.image x₁ = A0 := eq_of_subset_of_card_le hsub hcard.ge
      rw [← heq, mem_image] at ha
      rcases ha with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
    let z2m : Fin (2 * m) := ⟨0, by omega⟩
    have h0mem : z2m ∈ A0 := by
      rcases hA0_cov z2m with h | h
      · exact h
      · exfalso
        have hlt := hA0_lt (π z2m) h
        rw [hπ_inv] at hlt
        exact absurd (Fin.lt_def.mp hlt) (by change ¬ (π z2m).val < 0; omega)
    obtain ⟨r0, hr0⟩ := hsurj z2m h0mem
    have hle : x₁ ⟨0, hm0⟩ ≤ x₁ r0 := hx1_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
    rw [hr0] at hle
    exact Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)
  have hrect_sub : (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))}) ⊆
      ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
       (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ)))) := by
    intro p hp
    rw [mem_biUnion] at hp
    rcases hp with ⟨r, _, hp⟩
    have hpair1 : ∀ y, (y = y₁ r ∨ y = y₂ r) →
        (((x₁ r).val : ℤ), (y.val : ℤ)) ∈
          (univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
          (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))) := by
      intro y hy
      have : y = σ (x₁ r) ∨ y = τ (x₁ r) := by
        rcases hy with rfl | rfl
        · exact min_choice (σ (x₁ r)) (τ (x₁ r))
        · exact max_choice (σ (x₁ r)) (τ (x₁ r))
      rcases this with rfl | rfl
      · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x₁ r, mem_univ _, rfl⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x₁ r, mem_univ _, rfl⟩))
    have hpair2 : ∀ y, (y = y₁ r ∨ y = y₂ r) →
        (((x₂ r).val : ℤ), (y.val : ℤ)) ∈
          (univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
          (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))) := by
      intro y hy
      have : y = σ (x₁ r) ∨ y = τ (x₁ r) := by
        rcases hy with rfl | rfl
        · exact min_choice (σ (x₁ r)) (τ (x₁ r))
        · exact max_choice (σ (x₁ r)) (τ (x₁ r))
      rcases this with rfl | rfl
      · rw [← (hστ_swap (x₁ r)).2]
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x₂ r, mem_univ _, rfl⟩))
      · rw [← (hστ_swap (x₁ r)).1]
        exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x₂ r, mem_univ _, rfl⟩))
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hpair1 (y₁ r) (Or.inl rfl)
    · exact hpair1 (y₂ r) (Or.inr rfl)
    · exact hpair2 (y₁ r) (Or.inl rfl)
    · exact hpair2 (y₂ r) (Or.inr rfl)
  have hno3_rect : NoThreeInLine (univ.biUnion fun r =>
      {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
       (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))}) :=
    fun a ha b hb c hc => hno3 a (hrect_sub ha) b (hrect_sub hb) c (hrect_sub hc)
  have hdispatch : ∀ (z₁ z₂ : Fin m → Fin (2 * m)),
      (z₁ ⟨0, hm0⟩).val + (z₂ ⟨0, hm0⟩).val ≤ 2 * m - 1 →
      (∀ r, x₁ r < x₂ r ∧ z₁ r < z₂ r) →
      (∀ r s, r ≠ s → x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ z₁ r ≠ z₁ s ∧ z₂ r ≠ z₂ s ∧ z₁ r ≠ z₂ s) →
      NoThreeInLine (univ.biUnion fun r =>
        {(((x₁ r).val : ℤ), ((z₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((z₂ r).val : ℤ)),
         (((x₂ r).val : ℤ), ((z₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((z₂ r).val : ℤ))}) →
      False := by
    intro z₁ z₂ hsum hlt hrelz hno3z
    have hz0 : (z₁ ⟨0, hm0⟩).val = 0 ∨ 0 < (z₁ ⟨0, hm0⟩).val := Nat.eq_zero_or_pos _
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · rcases hz0 with hz_eq | hz_pos
      · exact hN1 m hm1 hm0 hm_ev x₁ x₂ z₁ z₂ hx1_mono hzero_x1 hz_eq hsum hlt hrelz hno3z
      · exact hN2 m hm2 hm0 hm_ev x₁ x₂ z₁ z₂ hx1_mono hzero_x1 hz_pos hsum hlt hrelz hno3z
    · rcases hz0 with hz_eq | hz_pos
      · exact hN3 m hm3 hm0 hm_odd x₁ x₂ z₁ z₂ hx1_mono hzero_x1 hz_eq hsum hlt hrelz hno3z
      · exact hN4 m hm4 hm0 hm_odd x₁ x₂ z₁ z₂ hx1_mono hzero_x1 hz_pos hsum hlt hrelz hno3z
  by_cases hsum : (y₁ ⟨0, hm0⟩).val + (y₂ ⟨0, hm0⟩).val ≤ 2 * m - 1
  · exact hdispatch y₁ y₂ hsum hxy_lt hrel hno3_rect
  · let y₁' : Fin m → Fin (2 * m) := fun r => Fin.rev (y₂ r)
    let y₂' : Fin m → Fin (2 * m) := fun r => Fin.rev (y₁ r)
    have hlt' : ∀ r, x₁ r < x₂ r ∧ y₁' r < y₂' r := fun r =>
      ⟨(hxy_lt r).1, Fin.rev_lt_rev.mpr (hxy_lt r).2⟩
    have hrel' : ∀ r s, r ≠ s →
        x₁ r ≠ x₂ s ∧ x₂ r ≠ x₂ s ∧ y₁' r ≠ y₁' s ∧ y₂' r ≠ y₂' s ∧ y₁' r ≠ y₂' s := by
      intro r s hrs
      have hr := hrel r s hrs
      have hr2 := hrel s r hrs.symm
      dsimp [y₁', y₂']
      refine ⟨hr.1, hr.2.1, fun h => hr.2.2.2.1 (Fin.rev_inj.mp h),
        fun h => hr.2.2.1 (Fin.rev_inj.mp h), fun h => hr2.2.2.2.2 (Fin.rev_inj.mp h).symm⟩
    have hsum' : (y₁' ⟨0, hm0⟩).val + (y₂' ⟨0, hm0⟩).val ≤ 2 * m - 1 := by
      have h1lt : (y₁ ⟨0, hm0⟩).val < 2 * m := (y₁ ⟨0, hm0⟩).isLt
      have h2lt : (y₂ ⟨0, hm0⟩).val < 2 * m := (y₂ ⟨0, hm0⟩).isLt
      have hrev1 : (y₁' ⟨0, hm0⟩).val = 2 * m - 1 - (y₂ ⟨0, hm0⟩).val := by
        dsimp [y₁']
        rw [add_comm _ 1, ← Nat.sub_sub]
      have hrev2 : (y₂' ⟨0, hm0⟩).val = 2 * m - 1 - (y₁ ⟨0, hm0⟩).val := by
        dsimp [y₂']
        rw [add_comm _ 1, ← Nat.sub_sub]
      omega
    have hno3' : NoThreeInLine (univ.biUnion fun r =>
        {(((x₁ r).val : ℤ), ((y₁' r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂' r).val : ℤ)),
         (((x₂ r).val : ℤ), ((y₁' r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂' r).val : ℤ))}) := by
      have himg_eq : (univ.biUnion fun r =>
          {(((x₁ r).val : ℤ), ((y₁' r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂' r).val : ℤ)),
           (((x₂ r).val : ℤ), ((y₁' r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂' r).val : ℤ))}) =
          ((univ.biUnion fun r =>
            {(((x₁ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₁ r).val : ℤ), ((y₂ r).val : ℤ)),
             (((x₂ r).val : ℤ), ((y₁ r).val : ℤ)), (((x₂ r).val : ℤ), ((y₂ r).val : ℤ))}).image
            fun p : ℤ × ℤ => (p.1, ((2 * m - 1 : ℕ) : ℤ) - p.2)) := by
        have hval_rev : ∀ y : Fin (2 * m),
            ((Fin.rev y).val : ℤ) = ((2 * m - 1 : ℕ) : ℤ) - (y.val : ℤ) := by
          intro y
          have hy : y.val + 1 ≤ 2 * m := y.isLt
          have hrev : (Fin.rev y).val = 2 * m - 1 - y.val := by
            rw [Fin.val_rev]
            omega
          rw [hrev]
          omega
        ext p
        simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨r, rfl | rfl | rfl | rfl⟩
          · exact ⟨_, ⟨r, Or.inr (Or.inl rfl)⟩, Prod.ext rfl (hval_rev (y₂ r)).symm⟩
          · exact ⟨_, ⟨r, Or.inl rfl⟩, Prod.ext rfl (hval_rev (y₁ r)).symm⟩
          · exact ⟨_, ⟨r, Or.inr (Or.inr (Or.inr rfl))⟩, Prod.ext rfl (hval_rev (y₂ r)).symm⟩
          · exact ⟨_, ⟨r, Or.inr (Or.inr (Or.inl rfl))⟩, Prod.ext rfl (hval_rev (y₁ r)).symm⟩
        · rintro ⟨q, ⟨r, rfl | rfl | rfl | rfl⟩, rfl⟩
          · exact ⟨r, Or.inr (Or.inl (Prod.ext rfl (hval_rev (y₁ r)).symm))⟩
          · exact ⟨r, Or.inl (Prod.ext rfl (hval_rev (y₂ r)).symm)⟩
          · exact ⟨r, Or.inr (Or.inr (Or.inr (Prod.ext rfl (hval_rev (y₁ r)).symm)))⟩
          · exact ⟨r, Or.inr (Or.inr (Or.inl (Prod.ext rfl (hval_rev (y₂ r)).symm)))⟩
      rw [himg_eq]
      exact noThreeInLine_reflY hno3_rect
    exact hdispatch y₁' y₂' hsum' hlt' hrel' hno3'

end OMA.R_oeis_a000769_R1_H1_R1
