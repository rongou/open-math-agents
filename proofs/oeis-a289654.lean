import OMAStatements.S_oeis_a289654
import Mathlib

-- Problem: A289654, mesh patterns of length 2 and the pattern 321.
-- Credit: @sonuishaq67 (shorter replacement of the proof merged earlier)
-- The Dyck-function count and the bijection between 123-avoiding permutations and Dyck
-- functions (section Reused) are taken from proofs/oeis-a220097.lean by Michael Siebert
-- (merged in this repository, Apache License 2.0). The mesh-pattern part was written for this file.

namespace OMA.S_oeis_a289654.Proof

open scoped BigOperators Classical
open Finset

section Reused

/-!
## Part 1: Dyck functions and Catalan numbers

A Dyck function of size `m` is a monotone map `g : Fin m → Fin m` with `g k ≤ k`.
-/

private def Dyck (m : ℕ) : Finset (Fin m → Fin m) :=
  Finset.univ.filter fun g => Monotone g ∧ ∀ k : Fin m, g k ≤ k

private lemma card_dyck_zero : (Dyck 0).card = catalan 0 := by
  have h1 : Dyck 0 = Finset.univ := by
    ext g; simp only [Dyck, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨fun a b _ => a.elim0, fun k => k.elim0⟩
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp [catalan]

private lemma card_dyck_succ (m : ℕ) :
    (Dyck (m + 1)).card = ∑ j ∈ Finset.range (m + 1), (Dyck j).card * (Dyck (m - j)).card := by
  -- Partition Dyck (m + 1) by the largest fixed point j : Fin (m + 1) with g j = j
  let maxFix (g : Fin (m + 1) → Fin (m + 1)) (hg : g ∈ Dyck (m + 1)) : Fin (m + 1) :=
    (Finset.univ.filter fun i : Fin (m + 1) => g i = i).max' (by
      refine ⟨⟨0, Nat.succ_pos m⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hle := (mem_filter.mp hg).2.2 ⟨0, Nat.succ_pos m⟩
      exact Fin.ext (Nat.eq_zero_of_le_zero hle))
  have hmaxFix_eq : ∀ g hg, g (maxFix g hg) = maxFix g hg := fun g hg =>
    (mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun i : Fin (m + 1) => g i = i) _)).2
  have hmaxFix_gt : ∀ g hg (i : Fin (m + 1)), maxFix g hg < i → g i < i := by
    intro g hg i hi
    have hle := (mem_filter.mp hg).2.2 i
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Fin (m + 1) => g k = k) :=
      mem_filter.mpr ⟨mem_univ _, heq⟩
    exact not_le_of_gt hi (Finset.le_max' _ i hmem)
  -- Express RHS as a sum over Sigma type
  have hrhs : ∑ j ∈ Finset.range (m + 1), (Dyck j).card * (Dyck (m - j)).card =
      ((Finset.univ : Finset (Fin (m + 1))).sigma fun j => (Dyck j.val) ×ˢ (Dyck (m - j.val))).card := by
    rw [Finset.card_sigma]
    simp_rw [Finset.card_product]
    rw [Fin.sum_univ_eq_sum_range (fun j => (Dyck j).card * (Dyck (m - j)).card)]
  rw [hrhs]
  refine Finset.card_bij
    (fun (g : Fin (m + 1) → Fin (m + 1)) (hg : g ∈ Dyck (m + 1)) =>
      let j := maxFix g hg
      ⟨j,
        (fun i : Fin j.val => ⟨(g ⟨i.val, by omega⟩).val,
          lt_of_le_of_lt ((mem_filter.mp hg).2.2 ⟨i.val, by omega⟩) i.isLt⟩,
         fun t : Fin (m - j.val) => ⟨(g ⟨j.val + 1 + t.val, by omega⟩).val - j.val, by
           have hlt := hmaxFix_gt g hg ⟨j.val + 1 + t.val, by omega⟩ (by
             change j.val < j.val + 1 + t.val; omega)
           change (g ⟨j.val + 1 + t.val, _⟩).val < j.val + 1 + t.val at hlt
           omega⟩)⟩)
    ?_ ?_ ?_
  · intro g hg
    have hmon := (mem_filter.mp hg).2.1
    have hle := (mem_filter.mp hg).2.2
    simp only [mem_sigma, mem_univ, mem_product, true_and, Dyck, mem_filter]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a b hab
      exact hmon (show (⟨a.val, by omega⟩ : Fin (m + 1)) ≤ ⟨b.val, by omega⟩ from hab)
    · intro k; exact hle ⟨k.val, by omega⟩
    · intro a b hab
      change (g ⟨(maxFix g hg).val + 1 + a.val, _⟩).val - (maxFix g hg).val ≤
        (g ⟨(maxFix g hg).val + 1 + b.val, _⟩).val - (maxFix g hg).val
      exact Nat.sub_le_sub_right
        (hmon (show (⟨(maxFix g hg).val + 1 + a.val, by omega⟩ : Fin (m + 1)) ≤
          ⟨(maxFix g hg).val + 1 + b.val, by omega⟩ by
            show (maxFix g hg).val + 1 + a.val ≤ (maxFix g hg).val + 1 + b.val
            change a.val ≤ b.val at hab; omega)) _
    · intro t
      have hlt := hmaxFix_gt g hg ⟨(maxFix g hg).val + 1 + t.val, by omega⟩ (by
        show (maxFix g hg).val < (maxFix g hg).val + 1 + t.val; omega)
      have hlt' : (g ⟨(maxFix g hg).val + 1 + t.val, by omega⟩).val < (maxFix g hg).val + 1 + t.val := hlt
      show (g ⟨(maxFix g hg).val + 1 + t.val, by omega⟩).val - (maxFix g hg).val ≤ t.val
      omega
  · intro g₁ hg₁ g₂ hg₂ heq
    have hj : maxFix g₁ hg₁ = maxFix g₂ hg₂ := congrArg Sigma.fst heq
    have h1 : ∀ (i : Fin (maxFix g₁ hg₁).val),
        (g₁ ⟨i.val, by omega⟩).val = (g₂ ⟨i.val, by omega⟩).val := by
      have hgen : ∀ {j₁ j₂ : Fin (m + 1)}
          {p₁ : (Fin j₁.val → Fin j₁.val) × (Fin (m - j₁.val) → Fin (m - j₁.val))}
          {p₂ : (Fin j₂.val → Fin j₂.val) × (Fin (m - j₂.val) → Fin (m - j₂.val))},
          (⟨j₁, p₁⟩ : Σ j : Fin (m + 1), (Fin j.val → Fin j.val) × (Fin (m - j.val) → Fin (m - j.val))) =
            ⟨j₂, p₂⟩ → ∀ (i : Fin j₁.val) (hi₂ : i.val < j₂.val), (p₁.1 i).val = (p₂.1 ⟨i.val, hi₂⟩).val := by
        intro j₁ j₂ p₁ p₂ h; cases h; intro i _; rfl
      intro i
      exact hgen heq i (hj ▸ i.isLt)
    have h2 : ∀ (t : Fin (m - (maxFix g₁ hg₁).val)),
        (g₁ ⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩).val - (maxFix g₁ hg₁).val =
        (g₂ ⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩).val - (maxFix g₁ hg₁).val := by
      have hgen : ∀ {j₁ j₂ : Fin (m + 1)}
          {p₁ : (Fin j₁.val → Fin j₁.val) × (Fin (m - j₁.val) → Fin (m - j₁.val))}
          {p₂ : (Fin j₂.val → Fin j₂.val) × (Fin (m - j₂.val) → Fin (m - j₂.val))},
          (⟨j₁, p₁⟩ : Σ j : Fin (m + 1), (Fin j.val → Fin j.val) × (Fin (m - j.val) → Fin (m - j.val))) =
            ⟨j₂, p₂⟩ → ∀ (t : Fin (m - j₁.val)) (ht₂ : t.val < m - j₂.val), (p₁.2 t).val = (p₂.2 ⟨t.val, ht₂⟩).val := by
        intro j₁ j₂ p₁ p₂ h; cases h; intro t _; rfl
      intro t
      have ht := hgen heq t (hj ▸ t.isLt)
      simpa [hj] using ht
    funext i
    apply Fin.ext
    by_cases hlt : i.val < (maxFix g₁ hg₁).val
    · exact h1 ⟨i.val, hlt⟩
    · by_cases heqi : i.val = (maxFix g₁ hg₁).val
      · have hi1 : i = maxFix g₁ hg₁ := Fin.ext heqi
        rw [hi1, hmaxFix_eq g₁ hg₁, hj, hmaxFix_eq g₂ hg₂]
      · have hgt : (maxFix g₁ hg₁).val < i.val := by omega
        let t : Fin (m - (maxFix g₁ hg₁).val) := ⟨i.val - (maxFix g₁ hg₁).val - 1, by omega⟩
        have ht := h2 t
        have hidx : (⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩ : Fin (m + 1)) = i := by
          apply Fin.ext; dsimp [t]; omega
        rw [hidx] at ht
        have hge1 : (maxFix g₁ hg₁).val ≤ (g₁ i).val := by
          have := (mem_filter.mp hg₁).2.1 (le_of_lt (show maxFix g₁ hg₁ < i from hgt))
          rw [hmaxFix_eq g₁ hg₁] at this; exact this
        have hge2 : (maxFix g₁ hg₁).val ≤ (g₂ i).val := by
          have hgt2 : maxFix g₂ hg₂ < i := by rw [← hj]; exact hgt
          have := (mem_filter.mp hg₂).2.1 (le_of_lt hgt2)
          rw [hmaxFix_eq g₂ hg₂, ← hj] at this; exact this
        omega
  · rintro ⟨j, ⟨h₁, h₂⟩⟩ hmem
    simp only [mem_sigma, mem_univ, mem_product, true_and, Dyck, mem_filter] at hmem
    rcases hmem with ⟨⟨h₁_mon, h₁_le⟩, ⟨h₂_mon, h₂_le⟩⟩
    let g : Fin (m + 1) → Fin (m + 1) := fun i =>
      if hlt : i.val < j.val then ⟨(h₁ ⟨i.val, hlt⟩).val, by omega⟩
      else if heqi : i.val = j.val then j
      else ⟨j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val, by
        have := (h₂ ⟨i.val - j.val - 1, by omega⟩).isLt; omega⟩
    have hg_mem : g ∈ Dyck (m + 1) := by
      simp only [Dyck, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro a b hab
        change (g a).val ≤ (g b).val
        dsimp only [g]
        split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
        · exact h₁_mon (show (⟨a.val, ha1⟩ : Fin j.val) ≤ ⟨b.val, hb1⟩ from hab)
        · exact le_of_lt (h₁ ⟨a.val, ha1⟩).isLt
        · exact le_trans (le_of_lt (h₁ ⟨a.val, ha1⟩).isLt) (Nat.le_add_right _ _)
        · omega
        · exact le_refl _
        · exact Nat.le_add_right _ _
        · omega
        · omega
        · exact Nat.add_le_add_left (h₂_mon (show (⟨a.val - j.val - 1, by omega⟩ : Fin (m - j.val)) ≤
            ⟨b.val - j.val - 1, by omega⟩ by
              show a.val - j.val - 1 ≤ b.val - j.val - 1; change a.val ≤ b.val at hab; omega)) _
      · intro i
        change (g i).val ≤ i.val
        dsimp only [g]
        split_ifs with h1 h2
        · exact h₁_le ⟨i.val, h1⟩
        · omega
        · have hle2 : (h₂ ⟨i.val - j.val - 1, by omega⟩).val ≤ i.val - j.val - 1 :=
            h₂_le ⟨i.val - j.val - 1, by omega⟩
          show j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val ≤ i.val
          omega
    have hmf : maxFix g hg_mem = j := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro i hi
        have hgi : g i = i := (mem_filter.mp hi).2
        by_contra hgt
        push_neg at hgt
        have hlt : j.val < i.val := hgt
        have h1 : ¬ i.val < j.val := by omega
        have h2 : i.val ≠ j.val := by omega
        have hval : (g i).val = j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val := by
          dsimp only [g]; rw [dif_neg h1, dif_neg h2]
        have hle2 := h₂_le ⟨i.val - j.val - 1, by omega⟩
        change (h₂ _).val ≤ i.val - j.val - 1 at hle2
        have : (g i).val = i.val := congrArg Fin.val hgi
        omega
      · refine Finset.le_max' _ j (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only [g]
        rw [dif_neg (lt_irrefl _), dif_pos rfl]
    refine ⟨g, hg_mem, ?_⟩
    have hmf_eq : ∀ (k : Fin (m + 1)) (hk : j = k)
        (h_lt : ∀ i : Fin k.val, (g ⟨i.val, by omega⟩).val < k.val)
        (h_ge : ∀ t : Fin (m - k.val), (g ⟨k.val + 1 + t.val, by omega⟩).val - k.val < m - k.val),
        (⟨k, (fun i => ⟨(g ⟨i.val, by omega⟩).val, h_lt i⟩,
              fun t => ⟨(g ⟨k.val + 1 + t.val, by omega⟩).val - k.val, h_ge t⟩)⟩ :
          Σ k : Fin (m + 1), (Fin k.val → Fin k.val) × (Fin (m - k.val) → Fin (m - k.val))) =
        ⟨j, (h₁, h₂)⟩ := by
      rintro _ rfl h_lt h_ge
      congr 1
      ext1
      · funext i
        apply Fin.ext
        dsimp only [g]
        rw [dif_pos i.isLt]
      · funext t
        apply Fin.ext
        dsimp only [g]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hidx : (⟨j.val + 1 + t.val - j.val - 1, by omega⟩ : Fin (m - j.val)) = t :=
          Fin.ext (show j.val + 1 + t.val - j.val - 1 = t.val by omega)
        simp only [hidx, Nat.add_sub_cancel_left]
    exact hmf_eq (maxFix g hg_mem) hmf.symm _ _

private lemma card_dyck (m : ℕ) : (Dyck m).card = catalan m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact card_dyck_zero
    | succ m =>
      rw [card_dyck_succ, catalan_succ']
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [ih j (by omega), ih (m - j) (by omega)]

/-!
## Part 2: Bad indices in Dyck functions and contraction bijection
-/

/-!
## Part 4: Bijection between 123-avoiding permutations and Dyck functions
-/

private def Perm123 (m : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun π =>
    ∀ i j k : Fin m, i < j → j < k → ¬ (π i < π j ∧ π j < π k)

private lemma permToDyck_nonempty {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (Finset.univ.filter fun i : Fin m => (π i).val ≤ m - 1 - k.val).Nonempty := by
  refine ⟨π.symm ⟨0, Nat.pos_of_ne_zero (by have := k.isLt; omega)⟩, ?_⟩
  simp only [mem_filter, mem_univ, Equiv.apply_symm_apply, true_and]; omega

private def permToDyck {m : ℕ} (π : Equiv.Perm (Fin m)) : Fin m → Fin m := fun k =>
  (Finset.univ.filter fun i : Fin m => (π i).val ≤ m - 1 - k.val).min' (permToDyck_nonempty π k)

private lemma permToDyck_mem_dyck {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permToDyck π ∈ Dyck m := by
  simp only [Dyck, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · intro a b hab
    refine Finset.min'_le _ _ ?_
    have hmem : (π (permToDyck π b)).val ≤ m - 1 - b.val :=
      (mem_filter.mp (Finset.min'_mem _ (permToDyck_nonempty π b))).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change a.val ≤ b.val at hab
    have := b.isLt; omega
  · intro k
    -- Every i < permToDyck π k has π i > m - 1 - k, and there are only k values > m - 1 - k
    let p := permToDyck π k
    have hlt_gt : ∀ i : Fin m, i < p → m - 1 - k.val < (π i).val := by
      intro i hi
      by_contra hle
      push_neg at hle
      have hmem : i ∈ Finset.univ.filter fun j : Fin m => (π j).val ≤ m - 1 - k.val :=
        mem_filter.mpr ⟨mem_univ _, hle⟩
      exact not_le_of_gt hi (Finset.min'_le _ i hmem)
    let S₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < p.val
    let S₂ : Finset (Fin m) := Finset.univ.filter fun v : Fin m => m - 1 - k.val < v.val
    have himg : S₁.image π ⊆ S₂ := by
      intro v hv
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hlt_gt i (mem_filter.mp hi).2⟩
    have hcard1 : S₁.card = p.val := by
      have hsub : S₁ = (Finset.range p.val).attach.image
          (fun x => (⟨x.1, by have := mem_range.mp x.2; have := p.isLt; omega⟩ : Fin m)) := by
        ext i; simp only [S₁, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        constructor
        · intro hi; exact ⟨i.val, mem_range.mpr hi, Fin.ext rfl⟩
        · rintro ⟨x, hx, hix⟩; rw [← hix]; exact mem_range.mp hx
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hcard2 : S₂.card = k.val := by
      have hcomp : S₂.card + (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val).card = m := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_fin m
          ext v; simp only [S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hle_card : (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val).card = m - k.val := by
        have hsub : (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val) =
            (Finset.range (m - k.val)).attach.image
              (fun x => (⟨x.1, by have := mem_range.mp x.2; omega⟩ : Fin m)) := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
          constructor
          · intro hv; exact ⟨v.val, mem_range.mpr (by have := k.isLt; omega), Fin.ext rfl⟩
          · rintro ⟨x, hx, hvx⟩; rw [← hvx]; have := mem_range.mp hx; have := k.isLt; simp only; omega
        rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have := k.isLt; omega
    have hle_c := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ π.injective, hcard1, hcard2] at hle_c
    exact hle_c

private lemma permToDyck_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (π (permToDyck π k)).val ≤ m - 1 - k.val ∧
    ∀ i : Fin m, i < permToDyck π k → m - 1 - k.val < (π i).val := by
  have hmem := Finset.min'_mem _ (permToDyck_nonempty π k)
  refine ⟨(mem_filter.mp hmem).2, fun i hi => ?_⟩
  by_contra hle; push_neg at hle
  exact not_le_of_gt hi (Finset.min'_le _ i (mem_filter.mpr ⟨mem_univ _, hle⟩))

private lemma permToDyck_lrMin_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (∀ i : Fin m, i < π.symm ⟨m - 1 - k.val, by omega⟩ → m - 1 - k.val < (π i).val) ↔
    (∀ hk1 : k.val + 1 < m, (permToDyck π k).val < (permToDyck π ⟨k.val + 1, hk1⟩).val) := by
  let v : Fin m := ⟨m - 1 - k.val, by omega⟩
  constructor
  · intro hlr hk1
    have hpk : permToDyck π k = π.symm v := by
      apply le_antisymm
      · refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [Equiv.apply_symm_apply]
      · by_contra hgt; push_neg at hgt
        have h1 := hlr (permToDyck π k) hgt
        have h2 := (permToDyck_spec π k).1
        omega
    rw [hpk]
    by_contra hle; push_neg at hle
    have hle' : permToDyck π ⟨k.val + 1, hk1⟩ ≤ π.symm v := hle
    have hval := (permToDyck_spec π ⟨k.val + 1, hk1⟩).1
    simp only at hval
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have h1 := hlr _ hlt; omega
    · rw [heq, Equiv.apply_symm_apply] at hval
      dsimp only [v] at hval; omega
  · intro hstrict i hi
    have hpk_le : permToDyck π k ≤ π.symm v := by
      refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Equiv.apply_symm_apply]
    have hpk_eq : permToDyck π k = π.symm v := by
      apply le_antisymm hpk_le
      by_contra hlt; push_neg at hlt
      have hval := (permToDyck_spec π k).1
      have hne : π (permToDyck π k) ≠ v := fun heq =>
        ne_of_lt hlt (by rw [← heq, Equiv.symm_apply_apply])
      have hv_lt : (π (permToDyck π k)).val < m - 1 - k.val := by
        have : (π (permToDyck π k)).val ≠ m - 1 - k.val := fun h => hne (Fin.ext h)
        omega
      have hk1 : k.val + 1 < m := by omega
      have hle_next : permToDyck π ⟨k.val + 1, hk1⟩ ≤ permToDyck π k := by
        refine Finset.min'_le _ (permToDyck π k) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        simp only; omega
      exact not_le_of_gt (hstrict hk1) hle_next
    rw [← hpk_eq] at hi
    exact (permToDyck_spec π k).2 i hi

private def isPeak {m : ℕ} (g : Fin m → Fin m) (k : Fin m) : Prop :=
  ∀ hk1 : k.val + 1 < m, (g k).val < (g ⟨k.val + 1, hk1⟩).val

private lemma strictAntiOn_eq_of_image_eq {m : ℕ} {S : Finset (Fin m)}
    {f₁ f₂ : Fin m → Fin m}
    (h1 : ∀ a ∈ S, ∀ b ∈ S, a < b → f₁ b < f₁ a)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, a < b → f₂ b < f₂ a)
    (himg : S.image f₁ = S.image f₂) :
    ∀ a ∈ S, f₁ a = f₂ a := by
  intro a ha
  -- Both {b ∈ S | b < a} map bijectively onto {v ∈ S.image f_i | f_i a < v}
  have hcard : ∀ (f : Fin m → Fin m), (∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x) →
      (S.filter fun b => b < a).card = ((S.image f).filter fun v => f a < v).card := by
    intro f hf
    have heq : (S.filter fun b => b < a).image f = (S.image f).filter fun v => f a < v := by
      ext v
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨b, ⟨hbS, hba⟩, rfl⟩
        exact ⟨⟨b, hbS, rfl⟩, hf b hbS a ha hba⟩
      · rintro ⟨⟨b, hbS, rfl⟩, hlt⟩
        refine ⟨b, ⟨hbS, ?_⟩, rfl⟩
        rcases lt_trichotomy b a with hba | rfl | hab
        · exact hba
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (hf a ha b hbS hab)) (lt_irrefl _)
    rw [← heq]
    refine (Finset.card_image_of_injOn ?_).symm
    intro x hx y hy hxy
    have hxS := (mem_filter.mp hx).1
    have hyS := (mem_filter.mp hy).1
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (ne_of_gt (hf x hxS y hyS hlt))
    · rfl
    · exact absurd hxy (ne_of_lt (hf y hyS x hxS hgt))
  have hc1 := hcard f₁ h1
  have hc2 := hcard f₂ h2
  rw [himg] at hc1
  have hceq : ((S.image f₂).filter fun v => f₁ a < v).card =
      ((S.image f₂).filter fun v => f₂ a < v).card := hc1.symm.trans hc2
  rcases lt_trichotomy (f₁ a) (f₂ a) with hlt | heq | hgt
  · have hsub : ((S.image f₂).filter fun v => f₂ a < v) ⊂ ((S.image f₂).filter fun v => f₁ a < v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f₂ a, mem_filter.mpr ⟨mem_image_of_mem f₂ ha, hlt⟩, ?_⟩
        simp [lt_irrefl]
      · intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans hlt (mem_filter.mp hv).2⟩
    exact absurd (Finset.card_lt_card hsub) (by omega)
  · exact heq
  · have hsub : ((S.image f₂).filter fun v => f₁ a < v) ⊂ ((S.image f₂).filter fun v => f₂ a < v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f₁ a, mem_filter.mpr ⟨himg ▸ mem_image_of_mem f₁ ha, hgt⟩, ?_⟩
        simp [lt_irrefl]
      · intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans hgt (mem_filter.mp hv).2⟩
    exact absurd (Finset.card_lt_card hsub) (by omega)

private lemma permToDyck_peak_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m)
    (hpk : isPeak (permToDyck π) k) :
    π (permToDyck π k) = ⟨m - 1 - k.val, by omega⟩ := by
  have hlr := (permToDyck_lrMin_iff π k).mpr hpk
  let v : Fin m := ⟨m - 1 - k.val, by omega⟩
  have hpos : permToDyck π k = π.symm v := by
    apply le_antisymm
    · refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Equiv.apply_symm_apply]
    · by_contra hlt; push_neg at hlt
      have := hlr _ hlt
      have := (permToDyck_spec π k).1
      omega
  rw [hpos, Equiv.apply_symm_apply]

private lemma permToDyck_injOn {m : ℕ} :
    Set.InjOn (permToDyck (m := m)) (Perm123 m : Set (Equiv.Perm (Fin m))) := by
  intro π₁ hπ₁ π₂ hπ₂ heq
  classical
  have h1 := (mem_filter.mp hπ₁).2
  have h2 := (mem_filter.mp hπ₂).2
  let g := permToDyck π₁
  let peakKs : Finset (Fin m) := Finset.univ.filter (isPeak g)
  let L : Finset (Fin m) := peakKs.image g
  -- For π ∈ {π₁, π₂}, i ∈ L ↔ i is an LR-min of π
  have hlr_mem : ∀ (π : Equiv.Perm (Fin m)), permToDyck π = g →
      ∀ i : Fin m, i ∈ L ↔ (∀ j : Fin m, j < i → π i < π j) := by
    intro π hpg i
    constructor
    · intro hiL
      rcases mem_image.mp hiL with ⟨k, hk, rfl⟩
      have hpk : isPeak (permToDyck π) k := by rw [hpg]; exact (mem_filter.mp hk).2
      have hlr := (permToDyck_lrMin_iff π k).mpr hpk
      have hval := permToDyck_peak_eq π k hpk
      have hpos : g k = π.symm ⟨m - 1 - k.val, by omega⟩ := by
        rw [← hpg, ← hval, Equiv.symm_apply_apply]
      intro j hj
      rw [hpos] at hj
      have hgt := hlr j hj
      rw [← hpg, hval]
      exact hgt
    · intro hlr
      let k : Fin m := ⟨m - 1 - (π i).val, by omega⟩
      have hv : (⟨m - 1 - k.val, by omega⟩ : Fin m) = π i := by
        apply Fin.ext; dsimp [k]; have := (π i).isLt; omega
      have hpk : isPeak (permToDyck π) k := by
        refine (permToDyck_lrMin_iff π k).mp ?_
        intro j hj
        rw [hv, Equiv.symm_apply_apply] at hj
        have := hlr j hj
        have hkeq : m - 1 - k.val = (π i).val := congrArg Fin.val hv
        rw [hkeq]; exact this
      have hpos : permToDyck π k = i := by
        have hval := permToDyck_peak_eq π k hpk
        exact π.injective (hval.trans hv)
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by rwa [← hpg]⟩, ?_⟩
      rw [← hpg, hpos]
  -- On L, π₁ i = π₂ i
  have hEqOnL : ∀ i ∈ L, π₁ i = π₂ i := by
    intro i hiL
    rcases mem_image.mp hiL with ⟨k, hk, rfl⟩
    have hpk1 : isPeak (permToDyck π₁) k := (mem_filter.mp hk).2
    have hpk2 : isPeak (permToDyck π₂) k := by rw [← heq]; exact hpk1
    have h1v := permToDyck_peak_eq π₁ k hpk1
    have h2v := permToDyck_peak_eq π₂ k hpk2
    dsimp only [g]
    rw [h1v, heq, h2v]
  -- On Lᶜ, both π₁ and π₂ are strictly decreasing and have the same image
  have hanti : ∀ (π : Equiv.Perm (Fin m)), π ∈ Perm123 m → permToDyck π = g →
      ∀ a ∈ Lᶜ, ∀ b ∈ Lᶜ, a < b → π b < π a := by
    intro π hπ hpg a ha b _ hab
    by_contra hle; push_neg at hle
    have hlt : π a < π b := lt_of_le_of_ne hle (fun h => ne_of_lt hab (π.injective h))
    have hnotlr : ¬ ∀ j : Fin m, j < a → π a < π j := by
      rw [← hlr_mem π hpg a]; exact mem_compl.mp ha
    push_neg at hnotlr
    rcases hnotlr with ⟨j, hja, hle_j⟩
    have hlt_j : π j < π a := lt_of_le_of_ne hle_j (fun h => ne_of_lt hja (π.injective h))
    exact (mem_filter.mp hπ).2 j a b hja hab ⟨hlt_j, hlt⟩
  have himg_eq : Lᶜ.image π₁ = Lᶜ.image π₂ := by
    have hcomp : ∀ π : Equiv.Perm (Fin m), Lᶜ.image π = (L.image π)ᶜ := by
      intro π; ext v
      simp only [mem_image, mem_compl]
      constructor
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact ha (π.injective hba ▸ hb)
      · intro hv
        refine ⟨π.symm v, fun hmem => hv ⟨π.symm v, hmem, Equiv.apply_symm_apply π v⟩,
          Equiv.apply_symm_apply π v⟩
    rw [hcomp π₁, hcomp π₂]
    congr 1
    exact Finset.image_congr hEqOnL
  have hEqOnLc := strictAntiOn_eq_of_image_eq (hanti π₁ hπ₁ rfl) (hanti π₂ hπ₂ heq.symm) himg_eq
  ext i
  by_cases hi : i ∈ L
  · exact congrArg Fin.val (hEqOnL i hi)
  · exact congrArg Fin.val (hEqOnLc i (mem_compl.mpr hi))

private lemma permToDyck_surjOn {m : ℕ} :
    Set.SurjOn (permToDyck (m := m)) (Perm123 m : Set (Equiv.Perm (Fin m)))
      (Dyck m : Set (Fin m → Fin m)) := by
  intro g hg
  classical
  by_cases hm : m = 0
  · subst hm
    refine ⟨Equiv.refl (Fin 0), ?_, ?_⟩
    · simp only [Finset.mem_coe, Perm123, mem_filter, mem_univ, true_and]; intro i; exact i.elim0
    · funext k; exact k.elim0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hmon := (mem_filter.mp hg).2.1
  have hle := (mem_filter.mp hg).2.2
  let peakKs : Finset (Fin m) := Finset.univ.filter (isPeak g)
  -- Helper: every k has a smallest peak ≥ k, with the same g-value!
  have hnext_peak : ∀ k : Fin m, ∃ t ∈ peakKs, k ≤ t ∧ g t = g k := by
    intro k
    let S : Finset (Fin m) := Finset.univ.filter fun t : Fin m => g t = g k
    have hne : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    let t := S.max' hne
    have htS : t ∈ S := Finset.max'_mem S hne
    have hgt : g t = g k := (mem_filter.mp htS).2
    have hkt : k ≤ t := Finset.le_max' S k (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have htpk : t ∈ peakKs := by
      refine mem_filter.mpr ⟨mem_univ _, fun ht1 => ?_⟩
      have hge : (g t).val ≤ (g ⟨t.val + 1, ht1⟩).val :=
        hmon (show t ≤ ⟨t.val + 1, ht1⟩ by change t.val ≤ t.val + 1; omega)
      refine lt_of_le_of_ne hge ?_
      intro heq
      have hmem : (⟨t.val + 1, ht1⟩ : Fin m) ∈ S :=
        mem_filter.mpr ⟨mem_univ _, Fin.ext (heq.symm.trans (congrArg Fin.val hgt))⟩
      have hle_max := Finset.le_max' S ⟨t.val + 1, ht1⟩ hmem
      change t.val + 1 ≤ t.val at hle_max
      omega
    exact ⟨t, htpk, hkt, hgt⟩
  -- g is strictly monotone on peakKs
  have hg_strict : ∀ a ∈ peakKs, ∀ b ∈ peakKs, a < b → g a < g b := by
    intro a ha b _ hab
    have ha1 : a.val + 1 < m := by have := b.isLt; change a.val < b.val at hab; omega
    have h1 := (mem_filter.mp ha).2 ha1
    have h2 : (g ⟨a.val + 1, ha1⟩).val ≤ (g b).val :=
      hmon (show (⟨a.val + 1, ha1⟩ : Fin m) ≤ b by change a.val + 1 ≤ b.val; change a.val < b.val at hab; omega)
    exact lt_of_lt_of_le h1 h2
  have hg_inj : Set.InjOn g (peakKs : Set (Fin m)) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_lt (hg_strict a ha b hb hlt))
    · rfl
    · exact absurd hab (ne_of_gt (hg_strict b hb a ha hgt))
  let L : Finset (Fin m) := peakKs.image g
  let flip : Fin m → Fin m := fun k => ⟨m - 1 - k.val, by omega⟩
  have hflip_inj : Function.Injective flip := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [flip] at this; have := a.isLt; have := b.isLt; omega)
  let V : Finset (Fin m) := peakKs.image flip
  have h0_mem_L : (⟨0, hm_pos⟩ : Fin m) ∈ L := by
    rcases hnext_peak ⟨0, hm_pos⟩ with ⟨t, htpk, _, hgt⟩
    have hg0 : g ⟨0, hm_pos⟩ = ⟨0, hm_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (hle ⟨0, hm_pos⟩))
    exact mem_image.mpr ⟨t, htpk, hgt.trans hg0⟩
  have hcard_LV : L.card = V.card := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_image_of_injective _ hflip_inj]
  have hcard_compl : Lᶜ.card = Vᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_LV]
  let eL : Fin Lᶜ.card ≃o ↥Lᶜ := Lᶜ.orderIsoOfFin rfl
  let eV : Fin Vᶜ.card ≃o ↥Vᶜ := Vᶜ.orderIsoOfFin rfl
  -- Define f : Fin m → Fin m
  let f : Fin m → Fin m := fun i =>
    if hi : i ∈ L then
      flip (Classical.choose (mem_image.mp hi))
    else
      (eV ⟨Vᶜ.card - 1 - (eL.symm ⟨i, mem_compl.mpr hi⟩).val, by
        have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt; omega⟩).val
  have hf_on_peak : ∀ k ∈ peakKs, f (g k) = flip k := by
    intro k hk
    have hmem : g k ∈ L := mem_image.mpr ⟨k, hk, rfl⟩
    dsimp only [f]
    rw [dif_pos hmem]
    have hspec := Classical.choose_spec (mem_image.mp hmem)
    have heqk : Classical.choose (mem_image.mp hmem) = k := hg_inj hspec.1 hk hspec.2
    rw [heqk]
  have hf_mem_V : ∀ i ∈ L, f i ∈ V := by
    intro i hi
    rcases mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [hf_on_peak k hk]
    exact mem_image.mpr ⟨k, hk, rfl⟩
  have hf_mem_Vc : ∀ i, i ∉ L → f i ∈ Vᶜ := by
    intro i hi
    dsimp only [f]; rw [dif_neg hi]
    exact (eV _).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · rcases mem_image.mp ha with ⟨ka, hka, rfl⟩
      rcases mem_image.mp hb with ⟨kb, hkb, rfl⟩
      rw [hf_on_peak ka hka, hf_on_peak kb hkb] at hab
      rw [hflip_inj hab]
    · exact absurd (hab ▸ hf_mem_V a ha) (mem_compl.mp (hf_mem_Vc b hb))
    · exact absurd (hab.symm ▸ hf_mem_V b hb) (mem_compl.mp (hf_mem_Vc a ha))
    · dsimp only [f] at hab
      rw [dif_neg ha, dif_neg hb] at hab
      have h1 := eV.injective (Subtype.ext hab)
      have h2 : Vᶜ.card - 1 - (eL.symm ⟨a, mem_compl.mpr ha⟩).val =
          Vᶜ.card - 1 - (eL.symm ⟨b, mem_compl.mpr hb⟩).val := congrArg Fin.val h1
      have hlt_a := (eL.symm ⟨a, mem_compl.mpr ha⟩).isLt
      have hlt_b := (eL.symm ⟨b, mem_compl.mpr hb⟩).isLt
      have h3 : eL.symm ⟨a, mem_compl.mpr ha⟩ = eL.symm ⟨b, mem_compl.mpr hb⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eL.symm.injective h3)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ_apply : ∀ i, π i = f i := fun _ => rfl
  -- Strict decrease on Lᶜ
  have hf_anti_Lc : ∀ a ∈ Lᶜ, ∀ b ∈ Lᶜ, a < b → f b < f a := by
    intro a ha b hb hab
    have ha' : a ∉ L := mem_compl.mp ha
    have hb' : b ∉ L := mem_compl.mp hb
    dsimp only [f]; rw [dif_neg ha', dif_neg hb']
    have hlt_idx : (eL.symm ⟨a, ha⟩).val < (eL.symm ⟨b, hb⟩).val :=
      eL.symm.strictMono (show (⟨a, ha⟩ : ↥Lᶜ) < ⟨b, hb⟩ from hab)
    have hlt_b := (eL.symm ⟨b, hb⟩).isLt
    exact eV.strictMono (show (⟨Vᶜ.card - 1 - (eL.symm ⟨b, hb⟩).val, _⟩ : Fin Vᶜ.card) <
      ⟨Vᶜ.card - 1 - (eL.symm ⟨a, ha⟩).val, _⟩ by
        show Vᶜ.card - 1 - (eL.symm ⟨b, hb⟩).val < Vᶜ.card - 1 - (eL.symm ⟨a, ha⟩).val; omega)
  -- Key lemma: for i ∉ L, let j be the largest element of L < i; then f j < f i!
  have hf_gt_prev : ∀ i : Fin m, i ∉ L →
      ∃ j ∈ L, j < i ∧ f j < f i := by
    intro i hi
    let Llt : Finset (Fin m) := L.filter fun j => j < i
    have hi_pos : 0 < i.val := by
      by_contra h0; push_neg at h0
      have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext (by show i.val = 0; omega)
      exact hi (hi0 ▸ h0_mem_L)
    have hne : Llt.Nonempty := ⟨⟨0, hm_pos⟩, mem_filter.mpr ⟨h0_mem_L, hi_pos⟩⟩
    let j := Llt.max' hne
    have hj_mem : j ∈ Llt := Finset.max'_mem Llt hne
    have hjL : j ∈ L := (mem_filter.mp hj_mem).1
    have hji : j < i := (mem_filter.mp hj_mem).2
    rcases mem_image.mp hjL with ⟨k, hk, hgk_eq⟩
    have hji_k : g k < i := hgk_eq.symm ▸ hji
    -- Show i.val ≤ k.val
    have hik : i.val ≤ k.val := by
      by_cases hk1 : k.val + 1 < m
      · rcases hnext_peak ⟨k.val + 1, hk1⟩ with ⟨k', hk'pk, _, hgk'⟩
        have hgk'_gt : g k < g k' := by
          rw [hgk']; exact (mem_filter.mp hk).2 hk1
        have hgk'_ge_i : i < g k' := by
          by_contra hle_i; push_neg at hle_i
          have hne_i : g k' ≠ i := fun h => hi (h ▸ mem_image.mpr ⟨k', hk'pk, rfl⟩)
          have hlt_i : g k' < i := lt_of_le_of_ne hle_i hne_i
          have hle_j : g k' ≤ g k := hgk_eq ▸ Finset.le_max' Llt (g k')
            (mem_filter.mpr ⟨mem_image.mpr ⟨k', hk'pk, rfl⟩, hlt_i⟩)
          exact not_le_of_gt hgk'_gt hle_j
        have hle_k1 := hle ⟨k.val + 1, hk1⟩
        rw [← hgk'] at hle_k1
        change i.val < (g k').val at hgk'_ge_i
        change (g k').val ≤ k.val + 1 at hle_k1
        omega
      · have := i.isLt; omega
    -- Now compare rank of i in Lᶜ with count of elements of Vᶜ > flip k!
    -- Count of {a ∈ L | a ≤ i} = {t ∈ peakKs | t ≤ k}.card
    have hL_le : (L.filter fun a => a ≤ i).card = (peakKs.filter fun t => t ≤ k).card := by
      have heq : (peakKs.filter fun t => t ≤ k).image g = L.filter fun a => a ≤ i := by
        ext a; simp only [mem_image, mem_filter, L]
        constructor
        · rintro ⟨t, ⟨htpk, htk⟩, rfl⟩
          exact ⟨⟨t, htpk, rfl⟩, le_trans (hmon htk) (le_of_lt hji_k)⟩
        · rintro ⟨⟨t, htpk, rfl⟩, hgt_i⟩
          refine ⟨t, ⟨htpk, ?_⟩, rfl⟩
          have hgt_lt : g t < i := lt_of_le_of_ne hgt_i (fun h => hi (h ▸ mem_image.mpr ⟨t, htpk, rfl⟩))
          have hgt_le : g t ≤ g k := hgk_eq ▸ Finset.le_max' Llt (g t)
            (mem_filter.mpr ⟨mem_image.mpr ⟨t, htpk, rfl⟩, hgt_lt⟩)
          by_contra hkt; push_neg at hkt
          exact not_le_of_gt (hg_strict k hk t htpk hkt) hgt_le
      rw [← heq]
      exact Finset.card_image_of_injOn (fun a ha b hb hab =>
        hg_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab)
    -- Count of {a : Fin m | a ≤ i} = i.val + 1
    have hall_le : (Finset.univ.filter fun a : Fin m => a ≤ i).card = i.val + 1 := by
      have hsub : (Finset.univ.filter fun a : Fin m => a ≤ i) =
          (Finset.range (i.val + 1)).attach.image
            (fun x => (⟨x.1, by have := mem_range.mp x.2; have := i.isLt; omega⟩ : Fin m)) := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        constructor
        · intro ha; exact ⟨a.val, mem_range.mpr (by change a.val ≤ i.val at ha; omega), Fin.ext rfl⟩
        · rintro ⟨x, hx, hax⟩; rw [← hax]; have := mem_range.mp hx; change x ≤ i.val; omega
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    -- Count of {a ∈ Lᶜ | a ≤ i} = (i.val + 1) - (peakKs.filter (· ≤ k)).card
    have hLc_le : (Lᶜ.filter fun a => a ≤ i).card + (peakKs.filter fun t => t ≤ k).card = i.val + 1 := by
      rw [← hL_le, ← Finset.card_union_of_disjoint]
      · rw [← hall_le]; congr 1; ext a; simp [mem_union, mem_filter, mem_compl]; tauto
      · exact Finset.disjoint_left.mpr fun a ha1 ha2 => (mem_compl.mp (mem_filter.mp ha1).1) (mem_filter.mp ha2).1
    -- Notice (eL.symm ⟨i, _⟩).val + 1 = (Lᶜ.filter (· ≤ i)).card
    have hrank_i : (eL.symm ⟨i, mem_compl.mpr hi⟩).val + 1 = (Lᶜ.filter fun a => a ≤ i).card := by
      let r := eL.symm ⟨i, mem_compl.mpr hi⟩
      have hsub : (Lᶜ.filter fun a => a ≤ i) =
          (Finset.range (r.val + 1)).attach.image
            (fun x => (eL ⟨x.1, by have := mem_range.mp x.2; have := r.isLt; omega⟩).val) := by
        ext a; simp only [mem_filter, mem_image, mem_attach, Subtype.exists]
        constructor
        · rintro ⟨haLc, hai⟩
          let ra := eL.symm ⟨a, haLc⟩
          have hle_r : ra ≤ r := eL.symm.monotone (show (⟨a, haLc⟩ : ↥Lᶜ) ≤ ⟨i, mem_compl.mpr hi⟩ from hai)
          refine ⟨ra.val, mem_range.mpr (by change ra.val ≤ r.val at hle_r; omega), trivial, ?_⟩
          have : eL ⟨ra.val, _⟩ = eL ra := rfl
          rw [this, OrderIso.apply_symm_apply]
        · rintro ⟨x, hx, _, ha_eq⟩
          rw [← ha_eq]
          refine ⟨(eL _).2, ?_⟩
          have hle_r : (⟨x, by have := mem_range.mp hx; have := r.isLt; omega⟩ : Fin Lᶜ.card) ≤ r := by
            have := mem_range.mp hx; show x ≤ r.val; omega
          have h := eL.monotone hle_r
          change ((eL ⟨x, _⟩ : ↥Lᶜ) : Fin m) ≤ (eL r : Fin m) at h
          simpa [r] using h
      rw [hsub, Finset.card_image_of_injective _ (fun a b h =>
          Subtype.ext (congrArg Fin.val (eL.injective (Subtype.ext h)))),
        Finset.card_attach, Finset.card_range]
    -- Count of {v ∈ V | flip k < v} = {t ∈ peakKs | t < k}.card = (peakKs.filter (· ≤ k)).card - 1
    have hV_gt : (V.filter fun v => flip k < v).card + 1 = (peakKs.filter fun t => t ≤ k).card := by
      have h1 : (peakKs.filter fun t => t < k).image flip = V.filter fun v => flip k < v := by
        ext v; simp only [mem_image, mem_filter, V]
        constructor
        · rintro ⟨t, ⟨htpk, htk⟩, rfl⟩
          refine ⟨⟨t, htpk, rfl⟩, ?_⟩
          dsimp [flip]; change m - 1 - k.val < m - 1 - t.val
          change t.val < k.val at htk; have := k.isLt; omega
        · rintro ⟨⟨t, htpk, rfl⟩, hlt⟩
          refine ⟨t, ⟨htpk, ?_⟩, rfl⟩
          dsimp [flip] at hlt; change m - 1 - k.val < m - 1 - t.val at hlt
          change t.val < k.val; have := t.isLt; have := k.isLt; omega
      rw [← h1, Finset.card_image_of_injective _ hflip_inj]
      have h2 : (peakKs.filter fun t => t ≤ k) = insert k (peakKs.filter fun t => t < k) := by
        ext t; simp only [mem_filter, mem_insert]; constructor
        · rintro ⟨ht, hle⟩; rcases lt_or_eq_of_le hle with h | rfl
          · exact Or.inr ⟨ht, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨ht, h⟩)
          · exact ⟨hk, le_refl _⟩
          · exact ⟨ht, le_of_lt h⟩
      rw [h2, Finset.card_insert_of_notMem (by simp)]
    -- Count of {v : Fin m | flip k < v} = k.val
    have hall_gt : (Finset.univ.filter fun v : Fin m => flip k < v).card = k.val := by
      have hsub : (Finset.univ.filter fun v : Fin m => flip k < v) =
          (Finset.range k.val).attach.image
            (fun x => (⟨m - 1 - x.1, by have := mem_range.mp x.2; have := k.isLt; omega⟩ : Fin m)) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, flip]
        constructor
        · intro hv; change m - 1 - k.val < v.val at hv
          exact ⟨m - 1 - v.val, mem_range.mpr (by have := v.isLt; have := k.isLt; omega),
            Fin.ext (show m - 1 - (m - 1 - v.val) = v.val by have := v.isLt; omega)⟩
        · rintro ⟨x, hx, hvx⟩; rw [← hvx]; show m - 1 - k.val < m - 1 - x
          have := mem_range.mp hx; have := k.isLt; omega
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => by
          have h' : m - 1 - a.1 = m - 1 - b.1 := congrArg Fin.val h
          have := mem_range.mp a.2; have := mem_range.mp b.2; have := k.isLt
          exact Subtype.ext (by omega)),
        Finset.card_attach, Finset.card_range]
    -- Count of {v ∈ Vᶜ | flip k < v} = k.val - (V.filter (flip k < ·)).card ≥ (eL.symm ⟨i, _⟩).val + 1!
    have hVc_gt : (Vᶜ.filter fun v => flip k < v).card + (V.filter fun v => flip k < v).card = k.val := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← hall_gt]; congr 1; ext v; simp [mem_union, mem_filter, mem_compl]; tauto
      · exact Finset.disjoint_left.mpr fun v hv1 hv2 => (mem_compl.mp (mem_filter.mp hv1).1) (mem_filter.mp hv2).1
    have hge_count : (eL.symm ⟨i, mem_compl.mpr hi⟩).val + 1 ≤ (Vᶜ.filter fun v => flip k < v).card := by
      omega
    -- Therefore, the (Vᶜ.card - 1 - rank(i))-th element of Vᶜ is > flip k!
    have hfi_gt : flip k < f i := by
      dsimp only [f]; rw [dif_neg hi]
      let idx : Fin Vᶜ.card := ⟨Vᶜ.card - 1 - (eL.symm ⟨i, mem_compl.mpr hi⟩).val, by
        have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt; omega⟩
      by_contra hle_v; push_neg at hle_v
      -- Then every element of Vᶜ.filter (flip k < ·) has eV-index > idx!
      have hsub : (Vᶜ.filter fun v => flip k < v) ⊆
          ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).image (fun q => (eV q).val) := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvVc, hvgt⟩
        refine mem_image.mpr ⟨eV.symm ⟨v, hvVc⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        by_contra hq; push_neg at hq
        have h1 : (eV (eV.symm ⟨v, hvVc⟩)).val ≤ (eV idx).val := eV.monotone hq
        have hvv : (eV (eV.symm ⟨v, hvVc⟩)).val = v := by simp
        rw [hvv] at h1
        exact not_lt_of_ge (le_trans h1 hle_v) hvgt
      have hcard_hi : (((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).image
          (fun q => (eV q).val)).card ≤ Vᶜ.card - 1 - idx.val := by
        calc _ ≤ ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).card :=
              Finset.card_image_le
          _ = Vᶜ.card - 1 - idx.val := by
              have hsub2 : ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q) =
                  (Finset.range (Vᶜ.card - 1 - idx.val)).attach.image
                    (fun x => (⟨idx.val + 1 + x.1, by have := mem_range.mp x.2; have := idx.isLt; omega⟩ : Fin Vᶜ.card)) := by
                ext q; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
                constructor
                · intro hq; change idx.val < q.val at hq
                  exact ⟨q.val - idx.val - 1, mem_range.mpr (by have := q.isLt; omega),
                    Fin.ext (show idx.val + 1 + (q.val - idx.val - 1) = q.val by omega)⟩
                · rintro ⟨x, hx, hqx⟩; rw [← hqx]; show idx.val < idx.val + 1 + x; omega
              rw [hsub2, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
                  have h' : idx.val + 1 + a.1 = idx.val + 1 + b.1 := congrArg Fin.val h; omega)),
                Finset.card_attach, Finset.card_range]
      have hle_c := le_trans (Finset.card_le_card hsub) hcard_hi
      dsimp only [idx] at hle_c
      have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt
      omega
    exact ⟨g k, mem_image.mpr ⟨k, hk, rfl⟩, hji_k, by rw [hf_on_peak k hk]; exact hfi_gt⟩
  -- Every j ∈ L is an LR-min of f!
  have hf_lr_L : ∀ j ∈ L, ∀ a : Fin m, a < j → f j < f a := by
    intro j hj a haj
    rcases mem_image.mp hj with ⟨kj, hkj, rfl⟩
    by_cases ha : a ∈ L
    · rcases mem_image.mp ha with ⟨ka, hka, rfl⟩
      have hlt_k : ka < kj := by
        by_contra hle_k; push_neg at hle_k
        rcases eq_or_lt_of_le hle_k with rfl | hgt
        · exact lt_irrefl _ haj
        · exact not_lt_of_gt (hg_strict kj hkj ka hka hgt) haj
      rw [hf_on_peak kj hkj, hf_on_peak ka hka]
      dsimp [flip]; change m - 1 - kj.val < m - 1 - ka.val
      change ka.val < kj.val at hlt_k; have := kj.isLt; omega
    · rcases hf_gt_prev a ha with ⟨j', hj'L, hj'a, hfj'a⟩
      have hj'j : j' < g kj := lt_trans hj'a haj
      rcases mem_image.mp hj'L with ⟨kj', hkj', rfl⟩
      have hlt_k : kj' < kj := by
        by_contra hle_k; push_neg at hle_k
        rcases eq_or_lt_of_le hle_k with rfl | hgt
        · exact lt_irrefl _ hj'j
        · exact not_lt_of_gt (hg_strict kj hkj kj' hkj' hgt) hj'j
      have h1 : f (g kj) < f (g kj') := by
        rw [hf_on_peak kj hkj, hf_on_peak kj' hkj']
        dsimp [flip]; change m - 1 - kj.val < m - 1 - kj'.val
        change kj'.val < kj.val at hlt_k; have := kj.isLt; omega
      exact lt_trans h1 hfj'a
  -- Now prove π ∈ Perm123 m!
  have hπ_123 : π ∈ Perm123 m := by
    refine mem_filter.mpr ⟨mem_univ _, fun a b c hab hbc ⟨h1, h2⟩ => ?_⟩
    rw [hπ_apply, hπ_apply] at h1
    rw [hπ_apply, hπ_apply] at h2
    have hbLc : b ∈ Lᶜ := mem_compl.mpr fun hbL => not_lt_of_gt (hf_lr_L b hbL a hab) h1
    have hcLc : c ∈ Lᶜ := mem_compl.mpr fun hcL => not_lt_of_gt (hf_lr_L c hcL b hbc) h2
    exact not_lt_of_gt (hf_anti_Lc b hbLc c hcLc hbc) h2
  -- And prove permToDyck π = g!
  have hπ_dyck : permToDyck π = g := by
    funext k
    rcases hnext_peak k with ⟨t, htpk, hkt, hgt⟩
    rw [← hgt]
    apply le_antisymm
    · refine Finset.min'_le _ (g t) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hπ_apply, hf_on_peak t htpk]
      dsimp [flip]
      change k.val ≤ t.val at hkt; omega
    · refine Finset.le_min' _ _ _ ?_
      intro i hi
      have hfi_le : (f i).val ≤ m - 1 - k.val := (mem_filter.mp hi).2
      by_contra hlt; push_neg at hlt
      -- i < g t implies f i > m - 1 - k!
      -- Wait: if i ∈ L, say i = g s with s ∈ peakKs, then s < t. Could k ≤ s < t?
      -- NO! Because g s < g t = g k, contradicting hmon (k ≤ s → g k ≤ g s)!
      have hgt_k : m - 1 - k.val < (f i).val := by
        by_cases hiL : i ∈ L
        · rcases mem_image.mp hiL with ⟨s, hspk, rfl⟩
          have hsk : s < k := by
            by_contra hks; push_neg at hks
            have h1 : g k ≤ g s := hmon hks
            rw [← hgt] at h1
            exact not_le_of_gt hlt h1
          rw [hf_on_peak s hspk]
          dsimp [flip]
          change s.val < k.val at hsk; have := k.isLt; omega
        · rcases hf_gt_prev i hiL with ⟨j', hj'L, hj'i, hfj'i⟩
          have hj'lt : j' < g t := lt_trans hj'i hlt
          rcases mem_image.mp hj'L with ⟨s, hspk, rfl⟩
          have hsk : s < k := by
            by_contra hks; push_neg at hks
            have h1 : g k ≤ g s := hmon hks
            rw [← hgt] at h1
            exact not_le_of_gt hj'lt h1
          have h1 : m - 1 - k.val < (f (g s)).val := by
            rw [hf_on_peak s hspk]
            dsimp [flip]
            change s.val < k.val at hsk; have := k.isLt; omega
          exact lt_trans h1 hfj'i
      omega
  exact ⟨π, hπ_123, hπ_dyck⟩

lemma card_perm123 (m : ℕ) : (Perm123 m).card = (Dyck m).card :=
  Finset.card_bij (fun p _ => permToDyck p) (fun p _ => permToDyck_mem_dyck p)
    (fun _ h1 _ h2 h => permToDyck_injOn (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) h)
    (fun g hg => by
      obtain ⟨p, hp, h⟩ := permToDyck_surjOn (Finset.mem_coe.mpr hg)
      exact ⟨p, Finset.mem_coe.mp hp, h⟩)

end Reused

lemma testbit_free {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (h : Nat.testBit 443 (3 * a + b) = false) : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  interval_cases a <;> interval_cases b <;> first | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩) | (exact absurd h (by decide))

lemma card_avoids (n : ℕ) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => avoids321 p).card = catalan n := by
  rw [← card_dyck, ← card_perm123]
  refine Finset.card_bij (fun p _ => Fin.revPerm.trans p) ?_ ?_ ?_
  · intro p hp
    have hp' := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, fun i j k hij hjk h => hp' ?_⟩
    exact ⟨Fin.rev k, Fin.rev j, Fin.rev i, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij,
      h.1, h.2⟩
  · intro p _ q _ h
    ext x
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (Fin.rev x)) h
    simpa using congrArg Fin.val this
  · intro q hq
    have hq' := (mem_filter.mp hq).2
    refine ⟨Fin.revPerm.trans q, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rintro ⟨i, j, k, hij, hjk, h1, h2⟩
      exact hq' (Fin.rev k) (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hjk)
        (Fin.rev_lt_rev.mpr hij) ⟨h1, h2⟩
    · ext x; simp

lemma strictMono_eq {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) (x : Fin n) : f x = x := by
  have hs : Function.Surjective f := Finite.surjective_of_injective hf.injective
  exact congrArg (fun e : Fin n ≃o Fin n => e x)
    (Subsingleton.elim (hf.orderIsoOfSurjective f hs) (OrderIso.refl _))

def rot (n k : ℕ) (h : 0 < n) : Equiv.Perm (Fin n) :=
  haveI : NeZero n := ⟨h.ne'⟩
  Equiv.addRight (Fin.ofNat n k)

lemma rot_val {n k : ℕ} (h : 0 < n) (hk : k ≤ n) (x : Fin n) :
    (rot n k h x).val = if x.val + k < n then x.val + k else x.val + k - n := by
  have : NeZero n := ⟨h.ne'⟩
  have hx := x.isLt
  have e : (rot n k h x).val = (x.val + k) % n := by
    simp [rot, Fin.val_add]
  rw [e]
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

lemma occurs_spec {n : ℕ} {p : Equiv.Perm (Fin n)} (h : occurs443 p) :
    ∃ i j, i < j ∧ p i < p j ∧ ∀ z, z ≠ i → z ≠ j →
      (z < i ∧ p j < p z) ∨ (j < z ∧ p z < p i) := by
  obtain ⟨i, j, hij, hp, hz⟩ := h
  refine ⟨i, j, hij, hp, fun z h1 h2 => ?_⟩
  have h3 : p z ≠ p i := fun e => h1 (p.injective e)
  have h4 : p z ≠ p j := fun e => h2 (p.injective e)
  have hc : ∀ {m : ℕ} (a b w : Fin m), cell a b w ≤ 2 := by
    intro m a b w; unfold cell; split_ifs <;> omega
  rcases testbit_free (hc _ _ _) (hc _ _ _) (hz z h1 h2) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    unfold cell at e1 e2
    split_ifs at e1 e2 with a b c d
    all_goals first | omega | exact ⟨by assumption, lt_of_le_of_ne (not_lt.mp (by assumption)) (Ne.symm h4)⟩
  · right
    unfold cell at e1 e2
    split_ifs at e1 e2 with a b c d
    all_goals first | omega | exact ⟨lt_of_le_of_ne (not_lt.mp (by assumption)) (Ne.symm h2), by assumption⟩

lemma bad_left {n : ℕ} (hn : 2 ≤ n) {p : Equiv.Perm (Fin n)} (ha : avoids321 p)
    {i j : Fin n} (hij : i < j) (hpij : p i < p j)
    (hA : ∀ z, z ≠ i → z ≠ j → z < i ∧ p j < p z) : p = rot n 2 (by omega) := by
  have hij' : i.val < j.val := hij
  have hjl := j.isLt
  have hj : j.val = n - 1 := by
    by_contra h
    have := hA ⟨n - 1, by omega⟩ (fun e => by
      have := congrArg Fin.val e; simp at this; omega) (fun e => h (by rw [← e]))
    have h2 : n - 1 < i.val := this.1
    omega
  have hi : i.val = n - 2 := by
    by_contra h
    have := hA ⟨n - 2, by omega⟩ (fun e => h (by rw [← e])) (fun e => by
      have := congrArg Fin.val e; simp at this; omega)
    have h2 : n - 2 < i.val := this.1
    omega
  have hlt : (p i).val < (p j).val := hpij
  have hpi : (p i).val = 0 := by
    by_contra h
    have e1 : p (p.symm ⟨0, by omega⟩) = ⟨0, by omega⟩ := by simp
    have hne : p.symm ⟨0, by omega⟩ ≠ j := fun e => by
      rw [e] at e1; rw [e1] at hlt; simp at hlt
    have hne' : p.symm ⟨0, by omega⟩ ≠ i := fun e => by
      rw [e] at e1; exact h (by rw [e1])
    have := (hA _ hne' hne).2
    rw [e1] at this
    have : (p j).val < 0 := this
    omega
  have hpj : (p j).val = 1 := by
    by_contra h
    have e1 : p (p.symm ⟨1, by omega⟩) = ⟨1, by omega⟩ := by simp
    have hne : p.symm ⟨1, by omega⟩ ≠ j := fun e => by
      rw [e] at e1; exact h (by rw [e1])
    have hne' : p.symm ⟨1, by omega⟩ ≠ i := fun e => by
      rw [e] at e1; rw [e1] at hpi; simp at hpi
    have := (hA _ hne' hne).2
    rw [e1] at this
    have : (p j).val < 1 := this
    omega
  let f : Fin n → Fin n := fun x =>
    if h : 2 ≤ (p x).val then ⟨(p x).val - 2, by have := (p x).isLt; omega⟩
    else ⟨(p x).val + n - 2, by omega⟩
  have fv : ∀ x, (f x).val = if 2 ≤ (p x).val then (p x).val - 2
      else (p x).val + n - 2 := by
    intro x; dsimp only [f]; split_ifs <;> rfl
  have hf : StrictMono f := by
    intro x y hxy
    change (f x).val < (f y).val
    rw [fv, fv]
    have hxy' : x.val < y.val := hxy
    have hx : x = i ∨ x = j ∨ (x < i ∧ p j < p x) := by
      by_cases h1 : x = i
      · exact Or.inl h1
      by_cases h2 : x = j
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hA x h1 h2))
    have hy : y = i ∨ y = j ∨ (y < i ∧ p j < p y) := by
      by_cases h1 : y = i
      · exact Or.inl h1
      by_cases h2 : y = j
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hA y h1 h2))
    have lx := (p x).isLt
    rcases hx with rfl | rfl | ⟨x1, x2⟩
    · rcases hy with rfl | rfl | ⟨y1, y2⟩
      · omega
      · rw [hpi, hpj]; split_ifs <;> omega
      · have : y.val < x.val := y1
        omega
    · have := y.isLt; omega
    · have x2' : (p j).val < (p x).val := x2
      rcases hy with rfl | rfl | ⟨y1, y2⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
      · have y2' : (p j).val < (p y).val := y2
        have hm : (p x).val < (p y).val := by
          by_contra hc
          have hne : p x ≠ p y := fun e => hxy.ne (p.injective e)
          have : p y < p x := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
          exact ha ⟨x, y, i, hxy, y1, hpij.trans y2, this⟩
        split_ifs <;> omega
  ext x
  have h1 := congrArg Fin.val (strictMono_eq f hf x)
  rw [fv] at h1
  rw [rot_val _ hn]
  have h2 := (p x).isLt
  have h3 := x.isLt
  split_ifs at h1 ⊢ <;> omega

lemma bad_forward {n : ℕ} (hn : 2 ≤ n) {p : Equiv.Perm (Fin n)} (ha : avoids321 p)
    (ho : occurs443 p) : p = rot n 2 (by omega) ∨ p = rot n (n - 2) (by omega) := by
  obtain ⟨i, j, hij, hpij, hz⟩ := occurs_spec ho
  by_cases hR : ∃ z, j < z ∧ p z < p i
  · right
    obtain ⟨w, hw1, hw2⟩ := hR
    have hs : p.symm = rot n 2 (by omega) := bad_left hn (i := p i) (j := p j)
      (fun ⟨a, b, c, h1, h2, h3, h4⟩ => ha ⟨_, _, _, h3, h4, by simpa using h1, by simpa using h2⟩)
      hpij (by simpa using hij) (fun z h1 h2 => by
        rcases hz (p.symm z) (fun e => h1 (by simp [← e])) (fun e => h2 (by simp [← e]))
          with h | h
        · exact absurd ⟨_, i, w, h.1, hij.trans hw1, hw2, hpij.trans h.2⟩ ha
        · simpa using h.symm)
    ext x
    have h := rot_val (by omega) hn (p x)
    rw [← hs, Equiv.symm_apply_apply] at h
    rw [rot_val _ (by omega)]
    have := (p x).isLt
    have := x.isLt
    split_ifs at h ⊢ <;> omega
  · exact Or.inl (bad_left hn ha hij hpij fun z h1 h2 =>
      (hz z h1 h2).resolve_right fun h => hR ⟨z, h⟩)

lemma rot_avoids {n k : ℕ} (h : 0 < n) (hk : k ≤ n) : avoids321 (rot n k h) := by
  rintro ⟨a, b, c, h1, h2, h3, h4⟩
  have h1' : a.val < b.val := h1
  have h2' : b.val < c.val := h2
  have h3' : (rot n k h c).val < (rot n k h b).val := h3
  have h4' : (rot n k h b).val < (rot n k h a).val := h4
  have la := a.isLt
  have lb := b.isLt
  have lc := c.isLt
  rw [rot_val h hk, rot_val h hk] at h3' h4'
  split_ifs at h3' h4' <;> omega

lemma rot_occurs1 {n : ℕ} (hn : 2 ≤ n) : occurs443 (rot n 2 (by omega)) := by
  have v := fun x => rot_val (n := n) (k := 2) (by omega) hn x
  refine ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ?_, ?_, ?_⟩
  · change n - 2 < n - 1; omega
  · change (rot n 2 _ _).val < (rot n 2 _ _).val
    rw [v, v]; dsimp only; split_ifs <;> omega
  · intro z h1 h2
    have h1' : z.val ≠ n - 2 := fun e => h1 (Fin.ext e)
    have h2' : z.val ≠ n - 1 := fun e => h2 (Fin.ext e)
    have lz := z.isLt
    have c1 : cell (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ z = 0 := by
      unfold cell; rw [if_pos]; change z.val < n - 2; omega
    have c2 : cell (rot n 2 (by omega) ⟨n - 2, by omega⟩) (rot n 2 (by omega) ⟨n - 1, by omega⟩)
        (rot n 2 (by omega) z) = 2 := by
      unfold cell; rw [if_neg, if_neg]
      · change ¬ (rot n 2 _ _).val < (rot n 2 _ _).val
        rw [v, v]; dsimp only; split_ifs <;> omega
      · change ¬ (rot n 2 _ _).val < (rot n 2 _ _).val
        rw [v, v]; dsimp only; split_ifs <;> omega
    rw [c1, c2]; decide

lemma rot_occurs2 {n : ℕ} (hn : 2 ≤ n) : occurs443 (rot n (n - 2) (by omega)) := by
  have v := fun x => rot_val (n := n) (k := n - 2) (by omega) (by omega) x
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
  · change 0 < 1; omega
  · change (rot n (n - 2) _ _).val < (rot n (n - 2) _ _).val
    rw [v, v]; dsimp only; split_ifs <;> omega
  · intro z h1 h2
    have h1' : z.val ≠ 0 := fun e => h1 (Fin.ext e)
    have h2' : z.val ≠ 1 := fun e => h2 (Fin.ext e)
    have lz := z.isLt
    have c1 : cell (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ z = 2 := by
      unfold cell; rw [if_neg, if_neg]
      · change ¬ z.val < 1; omega
      · change ¬ z.val < 0; omega
    have c2 : cell (rot n (n - 2) (by omega) ⟨0, by omega⟩)
        (rot n (n - 2) (by omega) ⟨1, by omega⟩) (rot n (n - 2) (by omega) z) = 0 := by
      unfold cell; rw [if_pos]
      change (rot n (n - 2) _ _).val < (rot n (n - 2) _ _).val
      rw [v, v]; dsimp only; split_ifs <;> omega
    rw [c1, c2]; decide

lemma bad_set {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => avoids321 p ∧ occurs443 p)
      = {rot n 2 (by omega), rot n (n - 2) (by omega)} := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact bad_forward hn h1 h2
  · rintro (rfl | rfl)
    · exact ⟨rot_avoids _ hn, rot_occurs1 hn⟩
    · exact ⟨rot_avoids _ (by omega), rot_occurs2 hn⟩

lemma a_add (n : ℕ) : a n +
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => avoids321 p ∧ occurs443 p).card
      = catalan n := by
  have e : a n = (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
      avoids321 p ∧ ¬ occurs443 p).card := by
    unfold a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e, ← card_avoids, add_comm, ← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not _

lemma a_small {n : ℕ} (hn : n < 2) : a n = catalan n := by
  rw [← a_add n, Finset.filter_false_of_mem, Finset.card_empty, add_zero]
  rintro p _ ⟨_, i, j, hij, _⟩
  have := i.isLt
  have := j.isLt
  have : i.val < j.val := hij
  omega

lemma a_one {n : ℕ} (hn : n = 2 ∨ n = 4) : a n + 1 = catalan n := by
  rw [← a_add n, bad_set (by omega)]
  congr 1
  rcases hn with rfl | rfl
  · have : rot 2 2 (by omega) = rot 2 (2 - 2) (by omega) := by decide
    rw [this]; simp
  · have : rot 4 2 (by omega) = rot 4 (4 - 2) (by omega) := rfl
    rw [this]; simp

lemma a_two {n : ℕ} (hn : 2 ≤ n) (h2 : n ≠ 2) (h4 : n ≠ 4) : a n + 2 = catalan n := by
  rw [← a_add n, bad_set hn, Finset.card_pair]
  intro e
  have h : (rot n 2 (by omega) ⟨0, by omega⟩).val
      = (rot n (n - 2) (by omega) ⟨0, by omega⟩).val := by rw [e]
  rw [rot_val _ (by omega), rot_val _ (by omega)] at h
  dsimp only at h
  split_ifs at h <;> omega

end OMA.S_oeis_a289654.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289654.main := by
  have c4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]; decide
  have h0 := OMA.S_oeis_a289654.Proof.a_small (n := 0) (by omega)
  have h1 := OMA.S_oeis_a289654.Proof.a_small (n := 1) (by omega)
  have h2 := OMA.S_oeis_a289654.Proof.a_one (n := 2) (by omega)
  have h3 := OMA.S_oeis_a289654.Proof.a_two (n := 3) (by omega) (by omega) (by omega)
  have h4 := OMA.S_oeis_a289654.Proof.a_one (n := 4) (by omega)
  rw [catalan_zero] at h0
  rw [catalan_one] at h1
  rw [catalan_two] at h2
  rw [catalan_three] at h3
  rw [c4] at h4
  refine ⟨h0, h1, by omega, by omega, by omega, fun n hn => ?_⟩
  have := OMA.S_oeis_a289654.Proof.a_two (n := n) (by omega) (by omega) (by omega)
  omega
