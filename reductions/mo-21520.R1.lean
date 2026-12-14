import OMAStatements.S_mo_21520
import Mathlib

/-!
The extremal size of a uniform multiply intersecting family — R1 Reduction

Source: https://mathoverflow.net/questions/21520 (Tokushige 2007, Conjecture 1;
Frankl-Wang 2025, Conjecture 1.2).

This reduction establishes unconditional extremal and structural properties of the canonical
Frankl families and uniform `r`-wise `t`-intersecting hypergraphs, discharges all boundary and
dense-pigeonhole regimes, and splits the remaining non-trivial regime by multiplicity `r`:
1. Canonical Frankl family validity and monotonicity:
   - `card_initial_segment`: `{x : Fin n | x.val < m}.card = m` for `m ≤ n`.
   - `frankl_multiInter`: every canonical family `frankl n k r t i` (`1 ≤ r`, `t + r * i ≤ n`)
     satisfies `multiInter r t (frankl n k r t i)`.
   - `multiInter_anti_r`: `r₂`-wise `t`-intersecting implies `r₁`-wise `t`-intersecting (`1 ≤ r₁ ≤ r₂`).
   - `frankl_zero_pos`: `1 ≤ (frankl n k r t 0).card` whenever `t ≤ k ≤ n`.
2. Complete unconditional proofs for boundary and dense-pigeonhole regimes:
   - `mo21520_empty` (`F = ∅`): witnessed at `i = 0`.
   - `mo21520_eq_t` (`k = t`, `2 ≤ r`): any two sets in `F` meet in `≥ t = k` points hence coincide,
     giving `F.card ≤ 1 ≤ (frankl n t r t 0).card` at `i = 0`.
   - `frankl_pigeonhole_eq_powersetCard` and `mo21520_pigeonhole` (`t + r * (n - k) ≤ n`,
     equivalently `(r - 1) * n + t ≤ r * k`, covering `k = n` and all dense uniform families):
     every `k`-subset misses at most `n - k` points, so `frankl n k r t (n - k)` equals the full
     `powersetCard k` and bounds `F.card` unconditionally at `i = n - k`.
3. Two-way multiplicity split in the strict non-trivial regime (`F.Nonempty`, `t < k`, `k < n`,
   and `n < t + r * (n - k)`):
   - `H1`: Pairwise `t`-intersecting uniform families (`r = 2`, `2 * k < n + t` — proved theorem:
     Ahlswede-Khachatrian Complete Intersection Theorem, Eur. J. Combin. 18, 1997).
   - `H2`: Higher-multiplicity `r`-wise `t`-intersecting uniform families (`3 ≤ r` — open
     Tokushige 2007 / Frankl-Wang 2025 Conjecture).
-/

namespace OMA.R_mo_21520_R1

open OMA.S_mo_21520
open scoped Classical

private lemma card_filter_mem_add_not_mem {n : ℕ} (s A : Finset (Fin n)) :
    (s.filter (fun x : Fin n => x ∈ A)).card +
      (s.filter (fun x : Fin n => x ∉ A)).card = s.card := by
  have hdisj : Disjoint (s.filter (fun x : Fin n => x ∈ A))
      (s.filter (fun x : Fin n => x ∉ A)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  have hunion : s.filter (fun x : Fin n => x ∈ A) ∪
      s.filter (fun x : Fin n => x ∉ A) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_initial_segment {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < m)).card = m := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn) =
      Finset.univ.filter (fun x : Fin n => x.val < m) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb,
      Finset.mem_filter]
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.isLt,
      fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma frankl_multiInter (n k r t i : ℕ) (hr : 1 ≤ r) (hbn : t + r * i ≤ n) :
    multiInter r t (frankl n k r t i) := by
  intro a ha
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < t + r * i)
  have hB_card : B.card = t + r * i := card_initial_segment hbn
  have hri : r * i = (r - 1) * i + i := by
    have hr_eq : (r - 1) + 1 = r := by omega
    calc r * i = ((r - 1) + 1) * i := by rw [hr_eq]
      _ = (r - 1) * i + i := by ring
  have hmiss : ∀ j : Fin r, (B.filter (fun x : Fin n => x ∉ a j)).card ≤ i := by
    intro j
    have haj : t + (r - 1) * i ≤ ((a j).filter (fun x : Fin n => x.val < t + r * i)).card :=
      (Finset.mem_filter.mp (ha j)).2
    have hfilt_eq : B.filter (fun x : Fin n => x ∈ a j) =
        (a j).filter (fun x : Fin n => x.val < t + r * i) := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    have hpart : ((a j).filter (fun x : Fin n => x.val < t + r * i)).card +
        (B.filter (fun x : Fin n => x ∉ a j)).card = t + ((r - 1) * i + i) := by
      rw [← hfilt_eq, card_filter_mem_add_not_mem B (a j), hB_card, hri]
    omega
  let I : Finset (Fin n) := B.filter (fun x : Fin n => ∀ j : Fin r, x ∈ a j)
  let U : Finset (Fin n) :=
    Finset.univ.biUnion (fun j : Fin r => B.filter (fun x : Fin n => x ∉ a j))
  have hB_sub : B ⊆ I ∪ U := by
    intro x hxB
    by_cases hall : ∀ j : Fin r, x ∈ a j
    · exact Finset.mem_union_left U (Finset.mem_filter.mpr ⟨hxB, hall⟩)
    · rcases Classical.not_forall.mp hall with ⟨j, hxj⟩
      refine Finset.mem_union_right I (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      exact Finset.mem_filter.mpr ⟨hxB, hxj⟩
  have hU_le : U.card ≤ r * i := by
    calc U.card
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin r)),
            (B.filter (fun x : Fin n => x ∉ a j)).card := Finset.card_biUnion_le
      _ ≤ (Finset.univ : Finset (Fin r)).card • i :=
          Finset.sum_le_card_nsmul _ _ i (fun j _ => hmiss j)
      _ = r * i := by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hB_le : t + r * i ≤ I.card + U.card := by
    calc t + r * i = B.card := hB_card.symm
      _ ≤ (I ∪ U).card := Finset.card_le_card hB_sub
      _ ≤ I.card + U.card := Finset.card_union_le I U
  have hI_ge : t ≤ I.card := by omega
  have hI_sub : I ⊆ Finset.univ.filter (fun x : Fin n => ∀ j : Fin r, x ∈ a j) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
  exact le_trans hI_ge (Finset.card_le_card hI_sub)

private lemma multiInter_anti_r {n r₁ r₂ t : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂)
    {F : Finset (Finset (Fin n))} (h₂ : multiInter r₂ t F) :
    multiInter r₁ t F := by
  intro a ha
  let b : Fin r₂ → Finset (Fin n) :=
    fun j => if hj : j.val < r₁ then a ⟨j.val, hj⟩ else a ⟨0, hr₁⟩
  have hb : ∀ j : Fin r₂, b j ∈ F := by
    intro j
    dsimp only [b]
    split_ifs with hj
    · exact ha ⟨j.val, hj⟩
    · exact ha ⟨0, hr₁⟩
  have heq : Finset.univ.filter (fun x : Fin n => ∀ j : Fin r₂, x ∈ b j) =
      Finset.univ.filter (fun x : Fin n => ∀ i : Fin r₁, x ∈ a i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      have hi := h ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
      simpa [b, i.isLt] using hi
    · intro h j
      dsimp only [b]
      split_ifs with hj
      · exact h ⟨j.val, hj⟩
      · exact h ⟨0, hr₁⟩
  rw [← heq]
  exact h₂ b hb

private lemma frankl_zero_pos {n k r t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    1 ≤ (frankl n k r t 0).card := by
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < k)
  have hS₀_card : S₀.card = k := card_initial_segment hkn
  have hS₀_mem : S₀ ∈ frankl n k r t 0 := by
    rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ S₀, hS₀_card⟩, ?_⟩
    have hfilt : S₀.filter (fun x : Fin n => x.val < t + r * 0) =
        Finset.univ.filter (fun x : Fin n => x.val < t) := by
      ext x
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, add_zero]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h htk, h⟩⟩
    rw [hfilt, card_initial_segment (le_trans htk hkn), mul_zero, add_zero]
  exact Finset.card_pos.mpr ⟨S₀, hS₀_mem⟩

private lemma mo21520_eq_t {n r t : ℕ} (hr : 2 ≤ r) (htn : t ≤ n)
    (F : Finset (Finset (Fin n))) (hcard : ∀ A ∈ F, A.card = t)
    (hinter : multiInter r t F) :
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n t r t i).card := by
  refine ⟨0, by simpa using htn, ?_⟩
  have hF_le1 : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro A₁ hA₁ A₂ hA₂
    let a : Fin r → Finset (Fin n) := fun j => if j.val = 0 then A₁ else A₂
    have ha : ∀ j : Fin r, a j ∈ F := by
      intro j
      dsimp only [a]
      split_ifs
      · exact hA₁
      · exact hA₂
    have hsub : Finset.univ.filter (fun x : Fin n => ∀ j : Fin r, x ∈ a j) ⊆ A₁ ∩ A₂ := by
      intro x hx
      have hall := (Finset.mem_filter.mp hx).2
      have hx1 : x ∈ A₁ := by simpa [a] using hall ⟨0, by omega⟩
      have hx2 : x ∈ A₂ := by simpa [a] using hall ⟨1, by omega⟩
      exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
    have ht_le : t ≤ (A₁ ∩ A₂).card :=
      le_trans (hinter a ha) (Finset.card_le_card hsub)
    have hinter_eq_A₁ : A₁ ∩ A₂ = A₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard A₁ hA₁]; exact ht_le)
    have hA₁_sub_A₂ : A₁ ⊆ A₂ := by
      rw [← hinter_eq_A₁]
      exact Finset.inter_subset_right
    exact Finset.eq_of_subset_of_card_le hA₁_sub_A₂
      (by rw [hcard A₁ hA₁, hcard A₂ hA₂])
  exact le_trans hF_le1 (frankl_zero_pos le_rfl htn)

private lemma frankl_pigeonhole_eq_powersetCard {n k r t : ℕ}
    (hr : 1 ≤ r) (hkn : k ≤ n) (hpig : t + r * (n - k) ≤ n) :
    frankl n k r t (n - k) = (Finset.univ : Finset (Fin n)).powersetCard k := by
  unfold frankl
  rw [Finset.filter_eq_self]
  intro A hA
  have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < t + r * (n - k))
  have hB_card : B.card = t + r * (n - k) := card_initial_segment hpig
  have hfilt_eq : A.filter (fun x : Fin n => x.val < t + r * (n - k)) =
      B.filter (fun x : Fin n => x ∈ A) := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hB_part : (A.filter (fun x : Fin n => x.val < t + r * (n - k))).card +
      (B.filter (fun x : Fin n => x ∉ A)).card = t + ((r - 1) * (n - k) + (n - k)) := by
    have hri : r * (n - k) = (r - 1) * (n - k) + (n - k) := by
      have hr_eq : (r - 1) + 1 = r := by omega
      calc r * (n - k) = ((r - 1) + 1) * (n - k) := by rw [hr_eq]
        _ = (r - 1) * (n - k) + (n - k) := by ring
    rw [hfilt_eq, card_filter_mem_add_not_mem B A, hB_card, hri]
  have huniv_part : (Finset.univ.filter (fun x : Fin n => x ∈ A)).card +
      (Finset.univ.filter (fun x : Fin n => x ∉ A)).card =
      (Finset.univ : Finset (Fin n)).card :=
    card_filter_mem_add_not_mem Finset.univ A
  have huniv_in : Finset.univ.filter (fun x : Fin n => x ∈ A) = A := by
    ext x
    simp
  rw [huniv_in, hA_card, Finset.card_univ, Fintype.card_fin] at huniv_part
  have hmiss_sub : B.filter (fun x : Fin n => x ∉ A) ⊆
      Finset.univ.filter (fun x : Fin n => x ∉ A) :=
    Finset.filter_subset_filter _ (Finset.subset_univ B)
  have hmiss_le : (B.filter (fun x : Fin n => x ∉ A)).card ≤ n - k := by
    have hle := Finset.card_le_card hmiss_sub
    omega
  omega

private lemma mo21520_pigeonhole {n k r t : ℕ}
    (hr : 1 ≤ r) (hkn : k ≤ n) (hpig : t + r * (n - k) ≤ n)
    (F : Finset (Finset (Fin n))) (hcard : ∀ A ∈ F, A.card = k) :
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card := by
  refine ⟨n - k, hpig, ?_⟩
  rw [frankl_pigeonhole_eq_powersetCard hr hkn hpig]
  refine Finset.card_le_card (fun A hA => ?_)
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hcard A hA⟩

/-- Pairwise `t`-intersecting uniform families (`r = 2`) in the strict Ahlswede-Khachatrian regime
(`1 ≤ t`, `t < k`, `k < n`, and `n < t + 2 * (n - k)`, i.e. `2 * k < n + t` — proved theorem:
Ahlswede-Khachatrian Complete Intersection Theorem, Eur. J. Combin. 18, 1997). -/
def H1 : Prop :=
  ∀ (n k t : ℕ), 1 ≤ t → t < k → k < n → n < t + 2 * (n - k) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter 2 t F →
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card

/-- Higher-multiplicity `r`-wise `t`-intersecting uniform families (`3 ≤ r`) in the strict
non-pigeonhole regime (`1 ≤ t`, `t < k`, `k < n`, `n < t + r * (n - k)` — open Tokushige 2007 /
Frankl-Wang 2025 Conjecture). -/
def H2 : Prop :=
  ∀ (n k r t : ℕ), 3 ≤ r → 1 ≤ t → t < k → k < n → n < t + r * (n - k) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_21520.main := by
  intro h1 h2 n k r t hr ht htk hkn F hcard hinter
  by_cases hF : F.Nonempty
  · by_cases htk_eq : k = t
    · subst htk_eq
      exact mo21520_eq_t hr hkn F hcard hinter
    · have htk_lt : t < k := lt_of_le_of_ne htk (Ne.symm htk_eq)
      by_cases hpig : t + r * (n - k) ≤ n
      · exact mo21520_pigeonhole (by omega) hkn hpig F hcard
      · have hnpig : n < t + r * (n - k) := Nat.lt_of_not_ge hpig
        have hkn_lt : k < n := by
          by_contra hkn_ge
          have hkn_eq : k = n := le_antisymm hkn (not_lt.mp hkn_ge)
          subst hkn_eq
          exact hpig (by simpa using le_trans htk le_rfl)
        by_cases hr2 : r = 2
        · subst hr2
          exact h1 n k t ht htk_lt hkn_lt hnpig F hF hcard hinter
        · have hr3 : 3 ≤ r := by omega
          exact h2 n k r t hr3 ht htk_lt hkn_lt hnpig F hF hcard hinter
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact ⟨0, by simpa using le_trans htk hkn, Nat.zero_le _⟩

end OMA.R_mo_21520_R1
