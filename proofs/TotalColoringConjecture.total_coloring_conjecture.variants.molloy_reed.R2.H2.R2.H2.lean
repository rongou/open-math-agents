import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.H2.R2.H2`

Given a `d`-regular graph `G` with proper edge colouring `e : G.edgeSet → Fin (d + 1)`, a partial
proper vertex colouring `f` on `Uᶜ` with at most `B` rejected incident edges per vertex, and
palette slack `d ≤ k * (|A_U(x)| - |N(x) ∩ U|)` for every `x ∈ U`, we complete the colouring
completely (`W = ∅`, `s = 1`) with at most `B + 32 * k + 1` rejected incident edges at every
vertex for all `d ≥ 5000000 * k ^ 4`:

1. **Balanced sparse partition (`M = 32 * k` layers)**: Using a self-contained symmetric Lovász
   Local Lemma over `ℚ` (via Shearer's lemma) and an exact rational exponential-moment Chernoff
   bound `E[2^X] = ((M + 1) / M)^n`, we partition `U` into `M = 32 * k` layers `U_0, ..., U_{M-1}`
   such that every vertex `z ∈ V` has at most `r = d / (8 * k)` neighbours in each layer `U_j`.
2. **Layer-by-layer completion via Clique-Aware LLL**: For each layer `U_j`, every `x ∈ U_j`
   retains at least `|A_U(x)| - |N(x) ∩ U| ≥ d / k ≥ 8 * r` available colours avoiding all
   previously coloured neighbours. Applying the clique-aware Lovász Local Lemma (weights
   `μ₁ = 1 / (2 * r)` and `μ₂ = 1 / (16 * r^2)`), we properly colour `U_j` while adding at most
   `1` new incoming rejected edge at every vertex `z ∈ V`.
3. After all `M` layers are coloured, `W = ∅` and every vertex `u` has at most `B` old rejections,
   at most `M` incoming rejections from `U`, and at most `1` self-rejection, totalling
   `≤ B + 32 * k + 1`.
-/

namespace TotalColoringR2H2R2H2Proof

open Finset SimpleGraph
open scoped Classical

section CliqueAwareLLL

variable {α : Type*} [Fintype α] [DecidableEq α]

private def N (adj : α → α → Prop) [DecidableRel adj] (v : α) : Finset α :=
  Finset.univ.filter (adj v)

private def Nplus (adj : α → α → Prop) [DecidableRel adj] (v : α) : Finset α :=
  insert v (N adj v)

private def indepSets (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter (fun J => ∀ x ∈ J, ∀ y ∈ J, ¬ adj x y)

private def Ipoly (adj : α → α → Prop) [DecidableRel adj] (p : α → ℚ) (S : Finset α) : ℚ :=
  ∑ J ∈ indepSets adj S, (-1 : ℚ) ^ J.card * ∏ j ∈ J, p j

private def Wpoly (adj : α → α → Prop) [DecidableRel adj] (μ : α → ℚ) (S : Finset α) : ℚ :=
  ∑ J ∈ indepSets adj S, ∏ j ∈ J, μ j

private lemma mem_indepSets {adj : α → α → Prop} [DecidableRel adj] {S J : Finset α} :
    J ∈ indepSets adj S ↔ J ⊆ S ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ adj x y := by
  simp [indepSets]

private lemma empty_mem_indepSets (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) :
    ∅ ∈ indepSets adj S := by
  simp [indepSets]

private lemma indepSets_empty (adj : α → α → Prop) [DecidableRel adj] :
    indepSets adj ∅ = {∅} := by
  ext J
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
    Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩

private lemma Ipoly_empty (adj : α → α → Prop) [DecidableRel adj] (p : α → ℚ) :
    Ipoly adj p ∅ = 1 := by
  simp [Ipoly, indepSets_empty]

private lemma Wpoly_empty (adj : α → α → Prop) [DecidableRel adj] (μ : α → ℚ) :
    Wpoly adj μ ∅ = 1 := by
  simp [Wpoly, indepSets_empty]

private lemma Wpoly_mono {adj : α → α → Prop} [DecidableRel adj] {μ : α → ℚ}
    (hμ : ∀ v, 0 ≤ μ v) {A B : Finset α} (hAB : A ⊆ B) :
    Wpoly adj μ A ≤ Wpoly adj μ B := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro J hJ
    rw [mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans hAB, hJ.2⟩
  · intro J _ _
    exact Finset.prod_nonneg (fun j _ => hμ j)

private lemma one_le_Wpoly {adj : α → α → Prop} [DecidableRel adj] {μ : α → ℚ}
    (hμ : ∀ v, 0 ≤ μ v) (A : Finset α) :
    1 ≤ Wpoly adj μ A := by
  simpa [Wpoly_empty] using Wpoly_mono (adj := adj) hμ (Finset.empty_subset A)

private lemma indepSets_insert_split {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {v : α} {S : Finset α} (hv : v ∉ S) :
    indepSets adj (insert v S) =
      indepSets adj S ∪ (indepSets adj (S \ N adj v)).image (insert v) ∧
    Disjoint (indepSets adj S) ((indepSets adj (S \ N adj v)).image (insert v)) := by
  constructor
  · ext J
    simp only [mem_indepSets, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hJsub, hJind⟩
      by_cases hvJ : v ∈ J
      · right
        refine ⟨J.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvJ⟩
        · intro x hx
          rw [Finset.mem_sdiff, N, Finset.mem_filter]
          have hxJ := Finset.mem_of_mem_erase hx
          have hxv := Finset.ne_of_mem_erase hx
          refine ⟨(Finset.mem_insert.mp (hJsub hxJ)).resolve_left hxv, ?_⟩
          intro hnv
          exact hJind v hvJ x hxJ hnv.2
        · intro x hx y hy
          exact hJind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      · left
        refine ⟨?_, hJind⟩
        intro x hx
        exact (Finset.mem_insert.mp (hJsub hx)).resolve_left (fun h => hvJ (h ▸ hx))
    · rintro (⟨hJsub, hJind⟩ | ⟨K, ⟨hKsub, hKind⟩, rfl⟩)
      · exact ⟨hJsub.trans (Finset.subset_insert v S), hJind⟩
      · refine ⟨Finset.insert_subset_insert v (hKsub.trans Finset.sdiff_subset), ?_⟩
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxK <;>
        rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact hirr _
        · intro hadj
          exact (Finset.mem_sdiff.mp (hKsub hyK)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        · intro hadj
          exact (Finset.mem_sdiff.mp (hKsub hxK)).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm _ _ hadj⟩)
        · exact hKind x hxK y hyK
  · rw [Finset.disjoint_left]
    intro J hJ1 hJ2
    rw [Finset.mem_image] at hJ2
    obtain ⟨K, _, rfl⟩ := hJ2
    exact hv ((mem_indepSets.mp hJ1).1 (Finset.mem_insert_self v K))

private lemma Ipoly_insert {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (p : α → ℚ) {v : α} {S : Finset α} (hv : v ∉ S) :
    Ipoly adj p (insert v S) = Ipoly adj p S - p v * Ipoly adj p (S \ N adj v) := by
  obtain ⟨hsplit, hdisj⟩ := indepSets_insert_split hsymm hirr hv
  unfold Ipoly
  rw [hsplit, Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert v) (indepSets adj (S \ N adj v) : Set (Finset α)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hv1 : v ∉ K₁ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₁).1 h)).1
    have hv2 : v ∉ K₂ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₂).1 h)).1
    have := congrArg (fun T => T.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
  rw [Finset.sum_image hinj]
  have hsum :
      ∑ K ∈ indepSets adj (S \ N adj v), (-1 : ℚ) ^ (insert v K).card * ∏ j ∈ insert v K, p j =
        -(p v * ∑ K ∈ indepSets adj (S \ N adj v), (-1 : ℚ) ^ K.card * ∏ j ∈ K, p j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hvK : v ∉ K := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK).1 h)).1
    rw [Finset.card_insert_of_notMem hvK, Finset.prod_insert hvK, pow_succ]
    ring
  rw [hsum]
  ring

private lemma Wpoly_insert {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (μ : α → ℚ) {v : α} {S : Finset α} (hv : v ∉ S) :
    Wpoly adj μ (insert v S) = Wpoly adj μ S + μ v * Wpoly adj μ (S \ N adj v) := by
  obtain ⟨hsplit, hdisj⟩ := indepSets_insert_split hsymm hirr hv
  unfold Wpoly
  rw [hsplit, Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert v) (indepSets adj (S \ N adj v) : Set (Finset α)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hv1 : v ∉ K₁ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₁).1 h)).1
    have hv2 : v ∉ K₂ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₂).1 h)).1
    have := congrArg (fun T => T.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun K hK => ?_
  have hvK : v ∉ K := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK).1 h)).1
  rw [Finset.prod_insert hvK]

private lemma sdiff_Nplus_eq_erase_sdiff_N {adj : α → α → Prop} [DecidableRel adj]
    (S : Finset α) (v : α) :
    S \ Nplus adj v = S.erase v \ N adj v := by
  ext x
  simp only [Nplus, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  tauto

private lemma Ipoly_eq_erase {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (p : α → ℚ) {v : α} {S : Finset α} (hv : v ∈ S) :
    Ipoly adj p S = Ipoly adj p (S.erase v) - p v * Ipoly adj p (S \ Nplus adj v) := by
  have h := Ipoly_insert hsymm hirr p (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, ← sdiff_Nplus_eq_erase_sdiff_N] at h
  exact h

private lemma Wpoly_eq_erase {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (μ : α → ℚ) {v : α} {S : Finset α} (hv : v ∈ S) :
    Wpoly adj μ S = Wpoly adj μ (S.erase v) + μ v * Wpoly adj μ (S \ Nplus adj v) := by
  have h := Wpoly_insert hsymm hirr μ (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, ← sdiff_Nplus_eq_erase_sdiff_N] at h
  exact h

/-- Elementary clique-aware positivity theorem for the alternating independence polynomial. -/
private lemma Ipoly_pos_and_bounds {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {p μ : α → ℚ} (hp : ∀ v, 0 ≤ p v) (hμ : ∀ v, 0 ≤ μ v)
    (hcond : ∀ v, p v * (1 + μ v) * Wpoly adj μ (N adj v) ≤ μ v) :
    ∀ S : Finset α,
      0 < Ipoly adj p S ∧
      (∀ v ∈ S, p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S) ∧
      (∀ A ⊆ S, Ipoly adj p (S \ A) ≤ Wpoly adj μ A * Ipoly adj p S) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hSne : S.Nonempty
    · have hstep : ∀ v ∈ S,
          0 < Ipoly adj p S ∧ p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S := by
        intro v hv
        have hScard : (S.erase v).card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hv
        obtain ⟨hI', -, hW'⟩ := ih (S.erase v).card hScard (S.erase v) rfl
        have hsubA : S.erase v ∩ N adj v ⊆ S.erase v := Finset.inter_subset_left
        have hdiff_eq : S.erase v \ (S.erase v ∩ N adj v) = S \ Nplus adj v := by
          rw [sdiff_Nplus_eq_erase_sdiff_N]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have hbound1 : Ipoly adj p (S \ Nplus adj v) ≤ Wpoly adj μ (N adj v) * Ipoly adj p (S.erase v) := by
          have h1 := hW' (S.erase v ∩ N adj v) hsubA
          rw [hdiff_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (Wpoly_mono hμ Finset.inter_subset_right) hI'.le)
        have hIeq : Ipoly adj p S = Ipoly adj p (S.erase v) - p v * Ipoly adj p (S \ Nplus adj v) :=
          Ipoly_eq_erase hsymm hirr p hv
        have h1μ : 0 < 1 + μ v := by linarith [hμ v]
        have hkey : (1 + μ v) * (p v * Ipoly adj p (S \ Nplus adj v)) ≤ μ v * Ipoly adj p (S.erase v) := by
          calc (1 + μ v) * (p v * Ipoly adj p (S \ Nplus adj v))
              = (p v * (1 + μ v)) * Ipoly adj p (S \ Nplus adj v) := by ring
            _ ≤ (p v * (1 + μ v)) * (Wpoly adj μ (N adj v) * Ipoly adj p (S.erase v)) :=
                mul_le_mul_of_nonneg_left hbound1 (mul_nonneg (hp v) h1μ.le)
            _ = (p v * (1 + μ v) * Wpoly adj μ (N adj v)) * Ipoly adj p (S.erase v) := by ring
            _ ≤ μ v * Ipoly adj p (S.erase v) := mul_le_mul_of_nonneg_right (hcond v) hI'.le
        constructor
        · have hpos : 0 < (1 + μ v) * Ipoly adj p S := by nlinarith
          nlinarith
        · nlinarith
      obtain ⟨v₀, hv₀⟩ := hSne
      have hIpos : 0 < Ipoly adj p S := (hstep v₀ hv₀).1
      have hratio : ∀ v ∈ S, p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S :=
        fun v hv => (hstep v hv).2
      refine ⟨hIpos, hratio, ?_⟩
      intro A hAS
      induction hAcard : A.card using Nat.strong_induction_on generalizing A with
      | h m ihA =>
        by_cases hAne : A.Nonempty
        · obtain ⟨v, hvA⟩ := hAne
          have hvS : v ∈ S := hAS hvA
          let A' := A.erase v
          have hA'sub : A' ⊆ S := (Finset.erase_subset v A).trans hAS
          have hA'card : A'.card < m := by
            rw [← hAcard]; exact Finset.card_erase_lt_of_mem hvA
          have hIH_A' : Ipoly adj p (S \ A') ≤ Wpoly adj μ A' * Ipoly adj p S :=
            ihA A'.card hA'card A' hA'sub rfl
          have hvSA' : v ∈ S \ A' := Finset.mem_sdiff.mpr ⟨hvS, Finset.notMem_erase v A⟩
          have herase_eq : (S \ A').erase v = S \ A := by
            ext x
            simp only [A', Finset.mem_erase, Finset.mem_sdiff]
            by_cases hxv : x = v <;> simp [hxv, hvA]
          have hNplus_eq : (S \ A') \ Nplus adj v = (S \ Nplus adj v) \ (A \ Nplus adj v) := by
            ext x
            simp only [A', Finset.mem_sdiff, Finset.mem_erase, Nplus, Finset.mem_insert]
            by_cases hxv : x = v <;> by_cases hxN : x ∈ N adj v <;> simp [hxv, hxN]
          have hI_split : Ipoly adj p (S \ A) =
              Ipoly adj p (S \ A') + p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) := by
            have h := Ipoly_eq_erase hsymm hirr p hvSA'
            rw [herase_eq, hNplus_eq] at h
            linarith
          have hS1_card : (S \ Nplus adj v).card < k := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have : v ∈ S \ Nplus adj v := heq.symm ▸ hvS
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self v _)
          have hA1_sub : A \ Nplus adj v ⊆ S \ Nplus adj v := Finset.sdiff_subset_sdiff hAS subset_rfl
          obtain ⟨-, -, hW_S1⟩ := ih (S \ Nplus adj v).card hS1_card (S \ Nplus adj v) rfl
          have hbound2 : Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) ≤
              Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p (S \ Nplus adj v) :=
            hW_S1 (A \ Nplus adj v) hA1_sub
          have hW_nn : 0 ≤ Wpoly adj μ (A \ Nplus adj v) := (one_le_Wpoly hμ _).trans' zero_le_one
          have hmul2 : p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) ≤
              μ v * Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p S := by
            calc p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v))
                ≤ p v * (Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p (S \ Nplus adj v)) :=
                  mul_le_mul_of_nonneg_left hbound2 (hp v)
              _ = Wpoly adj μ (A \ Nplus adj v) * (p v * Ipoly adj p (S \ Nplus adj v)) := by ring
              _ ≤ Wpoly adj μ (A \ Nplus adj v) * (μ v * Ipoly adj p S) :=
                  mul_le_mul_of_nonneg_left (hratio v hvS) hW_nn
              _ = μ v * Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p S := by ring
          have hW_split : Wpoly adj μ A = Wpoly adj μ A' + μ v * Wpoly adj μ (A \ Nplus adj v) :=
            Wpoly_eq_erase hsymm hirr μ hvA
          rw [hI_split, hW_split]
          linarith
        · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          subst hAempty
          simp [Wpoly_empty]
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      subst hSempty
      refine ⟨by simp [Ipoly_empty], fun _ h => absurd h (Finset.notMem_empty _), fun A hA => ?_⟩
      have hAempty : A = ∅ := Finset.subset_empty.mp hA
      subst hAempty
      simp [Ipoly_empty, Wpoly_empty]

/-- Shearer's lemma on a finite probability space `Ω`. -/
private lemma shearer_lemma {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : α → Finset Ω)
    (hdep : ∀ (i : α) (S : Finset α), Disjoint S (Nplus adj i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
        (Fintype.card Ω : ℚ) ≤
      (((E i).card : ℚ) / (Fintype.card Ω : ℚ)) *
        (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
          (Fintype.card Ω : ℚ)))
    (hIpos : ∀ S : Finset α,
      0 < Ipoly adj (fun i => ((E i).card : ℚ) / (Fintype.card Ω : ℚ)) S) :
    ∃ ω : Ω, ∀ i : α, ω ∉ E i := by
  let p : α → ℚ := fun i => ((E i).card : ℚ) / (Fintype.card Ω : ℚ)
  let Z : Finset α → ℚ := fun S =>
    ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) / (Fintype.card Ω : ℚ)
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast hΩ
  have hZ_empty : Z ∅ = 1 := by
    simp [Z, hΩpos.ne']
  have hmain : ∀ S : Finset α, ∀ A ⊆ S,
      Z A * Ipoly adj p S ≤ Z S * Ipoly adj p A := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      intro A hAS
      by_cases hEq : A = S
      · subst hEq; exact le_rfl
      · have hne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun hSA => hEq (hAS.antisymm hSA))
        obtain ⟨i, hi⟩ := hne
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
        let S' := S.erase i
        have hS'card : S'.card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hiS
        have hAS' : A ⊆ S' := Finset.subset_erase.mpr ⟨hAS, hiA⟩
        have hIH_A : Z A * Ipoly adj p S' ≤ Z S' * Ipoly adj p A :=
          ih S'.card hS'card S' rfl A hAS'
        have hIH_empty : Z ∅ * Ipoly adj p S' ≤ Z S' * Ipoly adj p ∅ :=
          ih S'.card hS'card S' rfl ∅ (Finset.empty_subset S')
        have hZS'_pos : 0 < Z S' := by
          rw [hZ_empty, Ipoly_empty, one_mul, mul_one] at hIH_empty
          exact (hIpos S').trans_le hIH_empty
        have hIH_N : Z (S' \ N adj i) * Ipoly adj p S' ≤ Z S' * Ipoly adj p (S' \ N adj i) :=
          ih S'.card hS'card S' rfl (S' \ N adj i) Finset.sdiff_subset
        have hZ_diff : Z S' - Z S ≤ p i * Z (S' \ N adj i) := by
          let U_S' := Finset.univ.filter (fun ω : Ω => ∀ j ∈ S', ω ∉ E j)
          let U_S := Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)
          let U_bad := Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S', ω ∉ E j)
          have hpart : U_S' = U_S ∪ U_bad := by
            ext ω
            simp only [U_S', U_S, U_bad, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]
            constructor
            · intro h
              by_cases hiω : ω ∈ E i
              · exact Or.inr ⟨hiω, h⟩
              · left
                intro j hj
                by_cases hji : j = i
                · exact hji ▸ hiω
                · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
            · rintro (h | ⟨_, h⟩)
              · exact fun j hj => h j (Finset.mem_of_mem_erase hj)
              · exact h
          have hdisj_U : Disjoint U_S U_bad := by
            rw [Finset.disjoint_left]
            intro ω h1 h2
            exact (Finset.mem_filter.mp h1).2 i hiS (Finset.mem_filter.mp h2).2.1
          have hcard_eq : U_S'.card = U_S.card + U_bad.card := by
            rw [hpart, Finset.card_union_of_disjoint hdisj_U]
          have hsub_bad : U_bad ⊆ Finset.univ.filter
              (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S' \ N adj i, ω ∉ E j) := by
            intro ω hω
            simp only [U_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
            exact ⟨hω.1, fun j hj => hω.2 j (Finset.mem_sdiff.mp hj).1⟩
          have hdisj_N : Disjoint (S' \ N adj i) (Nplus adj i) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            rw [Finset.mem_sdiff] at hj1
            rw [Nplus, Finset.mem_insert] at hj2
            rcases hj2 with rfl | hjN
            · exact Finset.notMem_erase j S hj1.1
            · exact hj1.2 hjN
          have hbad_le : (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ p i * Z (S' \ N adj i) := by
            have h1 : (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤
                ((Finset.univ.filter
                  (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S' \ N adj i, ω ∉ E j)).card : ℚ) /
                  (Fintype.card Ω : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) hΩpos.le
            exact h1.trans (hdep i (S' \ N adj i) hdisj_N)
          have hdiff_eq : Z S' - Z S = (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) := by
            dsimp [Z]
            change (U_S'.card : ℚ) / (Fintype.card Ω : ℚ) -
              (U_S.card : ℚ) / (Fintype.card Ω : ℚ) = _
            rw [hcard_eq]
            push_cast
            ring
          linarith
        have hI_split : Ipoly adj p S = Ipoly adj p S' - p i * Ipoly adj p (S' \ N adj i) := by
          have h := Ipoly_eq_erase hsymm hirr p hiS
          rwa [sdiff_Nplus_eq_erase_sdiff_N] at h
        have hp_nn : 0 ≤ p i := div_nonneg (Nat.cast_nonneg _) hΩpos.le
        have hI'_pos : 0 < Ipoly adj p S' := hIpos S'
        have hstep : Z S' * Ipoly adj p S ≤ Z S * Ipoly adj p S' := by
          have h1 : (Z S' - Z S) * Ipoly adj p S' ≤ p i * (Z (S' \ N adj i) * Ipoly adj p S') := by
            have := mul_le_mul_of_nonneg_right hZ_diff hI'_pos.le
            linarith
          have h2 : p i * (Z (S' \ N adj i) * Ipoly adj p S') ≤
              p i * (Z S' * Ipoly adj p (S' \ N adj i)) :=
            mul_le_mul_of_nonneg_left hIH_N hp_nn
          rw [hI_split]
          linarith
        have hIA_pos : 0 < Ipoly adj p A := hIpos A
        have hIS_pos : 0 < Ipoly adj p S := hIpos S
        have hprod : (Z A * Ipoly adj p S) * (Z S' * Ipoly adj p S') ≤
            (Z S * Ipoly adj p A) * (Z S' * Ipoly adj p S') := by
          have hZA_nn : 0 ≤ Z A := div_nonneg (Nat.cast_nonneg _) hΩpos.le
          have hLHS_nn : 0 ≤ Z A * Ipoly adj p S' := mul_nonneg hZA_nn hI'_pos.le
          have hRHS_nn : 0 ≤ Z S' * Ipoly adj p S := mul_nonneg hZS'_pos.le hIS_pos.le
          calc (Z A * Ipoly adj p S) * (Z S' * Ipoly adj p S')
              = (Z A * Ipoly adj p S') * (Z S' * Ipoly adj p S) := by ring
            _ ≤ (Z S' * Ipoly adj p A) * (Z S * Ipoly adj p S') :=
                mul_le_mul hIH_A hstep hRHS_nn (mul_nonneg hZS'_pos.le hIA_pos.le)
            _ = (Z S * Ipoly adj p A) * (Z S' * Ipoly adj p S') := by ring
        exact le_of_mul_le_mul_right hprod (mul_pos hZS'_pos hI'_pos)
  have huniv := hmain Finset.univ ∅ (Finset.empty_subset _)
  rw [hZ_empty, Ipoly_empty, one_mul, mul_one] at huniv
  have hZpos : 0 < Z Finset.univ := (hIpos Finset.univ).trans_le huniv
  have hcard_pos : 0 < (Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset α), ω ∉ E j)).card := by
    by_contra h
    have h0 : (Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset α), ω ∉ E j)).card = 0 := by omega
    dsimp [Z] at hZpos
    rw [h0] at hZpos
    norm_num at hZpos
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨ω, fun i => (Finset.mem_filter.mp hω).2 i (Finset.mem_univ i)⟩

/-- Clique-cover upper bound for `Wpoly` when `A` is covered by two cliques `C₁, C₂`. -/
private lemma Wpoly_le_of_two_cliques {adj : α → α → Prop} [DecidableRel adj]
    {μ : α → ℚ} (hμ : ∀ v, 0 ≤ μ v) {A C₁ C₂ : Finset α}
    (hcov : A ⊆ C₁ ∪ C₂)
    (hC₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → adj x y)
    (hC₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → adj x y) :
    Wpoly adj μ A ≤ (1 + ∑ x ∈ C₁, μ x) * (1 + ∑ y ∈ C₂, μ y) := by
  let D₁ := C₁
  let D₂ := C₂ \ C₁
  have hdisjD : Disjoint D₁ D₂ := Finset.disjoint_sdiff
  have hDcov : A ⊆ D₁ ∪ D₂ := by
    intro x hx
    have h := hcov hx
    rw [Finset.mem_union] at h ⊢
    by_cases hx1 : x ∈ C₁
    · exact Or.inl hx1
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h.resolve_left hx1, hx1⟩)
  let T₁ : Finset (Finset α) := insert ∅ (D₁.image (fun x => ({x} : Finset α)))
  let T₂ : Finset (Finset α) := insert ∅ (D₂.image (fun y => ({y} : Finset α)))
  have hsumT : ∀ D : Finset α,
      ∑ K ∈ insert (∅ : Finset α) (D.image (fun x => ({x} : Finset α))), ∏ j ∈ K, μ j =
        1 + ∑ x ∈ D, μ x := by
    intro D
    have hnot : (∅ : Finset α) ∉ D.image (fun x => ({x} : Finset α)) := by
      simp
    rw [Finset.sum_insert hnot, Finset.prod_empty]
    congr 1
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    simp
  have hmaps : ∀ J ∈ indepSets adj A, (J ∩ D₁, J ∩ D₂) ∈ T₁ ×ˢ T₂ := by
    intro J hJ
    obtain ⟨hJA, hJind⟩ := mem_indepSets.mp hJ
    rw [Finset.mem_product]
    constructor
    · by_cases hne : (J ∩ D₁).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have huniq : J ∩ D₁ = {x} := by
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy
            by_contra hyx
            exact hJind y (Finset.mem_inter.mp hy).1 x (Finset.mem_inter.mp hx).1
              (hC₁ y (Finset.mem_inter.mp hy).2 x (Finset.mem_inter.mp hx).2 hyx)
          · rintro rfl; exact hx
        rw [huniq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.mem_insert_self _ _
    · by_cases hne : (J ∩ D₂).Nonempty
      · obtain ⟨y, hy⟩ := hne
        have huniq : J ∩ D₂ = {y} := by
          ext z
          simp only [Finset.mem_singleton]
          constructor
          · intro hz
            by_contra hzy
            exact hJind z (Finset.mem_inter.mp hz).1 y (Finset.mem_inter.mp hy).1
              (hC₂ z (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1
                y (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1 hzy)
          · rintro rfl; exact hy
        rw [huniq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.mem_insert_self _ _
  have hsplitJ : ∀ J ∈ indepSets adj A, J = (J ∩ D₁) ∪ (J ∩ D₂) := by
    intro J hJ
    have hJA := (mem_indepSets.mp hJ).1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hDcov (hJA hx)) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hinj : Set.InjOn (fun J : Finset α => (J ∩ D₁, J ∩ D₂)) (indepSets adj A : Set (Finset α)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [hsplitJ J₁ hJ₁, hsplitJ J₂ hJ₂, h1, h2]
  have hprod_eq : ∀ J ∈ indepSets adj A,
      ∏ j ∈ J, μ j = (∏ j ∈ J ∩ D₁, μ j) * (∏ j ∈ J ∩ D₂, μ j) := by
    intro J hJ
    conv_lhs => rw [hsplitJ J hJ]
    exact Finset.prod_union (hdisjD.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hle1 : Wpoly adj μ A ≤ ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) := by
    unfold Wpoly
    calc ∑ J ∈ indepSets adj A, ∏ j ∈ J, μ j
        = ∑ J ∈ indepSets adj A, (∏ j ∈ J ∩ D₁, μ j) * (∏ j ∈ J ∩ D₂, μ j) :=
          Finset.sum_congr rfl hprod_eq
      _ = ∑ p ∈ (indepSets adj A).image (fun J => (J ∩ D₁, J ∩ D₂)),
            (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) :=
          (Finset.sum_image (f := fun p : Finset α × Finset α =>
            (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j)) hinj).symm
      _ ≤ ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hp
            exact hmaps J hJ
          · intro p _ _
            exact mul_nonneg (Finset.prod_nonneg fun j _ => hμ j) (Finset.prod_nonneg fun j _ => hμ j)
  have hprod_sum : ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) =
      (1 + ∑ x ∈ D₁, μ x) * (1 + ∑ y ∈ D₂, μ y) := by
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, hsumT D₁, hsumT D₂]
  have hD₂_le : ∑ y ∈ D₂, μ y ≤ ∑ y ∈ C₂, μ y :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun y _ _ => hμ y)
  have hD₁_nn : 0 ≤ 1 + ∑ x ∈ D₁, μ x := by
    linarith [Finset.sum_nonneg (s := D₁) (fun x _ => hμ x)]
  calc Wpoly adj μ A
      ≤ (1 + ∑ x ∈ D₁, μ x) * (1 + ∑ y ∈ D₂, μ y) := hprod_sum ▸ hle1
    _ ≤ (1 + ∑ x ∈ C₁, μ x) * (1 + ∑ y ∈ C₂, μ y) :=
        mul_le_mul_of_nonneg_left (by linarith) hD₁_nn

/-- Combined Clique-Aware LLL: if `p(v) * (1 + μ(v)) * W(N(v)) ≤ μ(v)` for all `v`, then
some outcome `ω : Ω` avoids all bad events `E i`. -/
private lemma clique_aware_lll {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : α → Finset Ω) (μ : α → ℚ) (hμ : ∀ v, 0 ≤ μ v)
    (hdep : ∀ (i : α) (S : Finset α), Disjoint S (Nplus adj i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
        (Fintype.card Ω : ℚ) ≤
        (((E i).card : ℚ) / (Fintype.card Ω : ℚ)) *
          (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
            (Fintype.card Ω : ℚ)))
    (hcond : ∀ v, (((E v).card : ℚ) / (Fintype.card Ω : ℚ)) * (1 + μ v) *
      Wpoly adj μ (N adj v) ≤ μ v) :
    ∃ ω : Ω, ∀ i : α, ω ∉ E i := by
  have hp : ∀ v, 0 ≤ ((E v).card : ℚ) / (Fintype.card Ω : ℚ) := fun v =>
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hΩ.le)
  exact shearer_lemma hΩ hsymm hirr E hdep
    (fun S => (Ipoly_pos_and_bounds hsymm hirr hp hμ hcond S).1)


private lemma Wpoly_le_prod_one_add {adj : α → α → Prop} [DecidableRel adj]
    {μ : α → ℚ} (hμ : ∀ v, 0 ≤ μ v) (A : Finset α) :
    Wpoly adj μ A ≤ ∏ x ∈ A, (1 + μ x) := by
  rw [Finset.prod_one_add]
  unfold Wpoly
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro J hJ
    exact Finset.mem_powerset.mpr (mem_indepSets.mp hJ).1
  · intro J _ _
    exact Finset.prod_nonneg (fun j _ => hμ j)

private lemma one_add_inv_pow_le {N m : ℕ} (hm : m < N) :
    (1 + 1 / (N : ℚ)) ^ m ≤ (N : ℚ) / ((N : ℚ) - (m : ℚ)) := by
  induction m with
  | zero =>
    have hN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
    simp [hN.ne']
  | succ m ih =>
    have hN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
    have hNm : (0 : ℚ) < (N : ℚ) - (m : ℚ) := by
      have : (m : ℚ) < (N : ℚ) := by exact_mod_cast (show m < N by omega)
      linarith
    have hNm1 : (0 : ℚ) < (N : ℚ) - ((m + 1 : ℕ) : ℚ) := by
      have : ((m + 1 : ℕ) : ℚ) < (N : ℚ) := by exact_mod_cast hm
      linarith
    have hih := ih (Nat.lt_of_succ_lt hm)
    have hstep : (1 + 1 / (N : ℚ)) * ((N : ℚ) / ((N : ℚ) - (m : ℚ))) ≤
        (N : ℚ) / ((N : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
      have hdiff : (N : ℚ) / ((N : ℚ) - ((m + 1 : ℕ) : ℚ)) -
          (1 + 1 / (N : ℚ)) * ((N : ℚ) / ((N : ℚ) - (m : ℚ))) =
          ((m : ℚ) + 1) / (((N : ℚ) - ((m + 1 : ℕ) : ℚ)) * ((N : ℚ) - (m : ℚ))) := by
        push_cast at hNm1 ⊢
        field_simp [hN.ne', hNm.ne', hNm1.ne']
        ring
      have hpos : 0 ≤ ((m : ℚ) + 1) / (((N : ℚ) - ((m + 1 : ℕ) : ℚ)) * ((N : ℚ) - (m : ℚ))) := by
        positivity
      linarith
    calc (1 + 1 / (N : ℚ)) ^ (m + 1)
        = (1 + 1 / (N : ℚ)) * (1 + 1 / (N : ℚ)) ^ m := by rw [pow_succ']
      _ ≤ (1 + 1 / (N : ℚ)) * ((N : ℚ) / ((N : ℚ) - (m : ℚ))) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ ≤ (N : ℚ) / ((N : ℚ) - ((m + 1 : ℕ) : ℚ)) := hstep

/-- Symmetric Lovász Local Lemma over `ℚ` derived from `clique_aware_lll`. -/
private lemma symmetric_lll {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : α → Finset Ω) (Δ : ℕ) (p₀ : ℚ) (hp₀ : 0 ≤ p₀)
    (hdeg : ∀ v, (N adj v).card ≤ Δ)
    (hprob : ∀ v, ((E v).card : ℚ) / (Fintype.card Ω : ℚ) ≤ p₀)
    (hdep : ∀ (i : α) (S : Finset α), Disjoint S (Nplus adj i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
        (Fintype.card Ω : ℚ) ≤
        (((E i).card : ℚ) / (Fintype.card Ω : ℚ)) *
          (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
            (Fintype.card Ω : ℚ)))
    (hlll : 6 * p₀ * ((Δ : ℚ) + 1) ≤ 1) :
    ∃ ω : Ω, ∀ i : α, ω ∉ E i := by
  let μ : α → ℚ := fun _ => 1 / (2 * (Δ : ℚ) + 2)
  have hμ : ∀ v, 0 ≤ μ v := fun _ => by dsimp [μ]; positivity
  refine clique_aware_lll hΩ hsymm hirr E μ hμ hdep ?_
  intro v
  have hW1 : Wpoly adj μ (N adj v) ≤ (1 + 1 / ((2 * Δ + 2 : ℕ) : ℚ)) ^ (N adj v).card := by
    calc Wpoly adj μ (N adj v)
        ≤ ∏ _x ∈ N adj v, (1 + μ _x) := Wpoly_le_prod_one_add hμ (N adj v)
      _ = (1 + 1 / ((2 * Δ + 2 : ℕ) : ℚ)) ^ (N adj v).card := by
          simp only [μ, Finset.prod_const]
          congr 2; push_cast; ring
  have hW2 : (1 + 1 / ((2 * Δ + 2 : ℕ) : ℚ)) ^ (N adj v).card ≤
      (1 + 1 / ((2 * Δ + 2 : ℕ) : ℚ)) ^ Δ :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (hdeg v)
  have hW3 : (1 + 1 / ((2 * Δ + 2 : ℕ) : ℚ)) ^ Δ ≤ 2 := by
    have hlt : Δ < 2 * Δ + 2 := by omega
    have h1 := one_add_inv_pow_le hlt
    have hden : (0 : ℚ) < ((2 * Δ + 2 : ℕ) : ℚ) - (Δ : ℚ) := by push_cast; linarith
    have h2 : ((2 * Δ + 2 : ℕ) : ℚ) / (((2 * Δ + 2 : ℕ) : ℚ) - (Δ : ℚ)) ≤ 2 := by
      rw [div_le_iff₀ hden]; push_cast; linarith
    exact h1.trans h2
  have hW_le : Wpoly adj μ (N adj v) ≤ 2 := hW1.trans (hW2.trans hW3)
  have hW_nn : 0 ≤ Wpoly adj μ (N adj v) := (one_le_Wpoly hμ _).trans' zero_le_one
  have h1μ_le : 1 + μ v ≤ 3 / 2 := by
    dsimp [μ]
    have hden : (0 : ℚ) < 2 * (Δ : ℚ) + 2 := by positivity
    have : 1 / (2 * (Δ : ℚ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2)]; linarith
    linarith
  have h1μ_nn : 0 ≤ 1 + μ v := by linarith [hμ v]
  have hp_le : ((E v).card : ℚ) / (Fintype.card Ω : ℚ) ≤ p₀ := hprob v
  have hmul1 : (((E v).card : ℚ) / (Fintype.card Ω : ℚ)) * (1 + μ v) ≤ p₀ * (3 / 2) :=
    mul_le_mul hp_le h1μ_le h1μ_nn hp₀
  have hmul2 : (((E v).card : ℚ) / (Fintype.card Ω : ℚ)) * (1 + μ v) *
      Wpoly adj μ (N adj v) ≤ (p₀ * (3 / 2)) * 2 :=
    mul_le_mul hmul1 hW_le hW_nn (by positivity)
  have h3p : (p₀ * (3 / 2)) * 2 ≤ μ v := by
    dsimp [μ]
    have hden : (0 : ℚ) < 2 * (Δ : ℚ) + 2 := by positivity
    rw [le_div_iff₀ hden]
    linarith
  exact hmul2.trans h3p

end CliqueAwareLLL

section ProductSpace

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Splitting a function space `U → Fin m` along a finset `S` and its complement. -/
private def splitEquiv (S : Finset U) (m : ℕ) :
    (U → Fin m) ≃ (S → Fin m) × (↥(Sᶜ : Finset U) → Fin m) where
  toFun ω := (fun u => ω u.1, fun u => ω u.1)
  invFun p u := if h : u ∈ S then p.1 ⟨u, h⟩ else p.2 ⟨u, Finset.mem_compl.mpr h⟩
  left_inv ω := by
    funext u
    by_cases h : u ∈ S <;> simp [h]
  right_inv p := by
    ext ⟨u, hu⟩
    · simp [hu]
    · have hnot : u ∉ S := Finset.mem_compl.mp hu
      simp [hnot]

/-- Events supported on disjoint coordinate sets in `U → Fin m` are independent. -/
private lemma card_filter_and_of_disjoint_support {m : ℕ} {S₁ S₂ : Finset U}
    (hdisj : Disjoint S₁ S₂)
    (P Q : (U → Fin m) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ ω₁ ω₂, (∀ u ∈ S₁, ω₁ u = ω₂ u) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ u ∈ S₂, ω₁ u = ω₂ u) → (Q ω₁ ↔ Q ω₂)) :
    (Finset.univ.filter (fun ω : U → Fin m => P ω ∧ Q ω)).card * Fintype.card (U → Fin m) =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  let e := splitEquiv S₁ m
  by_cases hm : 0 < m
  · let z₂ : ↥(S₁ᶜ : Finset U) → Fin m := fun _ => ⟨0, hm⟩
    let z₁ : S₁ → Fin m := fun _ => ⟨0, hm⟩
    let P₁ : (S₁ → Fin m) → Prop := fun x => P (e.symm (x, z₂))
    let Q₂ : (↥(S₁ᶜ : Finset U) → Fin m) → Prop := fun y => Q (e.symm (z₁, y))
    have hP_iff : ∀ ω : U → Fin m, P ω ↔ P₁ (e ω).1 := by
      intro ω
      apply hP
      intro u hu
      simp [e, splitEquiv, hu]
    have hQ_iff : ∀ ω : U → Fin m, Q ω ↔ Q₂ (e ω).2 := by
      intro ω
      apply hQ
      intro u hu
      have hnot : u ∉ S₁ := Finset.disjoint_right.mp hdisj hu
      simp [e, splitEquiv, hnot]
    have hcard_PQ : (Finset.univ.filter (fun ω => P ω ∧ Q ω)).card =
        (Finset.univ.filter P₁).card * (Finset.univ.filter Q₂).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (hP_iff ω).mp hω.2.1⟩,
          ⟨Finset.mem_univ _, (hQ_iff ω).mp hω.2.2⟩⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
        · exact (hP_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.1.2)
        · exact (hQ_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.2.2)
    have hcard_P : (Finset.univ.filter P).card =
        (Finset.univ.filter P₁).card * Fintype.card (↥(S₁ᶜ : Finset U) → Fin m) := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_iff ω).mp hω.2⟩,
          Finset.mem_univ _⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        exact (hP_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.1.2)
    have hcard_Q : (Finset.univ.filter Q).card =
        Fintype.card (S₁ → Fin m) * (Finset.univ.filter Q₂).card := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_iff ω).mp hω.2⟩⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        exact (hQ_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.2.2)
    have hcard_Ω : Fintype.card (U → Fin m) =
        Fintype.card (S₁ → Fin m) * Fintype.card (↥(S₁ᶜ : Finset U) → Fin m) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [hcard_PQ, hcard_P, hcard_Q, hcard_Ω]
    ring
  · have hm0 : m = 0 := by omega
    subst hm0
    by_cases hU : IsEmpty U
    · have : Unique (U → Fin 0) := inferInstance
      have hcard1 : Fintype.card (U → Fin 0) = 1 := Fintype.card_unique
      rw [hcard1, mul_one, Finset.univ_unique]
      by_cases hP0 : P default <;> by_cases hQ0 : Q default <;>
        simp [Finset.filter_singleton, hP0, hQ0]
    · rw [not_isEmpty_iff] at hU
      obtain ⟨u₀⟩ := hU
      have : IsEmpty (U → Fin 0) := ⟨fun f => (f u₀).elim0⟩
      simp [Fintype.card_eq_zero]

/-- Counting a two-coordinate event on `U → Fin m`. -/
private lemma card_filter_two_coords {m : ℕ} {u₁ u₂ : U} (hne : u₁ ≠ u₂)
    (R : Fin m → Fin m → Prop) [∀ a b, Decidable (R a b)] :
    (Finset.univ.filter (fun ω : U → Fin m => R (ω u₁) (ω u₂))).card * (m * m) =
      (Finset.univ.filter (fun p : Fin m × Fin m => R p.1 p.2)).card * Fintype.card (U → Fin m) := by
  let S : Finset U := {u₁, u₂}
  let e := splitEquiv S m
  let e2 : (S → Fin m) ≃ Fin m × Fin m :=
    { toFun := fun f => (f ⟨u₁, by simp [S]⟩, f ⟨u₂, by simp [S]⟩)
      invFun := fun p u => if u.1 = u₁ then p.1 else p.2
      left_inv := fun f => by
        funext ⟨u, hu⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun p => by
        ext <;> simp [hne.symm] }
  let e' : (U → Fin m) ≃ (Fin m × Fin m) × (↥(Sᶜ : Finset U) → Fin m) :=
    e.trans (Equiv.prodCongr e2 (Equiv.refl _))
  have hcard_Ω : Fintype.card (U → Fin m) = (m * m) * Fintype.card (↥(Sᶜ : Finset U) → Fin m) := by
    rw [Fintype.card_congr e', Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hcard_R : (Finset.univ.filter (fun ω : U → Fin m => R (ω u₁) (ω u₂))).card =
      (Finset.univ.filter (fun p : Fin m × Fin m => R p.1 p.2)).card *
        Fintype.card (↥(Sᶜ : Finset U) → Fin m) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e' ω) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.2⟩,
        Finset.mem_univ _⟩
    · intro ω₁ _ ω₂ _ h; exact e'.injective h
    · intro q hq
      rw [Finset.mem_product, Finset.mem_filter] at hq
      refine ⟨e'.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e'.apply_symm_apply q⟩
      have h1 : e'.symm q u₁ = q.1.1 := by simp [e', e, e2, splitEquiv, S]
      have h2 : e'.symm q u₂ = q.1.2 := by simp [e', e, e2, splitEquiv, S, hne.symm]
      rw [h1, h2]
      exact hq.1.2
  rw [hcard_R, hcard_Ω]
  ring

end ProductSpace

section BalancedPartition

private lemma cube_le_48_mul_three_halves_pow (t : ℕ) :
    (t : ℚ) ^ 3 ≤ 48 * (3 / 2 : ℚ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases ht : t < 7
    · interval_cases t <;> norm_num
    · have ht7 : (7 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (show 7 ≤ t by omega)
      have hratio : 2 * ((t : ℚ) + 1) ^ 3 ≤ 3 * (t : ℚ) ^ 3 := by
        have hdiff : 3 * (t : ℚ) ^ 3 - 2 * ((t : ℚ) + 1) ^ 3 =
            ((t : ℚ) - 7) * ((t : ℚ) ^ 2 + (t : ℚ) + 1) + 5 := by ring
        have h1 : 0 ≤ (t : ℚ) - 7 := by linarith
        have h2 : 0 ≤ (t : ℚ) ^ 2 + (t : ℚ) + 1 := by positivity
        nlinarith
      calc ((t + 1 : ℕ) : ℚ) ^ 3
          = ((t : ℚ) + 1) ^ 3 := by push_cast; rfl
        _ ≤ (3 / 2 : ℚ) * (t : ℚ) ^ 3 := by linarith
        _ ≤ (3 / 2 : ℚ) * (48 * (3 / 2 : ℚ) ^ t) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 48 * (3 / 2 : ℚ) ^ (t + 1) := by rw [pow_succ']; ring

/-- Exact exponential moment over `U → Fin M`. -/
private lemma sum_two_pow_filter_eq {U : Type*} [Fintype U] [DecidableEq U]
    {M : ℕ} (hM : 0 < M) (S : Finset U) (j : Fin M) :
    ∑ ω : U → Fin M, (2 : ℚ) ^ (S.filter (fun u => ω u = j)).card =
      (((M : ℚ) + 1) / (M : ℚ)) ^ S.card * (Fintype.card (U → Fin M) : ℚ) := by
  have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hpow_eq : ∀ ω : U → Fin M,
      (2 : ℚ) ^ (S.filter (fun u => ω u = j)).card =
        ∏ u : U, (if u ∈ S ∧ ω u = j then (2 : ℚ) else 1) := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext u
    simp
  have h1 : ∑ ω : U → Fin M, (2 : ℚ) ^ (S.filter (fun u => ω u = j)).card =
      ∑ ω : U → Fin M, ∏ u : U, (if u ∈ S ∧ ω u = j then (2 : ℚ) else 1) :=
    Finset.sum_congr rfl (fun ω _ => hpow_eq ω)
  rw [h1, ← Fintype.prod_sum (fun (u : U) (a : Fin M) => if u ∈ S ∧ a = j then (2 : ℚ) else 1)]
  have hinner : ∀ u : U,
      ∑ a : Fin M, (if u ∈ S ∧ a = j then (2 : ℚ) else 1) =
        if u ∈ S then (M : ℚ) + 1 else (M : ℚ) := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, true_and, if_true]
      have hsplit : ∑ a : Fin M, (if a = j then (2 : ℚ) else 1) =
          ∑ a : Fin M, ((1 : ℚ) + if a = j then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun a _ => by
          by_cases h : a = j
          · simp [h]; norm_num
          · simp [h]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
    · simp [hu]
  rw [Finset.prod_congr rfl (fun u _ => hinner u)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hS_eq : (Finset.univ.filter (fun u : U => u ∈ S)).card = S.card := by
    congr 1; ext u; simp
  have hSc_eq : (Finset.univ.filter (fun u : U => u ∉ S)).card = Fintype.card U - S.card := by
    rw [← Finset.card_compl]
    congr 1; ext u; simp
  rw [hS_eq, hSc_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hle : S.card ≤ Fintype.card U := Finset.card_le_univ S
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero S.card hMQ.ne')]
  have hpow_add : (M : ℚ) ^ (Fintype.card U - S.card) * (M : ℚ) ^ S.card =
      (M : ℚ) ^ Fintype.card U := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc ((M : ℚ) + 1) ^ S.card * (M : ℚ) ^ (Fintype.card U - S.card) * (M : ℚ) ^ S.card
      = ((M : ℚ) + 1) ^ S.card * ((M : ℚ) ^ (Fintype.card U - S.card) * (M : ℚ) ^ S.card) := by ring
    _ = ((M : ℚ) + 1) ^ S.card * (M : ℚ) ^ Fintype.card U := by rw [hpow_add]

/-- Exponential-moment Chernoff bound over `ℚ` for the number of coordinates in `S` hitting `j`. -/
private lemma prob_hit_gt_le {U : Type*} [Fintype U] [DecidableEq U]
    {M : ℕ} (hM : 0 < M) (S : Finset U) (j : Fin M) (r : ℕ) :
    ((Finset.univ.filter (fun ω : U → Fin M =>
        r < (S.filter (fun u => ω u = j)).card)).card : ℚ) /
      (Fintype.card (U → Fin M) : ℚ) ≤
      (((M : ℚ) + 1) / (M : ℚ)) ^ S.card / (2 : ℚ) ^ (r + 1) := by
  have hΩpos : 0 < Fintype.card (U → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos hM
  have hΩQ : (0 : ℚ) < (Fintype.card (U → Fin M) : ℚ) := by exact_mod_cast hΩpos
  let f : (U → Fin M) → ℚ := fun ω => (2 : ℚ) ^ (S.filter (fun u => ω u = j)).card
  let bad : Finset (U → Fin M) :=
    Finset.univ.filter (fun ω => r < (S.filter (fun u => ω u = j)).card)
  have h1 : (bad.card : ℚ) * (2 : ℚ) ^ (r + 1) ≤ ∑ ω ∈ bad, f ω := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hω).2
  have h2 : ∑ ω ∈ bad, f ω ≤ ∑ ω ∈ (Finset.univ : Finset (U → Fin M)), f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ => pow_nonneg (by norm_num) _)
  have hmarkov : (bad.card : ℚ) * (2 : ℚ) ^ (r + 1) ≤
      (((M : ℚ) + 1) / (M : ℚ)) ^ S.card * (Fintype.card (U → Fin M) : ℚ) :=
    (h1.trans h2).trans_eq (sum_two_pow_filter_eq hM S j)
  rw [div_le_div_iff₀ hΩQ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (r + 1))]
  exact hmarkov

private def partSupp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M : ℕ)
    (a : V × Fin M) : Finset ↥U :=
  Finset.univ.filter (fun u : ↥U => G.Adj a.1 u.1)

private def partAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M : ℕ)
    (a b : V × Fin M) : Prop :=
  a ≠ b ∧ (partSupp G U M a ∩ partSupp G U M b).Nonempty

private def partEv {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M r : ℕ)
    (a : V × Fin M) : Finset (↥U → Fin M) :=
  Finset.univ.filter (fun ω : ↥U → Fin M =>
    r < ((partSupp G U M a).filter (fun u => ω u = a.2)).card)

private lemma partEv_dep_supp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M r : ℕ)
    (a : V × Fin M) (ω₁ ω₂ : ↥U → Fin M)
    (hEq : ∀ u ∈ partSupp G U M a, ω₁ u = ω₂ u) :
    ω₁ ∈ partEv G U M r a ↔ ω₂ ∈ partEv G U M r a := by
  have hfilt : (partSupp G U M a).filter (fun u => ω₁ u = a.2) =
      (partSupp G U M a).filter (fun u => ω₂ u = a.2) := by
    ext u
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hu, hval⟩ <;> refine ⟨hu, ?_⟩
    · rwa [← hEq u hu]
    · rwa [hEq u hu]
  simp [partEv, hfilt]

private lemma partEv_dep_cond {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M r : ℕ) (hM : 0 < M)
    (a : V × Fin M) (S : Finset (V × Fin M))
    (hdisj : Disjoint S (Nplus (partAdj G U M) a)) :
    ((Finset.univ.filter (fun ω : ↥U → Fin M =>
        ω ∈ partEv G U M r a ∧ ∀ b ∈ S, ω ∉ partEv G U M r b)).card : ℚ) /
      (Fintype.card (↥U → Fin M) : ℚ) ≤
    (((partEv G U M r a).card : ℚ) / (Fintype.card (↥U → Fin M) : ℚ)) *
      (((Finset.univ.filter (fun ω : ↥U → Fin M =>
          ∀ b ∈ S, ω ∉ partEv G U M r b)).card : ℚ) /
        (Fintype.card (↥U → Fin M) : ℚ)) := by
  have hΩpos : 0 < Fintype.card (↥U → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos hM
  have hΩQ : (0 : ℚ) < (Fintype.card (↥U → Fin M) : ℚ) := by exact_mod_cast hΩpos
  have hdisj_supp : Disjoint (partSupp G U M a) (S.biUnion (partSupp G U M)) := by
    rw [Finset.disjoint_left]
    intro u hua huS
    obtain ⟨b, hbS, hub⟩ := Finset.mem_biUnion.mp huS
    have hnot : b ∉ Nplus (partAdj G U M) a := Finset.disjoint_left.mp hdisj hbS
    rw [Nplus, Finset.mem_insert, N, Finset.mem_filter] at hnot
    push Not at hnot
    have hne : a ≠ b := fun h => hnot.1 h.symm
    exact hnot.2 (Finset.mem_univ b) ⟨hne, ⟨u, Finset.mem_inter.mpr ⟨hua, hub⟩⟩⟩
  have hQ_supp : ∀ ω₁ ω₂ : ↥U → Fin M,
      (∀ u ∈ S.biUnion (partSupp G U M), ω₁ u = ω₂ u) →
      ((∀ b ∈ S, ω₁ ∉ partEv G U M r b) ↔ (∀ b ∈ S, ω₂ ∉ partEv G U M r b)) := by
    intro ω₁ ω₂ hEq
    constructor <;> intro h b hb hmem
    · exact h b hb ((partEv_dep_supp G U M r b ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨b, hb, hu⟩))).mpr hmem)
    · exact h b hb ((partEv_dep_supp G U M r b ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨b, hb, hu⟩))).mp hmem)
  have hind := card_filter_and_of_disjoint_support hdisj_supp
    (fun ω : ↥U → Fin M => ω ∈ partEv G U M r a)
    (fun ω : ↥U → Fin M => ∀ b ∈ S, ω ∉ partEv G U M r b)
    (partEv_dep_supp G U M r a) hQ_supp
  have hfiltE : Finset.univ.filter (fun ω : ↥U → Fin M => ω ∈ partEv G U M r a) =
      partEv G U M r a := by
    ext ω; simp
  rw [hfiltE] at hind
  have hindQ : ((Finset.univ.filter (fun ω : ↥U → Fin M =>
      ω ∈ partEv G U M r a ∧ ∀ b ∈ S, ω ∉ partEv G U M r b)).card : ℚ) *
      (Fintype.card (↥U → Fin M) : ℚ) =
      ((partEv G U M r a).card : ℚ) *
        ((Finset.univ.filter (fun ω : ↥U → Fin M =>
          ∀ b ∈ S, ω ∉ partEv G U M r b)).card : ℚ) := by
    exact_mod_cast hind
  apply le_of_eq
  field_simp [hΩQ.ne']
  linarith

/-- Partition `U` into `32 * k` layers so every vertex has at most `d / (8 * k)` neighbours in each. -/
private lemma exists_sparse_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hk : 0 < k)
    (hd : 5000000 * k ^ 4 ≤ d) (hreg : G.IsRegularOfDegree d) (U : Finset V) :
    ∃ c : ↥U → Fin (32 * k),
      ∀ (z : V) (j : Fin (32 * k)),
        ((Finset.univ : Finset ↥U).filter (fun u => G.Adj z u.1 ∧ c u = j)).card ≤ d / (8 * k) := by
  let M : ℕ := 32 * k
  let r : ℕ := d / (8 * k)
  have hM : 0 < M := by dsimp [M]; omega
  have hΩpos : 0 < Fintype.card (↥U → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos hM
  have hadj_symm : ∀ a b, partAdj G U M a b → partAdj G U M b a :=
    fun a b ⟨hne, hcap⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hadj_irrefl : ∀ a, ¬ partAdj G U M a a := fun a ⟨hne, _⟩ => hne rfl
  have hsupp_le : ∀ a : V × Fin M, (partSupp G U M a).card ≤ d := by
    intro a
    calc (partSupp G U M a).card
        ≤ (G.neighborFinset a.1).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
          intro u hu
          exact (G.mem_neighborFinset a.1 u.1).mpr (Finset.mem_filter.mp hu).2
      _ = d := hreg a.1
  have hdeg : ∀ a : V × Fin M, (N (partAdj G U M) a).card ≤ M * d ^ 2 := by
    intro a
    let cover : Finset (V × Fin M) :=
      (partSupp G U M a).biUnion (fun u => (G.neighborFinset u.1) ×ˢ (Finset.univ : Finset (Fin M)))
    have hsub : N (partAdj G U M) a ⊆ cover := by
      intro b hb
      obtain ⟨_, ⟨u, hu⟩⟩ := (Finset.mem_filter.mp hb).2
      rw [Finset.mem_inter] at hu
      refine Finset.mem_biUnion.mpr ⟨u, hu.1, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      exact (G.mem_neighborFinset u.1 b.1).mpr (Finset.mem_filter.mp hu.2).2.symm
    calc (N (partAdj G U M) a).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ partSupp G U M a,
            ((G.neighborFinset u.1) ×ˢ (Finset.univ : Finset (Fin M))).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ partSupp G U M a, d * M := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
            G.card_neighborFinset_eq_degree, hreg u.1]
      _ = (partSupp G U M a).card * (d * M) := by simp
      _ ≤ d * (d * M) := Nat.mul_le_mul_right _ (hsupp_le a)
      _ = M * d ^ 2 := by ring
  have hprob : ∀ a : V × Fin M,
      ((partEv G U M r a).card : ℚ) / (Fintype.card (↥U → Fin M) : ℚ) ≤
        (2 / 3 : ℚ) ^ (r + 1) := by
    intro a
    have h1 := prob_hit_gt_le hM (partSupp G U M a) a.2 r
    have hcard_eq : (partEv G U M r a).card =
        (Finset.univ.filter (fun ω : ↥U → Fin M =>
          r < ((partSupp G U M a).filter (fun u => ω u = a.2)).card)).card := by
      congr 1
    rw [hcard_eq]
    have hS_lt : (partSupp G U M a).card ≤ (r + 1) * (8 * k) := by
      have hdiv : d < (r + 1) * (8 * k) := by
        dsimp [r]
        have hpos : 0 < 8 * k := by omega
        have := Nat.div_add_mod d (8 * k)
        have := Nat.mod_lt d hpos
        nlinarith
      exact (hsupp_le a).trans hdiv.le
    have hbase_ge : (1 : ℚ) ≤ ((M : ℚ) + 1) / (M : ℚ) := by
      have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
      rw [le_div_iff₀ hMQ]; linarith
    have hpow_step : (((M : ℚ) + 1) / (M : ℚ)) ^ (8 * k) ≤ 4 / 3 := by
      have hlt : 8 * k < M := by dsimp [M]; omega
      have hinv := one_add_inv_pow_le hlt
      have heq1 : ((M : ℚ) + 1) / (M : ℚ) = 1 + 1 / (M : ℚ) := by
        have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
        field_simp [hMQ.ne']
      rw [heq1]
      have h43 : (M : ℚ) / ((M : ℚ) - ((8 * k : ℕ) : ℚ)) = 4 / 3 := by
        have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
        dsimp [M]; push_cast; field_simp [hkQ.ne']; ring
      linarith
    have hpow_all : (((M : ℚ) + 1) / (M : ℚ)) ^ (partSupp G U M a).card ≤
        (4 / 3 : ℚ) ^ (r + 1) := by
      calc (((M : ℚ) + 1) / (M : ℚ)) ^ (partSupp G U M a).card
          ≤ (((M : ℚ) + 1) / (M : ℚ)) ^ ((r + 1) * (8 * k)) :=
            pow_le_pow_right₀ hbase_ge hS_lt
        _ = ((((M : ℚ) + 1) / (M : ℚ)) ^ (8 * k)) ^ (r + 1) := by
            rw [mul_comm, pow_mul]
        _ ≤ (4 / 3 : ℚ) ^ (r + 1) :=
            pow_le_pow_left₀ (by positivity) hpow_step (r + 1)
    have hdiv_le : (((M : ℚ) + 1) / (M : ℚ)) ^ (partSupp G U M a).card / (2 : ℚ) ^ (r + 1) ≤
        (2 / 3 : ℚ) ^ (r + 1) := by
      calc (((M : ℚ) + 1) / (M : ℚ)) ^ (partSupp G U M a).card / (2 : ℚ) ^ (r + 1)
          ≤ (4 / 3 : ℚ) ^ (r + 1) / (2 : ℚ) ^ (r + 1) :=
            div_le_div_of_nonneg_right hpow_all (by positivity)
        _ = (2 / 3 : ℚ) ^ (r + 1) := by rw [← div_pow]; norm_num
    exact h1.trans hdiv_le
  have hlll : 6 * (2 / 3 : ℚ) ^ (r + 1) * (((M * d ^ 2 : ℕ) : ℚ) + 1) ≤ 1 := by
    have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hdQ : 5000000 * (k : ℚ) ^ 4 ≤ (d : ℚ) := by exact_mod_cast hd
    have hdiv : (d : ℚ) < 8 * (k : ℚ) * ((r + 1 : ℕ) : ℚ) := by
      have hnat : d < 8 * k * (r + 1) := by
        dsimp [r]
        have hpos : 0 < 8 * k := by omega
        have := Nat.div_add_mod d (8 * k)
        have := Nat.mod_lt d hpos
        nlinarith
      exact_mod_cast hnat
    have hcube := cube_le_48_mul_three_halves_pow (r + 1)
    have hpow_inv : (2 / 3 : ℚ) ^ (r + 1) * (3 / 2 : ℚ) ^ (r + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h32_pos : (0 : ℚ) < (3 / 2 : ℚ) ^ (r + 1) := by positivity
    have hd3_le : (d : ℚ) ^ 3 ≤ 512 * (k : ℚ) ^ 3 * ((r + 1 : ℕ) : ℚ) ^ 3 := by
      have h1 : (d : ℚ) ^ 3 ≤ (8 * (k : ℚ) * ((r + 1 : ℕ) : ℚ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hdiv.le 3
      linarith [show (8 * (k : ℚ) * ((r + 1 : ℕ) : ℚ)) ^ 3 =
        512 * (k : ℚ) ^ 3 * ((r + 1 : ℕ) : ℚ) ^ 3 by ring]
    have hkey : 6 * (((M * d ^ 2 : ℕ) : ℚ) + 1) ≤ (3 / 2 : ℚ) ^ (r + 1) := by
      have hM_cast : ((M * d ^ 2 : ℕ) : ℚ) = 32 * (k : ℚ) * (d : ℚ) ^ 2 := by
        dsimp [M]; push_cast; ring
      rw [hM_cast]
      have hk4 : (1 : ℚ) ≤ (k : ℚ) ^ 4 := one_le_pow₀ hkQ
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by linarith
      have hbound1 : 48 * (512 * (k : ℚ) ^ 3) * (6 * (32 * (k : ℚ) * (d : ℚ) ^ 2 + 1)) ≤
          (d : ℚ) ^ 3 := by
        have hk3 : (k : ℚ) ^ 3 ≤ (k : ℚ) ^ 4 := by nlinarith
        have h1 : 32 * (k : ℚ) * (d : ℚ) ^ 2 + 1 ≤ 33 * (k : ℚ) * (d : ℚ) ^ 2 := by nlinarith
        have h2 : 48 * (512 * (k : ℚ) ^ 3) * (6 * (32 * (k : ℚ) * (d : ℚ) ^ 2 + 1)) ≤
            4866048 * (k : ℚ) ^ 4 * (d : ℚ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (d : ℚ)]
      have hbound2 : (d : ℚ) ^ 3 ≤ 48 * (512 * (k : ℚ) ^ 3) * (3 / 2 : ℚ) ^ (r + 1) := by
        calc (d : ℚ) ^ 3
            ≤ 512 * (k : ℚ) ^ 3 * ((r + 1 : ℕ) : ℚ) ^ 3 := hd3_le
          _ ≤ 512 * (k : ℚ) ^ 3 * (48 * (3 / 2 : ℚ) ^ (r + 1)) :=
              mul_le_mul_of_nonneg_left hcube (by positivity)
          _ = 48 * (512 * (k : ℚ) ^ 3) * (3 / 2 : ℚ) ^ (r + 1) := by ring
      have hcpos : (0 : ℚ) < 48 * (512 * (k : ℚ) ^ 3) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (r + 1))
    calc 6 * (2 / 3 : ℚ) ^ (r + 1) * (((M * d ^ 2 : ℕ) : ℚ) + 1)
        = (2 / 3 : ℚ) ^ (r + 1) * (6 * (((M * d ^ 2 : ℕ) : ℚ) + 1)) := by ring
      _ ≤ (2 / 3 : ℚ) ^ (r + 1) * (3 / 2 : ℚ) ^ (r + 1) := hmul
      _ = 1 := hpow_inv
  obtain ⟨c, hc⟩ : ∃ c : ↥U → Fin M, ∀ a : V × Fin M, c ∉ partEv G U M r a := by
    refine symmetric_lll hΩpos hadj_symm hadj_irrefl (partEv G U M r) (M * d ^ 2)
      ((2 / 3 : ℚ) ^ (r + 1)) (by positivity) hdeg hprob ?_ hlll
    intro a S hdisj
    have h := partEv_dep_cond G U M r hM a S (by convert hdisj)
    convert h
  refine ⟨c, fun z j => ?_⟩
  have hnot := hc (z, j)
  simp only [partEv, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  refine le_trans (le_of_eq ?_) hnot
  congr 1
  ext u
  simp [partSupp]

end BalancedPartition

section LayerCompletion

private def edgeLabel {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1)) (z v : V) : Fin (d + 1) :=
  if h : G.Adj z v then e ⟨s(z, v), G.mem_edgeSet.mpr h⟩ else 0

private lemma edgeLabel_inj {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (z w₁ w₂ : V) (h1 : G.Adj z w₁) (h2 : G.Adj z w₂)
    (heq : edgeLabel G e z w₁ = edgeLabel G e z w₂) : w₁ = w₂ := by
  by_contra hne
  have hedge_ne : (⟨s(z, w₁), G.mem_edgeSet.mpr h1⟩ : G.edgeSet) ≠
      ⟨s(z, w₂), G.mem_edgeSet.mpr h2⟩ := by
    intro h
    have hs := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨_, hww⟩ | ⟨hzw, _⟩
    · exact hne hww
    · exact G.ne_of_adj h2 hzw
  have hmeet : ∃ v, v ∈ (⟨s(z, w₁), G.mem_edgeSet.mpr h1⟩ : G.edgeSet).val ∧
      v ∈ (⟨s(z, w₂), G.mem_edgeSet.mpr h2⟩ : G.edgeSet).val :=
    ⟨z, Sym2.mem_mk_left z w₁, Sym2.mem_mk_left z w₂⟩
  have hcol_ne := he _ _ hedge_ne hmeet
  simp only [edgeLabel, dif_pos h1, dif_pos h2] at heq
  exact hcol_ne heq

private lemma edgeLabel_symm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1)) {z w : V} (h : G.Adj z w) :
    edgeLabel G e z w = edgeLabel G e w z := by
  simp only [edgeLabel, dif_pos h, dif_pos h.symm]
  congr 1
  exact Subtype.ext Sym2.eq_swap

private abbrev Idx1 {V : Type} [Fintype V] (G : SimpleGraph V) (L : Finset V)
    (ord : ↥L ≃ Fin (Fintype.card ↥L)) : Type :=
  {p : ↥L × ↥L // G.Adj p.1.1 p.2.1 ∧ ord p.1 < ord p.2}

private abbrev Idx2 {V : Type} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → Fin (d + 1)) (L : Finset V) (r : ℕ)
    (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) : Type :=
  {t : V × ↥L × ↥L //
    G.Adj t.1 t.2.1.1 ∧ G.Adj t.1 t.2.2.1 ∧ ord t.2.1 < ord t.2.2 ∧
    (∃ i : Fin (8 * r), lists t.2.1 i = edgeLabel G e t.1 t.2.1.1) ∧
    (∃ j : Fin (8 * r), lists t.2.2 j = edgeLabel G e t.1 t.2.2.1)}

private def evSupp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G L ord ⊕ Idx2 G e L r ord lists → Finset ↥L
  | Sum.inl p => {p.1.1, p.1.2}
  | Sum.inr t => {t.1.2.1, t.1.2.2}

private def evAdj {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (a b : Idx1 G L ord ⊕ Idx2 G e L r ord lists) : Prop :=
  a ≠ b ∧ (evSupp G e L r ord lists a ∩ evSupp G e L r ord lists b).Nonempty

private def evSet {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G L ord ⊕ Idx2 G e L r ord lists → Finset (↥L → Fin (8 * r))
  | Sum.inl p => Finset.univ.filter (fun ω => lists p.1.1 (ω p.1.1) = lists p.1.2 (ω p.1.2))
  | Sum.inr t => Finset.univ.filter (fun ω =>
      lists t.1.2.1 (ω t.1.2.1) = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 (ω t.1.2.2) = edgeLabel G e t.1.1 t.1.2.2.1)

private def evWeight {V : Type} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G L ord ⊕ Idx2 G e L r ord lists → ℚ
  | Sum.inl _ => 1 / (2 * (r : ℚ))
  | Sum.inr _ => 1 / (16 * (r : ℚ) ^ 2)

private lemma evSet_dep_supp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (x : Idx1 G L ord ⊕ Idx2 G e L r ord lists)
    (ω₁ ω₂ : ↥L → Fin (8 * r))
    (hEq : ∀ u ∈ evSupp G e L r ord lists x, ω₁ u = ω₂ u) :
    ω₁ ∈ evSet G e L r ord lists x ↔ ω₂ ∈ evSet G e L r ord lists x := by
  cases x with
  | inl p =>
    have h1 : ω₁ p.1.1 = ω₂ p.1.1 := hEq p.1.1 (by simp [evSupp])
    have h2 : ω₁ p.1.2 = ω₂ p.1.2 := hEq p.1.2 (by simp [evSupp])
    simp [evSet, h1, h2]
  | inr t =>
    have h1 : ω₁ t.1.2.1 = ω₂ t.1.2.1 := hEq t.1.2.1 (by simp [evSupp])
    have h2 : ω₁ t.1.2.2 = ω₂ t.1.2.2 := hEq t.1.2.2 (by simp [evSupp])
    simp [evSet, h1, h2]

private lemma evSet_dep_cond {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (i : Idx1 G L ord ⊕ Idx2 G e L r ord lists)
    (S : Finset (Idx1 G L ord ⊕ Idx2 G e L r ord lists))
    (hdisj : Disjoint S (Nplus (evAdj G e L r ord lists) i)) :
    ((Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
        ω ∈ evSet G e L r ord lists i ∧ ∀ j ∈ S, ω ∉ evSet G e L r ord lists j)).card : ℚ) /
      (Fintype.card (↥L → Fin (8 * r)) : ℚ) ≤
    (((evSet G e L r ord lists i).card : ℚ) / (Fintype.card (↥L → Fin (8 * r)) : ℚ)) *
      (((Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
          ∀ j ∈ S, ω ∉ evSet G e L r ord lists j)).card : ℚ) /
        (Fintype.card (↥L → Fin (8 * r)) : ℚ)) := by
  have hΩpos : 0 < Fintype.card (↥L → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (↥L → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hdisj_supp : Disjoint (evSupp G e L r ord lists i)
      (S.biUnion (evSupp G e L r ord lists)) := by
    rw [Finset.disjoint_left]
    intro u hui huS
    obtain ⟨j, hjS, huj⟩ := Finset.mem_biUnion.mp huS
    have hnot : j ∉ Nplus (evAdj G e L r ord lists) i := Finset.disjoint_left.mp hdisj hjS
    rw [Nplus, Finset.mem_insert, N, Finset.mem_filter] at hnot
    push Not at hnot
    have hne : i ≠ j := fun h => hnot.1 h.symm
    exact hnot.2 (Finset.mem_univ j) ⟨hne, ⟨u, Finset.mem_inter.mpr ⟨hui, huj⟩⟩⟩
  have hQ_supp : ∀ ω₁ ω₂ : ↥L → Fin (8 * r),
      (∀ u ∈ S.biUnion (evSupp G e L r ord lists), ω₁ u = ω₂ u) →
      ((∀ j ∈ S, ω₁ ∉ evSet G e L r ord lists j) ↔ (∀ j ∈ S, ω₂ ∉ evSet G e L r ord lists j)) := by
    intro ω₁ ω₂ hEq
    constructor <;> intro h j hj hmem
    · exact h j hj ((evSet_dep_supp G e L r ord lists j ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))).mpr hmem)
    · exact h j hj ((evSet_dep_supp G e L r ord lists j ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))).mp hmem)
  have hind := card_filter_and_of_disjoint_support hdisj_supp
    (fun ω : ↥L → Fin (8 * r) => ω ∈ evSet G e L r ord lists i)
    (fun ω : ↥L → Fin (8 * r) => ∀ j ∈ S, ω ∉ evSet G e L r ord lists j)
    (evSet_dep_supp G e L r ord lists i) hQ_supp
  have hfiltE : Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
      ω ∈ evSet G e L r ord lists i) = evSet G e L r ord lists i := by
    ext ω; simp
  rw [hfiltE] at hind
  have hindQ : ((Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
      ω ∈ evSet G e L r ord lists i ∧ ∀ j ∈ S, ω ∉ evSet G e L r ord lists j)).card : ℚ) *
      (Fintype.card (↥L → Fin (8 * r)) : ℚ) =
      ((evSet G e L r ord lists i).card : ℚ) *
        ((Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
          ∀ j ∈ S, ω ∉ evSet G e L r ord lists j)).card : ℚ) := by
    exact_mod_cast hind
  apply le_of_eq
  field_simp [hΩQ.ne']
  linarith

private lemma prob_type1 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) (q : Idx1 G L ord) :
    ((evSet G e L r ord lists (Sum.inl q)).card : ℚ) /
      (Fintype.card (↥L → Fin (8 * r)) : ℚ) ≤ 1 / (8 * (r : ℚ)) := by
  have hΩpos : 0 < Fintype.card (↥L → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (↥L → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hne : q.1.1 ≠ q.1.2 := fun h => ne_of_lt q.2.2 (congrArg ord h)
  have hcnt := card_filter_two_coords hne (fun a b : Fin (8 * r) => lists q.1.1 a = lists q.1.2 b)
  have hpair_le : (Finset.univ.filter
      (fun x : Fin (8 * r) × Fin (8 * r) => lists q.1.1 x.1 = lists q.1.2 x.2)).card ≤ 8 * r := by
    have hinj : Set.InjOn Prod.fst
        ((Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
          lists q.1.1 x.1 = lists q.1.2 x.2)) : Set (Fin (8 * r) × Fin (8 * r))) := by
      intro x hx y hy hfst
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h2 : lists q.1.2 x.2 = lists q.1.2 y.2 := by rw [← hx.2, hfst, hy.2]
      exact Prod.ext hfst ((lists q.1.2).injective h2)
    calc (Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
            lists q.1.1 x.1 = lists q.1.2 x.2)).card
        ≤ (Finset.univ : Finset (Fin (8 * r))).card :=
          Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
      _ = 8 * r := by simp
  have hle_nat : (evSet G e L r ord lists (Sum.inl q)).card * (8 * r * (8 * r)) ≤
      8 * r * Fintype.card (↥L → Fin (8 * r)) := by
    have hcard_eq : (evSet G e L r ord lists (Sum.inl q)).card =
        (Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
          lists q.1.1 (ω q.1.1) = lists q.1.2 (ω q.1.2))).card := by congr 1
    rw [hcard_eq, hcnt]
    exact Nat.mul_le_mul_right _ hpair_le
  have hleQ : ((evSet G e L r ord lists (Sum.inl q)).card : ℚ) *
      ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
      (8 * (r : ℚ)) * (Fintype.card (↥L → Fin (8 * r)) : ℚ) := by exact_mod_cast hle_nat
  rw [div_le_div_iff₀ hΩQ (by positivity : (0 : ℚ) < 8 * (r : ℚ))]
  nlinarith

private lemma prob_type2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1)) (t : Idx2 G e L r ord lists) :
    ((evSet G e L r ord lists (Sum.inr t)).card : ℚ) /
      (Fintype.card (↥L → Fin (8 * r)) : ℚ) ≤ 1 / (64 * (r : ℚ) ^ 2) := by
  have hΩpos : 0 < Fintype.card (↥L → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (↥L → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hne : t.1.2.1 ≠ t.1.2.2 := fun h => ne_of_lt t.2.2.2.1 (congrArg ord h)
  have hcnt := card_filter_two_coords hne
    (fun a b : Fin (8 * r) =>
      lists t.1.2.1 a = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 b = edgeLabel G e t.1.1 t.1.2.2.1)
  have hpair_le : (Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
      lists t.1.2.1 x.1 = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 x.2 = edgeLabel G e t.1.1 t.1.2.2.1)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_filter] at hx hy
    exact Prod.ext ((lists t.1.2.1).injective (hx.2.1.trans hy.2.1.symm))
      ((lists t.1.2.2).injective (hx.2.2.trans hy.2.2.symm))
  have hle_nat : (evSet G e L r ord lists (Sum.inr t)).card * (8 * r * (8 * r)) ≤
      1 * Fintype.card (↥L → Fin (8 * r)) := by
    have hcard_eq : (evSet G e L r ord lists (Sum.inr t)).card =
        (Finset.univ.filter (fun ω : ↥L → Fin (8 * r) =>
          lists t.1.2.1 (ω t.1.2.1) = edgeLabel G e t.1.1 t.1.2.1.1 ∧
          lists t.1.2.2 (ω t.1.2.2) = edgeLabel G e t.1.1 t.1.2.2.1)).card := by congr 1
    rw [hcard_eq, hcnt]
    exact Nat.mul_le_mul_right _ hpair_le
  have hleQ : ((evSet G e L r ord lists (Sum.inr t)).card : ℚ) *
      ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
      (Fintype.card (↥L → Fin (8 * r)) : ℚ) := by
    simpa using (show ((evSet G e L r ord lists (Sum.inr t)).card : ℚ) *
        ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
        1 * (Fintype.card (↥L → Fin (8 * r)) : ℚ) by exact_mod_cast hle_nat)
  rw [div_le_div_iff₀ hΩQ (by positivity : (0 : ℚ) < 64 * (r : ℚ) ^ 2)]
  nlinarith

private lemma count_type1 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (L : Finset V) (r : ℕ) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : ↥L) :
    (Finset.univ.filter (fun q : Idx1 G L ord =>
      u ∈ evSupp G e L r ord lists (Sum.inl q))).card ≤ r := by
  let f : Idx1 G L ord → ↥L := fun q => if q.1.1 = u then q.1.2 else q.1.1
  have hmaps : ∀ q ∈ Finset.univ.filter (fun q : Idx1 G L ord =>
      u ∈ evSupp G e L r ord lists (Sum.inl q)),
      f q ∈ (Finset.univ : Finset ↥L).filter (fun w => G.Adj u.1 w.1) := by
    intro q hq
    have hu : u = q.1.1 ∨ u = q.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    by_cases h1 : q.1.1 = u
    · rw [if_pos h1, ← h1]; exact q.2.1
    · rw [if_neg h1]
      have h2 : q.1.2 = u := (hu.resolve_left (Ne.symm h1)).symm
      rw [← h2]; exact q.2.1.symm
  have hinj : Set.InjOn f (Finset.univ.filter (fun q : Idx1 G L ord =>
      u ∈ evSupp G e L r ord lists (Sum.inl q)) : Set (Idx1 G L ord)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hu₁ : u = q₁.1.1 ∨ u = q₁.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq₁).2
    have hu₂ : u = q₂.1.1 ∨ u = q₂.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq₂).2
    dsimp only [f] at heq
    apply Subtype.ext
    by_cases h1 : q₁.1.1 = u <;> by_cases h2 : q₂.1.1 = u
    · rw [if_pos h1, if_pos h2] at heq; exact Prod.ext (h1.trans h2.symm) heq
    · rw [if_pos h1, if_neg h2] at heq
      have hu2' : q₂.1.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      have hlt1 := q₁.2.2; have hlt2 := q₂.2.2
      rw [h1] at hlt1; rw [hu2', ← heq] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_pos h2] at heq
      have hu1' : q₁.1.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hlt1 := q₁.2.2; have hlt2 := q₂.2.2
      rw [hu1'] at hlt1; rw [h2, ← heq] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_neg h2] at heq
      have hu1' : q₁.1.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hu2' : q₂.1.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      exact Prod.ext heq (hu1'.trans hu2'.symm)
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (hsparse u.1)

private lemma count_type2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : ↥L) :
    (Finset.univ.filter (fun t : Idx2 G e L r ord lists =>
      u ∈ evSupp G e L r ord lists (Sum.inr t))).card ≤ 8 * r * (r - 1) := by
  have hm : 0 < 8 * r := by omega
  let Z_u : Finset V := Finset.univ.filter (fun z : V =>
    G.Adj z u.1 ∧ ∃ i : Fin (8 * r), lists u i = edgeLabel G e z u.1)
  have hZu_le : Z_u.card ≤ 8 * r := by
    let g : V → Fin (8 * r) := fun z =>
      if h : ∃ i : Fin (8 * r), lists u i = edgeLabel G e z u.1 then Classical.choose h else ⟨0, hm⟩
    have hginj : Set.InjOn g (Z_u : Set V) := by
      intro z₁ hz₁ z₂ hz₂ hgeq
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      dsimp only [g] at hgeq
      rw [dif_pos hz₁.2.2, dif_pos hz₂.2.2] at hgeq
      have h1 : edgeLabel G e z₁ u.1 = edgeLabel G e z₂ u.1 :=
        (Classical.choose_spec hz₁.2.2).symm.trans
          ((congrArg (lists u) hgeq).trans (Classical.choose_spec hz₂.2.2))
      exact edgeLabel_inj G e he u.1 z₁ z₂ hz₁.2.1.symm hz₂.2.1.symm
        ((edgeLabel_symm G e hz₁.2.1).symm.trans (h1.trans (edgeLabel_symm G e hz₂.2.1)))
    calc Z_u.card ≤ (Finset.univ : Finset (Fin (8 * r))).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      _ = 8 * r := by simp
  let B_u : Finset (V × ↥L) := Z_u.biUnion (fun z =>
    ((Finset.univ.filter (fun w : ↥L => G.Adj z w.1)).erase u).image (fun w => (z, w)))
  have hBu_le : B_u.card ≤ 8 * r * (r - 1) := by
    calc B_u.card
        ≤ ∑ z ∈ Z_u, (((Finset.univ.filter (fun w : ↥L => G.Adj z w.1)).erase u).image
            (fun w => (z, w))).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Z_u, ((Finset.univ.filter (fun w : ↥L => G.Adj z w.1)).erase u).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _z ∈ Z_u, (r - 1) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzu : u ∈ Finset.univ.filter (fun w : ↥L => G.Adj z w.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
          rw [Finset.card_erase_of_mem hzu]
          exact Nat.sub_le_sub_right (hsparse z) 1
      _ = Z_u.card * (r - 1) := by simp
      _ ≤ 8 * r * (r - 1) := Nat.mul_le_mul_right _ hZu_le
  let f : Idx2 G e L r ord lists → V × ↥L :=
    fun t => (t.1.1, if t.1.2.1 = u then t.1.2.2 else t.1.2.1)
  have hmaps : ∀ t ∈ Finset.univ.filter (fun t : Idx2 G e L r ord lists =>
      u ∈ evSupp G e L r ord lists (Sum.inr t)), f t ∈ B_u := by
    intro t ht
    have hu : u = t.1.2.1 ∨ u = t.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht).2
    have hne12 : t.1.2.1 ≠ t.1.2.2 := fun h => ne_of_lt t.2.2.2.1 (congrArg ord h)
    rw [Finset.mem_biUnion]
    refine ⟨t.1.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl
      · exact ⟨t.2.1, t.2.2.2.2.1⟩
      · exact ⟨t.2.2.1, t.2.2.2.2.2⟩
    · rw [Finset.mem_image]
      by_cases h1 : t.1.2.1 = u
      · refine ⟨t.1.2.2, Finset.mem_erase.mpr ⟨by rw [← h1]; exact hne12.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.2.1⟩⟩, ?_⟩
        simp [f, h1]
      · refine ⟨t.1.2.1, Finset.mem_erase.mpr ⟨h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.1⟩⟩, ?_⟩
        simp [f, h1]
  have hinj : Set.InjOn f (Finset.univ.filter (fun t : Idx2 G e L r ord lists =>
      u ∈ evSupp G e L r ord lists (Sum.inr t)) : Set (Idx2 G e L r ord lists)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hu₁ : u = t₁.1.2.1 ∨ u = t₁.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht₁).2
    have hu₂ : u = t₂.1.2.1 ∨ u = t₂.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht₂).2
    have hz : t₁.1.1 = t₂.1.1 := congrArg (Prod.fst : V × ↥L → V) heq
    have hw : (if t₁.1.2.1 = u then t₁.1.2.2 else t₁.1.2.1) =
        (if t₂.1.2.1 = u then t₂.1.2.2 else t₂.1.2.1) :=
      congrArg (Prod.snd : V × ↥L → ↥L) heq
    apply Subtype.ext
    by_cases h1 : t₁.1.2.1 = u <;> by_cases h2 : t₂.1.2.1 = u
    · rw [if_pos h1, if_pos h2] at hw
      exact Prod.ext hz (Prod.ext (h1.trans h2.symm) hw)
    · rw [if_pos h1, if_neg h2] at hw
      have hu2' : t₂.1.2.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      have hlt1 := t₁.2.2.2.1; have hlt2 := t₂.2.2.2.1
      rw [h1] at hlt1; rw [hu2', ← hw] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_pos h2] at hw
      have hu1' : t₁.1.2.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hlt1 := t₁.2.2.2.1; have hlt2 := t₂.2.2.2.1
      rw [hu1'] at hlt1; rw [h2, ← hw] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_neg h2] at hw
      have hu1' : t₁.1.2.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hu2' : t₂.1.2.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      exact Prod.ext hz (Prod.ext hw (hu1'.trans hu2'.symm))
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hBu_le

private lemma sum_clique_full {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : ↥L) :
    ∑ x ∈ Finset.univ.filter (fun x : Idx1 G L ord ⊕ Idx2 G e L r ord lists =>
        u ∈ evSupp G e L r ord lists x),
      evWeight G e L r ord lists x ≤ 1 - 1 / (2 * (r : ℚ)) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  let F1 := (Finset.univ.filter (fun q : Idx1 G L ord =>
    u ∈ evSupp G e L r ord lists (Sum.inl q))).image
      (Sum.inl : Idx1 G L ord → Idx1 G L ord ⊕ Idx2 G e L r ord lists)
  let F2 := (Finset.univ.filter (fun t : Idx2 G e L r ord lists =>
    u ∈ evSupp G e L r ord lists (Sum.inr t))).image
      (Sum.inr : Idx2 G e L r ord lists → Idx1 G L ord ⊕ Idx2 G e L r ord lists)
  have hunion : Finset.univ.filter (fun x : Idx1 G L ord ⊕ Idx2 G e L r ord lists =>
      u ∈ evSupp G e L r ord lists x) = F1 ∪ F2 := by
    ext x
    cases x with
    | inl q => simp [F1, F2]
    | inr t => simp [F1, F2]
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx2
    cases ht
  rw [hunion, Finset.sum_union hdisj12]
  have hS1 : ∑ x ∈ F1, evWeight G e L r ord lists x ≤ (r : ℚ) * (1 / (2 * (r : ℚ))) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp only [evWeight, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast count_type1 G e L r ord lists hsparse u) (by positivity)
  have hS2 : ∑ x ∈ F2, evWeight G e L r ord lists x ≤
      ((8 * r * (r - 1) : ℕ) : ℚ) * (1 / (16 * (r : ℚ) ^ 2)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp only [evWeight, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast count_type2 G e he L r hr ord lists hsparse u) (by positivity)
  have hrm1 : ((8 * r * (r - 1) : ℕ) : ℚ) = 8 * (r : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr]; push_cast; ring
  rw [hrm1] at hS2
  have halg : (r : ℚ) * (1 / (2 * (r : ℚ))) +
      8 * (r : ℚ) * ((r : ℚ) - 1) * (1 / (16 * (r : ℚ) ^ 2)) = 1 - 1 / (2 * (r : ℚ)) := by
    field_simp [hrQ.ne']; ring
  linarith

private lemma lll_cond_inl {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r)
    (q : Idx1 G L ord) :
    (((evSet G e L r ord lists (Sum.inl q)).card : ℚ) /
      (Fintype.card (↥L → Fin (8 * r)) : ℚ)) *
      (1 + evWeight G e L r ord lists (Sum.inl q)) *
      Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
        (N (evAdj G e L r ord lists) (Sum.inl q)) ≤
      evWeight G e L r ord lists (Sum.inl q) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hμ_nn : ∀ x, 0 ≤ evWeight G e L r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  let C₁ := (Finset.univ.filter (fun y => q.1.1 ∈ evSupp G e L r ord lists y)).erase (Sum.inl q)
  let C₂ := (Finset.univ.filter (fun y => q.1.2 ∈ evSupp G e L r ord lists y)).erase (Sum.inl q)
  have hcov : N (evAdj G e L r ord lists) (Sum.inl q) ⊆ C₁ ∪ C₂ := by
    intro y hy
    obtain ⟨hne, ⟨u, hu⟩⟩ := (Finset.mem_filter.mp hy).2
    have huq : u = q.1.1 ∨ u = q.1.2 := by simpa [evSupp] using (Finset.mem_inter.mp hu).1
    have huy : u ∈ evSupp G e L r ord lists y := (Finset.mem_inter.mp hu).2
    rw [Finset.mem_union]
    rcases huq with rfl | rfl
    · exact Or.inl (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩)
  have hC₁_clq : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → evAdj G e L r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨q.1.1, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2,
       (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩⟩⟩
  have hC₂_clq : ∀ a ∈ C₂, ∀ b ∈ C₂, a ≠ b → evAdj G e L r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨q.1.2, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2,
       (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩⟩⟩
  have hW_le := Wpoly_le_of_two_cliques hμ_nn hcov hC₁_clq hC₂_clq
  have herase_le : ∀ u : ↥L, u ∈ evSupp G e L r ord lists (Sum.inl q) →
      ∑ y ∈ (Finset.univ.filter (fun y => u ∈ evSupp G e L r ord lists y)).erase (Sum.inl q),
        evWeight G e L r ord lists y ≤ 1 - 1 / (r : ℚ) := by
    intro u hu
    have hmem : Sum.inl q ∈ Finset.univ.filter (fun y => u ∈ evSupp G e L r ord lists y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hsplit := Finset.add_sum_erase
      (Finset.univ.filter (fun y => u ∈ evSupp G e L r ord lists y))
      (evWeight G e L r ord lists) hmem
    have hfull := sum_clique_full G e he L r hr ord lists hsparse u
    have hμ0 : evWeight G e L r ord lists (Sum.inl q) = 1 / (2 * (r : ℚ)) := rfl
    have halg : (1 - 1 / (2 * (r : ℚ))) - 1 / (2 * (r : ℚ)) = 1 - 1 / (r : ℚ) := by
      field_simp [hrQ.ne']; ring
    linarith
  have hs1 : ∑ y ∈ C₁, evWeight G e L r ord lists y ≤ 1 - 1 / (r : ℚ) :=
    herase_le q.1.1 (by simp [evSupp])
  have hs2 : ∑ y ∈ C₂, evWeight G e L r ord lists y ≤ 1 - 1 / (r : ℚ) :=
    herase_le q.1.2 (by simp [evSupp])
  have hs2_nn : 0 ≤ 1 + ∑ y ∈ C₂, evWeight G e L r ord lists y := by
    linarith [Finset.sum_nonneg (s := C₂) (fun y _ => hμ_nn y)]
  have hW_num : Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
      (N (evAdj G e L r ord lists) (Sum.inl q)) ≤ (2 - 1 / (r : ℚ)) ^ 2 := by
    calc Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
          (N (evAdj G e L r ord lists) (Sum.inl q))
        ≤ (1 + ∑ y ∈ C₁, evWeight G e L r ord lists y) *
            (1 + ∑ y ∈ C₂, evWeight G e L r ord lists y) := hW_le
      _ ≤ (2 - 1 / (r : ℚ)) * (2 - 1 / (r : ℚ)) :=
          mul_le_mul (by linarith) (by linarith) hs2_nn
            (by linarith [show (1 : ℚ) / (r : ℚ) ≤ 1 from
              div_le_one_of_le₀ (by exact_mod_cast hr) hrQ.le])
      _ = (2 - 1 / (r : ℚ)) ^ 2 := by ring
  have hW_nn : 0 ≤ Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
      (N (evAdj G e L r ord lists) (Sum.inl q)) := (one_le_Wpoly hμ_nn _).trans' zero_le_one
  have h1μ_pos : 0 < 1 + evWeight G e L r ord lists (Sum.inl q) := by
    linarith [hμ_nn (Sum.inl q)]
  calc (((evSet G e L r ord lists (Sum.inl q)).card : ℚ) /
          (Fintype.card (↥L → Fin (8 * r)) : ℚ)) *
        (1 + evWeight G e L r ord lists (Sum.inl q)) *
        Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
          (N (evAdj G e L r ord lists) (Sum.inl q))
      ≤ (1 / (8 * (r : ℚ))) * (1 + 1 / (2 * (r : ℚ))) * (2 - 1 / (r : ℚ)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (prob_type1 G e L r hr ord lists q) h1μ_pos.le
        exact mul_le_mul h1 hW_num hW_nn (by positivity)
    _ ≤ 1 / (2 * (r : ℚ)) := by
        have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
        have hrm1 : 0 ≤ (r : ℚ) - 1 := by linarith
        have hdiff : 1 / (2 * (r : ℚ)) -
            (1 / (8 * (r : ℚ))) * (1 + 1 / (2 * (r : ℚ))) * (2 - 1 / (r : ℚ)) ^ 2 =
            (4 * (r : ℚ) ^ 2 + (r : ℚ) + ((r : ℚ) - 1)) / (16 * (r : ℚ) ^ 4) := by
          field_simp [hrQ.ne']; ring
        have hdiv : 0 ≤ (4 * (r : ℚ) ^ 2 + (r : ℚ) + ((r : ℚ) - 1)) / (16 * (r : ℚ) ^ 4) := by
          positivity
        linarith

private lemma lll_cond_inr {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (L : Finset V) (r : ℕ) (hr : 0 < r) (ord : ↥L ≃ Fin (Fintype.card ↥L))
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r)
    (t : Idx2 G e L r ord lists) :
    (((evSet G e L r ord lists (Sum.inr t)).card : ℚ) /
      (Fintype.card (↥L → Fin (8 * r)) : ℚ)) *
      (1 + evWeight G e L r ord lists (Sum.inr t)) *
      Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
        (N (evAdj G e L r ord lists) (Sum.inr t)) ≤
      evWeight G e L r ord lists (Sum.inr t) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hμ_nn : ∀ x, 0 ≤ evWeight G e L r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  let C₁ := Finset.univ.filter (fun y => t.1.2.1 ∈ evSupp G e L r ord lists y)
  let C₂ := Finset.univ.filter (fun y => t.1.2.2 ∈ evSupp G e L r ord lists y)
  have hcov : N (evAdj G e L r ord lists) (Sum.inr t) ⊆ C₁ ∪ C₂ := by
    intro y hy
    obtain ⟨_, ⟨u, hu⟩⟩ := (Finset.mem_filter.mp hy).2
    have hut : u = t.1.2.1 ∨ u = t.1.2.2 := by simpa [evSupp] using (Finset.mem_inter.mp hu).1
    have huy : u ∈ evSupp G e L r ord lists y := (Finset.mem_inter.mp hu).2
    rw [Finset.mem_union]
    rcases hut with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)
  have hC₁_clq : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → evAdj G e L r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨t.1.2.1, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩⟩
  have hC₂_clq : ∀ a ∈ C₂, ∀ b ∈ C₂, a ≠ b → evAdj G e L r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨t.1.2.2, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩⟩
  have hW_le := Wpoly_le_of_two_cliques hμ_nn hcov hC₁_clq hC₂_clq
  have hs1 := sum_clique_full G e he L r hr ord lists hsparse t.1.2.1
  have hs2 := sum_clique_full G e he L r hr ord lists hsparse t.1.2.2
  have hs2_nn : 0 ≤ 1 + ∑ y ∈ C₂, evWeight G e L r ord lists y := by
    linarith [Finset.sum_nonneg (s := C₂) (fun y _ => hμ_nn y)]
  have hW_num : Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
      (N (evAdj G e L r ord lists) (Sum.inr t)) ≤ (2 - 1 / (2 * (r : ℚ))) ^ 2 := by
    calc Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
          (N (evAdj G e L r ord lists) (Sum.inr t))
        ≤ (1 + ∑ y ∈ C₁, evWeight G e L r ord lists y) *
            (1 + ∑ y ∈ C₂, evWeight G e L r ord lists y) := hW_le
      _ ≤ (2 - 1 / (2 * (r : ℚ))) * (2 - 1 / (2 * (r : ℚ))) :=
          mul_le_mul (by linarith) (by linarith) hs2_nn
            (by have : 1 / (2 * (r : ℚ)) ≤ 1 := div_le_one_of_le₀
                  (by linarith [show (1 : ℚ) ≤ r by exact_mod_cast hr]) (by positivity)
                linarith)
      _ = (2 - 1 / (2 * (r : ℚ))) ^ 2 := by ring
  have hW_nn : 0 ≤ Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
      (N (evAdj G e L r ord lists) (Sum.inr t)) := (one_le_Wpoly hμ_nn _).trans' zero_le_one
  have h1μ_pos : 0 < 1 + evWeight G e L r ord lists (Sum.inr t) := by
    linarith [hμ_nn (Sum.inr t)]
  calc (((evSet G e L r ord lists (Sum.inr t)).card : ℚ) /
          (Fintype.card (↥L → Fin (8 * r)) : ℚ)) *
        (1 + evWeight G e L r ord lists (Sum.inr t)) *
        Wpoly (evAdj G e L r ord lists) (evWeight G e L r ord lists)
          (N (evAdj G e L r ord lists) (Sum.inr t))
      ≤ (1 / (64 * (r : ℚ) ^ 2)) * (1 + 1 / (16 * (r : ℚ) ^ 2)) *
          (2 - 1 / (2 * (r : ℚ))) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (prob_type2 G e L r hr ord lists t) h1μ_pos.le
        exact mul_le_mul h1 hW_num hW_nn (by positivity)
    _ ≤ 1 / (16 * (r : ℚ) ^ 2) := by
        have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
        have hrm1 : 0 ≤ (r : ℚ) - 1 := by linarith
        have hdiff : 1 / (16 * (r : ℚ) ^ 2) -
            (1 / (64 * (r : ℚ) ^ 2)) * (1 + 1 / (16 * (r : ℚ) ^ 2)) *
              (2 - 1 / (2 * (r : ℚ))) ^ 2 =
            (96 * (r : ℚ) ^ 3 + 32 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) + 7 * (r : ℚ) + ((r : ℚ) - 1)) /
              (4096 * (r : ℚ) ^ 6) := by
          field_simp [hrQ.ne']; ring
        have hdiv : 0 ≤ (96 * (r : ℚ) ^ 3 + 32 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) +
            7 * (r : ℚ) + ((r : ℚ) - 1)) / (4096 * (r : ℚ) ^ 6) := by
          positivity
        linarith

private lemma color_sparse_layer {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (L : Finset V) (r : ℕ) (hr : 0 < r)
    (lists : ↥L → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r) :
    ∃ ω : ↥L → Fin (8 * r),
      (∀ u v : ↥L, G.Adj u.1 v.1 → lists u (ω u) ≠ lists v (ω v)) ∧
      (∀ z : V, (L.filter (fun w => G.Adj z w ∧
        ∃ hw : w ∈ L, lists ⟨w, hw⟩ (ω ⟨w, hw⟩) = edgeLabel G e z w)).card ≤ 1) := by
  let ord : ↥L ≃ Fin (Fintype.card ↥L) := Fintype.equivFin ↥L
  have hΩpos : 0 < Fintype.card (↥L → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hadj_symm : ∀ a b, evAdj G e L r ord lists a b → evAdj G e L r ord lists b a :=
    fun a b ⟨hne, hcap⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hadj_irrefl : ∀ a, ¬ evAdj G e L r ord lists a a := fun a ⟨hne, _⟩ => hne rfl
  have hμ_nn : ∀ x, 0 ≤ evWeight G e L r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  obtain ⟨ω, hω⟩ : ∃ ω : ↥L → Fin (8 * r),
      ∀ x : Idx1 G L ord ⊕ Idx2 G e L r ord lists, ω ∉ evSet G e L r ord lists x := by
    refine clique_aware_lll hΩpos hadj_symm hadj_irrefl
      (evSet G e L r ord lists) (evWeight G e L r ord lists) hμ_nn ?_ ?_
    · intro i S hdisj
      have h := evSet_dep_cond G e L r hr ord lists i S (by convert hdisj)
      convert h
    · intro x
      cases x with
      | inl q => convert lll_cond_inl G e he L r hr ord lists hsparse q
      | inr t => convert lll_cond_inr G e he L r hr ord lists hsparse t
  refine ⟨ω, ?_, ?_⟩
  · intro u v huv
    have hne : u ≠ v := fun h => G.ne_of_adj huv (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne (ord.injective.ne hne) with hlt | hgt
    · have hnot := hω (Sum.inl ⟨(u, v), huv, hlt⟩)
      simpa [evSet] using hnot
    · have hnot := hω (Sum.inl ⟨(v, u), huv.symm, hgt⟩)
      intro heq
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
  · intro z
    rw [Finset.card_le_one_iff]
    intro w₁ w₂ h1 h2
    by_contra hne
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨hw₁, hval₁⟩ := h1.2.2
    obtain ⟨hw₂, hval₂⟩ := h2.2.2
    have hneL : (⟨w₁, hw₁⟩ : ↥L) ≠ ⟨w₂, hw₂⟩ := fun h => hne (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne (ord.injective.ne hneL) with hlt | hgt
    · let t : Idx2 G e L r ord lists := ⟨(z, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩), h1.2.1, h2.2.1, hlt,
        ⟨ω ⟨w₁, hw₁⟩, hval₁⟩, ⟨ω ⟨w₂, hw₂⟩, hval₂⟩⟩
      exact hω (Sum.inr t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval₁, hval₂⟩)
    · let t : Idx2 G e L r ord lists := ⟨(z, ⟨w₂, hw₂⟩, ⟨w₁, hw₁⟩), h2.2.1, h1.2.1, hgt,
        ⟨ω ⟨w₂, hw₂⟩, hval₂⟩, ⟨ω ⟨w₁, hw₁⟩, hval₁⟩⟩
      exact hω (Sum.inr t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval₂, hval₁⟩)

end LayerCompletion

section MainProof

private theorem main_H2 :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2.H2 := by
  intro k B hk
  refine ⟨5000000 * k ^ 4, 32 * k + 1, ?_⟩
  intro V _ _ G _ d hd hreg e he U f hf_proper hf_rej hslack
  let M : ℕ := 32 * k
  let r : ℕ := d / (8 * k)
  have hr : 0 < r := by
    dsimp [r]
    have h1 : 8 * k ≤ d := by
      have hk1 : k ≤ k ^ 4 := Nat.le_self_pow (by omega) k
      nlinarith
    exact Nat.div_pos h1 (by omega)
  have h8r_le : 8 * r ≤ d / k := by
    dsimp [r]
    have hmul : 8 * (d / (8 * k)) * k ≤ d := by
      have : (d / (8 * k)) * (8 * k) ≤ d := Nat.div_mul_le_self d (8 * k)
      linarith
    exact Nat.le_div_iff_mul_le hk |>.mpr hmul
  obtain ⟨c, hc⟩ := exists_sparse_partition G hk hd hreg U
  let rem : ℕ → Finset V := fun n => U.filter (fun v => ∃ hv : v ∈ U, n ≤ (c ⟨v, hv⟩).1)
  have hrem_sub : ∀ n, rem n ⊆ U := fun n => Finset.filter_subset _ U
  have hind : ∀ n, n ≤ M →
      ∃ g : V → Fin (d + 1),
        (∀ x ∉ U, g x = f x) ∧
        (∀ x ∉ rem n, ∀ y ∉ rem n, G.Adj x y → g x ≠ g y) ∧
        (∀ z : V, ((G.neighborFinset z).filter (fun w =>
          w ∈ U \ rem n ∧ g w = edgeLabel G e z w)).card ≤ n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hrem0 : rem 0 = U := by
        ext v; simp [rem]
      refine ⟨f, fun _ _ => rfl, ?_, ?_⟩
      · rw [hrem0]; exact hf_proper
      · intro z; rw [hrem0, Finset.sdiff_self]; simp
    | succ n ih =>
      intro hnM
      obtain ⟨g, hg_ext, hg_proper, hg_rej⟩ := ih (Nat.le_of_succ_le hnM)
      let j : Fin M := ⟨n, hnM⟩
      let L : Finset V := U.filter (fun v => ∃ hv : v ∈ U, c ⟨v, hv⟩ = j)
      have hL_sub_rem : L ⊆ rem n := by
        intro v hv
        obtain ⟨hvU, hv', hcv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvU, hv', by rw [hcv]⟩
      have hL_disj : Disjoint L (rem (n + 1)) := by
        rw [Finset.disjoint_left]
        intro v hvL hvR
        obtain ⟨_, hv₁, hcv⟩ := Finset.mem_filter.mp hvL
        obtain ⟨_, hv₂, hge⟩ := Finset.mem_filter.mp hvR
        have : (c ⟨v, hv₁⟩).1 = n := congrArg Fin.val hcv
        omega
      have hrem_split : ∀ v, v ∉ rem (n + 1) ↔ v ∉ rem n ∨ v ∈ L := by
        intro v
        simp only [rem, L, Finset.mem_filter]
        constructor
        · intro h
          by_cases hvU : v ∈ U
          · have hlt : (c ⟨v, hvU⟩).1 < n + 1 := by
              by_contra hge
              exact h ⟨hvU, hvU, by omega⟩
            by_cases hlt' : (c ⟨v, hvU⟩).1 < n
            · left; rintro ⟨_, _, hge⟩; omega
            · right; exact ⟨hvU, hvU, Fin.ext (show (c ⟨v, hvU⟩).1 = n by omega)⟩
          · left; rintro ⟨h', _⟩; exact hvU h'
        · rintro (h | ⟨hvU, _, hcv⟩) ⟨hvU', _, hge⟩
          · exact h ⟨hvU', hvU', Nat.le_of_succ_le hge⟩
          · have : (c ⟨v, hvU⟩).1 = n := congrArg Fin.val hcv
            omega
      have hsparse_L : ∀ z : V, ((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)).card ≤ r := by
        intro z
        let emb : ↥L → ↥U := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).1⟩
        have hmaps : ∀ u ∈ (Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1),
            emb u ∈ (Finset.univ : Finset ↥U).filter (fun u => G.Adj z u.1 ∧ c u = j) := by
          intro u hu
          have hadj := (Finset.mem_filter.mp hu).2
          obtain ⟨_, _, hcu⟩ := Finset.mem_filter.mp u.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hcu⟩
        have hinj : Set.InjOn emb
            (((Finset.univ : Finset ↥L).filter (fun u => G.Adj z u.1)) : Set ↥L) := by
          intro u₁ _ u₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : ↥U → V) h)
        exact (Finset.card_le_card_of_injOn emb hmaps hinj).trans (hc z j)
      have havail_card : ∀ u : ↥L,
          8 * r ≤ (Finset.univ.filter (fun a : Fin (d + 1) =>
            ∀ y ∉ rem n, G.Adj u.1 y → a ≠ g y)).card := by
        intro u
        have huU : u.1 ∈ U := (Finset.mem_filter.mp u.2).1
        let A_U := Finset.univ.filter (fun a : Fin (d + 1) => ∀ y ∉ U, G.Adj u.1 y → a ≠ f y)
        let A_n := Finset.univ.filter (fun a : Fin (d + 1) => ∀ y ∉ rem n, G.Adj u.1 y → a ≠ g y)
        have hdiff_sub : A_U \ A_n ⊆ ((G.neighborFinset u.1) ∩ U).image g := by
          intro a ha
          rw [Finset.mem_sdiff] at ha
          have haU : ∀ y ∉ U, G.Adj u.1 y → a ≠ f y := (Finset.mem_filter.mp ha.1).2
          have hnot : ¬ ∀ y ∉ rem n, G.Adj u.1 y → a ≠ g y := fun h =>
            ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          push Not at hnot
          obtain ⟨y, hy_not_rem, huy, rfl⟩ := hnot
          have hyU : y ∈ U := by
            by_contra hy_notU
            exact haU y hy_notU huy (hg_ext y hy_notU)
          exact Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset u.1 y).mpr huy, hyU⟩, rfl⟩
        have hdiff_le : (A_U \ A_n).card ≤ ((G.neighborFinset u.1) ∩ U).card :=
          (Finset.card_le_card hdiff_sub).trans Finset.card_image_le
        have hA_U_sub : A_U.card ≤ A_n.card + (A_U \ A_n).card := by
          have : A_U ⊆ A_n ∪ (A_U \ A_n) := fun x hx => by
            by_cases hx' : x ∈ A_n
            · exact Finset.mem_union_left _ hx'
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
          exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have hslack_u : d ≤ k * (A_U.card - ((G.neighborFinset u.1) ∩ U).card) := hslack u.1 huU
        have hdiv_le : d / k ≤ A_U.card - ((G.neighborFinset u.1) ∩ U).card :=
          Nat.div_le_of_le_mul hslack_u
        change 8 * r ≤ A_n.card
        omega
      have hex_emb : ∀ u : ↥L, Nonempty (Fin (8 * r) ↪
          ↥(Finset.univ.filter (fun a : Fin (d + 1) => ∀ y ∉ rem n, G.Adj u.1 y → a ≠ g y))) := by
        intro u
        apply Function.Embedding.nonempty_of_card_le
        simpa only [Fintype.card_fin, Fintype.card_coe] using havail_card u
      let lists : ↥L → Fin (8 * r) ↪ Fin (d + 1) :=
        fun u => (hex_emb u).some.trans (Function.Embedding.subtype _)
      have hlists_avail : ∀ (u : ↥L) (i : Fin (8 * r)) (y : V),
          y ∉ rem n → G.Adj u.1 y → lists u i ≠ g y := by
        intro u i y hy huy
        exact (Finset.mem_filter.mp ((hex_emb u).some i).2).2 y hy huy
      obtain ⟨ω, hω_proper, hω_rej⟩ := color_sparse_layer G e he L r hr lists hsparse_L
      let g' : V → Fin (d + 1) := fun v =>
        if h : v ∈ L then lists ⟨v, h⟩ (ω ⟨v, h⟩) else g v
      refine ⟨g', ?_, ?_, ?_⟩
      · intro x hxU
        have hxL : x ∉ L := fun h => hxU (hrem_sub n (hL_sub_rem h))
        simp [g', hxL, hg_ext x hxU]
      · intro x hx y hy hxy
        rw [hrem_split] at hx hy
        rcases hx with hx_old | hxL <;> rcases hy with hy_old | hyL
        · have hx' : x ∉ L := fun h => hx_old (hL_sub_rem h)
          have hy' : y ∉ L := fun h => hy_old (hL_sub_rem h)
          simp only [g', dif_neg hx', dif_neg hy']
          exact hg_proper x hx_old y hy_old hxy
        · have hx' : x ∉ L := fun h => hx_old (hL_sub_rem h)
          simp only [g', dif_neg hx', dif_pos hyL]
          exact (hlists_avail ⟨y, hyL⟩ (ω ⟨y, hyL⟩) x hx_old hxy.symm).symm
        · have hy' : y ∉ L := fun h => hy_old (hL_sub_rem h)
          simp only [g', dif_pos hxL, dif_neg hy']
          exact hlists_avail ⟨x, hxL⟩ (ω ⟨x, hxL⟩) y hy_old hxy
        · simp only [g', dif_pos hxL, dif_pos hyL]
          exact hω_proper ⟨x, hxL⟩ ⟨y, hyL⟩ hxy
      · intro z
        let S_old := (G.neighborFinset z).filter (fun w =>
          w ∈ U \ rem n ∧ g w = edgeLabel G e z w)
        let S_new := L.filter (fun w => G.Adj z w ∧
          ∃ hw : w ∈ L, lists ⟨w, hw⟩ (ω ⟨w, hw⟩) = edgeLabel G e z w)
        have hsub : (G.neighborFinset z).filter (fun w =>
            w ∈ U \ rem (n + 1) ∧ g' w = edgeLabel G e z w) ⊆ S_old ∪ S_new := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hwN, ⟨hwU_sdiff, hgw⟩⟩ := hw
          rw [Finset.mem_sdiff] at hwU_sdiff
          rcases (hrem_split w).mp hwU_sdiff.2 with hw_not_rem | hwL
          · have hw_notL : w ∉ L := fun h => hw_not_rem (hL_sub_rem h)
            simp only [g', dif_neg hw_notL] at hgw
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨hwN, Finset.mem_sdiff.mpr ⟨hwU_sdiff.1, hw_not_rem⟩, hgw⟩)
          · simp only [g', dif_pos hwL] at hgw
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hwL, (G.mem_neighborFinset z w).mp hwN, hwL, hgw⟩)
        calc ((G.neighborFinset z).filter (fun w =>
                w ∈ U \ rem (n + 1) ∧ g' w = edgeLabel G e z w)).card
            ≤ (S_old ∪ S_new).card := Finset.card_le_card hsub
          _ ≤ S_old.card + S_new.card := Finset.card_union_le _ _
          _ ≤ n + 1 := Nat.add_le_add (hg_rej z) (hω_rej z)
  obtain ⟨g, hg_ext, hg_proper, hg_rej⟩ := hind M le_rfl
  have hremM : rem M = ∅ := by
    ext v
    simp only [rem, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
    intro _ hvU hge
    exact absurd hge (not_le_of_gt (c ⟨v, hvU⟩).2)
  refine ⟨∅, Finset.empty_subset U, g, hg_ext, ?_, ?_, 1, by omega, ?_, ?_⟩
  · intro x _ y _ hxy
    exact hg_proper x (by rw [hremM]; simp) y (by rw [hremM]; simp) hxy
  · intro u
    let S_old : Set (Sym2 V) :=
      {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, v ∉ U ∧ f v = e ⟨a, ha⟩}
    let S_self : Set (Sym2 V) :=
      {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, g u = e ⟨a, ha⟩}
    let T_U : Finset V :=
      (G.neighborFinset u).filter (fun w => w ∈ U ∧ g w = edgeLabel G e u w)
    let S_new : Set (Sym2 V) := (T_U.image (fun w => s(u, w)) : Set (Sym2 V))
    have hsub : {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
        ∃ v ∈ a, v ∉ (∅ : Finset V) ∧ g v = e ⟨a, ha⟩} ⊆ (S_old ∪ S_self) ∪ S_new := by
      rintro a ⟨hu, ha, v, hv, _, hgv⟩
      by_cases hvu : v = u
      · subst hvu
        exact Or.inl (Or.inr ⟨hu, ha, hgv⟩)
      · by_cases hvU : v ∈ U
        · obtain rfl := (Sym2.mem_and_mem_iff hvu).mp ⟨hv, hu⟩
          have huv : G.Adj u v := (G.mem_edgeSet.mp ha).symm
          have hlab : edgeLabel G e u v = e ⟨s(v, u), ha⟩ := by
            simp only [edgeLabel, dif_pos huv]
            congr 1; exact Subtype.ext Sym2.eq_swap
          refine Or.inr ?_
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨v, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvU,
            hgv.trans hlab.symm⟩, Sym2.eq_swap⟩
        · exact Or.inl (Or.inl ⟨hu, ha, v, hv, hvU, (hg_ext v hvU).symm.trans hgv⟩)
    have hself_le : S_self.ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite S_self)).mpr
      rintro a ⟨hu, ha, hea⟩ b ⟨hv, hb, heb⟩
      by_contra hab
      exact he ⟨_, ha⟩ ⟨_, hb⟩ (fun eq => hab (congrArg Subtype.val eq))
        ⟨u, hu, hv⟩ (hea.symm.trans heb)
    have hnew_le : S_new.ncard ≤ M := by
      have hTU_eq : T_U = (G.neighborFinset u).filter (fun w =>
          w ∈ U \ rem M ∧ g w = edgeLabel G e u w) := by
        rw [hremM, Finset.sdiff_empty]
      calc S_new.ncard
          = (T_U.image (fun w => s(u, w))).card := Set.ncard_coe_finset _
        _ ≤ T_U.card := Finset.card_image_le
        _ ≤ M := hTU_eq ▸ hg_rej u
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_union_le (S_old ∪ S_self) S_new
    have h3 := Set.ncard_union_le S_old S_self
    have hold : S_old.ncard ≤ B := hf_rej u
    omega
  · intro u; simp
  · intro x hx; simp at hx

end MainProof

end TotalColoringR2H2R2H2Proof

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2.H2 :=
  TotalColoringR2H2R2H2Proof.main_H2
