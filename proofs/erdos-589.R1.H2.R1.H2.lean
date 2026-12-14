import OMAReductions.R_erdos_589_R1_H2_R1
import Mathlib

-- Step erdos-589.R1.H2.R1.H2: hypothesis H2 of reduction erdos-589.R1.H2.R1
-- Credit: @amtamaddon
-- H2 := ∀ ε : ℝ, 0 < ε → (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε))

/-!
# erdos-589.R1.H2.R1.H2: the Balogh-Solymosi upper bound g(n) = O(n^(5/6+eps))

Proof of the published theorem of J. Balogh and J. Solymosi, On the number of points in general
position in the plane, Discrete Analysis 2018:16 (arXiv:1704.05089), Theorem 2.1, following their
argument: the 3-uniform hypergraph of collinear triples in the grid [n]^3, supersaturation by
averaging over a family of parallel lines (here: directions (a,b,c) in [1,A]^3 with gcd(a,b)=1
instead of prime directions), iterated hypergraph containers, a p-random subset of the grid with one
point deleted from every collinear 4-set, and a generic linear projection to the plane.

Reused merged code (copied, since a proof file may import only Mathlib and its reduction):
the hypergraph container lemma `Erdos59C4.Containers.cover` and its section, copied unchanged from
proofs/Erdos59.erdos_59.variants.c4.lean (PR 53005 by @nickbryanmiller). The fingerprint count
used here (`fp_card`) is new and sharper than the one in that file.

Parameters: n = q^(6M), containers shrink from q^(18M) to q^(16M+3) in 2M-3 rounds, sampling
probability q^-(6M+1), largest general-position subset below q^(10M+4) among more than
q^(12M-1)/2 points; M = max 2 (ceil (1/eps)) gives (10M+4)/(12M-1) <= 5/6 + eps.
Formalization: claude-opus-5-5 for @amtamaddon.
-/

section
open Finset

namespace Erdos59C4.Containers

abbrev Family (V : Type*) := Finset (Finset V)

variable {V : Type*} [DecidableEq V]

def valid (U : Finset V) (r : ℕ) (H : Family V) : Prop :=
  (∀ E ∈ H, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ r) ∧
  ∀ E ∈ H, ∀ F ∈ H, E ⊆ F → E = F

def independent (H : Family V) (I : Finset V) : Prop := ∀ E ∈ H, ¬E ⊆ I

def covers (H K : Family V) : Prop := ∀ E ∈ K, ∃ F ∈ H, F ⊆ E

theorem covers_trans {H K L : Family V} (h : covers H K) (h' : covers K L) : covers H L := by
  intro E hE
  obtain ⟨F, hF, hFE⟩ := h' E hE
  obtain ⟨D, hD, hDF⟩ := h F hF
  exact ⟨D, hD, hDF.trans hFE⟩

def ofRank (H : Family V) (s : ℕ) : Family V := H.filter (fun E ↦ E.card = s)

def belowRank (H : Family V) (r : ℕ) : Family V := H.filter (fun E ↦ E.card < r)

def atLeastTwo (H : Family V) : Family V := H.filter (fun E ↦ 2 ≤ E.card)

def above (H : Family V) (L : Finset V) : Family V := H.filter (fun E ↦ L ⊆ E)

def rankedAbove (H : Family V) (s : ℕ) (L : Finset V) : Family V := above (ofRank H s) L

def restriction (H : Family V) (U : Finset V) : Family V := H.filter (fun E ↦ E ⊆ U)

def weight (p : ℝ) (H : Family V) : ℝ := ∑ E ∈ H, p ^ E.card

def link (H : Family V) (s : ℕ) (L : Finset V) : Family V :=
  (rankedAbove H s L).image (fun E ↦ E \ L)

def linkWeight (p : ℝ) (H : Family V) (s : ℕ) (L : Finset V) : ℝ :=
  ((rankedAbove H s L).card : ℝ) * p ^ (s - L.card)

noncomputable def threshold (r : ℕ) : ℝ := 1 / (4 * (r : ℝ))

def availableVertices (U : Finset V) (H : Family V) : Finset V :=
  U.filter (fun v ↦ {v} ∉ H)

def coverClosure (U : Finset V) (H : Family V) : Family V :=
  U.powerset.filter (fun E ↦ ∃ F ∈ H, F ⊆ E)

def survives (F : Family V) (E : Finset V) : Prop := ∀ S ∈ F, ¬S ⊆ E

noncomputable def replace (H F : Family V) : Family V := by
  classical
  exact H.filter (survives F) ∪ F

theorem mem_ofRank {H : Family V} {s : ℕ} {E : Finset V} :
    E ∈ ofRank H s ↔ E ∈ H ∧ E.card = s := by simp [ofRank]

theorem mem_belowRank {H : Family V} {s : ℕ} {E : Finset V} :
    E ∈ belowRank H s ↔ E ∈ H ∧ E.card < s := by simp [belowRank]

theorem mem_above {H : Family V} {E L : Finset V} :
    E ∈ above H L ↔ E ∈ H ∧ L ⊆ E := by simp [above]

theorem mem_rankedAbove {H : Family V} {s : ℕ} {E L : Finset V} :
    E ∈ rankedAbove H s L ↔ E ∈ H ∧ E.card = s ∧ L ⊆ E := by
  simp [rankedAbove, mem_above, mem_ofRank, and_assoc]

theorem mem_atLeastTwo {H : Family V} {E : Finset V} :
    E ∈ atLeastTwo H ↔ E ∈ H ∧ 2 ≤ E.card := by simp [atLeastTwo]

theorem mem_link {H : Family V} {s : ℕ} {L F : Finset V} :
    F ∈ link H s L ↔ ∃ E ∈ H, E.card = s ∧ L ⊆ E ∧ E \ L = F := by
  simp [link, mem_rankedAbove, and_assoc]

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (H : Family V) : 0 ≤ weight p H :=
  Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hp _)

theorem weight_mono {p : ℝ} (hp : 0 ≤ p) {H K : Family V} (h : H ⊆ K) :
    weight p H ≤ weight p K :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ pow_nonneg hp _)

theorem weight_union_le {p : ℝ} (hp : 0 ≤ p) (H K : Family V) :
    weight p (H ∪ K) ≤ weight p H + weight p K := by
  rw [weight, weight, weight, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hp _))

theorem weight_uniform {p : ℝ} {H : Family V} {s : ℕ} (h : ∀ E ∈ H, E.card = s) :
    weight p H = (H.card : ℝ) * p ^ s := by
  unfold weight
  rw [Finset.sum_congr rfl (fun E hE ↦ by rw [h E hE])]
  simp

theorem diff_injOn (L : Finset V) {H : Family V} (h : ∀ E ∈ H, L ⊆ E) :
    Set.InjOn (fun E : Finset V ↦ E \ L) (H : Set (Finset V)) := by
  intro E hE F hF he
  change E \ L = F \ L at he
  rw [← Finset.sdiff_union_of_subset (h E hE), ← Finset.sdiff_union_of_subset (h F hF), he]

theorem link_uniform {H : Family V} {s : ℕ} {L E : Finset V} (h : E ∈ link H s L) :
    E.card = s - L.card := by
  obtain ⟨F, _, hF, hL, rfl⟩ := mem_link.mp h
  rw [Finset.card_sdiff_of_subset hL, hF]

theorem link_disjoint_base {H : Family V} {s : ℕ} {L E : Finset V} (h : E ∈ link H s L) :
    Disjoint E L := by
  obtain ⟨F, _, _, _, rfl⟩ := mem_link.mp h
  exact Finset.sdiff_disjoint

theorem card_link {H : Family V} {s : ℕ} {L : Finset V} :
    (link H s L).card = (rankedAbove H s L).card := by
  exact Finset.card_image_of_injOn (diff_injOn L (fun _ h ↦ (mem_rankedAbove.mp h).2.2))

theorem weight_link {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V} :
    weight p (link H s L) = linkWeight p H s L := by
  rw [weight_uniform (fun _ h ↦ link_uniform h), card_link]
  rfl

theorem linkWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (H : Family V) (s : ℕ) (L : Finset V) :
    0 ≤ linkWeight p H s L := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)

theorem linkWeight_mono {p : ℝ} (hp : 0 ≤ p) {H K : Family V} (h : H ⊆ K)
    (s : ℕ) (L : Finset V) : linkWeight p H s L ≤ linkWeight p K s L := by
  unfold linkWeight
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
  exact_mod_cast Finset.card_le_card (fun E hE ↦
    mem_rankedAbove.mpr ⟨h (mem_rankedAbove.mp hE).1, (mem_rankedAbove.mp hE).2⟩)

theorem rankedAbove_union (H K : Family V) (s : ℕ) (L : Finset V) :
    rankedAbove (H ∪ K) s L = rankedAbove H s L ∪ rankedAbove K s L := by
  ext E
  simp only [mem_rankedAbove, Finset.mem_union]
  tauto

theorem linkWeight_union_le {p : ℝ} (hp : 0 ≤ p) (H K : Family V) (s : ℕ) (L : Finset V) :
    linkWeight p (H ∪ K) s L ≤ linkWeight p H s L + linkWeight p K s L := by
  unfold linkWeight
  rw [rankedAbove_union, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
  exact_mod_cast Finset.card_union_le (s := rankedAbove H s L) (t := rankedAbove K s L)

theorem linkWeight_eq_zero_of_empty {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V}
    (h : ¬ (rankedAbove H s L).Nonempty) : linkWeight p H s L = 0 := by
  rw [linkWeight, Finset.not_nonempty_iff_eq_empty.mp h]
  simp

theorem linkWeight_eq_zero_of_rank_ne {p : ℝ} {H : Family V} {s u : ℕ} {L : Finset V}
    (hu : ∀ E ∈ H, E.card = u) (hne : u ≠ s) : linkWeight p H s L = 0 := by
  apply linkWeight_eq_zero_of_empty
  rintro ⟨E, hE⟩
  obtain ⟨hEH, hEs, _⟩ := mem_rankedAbove.mp hE
  exact hne ((hu E hEH).symm.trans hEs)

theorem link_subsets {U : Finset V} {H : Family V} {s : ℕ} {L : Finset V}
    (h : ∀ E ∈ H, E ⊆ U) : ∀ F ∈ link H s L, F ⊆ U := by
  intro F hF
  obtain ⟨E, hE, _, _, rfl⟩ := mem_link.mp hF
  exact Finset.sdiff_subset.trans (h E hE)

theorem nested_linkWeight {p : ℝ} {H : Family V} {s : ℕ} {L X : Finset V}
    (hdis : Disjoint L X) :
    linkWeight p (link H s L) (s - L.card) X = linkWeight p H s (L ∪ X) := by
  classical
  have h :
      rankedAbove (link H s L) (s - L.card) X =
        (rankedAbove H s (L ∪ X)).image (fun E ↦ E \ L) := by
    ext E
    constructor
    · intro hE
      obtain ⟨hE, _, hx⟩ := mem_rankedAbove.mp hE
      obtain ⟨F, hFH, hFs, hLF, rfl⟩ := mem_link.mp hE
      exact Finset.mem_image.mpr ⟨F,
        mem_rankedAbove.mpr ⟨hFH, hFs, Finset.union_subset hLF (hx.trans Finset.sdiff_subset)⟩, rfl⟩
    · intro hE
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hFH, hFs, hLF⟩ := mem_rankedAbove.mp hF
      have hL : L ⊆ F := Finset.subset_union_left.trans hLF
      refine mem_rankedAbove.mpr ⟨mem_link.mpr ⟨F, hFH, hFs, hL, rfl⟩, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hL, hFs]
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨hLF (Finset.mem_union_right _ hx),
          fun hLx ↦ Finset.disjoint_left.mp hdis hLx hx⟩
  rw [linkWeight, linkWeight, h, Finset.card_image_of_injOn]
  · rw [Finset.card_union_of_disjoint hdis, Nat.sub_sub]
  · exact diff_injOn L (fun _ h ↦ Finset.subset_union_left.trans (mem_rankedAbove.mp h).2.2)

theorem nested_linkWeight_eq_zero_of_not_disjoint {p : ℝ} {H : Family V} {s u : ℕ}
    {L X : Finset V} (h : ¬Disjoint L X) :
    linkWeight p (link H s L) u X = 0 := by
  apply linkWeight_eq_zero_of_empty
  rintro ⟨E, hE⟩
  obtain ⟨hE, _, hXE⟩ := mem_rankedAbove.mp hE
  exact h (((link_disjoint_base hE).mono_left hXE).symm)

theorem mem_replace {H F : Family V} {E : Finset V} :
    E ∈ replace H F ↔ (E ∈ H ∧ survives F E) ∨ E ∈ F := by
  classical
  simp [replace]

theorem replace_subset_union (H F : Family V) : replace H F ⊆ H ∪ F := by
  intro E hE
  exact Finset.mem_union.mpr ((mem_replace.mp hE).imp And.left id)

theorem replace_covers (H F : Family V) : covers (replace H F) H := by
  classical
  intro E hE
  by_cases h : ∃ B ∈ F, B ⊆ E
  · obtain ⟨B, hB, hBE⟩ := h
    exact ⟨B, mem_replace.mpr (Or.inr hB), hBE⟩
  · exact ⟨E, mem_replace.mpr (Or.inl ⟨hE, fun B hB hBE ↦ h ⟨B, hB, hBE⟩⟩), le_rfl⟩

theorem replace_independent {H F : Family V} {I : Finset V}
    (hH : independent H I) (hF : independent F I) : independent (replace H F) I := by
  intro E hE
  rcases mem_replace.mp hE with ⟨hE, _⟩ | hE
  · exact hH E hE
  · exact hF E hE

theorem replace_valid {H F : Family V} {U : Finset V} {r s : ℕ}
    (hH : valid U r H) (hs : 0 < s) (hsr : s ≤ r)
    (hF : ∀ E ∈ F, E.card = s ∧ ∃ B ∈ H, E ⊂ B) :
    valid U r (replace H F) := by
  have hBound : ∀ E ∈ F, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ r := by
    intro E hE
    obtain ⟨hEc, B, hBH, hEB⟩ := hF E hE
    exact ⟨hEB.le.trans (hH.1 B hBH).1, Finset.card_pos.mp (hEc ▸ hs), hEc ▸ hsr⟩
  constructor
  · intro E hE
    rcases mem_replace.mp hE with ⟨hE, _⟩ | hE
    · exact hH.1 E hE
    · exact hBound E hE
  · intro E hE B hB hEB
    rcases mem_replace.mp hE with ⟨hEH, hsurvE⟩ | hEF <;>
      rcases mem_replace.mp hB with ⟨hBH, hsurvB⟩ | hBF
    · exact hH.2 E hEH B hBH hEB
    · obtain ⟨_, C, hC, hBC⟩ := hF B hBF
      have he := hH.2 E hEH C hC (hEB.trans hBC.le)
      exact (hBC.not_ge (he ▸ hEB)).elim
    · exact (hsurvB E hEF hEB).elim
    · apply Finset.eq_of_subset_of_card_le hEB
      rw [(hF B hBF).1, (hF E hEF).1]

theorem new_edges_not_covered {H F : Family V} {U : Finset V} {r : ℕ}
    (hH : valid U r H) (hF : ∀ E ∈ F, ∃ B ∈ H, E ⊂ B)
    {E : Finset V} (hE : E ∈ F) : ∀ B ∈ H, ¬B ⊆ E := by
  intro B hB hBE
  obtain ⟨A, hA, hEA⟩ := hF E hE
  have he := hH.2 B hB A hA (hBE.trans hEA.le)
  exact hEA.not_ge (he ▸ hBE)

theorem coverClosure_lt_replace {H F : Family V} {U : Finset V} {r : ℕ}
    (hH : valid U r H) (hF : ∀ E ∈ F, ∃ B ∈ H, E ⊂ B) (hn : F.Nonempty) :
    (coverClosure U H).card < (coverClosure U (replace H F)).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro E hE
    obtain ⟨hEU, B, hBH, hBE⟩ := Finset.mem_filter.mp hE
    obtain ⟨A, hA, hAB⟩ := replace_covers H F B hBH
    exact Finset.mem_filter.mpr ⟨hEU, A, hA, hAB.trans hBE⟩
  · intro he
    obtain ⟨E, hE⟩ := hn
    obtain ⟨B, hB, hEB⟩ := hF E hE
    have hEU := hEB.le.trans (hH.1 B hB).1
    have hC : E ∈ coverClosure U (replace H F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEU, E, mem_replace.mpr (Or.inr hE), le_rfl⟩
    obtain ⟨_, A, hA, hAE⟩ := Finset.mem_filter.mp (he.symm ▸ hC)
    exact new_edges_not_covered hH hF hE A hA hAE

theorem weight_biUnion_le {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (A : Finset ι)
    (B : ι → Family V) : weight p (A.biUnion B) ≤ ∑ i ∈ A, weight p (B i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | insert i A hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (weight_union_le hp _ _).trans (add_le_add_right ih _)

theorem weight_rankedAbove {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V}
    (h : L.card ≤ s) :
    weight p (rankedAbove H s L) = p ^ L.card * linkWeight p H s L := by
  rw [weight_uniform (fun _ hE ↦ (mem_rankedAbove.mp hE).2.1), linkWeight, mul_left_comm,
    ← pow_add, Nat.add_sub_of_le h]

theorem available_of_nonsingleton {U : Finset V} {r : ℕ} {H : Family V} {E : Finset V}
    (hH : valid U r H) (hE : E ∈ atLeastTwo H) : E ⊆ availableVertices U H := by
  intro v hv
  obtain ⟨hEH, hcard⟩ := mem_atLeastTwo.mp hE
  refine Finset.mem_filter.mpr ⟨(hH.1 E hEH).1 hv, ?_⟩
  intro hs
  have he := hH.2 {v} hs E hEH (Finset.singleton_subset_iff.mpr hv)
  rw [← he, Finset.card_singleton] at hcard
  omega

def terminal (p : ℝ) (U : Finset V) (H : Family V) : Prop :=
  weight p (atLeastTwo H) ≤ p * ((availableVertices U H).card : ℝ)

def linkBound (p : ℝ) (r : ℕ) (H : Family V) : Prop :=
  ∀ s < r, ∀ L : Finset V, L.Nonempty → L.card < s →
    linkWeight p H s L ≤ 2 * threshold r

def isCandidate (p : ℝ) (r : ℕ) (H : Family V) (s : ℕ) (L : Finset V) : Prop :=
  L.Nonempty ∧ L.card < s ∧ threshold r ≤ linkWeight p H s L

structure Choice (p : ℝ) (r : ℕ) (H : Family V) where
  rank : ℕ
  base : Finset V
  rank_le : rank ≤ r
  candidate : isCandidate p r H rank base
  smaller : ∀ u < rank, ∀ X : Finset V, ¬isCandidate p r H u X
  larger : ∀ X : Finset V, base.card < X.card → ¬isCandidate p r H rank X

theorem threshold_pos {r : ℕ} (hr : 0 < r) : 0 < threshold r :=
  one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hr))

theorem real_mul_threshold {r : ℕ} (hr : 0 < r) : (r : ℝ) * threshold r = 1 / 4 := by
  have hn : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
  unfold threshold
  field_simp

theorem candidate_has_edge {p : ℝ} {r s : ℕ} {H : Family V} {L : Finset V}
    (hr : 0 < r) (h : isCandidate p r H s L) : (rankedAbove H s L).Nonempty := by
  by_contra hn
  exact (not_le_of_gt (threshold_pos hr)) (linkWeight_eq_zero_of_empty hn ▸ h.2.2)

theorem exists_candidate {p : ℝ} {U : Finset V} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : valid U r H) (h : ¬terminal p U H) :
    ∃ s ≤ r, ∃ L : Finset V, isCandidate p r H s L := by
  classical
  by_contra! hn
  have hcover : atLeastTwo H ⊆ (availableVertices U H).biUnion (fun v ↦
      (Finset.Icc 2 r).biUnion (fun s ↦ rankedAbove H s {v})) := by
    intro E hE
    obtain ⟨hEH, hc⟩ := mem_atLeastTwo.mp hE
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    exact Finset.mem_biUnion.mpr ⟨v, available_of_nonsingleton hH hE hv,
      Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hc, (hH.1 E hEH).2.2⟩,
        mem_rankedAbove.mpr ⟨hEH, rfl, Finset.singleton_subset_iff.mpr hv⟩⟩⟩
  have hc : ((Finset.Icc 2 r).card : ℝ) ≤ r := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : r + 1 - 2 ≤ r)
  have hper (v : V) : ∑ s ∈ Finset.Icc 2 r, weight p (rankedAbove H s {v}) ≤ p := by
    calc
      _ ≤ ∑ _s ∈ Finset.Icc 2 r, p * threshold r := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hs₂, hsr⟩ := Finset.mem_Icc.mp hs
        rw [weight_rankedAbove (by simpa using (by omega : 1 ≤ s)), Finset.card_singleton, pow_one]
        refine mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ?_)) hp
        intro hbad
        exact hn s hsr {v} ⟨Finset.singleton_nonempty _, by simpa using (by omega : 1 < s), hbad⟩
      _ = ((Finset.Icc 2 r).card : ℝ) * (p * threshold r) := by simp
      _ ≤ (r : ℝ) * (p * threshold r) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hp (threshold_pos hr).le)
      _ ≤ p := by
        rw [mul_left_comm, real_mul_threshold hr]
        linarith
  apply h
  calc
    _ ≤ weight p _ := weight_mono hp hcover
    _ ≤ ∑ v ∈ availableVertices U H, weight p ((Finset.Icc 2 r).biUnion
      (fun s ↦ rankedAbove H s {v})) := weight_biUnion_le hp _ _
    _ ≤ ∑ _v ∈ availableVertices U H, p := Finset.sum_le_sum (fun v _ ↦
      (weight_biUnion_le hp _ _).trans (hper v))
    _ = _ := by simp [mul_comm]

noncomputable def choose {p : ℝ} {U : Finset V} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : valid U r H) (h : ¬terminal p U H) :
    Choice p r H := by
  classical
  let Q : ℕ → Prop := fun s ↦ ∃ L : Finset V, isCandidate p r H s L
  have hex := exists_candidate hp hr hH h
  let s := Classical.choose hex
  have hsr := (Classical.choose_spec hex).1
  have hs := (Classical.choose_spec hex).2
  have hQ : ∃ s, Q s := ⟨s, hs⟩
  let rank := Nat.find hQ
  have candidate_in_ground (X : Finset V) (hX : isCandidate p r H rank X) : X ⊆ U := by
    obtain ⟨E, hE⟩ := candidate_has_edge hr hX
    have he := mem_rankedAbove.mp hE
    exact he.2.2.trans (hH.1 E he.1).1
  let A := U.powerset.filter (isCandidate p r H rank)
  have hA : A.Nonempty := by
    obtain ⟨X, hX⟩ := Nat.find_spec hQ
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (candidate_in_ground X hX), hX⟩⟩
  let L := Classical.choose (Finset.exists_max_image A Finset.card hA)
  have hL := Classical.choose_spec (Finset.exists_max_image A Finset.card hA)
  refine ⟨rank, L, (Nat.find_min' hQ (m := s) hs).trans hsr, (Finset.mem_filter.mp hL.1).2, ?_, ?_⟩
  · intro u hu X hX
    exact Nat.find_min hQ hu ⟨X, hX⟩
  · intro X hX hCand
    exact (not_le_of_gt hX) (hL.2 X (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (candidate_in_ground X hCand), hCand⟩))

noncomputable def Choice.added {p : ℝ} {r : ℕ} {H : Family V}
    (ch : Choice p r H) (I : Finset V) : Family V :=
  if ch.base ⊆ I then link H ch.rank ch.base else {ch.base}

theorem Choice.added_spec {p : ℝ} {r : ℕ} {H : Family V} (hr : 0 < r)
    (ch : Choice p r H) (I : Finset V) (hI : independent H I) :
    ∃ u, 0 < u ∧ u < ch.rank ∧ (ch.added I).Nonempty ∧ independent (ch.added I) I ∧
      ∀ E ∈ ch.added I, E.card = u ∧ ∃ B ∈ H, E ⊂ B := by
  classical
  obtain ⟨hn, hsmall, _⟩ := ch.candidate
  have hbase := Finset.card_pos.mpr hn
  have hex := candidate_has_edge hr ch.candidate
  unfold Choice.added
  split
  · rename_i hL
    refine ⟨ch.rank - ch.base.card, by omega, by omega, hex.image _, ?_, ?_⟩
    · intro E hE hEI
      obtain ⟨B, hB, _, hLB, he⟩ := mem_link.mp hE
      apply hI B hB
      rw [← Finset.sdiff_union_of_subset hLB, he]
      exact Finset.union_subset hEI hL
    · intro E hE
      refine ⟨link_uniform hE, ?_⟩
      obtain ⟨B, hB, hBc, _, rfl⟩ := mem_link.mp hE
      refine ⟨B, hB, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩⟩
      intro he
      have hc := link_uniform hE
      rw [he, hBc] at hc
      omega
  · rename_i hL
    refine ⟨ch.base.card, hbase, hsmall, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro E hE
      simpa only [Finset.mem_singleton.mp hE] using hL
    · intro E hE
      obtain rfl := Finset.mem_singleton.mp hE
      obtain ⟨B, hB⟩ := hex
      obtain ⟨hBH, hBc, hLB⟩ := mem_rankedAbove.mp hB
      refine ⟨rfl, B, hBH, Finset.ssubset_iff_subset_ne.mpr ⟨hLB, ?_⟩⟩
      intro he
      rw [he, hBc] at hsmall
      exact Nat.lt_irrefl _ hsmall

theorem Choice.added_choice_bound {p : ℝ} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r) (ch : Choice p r H) (I : Finset V)
    {s : ℕ} {X : Finset V} (hX : X.Nonempty) (hc : X.card < s) :
    linkWeight p (ch.added I) s X ≤ threshold r := by
  classical
  unfold Choice.added
  split
  · by_cases hs : s = ch.rank - ch.base.card
    · subst s
      by_cases hd : Disjoint ch.base X
      · rw [nested_linkWeight hd]
        apply le_of_lt
        apply lt_of_not_ge
        intro hbad
        have hx := Finset.card_pos.mpr hX
        have hlarge : ch.base.card < (ch.base ∪ X).card := by
          rw [Finset.card_union_of_disjoint hd]
          omega
        have hsmall : (ch.base ∪ X).card < ch.rank := by
          rw [Finset.card_union_of_disjoint hd]
          omega
        exact ch.larger _ hlarge ⟨ch.candidate.1.mono Finset.subset_union_left, hsmall, hbad⟩
      · rw [nested_linkWeight_eq_zero_of_not_disjoint hd]
        exact (threshold_pos hr).le
    · rw [linkWeight_eq_zero_of_rank_ne (fun _ h ↦ link_uniform h) (Ne.symm hs)]
      exact (threshold_pos hr).le
  · have hLe : ((rankedAbove {ch.base} s X).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (rankedAbove {ch.base} s X).card ≤ 1 from
        (Finset.card_le_card (fun E hE ↦ (mem_rankedAbove.mp hE).1)).trans_eq (Finset.card_singleton _))
    have h1 : p ≤ 1 := by
      have hrc : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpr := threshold_pos hr
      nlinarith [real_mul_threshold hr, mul_nonneg (sub_nonneg.mpr hrc) hpr.le]
    unfold linkWeight
    have hsub : 1 ≤ s - X.card := by omega
    calc
      _ ≤ 1 * p ^ (s - X.card) := mul_le_mul_of_nonneg_right hLe (pow_nonneg hp _)
      _ ≤ p := by simpa using pow_le_pow_of_le_one hp h1 hsub
      _ ≤ _ := hp'

theorem Choice.replace_linkBound {p : ℝ} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r) (ch : Choice p r H) (I : Finset V)
    (hI : independent H I) (h : linkBound p r H) :
    linkBound p r (replace H (ch.added I)) := by
  obtain ⟨u, _, hu, _, _, hUniform⟩ := ch.added_spec hr I hI
  intro s hs X hX hXs
  refine (linkWeight_mono hp (replace_subset_union _ _) _ _).trans
    ((linkWeight_union_le hp _ _ _ _).trans ?_)
  by_cases hsu : s = u
  · have hOld : linkWeight p H s X ≤ threshold r := by
      refine le_of_lt (lt_of_not_ge fun hbad ↦ ?_)
      exact ch.smaller s (hsu ▸ hu) X ⟨hX, hXs, hbad⟩
    linarith [ch.added_choice_bound hp hp' hr I hX hXs]
  · rw [linkWeight_eq_zero_of_rank_ne (fun E hE ↦ (hUniform E hE).1) (Ne.symm hsu), add_zero]
    exact h s hs X hX hXs

theorem above_belowRank_bound {p : ℝ} {r : ℕ} {H : Family V} {E : Finset V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : linkBound p r H) (hE : E.Nonempty)
    (hProper : ∀ B ∈ H, E ⊆ B → E.card < B.card) :
    weight p (above (belowRank H r) E) ≤ p ^ E.card / 2 := by
  classical
  let R := (Finset.range r).filter (fun s ↦ E.card < s)
  have hCover : above (belowRank H r) E ⊆ R.biUnion (fun s ↦ rankedAbove H s E) := by
    intro B hB
    obtain ⟨hB, hEB⟩ := mem_above.mp hB
    obtain ⟨hBH, hBr⟩ := mem_belowRank.mp hB
    exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hBr, hProper B hBH hEB⟩, mem_rankedAbove.mpr ⟨hBH, rfl, hEB⟩⟩
  have hcard : (R.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range r)
  have hper (s : ℕ) (hs : s ∈ R) :
      weight p (rankedAbove H s E) ≤ p ^ E.card * (2 * threshold r) := by
    obtain ⟨hsr, hXs⟩ := Finset.mem_filter.mp hs
    rw [weight_rankedAbove (le_of_lt hXs)]
    exact mul_le_mul_of_nonneg_left (hH s (Finset.mem_range.mp hsr) E hE hXs) (pow_nonneg hp _)
  calc
    _ ≤ weight p (R.biUnion (fun s ↦ rankedAbove H s E)) := weight_mono hp hCover
    _ ≤ ∑ s ∈ R, weight p (rankedAbove H s E) := weight_biUnion_le hp _ _
    _ ≤ ∑ _s ∈ R, p ^ E.card * (2 * threshold r) := Finset.sum_le_sum hper
    _ = (R.card : ℝ) * (p ^ E.card * (2 * threshold r)) := by simp
    _ ≤ (r : ℝ) * (p ^ E.card * (2 * threshold r)) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (pow_nonneg hp _) (mul_nonneg (by norm_num) (threshold_pos hr).le))
    _ = _ := by linear_combination p ^ E.card * 2 * real_mul_threshold hr

theorem replace_weight_gain {p : ℝ} {U : Finset V} {r u : ℕ} {H F : Family V}
    (hp : 0 ≤ p) (hH : valid U r H) (hBound : linkBound p r H)
    (hu : 0 < u) (hur : u < r)
    (hF : ∀ E ∈ F, E.card = u ∧ ∃ B ∈ H, E ⊂ B) :
    weight p (belowRank H r) + weight p F / 2 ≤ weight p (belowRank (replace H F) r) := by
  classical
  let remain := (belowRank H r).filter (survives F)
  let removed := (belowRank H r).filter (fun E ↦ ¬survives F E)
  have hNew (E : Finset V) (hE : E ∈ F) := new_edges_not_covered hH (fun B hB ↦ (hF B hB).2) hE
  have hOld : weight p remain + weight p removed = weight p (belowRank H r) := by
    exact Finset.sum_filter_add_sum_filter_not (belowRank H r) (survives F) _
  have heq : belowRank (replace H F) r = remain ∪ F := by
    ext E
    simp only [mem_belowRank, mem_replace, Finset.mem_union, remain, Finset.mem_filter]
    by_cases hEF : E ∈ F
    · have he : E.card < r := ((hF E hEF).1).trans_lt hur
      simp [hEF, he]
    · simp only [hEF, or_false]
      tauto
  have hdis : Disjoint remain F := Finset.disjoint_left.mpr (fun E hE hEF ↦
    (Finset.mem_filter.mp hE).2 E hEF le_rfl)
  have hCover : removed ⊆ F.biUnion (fun E ↦ above (belowRank H r) E) := by
    intro B hB
    obtain ⟨hB, hn⟩ := Finset.mem_filter.mp hB
    simp only [survives, not_forall, not_not] at hn
    obtain ⟨E, hE, hEB⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨E, hE, mem_above.mpr ⟨hB, hEB⟩⟩
  have hRemoved : weight p removed ≤ weight p F / 2 := by
    calc
      _ ≤ weight p (F.biUnion (fun E ↦ above (belowRank H r) E)) := weight_mono hp hCover
      _ ≤ ∑ E ∈ F, weight p (above (belowRank H r) E) := weight_biUnion_le hp _ _
      _ ≤ ∑ E ∈ F, p ^ E.card / 2 := by
        apply Finset.sum_le_sum
        intro E hE
        refine above_belowRank_bound hp (by omega) hBound (Finset.card_pos.mp ((hF E hE).1 ▸ hu))
          (fun B hB hEB ↦ ?_)
        refine lt_of_not_ge (fun hle ↦ hNew E hE B hB ?_)
        exact (Finset.eq_of_subset_of_card_le hEB hle).ge
      _ = _ := by rw [weight, Finset.sum_div]
  have hUnion : weight p (remain ∪ F) = weight p remain + weight p F := Finset.sum_union hdis
  rw [heq, hUnion]
  linarith

noncomputable def run {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    (U : Finset V) : ℕ → Family V → Finset V → Family V
  | 0, H, _ => H
  | fuel + 1, H, I => by
    classical
    exact if hT : terminal p U H then H
      else if hH : valid U r H then
        run hp hr U fuel (replace H ((choose hp hr hH hT).added I)) I
      else H

theorem run_terminal {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    {U : Finset V} {H : Family V} (I : Finset V) (fuel : ℕ) (hT : terminal p U H) :
    run hp hr U fuel H I = H := by
  cases fuel <;> simp [run, hT]

theorem run_step {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    {U : Finset V} {H : Family V} (I : Finset V) (fuel : ℕ) (hH : valid U r H)
    (hT : ¬terminal p U H) :
    run hp hr U (fuel + 1) H I = run hp hr U fuel (replace H ((choose hp hr hH hT).added I)) I := by
  simp [run, hH, hT]

structure RunSpec {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r) (U : Finset V)
    (fuel : ℕ) (H : Family V) (I S : Finset V) : Prop where
  recorded : S ⊆ I
  valid_final : valid U r (run hp hr U fuel H I)
  terminal_final : terminal p U (run hp hr U fuel H I)
  independent_final : independent (run hp hr U fuel H I) I
  covers_initial : covers (run hp hr U fuel H I) H
  budget : weight p (belowRank H r) + (threshold r / (2 * (r : ℝ))) * (S.card : ℝ) ≤
    weight p (belowRank (run hp hr U fuel H I) r)
  replay : ∀ J, S ⊆ J → J ⊆ I → run hp hr U fuel H J = run hp hr U fuel H I

theorem exists_runSpec {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r)
    (U : Finset V) (fuel : ℕ) (H : Family V) (I : Finset V)
    (hFuel : U.powerset.card ≤ (coverClosure U H).card + fuel)
    (hH : valid U r H) (hBound : linkBound p r H) (hI : independent H I) :
    ∃ S : Finset V, RunSpec hp hr U fuel H I S := by
  induction fuel generalizing H with
  | zero =>
      have hT : terminal p U H := by
        by_contra hNT
        let ch := choose hp hr hH hNT
        obtain ⟨u, _, _, hn, _, hf⟩ := ch.added_spec hr I hI
        have hlt := coverClosure_lt_replace hH (fun E hE ↦ (hf E hE).2) hn
        have hUpper : (coverClosure U (replace H (ch.added I))).card ≤ U.powerset.card :=
          Finset.card_filter_le _ _
        omega
      exact ⟨∅, ⟨Finset.empty_subset I, hH, hT, hI, (fun E hE ↦ ⟨E, hE, le_rfl⟩),
        by simp [run], fun _ _ _ ↦ rfl⟩⟩
  | succ fuel ih =>
      by_cases hT : terminal p U H
      · refine ⟨∅, ⟨Finset.empty_subset I, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simpa only [run_terminal hp hr I _ hT] using hH
        · simpa only [run_terminal hp hr I _ hT] using hT
        · simpa only [run_terminal hp hr I _ hT] using hI
        · rw [run_terminal hp hr I _ hT]
          exact fun E hE ↦ ⟨E, hE, le_rfl⟩
        · simp [run_terminal hp hr I _ hT]
        · intro J _ _
          rw [run_terminal hp hr J _ hT, run_terminal hp hr I _ hT]
      · classical
        let ch := choose hp hr hH hT
        let F := ch.added I
        let K := replace H F
        obtain ⟨u, hu, hur, hn, hInd, hEdges⟩ := ch.added_spec hr I hI
        have hlt : (coverClosure U H).card < (coverClosure U K).card :=
          coverClosure_lt_replace hH (fun E hE ↦ (hEdges E hE).2) hn
        have hu' : u < r := hur.trans_le ch.rank_le
        obtain ⟨S, hS⟩ := ih K (by omega)
          (replace_valid hH hu hu'.le hEdges) (ch.replace_linkBound hp hp' hr I hI hBound)
          (replace_independent hI hInd)
        have hrw : run hp hr U (fuel + 1) H I = run hp hr U fuel K I :=
          run_step hp hr I fuel hH hT
        let B := if ch.base ⊆ I then ch.base else ∅
        have hBI : B ⊆ I := by dsimp [B]; split <;> simp_all
        have hGain := replace_weight_gain hp hH hBound hu hu' hEdges
        let a := threshold r / (2 * (r : ℝ))
        have ha : 0 ≤ a := div_nonneg (threshold_pos hr).le (by positivity)
        have hGain' : a * (B.card : ℝ) ≤ weight p F / 2 := by
          dsimp only [B]
          split
          · rename_i hbase
            have hc : (ch.base.card : ℝ) ≤ (r : ℝ) :=
              Nat.cast_le.mpr (ch.candidate.2.1.le.trans ch.rank_le)
            have hF : weight p F = linkWeight p H ch.rank ch.base := by
              simp [F, Choice.added, hbase, weight_link]
            rw [hF]
            have hScale : a * (r : ℝ) = threshold r / 2 := by
              have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
              dsimp [a]
              field_simp
            exact ((mul_le_mul_of_nonneg_left hc ha).trans_eq hScale).trans
              (div_le_div_of_nonneg_right ch.candidate.2.2 (by norm_num))
          · simpa using div_nonneg (weight_nonneg hp F) (by norm_num : (0 : ℝ) ≤ 2)
        refine ⟨B ∪ S, ⟨Finset.union_subset hBI hS.recorded, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [hrw]; exact hS.valid_final
        · rw [hrw]; exact hS.terminal_final
        · rw [hrw]; exact hS.independent_final
        · rw [hrw]; exact covers_trans hS.covers_initial (replace_covers H F)
        · rw [hrw]
          have hCard : ((B ∪ S).card : ℝ) ≤ (B.card : ℝ) + (S.card : ℝ) := by
            exact_mod_cast Finset.card_union_le (s := B) (t := S)
          have hsBudget := hS.budget
          change weight p (belowRank K r) + a * (S.card : ℝ) ≤ _ at hsBudget
          have hc := mul_le_mul_of_nonneg_left hCard ha
          rw [mul_add] at hc
          change weight p (belowRank H r) + a * ((B ∪ S).card : ℝ) ≤ _
          change _ ≤ weight p (belowRank K r) at hGain
          linarith
        · intro J hJ hJI
          have hBJ : B ⊆ J := Finset.subset_union_left.trans hJ
          have hSJ : S ⊆ J := Finset.subset_union_right.trans hJ
          have heq : ch.added J = F := by
            by_cases hL : ch.base ⊆ I
            · have he : ch.base ⊆ J := by simpa [B, hL] using hBJ
              simp [F, Choice.added, hL, he]
            · have he : ¬ch.base ⊆ J := fun hsub ↦ hL (hsub.trans hJI)
              simp [F, Choice.added, hL, he]
          rw [run_step hp hr J fuel hH hT]
          change run hp hr U fuel (replace H (ch.added J)) J = _
          rw [heq, hrw]
          exact hS.replay J hSJ hJI

theorem terminal_weight_le {p : ℝ} {r : ℕ} {U : Finset V} {H : Family V}
    (hp : 0 ≤ p) (hH : valid U r H) (hT : terminal p U H) :
    weight p H ≤ p * (U.card : ℝ) := by
  classical
  let A := U.filter (fun v ↦ {v} ∈ H)
  have hparts : H = ofRank H 1 ∪ atLeastTwo H := by
    ext E
    simp only [Finset.mem_union, mem_ofRank, mem_atLeastTwo]
    constructor
    · intro hE
      have hc := Finset.card_pos.mpr (hH.1 E hE).2.1
      by_cases h : E.card = 1
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr ⟨hE, by omega⟩
    · exact fun h ↦ h.elim And.left And.left
  have hsingle : ofRank H 1 = A.image (fun x ↦ {x}) := by
    ext E
    constructor
    · intro hE
      obtain ⟨hEH, he⟩ := mem_ofRank.mp hE
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨(hH.1 {v} hEH).1 (Finset.mem_singleton_self v), hEH⟩, rfl⟩
    · intro hE
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hE
      exact mem_ofRank.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.card_singleton v⟩
  have hcard : (ofRank H 1).card = A.card := by
    rw [hsingle, Finset.card_image_of_injective]
    exact Finset.singleton_injective
  have hcardU : A.card + (availableVertices U H).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  calc
    _ ≤ weight p (ofRank H 1) + weight p (atLeastTwo H) := by
      conv_lhs => rw [hparts]
      exact weight_union_le hp _ _
    _ ≤ (A.card : ℝ) * p + p * ((availableVertices U H).card : ℝ) := by
      rw [weight_uniform (fun _ hE ↦ (mem_ofRank.mp hE).2), hcard, pow_one]
      exact add_le_add_right hT _
    _ = _ := by
      have hc : (A.card : ℝ) + ((availableVertices U H).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hcardU
      linear_combination p * hc

theorem terminal_restriction_card {p D : ℝ} {r : ℕ} {U : Finset V} {H K : Family V}
    (hp : 0 < p) (hD : 0 ≤ D) (hValid : valid U r K) (hT : terminal p U K) (hC : covers K H)
    (hCodes : ∀ L ⊆ U, 2 ≤ L.card → L.card ≤ r →
      ((above H L).card : ℝ) ≤ D * p ^ (L.card - 1)) :
    ((restriction H (availableVertices U K)).card : ℝ) ≤ D * (U.card : ℝ) := by
  classical
  let C := availableVertices U K
  have hCov : restriction H C ⊆ (atLeastTwo K).biUnion (above H) := by
    intro E hE
    obtain ⟨hEH, hEC⟩ := Finset.mem_filter.mp hE
    obtain ⟨L, hL, hLE⟩ := hC E hEH
    have hcard : 2 ≤ L.card := by
      have hn := Finset.card_pos.mpr (hValid.1 L hL).2.1
      by_contra! h
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : L.card = 1)
      exact (Finset.mem_filter.mp (hEC (hLE (Finset.mem_singleton_self v)))).2 hL
    exact Finset.mem_biUnion.mpr ⟨L, mem_atLeastTwo.mpr ⟨hL, hcard⟩,
      mem_above.mpr ⟨hEH, hLE⟩⟩
  have hCt : (C.card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  calc
    _ ≤ (((atLeastTwo K).biUnion (above H)).card : ℝ) := by exact_mod_cast Finset.card_le_card hCov
    _ ≤ ∑ L ∈ atLeastTwo K, ((above H L).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := atLeastTwo K) (t := above H)
    _ ≤ ∑ L ∈ atLeastTwo K, (D / p) * p ^ L.card := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hLK, hcard⟩ := mem_atLeastTwo.mp hL
      obtain ⟨hLU, _, hLr⟩ := hValid.1 L hLK
      refine (hCodes L hLU hcard hLr).trans_eq ?_
      conv_rhs => rw [show L.card = (L.card - 1) + 1 by omega, pow_succ]
      field_simp
    _ = (D / p) * weight p (atLeastTwo K) := by rw [weight, Finset.mul_sum]
    _ ≤ (D / p) * (p * (C.card : ℝ)) := mul_le_mul_of_nonneg_left hT (div_nonneg hD hp.le)
    _ = D * (C.card : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hCt hD

noncomputable def fingerprints (p : ℝ) (r : ℕ) (U : Finset V) : Family V := by
  classical
  exact U.powerset.filter (fun S ↦ (S.card : ℝ) ≤ 8 * (r : ℝ) ^ 2 * p * (U.card : ℝ))

theorem cover {p D : ℝ} {r : ℕ} {U : Finset V} {H : Family V}
    (hp : 0 < p) (hp' : p ≤ threshold r) (hr : 0 < r) (hD : 0 ≤ D)
    (hU : ∀ E ∈ H, E ⊆ U ∧ E.card = r)
    (hCodes : ∀ L ⊆ U, 2 ≤ L.card → L.card ≤ r →
      ((above H L).card : ℝ) ≤ D * p ^ (L.card - 1)) :
    ∃ K : Family V, K.card ≤ (fingerprints p r U).card ∧
      (∀ C ∈ K, C ⊆ U ∧ ((restriction H C).card : ℝ) ≤ D * (U.card : ℝ)) ∧
      ∀ I ⊆ U, independent H I → ∃ C ∈ K, I ⊆ C := by
  classical
  let fuel := U.powerset.card
  let f (S : Finset V) := availableVertices U (run hp.le hr U fuel H S)
  let K := ((fingerprints p r U).image f).filter (fun C ↦ ((restriction H C).card : ℝ) ≤ D * (U.card : ℝ))
  have hValid : valid U r H := by
    refine ⟨fun E hE ↦ ⟨(hU E hE).1, Finset.card_pos.mp ((hU E hE).2 ▸ hr), (hU E hE).2.le⟩, ?_⟩
    intro E hE B hB hEB
    exact Finset.eq_of_subset_of_card_le hEB ((hU B hB).2.trans (hU E hE).2.symm).le
  have hBound : linkBound p r H := by
    intro s hs L _ _
    rw [linkWeight_eq_zero_of_rank_ne (fun E hE ↦ (hU E hE).2) (ne_of_gt hs)]
    exact mul_nonneg (by norm_num) (threshold_pos hr).le
  refine ⟨K, (Finset.card_filter_le _ _).trans Finset.card_image_le, ?_, ?_⟩
  · intro C hC
    obtain ⟨hC, hbound⟩ := Finset.mem_filter.mp hC
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.filter_subset _ _, hbound⟩
  · intro I hIU hI
    obtain ⟨S, hS⟩ := exists_runSpec hp.le hp' hr U fuel H I
      (Nat.le_add_left _ _) hValid hBound hI
    let B := run hp.le hr U fuel H I
    have hF : S ∈ fingerprints p r U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS.recorded.trans hIU), ?_⟩
      have hbud := hS.budget
      have hweight : weight p (belowRank B r) ≤ p * (U.card : ℝ) :=
        (weight_mono hp.le (Finset.filter_subset _ _)).trans
          (terminal_weight_le hp.le hS.valid_final hS.terminal_final)
      have hle : (threshold r / (2 * (r : ℝ))) * (S.card : ℝ) ≤ p * (U.card : ℝ) := by
        linarith only [hbud, hweight, weight_nonneg hp.le (belowRank H r)]
      have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
      have hcoef : threshold r / (2 * (r : ℝ)) = (8 * (r : ℝ) ^ 2)⁻¹ := by
        unfold threshold
        field_simp
        <;> ring
      rw [hcoef, ← div_eq_inv_mul] at hle
      have hh := (div_le_iff₀ (by positivity : 0 < 8 * (r : ℝ) ^ 2)).mp hle
      simpa only [mul_comm (p * (U.card : ℝ)), mul_assoc] using hh
    have hreplay : f S = availableVertices U B := congrArg (availableVertices U) (hS.replay S le_rfl hS.recorded)
    have hC : f S ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hF, rfl⟩, by
      rw [hreplay]
      exact terminal_restriction_card hp hD hS.valid_final hS.terminal_final hS.covers_initial hCodes⟩
    refine ⟨f S, hC, ?_⟩
    rw [hreplay]
    intro v hv
    exact Finset.mem_filter.mpr ⟨hIU hv, fun hh ↦ hS.independent_final {v} hh (Finset.singleton_subset_iff.mpr hv)⟩

theorem sum_powerset_weight (x : ℝ) (U : Finset V) :
    (∑ S ∈ U.powerset, x ^ S.card) = (1 + x) ^ U.card := by
  simpa [Finset.prod_const, add_comm] using
    (Finset.prod_add (s := U) (f := fun _ ↦ x) (g := fun _ ↦ (1 : ℝ))).symm

theorem fingerprints_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ) (U : Finset V) :
    ((fingerprints p r U).card : ℝ) ≤
      Real.exp ((1 + 64 * (r : ℝ) ^ 2) * ((U.card : ℝ) * p ^ (7 / 8 : ℝ))) := by
  classical
  let B := 8 * (r : ℝ) ^ 2 * p * (U.card : ℝ)
  have hsum : ((fingerprints p r U).card : ℝ) * p ^ B ≤ (1 + p) ^ U.card := by
    calc
      _ = ∑ _S ∈ fingerprints p r U, p ^ B := by simp
      _ ≤ ∑ S ∈ fingerprints p r U, p ^ S.card := by
        apply Finset.sum_le_sum
        intro S hS
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp hp' (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ U.powerset, p ^ S.card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ ↦ pow_nonneg hp.le _)
      _ = _ := sum_powerset_weight p U
  have hlog1 : Real.log (1 + p) ≤ p := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p)
  have hlogp : p * (-Real.log p) ≤ 8 * p ^ (7 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div (show 0 ≤ p⁻¹ from inv_nonneg.mpr hp.le)
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [Real.log_inv, Real.inv_rpow hp.le] at h
    calc
      _ ≤ p * ((p ^ (1 / 8 : ℝ))⁻¹ / (1 / 8)) := mul_le_mul_of_nonneg_left h hp.le
      _ = 8 * p ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_neg hp.le]
        calc
          _ = (p ^ (1 : ℝ) * p ^ (-(1 / 8) : ℝ)) / (1 / 8) := by rw [Real.rpow_one, mul_div_assoc]
          _ = _ := by rw [← Real.rpow_add hp]; norm_num <;> ring
  refine ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hsum).trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < 1 + p),
    Real.rpow_def_of_pos hp, ← Real.exp_sub, Real.exp_le_exp]
  have hp78 : p ≤ p ^ (7 / 8 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one p]
    exact Real.rpow_le_rpow_of_exponent_ge hp hp' (by norm_num)
  calc
    _ = Real.log (1 + p) * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (p * (-Real.log p)) := by dsimp [B]; ring
    _ ≤ p * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (8 * p ^ (7 / 8 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right hlog1 (by positivity)) (mul_le_mul_of_nonneg_left hlogp (by positivity))
    _ ≤ p ^ (7 / 8 : ℝ) * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (8 * p ^ (7 / 8 : ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hp78 (Nat.cast_nonneg U.card)) _
    _ = _ := by ring

end Erdos59C4.Containers

end

namespace E589
open Finset OMA.S_erdos_589
open scoped Classical

abbrev P3 := ℤ × ℤ × ℤ

noncomputable def grid (n : ℕ) : Finset P3 :=
  Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

def cross (u v : P3) : P3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

def Col3 (x y z : P3) : Prop := cross (y - x) (z - x) = 0

def AllCol (e : Finset P3) : Prop := ∀ x ∈ e, ∀ y ∈ e, ∀ z ∈ e, Col3 x y z

noncomputable def edges (U : Finset P3) : Finset (Finset P3) :=
  U.powerset.filter (fun e => e.card = 3 ∧ AllCol e)

noncomputable def quads (U : Finset P3) : Finset (Finset P3) :=
  U.powerset.filter (fun e => e.card = 4 ∧ AllCol e)

def Indep (I : Finset P3) : Prop := ∀ e ⊆ I, e.card = 3 → ¬ AllCol e


theorem card_grid (n : ℕ) : (grid n).card = n ^ 3 := by
  simp [grid, Finset.card_product]
  ring

theorem col3_eqs (x1 x2 x3 y1 y2 y3 : ℤ) (z : P3) (h : Col3 (x1, x2, x3) (y1, y2, y3) z) :
    (y2 - x2) * (z.2.2 - x3) = (y3 - x3) * (z.2.1 - x2) ∧
    (y3 - x3) * (z.1 - x1) = (y1 - x1) * (z.2.2 - x3) ∧
    (y1 - x1) * (z.2.1 - x2) = (y2 - x2) * (z.1 - x1) := by
  obtain ⟨z1, z2, z3⟩ := z
  simp only [Col3, cross, Prod.mk_sub_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mem_grid {n : ℕ} {z : P3} (hz : z ∈ grid n) :
    z.1 ∈ Finset.Icc (1 : ℤ) n ∧ z.2.1 ∈ Finset.Icc (1 : ℤ) n ∧ z.2.2 ∈ Finset.Icc (1 : ℤ) n := by
  simp only [grid, Finset.mem_product] at hz
  exact hz

theorem card_Icc_n (n : ℕ) : (Finset.Icc (1 : ℤ) n).card = n := by simp

theorem line_card (n : ℕ) (x y : P3) (hxy : x ≠ y) :
    ((grid n).filter (fun z => Col3 x y z)).card ≤ n := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  have hu : y1 - x1 ≠ 0 ∨ y2 - x2 ≠ 0 ∨ y3 - x3 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hxy
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  have hmem : ∀ z ∈ (grid n).filter (fun z => Col3 (x1, x2, x3) (y1, y2, y3) z),
      z ∈ grid n ∧ Col3 (x1, x2, x3) (y1, y2, y3) z := fun z hz => Finset.mem_filter.mp hz
  rcases hu with hu | hu | hu
  · calc _ ≤ (Finset.Icc (1 : ℤ) n).card := by
          apply Finset.card_le_card_of_injOn (fun z : P3 => z.1)
          · intro z hz; exact (mem_grid (hmem z hz).1).1
          · intro z hz z' hz' he
            obtain ⟨a1, a2, a3⟩ := col3_eqs _ _ _ _ _ _ z (hmem z hz).2
            obtain ⟨b1, b2, b3⟩ := col3_eqs _ _ _ _ _ _ z' (hmem z' hz').2
            simp only at he
            have e2 : z.2.1 - x2 = z'.2.1 - x2 :=
              mul_left_cancel₀ hu (by rw [a3, b3, he])
            have e3 : z.2.2 - x3 = z'.2.2 - x3 :=
              mul_left_cancel₀ hu (by rw [← a2, ← b2, he])
            exact Prod.ext he (Prod.ext (by linarith) (by linarith))
      _ = n := card_Icc_n n
  · calc _ ≤ (Finset.Icc (1 : ℤ) n).card := by
          apply Finset.card_le_card_of_injOn (fun z : P3 => z.2.1)
          · intro z hz; exact (mem_grid (hmem z hz).1).2.1
          · intro z hz z' hz' he
            obtain ⟨a1, a2, a3⟩ := col3_eqs _ _ _ _ _ _ z (hmem z hz).2
            obtain ⟨b1, b2, b3⟩ := col3_eqs _ _ _ _ _ _ z' (hmem z' hz').2
            simp only at he
            have e1 : z.1 - x1 = z'.1 - x1 :=
              mul_left_cancel₀ hu (by rw [← a3, ← b3, he])
            have e3 : z.2.2 - x3 = z'.2.2 - x3 :=
              mul_left_cancel₀ hu (by rw [a1, b1, he])
            exact Prod.ext (by linarith) (Prod.ext he (by linarith))
      _ = n := card_Icc_n n
  · calc _ ≤ (Finset.Icc (1 : ℤ) n).card := by
          apply Finset.card_le_card_of_injOn (fun z : P3 => z.2.2)
          · intro z hz; exact (mem_grid (hmem z hz).1).2.2
          · intro z hz z' hz' he
            obtain ⟨a1, a2, a3⟩ := col3_eqs _ _ _ _ _ _ z (hmem z hz).2
            obtain ⟨b1, b2, b3⟩ := col3_eqs _ _ _ _ _ _ z' (hmem z' hz').2
            simp only at he
            have e1 : z.1 - x1 = z'.1 - x1 :=
              mul_left_cancel₀ hu (by rw [a2, b2, he])
            have e2 : z.2.1 - x2 = z'.2.1 - x2 :=
              mul_left_cancel₀ hu (by rw [← a1, ← b1, he])
            exact Prod.ext (by linarith) (Prod.ext (by linarith) he)
      _ = n := card_Icc_n n

theorem codeg2 (n : ℕ) (U : Finset P3) (hU : U ⊆ grid n) (L : Finset P3) (hL : L.card = 2) :
    ((edges U).filter (fun e => L ⊆ e)).card ≤ n := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hL
  calc _ ≤ (((grid n).filter (fun z => Col3 x y z)).image (fun z => ({z} : Finset P3))).card := by
        apply Finset.card_le_card_of_injOn (fun e => e \ {x, y})
        · intro e he
          obtain ⟨he1, hLe⟩ := Finset.mem_filter.mp he
          obtain ⟨he2, he3, hcol⟩ := Finset.mem_filter.mp he1
          have heU := Finset.mem_powerset.mp he2
          have hc : (e \ {x, y}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hLe, he3, Finset.card_pair hxy]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
          have hze : z ∈ e := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
          exact ⟨z, ⟨hU (heU hze), hcol x (hLe (by simp)) y (hLe (by simp)) z hze⟩, hz.symm⟩
        · intro e he e' he' h
          have h1 := (Finset.mem_filter.mp he).2
          have h2 := (Finset.mem_filter.mp he').2
          simp only at h
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
    _ ≤ ((grid n).filter (fun z => Col3 x y z)).card := Finset.card_image_le
    _ ≤ n := line_card n x y hxy

theorem wsum_superset {α : Type*} [DecidableEq α] (p : ℝ) : ∀ (V T : Finset α), T ⊆ V →
    ∑ S ∈ V.powerset, (if T ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) =
      p ^ T.card := by
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro T hT
    rw [Finset.subset_empty.mp hT]
    simp
  | insert a s ha ih =>
    intro T hT
    rw [Finset.sum_powerset_insert ha]
    by_cases haT : a ∈ T
    · have h1 : ∑ t ∈ s.powerset, (if T ⊆ t then p ^ t.card *
          (1 - p) ^ ((insert a s).card - t.card) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [if_neg]
        intro hTt
        exact ha (Finset.mem_powerset.mp ht (hTt haT))
      have h2 : ∀ t ∈ s.powerset, (if T ⊆ insert a t then p ^ (insert a t).card *
          (1 - p) ^ ((insert a s).card - (insert a t).card) else 0) =
          p * (if T.erase a ⊆ t then p ^ t.card * (1 - p) ^ (s.card - t.card) else 0) := by
        intro t ht
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        have hts := Finset.card_le_card (Finset.mem_powerset.mp ht)
        rw [Finset.card_insert_of_notMem hat, Finset.card_insert_of_notMem ha]
        have hiff : T ⊆ insert a t ↔ T.erase a ⊆ t := by
          constructor
          · intro h x hx
            obtain ⟨hxa, hxT⟩ := Finset.mem_erase.mp hx
            rcases Finset.mem_insert.mp (h hxT) with h' | h'
            · exact absurd h' hxa
            · exact h'
          · intro h x hx
            by_cases hxa : x = a
            · rw [hxa]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxa, hx⟩))
        by_cases hc : T.erase a ⊆ t
        · rw [if_pos (hiff.mpr hc), if_pos hc,
            show s.card + 1 - (t.card + 1) = s.card - t.card by omega]
          ring
        · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
      rw [h1, zero_add, Finset.sum_congr rfl h2, ← Finset.mul_sum,
        ih (T.erase a) (fun x hx => by
          obtain ⟨hxa, hxT⟩ := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (hT hxT) with h' | h'
          · exact absurd h' hxa
          · exact h'),
        Finset.card_erase_of_mem haT, ← pow_succ',
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, haT⟩)]
    · have hTs : T ⊆ s := fun x hx => by
        rcases Finset.mem_insert.mp (hT hx) with h' | h'
        · exact absurd (h' ▸ hx) haT
        · exact h'
      have h1 : ∀ t ∈ s.powerset, (if T ⊆ t then p ^ t.card *
          (1 - p) ^ ((insert a s).card - t.card) else 0) =
          (1 - p) * (if T ⊆ t then p ^ t.card * (1 - p) ^ (s.card - t.card) else 0) := by
        intro t ht
        have hts := Finset.card_le_card (Finset.mem_powerset.mp ht)
        rw [Finset.card_insert_of_notMem ha]
        by_cases hc : T ⊆ t
        · rw [if_pos hc, if_pos hc, show s.card + 1 - t.card = (s.card - t.card) + 1 by omega,
            pow_succ]
          ring
        · rw [if_neg hc, if_neg hc, mul_zero]
      have h2 : ∀ t ∈ s.powerset, (if T ⊆ insert a t then p ^ (insert a t).card *
          (1 - p) ^ ((insert a s).card - (insert a t).card) else 0) =
          p * (if T ⊆ t then p ^ t.card * (1 - p) ^ (s.card - t.card) else 0) := by
        intro t ht
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hat, Finset.card_insert_of_notMem ha]
        have hiff : T ⊆ insert a t ↔ T ⊆ t := by
          constructor
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with h' | h'
            · exact absurd (h' ▸ hx) haT
            · exact h'
          · intro h; exact h.trans (Finset.subset_insert _ _)
        by_cases hc : T ⊆ t
        · rw [if_pos (hiff.mpr hc), if_pos hc,
            show s.card + 1 - (t.card + 1) = s.card - t.card by omega]
          ring
        · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum,
        ih T hTs]
      ring

theorem hitting {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (hF : ∀ e ∈ F, e.Nonempty) :
    ∃ R : Finset α, R.card ≤ F.card ∧ ∀ e ∈ F, ∃ x ∈ R, x ∈ e := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert e F he ih =>
    obtain ⟨R, hR, hRe⟩ := ih (fun e' h => hF e' (Finset.mem_insert_of_mem h))
    obtain ⟨x, hx⟩ := hF e (Finset.mem_insert_self _ _)
    refine ⟨insert x R, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem he]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | h
      · exact ⟨x, Finset.mem_insert_self _ _, hx⟩
      · obtain ⟨y, hy, hye⟩ := hRe e' h
        exact ⟨y, Finset.mem_insert_of_mem hy, hye⟩

/-- expectation of a count of contained sets -/
theorem wsum_count {α : Type*} [DecidableEq α] (p : ℝ) (V : Finset α) (Q : Finset (Finset α))
    (hQ : ∀ e ∈ Q, e ⊆ V) :
    ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) * ((Q.filter (· ⊆ S)).card : ℝ) =
      ∑ e ∈ Q, p ^ e.card := by
  have : ∀ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) *
      ((Q.filter (· ⊆ S)).card : ℝ) =
      ∑ e ∈ Q, (if e ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) := by
    intro S _
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e he => wsum_superset p V e (hQ e he)

theorem exists_good {α : Type*} [DecidableEq α] (V : Finset α) (Q : Finset (Finset α))
    (hQ : ∀ e ∈ Q, e ⊆ V)
    (Fam : Finset (Finset α)) (hFV : ∀ C ∈ Fam, C ⊆ V) (Z m : ℕ) (hZ : ∀ C ∈ Fam, C.card ≤ Z)
    (p T : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hT : 0 ≤ T)
    (h : p ^ 4 * Q.card + V.card * Fam.card * (Z.choose m) * p ^ m < p * V.card - T)
    (hQ4 : ∀ e ∈ Q, e.card = 4) :
    ∃ S ⊆ V, T < S.card ∧ (∀ e ∈ Q, ¬ e ⊆ S) ∧ ∀ C ∈ Fam, (C ∩ S).card < m := by
  set w : Finset α → ℝ := fun S => p ^ S.card * (1 - p) ^ (V.card - S.card) with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => by
    simp only [hw]; exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  set Big : Finset (Finset α) := Fam.biUnion (fun C => C.powersetCard m) with hBig
  -- the expectations
  have eS : ∑ S ∈ V.powerset, w S * (S.card : ℝ) = p * V.card := by
    have := wsum_count p V (V.image (fun x => ({x} : Finset α)))
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        exact Finset.singleton_subset_iff.mpr hx)
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)] at this
    simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [mul_comm p, ← this]
    apply Finset.sum_congr rfl
    intro S hS
    congr 2
    have hSV := Finset.mem_powerset.mp hS
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    exact ⟨fun hx => ⟨hSV hx, hx⟩, fun hx => hx.2⟩
  have eQ : ∑ S ∈ V.powerset, w S * ((Q.filter (· ⊆ S)).card : ℝ) = p ^ 4 * Q.card := by
    rw [wsum_count p V Q hQ, Finset.sum_congr rfl (fun e he => by rw [hQ4 e he]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have eB : ∑ S ∈ V.powerset, w S * ((Big.filter (· ⊆ S)).card : ℝ) ≤
      Fam.card * (Z.choose m) * p ^ m := by
    rw [wsum_count p V Big (fun e he => by
      obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_powersetCard.mp heC).1.trans (hFV C hC))]
    calc ∑ e ∈ Big, p ^ e.card = ∑ e ∈ Big, p ^ m := Finset.sum_congr rfl (fun e he => by
          obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
          rw [(Finset.mem_powersetCard.mp heC).2])
      _ = Big.card * p ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fam.card * (Z.choose m) * p ^ m := by
          gcongr
          have : Big.card ≤ Fam.card * Z.choose m := by
            calc Big.card ≤ ∑ C ∈ Fam, (C.powersetCard m).card := Finset.card_biUnion_le
              _ ≤ ∑ _C ∈ Fam, Z.choose m := Finset.sum_le_sum (fun C hC => by
                  rw [Finset.card_powersetCard]; exact Nat.choose_le_choose m (hZ C hC))
              _ = Fam.card * Z.choose m := by rw [Finset.sum_const, smul_eq_mul]
          exact_mod_cast this
  have e1 : ∑ S ∈ V.powerset, w S = 1 := by
    have := wsum_superset p V ∅ (Finset.empty_subset _)
    simpa using this
  -- the potential
  set φ : Finset α → ℝ := fun S => (S.card : ℝ) - (Q.filter (· ⊆ S)).card -
    V.card * (Big.filter (· ⊆ S)).card with hφ
  have hsum : ∑ S ∈ V.powerset, w S * T < ∑ S ∈ V.powerset, w S * φ S := by
    rw [← Finset.sum_mul, e1, one_mul]
    have : ∑ S ∈ V.powerset, w S * φ S = p * V.card - p ^ 4 * Q.card -
        V.card * ∑ S ∈ V.powerset, w S * ((Big.filter (· ⊆ S)).card : ℝ) := by
      rw [← eS, ← eQ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S _
      simp only [hφ]
      ring
    rw [this]
    have hV0 : (0 : ℝ) ≤ V.card := by positivity
    have := mul_le_mul_of_nonneg_left eB hV0
    nlinarith
  obtain ⟨S, hS, hlt⟩ := Finset.exists_lt_of_sum_lt hsum
  have hSV := Finset.mem_powerset.mp hS
  have hTφ : T < φ S := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (hw0 S)
    linarith
  have hB0 : (Big.filter (· ⊆ S)).card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (Big.filter (· ⊆ S)).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h2 : (S.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hSV
    have h3 : (V.card : ℝ) ≤ V.card * (Big.filter (· ⊆ S)).card := by
      nlinarith [(by positivity : (0 : ℝ) ≤ V.card)]
    simp only [hφ] at hTφ
    have h4 : (0 : ℝ) ≤ (Q.filter (· ⊆ S)).card := by positivity
    linarith
  have hX : T < (S.card : ℝ) - (Q.filter (· ⊆ S)).card := by
    simp only [hφ, hB0, Nat.cast_zero, mul_zero, sub_zero] at hTφ
    exact hTφ
  obtain ⟨R, hR, hRe⟩ := hitting (Q.filter (· ⊆ S)) (fun e he => by
    rw [← Finset.card_pos, hQ4 e (Finset.mem_filter.mp he).1]; norm_num)
  refine ⟨S \ R, (Finset.sdiff_subset).trans hSV, ?_, ?_, ?_⟩
  · have h1 : S.card - R.card ≤ (S \ R).card := Finset.le_card_sdiff _ _
    have h2 : (S.card : ℝ) - R.card ≤ (S \ R).card := by
      have : (S.card : ℝ) ≤ (S \ R).card + R.card := by
        exact_mod_cast (show S.card ≤ (S \ R).card + R.card by omega)
      linarith
    have h3 : (R.card : ℝ) ≤ (Q.filter (· ⊆ S)).card := by exact_mod_cast hR
    linarith
  · intro e he heS
    obtain ⟨x, hxR, hxe⟩ := hRe e (Finset.mem_filter.mpr ⟨he, heS.trans Finset.sdiff_subset⟩)
    exact (Finset.mem_sdiff.mp (heS hxe)).2 hxR
  · intro C hC
    by_contra hcon
    push Not at hcon
    have hsub : C ∩ (S \ R) ⊆ C ∩ S :=
      Finset.inter_subset_inter_left Finset.sdiff_subset
    obtain ⟨T', hT'sub, hT'c⟩ := Finset.exists_subset_card_eq (hcon.trans (Finset.card_le_card hsub))
    have hmem : T' ∈ Big.filter (· ⊆ S) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨hT'sub.trans Finset.inter_subset_left, hT'c⟩
      · exact hT'sub.trans Finset.inter_subset_right
    rw [Finset.card_eq_zero] at hB0
    rw [hB0] at hmem
    exact Finset.notMem_empty _ hmem

theorem fp_card (p : ℝ) (U : Finset P3) :
    (Erdos59C4.Containers.fingerprints p 3 U).card ≤ (U.card + 1) ^ ⌊72 * p * U.card⌋₊ := by
  set B := ⌊72 * p * U.card⌋₊ with hB
  have hsub : Erdos59C4.Containers.fingerprints p 3 U ⊆
      (Finset.range (B + 1)).biUnion (fun k => U.powersetCard k) := by
    intro S hS
    simp only [Erdos59C4.Containers.fingerprints] at hS
    obtain ⟨hSU, hc⟩ := Finset.mem_filter.mp hS
    have hc' : (S.card : ℝ) ≤ 72 * p * U.card := by norm_num at hc ⊢; linarith
    have : S.card ≤ B := Nat.le_floor hc'
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hSU, rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (B + 1), (U.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (B + 1), U.card ^ k * 1 ^ (B - k) * B.choose k :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.card_powersetCard, one_pow, mul_one]
          exact (Nat.choose_le_pow _ _).trans
            (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by
              have := Finset.mem_range.mp hk; omega)))
    _ = (U.card + 1) ^ B := (add_pow _ _ _).symm

theorem container_step (U : Finset P3) (p D : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 12)
    (h2 : ∀ L ⊆ U, L.card = 2 → (((edges U).filter (fun e => L ⊆ e)).card : ℝ) ≤ D * p)
    (h3 : 1 ≤ D * p ^ 2) :
    ∃ K : Finset (Finset P3), K.card ≤ (U.card + 1) ^ (⌊72 * p * U.card⌋₊) ∧
      (∀ C ∈ K, C ⊆ U ∧ ((edges C).card : ℝ) ≤ D * U.card) ∧
      ∀ I ⊆ U, Indep I → ∃ C ∈ K, I ⊆ C := by
  have hD : 0 ≤ D := by
    by_contra h
    push Not at h
    have : D * p ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hth : p ≤ Erdos59C4.Containers.threshold 3 := by
    simp only [Erdos59C4.Containers.threshold]
    norm_num
    linarith
  have hU : ∀ E ∈ edges U, E ⊆ U ∧ E.card = 3 := by
    intro E hE
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hE
    exact ⟨Finset.mem_powerset.mp h1, h2⟩
  have hCodes : ∀ L ⊆ U, 2 ≤ L.card → L.card ≤ 3 →
      ((Erdos59C4.Containers.above (edges U) L).card : ℝ) ≤ D * p ^ (L.card - 1) := by
    intro L hL hL2 hL3
    simp only [Erdos59C4.Containers.above]
    rcases (show L.card = 2 ∨ L.card = 3 by omega) with hc | hc
    · rw [hc]; simpa using h2 L hL hc
    · rw [hc]
      have : ((edges U).filter (fun E => L ⊆ E)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have e1 : L = a := Finset.eq_of_subset_of_card_le ha'.2 (by rw [(hU a ha'.1).2, hc])
        have e2 : L = b := Finset.eq_of_subset_of_card_le hb'.2 (by rw [(hU b hb'.1).2, hc])
        rw [← e1, ← e2]
      have h' : (((edges U).filter (fun E => L ⊆ E)).card : ℝ) ≤ 1 := by exact_mod_cast this
      simpa using h'.trans h3
  obtain ⟨K, hKc, hKs, hKi⟩ := Erdos59C4.Containers.cover hp hth (by norm_num) hD hU hCodes
  refine ⟨K, hKc.trans (fp_card p U), fun C hC => ⟨(hKs C hC).1, ?_⟩,
    fun I hI hInd => hKi I hI ?_⟩
  · have hres : Erdos59C4.Containers.restriction (edges U) C = edges C := by
      ext e
      simp only [Erdos59C4.Containers.restriction, edges, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, h⟩, hC'⟩; exact ⟨hC', h⟩
      · rintro ⟨hC', h⟩; exact ⟨⟨hC'.trans (hKs C hC).1, h⟩, hC'⟩
    have := (hKs C hC).2
    rw [hres] at this
    exact this
  · intro E hE hEI
    obtain ⟨_, h2, h3⟩ := Finset.mem_filter.mp hE
    exact hInd E hEI h2 h3

theorem collinear_three_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rb, hb⟩ := hv b (by simp)
    obtain ⟨rc, hc⟩ := hv c (by simp)
    have hb0 : b 0 = rb * v 0 + a 0 := by rw [hb]; simp
    have hb1 : b 1 = rb * v 1 + a 1 := by rw [hb]; simp
    have hc0 : c 0 = rc * v 0 + a 0 := by rw [hc]; simp
    have hc1 : c 1 = rc * v 1 + a 1 := by rw [hc]; simp
    rw [hb0, hb1, hc0, hc1]
    ring
  · intro hdet
    by_cases h0 : b 0 - a 0 = 0
    · by_cases h1 : b 1 - a 1 = 0
      · -- b = a
        refine ⟨c - a, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨0, ?_⟩
          ext i
          fin_cases i <;> simp <;> linarith
        · exact ⟨1, by simp⟩
      · refine ⟨b - a, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
          ext i
          fin_cases i
          · have hb0 : b 0 = a 0 := by linarith
            have hdet' : (p 0 - a 0) * (b 1 - a 1) = 0 := by rw [h0] at hdet; linarith
            have hp0 : p 0 = a 0 := by
              rcases mul_eq_zero.mp hdet' with h | h
              · linarith
              · exact absurd h h1
            simp [hb0, hp0]
          · simp
            field_simp
            ring
    · refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        ext i
        fin_cases i
        · simp
          field_simp
          ring
        · simp
          field_simp
          linarith

theorem abs_cross_le (a b c d N : ℤ) (ha : |a| ≤ N) (hb : |b| ≤ N) (hc : |c| ≤ N) (hd : |d| ≤ N) :
    |a * b - c * d| ≤ 2 * N * N := by
  have h1 : |a * b| ≤ N * N := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |c * d| ≤ N * N := by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  calc |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
    _ ≤ 2 * N * N := by linarith

theorem digits_zero (T c1 c2 c3 : ℤ) (hT : 0 < T) (h1 : |c1| < T) (h3 : |c3| < T)
    (h : c3 - T * c1 - T ^ 2 * c2 = 0) : c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have e3 : c3 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ h3
    exact ⟨c1 + T * c2, by linarith⟩
  have e1 : c1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ h1
    refine ⟨-c2, ?_⟩
    have : T * (c1 + T * c2) = 0 := by rw [e3] at h; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · omega
    · linarith
  refine ⟨e1, ?_, e3⟩
  rw [e1, e3] at h
  have : T ^ 2 * c2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (by positivity)
  · exact h'

noncomputable def proj (T : ℤ) (x : P3) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((x.1 + T * x.2.2 : ℤ) : ℝ), ((x.2.1 + T ^ 2 * x.2.2 : ℤ) : ℝ)]

theorem projection (n : ℕ) : ∃ φ : P3 → EuclideanSpace ℝ (Fin 2), Set.InjOn φ (grid n) ∧
    ∀ x ∈ grid n, ∀ y ∈ grid n, ∀ z ∈ grid n,
      (Collinear ℝ ({φ x, φ y, φ z} : Set (EuclideanSpace ℝ (Fin 2))) ↔ Col3 x y z) := by
  set T : ℤ := 4 * (n : ℤ) ^ 2 + 1 with hT
  have hTpos : 0 < T := by positivity
  have hbd : ∀ x ∈ grid n, ∀ y ∈ grid n,
      |y.1 - x.1| ≤ n ∧ |y.2.1 - x.2.1| ≤ n ∧ |y.2.2 - x.2.2| ≤ n := by
    intro x hx y hy
    obtain ⟨hx1, hx2, hx3⟩ := mem_grid hx
    obtain ⟨hy1, hy2, hy3⟩ := mem_grid hy
    simp only [Finset.mem_Icc] at *
    refine ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩⟩
  have hnT : 2 * (n : ℤ) * n < T := by rw [hT]; nlinarith
  refine ⟨proj T, ?_, ?_⟩
  · intro x hx y hy hxy
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    simp only [proj] at e0 e1
    simp at e0 e1
    have f0 : x.1 + T * x.2.2 = y.1 + T * y.2.2 := by exact_mod_cast e0
    have f1 : x.2.1 + T ^ 2 * x.2.2 = y.2.1 + T ^ 2 * y.2.2 := by exact_mod_cast e1
    obtain ⟨b1, b2, b3⟩ := hbd x hx y hy
    have g1 : y.1 - x.1 = 0 := by
      have hnT' : (n : ℤ) < T := by rw [hT]; nlinarith
      exact Int.eq_zero_of_abs_lt_dvd (m := T) ⟨x.2.2 - y.2.2, by linarith⟩ (lt_of_le_of_lt b1 hnT')
    have g3 : x.2.2 = y.2.2 := by
      have : T * (x.2.2 - y.2.2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · omega
      · linarith
    have g2 : x.2.1 = y.2.1 := by rw [g3] at f1; linarith
    exact Prod.ext (by linarith) (Prod.ext g2 g3)
  · intro x hx y hy z hz
    rw [collinear_three_iff]
    simp only [proj]
    simp
    obtain ⟨u1, u2, u3⟩ := hbd x hx y hy
    obtain ⟨w1, w2, w3⟩ := hbd x hx z hz
    set U1 := y.1 - x.1
    set U2 := y.2.1 - x.2.1
    set U3 := y.2.2 - x.2.2
    set W1 := z.1 - x.1
    set W2 := z.2.1 - x.2.1
    set W3 := z.2.2 - x.2.2
    have hD : ((y.1 + T * y.2.2 : ℤ) - (x.1 + T * x.2.2 : ℤ) : ℝ) *
        (((z.2.1 + T ^ 2 * z.2.2 : ℤ) : ℝ) - ((x.2.1 + T ^ 2 * x.2.2 : ℤ) : ℝ)) -
        (((y.2.1 + T ^ 2 * y.2.2 : ℤ) : ℝ) - ((x.2.1 + T ^ 2 * x.2.2 : ℤ) : ℝ)) *
        (((z.1 + T * z.2.2 : ℤ) : ℝ) - ((x.1 + T * x.2.2 : ℤ) : ℝ)) =
        (((U1 * W2 - U2 * W1) - T * (U2 * W3 - U3 * W2) - T ^ 2 * (U3 * W1 - U1 * W3) : ℤ) : ℝ) := by
      push_cast
      simp only [U1, U2, U3, W1, W2, W3]
      push_cast
      ring
    have hcol : Col3 x y z ↔ (U2 * W3 - U3 * W2 = 0 ∧ U3 * W1 - U1 * W3 = 0 ∧
        U1 * W2 - U2 * W1 = 0) := by
      simp only [Col3, cross, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
        Prod.snd_zero, U1, U2, U3, W1, W2, W3]
    rw [hcol]
    push_cast at hD ⊢
    rw [hD]
    norm_cast
    constructor
    · intro h
      have c1 := abs_cross_le U2 W3 U3 W2 n u2 w3 u3 w2
      have c3 := abs_cross_le U1 W2 U2 W1 n u1 w2 u2 w1
      obtain ⟨e1, e2, e3⟩ := digits_zero T _ _ _ hTpos (by linarith) (by linarith) h
      exact ⟨e1, e2, e3⟩
    · rintro ⟨e1, e2, e3⟩
      rw [e1, e2, e3]
      ring

theorem prim_exists (u : P3) (hu : u ≠ 0) : ∃ (w : P3) (g : ℤ), 0 < g ∧ u = g • w ∧
    ∃ α β γ : ℤ, α * w.1 + β * w.2.1 + γ * w.2.2 = 1 := by
  obtain ⟨u1, u2, u3⟩ := u
  set g1 : ℕ := Int.gcd u2 u3 with hg1
  set g : ℕ := Int.gcd u1 (g1 : ℤ) with hg
  have hgpos : 0 < g := by
    rw [hg]
    apply Int.gcd_pos_iff.mpr
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, h2⟩ := h
    have : g1 = 0 := by exact_mod_cast h2
    rw [hg1, Int.gcd_eq_zero_iff] at this
    apply hu
    rw [h1, this.1, this.2]
    rfl
  have d1 : (g : ℤ) ∣ u1 := Int.gcd_dvd_left u1 (g1 : ℤ)
  have d23 : (g : ℤ) ∣ (g1 : ℤ) := Int.gcd_dvd_right u1 (g1 : ℤ)
  have d2 : (g : ℤ) ∣ u2 := d23.trans (Int.gcd_dvd_left u2 u3)
  have d3 : (g : ℤ) ∣ u3 := d23.trans (Int.gcd_dvd_right u2 u3)
  obtain ⟨w1, hw1⟩ := d1
  obtain ⟨w2, hw2⟩ := d2
  obtain ⟨w3, hw3⟩ := d3
  refine ⟨(w1, w2, w3), g, by exact_mod_cast hgpos, ?_, ?_⟩
  · rw [hw1, hw2, hw3]; rfl
  · have b1 := Int.gcd_eq_gcd_ab u1 (g1 : ℤ)
    have b2 := Int.gcd_eq_gcd_ab u2 u3
    rw [← hg] at b1
    rw [← hg1] at b2
    refine ⟨Int.gcdA u1 g1, Int.gcdB u1 g1 * Int.gcdA u2 u3, Int.gcdB u1 g1 * Int.gcdB u2 u3, ?_⟩
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    apply mul_left_cancel₀ hg0
    simp only
    linear_combination (-(Int.gcdA u1 g1)) * hw1 + (-(Int.gcdB u1 g1 * Int.gcdA u2 u3)) * hw2 +
      (-(Int.gcdB u1 g1 * Int.gcdB u2 u3)) * hw3 - Int.gcdB u1 g1 * b2 - b1

theorem prim_mult (w a : P3) (α β γ : ℤ) (hb : α * w.1 + β * w.2.1 + γ * w.2.2 = 1)
    (h : cross w a = 0) : a = (α * a.1 + β * a.2.1 + γ * a.2.2) • w := by
  obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨a1, a2, a3⟩ := a
  simp only [cross, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only at hb
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-a1) * hb - β * h3 + γ * h2
  · linear_combination (-a2) * hb + α * h3 - γ * h1
  · linear_combination (-a3) * hb - α * h2 + β * h1

noncomputable def nrm (w : P3) : ℕ := max w.1.natAbs (max w.2.1.natAbs w.2.2.natAbs)

noncomputable def box (k : ℕ) : Finset P3 :=
  Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k

noncomputable def Js (n : ℕ) (x w : P3) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) n).filter (fun j => x + j • w ∈ grid n)

theorem card_box (k : ℕ) : (box k).card = (2 * k + 1) ^ 3 := by
  simp only [box, Finset.card_product, Int.card_Icc]
  have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
  rw [this]; ring

theorem mem_box_iff (k : ℕ) (w : P3) : w ∈ box k ↔ nrm w ≤ k := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, nrm, max_le_iff]
  omega

theorem shell_card (d : ℕ) (hd : 1 ≤ d) :
    ((box d).filter (fun w => nrm w = d)).card ≤ 26 * d ^ 2 := by
  have hsub : (box d).filter (fun w => nrm w = d) ⊆ box d \ box (d - 1) := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_sdiff.mpr ⟨h1, ?_⟩
    rw [mem_box_iff]; omega
  have hs : box (d - 1) ⊆ box d := by
    intro w hw; rw [mem_box_iff] at *; omega
  calc _ ≤ (box d \ box (d - 1)).card := Finset.card_le_card hsub
    _ = (box d).card - (box (d - 1)).card := Finset.card_sdiff_of_subset hs
    _ ≤ 26 * d ^ 2 := by
      rw [card_box, card_box]
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (2 * e + 1) ^ 3 ≤ (2 * (e + 1) + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      zify [this]
      nlinarith

theorem js_card (n : ℕ) (x w : P3) (hx : x ∈ grid n) (hw : w ≠ 0) (hwb : nrm w ≤ n) :
    (Js n x w).card ≤ 3 * (n / nrm w) := by
  have hd : 1 ≤ nrm w := by
    by_contra h
    apply hw
    simp only [nrm] at h
    obtain ⟨w1, w2, w3⟩ := w
    simp only at h
    have : w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by omega
    rw [this.1, this.2.1, this.2.2]; rfl
  obtain ⟨hx1, hx2, hx3⟩ := mem_grid hx
  have hjb : ∀ j ∈ Js n x w, j.natAbs * nrm w ≤ n := by
    intro j hj
    obtain ⟨_, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨h1, h2, h3⟩ := mem_grid hj2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mem_Icc] at h1 h2 h3 hx1 hx2 hx3
    simp only [nrm]
    have k1 : (j * w.1).natAbs ≤ n := by omega
    have k2 : (j * w.2.1).natAbs ≤ n := by omega
    have k3 : (j * w.2.2).natAbs ≤ n := by omega
    rw [Int.natAbs_mul] at k1 k2 k3
    rcases le_total w.1.natAbs (max w.2.1.natAbs w.2.2.natAbs) with h | h
    · rw [max_eq_right h]
      rcases le_total w.2.1.natAbs w.2.2.natAbs with h' | h'
      · rw [max_eq_right h']; exact k3
      · rw [max_eq_left h']; exact k2
    · rw [max_eq_left h]; exact k1
  have hn : 1 ≤ n / nrm w := Nat.div_pos hwb (by omega)
  have hsub : Js n x w ⊆ Finset.Icc (-((n / nrm w : ℕ) : ℤ)) (n / nrm w : ℕ) := by
    intro j hj
    have h1 := hjb j hj
    have h2 : j.natAbs ≤ n / nrm w := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    rw [Finset.mem_Icc]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = 2 * (n / nrm w) + 1 := by rw [Int.card_Icc]; omega
    _ ≤ 3 * (n / nrm w) := by omega

theorem js_bound (n : ℕ) (x w : P3) (j : ℤ) (hx : x ∈ grid n) (hj : x + j • w ∈ grid n) :
    j.natAbs * nrm w ≤ n := by
  obtain ⟨hx1, hx2, hx3⟩ := mem_grid hx
  obtain ⟨h1, h2, h3⟩ := mem_grid hj
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.mem_Icc] at h1 h2 h3 hx1 hx2 hx3
  simp only [nrm]
  have k1 : (j * w.1).natAbs ≤ n := by omega
  have k2 : (j * w.2.1).natAbs ≤ n := by omega
  have k3 : (j * w.2.2).natAbs ≤ n := by omega
  rw [Int.natAbs_mul] at k1 k2 k3
  rcases le_total w.1.natAbs (max w.2.1.natAbs w.2.2.natAbs) with h | h
  · rw [max_eq_right h]
    rcases le_total w.2.1.natAbs w.2.2.natAbs with h' | h'
    · rw [max_eq_right h']; exact k3
    · rw [max_eq_left h']; exact k2
  · rw [max_eq_left h]; exact k1

theorem nrm_pos (w : P3) (hw : w ≠ 0) : 1 ≤ nrm w := by
  by_contra h
  apply hw
  simp only [nrm] at h
  obtain ⟨w1, w2, w3⟩ := w
  simp only at h
  have : w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by omega
  rw [this.1, this.2.1, this.2.2]; rfl

noncomputable def quadMap (t : (P3 × P3) × (ℤ × ℤ × ℤ)) : Finset P3 :=
  {t.1.1, t.1.1 + t.2.1 • t.1.2, t.1.1 + t.2.2.1 • t.1.2, t.1.1 + t.2.2.2 • t.1.2}

noncomputable def T5 (n : ℕ) : Finset ((P3 × P3) × (ℤ × ℤ × ℤ)) :=
  ((grid n) ×ˢ ((box n).erase 0)).biUnion (fun xw =>
    (Js n xw.1 xw.2 ×ˢ Js n xw.1 xw.2 ×ˢ Js n xw.1 xw.2).image (fun js => (xw, js)))

theorem cross_smul_left (g : ℤ) (w a : P3) : cross (g • w) a = g • cross w a := by
  obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨a1, a2, a3⟩ := a
  simp only [cross, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem quads_sub (n : ℕ) : quads (grid n) ⊆ (T5 n).image quadMap := by
  intro e he
  obtain ⟨he1, he4, hcol⟩ := Finset.mem_filter.mp he
  have heG := Finset.mem_powerset.mp he1
  obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) x
  have hu : y - x ≠ 0 := sub_ne_zero.mpr hyx
  obtain ⟨w, g, hg, hug, α, β, γ, hb⟩ := prim_exists (y - x) hu
  have hw0 : w ≠ 0 := by
    intro h; apply hu; rw [hug, h, smul_zero]
  have hrep : ∀ z ∈ e, z = x + (α * (z - x).1 + β * (z - x).2.1 + γ * (z - x).2.2) • w := by
    intro z hz
    have hc : Col3 x y z := hcol x hx y hy z hz
    have hc' : cross w (z - x) = 0 := by
      have h1 : g • cross w (z - x) = 0 := by
        rw [← cross_smul_left, ← hug]; exact hc
      exact (smul_eq_zero.mp h1).resolve_left hg.ne'
    rw [← prim_mult w (z - x) α β γ hb hc']
    abel
  set jf : P3 → ℤ := fun z => α * (z - x).1 + β * (z - x).2.1 + γ * (z - x).2.2 with hjf
  have hec : (e.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, he4]
  obtain ⟨z1, z2, z3, h12, h13, h23, hz⟩ := Finset.card_eq_three.mp hec
  have hz1 : z1 ∈ e := Finset.mem_of_mem_erase (hz ▸ (by simp : z1 ∈ ({z1, z2, z3} : Finset P3)))
  have hz2 : z2 ∈ e := Finset.mem_of_mem_erase (hz ▸ (by simp : z2 ∈ ({z1, z2, z3} : Finset P3)))
  have hz3 : z3 ∈ e := Finset.mem_of_mem_erase (hz ▸ (by simp : z3 ∈ ({z1, z2, z3} : Finset P3)))
  have hwbox : w ∈ (box n).erase 0 := by
    refine Finset.mem_erase.mpr ⟨hw0, (mem_box_iff n w).mpr ?_⟩
    have hb := js_bound n x (y - x) 1 (heG hx) (by rw [one_smul, add_sub_cancel]; exact heG hy)
    have : nrm w ≤ nrm (y - x) := by
      rw [hug]
      simp only [nrm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.natAbs_mul]
      have : 1 ≤ g.natAbs := by omega
      apply max_le_max (Nat.le_mul_of_pos_left _ (by omega))
        (max_le_max (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega)))
    simp at hb
    omega
  have hjs : ∀ z ∈ e, jf z ∈ Js n x w := by
    intro z hz
    have hzg : x + jf z • w ∈ grid n := by rw [← hrep z hz]; exact heG hz
    refine Finset.mem_filter.mpr ⟨?_, hzg⟩
    have h1 := js_bound n x w (jf z) (heG hx) hzg
    have h2 := nrm_pos w hw0
    rw [Finset.mem_Icc]
    have : (jf z).natAbs ≤ n := by nlinarith
    omega
  refine Finset.mem_image.mpr ⟨((x, w), (jf z1, jf z2, jf z3)), ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨(x, w), Finset.mem_product.mpr ⟨heG hx, hwbox⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(jf z1, jf z2, jf z3),
      Finset.mem_product.mpr ⟨hjs z1 hz1, Finset.mem_product.mpr ⟨hjs z2 hz2, hjs z3 hz3⟩⟩, rfl⟩
  · simp only [quadMap]
    rw [← hrep z1 hz1, ← hrep z2 hz2, ← hrep z3 hz3, ← hz, Finset.insert_erase hx]

theorem sum_inv_le (n : ℕ) : ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) ≤ 2 * (Nat.log 2 n + 1) := by
  have hh : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ)) = harmonic m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      push_cast
      ring
  rw [hh]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have h1 := harmonic_le_one_add_log n
  have h2 : Real.log n ≤ Nat.log 2 n + 1 := by
    have hlt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have hl := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hl
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hpos' : (0 : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := by positivity
    push_cast at hl hpos'
    nlinarith
  have : (0 : ℝ) ≤ Nat.log 2 n := by positivity
  linarith

theorem quads_card : ∃ C4 : ℕ, ∀ n : ℕ, 1 ≤ n →
    (quads (grid n)).card ≤ C4 * n ^ 6 * (Nat.log 2 n + 1) := by
  refine ⟨1404, fun n hn => ?_⟩
  have h1 : (quads (grid n)).card ≤ (T5 n).card :=
    (Finset.card_le_card (quads_sub n)).trans Finset.card_image_le
  have h2 : (T5 n).card ≤ ∑ xw ∈ (grid n) ×ˢ ((box n).erase 0), (27 * (n / nrm xw.2) ^ 3) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun xw hxw => ?_)
    obtain ⟨hx, hw⟩ := Finset.mem_product.mp hxw
    obtain ⟨hw0, hwb⟩ := Finset.mem_erase.mp hw
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    have := js_card n xw.1 xw.2 hx hw0 ((mem_box_iff n _).mp hwb)
    calc _ ≤ (3 * (n / nrm xw.2)) * ((3 * (n / nrm xw.2)) * (3 * (n / nrm xw.2))) :=
          Nat.mul_le_mul this (Nat.mul_le_mul this this)
      _ = 27 * (n / nrm xw.2) ^ 3 := by ring
  have h3 : ∑ xw ∈ (grid n) ×ˢ ((box n).erase 0), (27 * (n / nrm xw.2) ^ 3) =
      n ^ 3 * ∑ w ∈ (box n).erase 0, 27 * (n / nrm w) ^ 3 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, card_grid, smul_eq_mul]
  have h4 : ∑ w ∈ (box n).erase 0, (n / nrm w) ^ 3 ≤
      ∑ d ∈ Finset.Icc 1 n, 26 * n ^ 2 * (n / d) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (box n).erase 0) (t := Finset.Icc 1 n)
      (g := nrm) (fun w hw => by
        obtain ⟨hw0, hwb⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_Icc.mpr ⟨nrm_pos w hw0, (mem_box_iff n w).mp hwb⟩)]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
    have hcard : ((((box n).erase 0).filter (fun w => nrm w = d))).card ≤ 26 * d ^ 2 := by
      refine le_trans (Finset.card_le_card ?_) (shell_card d hd1)
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(mem_box_iff d w).mpr hw2.le,  hw2⟩
    calc ∑ w ∈ ((box n).erase 0).filter (fun w => nrm w = d), (n / nrm w) ^ 3
        = ∑ w ∈ ((box n).erase 0).filter (fun w => nrm w = d), (n / d) ^ 3 :=
          Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
      _ = (((box n).erase 0).filter (fun w => nrm w = d)).card * (n / d) ^ 3 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 26 * d ^ 2 * (n / d) ^ 3 := Nat.mul_le_mul_right _ hcard
      _ = 26 * (d * (n / d)) ^ 2 * (n / d) := by ring
      _ ≤ 26 * n ^ 2 * (n / d) := by
          have : d * (n / d) ≤ n := Nat.mul_div_le n d
          gcongr
  have h5 : (∑ d ∈ Finset.Icc 1 n, (n / d : ℕ) : ℝ) ≤ n * (2 * (Nat.log 2 n + 1)) := by
    push_cast
    calc ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, (n : ℝ) * (1 / (d : ℝ)) :=
          Finset.sum_le_sum fun d _ => by rw [mul_one_div]; exact Nat.cast_div_le
      _ = n * ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ n * (2 * (Nat.log 2 n + 1)) := by gcongr; exact sum_inv_le n
  have h5' : ∑ d ∈ Finset.Icc 1 n, (n / d) ≤ n * (2 * (Nat.log 2 n + 1)) := by
    exact_mod_cast h5
  calc (quads (grid n)).card ≤ n ^ 3 * ∑ w ∈ (box n).erase 0, 27 * (n / nrm w) ^ 3 := by
        rw [← h3]; exact h1.trans h2
    _ = n ^ 3 * (27 * ∑ w ∈ (box n).erase 0, (n / nrm w) ^ 3) := by congr 1; rw [Finset.mul_sum]
    _ ≤ n ^ 3 * (27 * ∑ d ∈ Finset.Icc 1 n, 26 * n ^ 2 * (n / d)) := by gcongr
    _ = n ^ 3 * (27 * (26 * n ^ 2 * ∑ d ∈ Finset.Icc 1 n, (n / d))) := by rw [← Finset.mul_sum]
    _ ≤ n ^ 3 * (27 * (26 * n ^ 2 * (n * (2 * (Nat.log 2 n + 1))))) := by gcongr
    _ = 1404 * n ^ 6 * (Nat.log 2 n + 1) := by ring

/-! ### Supersaturation -/

theorem inv_sq_sum (m : ℕ) : ∑ d ∈ Finset.Icc 2 m, (1 / (d : ℝ) ^ 2) ≤ 3 / 4 := by
  have key : ∀ m : ℕ, 2 ≤ m → ∑ d ∈ Finset.Icc 2 m, (1 / (d : ℝ) ^ 2) ≤ 3 / 4 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by omega
        subst this
        norm_num [Finset.Icc_self]
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have := ih h
        have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast h
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        push_cast at hstep ⊢
        linarith
  rcases Nat.lt_or_ge m 2 with h | h
  · have : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · have := key m h
    have : (0 : ℝ) ≤ 1 / m := by positivity
    linarith

theorem card_mult (A d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 A).filter (fun a => d ∣ a)).card ≤ A / d := by
  calc _ ≤ ((Finset.Icc 1 (A / d)).image (fun k => d * k)).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ha1, hda⟩ := Finset.mem_filter.mp ha
        obtain ⟨k, rfl⟩ := hda
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha1
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h | h
          · subst h; omega
          · exact h
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
    _ ≤ (Finset.Icc 1 (A / d)).card := Finset.card_image_le
    _ = A / d := by simp

theorem coprime_count (A : ℕ) :
    A ^ 2 ≤ 4 * (((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 A)).filter
      (fun ab => Nat.Coprime ab.1 ab.2)).card := by
  set P := (Finset.Icc 1 A) ×ˢ (Finset.Icc 1 A) with hP
  have hbad : P.filter (fun ab => ¬ Nat.Coprime ab.1 ab.2) ⊆
      (Finset.Icc 2 A).biUnion (fun d => ((Finset.Icc 1 A).filter (fun a => d ∣ a)) ×ˢ
        ((Finset.Icc 1 A).filter (fun a => d ∣ a))) := by
    intro ab hab
    obtain ⟨hP', hnc⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hP'
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    set d := Nat.gcd ab.1 ab.2
    have hd2 : 2 ≤ d := by
      have h0 : d ≠ 0 := by
        intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
      have h1 : d ≠ 1 := hnc
      omega
    have hda : d ∣ ab.1 := Nat.gcd_dvd_left _ _
    have hdb : d ∣ ab.2 := Nat.gcd_dvd_right _ _
    have hdA : d ≤ A := (Nat.le_of_dvd (by omega) hda).trans ha2
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd2, hdA⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hda⟩, Finset.mem_filter.mpr ⟨hb, hdb⟩⟩⟩
  have hbadc : (P.filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card * 4 ≤ 3 * A ^ 2 := by
    have h1 := (Finset.card_le_card hbad).trans Finset.card_biUnion_le
    have h2 : ∑ d ∈ Finset.Icc 2 A, (((Finset.Icc 1 A).filter (fun a => d ∣ a)) ×ˢ
        ((Finset.Icc 1 A).filter (fun a => d ∣ a))).card ≤ ∑ d ∈ Finset.Icc 2 A, (A / d) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.card_product, sq]
      have := card_mult A d (by have := (Finset.mem_Icc.mp hd).1; omega)
      exact Nat.mul_le_mul this this
    have h3 : ((∑ d ∈ Finset.Icc 2 A, (A / d) ^ 2 : ℕ) : ℝ) ≤ 3 / 4 * (A : ℝ) ^ 2 := by
      push_cast
      calc ∑ d ∈ Finset.Icc 2 A, ((A / d : ℕ) : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Icc 2 A, (A : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd0 : (0 : ℝ) < d := by
              have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : 0 < d)
            have : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := Nat.cast_div_le
            calc ((A / d : ℕ) : ℝ) ^ 2 ≤ ((A : ℝ) / d) ^ 2 := by gcongr
              _ = (A : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
        _ = (A : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 A, (1 / (d : ℝ) ^ 2) := by rw [Finset.mul_sum]
        _ ≤ (A : ℝ) ^ 2 * (3 / 4) := by gcongr; exact inv_sq_sum A
        _ = 3 / 4 * (A : ℝ) ^ 2 := by ring
    have h4 : ((P.filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤ 3 / 4 * (A : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast h1.trans h2) h3
    have : ((P.filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card * 4 : ℝ) ≤ 3 * (A : ℝ) ^ 2 := by
      linarith
    exact_mod_cast this
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P) (fun ab : ℕ × ℕ => Nat.Coprime ab.1 ab.2)
  have hPc : P.card = A ^ 2 := by rw [hP, Finset.card_product]; simp; ring
  omega

/-- direction vector from a natural triple -/
def dvec (t : ℕ × ℕ × ℕ) : P3 := ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ))

/-- the label: slide back along the direction as far as possible inside the grid -/
noncomputable def jmax (t : ℕ × ℕ × ℕ) (x : P3) : ℤ :=
  min ((x.1 - 1) / (t.1 : ℤ)) (min ((x.2.1 - 1) / (t.2.1 : ℤ)) ((x.2.2 - 1) / (t.2.2 : ℤ)))

noncomputable def lab (t : ℕ × ℕ × ℕ) (x : P3) : P3 := x - jmax t x • dvec t

noncomputable def Lab (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset P3 :=
  (grid n).filter (fun y => y.1 ≤ t.1 ∨ y.2.1 ≤ t.2.1 ∨ y.2.2 ≤ t.2.2)

theorem lab_mem (n : ℕ) (t : ℕ × ℕ × ℕ) (h1 : 1 ≤ t.1) (h2 : 1 ≤ t.2.1) (h3 : 1 ≤ t.2.2)
    (x : P3) (hx : x ∈ grid n) : lab t x ∈ Lab n t := by
  obtain ⟨hx1, hx2, hx3⟩ := mem_grid hx
  simp only [Finset.mem_Icc] at hx1 hx2 hx3
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x1, x2, x3⟩ := x
  simp only at h1 h2 h3 hx1 hx2 hx3
  have ha : (0 : ℤ) < a := by exact_mod_cast h1
  have hb : (0 : ℤ) < b := by exact_mod_cast h2
  have hc : (0 : ℤ) < c := by exact_mod_cast h3
  set q1 := (x1 - 1) / (a : ℤ)
  set q2 := (x2 - 1) / (b : ℤ)
  set q3 := (x3 - 1) / (c : ℤ)
  have e1 := Int.ediv_mul_le (x1 - 1) ha.ne'
  have e2 := Int.ediv_mul_le (x2 - 1) hb.ne'
  have e3 := Int.ediv_mul_le (x3 - 1) hc.ne'
  have f1 := Int.lt_ediv_add_one_mul_self (x1 - 1) ha
  have f2 := Int.lt_ediv_add_one_mul_self (x2 - 1) hb
  have f3 := Int.lt_ediv_add_one_mul_self (x3 - 1) hc
  have g1 : 0 ≤ q1 := Int.ediv_nonneg (by omega) ha.le
  have g2 : 0 ≤ q2 := Int.ediv_nonneg (by omega) hb.le
  have g3 : 0 ≤ q3 := Int.ediv_nonneg (by omega) hc.le
  have hj : jmax (a, b, c) (x1, x2, x3) = min q1 (min q2 q3) := rfl
  set j := min q1 (min q2 q3) with hjdef
  have j1 : j ≤ q1 := min_le_left _ _
  have j2 : j ≤ q2 := (min_le_right _ _).trans (min_le_left _ _)
  have j3 : j ≤ q3 := (min_le_right _ _).trans (min_le_right _ _)
  have j0 : 0 ≤ j := le_min g1 (le_min g2 g3)
  have m1 : j * a ≤ q1 * a := mul_le_mul_of_nonneg_right j1 ha.le
  have m2 : j * b ≤ q2 * b := mul_le_mul_of_nonneg_right j2 hb.le
  have m3 : j * c ≤ q3 * c := mul_le_mul_of_nonneg_right j3 hc.le
  have n1 : 0 ≤ j * a := mul_nonneg j0 ha.le
  have n2 : 0 ≤ j * b := mul_nonneg j0 hb.le
  have n3 : 0 ≤ j * c := mul_nonneg j0 hc.le
  have hor : j = q1 ∨ j = q2 ∨ j = q3 := by rw [hjdef]; omega
  simp only [lab, hj, dvec, Lab, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul]
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  rcases hor with h | h | h
  · left; rw [h]; nlinarith
  · right; left; rw [h]; nlinarith
  · right; right; rw [h]; nlinarith

theorem lab_card (n : ℕ) (t : ℕ × ℕ × ℕ) :
    (Lab n t).card ≤ (t.1 + t.2.1 + t.2.2) * n ^ 2 := by
  have hsub : Lab n t ⊆
      (Finset.Icc (1 : ℤ) t.1 ×ˢ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) ∪
      (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) t.2.1 ×ˢ Finset.Icc (1 : ℤ) n) ∪
      (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) t.2.2) := by
    intro y hy
    obtain ⟨hyg, hor⟩ := Finset.mem_filter.mp hy
    obtain ⟨h1, h2, h3⟩ := mem_grid hyg
    simp only [Finset.mem_Icc] at h1 h2 h3
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
    rcases hor with h | h | h
    · left; left; exact ⟨⟨h1.1, h⟩, h2, h3⟩
    · left; right; exact ⟨h1, ⟨h2.1, h⟩, h3⟩
    · right; exact ⟨h1, h2, ⟨h3.1, h⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  simp only [Finset.card_product, Int.card_Icc]
  simp only [Int.toNat_natCast, add_sub_cancel_right]
  ring_nf
  rfl

theorem lab_diff (t : ℕ × ℕ × ℕ) (x y : P3) (h : lab t x = lab t y) :
    x - y = (jmax t x - jmax t y) • dvec t := by
  simp only [lab] at h
  set jx := jmax t x
  set jy := jmax t y
  set w := dvec t
  calc x - y = (x - jx • w) - (y - jy • w) + (jx • w - jy • w) := by abel
    _ = (jx - jy) • w := by rw [h, sub_self, zero_add, sub_smul]

theorem col_of_mult (w x y z : P3) (s r : ℤ) (hy : y - x = s • w) (hz : z - x = r • w) :
    Col3 x y z := by
  simp only [Col3, hy, hz]
  obtain ⟨w1, w2, w3⟩ := w
  simp only [cross, Prod.smul_mk, smul_eq_mul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  refine ⟨by ring, by ring, by ring⟩

theorem parallel_eq (t t' : ℕ × ℕ × ℕ) (ht : 1 ≤ t.1) (ht' : 1 ≤ t'.1)
    (hc : Nat.Coprime t.1 t.2.1) (hc' : Nat.Coprime t'.1 t'.2.1) (s s' : ℤ) (hs : s ≠ 0)
    (h : s • dvec t = s' • dvec t') : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  simp only [dvec, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h ht ht' hc hc'
  obtain ⟨h1, h2, h3⟩ := h
  have hab : (a : ℤ) * b' = a' * b := by
    have : s * ((a : ℤ) * b' - a' * b) = 0 := by
      have e : s * ((a : ℤ) * b' - a' * b) = (s * a) * b' - (s * b) * a' := by ring
      rw [e, h1, h2]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs
    · linarith
  have hab' : a * b' = a' * b := by exact_mod_cast hab
  have d1 : a ∣ a' := by
    have : a ∣ a' * b := ⟨b', hab'.symm⟩
    exact hc.dvd_of_dvd_mul_right this
  have d2 : a' ∣ a := by
    have : a' ∣ a * b' := ⟨b, hab'⟩
    exact hc'.dvd_of_dvd_mul_right this
  have haa : a = a' := Nat.dvd_antisymm d1 d2
  subst haa
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hss : s = s' := mul_right_cancel₀ ha0 h1
  subst hss
  have hbb : (b : ℤ) = b' := mul_left_cancel₀ hs h2
  have hcc : (c : ℤ) = c' := mul_left_cancel₀ hs h3
  have hb'' : b = b' := by exact_mod_cast hbb
  have hc'' : c = c' := by exact_mod_cast hcc
  subst hb''
  subst hc''
  rfl

theorem choose3_ge (k : ℕ) : (k - 2) ^ 3 ≤ 6 * k.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  rw [show (3 : ℕ).factorial = 6 by rfl] at h
  rw [← h, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero]
  have h1 : k - 2 ≤ k - 1 := by omega
  have h2 : k - 2 ≤ k - 0 := by omega
  calc (k - 2) ^ 3 = (k - 2) * ((k - 2) * ((k - 2) * 1)) := by ring
    _ ≤ (k - 2) * ((k - 1) * ((k - 0) * 1)) := by gcongr

theorem jensen3 {ι : Type*} (Λ : Finset ι) (k : ι → ℕ) (L : ℕ)
    (hL : Λ.card ≤ L) (h4 : 4 * L ≤ ∑ i ∈ Λ, k i) :
    ((∑ i ∈ Λ, k i : ℕ) : ℝ) ^ 3 ≤ 48 * (L : ℝ) ^ 2 * ∑ i ∈ Λ, ((k i).choose 3 : ℝ) := by
  set s := ∑ i ∈ Λ, k i with hs
  have hy : s ≤ ∑ i ∈ Λ, (k i - 2) + 2 * Λ.card := by
    calc s ≤ ∑ i ∈ Λ, ((k i - 2) + 2) := Finset.sum_le_sum fun i _ => by omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hy2 : s ≤ 2 * ∑ i ∈ Λ, (k i - 2) := by omega
  have hc : ∀ i, ((k i - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * ((k i).choose 3 : ℝ) := by
    intro i
    exact_mod_cast choose3_ge (k i)
  rcases Λ.eq_empty_or_nonempty with he | hne
  · have : s = 0 := by rw [hs, he, Finset.sum_empty]
    rw [this]; simp only [Nat.cast_zero]; norm_num; positivity
  have hcard : (0 : ℝ) < Λ.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hJ := pow_sum_div_card_le_sum_pow (s := Λ) (f := fun i => ((k i - 2 : ℕ) : ℝ))
    (fun i _ => by positivity) 2
  set Y := ∑ i ∈ Λ, ((k i - 2 : ℕ) : ℝ) with hY
  have hsY : (s : ℝ) ≤ 2 * Y := by
    rw [hY]; exact_mod_cast hy2
  have hJ' : Y ^ 3 ≤ (Λ.card : ℝ) ^ 2 * ∑ i ∈ Λ, ((k i - 2 : ℕ) : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at hJ
    norm_num at hJ
    linarith
  have hS3 : ∑ i ∈ Λ, ((k i - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * ∑ i ∈ Λ, ((k i).choose 3 : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hc i
  have hLR : (Λ.card : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (Λ.card : ℝ) ≤ L := by exact_mod_cast hL
    gcongr
  have hY0 : 0 ≤ Y := by positivity
  have hC0 : (0 : ℝ) ≤ ∑ i ∈ Λ, ((k i).choose 3 : ℝ) := by positivity
  have hT0 : (0 : ℝ) ≤ ∑ i ∈ Λ, ((k i - 2 : ℕ) : ℝ) ^ 3 := by positivity
  calc (s : ℝ) ^ 3 ≤ (2 * Y) ^ 3 := pow_le_pow_left₀ (by positivity) hsY 3
    _ = 8 * Y ^ 3 := by ring
    _ ≤ 8 * ((Λ.card : ℝ) ^ 2 * ∑ i ∈ Λ, ((k i - 2 : ℕ) : ℝ) ^ 3) := by linarith
    _ ≤ 8 * ((L : ℝ) ^ 2 * (6 * ∑ i ∈ Λ, ((k i).choose 3 : ℝ))) := by gcongr
    _ = 48 * (L : ℝ) ^ 2 * ∑ i ∈ Λ, ((k i).choose 3 : ℝ) := by ring

/-- the set of directions -/
noncomputable def Wdir (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 A)).filter (fun ab => Nat.Coprime ab.1 ab.2)) ×ˢ
    Finset.Icc 1 A).image (fun p => (p.1.1, p.1.2, p.2))

theorem Wdir_card (A : ℕ) : A ^ 3 ≤ 4 * (Wdir A).card := by
  rw [Wdir, Finset.card_image_of_injective]
  · rw [Finset.card_product]
    have := coprime_count A
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at *
    calc A ^ 3 = A ^ 2 * A := by ring
      _ ≤ 4 * (((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 A)).filter
          (fun ab => Nat.Coprime ab.1 ab.2)).card * A := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

theorem Wdir_mem (A : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ Wdir A) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 ≤ A ∧ t.2.1 ≤ A ∧ t.2.2 ≤ A ∧
      Nat.Coprime t.1 t.2.1 := by
  obtain ⟨⟨⟨a, b⟩, c⟩, hp, rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6, h7⟩ := hp
  exact ⟨h1, h3, h6, h2, h4, h7, h5⟩

noncomputable def cls (S : Finset P3) (t : ℕ × ℕ × ℕ) (ℓ : P3) : Finset P3 :=
  S.filter (fun x => lab t x = ℓ)

theorem cls_mult (S : Finset P3) (t : ℕ × ℕ × ℕ) (ℓ x y : P3) (hx : x ∈ cls S t ℓ)
    (hy : y ∈ cls S t ℓ) : ∃ s : ℤ, y - x = s • dvec t := by
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hy).2
  exact ⟨_, lab_diff t y x (h2.trans h1.symm)⟩

theorem supersat : ∃ c0 K0 : ℕ, 0 < c0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ S ⊆ grid n,
    K0 * n ^ 2 ≤ S.card → S.card ^ 4 ≤ c0 * n ^ 6 * (edges S).card := by
  refine ⟨55296, 32, by norm_num, fun n hn S hS hbig => ?_⟩
  set s := S.card with hs
  set A := s / (16 * n ^ 2) with hA
  have hn2 : 0 < 16 * n ^ 2 := by positivity
  have hA1 : 1 ≤ A := (Nat.le_div_iff_mul_le hn2).mpr (by nlinarith)
  have hA16 : A * (16 * n ^ 2) ≤ s := Nat.div_mul_le_self s _
  have hA32 : s ≤ 32 * n ^ 2 * A := by
    have := Nat.lt_div_mul_add (a := s) hn2
    nlinarith
  set W := Wdir A
  set F : Finset (Finset P3) := W.biUnion (fun t => (Lab n t).biUnion
    (fun ℓ => (cls S t ℓ).powersetCard 3)) with hF
  have hFsub : F ⊆ edges S := by
    intro e he
    obtain ⟨t, ht, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨ℓ, _, he''⟩ := Finset.mem_biUnion.mp he'
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he''
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hsub.trans (Finset.filter_subset _ _)), hcard, ?_⟩
    intro x hx y hy z hz
    obtain ⟨s1, h1⟩ := cls_mult S t ℓ x y (hsub hx) (hsub hy)
    obtain ⟨s2, h2⟩ := cls_mult S t ℓ x z (hsub hx) (hsub hz)
    exact col_of_mult _ x y z s1 s2 h1 h2
  have hinner : ∀ t ∈ W, ((Lab n t).biUnion (fun ℓ => (cls S t ℓ).powersetCard 3)).card =
      ∑ ℓ ∈ Lab n t, (cls S t ℓ).card.choose 3 := by
    intro t _
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun ℓ _ => Finset.card_powersetCard _ _
    · intro ℓ _ ℓ' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨hs2, _⟩ := Finset.mem_powersetCard.mp he'
      obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
      have a1 := (Finset.mem_filter.mp (hs1 hx)).2
      have a2 := (Finset.mem_filter.mp (hs2 hx)).2
      exact hne (a1.symm.trans a2)
  have hFcard : F.card = ∑ t ∈ W, ∑ ℓ ∈ Lab n t, (cls S t ℓ).card.choose 3 := by
    rw [hF, Finset.card_biUnion]
    · exact Finset.sum_congr rfl hinner
    · intro t ht t' ht' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      obtain ⟨ℓ, _, he1⟩ := Finset.mem_biUnion.mp he
      obtain ⟨ℓ', _, he2⟩ := Finset.mem_biUnion.mp he'
      obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.mp he1
      obtain ⟨hs2, _⟩ := Finset.mem_powersetCard.mp he2
      obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) x
      obtain ⟨s1, h1⟩ := cls_mult S t ℓ x y (hs1 hx) (hs1 hy)
      obtain ⟨s2, h2⟩ := cls_mult S t' ℓ' x y (hs2 hx) (hs2 hy)
      have hs10 : s1 ≠ 0 := by
        intro h0; rw [h0, zero_smul, sub_eq_zero] at h1; exact hyx h1
      obtain ⟨m1, _, _, _, _, _, c1⟩ := Wdir_mem A t ht
      obtain ⟨m1', _, _, _, _, _, c1'⟩ := Wdir_mem A t' ht'
      exact hne (parallel_eq t t' m1 m1' c1 c1' s1 s2 hs10 (h1.symm.trans h2))
  have hdir : ∀ t ∈ W, (s : ℝ) ^ 3 ≤ 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 *
      ∑ ℓ ∈ Lab n t, (((cls S t ℓ).card.choose 3 : ℕ) : ℝ) := by
    intro t ht
    obtain ⟨m1, m2, m3, a1, a2, a3, _⟩ := Wdir_mem A t ht
    have hsum : ∑ ℓ ∈ Lab n t, (cls S t ℓ).card = s := by
      rw [hs, Finset.card_eq_sum_card_fiberwise (f := lab t) (t := Lab n t)
        (fun x hx => lab_mem n t m1 m2 m3 x (hS hx))]
      rfl
    have hL : (Lab n t).card ≤ 3 * A * n ^ 2 := by
      refine (lab_card n t).trans ?_
      have : t.1 + t.2.1 + t.2.2 ≤ 3 * A := by omega
      calc _ ≤ 3 * A * n ^ 2 := Nat.mul_le_mul_right _ this
        _ = _ := rfl
    have h4 : 4 * (3 * A * n ^ 2) ≤ ∑ ℓ ∈ Lab n t, (cls S t ℓ).card := by
      rw [hsum]; nlinarith
    have := jensen3 (Lab n t) (fun ℓ => (cls S t ℓ).card) (3 * A * n ^ 2) hL h4
    rw [hsum] at this
    exact this
  have hE : (F.card : ℝ) ≤ (edges S).card := by exact_mod_cast Finset.card_le_card hFsub
  have hW : (A : ℝ) ^ 3 ≤ 4 * W.card := by exact_mod_cast Wdir_card A
  set E : ℝ := ((edges S).card : ℝ) with hEdef
  have hL0 : (0 : ℝ) ≤ 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 := by positivity
  have htot : (W.card : ℝ) * (s : ℝ) ^ 3 ≤ 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 * E := by
    calc (W.card : ℝ) * (s : ℝ) ^ 3 = ∑ t ∈ W, (s : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ W, 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 *
          ∑ ℓ ∈ Lab n t, (((cls S t ℓ).card.choose 3 : ℕ) : ℝ) := Finset.sum_le_sum hdir
      _ = 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 *
          ((∑ t ∈ W, ∑ ℓ ∈ Lab n t, (cls S t ℓ).card.choose 3 : ℕ) : ℝ) := by
          push_cast; rw [Finset.mul_sum]
      _ = 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 * F.card := by rw [hFcard]
      _ ≤ 48 * ((3 * A * n ^ 2 : ℕ) : ℝ) ^ 2 * E := by gcongr
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA1
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have t1 := mul_le_mul_of_nonneg_right hW (pow_nonneg hs0 3)
  push_cast at htot
  have k1 : (A : ℝ) ^ 2 * (A * (s : ℝ) ^ 3) ≤ (A : ℝ) ^ 2 * (1728 * (n : ℝ) ^ 4 * E) := by
    nlinarith
  have k2 : (A : ℝ) * (s : ℝ) ^ 3 ≤ 1728 * (n : ℝ) ^ 4 * E :=
    le_of_mul_le_mul_left k1 (by positivity)
  have h32 : (s : ℝ) ≤ 32 * (n : ℝ) ^ 2 * A := by exact_mod_cast hA32
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have k3 : (s : ℝ) ^ 4 ≤ 55296 * (n : ℝ) ^ 6 * E := by
    calc (s : ℝ) ^ 4 = s * s ^ 3 := by ring
      _ ≤ (32 * (n : ℝ) ^ 2 * A) * s ^ 3 := by gcongr
      _ = 32 * (n : ℝ) ^ 2 * (A * s ^ 3) := by ring
      _ ≤ 32 * (n : ℝ) ^ 2 * (1728 * (n : ℝ) ^ 4 * E) := by gcongr
      _ = 55296 * (n : ℝ) ^ 6 * E := by ring
  rw [hEdef] at k3
  exact_mod_cast k3

theorem g_le (N mm : ℕ) (P0 : Finset (EuclideanSpace ℝ (Fin 2))) (hN : N ≤ P0.card)
    (h4 : NoFourOnALine P0) (h3 : ∀ Q ⊆ P0, NoThreeOnALine Q → Q.card ≤ mm) : g N ≤ mm := by
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hN
  apply csSup_le
  · refine ⟨0, fun P' _ _ => ⟨∅, Finset.empty_subset _, rfl, ?_⟩⟩
    intro S hS _
    rw [Finset.subset_empty.mp hS] at *
    simp_all
  · intro m hm
    obtain ⟨Q, hQ, hQc, hQ3⟩ := hm P hPc (fun S hS => h4 S (hS.trans hP))
    rw [← hQc]
    exact h3 Q (hQ.trans hP) hQ3


theorem iterate (c0 K0 : ℕ)
    (hsup : ∀ n : ℕ, 1 ≤ n → ∀ S ⊆ grid n, K0 * n ^ 2 ≤ S.card →
      S.card ^ 4 ≤ c0 * n ^ 6 * (edges S).card)
    (M q : ℕ) (hM : 2 ≤ M) (hq12 : 12 ≤ q) (hqc : c0 ≤ q) (hqK : K0 ≤ q) :
    ∀ k : ℕ, k ≤ 2 * M - 3 → ∃ Fam : Finset (Finset P3),
      Fam.card ≤ (q ^ (18 * M) + 1) ^ (72 * q ^ (10 * M + 3) * k) ∧
      (∀ C ∈ Fam, C ⊆ grid (q ^ (6 * M)) ∧ C.card ≤ q ^ (18 * M - k)) ∧
      ∀ I ⊆ grid (q ^ (6 * M)), Indep I → ∃ C ∈ Fam, I ⊆ C := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (12 : ℝ) ≤ q := by exact_mod_cast hq12
  have hqpos : (0 : ℝ) < q := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{grid (q ^ (6 * M))}, by simp, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      refine ⟨subset_rfl, ?_⟩
      rw [card_grid, ← pow_mul]
      exact le_of_eq (by congr 1; omega)
    · intro I hI _
      exact ⟨_, Finset.mem_singleton_self _, hI⟩
  | succ k ih =>
    intro hk
    obtain ⟨Fam, hFc, hFs, hFi⟩ := ih (by omega)
    set a : ℕ := 8 * M - k - 3 with ha
    set B : ℕ := (q ^ (18 * M) + 1) ^ (72 * q ^ (10 * M + 3)) with hB
    let p : ℝ := 1 / (q : ℝ) ^ a
    let D : ℝ := (q : ℝ) ^ (2 * a)
    have hqa : (0 : ℝ) < (q : ℝ) ^ a := by positivity
    have hp : 0 < p := by positivity
    have hp' : p ≤ 1 / 12 := by
      apply one_div_le_one_div_of_le (by norm_num)
      calc (12 : ℝ) ≤ q := hqR
        _ = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have hDp : D * p = (q : ℝ) ^ a := by
      simp only [D, p]
      rw [pow_mul', sq]
      field_simp
    have hDp2 : D * p ^ 2 = 1 := by
      simp only [D, p]
      rw [pow_mul', div_pow]
      field_simp
    have hstep : ∀ C ∈ Fam, ∃ K : Finset (Finset P3), K.card ≤ B ∧
        (∀ C' ∈ K, C' ⊆ C ∧ C'.card ≤ q ^ (18 * M - (k + 1))) ∧
        ∀ I ⊆ C, Indep I → ∃ C' ∈ K, I ⊆ C' := by
      intro C hC
      obtain ⟨hCg, hCc⟩ := hFs C hC
      have h2 : ∀ L ⊆ C, L.card = 2 →
          (((edges C).filter (fun e => L ⊆ e)).card : ℝ) ≤ D * p := by
        intro L _ hL
        rw [hDp]
        have h1 := codeg2 (q ^ (6 * M)) C hCg L hL
        have h1' : (q ^ (6 * M) : ℕ) ≤ q ^ a := Nat.pow_le_pow_right hq1 (by omega)
        exact_mod_cast h1.trans h1'
      obtain ⟨K, hKc, hKs, hKi⟩ := container_step C p D hp hp' h2 hDp2.ge
      refine ⟨K, ?_, ?_, hKi⟩
      · refine hKc.trans ?_
        have hC1 : C.card + 1 ≤ q ^ (18 * M) + 1 := by
          have : q ^ (18 * M - k) ≤ q ^ (18 * M) := Nat.pow_le_pow_right hq1 (by omega)
          omega
        have hfl : ⌊72 * p * C.card⌋₊ ≤ 72 * q ^ (10 * M + 3) := by
          have hle : 72 * p * C.card ≤ ((72 * q ^ (10 * M + 3) : ℕ) : ℝ) := by
            have hCr : (C.card : ℝ) ≤ (q : ℝ) ^ (18 * M - k) := by exact_mod_cast hCc
            have hsplit : (q : ℝ) ^ (18 * M - k) = (q : ℝ) ^ a * (q : ℝ) ^ (10 * M + 3) := by
              rw [← pow_add]; congr 1; omega
            calc 72 * p * C.card ≤ 72 * p * ((q : ℝ) ^ a * (q : ℝ) ^ (10 * M + 3)) := by
                  rw [← hsplit]; gcongr
              _ = ((72 * q ^ (10 * M + 3) : ℕ) : ℝ) := by
                  simp only [p]; push_cast; field_simp
          exact (Nat.floor_le_floor hle).trans (Nat.floor_natCast _).le
        calc (C.card + 1) ^ ⌊72 * p * C.card⌋₊ ≤ (q ^ (18 * M) + 1) ^ ⌊72 * p * C.card⌋₊ :=
              Nat.pow_le_pow_left hC1 _
          _ ≤ B := Nat.pow_le_pow_right (by omega) hfl
      · intro C' hC'
        obtain ⟨hC'C, hC'e⟩ := hKs C' hC'
        refine ⟨hC'C, ?_⟩
        have heN : (edges C').card ≤ q ^ (2 * a + (18 * M - k)) := by
          have : ((edges C').card : ℝ) ≤ (q : ℝ) ^ (2 * a + (18 * M - k)) := by
            calc ((edges C').card : ℝ) ≤ D * C.card := hC'e
              _ ≤ D * (q : ℝ) ^ (18 * M - k) := by
                  gcongr
                  exact_mod_cast hCc
              _ = (q : ℝ) ^ (2 * a + (18 * M - k)) := by simp only [D]; rw [pow_add]
          exact_mod_cast this
        by_cases hbig : K0 * (q ^ (6 * M)) ^ 2 ≤ C'.card
        · have hs := hsup (q ^ (6 * M)) (Nat.one_le_pow _ _ (by omega)) C'
            (hC'C.trans hCg) hbig
          have h4 : C'.card ^ 4 ≤ (q ^ (18 * M - (k + 1))) ^ 4 := by
            calc C'.card ^ 4 ≤ c0 * (q ^ (6 * M)) ^ 6 * (edges C').card := hs
              _ ≤ q * (q ^ (6 * M)) ^ 6 * q ^ (2 * a + (18 * M - k)) := by gcongr
              _ = q ^ (1 + 36 * M + (2 * a + (18 * M - k))) := by
                  ring
              _ ≤ q ^ (4 * (18 * M - (k + 1))) := Nat.pow_le_pow_right hq1 (by omega)
              _ = (q ^ (18 * M - (k + 1))) ^ 4 := by rw [pow_mul']
          exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h4
        · rw [not_le] at hbig
          have : K0 * (q ^ (6 * M)) ^ 2 ≤ q ^ (18 * M - (k + 1)) := by
            calc K0 * (q ^ (6 * M)) ^ 2 ≤ q * (q ^ (6 * M)) ^ 2 := by gcongr
              _ = q ^ (1 + 12 * M) := by ring
              _ ≤ q ^ (18 * M - (k + 1)) := Nat.pow_le_pow_right hq1 (by omega)
          omega
    choose! Kf hKf using hstep
    refine ⟨Fam.biUnion Kf, ?_, ?_, ?_⟩
    · calc (Fam.biUnion Kf).card ≤ ∑ C ∈ Fam, (Kf C).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ Fam, B := Finset.sum_le_sum fun C hC => (hKf C hC).1
        _ = Fam.card * B := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (q ^ (18 * M) + 1) ^ (72 * q ^ (10 * M + 3) * k) * B := by gcongr
        _ = (q ^ (18 * M) + 1) ^ (72 * q ^ (10 * M + 3) * (k + 1)) := by
            rw [hB, ← pow_add, mul_add, mul_one]
    · intro C' hC'
      obtain ⟨C, hC, hC'K⟩ := Finset.mem_biUnion.mp hC'
      obtain ⟨h1, h2⟩ := (hKf C hC).2.1 C' hC'K
      exact ⟨h1.trans (hFs C hC).1, h2⟩
    · intro I hI hInd
      obtain ⟨C, hC, hIC⟩ := hFi I hI hInd
      obtain ⟨C', hC', hIC'⟩ := (hKf C hC).2.2 I hIC hInd
      exact ⟨C', Finset.mem_biUnion.mpr ⟨C, hC, hC'⟩, hIC'⟩


theorem choose_pow_le (Z m q : ℕ) (p : ℝ) (hq : 3 ≤ q) (hp : 0 ≤ p)
    (hZm : (Z : ℝ) * p = m * (1 / (q : ℝ) ^ 2)) :
    (Z.choose m : ℝ) * p ^ m ≤ (1 / (q : ℝ)) ^ m := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  calc (Z.choose m : ℝ) * p ^ m ≤ (Z : ℝ) ^ m / (m.factorial : ℝ) * p ^ m := by
        gcongr
        exact Nat.choose_le_pow_div m Z
    _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * (1 / (q : ℝ) ^ 2) ^ m := by
        rw [div_mul_eq_mul_div, ← mul_pow, hZm, mul_pow]
        ring
    _ ≤ Real.exp m * (1 / (q : ℝ) ^ 2) ^ m := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ (by positivity) m
    _ = (Real.exp 1 / (q : ℝ) ^ 2) ^ m := by
        rw [← Real.exp_one_pow, ← mul_pow]
        ring
    _ ≤ (1 / (q : ℝ)) ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hqp]
        have := Real.exp_one_lt_d9
        nlinarith

theorem per_q (M : ℕ) (hM : 2 ≤ M) : ∃ q0 : ℕ, ∀ q ≥ q0, ∀ N : ℕ,
    2 * N ≤ q ^ (12 * M - 1) → g N ≤ q ^ (10 * M + 4) := by
  obtain ⟨c0, K0, _, hsup⟩ := supersat
  obtain ⟨C4, hC4⟩ := quads_card
  refine ⟨c0 + K0 + 12 + 56 * C4 * M + 18 * M + (18 * M + 1) * (144 * M), ?_⟩
  intro q hq N hN
  have hq12 : 12 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (12 : ℝ) ≤ q := by exact_mod_cast hq12
  have hqp : (0 : ℝ) < q := by linarith
  set n := q ^ (6 * M) with hn
  have hn1 : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨Fam, hFc, hFs, hFi⟩ := iterate c0 K0 hsup M q hM hq12 (by omega) (by omega)
    (2 * M - 3) le_rfl
  have hZ : ∀ C ∈ Fam, C.card ≤ q ^ (16 * M + 3) := fun C hC =>
    (hFs C hC).2.trans (le_of_eq (by congr 1; omega))
  set m : ℕ := q ^ (10 * M + 4) with hm
  set p : ℝ := 1 / (q : ℝ) ^ (6 * M + 1) with hp
  set T : ℝ := (q : ℝ) ^ (12 * M - 1) / 2 with hT
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have hgc : ((grid n).card : ℝ) = (q : ℝ) ^ (18 * M) := by
    simp only [card_grid, hn]; push_cast; ring
  have hpV : p * (q : ℝ) ^ (18 * M) = (q : ℝ) ^ (12 * M - 1) := by
    rw [hp, show 18 * M = (12 * M - 1) + (6 * M + 1) by omega, pow_add]
    field_simp
    ring
  -- quadruple term
  have hlog : Nat.log 2 n ≤ 6 * M * q := by
    have h1 : n ≤ 2 ^ (6 * M * q) := by
      calc n = q ^ (6 * M) := hn
        _ ≤ (2 ^ q) ^ (6 * M) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (6 * M * q) := by rw [← pow_mul, mul_comm]
    calc Nat.log 2 n ≤ Nat.log 2 (2 ^ (6 * M * q)) := Nat.log_mono_right h1
      _ = 6 * M * q := Nat.log_pow (by norm_num) _
  have hQn : 8 * (quads (grid n)).card ≤ q ^ (36 * M + 3) := by
    have h1 := hC4 n hn1
    have h2 : 56 * C4 * M ≤ q := by omega
    have hn6 : n ^ 6 = q ^ (36 * M) := by rw [hn, ← pow_mul]; congr 1; ring
    calc 8 * (quads (grid n)).card ≤ 8 * (C4 * n ^ 6 * (6 * M * q + 1)) := by
          have := Nat.mul_le_mul_left (C4 * n ^ 6) (show Nat.log 2 n + 1 ≤ 6 * M * q + 1 by omega)
          omega
      _ ≤ 8 * (C4 * n ^ 6 * (7 * M * q)) := by gcongr; nlinarith
      _ = (56 * C4 * M) * q * n ^ 6 := by ring
      _ ≤ q * q * n ^ 6 := by gcongr
      _ ≤ q * q * q * n ^ 6 := by
          have : q * q * n ^ 6 * 1 ≤ q * q * n ^ 6 * q := Nat.mul_le_mul_left _ hq1
          nlinarith
      _ = q ^ (36 * M + 3) := by rw [hn6]; ring
  have hQ : p ^ 4 * (quads (grid n)).card ≤ (q : ℝ) ^ (12 * M - 1) / 8 := by
    have h1 : (8 : ℝ) * (quads (grid n)).card ≤ (q : ℝ) ^ (36 * M + 3) := by exact_mod_cast hQn
    have h2 : (q : ℝ) ^ (36 * M + 3) = (q : ℝ) ^ (12 * M - 1) * ((q : ℝ) ^ (6 * M + 1)) ^ 4 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h2] at h1
    have h3 : (0 : ℝ) < ((q : ℝ) ^ (6 * M + 1)) ^ 4 := by positivity
    rw [hp, div_pow, one_pow, one_div_mul_eq_div, div_le_div_iff₀ h3 (by norm_num)]
    linarith
  -- danger term
  have hVF : (grid n).card * Fam.card ≤ q ^ m := by
    have hb : q ^ (18 * M) + 1 ≤ q ^ (18 * M + 1) := by
      rw [pow_succ]
      have : 1 ≤ q ^ (18 * M) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hE : 72 * q ^ (10 * M + 3) * (2 * M - 3) ≤ 144 * M * q ^ (10 * M + 3) := by
      have : 72 * (2 * M - 3) ≤ 144 * M := by omega
      calc 72 * q ^ (10 * M + 3) * (2 * M - 3) = q ^ (10 * M + 3) * (72 * (2 * M - 3)) := by ring
        _ ≤ q ^ (10 * M + 3) * (144 * M) := Nat.mul_le_mul_left _ this
        _ = 144 * M * q ^ (10 * M + 3) := by ring
    have hq3 : 1 ≤ q ^ (10 * M + 3) := Nat.one_le_pow _ _ (by omega)
    have hexp : 18 * M + (18 * M + 1) * (144 * M * q ^ (10 * M + 3)) ≤ m := by
      have h4 : m = q * q ^ (10 * M + 3) := by rw [hm, pow_succ]; ring
      rw [h4]
      have h5 : 18 * M + (18 * M + 1) * (144 * M) ≤ q := by omega
      nlinarith
    calc (grid n).card * Fam.card ≤ q ^ (18 * M) *
          (q ^ (18 * M + 1)) ^ (144 * M * q ^ (10 * M + 3)) := by
          rw [card_grid, hn, ← pow_mul, show 6 * M * 3 = 18 * M by ring]
          gcongr
          calc Fam.card ≤ (q ^ (18 * M) + 1) ^ (72 * q ^ (10 * M + 3) * (2 * M - 3)) := hFc
            _ ≤ (q ^ (18 * M + 1)) ^ (72 * q ^ (10 * M + 3) * (2 * M - 3)) :=
                Nat.pow_le_pow_left hb _
            _ ≤ (q ^ (18 * M + 1)) ^ (144 * M * q ^ (10 * M + 3)) :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hE
      _ = q ^ (18 * M + (18 * M + 1) * (144 * M * q ^ (10 * M + 3))) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ q ^ m := Nat.pow_le_pow_right hq1 hexp
  have hch : ((q ^ (16 * M + 3)).choose m : ℝ) * p ^ m ≤ (1 / (q : ℝ)) ^ m := by
    apply choose_pow_le _ _ _ _ (by omega) hp0.le
    rw [hp, hm]
    push_cast
    rw [show 16 * M + 3 = (10 * M + 2) + (6 * M + 1) by omega, pow_add,
      show 10 * M + 4 = (10 * M + 2) + 2 by omega, pow_add]
    field_simp <;> ring
  have hD : ((grid n).card : ℝ) * Fam.card * ((q ^ (16 * M + 3)).choose m) * p ^ m ≤ 1 := by
    have h1 : ((grid n).card : ℝ) * Fam.card ≤ (q : ℝ) ^ m := by exact_mod_cast hVF
    calc ((grid n).card : ℝ) * Fam.card * ((q ^ (16 * M + 3)).choose m) * p ^ m
        = ((grid n).card : ℝ) * Fam.card * (((q ^ (16 * M + 3)).choose m) * p ^ m) := by ring
      _ ≤ (q : ℝ) ^ m * (1 / (q : ℝ)) ^ m := by gcongr
      _ = 1 := by rw [← mul_pow, mul_one_div_cancel hqp.ne', one_pow]
  have hbig : (8 : ℝ) ≤ (q : ℝ) ^ (12 * M - 1) := by
    calc (8 : ℝ) ≤ q := by linarith
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ (12 * M - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have key : p ^ 4 * (quads (grid n)).card + (grid n).card * Fam.card *
      ((q ^ (16 * M + 3)).choose m) * p ^ m < p * (grid n).card - T := by
    have hpV' : p * ((grid n).card : ℝ) = (q : ℝ) ^ (12 * M - 1) := by rw [hgc, hpV]
    rw [hpV', hT]
    linarith
  obtain ⟨S, hSV, hST, hSQ, hSC⟩ := exists_good (grid n) (quads (grid n))
    (fun e he => Finset.mem_powerset.mp (Finset.mem_filter.mp he).1) Fam (fun C hC => (hFs C hC).1)
    _ m hZ p T hp0 hp1
    (by positivity) key (fun e he => (Finset.mem_filter.mp he).2.1)
  obtain ⟨φ, hinj, hcol⟩ := projection n
  have hinjS : Set.InjOn φ S := hinj.mono hSV
  apply g_le N m (S.image φ)
  · rw [Finset.card_image_of_injOn hinjS]
    have : (2 * N : ℝ) ≤ (q : ℝ) ^ (12 * M - 1) := by exact_mod_cast hN
    have : (N : ℝ) < S.card := by linarith
    exact_mod_cast this.le
  · intro S4 hS4 hc4 hcol4
    let e := S.filter (fun x => φ x ∈ S4)
    have heS : e ⊆ S := Finset.filter_subset _ _
    have himg : e.image φ = S4 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, e]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS4 hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hec : e.card = 4 := by
      rw [← hc4, ← himg, Finset.card_image_of_injOn (hinjS.mono heS)]
    apply hSQ e _ heS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (heS.trans hSV), hec, ?_⟩
    intro x hx y hy z hz
    refine (hcol x (hSV (heS hx)) y (hSV (heS hy)) z (hSV (heS hz))).mp ?_
    apply hcol4.subset
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    have hmem : ∀ v ∈ e, φ v ∈ (S4 : Set (EuclideanSpace ℝ (Fin 2))) := fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp hv).2
    rcases hw with rfl | rfl | rfl
    · exact hmem x hx
    · exact hmem y hy
    · exact hmem z hz
  · intro Q hQ hQ3
    let I := S.filter (fun x => φ x ∈ Q)
    have hIS : I ⊆ S := Finset.filter_subset _ _
    have himg : I.image φ = Q := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, I]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hQ hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hIc : I.card = Q.card := by
      rw [← himg, Finset.card_image_of_injOn (hinjS.mono hIS)]
    have hInd : Indep I := by
      intro e heI he3 hall
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp he3
      have hx : x ∈ I := heI (by simp)
      have hy : y ∈ I := heI (by simp)
      have hz : z ∈ I := heI (by simp)
      apply hQ3 (Finset.image φ {x, y, z})
      · rw [← himg]; exact Finset.image_subset_image heI
      · rw [Finset.card_image_of_injOn (hinjS.mono (heI.trans hIS))]
        exact Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      · have := (hcol x (hSV (hIS hx)) y (hSV (hIS hy)) z (hSV (hIS hz))).mpr
          (hall x (by simp) y (by simp) z (by simp))
        simpa [Finset.coe_image, Set.image_insert_eq, Set.image_singleton] using this
    obtain ⟨C, hC, hIC⟩ := hFi I (hIS.trans hSV) hInd
    have h1 : I ⊆ C ∩ S := Finset.subset_inter hIC hIS
    have h2 := Finset.card_le_card h1
    have h3 := hSC C hC
    rw [← hIc]
    exact (h2.trans_lt h3).le

theorem main_H2 : OMA.R_erdos_589_R1_H2_R1.H2 := by
  intro ε hε
  set M : ℕ := max 2 ⌈1 / ε⌉₊ with hMdef
  have hM : 2 ≤ M := le_max_left _ _
  have hMε : 1 ≤ ε * M := by
    have h1 : 1 / ε ≤ (M : ℝ) := by
      calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ M := by exact_mod_cast le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    linarith
  set K : ℕ := 12 * M - 1 with hKdef
  have hKR : (K : ℝ) = 12 * M - 1 := by
    rw [hKdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hKpos : (0 : ℝ) < K := by
    rw [hKR]; have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hexp : ((10 * M + 4 : ℕ) : ℝ) / K ≤ 5 / 6 + ε := by
    rw [div_le_iff₀ hKpos, hKR]
    push_cast
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  obtain ⟨q0, hq0⟩ := per_q M hM
  set s : ℝ := 5 / 6 + ε with hs
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (10 * M + 4) * (2 : ℝ) ^ s) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (q0 ^ K))] with N hN
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hNq : q0 ^ K ≤ N := le_of_max_le_right hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set x : ℝ := (2 * (N : ℝ)) ^ (1 / (K : ℝ)) with hx
  have h2N : (1 : ℝ) ≤ 2 * N := by linarith
  have hx1 : 1 ≤ x := Real.one_le_rpow h2N (by positivity)
  have hxK : x ^ K = 2 * N := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hKpos.ne', Real.rpow_one]
  set q : ℕ := ⌈x⌉₊ with hq
  have hqx : x ≤ q := Nat.le_ceil x
  have hqx2 : (q : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hqq0 : q0 ≤ q := by
    have h1 : (q0 : ℝ) ≤ x := by
      have hK0 : K ≠ 0 := by omega
      have h2 : ((q0 : ℝ) ^ K) ≤ 2 * N := by
        have : ((q0 ^ K : ℕ) : ℝ) ≤ N := by exact_mod_cast hNq
        push_cast at this; linarith
      by_contra hlt
      push Not at hlt
      have h3 : x ^ K < (q0 : ℝ) ^ K :=
        pow_lt_pow_left₀ hlt (by linarith) hK0
      linarith
    exact_mod_cast h1.trans hqx
  have h2Nq : 2 * N ≤ q ^ K := by
    have : (2 * N : ℝ) ≤ (q : ℝ) ^ K := by
      rw [← hxK]; exact pow_le_pow_left₀ (by linarith) hqx K
    exact_mod_cast this
  have hg := hq0 q hqq0 N h2Nq
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hgR : (g N : ℝ) ≤ (q : ℝ) ^ (10 * M + 4) := by exact_mod_cast hg
  calc (g N : ℝ) ≤ (q : ℝ) ^ (10 * M + 4) := hgR
    _ ≤ (2 * x) ^ (10 * M + 4) := pow_le_pow_left₀ (by positivity) hqx2 _
    _ = (2 : ℝ) ^ (10 * M + 4) * (2 * (N : ℝ)) ^ (((10 * M + 4 : ℕ) : ℝ) / K) := by
        rw [mul_pow, hx, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / (K : ℝ))),
          ← Real.rpow_mul (by positivity)]
        congr 2 <;> ring
    _ ≤ (2 : ℝ) ^ (10 * M + 4) * (2 * (N : ℝ)) ^ s := by
        gcongr
    _ = (2 : ℝ) ^ (10 * M + 4) * (2 : ℝ) ^ s * (N : ℝ) ^ s := by
        rw [Real.mul_rpow (by norm_num) (by positivity)] <;> ring

end E589

theorem OMA.solution : OMA.R_erdos_589_R1_H2_R1.H2 := E589.main_H2
