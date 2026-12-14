import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ajghergich, with OpenAI Codex and GPT-6.3 Astra.
-- Substantial excerpts and adaptations of @jleguina's W33 proof (PR 67185),
-- including @dasante78's affine lemmas (PR 11523). The published reductions
-- are by @MrSeizy and @jleguina. The W33 source credits appear below.
-- Use powers of -3 to order the eight residues. Large classes reduce to
-- equal-size subset sums. The remaining residue counts are excluded by
-- checked inequalities. See the final theorem for the exact assertion.

-- Statement
namespace SixRows

abbrev Row := List Int

def rows : List Row :=
  [[0, 1, 6, 9, 12], [0, 6, 9, 11, 12], [1, 2, 6, 9, 12],
   [1, 3, 6, 11, 12], [0, 1, 2, 4, 7], [5, 8, 10, 11, 12]]

def pairSums (g : Row) : List Int :=
  g.flatMap fun x => (g.filter fun y => decide (x < y)).map fun y => x + y

def eligible (g : Row) : Bool :=
  g.length == 5 && g.eraseDups.length == 5 &&
  (g.all fun x => decide (0 ≤ x ∧ x ≤ 12)) &&
  (pairSums g).eraseDups.length == 10

def f0 (g : Row) : List Int :=
  let p := pairSums g
  p.flatMap fun a => p.map fun b => a - b

def f2 (g : Row) : List Int :=
  pairSums g ++ g.flatMap fun x =>
    (g.filter fun y => x != y).map fun y => g.sum - 2 * x - y

def sumPool (gs : List Row) : List Int :=
  (gs.flatMap f2).eraseDups

def noCommonSum (gs : List Row) : Bool :=
  (sumPool gs).all fun s => gs.any fun g => !(f2 g).contains s

def pair (gs : List Row) (d : Nat) (s : Int) : Bool :=
  gs.all fun g => (f0 g).contains (Int.ofNat d) || (f2 g).contains s

def offsets (gs : List Row) (d : Nat) (s : Int) : List Nat :=
  (List.range (d + 1)).filter fun j =>
    pair gs j (s - d + j) && pair gs (d - j) (s + j)

def checkDiameter (gs : List Row) (d : Nat) : Bool :=
  (gs.any fun g => !(f0 g).contains (Int.ofNat d)) &&
  (sumPool gs).all fun s =>
    (s - d) % 2 != 1 || !(pair gs d s) || (offsets gs d s).length < 12

def EndpointObstruction : Prop :=
  rows.all eligible = true ∧
  noCommonSum rows = true ∧
  (List.range 12).all (fun i => checkDiameter rows (11 + i)) = true

end SixRows

-- Proof
namespace SixRows

theorem endpoint_obstruction : EndpointObstruction := by
  unfold EndpointObstruction
  decide +kernel


end SixRows

-- PairStatement
namespace SixRows

def NoIntegralPoints (B : Finset ℚ) : Prop :=
  ∀ b ∈ B, ∀ z : ℤ, b ≠ (z : ℚ)

def Compatible (B : Finset ℚ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u < v → ∀ g ∈ rows,
    (∃ z ∈ f0 g, v - u = (z : ℚ)) ∨
    (∃ z ∈ f2 g, u + v = (z : ℚ))

def PairBound : Prop :=
  ∀ B : Finset ℚ, NoIntegralPoints B → Compatible B → B.card ≤ 11

end SixRows

-- PairProof
namespace SixRows

private theorem differenceTable :
    (rows.all fun g => (f0 g).contains 0 &&
      (f0 g).all fun z => decide (z ≤ 22)) = true := by
  decide +kernel

private theorem inPool {g : Row} {z : ℤ} (hg : g ∈ rows) (hz : z ∈ f2 g) :
    z ∈ sumPool rows :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨g, hg, hz⟩)

private theorem rowAlternative {B : Finset ℚ} (h : Compatible B)
    {u v : ℚ} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≤ v) (g : Row) (hg : g ∈ rows) :
    (∃ z ∈ f0 g, v - u = (z : ℚ)) ∨ (∃ z ∈ f2 g, u + v = (z : ℚ)) := by
  rcases huv.eq_or_lt with rfl | hlt
  · have h0 := List.all_eq_true.mp differenceTable g hg
    rw [Bool.and_eq_true] at h0
    exact Or.inl ⟨0, List.contains_iff_mem.mp h0.1, by simp⟩
  · exact h u hu v hv hlt g hg

-- If no row realizes the difference, all rows must realize the same sum.
private theorem distance {B : Finset ℚ} (h : Compatible B)
    {u v : ℚ} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≤ v) :
    ∃ d : ℕ, d ≤ 22 ∧ v - u = (d : ℚ) := by
  have hex : ∃ g ∈ rows, ∃ z ∈ f0 g, v - u = (z : ℚ) := by
    by_contra hn
    have hs : ∀ g ∈ rows, ∃ z ∈ f2 g, u + v = (z : ℚ) := by
      intro g hg
      exact (rowAlternative h hu hv huv g hg).resolve_left fun hz => hn ⟨g, hg, hz⟩
    have hfirst : [0, 1, 6, 9, 12] ∈ rows := by decide +kernel
    obtain ⟨z, hz, he⟩ := hs _ hfirst
    have hm := List.all_eq_true.mp endpoint_obstruction.2.1 z (inPool hfirst hz)
    obtain ⟨g, hg, hmiss⟩ := List.any_eq_true.mp hm
    obtain ⟨w, hw, he'⟩ := hs g hg
    have hwz : w = z := Int.cast_inj.mp (he'.symm.trans he)
    subst w
    simp at hmiss
    exact hmiss hw
  obtain ⟨g, hg, z, hz, he⟩ := hex
  have ht := List.all_eq_true.mp differenceTable g hg
  rw [Bool.and_eq_true] at ht
  have h22 : z ≤ 22 := of_decide_eq_true (List.all_eq_true.mp ht.2 z hz)
  have hzq : (0 : ℚ) ≤ (z : ℚ) := he ▸ sub_nonneg.mpr huv
  have hnonneg : 0 ≤ z := by exact_mod_cast hzq
  refine ⟨z.toNat, by omega, he.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm

private theorem passes {B : Finset ℚ} (h : Compatible B)
    {u v : ℚ} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≤ v)
    {d : ℕ} {s : ℤ} (hd : v - u = (d : ℚ)) (hs : u + v = (s : ℚ)) :
    pair rows d s = true := by
  apply List.all_eq_true.mpr
  intro g hg
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
  rcases rowAlternative h hu hv huv g hg with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · have hzd : z = Int.ofNat d := by exact_mod_cast he.symm.trans hd
    exact Or.inl (hzd ▸ hz)
  · have hzs : z = s := Int.cast_inj.mp (he.symm.trans hs)
    exact Or.inr (hzs ▸ hz)

private theorem cardOfCover {B : Finset ℚ} {a : ℚ} {L : List ℕ}
    (h : ∀ b ∈ B, ∃ j ∈ L, b - a = (j : ℚ)) : B.card ≤ L.length := by
  have hsub : B ⊆ L.toFinset.image (fun j : ℕ => (j : ℚ) + a) := by
    intro b hb
    obtain ⟨j, hj, he⟩ := h b hb
    exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr hj, (sub_eq_iff_eq_add.mp he).symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans L.toFinset_card_le)

private theorem endpointSum {B : Finset ℚ} (hi : NoIntegralPoints B) (h : Compatible B)
    {a c : ℚ} (ha : a ∈ B) (hc : c ∈ B) (hac : a ≤ c)
    {d : ℕ} (hd : c - a = (d : ℚ)) (h11 : 11 ≤ d) (h22 : d ≤ 22) :
    ∃ s : ℤ, a + c = (s : ℚ) ∧ (offsets rows d s).length < 12 := by
  have hcheck := List.all_eq_true.mp endpoint_obstruction.2.2 (d - 11)
    (List.mem_range.mpr (by omega))
  rw [show 11 + (d - 11) = d by omega] at hcheck
  unfold checkDiameter at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨g, hg, hmiss⟩ := List.any_eq_true.mp hcheck.1
  simp at hmiss
  have hsum : ∃ s ∈ f2 g, a + c = (s : ℚ) := by
    apply (rowAlternative h ha hc hac g hg).resolve_left
    rintro ⟨z, hz, he⟩
    have hzd : z = Int.ofNat d := by exact_mod_cast he.symm.trans hd
    subst z
    exact hmiss hz
  obtain ⟨s, hs, he⟩ := hsum
  have hpar : (s - d) % 2 = 1 := by
    by_contra hn
    let k : ℤ := (s - d) / 2
    have hk : s - d = 2 * k := by unfold k; omega
    have hkq := congrArg (fun z : ℤ => (z : ℚ)) hk
    push_cast at hkq
    exact hi a ha k (by linarith)
  have hpass := passes h ha hc hac hd he
  have hlen := List.all_eq_true.mp hcheck.2 s (inPool hg hs)
  refine ⟨s, he, ?_⟩
  simpa [hpar, hpass] using hlen

theorem pair_bound : PairBound := by
  intro B hi h
  by_cases hB : B.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hB]
  let a := B.min' hB
  let c := B.max' hB
  have ha : a ∈ B := B.min'_mem hB
  have hc : c ∈ B := B.max'_mem hB
  have hac : a ≤ c := B.min'_le c hc
  obtain ⟨d, h22, hd⟩ := distance h ha hc hac
  have hcover : ∀ b ∈ B, ∃ j : ℕ, j ≤ d ∧ b - a = (j : ℚ) := by
    intro b hb
    obtain ⟨j, _, hj⟩ := distance h ha hb (B.min'_le b hb)
    have hbc : b ≤ c := B.le_max' b hb
    have hjd : (j : ℚ) ≤ (d : ℚ) := by linarith
    exact ⟨j, by exact_mod_cast hjd, hj⟩
  by_cases h11 : 11 ≤ d
  case neg =>
    have hlen : (List.range (d + 1)).length ≤ 11 := by rw [List.length_range]; omega
    apply le_trans _ hlen
    apply cardOfCover (a := a)
    intro b hb
    obtain ⟨j, hj, he⟩ := hcover b hb
    exact ⟨j, List.mem_range.mpr (by omega), he⟩
  obtain ⟨s, hs, hlen⟩ := endpointSum hi h ha hc hac hd h11 h22
  have hshort : (offsets rows d s).length ≤ 11 := by omega
  apply le_trans _ hshort
  apply cardOfCover (a := a)
  intro b hb
  obtain ⟨j, hj, he⟩ := hcover b hb
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, he⟩
  rw [Bool.and_eq_true]
  constructor
  · apply passes h ha hb (B.min'_le b hb) he
    push_cast
    linarith
  · apply passes h hb hc (B.le_max' b hb)
    · rw [Nat.cast_sub hj]
      linarith
    · push_cast
      linarith


end SixRows

-- BridgeStatement
namespace SixRows

def ternary : List ℤ := [-1, 0, 1]

structure RowTerm where
  coeffSum : ℤ
  weightedSum : ℤ
  nontrivial : Bool

def rowTerms : Row → List RowTerm
  | [] => [⟨0, 0, false⟩]
  | x :: xs =>
    (rowTerms xs).flatMap fun t =>
      ternary.map fun c =>
        ⟨t.coeffSum + c, t.weightedSum + c * x, t.nontrivial || c != 0⟩

def HasRelation (g : Row) (u v : ℚ) : Prop :=
  ∃ t ∈ rowTerms g, ∃ a ∈ ternary, ∃ b ∈ ternary,
    t.coeffSum + a + b = 0 ∧
    (t.nontrivial = true ∨ a ≠ 0 ∨ b ≠ 0) ∧
    (t.weightedSum : ℚ) + (a : ℚ) * u + (b : ℚ) * v = 0

def ProgressionBridge : Prop :=
  ∀ B : Finset ℚ, 12 ≤ B.card → NoIntegralPoints B →
    ∃ u ∈ B, ∃ v ∈ B, u < v ∧ ∃ g ∈ rows, ¬ HasRelation g u v

end SixRows

-- BridgeProof
namespace SixRows

-- The row coefficients can total 0, 2 or -2 when both endpoint coefficients
-- vanish or both are nonzero. Check precisely those cases on the six rows.
private theorem term_table :
    ∀ g ∈ rows, ∀ t ∈ rowTerms g,
      (t.coeffSum = 0 →
        t.weightedSum ∈ f0 g ∧ -t.weightedSum ∈ f0 g ∧
        (t.weightedSum = 0 → t.nontrivial = false)) ∧
      (t.coeffSum = 2 → t.weightedSum ∈ f2 g) ∧
      (t.coeffSum = -2 → -t.weightedSum ∈ f2 g) := by
  decide +kernel

private theorem relation_alternative {g : Row} {u v : ℚ} (hg : g ∈ rows)
    (hu : ∀ z : ℤ, u ≠ (z : ℚ)) (hv : ∀ z : ℤ, v ≠ (z : ℚ))
    (hr : HasRelation g u v) :
    (∃ z ∈ f0 g, v - u = (z : ℚ)) ∨ (∃ z ∈ f2 g, u + v = (z : ℚ)) := by
  obtain ⟨t, ht, a, ha, b, hb, hbal, hnon, he⟩ := hr
  obtain ⟨hz, hp, hn⟩ := term_table g hg t ht
  simp [ternary] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    norm_num at he
  · exact Or.inr ⟨t.weightedSum, hp (by omega), by linarith⟩
  · exact (hu t.weightedSum (by linarith)).elim
  · exact Or.inl ⟨-t.weightedSum, (hz (by omega)).2.1, by push_cast; linarith⟩
  · exact (hv t.weightedSum (by linarith)).elim
  · have hflag := (hz (by omega)).2.2 (by exact_mod_cast he)
    simp [hflag] at hnon
  · exact (hv (-t.weightedSum) (by push_cast; linarith)).elim
  · exact Or.inl ⟨t.weightedSum, (hz (by omega)).1, by linarith⟩
  · exact (hu (-t.weightedSum) (by push_cast; linarith)).elim
  · exact Or.inr ⟨-t.weightedSum, hn (by omega), by push_cast; linarith⟩

theorem progression_bridge : ProgressionBridge := by
  intro B hcard hno
  by_contra h
  have hc : Compatible B := by
    intro u hu v hv huv g hg
    apply relation_alternative hg (hno u hu) (hno v hv)
    by_contra hr
    exact h ⟨u, hu, v, hv, huv, g, hg, hr⟩
  have hle := pair_bound B hno hc
  omega


end SixRows

-- Core963
-- Begin quoted header from @jleguina on W33. The original authorship statements refer to W33.
-- Step Erdos963.erdos_963.parts.ii.R1.H4.R1.H1.R1.H1: a set of integers congruent to 1 mod 4 with
-- no dissociated 7-subset has at most 32 elements (W33.w33 below).
--
-- Credit. The following lemmas of this file are taken, with their names unchanged, from the merged
-- proof of Erdos963.erdos_963.parts.ii.R1.H2 by @dasante78 (pull 11523; there they are private
-- declarations of the namespace Erdos963H2): Aff, aff_of_card_le_three, aff_neg, aff_four_iff,
-- sorted_list_strict, finset_card_three_sorted, finset_card_four_sorted, mod_two_split,
-- two_adic_split, subset_sum_congr, split_parity, aff_insert_of_split, aff_union_of_split_le_three,
-- exists_aff_four, pair_diff_sum_three, pair_diff_sum_two, exists_aff_five_of_four_four_aux,
-- exists_aff_five, exists_aff_six_of_h3_pair_aux, exists_aff_six_of_h3_pair, exists_aff_six,
-- exists_two_aff_four and exists_two_aff_five. The statement of classify_seven_no_aff_five is the
-- one of that file; its proof here is new. Everything else in this file is ours. The reduction
-- chain above this step is by @MrSeizy (Erdos963.erdos_963.parts.ii.R1) and by us.
-- End quoted header. This file contains selected parts of W33.

open Finset
namespace W33
def Aff (M : Finset ℤ) : Prop :=
  ∀ T ⊆ M, ∀ S ⊆ M, Disjoint T S → T.card = S.card → T.sum id = S.sum id → T = S
def Form (G : Finset ℤ) (σ v : ℤ) : Prop :=
  ∃ T ⊆ G, ∃ S ⊆ G, Disjoint T S ∧ (T.card : ℤ) - S.card = σ ∧ v = T.sum id - S.sum id
def aff (r q : ℤ) (x : ℤ) : ℤ := r + q * x
def Free (k : ℕ) (X : Finset ℤ) : Prop := ∀ F ⊆ X, F.card = k → ¬ Aff F
end W33

-- Base963
-- Extracted from @jleguina’s W33 proof with the original credits in Core963.
open Finset
namespace W33
lemma aff_of_card_le_three {M : Finset ℤ} (hM : M.card ≤ 3) : Aff M := by
  intro T hT S hS hdisj hc hsum
  have hle : T.card + S.card ≤ M.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hT hS)
  by_cases h0 : T.card = 0
  · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
  · have h1 : T.card = 1 := by omega
    obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    simp only [sum_singleton, id_eq] at hsum
    rw [hsum]
lemma Aff.mono {M N : Finset ℤ} (h : M ⊆ N) (hN : Aff N) : Aff M :=
  fun T hT S hS hd hc hs => hN T (hT.trans h) S (hS.trans h) hd hc hs
lemma mod_two_split {x r q : ℤ} (h : x ≡ r [ZMOD q]) :
    (x ≡ r [ZMOD 2 * q]) ∨ (x ≡ r + q [ZMOD 2 * q]) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  by_cases hk0 : k % 2 = 0
  · left
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) := by omega
    rw [show r - x = -(x - r) by ring, hk]
    nth_rw 1 [he]
    ring
  · right
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) + 1 := by omega
    rw [show r + q - x = q - (x - r) by ring, hk]
    nth_rw 1 [he]
    ring
lemma two_adic_split {X : Finset ℤ} (hX : 2 ≤ X.card) :
    ∃ (X₀ X₁ : Finset ℤ) (q r : ℤ), 0 < q ∧ X₀ ⊆ X ∧ X₁ ⊆ X ∧ Disjoint X₀ X₁ ∧
      X₀ ∪ X₁ = X ∧ X₀.Nonempty ∧ X₁.Nonempty ∧ X₁.card ≤ X₀.card ∧
      (∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) ∧ (∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q]) := by
  classical
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  let bad (m : ℕ) : Prop := ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD (2 : ℤ) ^ m])
  have hex : ∃ m, bad m := by
    refine ⟨(x₀ - x₁).natAbs, ?_⟩
    intro hall
    have hd := (hall x₁ hx₁).dvd
    have hd' : (2 : ℕ) ^ (x₀ - x₁).natAbs ∣ (x₀ - x₁).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hp : 0 < (x₀ - x₁).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := Nat.le_of_dvd hp hd'
    have hlt : (x₀ - x₁).natAbs < 2 ^ (x₀ - x₁).natAbs := Nat.lt_two_pow_self
    omega
  let m := Nat.find hex
  have hm0 : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    have hf : bad m := Nat.find_spec hex
    rw [hm] at hf
    exact hf (fun x _ ↦ by simp [Int.ModEq])
  let q : ℤ := (2 : ℤ) ^ (m - 1)
  have hq : 0 < q := by positivity
  have hXq : ∀ x ∈ X, x ≡ x₀ [ZMOD q] := by
    by_contra hh
    exact Nat.find_min hex (show m - 1 < m by omega) hh
  have hnot : ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD 2 * q]) := by
    have hpow : 2 * q = (2 : ℤ) ^ m := by
      dsimp only [q]
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    exact Nat.find_spec hex
  let A := X.filter (fun x ↦ x ≡ x₀ [ZMOD 2 * q])
  let B := X.filter (fun x ↦ ¬ (x ≡ x₀ [ZMOD 2 * q]))
  have hA : A ⊆ X := filter_subset _ _
  have hB : B ⊆ X := filter_subset _ _
  have hdisj : Disjoint A B := disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hunion : A ∪ B = X := filter_union_filter_not_eq _ _
  have hAne : A.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, Int.ModEq.refl _⟩⟩
  have hBne : B.Nonempty := by
    push Not at hnot
    obtain ⟨y, hyX, hyn⟩ := hnot
    exact ⟨y, mem_filter.mpr ⟨hyX, hyn⟩⟩
  have hAmod : ∀ x ∈ A, x ≡ x₀ [ZMOD 2 * q] := fun x hx ↦ (mem_filter.mp hx).2
  have hBmod : ∀ x ∈ B, x ≡ x₀ + q [ZMOD 2 * q] := fun x hx ↦
    (mod_two_split (hXq x (hB hx))).resolve_left (mem_filter.mp hx).2
  by_cases hle : B.card ≤ A.card
  · exact ⟨A, B, q, x₀, hq, hA, hB, hdisj, hunion, hAne, hBne, hle, hAmod, hBmod⟩
  · refine ⟨B, A, q, x₀ + q, hq, hB, hA, hdisj.symm, by rw [union_comm, hunion],
      hBne, hAne, by omega, hBmod, ?_⟩
    intro x hx
    exact (hAmod x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
lemma subset_sum_congr {F T : Finset ℤ} (hT : T ⊆ F) {q r : ℤ}
    (hF : ∀ x ∈ F, x ≡ r [ZMOD q]) : T.sum id ≡ (T.card : ℤ) * r [ZMOD q] := by
  simpa using (Int.ModEq.sum (s := T) (f := id) (g := fun _ ↦ r)
    (fun x hx ↦ hF x (hT hx)))
lemma split_parity {A B : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hA : ∀ x ∈ A, x ≡ r [ZMOD 2 * q]) (hB : ∀ x ∈ B, x ≡ r + q [ZMOD 2 * q]) :
    Disjoint A B ∧
    ∀ T ⊆ A ∪ B, ∀ S ⊆ A ∪ B, T.card = S.card → T.sum id = S.sum id →
      (T ∩ B).card % 2 = (S ∩ B).card % 2 := by
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    have h := (hA x hxA).symm.trans (hB x hxB)
    obtain ⟨k, hk⟩ := h.dvd
    have : q = 2 * q * k := by linarith
    have : 2 * k = 1 := mul_left_cancel₀ (ne_of_gt hq) (by linarith)
    omega
  refine ⟨hAB, ?_⟩
  have hdecomp : ∀ U ⊆ A ∪ B,
      U.sum id ≡ (U.card : ℤ) * r + ((U ∩ B).card : ℤ) * q [ZMOD 2 * q] := by
    intro U hU
    have he : (U ∩ A) ∪ (U ∩ B) = U := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hz
        rcases mem_union.mp (hU hz) with h1 | h1
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h1⟩
    have hd : Disjoint (U ∩ A) (U ∩ B) := hAB.mono inter_subset_right inter_subset_right
    have hsumU : U.sum id = (U ∩ A).sum id + (U ∩ B).sum id := by
      rw [← sum_union hd, he]
    have hcardU : U.card = (U ∩ A).card + (U ∩ B).card := by
      rw [← card_union_of_disjoint hd, he]
    have h1 := subset_sum_congr (inter_subset_right : U ∩ A ⊆ A) hA
    have h2 := subset_sum_congr (inter_subset_right : U ∩ B ⊆ B) hB
    have h3 := h1.add h2
    rw [← hsumU] at h3
    convert h3 using 1
    rw [hcardU]
    push_cast
    ring
  intro T hT S hS hc hsum
  have h1 := (hdecomp T hT).symm.trans (hsum ▸ hdecomp S hS)
  rw [hc] at h1
  have h2 := Int.ModEq.add_left_cancel' ((S.card : ℤ) * r) h1
  obtain ⟨k, hk⟩ := h2.dvd
  have hmul : ((S ∩ B).card : ℤ) - ((T ∩ B).card : ℤ) = 2 * k := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    linarith
  omega
lemma aff_insert_of_split {F : Finset ℤ} {a q r : ℤ} (hq : 0 < q)
    (hF : ∀ x ∈ F, x ≡ r [ZMOD 2 * q]) (hA : a ≡ r + q [ZMOD 2 * q]) (haff : Aff F) :
    a ∉ F ∧ Aff (insert a F) := by
  have hB : ∀ x ∈ ({a} : Finset ℤ), x ≡ r + q [ZMOD 2 * q] := by
    intro x hx; rw [mem_singleton.mp hx]; exact hA
  obtain ⟨hdisj, hpar⟩ := split_parity hq hF hB
  have hna : a ∉ F := fun hm ↦ disjoint_left.mp hdisj hm (mem_singleton_self a)
  refine ⟨hna, ?_⟩
  intro T hT S hS hTS hc hsum
  have hU : insert a F = F ∪ {a} := by rw [union_comm, singleton_union]
  rw [hU] at hT hS
  have hp := hpar T hT S hS hc hsum
  have hle : (T ∩ {a}).card + (S ∩ {a}).card ≤ 1 := by
    rw [← card_union_of_disjoint (hTS.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by simp)
  have hT0 : (T ∩ {a}).card = 0 := by omega
  have hS0 : (S ∩ {a}).card = 0 := by omega
  have hTa : a ∉ T := by
    intro hm
    have : a ∈ T ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hT0] at this
    exact notMem_empty a this
  have hSa : a ∉ S := by
    intro hm
    have : a ∈ S ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hS0] at this
    exact notMem_empty a this
  have hT' : T ⊆ F := fun x hx ↦
    (mem_union.mp (hT hx)).resolve_right (fun h ↦ hTa (mem_singleton.mp h ▸ hx))
  have hS' : S ⊆ F := fun x hx ↦
    (mem_union.mp (hS hx)).resolve_right (fun h ↦ hSa (mem_singleton.mp h ▸ hx))
  exact haff T hT' S hS' hTS hc hsum
lemma exists_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, D.card = 4 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
  obtain ⟨a, ha⟩ := hX₁ne
  obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha)
    (aff_of_card_le_three (by omega))
  exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
    by rw [card_insert_of_notMem hna, hFc], haff⟩
lemma sorted_list_strict {M : Finset ℤ} :
    (M.sort (· ≤ ·)).length = M.card ∧
    (M.sort (· ≤ ·)).Pairwise (· < ·) ∧
    ∀ x, x ∈ M.sort (· ≤ ·) ↔ x ∈ M := by
  refine ⟨length_sort (· ≤ ·), ?_, fun x ↦ mem_sort (· ≤ ·)⟩
  have hp := pairwise_sort M (· ≤ ·)
  have hnd := sort_nodup M (· ≤ ·)
  exact (hp.and hnd).imp (fun h ↦ lt_of_le_of_ne h.1 h.2)
lemma finset_card_three_sorted {M : Finset ℤ} (hM : M.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ M = {a, b, c} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, hp.1.1, hp.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma finset_card_four_sorted {M : Finset ℤ} (hM : M.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ M = {a, b, c, d} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, d, hp.1.1, hp.2.1.1, hp.2.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma aff_four_iff {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Aff ({a, b, c, d} : Finset ℤ) ↔ a + d ≠ b + c := by
  constructor
  · intro haff heq
    have hdisj : Disjoint ({a, d} : Finset ℤ) ({b, c} : Finset ℤ) := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      omega
    have hT : ({a, d} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hS : ({b, c} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hc : ({a, d} : Finset ℤ).card = ({b, c} : Finset ℤ).card := by
      rw [card_pair (by omega), card_pair (by omega)]
    have hs : ({a, d} : Finset ℤ).sum id = ({b, c} : Finset ℤ).sum id := by
      rw [sum_pair (by omega), sum_pair (by omega)]
      simpa using heq
    have hEq := haff _ hT _ hS hdisj hc hs
    have ha : a ∈ ({b, c} : Finset ℤ) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at ha
    omega
  · intro hne T hT S hS hdisj hc hsum
    have hMcard : ({a, b, c, d} : Finset ℤ).card = 4 := by
      simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
        show b ≠ c by omega, show b ≠ d by omega, show c ≠ d by omega]
    have hle : T.card + S.card ≤ 4 := by
      rw [← card_union_of_disjoint hdisj, ← hMcard]
      exact card_le_card (union_subset hT hS)
    by_cases h0 : T.card = 0
    · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
    by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
      simp only [sum_singleton, id_eq] at hsum
      rw [hsum]
    · have h2T : T.card = 2 := by omega
      have h2S : S.card = 2 := by omega
      obtain ⟨x₁, x₂, hxne, rfl⟩ := card_eq_two.mp h2T
      obtain ⟨y₁, y₂, hyne, rfl⟩ := card_eq_two.mp h2S
      have hx₁ : x₁ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hx₂ : x₂ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hy₁ : y₁ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hy₂ : y₂ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hd11 : x₁ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd12 : x₁ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd21 : x₂ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd22 : x₂ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      rw [sum_pair hxne, sum_pair hyne] at hsum
      simp only [id_eq] at hsum
      simp only [mem_insert, mem_singleton] at hx₁ hx₂ hy₁ hy₂
      exfalso
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
        rcases hx₂ with rfl | rfl | rfl | rfl <;>
        rcases hy₁ with rfl | rfl | rfl | rfl <;>
        rcases hy₂ with rfl | rfl | rfl | rfl <;>
        omega
lemma aff_neg {M : Finset ℤ} (hM : Aff M) : Aff (M.image Neg.neg) := by
  intro T hT S hS hdisj hc hsum
  have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  let T' := T.image Neg.neg
  let S' := S.image Neg.neg
  have hT' : T' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hT hy)
    simpa using hz
  have hS' : S' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hS hy)
    simpa using hz
  have hd' : Disjoint T' S' := by
    rw [disjoint_left]
    intro x hxT hxS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxT
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hxS
    have : y = z := neg_injective hzy.symm
    exact disjoint_left.mp hdisj hy (this ▸ hz)
  have hc' : T'.card = S'.card := by
    simp only [T', S', card_image_of_injective _ hinj, hc]
  have hs' : T'.sum id = S'.sum id := by
    simp only [T', S', sum_image (fun _ _ _ _ h ↦ hinj h), id_eq]
    have h1 : (∑ x ∈ T, -x) = -(∑ x ∈ T, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    have h2 : (∑ x ∈ S, -x) = -(∑ x ∈ S, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    change (∑ x ∈ T, x) = (∑ x ∈ S, x) at hsum
    omega
  have heq := hM T' hT' S' hS' hd' hc' hs'
  ext x
  have : -x ∈ T' ↔ -x ∈ S' := by rw [heq]
  simp only [T', S', mem_image] at this
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
lemma aff_union_of_split_le_three {T₀ T₁ : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ T₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ T₁, y ≡ r + q [ZMOD 2 * q])
    (hc0 : T₀.card ≤ 3) (hc1 : T₁.card ≤ 3)
    (hdiff : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → |x - x'| ≠ |y - y'|)
    (hsum : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → x + x' ≠ y + y') :
    Disjoint T₀ T₁ ∧ Aff (T₀ ∪ T₁) := by
  obtain ⟨hdisj, hpar⟩ := split_parity hq h0 h1
  refine ⟨hdisj, ?_⟩
  intro U hU V hV hUV hc hs
  have hp := hpar U hU V hV hc hs
  have hsplit : ∀ W ⊆ T₀ ∪ T₁, W.card = (W ∩ T₀).card + (W ∩ T₁).card ∧
      W.sum id = (W ∩ T₀).sum id + (W ∩ T₁).sum id := by
    intro W hW
    have he : (W ∩ T₀) ∪ (W ∩ T₁) = W := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        rcases mem_union.mp (hW hz) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have hd := hdisj.mono (inter_subset_right (s₁ := W)) (inter_subset_right (s₁ := W))
    exact ⟨by rw [← card_union_of_disjoint hd, he], by rw [← sum_union hd, he]⟩
  obtain ⟨hUc, hUs⟩ := hsplit U hU
  obtain ⟨hVc, hVs⟩ := hsplit V hV
  have hle0 : (U ∩ T₀).card + (V ∩ T₀).card ≤ T₀.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hle1 : (U ∩ T₁).card + (V ∩ T₁).card ≤ T₁.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  by_cases hcard0 : U.card = 0
  · rw [card_eq_zero.mp hcard0, card_eq_zero.mp (by omega : V.card = 0)]
  by_cases hcard1 : U.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hcard1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : V.card = 1)
    simp only [sum_singleton, id_eq] at hs
    rw [hs]
  · have hcard2 : U.card = 2 := by omega
    exfalso
    by_cases hu1 : (U ∩ T₁).card = 1
    · have hv1 : (V ∩ T₁).card = 1 := by omega
      have hu0 : (U ∩ T₀).card = 1 := by omega
      have hv0 : (V ∩ T₀).card = 1 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hu0
      obtain ⟨x', hx'⟩ := card_eq_one.mp hv0
      obtain ⟨y, hy⟩ := card_eq_one.mp hu1
      obtain ⟨y', hy'⟩ := card_eq_one.mp hv1
      have hxU : x ∈ U ∩ T₀ := hx ▸ mem_singleton_self x
      have hx'V : x' ∈ V ∩ T₀ := hx' ▸ mem_singleton_self x'
      have hyU : y ∈ U ∩ T₁ := hy ▸ mem_singleton_self y
      have hy'V : y' ∈ V ∩ T₁ := hy' ▸ mem_singleton_self y'
      have hxx' : x ≠ x' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hxU).1 (h ▸ (mem_inter.mp hx'V).1)
      have hyy' : y ≠ y' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hyU).1 (h ▸ (mem_inter.mp hy'V).1)
      rw [hx, hy] at hUs
      rw [hx', hy'] at hVs
      simp only [sum_singleton, id_eq] at hUs hVs hs
      have heq : x - x' = -(y - y') := by omega
      exact hdiff x (mem_inter.mp hxU).2 x' (mem_inter.mp hx'V).2 hxx'
        y (mem_inter.mp hyU).2 y' (mem_inter.mp hy'V).2 hyy' (by rw [heq, abs_neg])
    · by_cases hu2 : (U ∩ T₁).card = 0
      · have hv1 : (V ∩ T₁).card = 2 := by omega
        have hu0 : (U ∩ T₀).card = 2 := by omega
        have hv0 : (V ∩ T₀).card = 0 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hu0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hv1
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hx, card_eq_zero.mp hu2, sum_pair hxx', sum_empty, add_zero] at hUs
        rw [hy, card_eq_zero.mp hv0, sum_pair hyy', sum_empty, zero_add] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
      · have hu1' : (U ∩ T₁).card = 2 := by omega
        have hv1 : (V ∩ T₁).card = 0 := by omega
        have hu0 : (U ∩ T₀).card = 0 := by omega
        have hv0 : (V ∩ T₀).card = 2 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hv0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hu1'
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hy, card_eq_zero.mp hu0, sum_pair hyy', sum_empty, zero_add] at hUs
        rw [hx, card_eq_zero.mp hv1, sum_pair hxx', sum_empty, add_zero] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
lemma pair_diff_sum_three {x y z u v : ℤ} (h1 : x < y) (h2 : y < z)
    (hu : u ∈ ({x, y, z} : Finset ℤ)) (hv : v ∈ ({x, y, z} : Finset ℤ)) (hne : u ≠ v) :
    (|u - v| = y - x ∨ |u - v| = z - y ∨ |u - v| = z - x) ∧
    (u + v = x + y ∨ u + v = x + z ∨ u + v = y + z) := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  have hxz : |x - z| = z - x := by rw [abs_of_nonpos (by omega)]; ring
  have hzx : |z - x| = z - x := abs_of_nonneg (by omega)
  have hyz : |y - z| = z - y := by rw [abs_of_nonpos (by omega)]; ring
  have hzy : |z - y| = z - y := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma pair_diff_sum_two {x y u v : ℤ} (h1 : x < y)
    (hu : u ∈ ({x, y} : Finset ℤ)) (hv : v ∈ ({x, y} : Finset ℤ)) (hne : u ≠ v) :
    |u - v| = y - x ∧ u + v = x + y := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma exists_aff_five_of_four_four_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {p₀ a b q₀ c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b})
    (hX₁ : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d})
    (hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
      (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have finish (u₁ u₂ u₃ v₁ v₂ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂} : Finset ℤ) ⊆ X₁)
      (hd1 : u₂ - u₁ ≠ v₂ - v₁) (hd2 : u₃ - u₂ ≠ v₂ - v₁) (hd3 : u₃ - u₁ ≠ v₂ - v₁)
      (hs1 : u₁ + u₂ ≠ v₁ + v₂) (hs2 : u₁ + u₃ ≠ v₁ + v₂) (hs3 : u₂ + u₃ ≠ v₁ + v₂) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂} : Finset ℤ).card = 2 := card_pair (by omega)
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by omega) (by omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').1
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').1
        omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').2
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').2
        omega)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hTa : ({p₀, p₀ + a, p₀ + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hTb : ({p₀, p₀ + a, p₀ + a + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV13 : ({q₀ + c, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV23 : ({q₀ + d, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV03 : ({q₀, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  by_cases hd : d ≠ a ∧ d ≠ b - a ∧ d ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hc' : c ≠ a ∧ c ≠ b - a ∧ c ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcab : c = a ∧ d = b
  · have hlt : 2 * p₀ + a + b < 2 * q₀ + c + d := by
      rcases hord with h | ⟨heq, _⟩
      · exact h
      · exfalso
        have hpq : p₀ = q₀ := by omega
        have hp : p₀ ∈ X₀ := by rw [hX₀]; simp
        have hq' : p₀ ∈ X₁ := by rw [hX₁, hpq]; simp
        exact disjoint_left.mp hdisj hp hq'
    exact finish p₀ (p₀ + a) (p₀ + b) q₀ (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV03 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcbab : c = b - a ∧ d = b
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcaba : c = a ∧ d = b - a
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hcb : c = b - a ∧ d = a := by omega
    exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma exists_aff_five {X : Finset ℤ} (hX : 8 ≤ X.card) :
    ∃ D ⊆ X, D.card = 5 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h5 : 5 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 4 := by omega
    have hc1 : X₁.card = 4 := by omega
    by_cases haff0 : Aff X₀
    · obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h0 (h1 a ha) haff0
      exact ⟨insert a X₀, insert_subset (hX₁ ha) hX₀,
        by rw [card_insert_of_notMem hna, hc0], haff⟩
    by_cases haff1 : Aff X₁
    · obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h1 (h0' a ha) haff1
      exact ⟨insert a X₁, insert_subset (hX₀ ha) hX₁,
        by rw [card_insert_of_notMem hna, hc1], haff⟩
    · obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
      obtain ⟨q₀, q₁, q₂, q₃, hq1, hq2, hq3, hqEq⟩ := finset_card_four_sorted hc1
      have hpeq : p₀ + p₃ = p₁ + p₂ := by
        by_contra hne
        exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
      have hqeq : q₀ + q₃ = q₁ + q₂ := by
        by_contra hne
        exact haff1 (hqEq ▸ (aff_four_iff hq1 hq2 hq3).mpr hne)
      let a := p₁ - p₀
      let b := p₂ - p₀
      let c := q₁ - q₀
      let d := q₂ - q₀
      have hpEq' : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b} := by
        have h1 : p₁ = p₀ + a := by omega
        have h2 : p₂ = p₀ + b := by omega
        have h3 : p₃ = p₀ + a + b := by omega
        rw [hpEq, h1, h2, h3]
      have hqEq' : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d} := by
        have h1 : q₁ = q₀ + c := by omega
        have h2 : q₂ = q₀ + d := by omega
        have h3 : q₃ = q₀ + c + d := by omega
        rw [hqEq, h1, h2, h3]
      by_cases hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
          (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)
      · obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h0 h1
          (by omega) (by omega) (by omega) (by omega) hpEq' hqEq' hord
        exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
      · have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
          (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
        have hord' : 2 * q₀ + c + d < 2 * p₀ + a + b ∨
            (2 * q₀ + c + d = 2 * p₀ + a + b ∧ c + d ≤ a + b) := by omega
        obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h1 h0'
          (by omega) (by omega) (by omega) (by omega) hqEq' hpEq' hord'
        exact ⟨D, hD.trans (by rw [union_comm, hunion]), hDc, hDa⟩
lemma c7_seven_eq_A (x s t : ℤ) :
    ({x - (s + t), x - s, x + s, x + (s + t)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_B (x s t : ℤ) :
    ({x - (t + s), x - s, x + s, x + (t + s)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - t, x + t, x - s, x + s, x - (t + s), x + (t + s)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_C (x s t : ℤ) :
    ({x - t, x - s, x + s, x + t} : Finset ℤ) ∪ {x - (s + t), x, x + (s + t)} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_check_triple {X X₀ X₁ : Finset ℤ} {q r u v u₁ u₂ u₃ : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (huv : u < v) (hu : u ∈ X₁) (hv : v ∈ X₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) :
    (v - u = u₂ - u₁ ∨ v - u = u₃ - u₂ ∨ v - u = u₃ - u₁) ∨
      (u + v = u₁ + u₂ ∨ u + v = u₁ + u₃ ∨ u + v = u₂ + u₃) := by
  by_contra hok
  simp only [not_or] at hok
  obtain ⟨⟨hd1, hd2, hd3⟩, hs1, hs2, hs3⟩ := hok
  have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (ne_of_lt h23)]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_lt h12, ne_of_lt (h12.trans h23)⟩
  have hVc : ({u, v} : Finset ℤ).card = 2 := card_pair (ne_of_lt huv)
  have hV : ({u, v} : Finset ℤ) ⊆ X₁ := insert_subset hu (singleton_subset_iff.mpr hv)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by rw [hUc]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').1
      have hpy := (pair_diff_sum_two huv hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hd1 h
      · exact hd2 h
      · exact hd3 h)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').2
      have hpy := (pair_diff_sum_two huv hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hs1 h
      · exact hs2 h
      · exact hs3 h)
  exact hno ({u₁, u₂, u₃} ∪ {u, v}) ((union_subset_union hU hV).trans (by rw [hunion]))
    (by rw [card_union_of_disjoint hUVd, hUc, hVc]) haff
lemma c7_pair_contra {u v p₀ p₁ p₂ p₃ a b : ℤ} (ha : 0 < a) (hab : a < b)
    (hp1 : p₁ = p₀ + a) (hp2 : p₂ = p₀ + b) (hp3 : p₃ = p₀ + a + b)
    (hs : u + v ≠ 2 * p₀ + a + b) (hda : v - u ≠ a) (hdb : v - u ≠ b)
    (c1 : (v - u = p₁ - p₀ ∨ v - u = p₂ - p₁ ∨ v - u = p₂ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₂ ∨ u + v = p₁ + p₂))
    (c2 : (v - u = p₂ - p₁ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₁) ∨
      (u + v = p₁ + p₂ ∨ u + v = p₁ + p₃ ∨ u + v = p₂ + p₃))
    (c3 : (v - u = p₁ - p₀ ∨ v - u = p₃ - p₁ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₃ ∨ u + v = p₁ + p₃))
    (c4 : (v - u = p₂ - p₀ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₂ ∨ u + v = p₀ + p₃ ∨ u + v = p₂ + p₃)) : False := by
  subst hp1 hp2 hp3
  by_cases hD : v - u = b - a
  · clear c1 c2
    rcases c3 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hdb (by linarith)
    · linarith
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
    · exact hs (by linarith)
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
  · clear c3 c4
    rcases c1 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hD (by linarith)
    · exact hdb (by linarith)
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · exact hs (by linarith)
lemma c7_classify {y₀ y₁ y₂ a b S : ℤ} (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (ha : 0 < a) (hab : a < b)
    (h01 : y₀ + y₁ = S ∨ y₁ - y₀ = a ∨ y₁ - y₀ = b)
    (h12 : y₁ + y₂ = S ∨ y₂ - y₁ = a ∨ y₂ - y₁ = b)
    (h02 : y₀ + y₂ = S ∨ y₂ - y₀ = a ∨ y₂ - y₀ = b) :
    (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₀ + y₂ = S) ∨ (y₁ - y₀ = b ∧ y₂ - y₁ = b ∧ y₀ + y₂ = S) ∨
      (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₂ - y₀ = b) ∨ (y₀ + y₁ = S ∧ y₁ - y₀ = b - a) ∨
      (y₁ + y₂ = S ∧ y₂ - y₁ = b - a) ∨ (y₀ + y₂ = S ∧ y₂ - y₀ = a + b) := by
  rcases h02 with h02 | h02 | h02
  · rcases h01 with h01 | h01 | h01
    · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inl ⟨h01, h12, h02⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
      · exact Or.inr (Or.inl ⟨h01, h12, h02⟩)
  · exfalso
    rcases h01 with h01 | h01 | h01 <;> rcases h12 with h12 | h12 | h12 <;> linarith
  · rcases h01 with h01 | h01 | h01
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, by linarith⟩)))
      · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, by linarith⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨h01, h12, h02⟩))
      · exfalso; linarith
    · exfalso; linarith
lemma c7_center_a {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b) (hn01 : y₀ ≠ p₁)
    (hd1 : y₁ - y₀ = a) (hd2 : y₂ - y₁ = a) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨u, hu0⟩ : ∃ u, y₁ = p₀ + a + u := ⟨y₁ - p₀ - a, by ring⟩
  have hu : 2 * u = b - a := by linear_combination h2y1 - 2 * hu0
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ a := fun heq ↦ hn01 (by linear_combination -hd1 + hu0 - hp1' + heq)
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hu0 - hu
  have ey0 : y₀ = y₁ - a := by linear_combination -hd1
  have ey2 : y₂ = y₁ + a := by linear_combination hd2
  rcases lt_or_gt_of_ne hu_ne with hua | hua
  · refine ⟨y₁, u, a, hu_pos, hua, ?_⟩
    have ep0 : p₀ = y₁ - (u + a) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (u + a) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_A y₁ u a
  · refine ⟨y₁, a, u, ha, hua, ?_⟩
    have ep0 : p₀ = y₁ - (a + u) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (a + u) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_B y₁ u a
lemma c7_center_b {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b)
    (hd1 : y₁ - y₀ = b) (hd2 : y₂ - y₁ = b) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨v, hv0⟩ : ∃ v, y₁ = p₀ + v := ⟨y₁ - p₀, by ring⟩
  obtain ⟨u, hu0⟩ : ∃ u, v = a + u := ⟨v - a, by ring⟩
  have hv : 2 * v = a + b := by linear_combination h2y1 - 2 * hv0
  have hu : 2 * u = b - a := by linear_combination hv - 2 * hu0
  refine ⟨y₁, u, v, by linarith, by linarith, ?_⟩
  have ep0 : p₀ = y₁ - v := by linear_combination -hv0
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hv0 - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hv0 - hv + hu0
  have ep3 : p₃ = y₁ + v := by linear_combination hp3' - hv0 - hv
  have ey0 : y₀ = y₁ - (u + v) := by linear_combination -hd1 + hv - hu0
  have ey2 : y₂ = y₁ + (u + v) := by linear_combination hd2 - hv + hu0
  rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
  exact c7_seven_eq_C y₁ u v
lemma c7_hbad03 {X X₀ X₁ : Finset ℤ} {q r p₀ p₁ p₃ y₀ y₁ y₂ a b : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (hyEq : X₁ = {y₀, y₁, y₂}) (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (hc1 : X₁.card = 3)
    (hm0 : p₀ ∈ X₀) (hm3 : p₃ ∈ X₀) (ha : 0 < a) (hab : a < b)
    (hp1' : p₁ = p₀ + a) (hp3' : p₃ = p₀ + a + b) (hn00 : y₀ ≠ p₀) (hn01 : y₀ ≠ p₁)
    (e1 : y₁ - y₀ = a) (e2 : y₂ - y₁ = a) (e3 : y₂ - y₀ = b) :
    y₀ + y₂ = 2 * p₀ + a + b := by
  by_contra hne
  have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  have hV : ({p₀, p₃} : Finset ℤ) ⊆ X₀ := insert_subset hm0 (singleton_subset_iff.mpr hm3)
  have hp03 : p₀ < p₃ := by linarith
  have hVc : ({p₀, p₃} : Finset ℤ).card = 2 := card_pair (ne_of_lt hp03)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    h1 (fun x hx ↦ h0' x (hV hx)) (by rw [hc1]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').1
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h <;> linarith)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').2
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hn01 (by linarith)
      · exact hne (by linarith)
      · exact hn00 (by linarith))
  exact hno (X₁ ∪ {p₀, p₃})
    ((union_subset_union (Subset.refl X₁) hV).trans (by rw [union_comm, hunion]))
    (by rw [card_union_of_disjoint hUVd, hc1, hVc]) haff
lemma classify_seven_no_aff_five {X : Finset ℤ} (hXc : X.card = 7)
    (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F) :
    ∃ x a b : ℤ, 0 < a ∧ a < b ∧
      X = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)} := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = 7 := by rw [← card_union_of_disjoint hdisj, hunion, hXc]
  have hnot5 : ¬ (5 ≤ X₀.card) := by
    intro h5
    obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact hno (insert a F) (insert_subset (hX₁ ha) (hF.trans hX₀))
      (by rw [card_insert_of_notMem hna, hFc]) haff
  have hc0 : X₀.card = 4 := by omega
  have hc1 : X₁.card = 3 := by omega
  have haff0 : ¬ Aff X₀ := by
    intro haff
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff'⟩ := aff_insert_of_split hq h0 (h1 a ha) haff
    exact hno (insert a X₀) (insert_subset (hX₁ ha) hX₀)
      (by rw [card_insert_of_notMem hna, hc0]) haff'
  obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
  obtain ⟨y₀, y₁, y₂, hy1, hy2, hyEq⟩ := finset_card_three_sorted hc1
  have hpeq : p₀ + p₃ = p₁ + p₂ := by
    by_contra hne
    exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
  let a := p₁ - p₀
  let b := p₂ - p₀
  have ha : 0 < a := by omega
  have hab : a < b := by omega
  have hp1' : p₁ = p₀ + a := by omega
  have hp2' : p₂ = p₀ + b := by omega
  have hp3' : p₃ = p₀ + a + b := by omega
  have hm0 : p₀ ∈ X₀ := by rw [hpEq]; exact mem_insert_self _ _
  have hm1 : p₁ ∈ X₀ := by rw [hpEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hm2 : p₂ ∈ X₀ := by
    rw [hpEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hm3 : p₃ ∈ X₀ := by
    rw [hpEq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hpair_bad : ∀ u v : ℤ, u < v → u ∈ X₁ → v ∈ X₁ →
      u + v = 2 * p₀ + a + b ∨ v - u = a ∨ v - u = b := by
    intro u v huv hu hv
    by_contra hbad
    simp only [not_or] at hbad
    obtain ⟨hs, hda, hdb⟩ := hbad
    exact c7_pair_contra ha hab hp1' hp2' hp3' hs hda hdb
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 hp2
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm2))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp2 hp3
        (insert_subset hm1 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 (hp2.trans hp3)
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv (hp1.trans hp2) hp3
        (insert_subset hm0 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
  have hy0X : y₀ ∈ X₁ := by rw [hyEq]; exact mem_insert_self _ _
  have hy1X : y₁ ∈ X₁ := by rw [hyEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hy2X : y₂ ∈ X₁ := by
    rw [hyEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hnot_in : ∀ y ∈ X₁, y ≠ p₀ ∧ y ≠ p₁ ∧ y ≠ p₂ ∧ y ≠ p₃ := by
    intro y hy
    have hn : y ∉ X₀ := fun hm ↦ disjoint_left.mp hdisj hm hy
    rw [hpEq] at hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact hn
  obtain ⟨hn00, hn01, -, -⟩ := hnot_in y₀ hy0X
  obtain ⟨-, hn11, -, -⟩ := hnot_in y₁ hy1X
  rcases c7_classify hy1 hy2 ha hab (hpair_bad y₀ y₁ hy1 hy0X hy1X)
      (hpair_bad y₁ y₂ hy2 hy1X hy2X) (hpair_bad y₀ y₂ (hy1.trans hy2) hy0X hy2X) with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2 e3
  · exact c7_center_b hunion hpEq hyEq ha hab hp1' hp2' hp3' e1 e2 e3
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2
      (c7_hbad03 hq h0 h1 hunion hno hyEq hy1 hy2 hc1 hm0 hm3 ha hab hp1' hp3' hn00 hn01
        e1 e2 e3)
  · exact absurd (by linarith : y₀ = p₁) hn01
  · exact absurd (by linarith : y₁ = p₁) hn11
  · exact absurd (by linarith : y₀ = p₀) hn00
lemma exists_aff_six_of_h3_pair_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)})
    (hle : a + b ≤ c + d) (hxy : x < y) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have finish (u₁ u₂ u₃ v₁ v₂ v₃ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂) (hv23 : v₂ < v₃)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂, v₃} : Finset ℤ) ⊆ X₁)
      (hdiff : ∀ du dv : ℤ,
        (du = u₂ - u₁ ∨ du = u₃ - u₂ ∨ du = u₃ - u₁) →
        (dv = v₂ - v₁ ∨ dv = v₃ - v₂ ∨ dv = v₃ - v₁) → du ≠ dv)
      (hsum : ∀ su sv : ℤ,
        (su = u₁ + u₂ ∨ su = u₁ + u₃ ∨ su = u₂ + u₃) →
        (sv = v₁ + v₂ ∨ sv = v₁ + v₃ ∨ sv = v₂ + v₃) → su ≠ sv) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂, v₃} : Finset ℤ).card = 3 := by
      simp [show v₁ ≠ v₂ by omega, show v₁ ≠ v₃ by omega, show v₂ ≠ v₃ by omega]
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun z hz ↦ h0 z (hU hz)) (fun z hz ↦ h1 z (hV hz)) (by omega) (by omega)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hdiff _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).1
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').1)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hsum _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).2
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').2)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂, v₃}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hT1 : ({y - (c + d), y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have hU_bot : ({x - (a + b), x - b, x - a} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  by_cases hneq : 2 * y - (c + d) ≠ 2 * x - (a + b)
  · by_cases heq : a + b = c + d
    · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hU_bot hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · have hlt : a + b < c + d := by omega
      let s := 2 * y - (c + d)
      have hU3 : ({x - b, x - a, x} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      by_cases hs1 : s ≠ 2 * x - (a + 2 * b) ∧ s ≠ 2 * x - (2 * a + b)
      · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · exact finish (x - b) (x - a) x (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU3 hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
  · push Not at hneq
    by_cases h2k : 2 * (y - x) ≠ a
    · have hUa : ({x - a, x, x + a} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      exact finish (x - a) x (x + a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hUa hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · push Not at h2k
      by_cases hb2a : b ≠ 2 * a
      · have hUb : ({x - b, x, x + b} : Finset ℤ) ⊆ X₀ := by
          rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - b) x (x + b) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hUb hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · push Not at hb2a
        have hT1' : ({y - d, y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
          rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - (a + b)) (x - b) (x - a) (y - d) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1'
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
lemma exists_aff_six_of_h3_pair {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)}) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have hxy_ne : x ≠ y := by
    intro h
    have hx : x ∈ X₀ := by rw [hX₀]; simp
    have hy : x ∈ X₁ := by rw [hX₁, h]; simp
    exact disjoint_left.mp hdisj hx hy
  have solve_ordered {A B : Finset ℤ} {r' : ℤ}
      (hA : ∀ z ∈ A, z ≡ r' [ZMOD 2 * q]) (hB : ∀ z ∈ B, z ≡ r' + q [ZMOD 2 * q])
      {x' a' b' y' c' d' : ℤ} (ha' : 0 < a') (hab' : a' < b') (hc' : 0 < c') (hcd' : c' < d')
      (hAeq : A = {x', x' - a', x' + a', x' - b', x' + b', x' - (a' + b'), x' + (a' + b')})
      (hBeq : B = {y', y' - c', y' + c', y' - d', y' + d', y' - (c' + d'), y' + (c' + d')})
      (hle : a' + b' ≤ c' + d') (hne : x' ≠ y') :
      ∃ D ⊆ A ∪ B, D.card = 6 ∧ Aff D := by
    by_cases hlt : x' < y'
    · exact exists_aff_six_of_h3_pair_aux hq hA hB ha' hab' hc' hcd' hAeq hBeq hle hlt
    · have hgt : -x' < -y' := by omega
      let A' := A.image Neg.neg
      let B' := B.image Neg.neg
      have hA' : ∀ z ∈ A', z ≡ -r' [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hA w hw).neg
      have hB' : ∀ z ∈ B', z ≡ -r' + q [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hB w hw).neg.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      have hA'eq : A' = {-x', -x' - a', -x' + a', -x' - b', -x' + b',
          -x' - (a' + b'), -x' + (a' + b')} := by
        dsimp only [A']; rw [hAeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x', Or.inl rfl, by ring⟩
          · exact ⟨x' + a', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨x' - a', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨x' + b', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨x' - b', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨x' + (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨x' - (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      have hB'eq : B' = {-y', -y' - c', -y' + c', -y' - d', -y' + d',
          -y' - (c' + d'), -y' + (c' + d')} := by
        dsimp only [B']; rw [hBeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨y', Or.inl rfl, by ring⟩
          · exact ⟨y' + c', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨y' - c', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨y' + d', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨y' - d', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨y' + (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨y' - (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      obtain ⟨D', hD', hD'c, hD'a⟩ :=
        exists_aff_six_of_h3_pair_aux hq hA' hB' ha' hab' hc' hcd' hA'eq hB'eq hle hgt
      refine ⟨D'.image Neg.neg, ?_, ?_, aff_neg hD'a⟩
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        rcases mem_union.mp (hD' hw) with hwA | hwB
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwA
          simpa using mem_union_left B hu
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwB
          simpa using mem_union_right A hu
      · rw [card_image_of_injective _ neg_injective, hD'c]
  by_cases hle : a + b ≤ c + d
  · exact solve_ordered h0 h1 ha hab hc hcd hX₀ hX₁ hle hxy_ne
  · have h0' : ∀ z ∈ X₀, z ≡ (r + q) + q [ZMOD 2 * q] := fun z hz ↦
      (h0 z hz).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    obtain ⟨D, hD, hDc, hDa⟩ :=
      solve_ordered h1 h0' hc hcd ha hab hX₁ hX₀ (by omega) hxy_ne.symm
    exact ⟨D, by rwa [union_comm] at hD, hDc, hDa⟩
lemma exists_aff_six {X : Finset ℤ} (hX : 14 ≤ X.card) :
    ∃ D ⊆ X, D.card = 6 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h8 : 8 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_five h8
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 7 := by omega
    have hc1 : X₁.card = 7 := by omega
    by_cases h50 : ∃ F ⊆ X₀, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h50
      obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    by_cases h51 : ∃ F ⊆ X₁, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h51
      obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h1 x (hF hx)) (h0' a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₀ ha) (hF.trans hX₁),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    · push Not at h50 h51
      obtain ⟨x, a, b, ha, hab, hX₀eq⟩ := classify_seven_no_aff_five hc0 h50
      obtain ⟨y, c, d, hc, hcd, hX₁eq⟩ := classify_seven_no_aff_five hc1 h51
      obtain ⟨D, hD, hDc, hDa⟩ :=
        exists_aff_six_of_h3_pair hq h0 h1 ha hab hc hcd hX₀eq hX₁eq
      exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
lemma form_empty {σ v : ℤ} : Form ∅ σ v ↔ σ = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨T, hT, S, hS, -, hc, hv⟩
    rw [subset_empty.mp hT, subset_empty.mp hS] at hc hv
    simp at hc hv
    exact ⟨hc.symm, hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨∅, empty_subset _, ∅, empty_subset _, disjoint_empty_left _, by simp, by simp⟩
lemma form_insert {G : Finset ℤ} {a σ v : ℤ} (ha : a ∉ G) :
    Form (insert a G) σ v ↔ Form G σ v ∨ Form G (σ - 1) (v - a) ∨ Form G (σ + 1) (v + a) := by
  constructor
  · rintro ⟨T, hT, S, hS, hd, hc, hv⟩
    by_cases haT : a ∈ T
    · have haS : a ∉ S := fun h => disjoint_left.mp hd haT h
      have hT' : T.erase a ⊆ G := fun x hx => by
        have := hT (mem_of_mem_erase hx)
        rcases mem_insert.mp this with rfl | h
        · exact absurd hx (notMem_erase _ _)
        · exact h
      have hS' : S ⊆ G := fun x hx => by
        rcases mem_insert.mp (hS hx) with rfl | h
        · exact absurd hx haS
        · exact h
      refine Or.inr (Or.inl ⟨T.erase a, hT', S, hS', hd.mono_left (erase_subset _ _), ?_, ?_⟩)
      · rw [card_erase_of_mem haT]
        have := card_pos.mpr ⟨a, haT⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ T.card)]
        omega
      · have := sum_erase_add T id haT
        simp only [id_eq] at this hv ⊢
        linarith
    · by_cases haS : a ∈ S
      · have hT' : T ⊆ G := fun x hx => by
          rcases mem_insert.mp (hT hx) with rfl | h
          · exact absurd hx haT
          · exact h
        have hS' : S.erase a ⊆ G := fun x hx => by
          have := hS (mem_of_mem_erase hx)
          rcases mem_insert.mp this with rfl | h
          · exact absurd hx (notMem_erase _ _)
          · exact h
        refine Or.inr (Or.inr ⟨T, hT', S.erase a, hS', hd.mono_right (erase_subset _ _), ?_, ?_⟩)
        · rw [card_erase_of_mem haS]
          have := card_pos.mpr ⟨a, haS⟩
          push_cast [Nat.cast_sub (by omega : 1 ≤ S.card)]
          omega
        · have := sum_erase_add S id haS
          simp only [id_eq] at this hv ⊢
          linarith
      · have hT' : T ⊆ G := fun x hx => by
          rcases mem_insert.mp (hT hx) with rfl | h
          · exact absurd hx haT
          · exact h
        have hS' : S ⊆ G := fun x hx => by
          rcases mem_insert.mp (hS hx) with rfl | h
          · exact absurd hx haS
          · exact h
        exact Or.inl ⟨T, hT', S, hS', hd, hc, hv⟩
  · rintro (⟨T, hT, S, hS, hd, hc, hv⟩ | ⟨T, hT, S, hS, hd, hc, hv⟩ | ⟨T, hT, S, hS, hd, hc, hv⟩)
    · exact ⟨T, hT.trans (subset_insert _ _), S, hS.trans (subset_insert _ _), hd, hc, hv⟩
    · have haT : a ∉ T := fun h => ha (hT h)
      have haS : a ∉ S := fun h => ha (hS h)
      refine ⟨insert a T, insert_subset_insert _ hT, S, hS.trans (subset_insert _ _), ?_, ?_, ?_⟩
      · rw [disjoint_insert_left]; exact ⟨haS, hd⟩
      · rw [card_insert_of_notMem haT]; push_cast; omega
      · rw [sum_insert haT]; simp only [id_eq] at hv ⊢; linarith
    · have haT : a ∉ T := fun h => ha (hT h)
      have haS : a ∉ S := fun h => ha (hS h)
      refine ⟨T, hT.trans (subset_insert _ _), insert a S, insert_subset_insert _ hS, ?_, ?_, ?_⟩
      · rw [disjoint_insert_right]; exact ⟨haT, hd⟩
      · rw [card_insert_of_notMem haS]; push_cast; omega
      · rw [sum_insert haS]; simp only [id_eq] at hv ⊢; linarith
lemma aff_injective {r q : ℤ} (hq : q ≠ 0) : Function.Injective (aff r q) := by
  intro x y h
  simp only [aff] at h
  exact mul_left_cancel₀ hq (by linarith)
lemma card_image_aff {r q : ℤ} (hq : q ≠ 0) (T : Finset ℤ) :
    (T.image (aff r q)).card = T.card :=
  card_image_of_injective _ (aff_injective hq)
lemma sum_image_aff {r q : ℤ} (hq : q ≠ 0) (T : Finset ℤ) :
    (T.image (aff r q)).sum id = T.card * r + q * T.sum id := by
  rw [sum_image (fun x _ y _ h => aff_injective hq h)]
  simp only [aff, id_eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
lemma subset_image_aff {r q : ℤ} {T G : Finset ℤ} (h : T ⊆ G.image (aff r q)) :
    ∃ T' ⊆ G, T = T'.image (aff r q) := by
  classical
  refine ⟨G.filter (fun x => aff r q x ∈ T), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_image, mem_filter]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx
lemma form_image_aff {G : Finset ℤ} {r q σ v : ℤ} (hq : q ≠ 0) :
    Form (G.image (aff r q)) σ v ↔ ∃ w, v = σ * r + q * w ∧ Form G σ w := by
  constructor
  · rintro ⟨T, hT, S, hS, hd, hc, hv⟩
    obtain ⟨T', hT', rfl⟩ := subset_image_aff hT
    obtain ⟨S', hS', rfl⟩ := subset_image_aff hS
    rw [card_image_aff hq, card_image_aff hq] at hc
    rw [sum_image_aff hq, sum_image_aff hq] at hv
    refine ⟨T'.sum id - S'.sum id, ?_, T', hT', S', hS', ?_, hc, rfl⟩
    · rw [← hc]; linear_combination hv
    · exact (disjoint_image (aff_injective hq)).mp hd
  · rintro ⟨w, rfl, T, hT, S, hS, hd, hc, hw⟩
    refine ⟨T.image (aff r q), image_subset_image hT, S.image (aff r q), image_subset_image hS,
      (disjoint_image (aff_injective hq)).mpr hd, ?_, ?_⟩
    · rw [card_image_aff hq, card_image_aff hq]; exact hc
    · rw [sum_image_aff hq, sum_image_aff hq, hw, ← hc]; ring
lemma aff_image_aff_iff {G : Finset ℤ} {r q : ℤ} (hq : q ≠ 0) :
    Aff (G.image (aff r q)) ↔ Aff G := by
  constructor
  · intro h T hT S hS hd hc hs
    have := h (T.image (aff r q)) (image_subset_image hT) (S.image (aff r q))
      (image_subset_image hS) ((disjoint_image (aff_injective hq)).mpr hd)
      (by rw [card_image_aff hq, card_image_aff hq, hc])
      (by rw [sum_image_aff hq, sum_image_aff hq, hc, hs])
    exact image_injective (aff_injective hq) this
  · intro h T hT S hS hd hc hs
    obtain ⟨T', hT', rfl⟩ := subset_image_aff hT
    obtain ⟨S', hS', rfl⟩ := subset_image_aff hS
    rw [card_image_aff hq, card_image_aff hq] at hc
    rw [sum_image_aff hq, sum_image_aff hq, hc] at hs
    have hs' : T'.sum id = S'.sum id := mul_left_cancel₀ hq (by linarith)
    rw [h T' hT' S' hS' ((disjoint_image (aff_injective hq)).mp hd) hc hs']
lemma normalize_split {X₀ X₁ : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q]) :
    ∃ Z₀ Z₁ : Finset ℤ, (∀ z ∈ Z₀, z % 2 = 0) ∧ (∀ z ∈ Z₁, z % 2 = 1) ∧
      X₀ = Z₀.image (aff r q) ∧ X₁ = Z₁.image (aff r q) := by
  have key : ∀ x : ℤ, q ∣ x - r → x = aff r q ((x - r) / q) := by
    intro x hx
    simp only [aff]
    rw [Int.mul_ediv_cancel' hx]; ring
  refine ⟨X₀.image (fun x => (x - r) / q), X₁.image (fun x => (x - r) / q), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨k, hk⟩ := (h0 x hx).symm.dvd
    have : x - r = q * (2 * k) := by linarith
    rw [this, Int.mul_ediv_cancel_left _ hq.ne']
    omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨k, hk⟩ := (h1 x hx).symm.dvd
    have : x - r = q * (2 * k + 1) := by linarith
    rw [this, Int.mul_ediv_cancel_left _ hq.ne']
    omega
  · rw [image_image]
    ext x
    simp only [mem_image, Function.comp]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (h0 x hx).symm.dvd
      exact ⟨x, hx, (key x ⟨2 * k, by linarith⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := (h0 y hy).symm.dvd
      rw [← key y ⟨2 * k, by linarith⟩]; exact hy
  · rw [image_image]
    ext x
    simp only [mem_image, Function.comp]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (h1 x hx).symm.dvd
      exact ⟨x, hx, (key x ⟨2 * k + 1, by linarith⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := (h1 y hy).symm.dvd
      rw [← key y ⟨2 * k + 1, by linarith⟩]; exact hy
lemma child_free {Y X₀ X₁ : Finset ℤ} {q r : ℤ} {k : ℕ} (hq : 0 < q) (hX₀ : X₀ ⊆ Y)
    (hX₁ : X₁ ⊆ Y) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q])
    (hne : X₁.Nonempty) (hY : ∀ F ⊆ Y, F.card = k + 1 → ¬ Aff F) :
    ∀ F ⊆ X₀, F.card = k → ¬ Aff F := by
  intro F hF hc ha
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyF, ha'⟩ := aff_insert_of_split hq (fun x hx => h0 x (hF hx)) (h1 y hy) ha
  exact hY (insert y F) (insert_subset (hX₁ hy) (hF.trans hX₀))
    (by rw [card_insert_of_notMem hyF, hc]) ha'
lemma child_free' {Y X₀ X₁ : Finset ℤ} {q r : ℤ} {k : ℕ} (hq : 0 < q) (hX₀ : X₀ ⊆ Y)
    (hX₁ : X₁ ⊆ Y) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q])
    (hne : X₀.Nonempty) (hY : ∀ F ⊆ Y, F.card = k + 1 → ¬ Aff F) :
    ∀ F ⊆ X₁, F.card = k → ¬ Aff F := by
  refine child_free (X₁ := X₀) (r := r + q) hq hX₁ hX₀ h1 (fun x hx => ?_) hne hY
  exact (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
lemma form_mod {G : Finset ℤ} {c n σ v : ℤ} (hG : ∀ x ∈ G, x ≡ c [ZMOD n])
    (h : Form G σ v) : v ≡ σ * c [ZMOD n] := by
  obtain ⟨T, hT, S, hS, -, hc, rfl⟩ := h
  have h1 := subset_sum_congr hT hG
  have h2 := subset_sum_congr hS hG
  have := h1.sub h2
  rw [← hc]
  convert this using 1
  ring
lemma form_card_le {G : Finset ℤ} {σ v : ℤ} (h : Form G σ v) : |σ| ≤ G.card := by
  obtain ⟨T, hT, S, hS, hd, hc, -⟩ := h
  have : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  rw [abs_le]; constructor <;> omega
lemma form_neg {G : Finset ℤ} {σ v : ℤ} (h : Form G σ v) : Form G (-σ) (-v) := by
  obtain ⟨T, hT, S, hS, hd, hc, hv⟩ := h
  exact ⟨S, hS, T, hT, hd.symm, by linarith, by linarith⟩
lemma card_le_13_of_free6 {X : Finset ℤ} (h : Free 6 X) : X.card ≤ 13 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_six (by omega : 14 ≤ X.card)
  exact h D hD hDc hDa
lemma Free.mono {k : ℕ} {Y Z : Finset ℤ} (h : Free k Y) (hZ : Z ⊆ Y) : Free k Z :=
  fun F hF hc ha => h F (hF.trans hZ) hc ha
lemma free_image_iff {k : ℕ} {Z : Finset ℤ} {r q : ℤ} (hq : q ≠ 0) :
    Free k (Z.image (aff r q)) ↔ Free k Z := by
  constructor
  · intro h F hF hc ha
    exact h (F.image (aff r q)) (image_subset_image hF) (by rw [card_image_aff hq, hc])
      ((aff_image_aff_iff hq).mpr ha)
  · intro h F hF hc ha
    classical
    obtain ⟨F', hF', rfl⟩ : ∃ F' ⊆ Z, F = F'.image (aff r q) := by
      refine ⟨Z.filter (fun x => aff r q x ∈ F), filter_subset _ _, ?_⟩
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hF hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact hx
    exact h F' hF' (by rwa [card_image_aff hq] at hc) ((aff_image_aff_iff hq).mp ha)
lemma card_le_seven_of_free5 {X : Finset ℤ} (h : Free 5 X) : X.card ≤ 7 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five (by omega : 8 ≤ X.card)
  exact h D hD hDc hDa
lemma normal_form {Y : Finset ℤ} (hY : 2 ≤ Y.card) :
    ∃ (A B : Finset ℤ) (r q : ℤ), 0 < q ∧ (∀ z ∈ A, z % 2 = 0) ∧ (∀ z ∈ B, z % 2 = 1) ∧
      A.Nonempty ∧ B.Nonempty ∧ B.card ≤ A.card ∧ A.card + B.card = Y.card ∧
      Y = (A ∪ B).image (aff r q) ∧ (∀ k, Free (k + 1) Y → Free k A ∧ Free k B) := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split hY
  have hcard : X₀.card + X₁.card = Y.card := by rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨A, B, eA, oB, hA, hB⟩ := normalize_split hq h0 h1
  have hq' : q ≠ 0 := hq.ne'
  refine ⟨A, B, r, q, hq, eA, oB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hX₀ne
    rw [hA] at hx
    obtain ⟨z, hz, -⟩ := mem_image.mp hx
    exact ⟨z, hz⟩
  · obtain ⟨x, hx⟩ := hX₁ne
    rw [hB] at hx
    obtain ⟨z, hz, -⟩ := mem_image.mp hx
    exact ⟨z, hz⟩
  · rw [hA, hB, card_image_aff hq', card_image_aff hq'] at hle; exact hle
  · rw [hA, hB, card_image_aff hq', card_image_aff hq'] at hcard; exact hcard
  · rw [image_union, ← hA, ← hB, hunion]
  · intro k hk
    have f0 := child_free hq hX₀ hX₁ h0 h1 hX₁ne hk
    have f1 := child_free' hq hX₀ hX₁ h0 h1 hX₀ne hk
    rw [hA] at f0
    rw [hB] at f1
    exact ⟨(free_image_iff hq').mp f0, (free_image_iff hq').mp f1⟩
lemma form_parity {G : Finset ℤ} {c σ v : ℤ} (hG : ∀ x ∈ G, x % 2 = c % 2) (h : Form G σ v) :
    v % 2 = (σ * c) % 2 :=
  form_mod (n := 2) (fun x hx => hG x hx) h
end W33

-- TransferStatement
namespace Private963

def Transfer : Prop :=
  ∀ (X B : Finset ℤ) (m d : ℤ), d ≠ 0 →
    (∀ i : ℤ, 0 ≤ i → i ≤ 12 → m + d * i ∈ X) →
    B ⊆ X → 12 ≤ B.card → (∀ b ∈ B, ¬ d ∣ b - m) →
    ∃ D ⊆ X, D.card = 7 ∧ W33.Aff D

end Private963

-- TransferProof
namespace Private963

open Finset SixRows

-- Subtract the two membership indicators. A point with different membership
-- gives a nonzero coefficient, even if the two sets overlap.
private theorem coefficients {D T S : Finset ℤ} (hT : T ⊆ D) (hS : S ⊆ D)
    (hc : T.card = S.card) (hs : T.sum id = S.sum id) (hne : T ≠ S) :
    ∃ f : ℤ → ℤ, (∀ z, f z ∈ ternary) ∧ (∑ z ∈ D, f z) = 0 ∧
      (∑ z ∈ D, f z * z) = 0 ∧ (∃ z ∈ D, f z ≠ 0) := by
  let f (z : ℤ) : ℤ := (if z ∈ T then 1 else 0) - (if z ∈ S then 1 else 0)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases ht : z ∈ T <;> by_cases hu : z ∈ S <;> simp [f, ternary, ht, hu]
  · simp only [f, sum_sub_distrib, sum_boole, filter_mem_eq_of_subset hT,
      filter_mem_eq_of_subset hS, hc, sub_self]
  · simp only [f, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← sum_filter,
      filter_mem_eq_of_subset hT, filter_mem_eq_of_subset hS]
    exact sub_eq_zero.mpr hs
  · by_contra! hzero
    apply hne
    ext z
    constructor
    · intro ht
      by_contra hu
      simpa [f, ht, hu] using hzero z (hT ht)
    · intro hu
      by_contra ht
      simpa [f, ht, hu] using hzero z (hS hu)

-- The stored term is in the row's original coordinates. The weighted sum
-- after translation by m and scaling by d uses both fields of the term.
private theorem encodeRow {m d : ℤ} (hinj : Function.Injective (W33.aff m d))
    (f : ℤ → ℤ) (hf : ∀ z, f z ∈ ternary) (g : Row) (hn : g.Nodup) :
    ∃ t ∈ rowTerms g,
      (∑ z ∈ g.toFinset.image (W33.aff m d), f z) = t.coeffSum ∧
      (∑ z ∈ g.toFinset.image (W33.aff m d), f z * z) =
        t.coeffSum * m + t.weightedSum * d ∧
      (t.nontrivial = true ∨ ∀ z ∈ g.toFinset.image (W33.aff m d), f z = 0) := by
  induction g with
  | nil =>
    refine ⟨⟨0, 0, false⟩, ?_⟩
    simp [rowTerms]
  | cons i g ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨t, ht, hc, hw, htflag⟩ := ih hn'
    have hnew : W33.aff m d i ∉ g.toFinset.image (W33.aff m d) := by
      rintro h
      obtain ⟨j, hj, hji⟩ := mem_image.mp h
      exact hi ((hinj hji) ▸ List.mem_toFinset.mp hj)
    let a := f (W33.aff m d i)
    rw [List.toFinset_cons, image_insert, sum_insert hnew, sum_insert hnew]
    refine ⟨⟨t.coeffSum + a, t.weightedSum + a * i, t.nontrivial || a != 0⟩,
      List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨a, hf _, rfl⟩⟩, ?_, ?_, ?_⟩
    · rw [hc]
      exact add_comm _ _
    · rw [hw]
      dsimp only [a, W33.aff]
      ring
    · by_cases ha : a = 0
      · rcases htflag with ht' | hz
        · left
          simp [ht']
        · right
          intro z hz'
          rcases mem_insert.mp hz' with rfl | h
          · exact ha
          · exact hz z h
      · left
        simp [ha]

private def normalize (m d z : ℤ) : ℚ := ((z : ℚ) - m) / d

-- Clear the common nonzero denominator. Balance cancels the translation.
private theorem normalizedSum {m d a b x y c w : ℤ} (hd : d ≠ 0)
    (hbal : c + a + b = 0) (hval : b * y + (a * x + (c * m + w * d)) = 0) :
    (w : ℚ) + (a : ℚ) * normalize m d x + (b : ℚ) * normalize m d y = 0 := by
  have hint : w * d + a * (x - m) + b * (y - m) = 0 := by
    linear_combination hval - m * hbal
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold normalize
  field_simp
  rw [mul_zero]
  exact_mod_cast hint

private theorem rowFacts :
    ∀ g ∈ rows, g.Nodup ∧ g.toFinset.card = 5 ∧ ∀ i ∈ g, 0 ≤ i ∧ i ≤ 12 := by
  decide +kernel

-- Pull back the two rational witnesses to the original integer points.
private theorem chooseRow {B : Finset ℤ} {m d : ℤ} (hd : d ≠ 0) (hcard : 12 ≤ B.card)
    (hb : ∀ b ∈ B, ¬ d ∣ b - m) :
    ∃ x ∈ B, ∃ y ∈ B, y ≠ x ∧ ∃ g ∈ rows,
      ¬ HasRelation g (normalize m d x) (normalize m d y) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hi : Function.Injective (normalize m d) := by
    intro x y h
    have he : (x : ℚ) - m = (y : ℚ) - m := (div_left_inj' hd').mp h
    have hxy : (x : ℚ) = (y : ℚ) := sub_left_inj.mp he
    exact_mod_cast hxy
  have hs : 12 ≤ (B.image (normalize m d)).card := by
    rwa [card_image_of_injective _ hi]
  have hn : NoIntegralPoints (B.image (normalize m d)) := by
    intro u hu z h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have he : (x : ℚ) - m = (z : ℚ) * d := (div_eq_iff hd').mp h
    have he' : x - m = z * d := by exact_mod_cast he
    exact hb x hx ⟨z, he'.trans (mul_comm z d)⟩
  obtain ⟨u, hu, v, hv, huv, g, hg, hfree⟩ := progression_bridge _ hs hn
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact ⟨x, hx, y, hy, fun h => huv.ne (congrArg _ h.symm), g, hg, hfree⟩

theorem transfer : Transfer := by
  intro X B m d hd hprog hBX hcard hb
  obtain ⟨x, hx, y, hy, hyx, g, hg, hfree⟩ := chooseRow hd hcard hb
  obtain ⟨hn, hgc, hrange⟩ := rowFacts g hg
  let G := g.toFinset.image (W33.aff m d)
  have hi : Function.Injective (W33.aff m d) := by
    intro i j h
    exact mul_left_cancel₀ hd (add_left_cancel h)
  have hG : G ⊆ X := by
    intro z hz
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hz
    exact (hrange i (List.mem_toFinset.mp hi')).elim (hprog i)
  have hout : ∀ b ∈ B, b ∉ G := by
    intro b hB h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hb _ hB ⟨i, add_sub_cancel_left _ _⟩
  have hxG := hout x hx
  have hyG : y ∉ insert x G := by simp [hyx, hout y hy]
  refine ⟨insert y (insert x G),
    insert_subset (hBX hy) (insert_subset (hBX hx) hG), ?_, ?_⟩
  · have hGcard : G.card = 5 := (card_image_of_injective _ hi).trans hgc
    rw [card_insert_of_notMem hyG, card_insert_of_notMem hxG, hGcard]
  intro T hT S hS _ hc hs
  by_contra hne
  obtain ⟨f, hf, hc', hs', z, hz, hz'⟩ := coefficients hT hS hc hs hne
  obtain ⟨t, ht, htc, htw, hflag⟩ := encodeRow hi f hf g hn
  rw [sum_insert hyG, sum_insert hxG, htc] at hc'
  rw [sum_insert hyG, sum_insert hxG, htw] at hs'
  have hbal : t.coeffSum + f x + f y = 0 := by omega
  apply hfree
  refine ⟨t, ht, f x, hf x, f y, hf y, hbal, ?_, normalizedSum hd hbal hs'⟩
  rcases hflag with ht' | hz0
  · exact Or.inl ht'
  rcases mem_insert.mp hz with rfl | hz
  · exact Or.inr (Or.inr hz')
  rcases mem_insert.mp hz with rfl | hz
  · exact Or.inr (Or.inl hz')
  exact (hz' (hz0 z hz)).elim


end Private963

-- JoinStatement
namespace Private963

def Class13 : Prop :=
  ∀ X : Finset ℤ, X.card = 13 → W33.Free 6 X →
    ∃ m d : ℤ, d ≠ 0 ∧ ∀ i : ℤ, 0 ≤ i → i ≤ 12 → m + d * i ∈ X

def Affine25 : Prop :=
  ∀ X : Finset ℤ, 25 ≤ X.card → ∃ D ⊆ X, D.card = 7 ∧ W33.Aff D

def Join : Prop := Transfer → Class13 → Affine25

end Private963

-- JoinProof
open Finset
namespace Private963

/-- Apply the classification to the larger parity class in W33's normal form. -/
theorem join25 : Join := by
  intro transfer classify X hX
  by_contra h
  have free : W33.Free 7 X := fun D hD hc ha => h ⟨D, hD, hc, ha⟩
  obtain ⟨A, B, r, q, hq, evenA, oddB, -, -, hle, hcard, hImage, children⟩ :=
    W33.normal_form (by omega : 2 ≤ X.card)
  have freeA := (children 6 free).1
  have cap := W33.card_le_13_of_free6 freeA
  obtain ⟨m, d, hd, hAP⟩ := classify A (by omega) freeA
  have hm : m % 2 = 0 := evenA m (by simpa using hAP 0 le_rfl (by decide))
  have hmd : (m + d) % 2 = 0 :=
    evenA (m + d) (by simpa using hAP 1 (by decide) (by decide))
  have step : (2 : ℤ) ∣ d := by omega
  have outside : ∀ b ∈ B, ¬ d ∣ b - m := by
    intro b hb hdiv
    have := dvd_trans step hdiv
    have := oddB b hb
    omega
  obtain ⟨D, hD, hc, ha⟩ := transfer (A ∪ B) B m d hd
    (fun i hi hj => mem_union_left _ (hAP i hi hj)) subset_union_right (by omega) outside
  have freeAB : W33.Free 7 (A ∪ B) := (W33.free_image_iff hq.ne').mp (hImage ▸ free)
  exact freeAB D hD hc ha


end Private963

-- Cases963
open Finset
namespace Private963

def wheel (a b : ℤ) : Finset ℤ := {0, -a, a, -b, b, -(a+b), a+b}

def RowRule (p q r s u v : ℤ) : Prop :=
  v-u = q-p ∨ v-u = r-p ∨ v-u = s-p ∨ v-u = r-q ∨ v-u = s-q ∨ v-u = s-r ∨
  v-u = r+s-p-q ∨ v-u = q+s-p-r ∨ v-u = p+s-q-r ∨ v-u = q+r-p-s ∨
  u+v = p+q ∨ u+v = p+r ∨ u+v = p+s ∨ u+v = q+r ∨ u+v = q+s ∨ u+v = r+s ∨
  u+v = q+r+s-p ∨ u+v = p+r+s-q ∨ u+v = p+q+s-r ∨ u+v = p+q+r-s

def AllRows (A B : Finset ℤ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u < v →
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A,
  p < q → q < r → r < s → p+s ≠ q+r → RowRule p q r s u v

def ThreeRule (p q r u v w : ℤ) : Prop :=
  v-u = q-p ∨ v-u = r-p ∨ v-u = r-q ∨ w-u = q-p ∨ w-u = r-p ∨ w-u = r-q ∨
  w-v = q-p ∨ w-v = r-p ∨ w-v = r-q ∨
  u+v = p+q ∨ u+v = p+r ∨ u+v = q+r ∨ u+w = p+q ∨ u+w = p+r ∨ u+w = q+r ∨
  v+w = p+q ∨ v+w = p+r ∨ v+w = q+r

def AllTriples (A B : Finset ℤ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, u < v → v < w →
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, p < q → q < r → ThreeRule p q r u v w

def InterPairs (a : ℤ) (B : Finset ℤ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u < v →
    u+v = 0 ∨ v-u = a ∨ v-u = 2*a ∨ v-u = 3*a ∨ v-u = 4*a ∨ v-u = 5*a ∨
    ((v-u = 6*a ∨ v-u = 8*a) ∧ (u+v = a ∨ u+v = -a))

def Centered (a : ℤ) (B : Finset ℤ) : Prop :=
  ∀ x ∈ B, 2*x = -5*a ∨ 2*x = -3*a ∨ 2*x = -a ∨ 2*x = a ∨ 2*x = 3*a ∨ 2*x = 5*a

end Private963

-- RowProof
open Finset W33
namespace Private963

-- A balanced relation that appears on inserting a point gives its representation.
private lemma rowFormOfInsert {G : Finset ℤ} {x : ℤ} (ha : Aff G)
    (hbad : ¬ Aff (insert x G)) : Form G 1 x := by
  have drop : ∀ S ⊆ insert x G, x ∉ S → S ⊆ G := by
    intro S hS hnot y hy
    rcases mem_insert.mp (hS hy) with rfl | h
    · exact absurd hy hnot
    · exact h
  have step : ∀ T ⊆ insert x G, ∀ S ⊆ insert x G, Disjoint T S →
      T.card = S.card → T.sum id = S.sum id → x ∈ S → Form G 1 x := by
    intro T hT S hS hd hc hs hx
    have hxe : S.erase x ⊆ G :=
      drop _ ((erase_subset _ _).trans hS) (notMem_erase _ _)
    refine ⟨T, drop _ hT (fun h => disjoint_left.mp hd h hx),
      S.erase x, hxe, hd.mono_right (erase_subset _ _), ?_, ?_⟩
    · rw [card_erase_of_mem hx]
      have := card_pos.mpr ⟨x, hx⟩
      omega
    · rw [hs, ← sum_erase_add S id hx, id_eq, add_sub_cancel_left]
  by_contra hn
  apply hbad
  intro T hT S hS hd hc hs
  have hxT : x ∉ T := fun h => hn (step S hS T hT hd.symm hc.symm hs.symm h)
  have hxS : x ∉ S := fun h => hn (step T hT S hS hd hc hs h)
  exact ha T (drop _ hT hxT) S (drop _ hS hxS) hd hc hs

private lemma rowForms {G : Finset ℤ} {u v : ℤ} (he : ∀ x ∈ G, x % 2 = 0)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (ha : Aff G)
    (hbad : ¬ Aff (insert v (insert u G))) :
    Form G 0 (v - u) ∨ Form G 2 (u + v) := by
  obtain ⟨hnu, hau⟩ := aff_insert_of_split (a := u) (q := 1) (r := 0)
    (by decide) (fun x hx => by simpa [Int.ModEq] using he x hx)
    (by simpa [Int.ModEq] using hu) ha
  rcases (form_insert hnu).mp (rowFormOfInsert hau hbad) with h | h | h
  · have := form_parity (c := 0) he h
    omega
  · exact Or.inl h
  · rw [add_comm u v]
    exact Or.inr h

-- Expand a four-point form by successively removing its first point.
-- The expansion follows @jleguina's W33.form4_three, PR 67185.
private lemma rowLast {a σ v : ℤ} :
    Form {a} σ v ↔ (σ = 0 ∧ v = 0) ∨ (σ - 1 = 0 ∧ v - a = 0) ∨
      (σ + 1 = 0 ∧ v + a = 0) := by
  rw [← insert_empty_eq a, form_insert (notMem_empty a), form_empty, form_empty, form_empty]

private lemma rowDiff {p q r s u v : ℤ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (huv : u < v) (h : Form {p, q, r, s} 0 (v - u)) : RowRule p q r s u v := by
  simp only [form_insert (show p ∉ ({q, r, s} : Finset ℤ) by simp; omega),
    form_insert (show q ∉ ({r, s} : Finset ℤ) by simp; omega),
    form_insert (show r ∉ ({s} : Finset ℤ) by simp [hrs.ne]), rowLast] at h
  norm_num at h
  unfold RowRule
  omega

private lemma rowSum {p q r s u v : ℤ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : Form {p, q, r, s} 2 (u + v)) : RowRule p q r s u v := by
  simp only [form_insert (show p ∉ ({q, r, s} : Finset ℤ) by simp; omega),
    form_insert (show q ∉ ({r, s} : Finset ℤ) by simp; omega),
    form_insert (show r ∉ ({s} : Finset ℤ) by simp [hrs.ne]), rowLast] at h
  norm_num at h
  unfold RowRule
  omega

theorem allRows {A B : Finset ℤ} (he : ∀ x ∈ A, x % 2 = 0) (ho : ∀ y ∈ B, y % 2 = 1)
    (hf : W33.Free 6 (A ∪ B)) : AllRows A B := by
  intro u hu v hv huv p hp q hq r hr s hs hpq hqr hrs hne
  let G : Finset ℤ := {p, q, r, s}
  have hG : G ⊆ A :=
    insert_subset hp (insert_subset hq (insert_subset hr (singleton_subset_iff.mpr hs)))
  have hGe : ∀ x ∈ G, x % 2 = 0 := fun x hx => he x (hG hx)
  have hGc : G.card = 4 := by
    simp [G, hpq.ne, hqr.ne, hrs.ne, (hpq.trans hqr).ne, (hqr.trans hrs).ne,
      (hpq.trans (hqr.trans hrs)).ne]
  have hnu : u ∉ G := fun h => absurd (hGe u h) (by have := ho u hu; omega)
  have hnv : v ∉ G := fun h => absurd (hGe v h) (by have := ho v hv; omega)
  have hbad : ¬ Aff (insert v (insert u G)) := by
    apply hf
    · exact insert_subset (mem_union_right _ hv)
        (insert_subset (mem_union_right _ hu) (hG.trans subset_union_left))
    · rw [card_insert_of_notMem (by simp [huv.ne', hnv]), card_insert_of_notMem hnu, hGc]
  have ha : Aff G := (aff_four_iff hpq hqr hrs).mpr hne
  rcases rowForms hGe (ho u hu) (ho v hv) ha hbad with h | h
  · exact rowDiff hpq hqr hrs huv h
  · exact rowSum hpq hqr hrs h

end Private963

-- TriplesProof
open Finset
namespace Private963

-- Adapt the local finish argument in W33.exists_aff_six_of_h3_pair_aux.
-- W33 credits @dasante78 for this argument and the two supporting lemmas.
theorem allTriples {A B : Finset ℤ} (he : ∀ x ∈ A, x % 2 = 0) (ho : ∀ y ∈ B, y % 2 = 1)
    (hf : W33.Free 6 (A ∪ B)) : AllTriples A B := by
  intro u hu v hv w hw huv hvw p hp q hq r hr hpq hqr
  by_contra h
  have subA : ({p, q, r} : Finset ℤ) ⊆ A :=
    insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have subB : ({u, v, w} : Finset ℤ) ⊆ B :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have cardA : ({p, q, r} : Finset ℤ).card = 3 := by
    simp [hpq.ne, hqr.ne, (hpq.trans hqr).ne]
  have cardB : ({u, v, w} : Finset ℤ).card = 3 := by
    simp [huv.ne, hvw.ne, (huv.trans hvw).ne]
  have diffs : ∀ d : ℤ, (d = q-p ∨ d = r-q ∨ d = r-p) →
      (d = v-u ∨ d = w-v ∨ d = w-u) → False := by
    intro d hd heq
    apply h
    unfold ThreeRule
    rcases hd with rfl | rfl | rfl <;> rcases heq with e | e | e <;>
      repeat' first | exact e.symm | left; exact e.symm | right
  have sums : ∀ t : ℤ, (t = p+q ∨ t = p+r ∨ t = q+r) →
      (t = u+v ∨ t = u+w ∨ t = v+w) → False := by
    intro t ht heq
    apply h
    unfold ThreeRule
    rcases ht with rfl | rfl | rfl <;> rcases heq with e | e | e <;>
      repeat' first | exact e.symm | left; exact e.symm | right
  obtain ⟨disj, aff⟩ := W33.aff_union_of_split_le_three (q := 1) (r := 0) (by decide)
    (T₀ := {p, q, r}) (T₁ := {u, v, w})
    (fun x hx => by simpa [Int.ModEq] using he x (subA hx))
    (fun y hy => by simpa [Int.ModEq] using ho y (subB hy))
    cardA.le cardB.le
    (by
      intro x hx x' hx' hxx y hy y' hy' hyy eq
      have hpairs := (W33.pair_diff_sum_three hpq hqr hx hx' hxx).1
      rw [eq] at hpairs
      exact diffs _ hpairs (W33.pair_diff_sum_three huv hvw hy hy' hyy).1)
    (by
      intro x hx x' hx' hxx y hy y' hy' hyy eq
      have hpairs := (W33.pair_diff_sum_three hpq hqr hx hx' hxx).2
      rw [eq] at hpairs
      exact sums _ hpairs (W33.pair_diff_sum_three huv hvw hy hy' hyy).2)
  exact hf _ (union_subset_union subA subB)
    (by rw [card_union_of_disjoint disj, cardA, cardB]) aff

theorem interPairs {a : ℤ} {B : Finset ℤ} (ha : 0 < a)
    (hr : AllRows (wheel a (2*a)) B) : InterPairs a B := by
  intro u hu v hv huv
  have row := hr u hu v hv huv
  have lo : -(a + 2*a) ∈ wheel a (2*a) := by simp [wheel]
  have hi : a + 2*a ∈ wheel a (2*a) := by simp [wheel]
  have n₂ : -(2*a) ∈ wheel a (2*a) := by simp [wheel]
  have n₁ : -a ∈ wheel a (2*a) := by simp [wheel]
  have z : 0 ∈ wheel a (2*a) := by simp [wheel]
  have p₁ : a ∈ wheel a (2*a) := by simp [wheel]
  have p₂ : 2*a ∈ wheel a (2*a) := by simp [wheel]
  by_cases hs : u+v = 0
  · exact Or.inl hs
  by_cases short : v-u = a ∨ v-u = 2*a ∨ v-u = 3*a ∨ v-u = 4*a ∨ v-u = 5*a
  · rcases short with h | h | h | h | h <;>
      repeat' first | left; exact h | right
  right; right; right; right; right; right
  rcases lt_or_gt_of_ne hs with hn | hp
  · have sum : u+v = -a := by
      have test := row _ n₁ _ p₁ _ p₂ _ hi (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at test
      omega
    refine ⟨?_, Or.inr sum⟩
    have test := row _ lo _ n₂ _ z _ hi (by omega) (by omega) (by omega) (by omega)
    unfold RowRule at test
    omega
  · have sum : u+v = a := by
      have test := row _ lo _ n₂ _ n₁ _ p₁ (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at test
      omega
    refine ⟨?_, Or.inl sum⟩
    have test := row _ lo _ z _ p₂ _ hi (by omega) (by omega) (by omega) (by omega)
    unfold RowRule at test
    omega


end Private963

-- RatioProof
namespace Private963
open Finset

-- Use one fixed pair at a time. Reflection keeps the distance and reverses the sum.
private def RowsAt (a b u v : ℤ) : Prop :=
  ∀ p ∈ wheel a b, ∀ q ∈ wheel a b, ∀ r ∈ wheel a b, ∀ s ∈ wheel a b,
    p < q → q < r → r < s → p+s ≠ q+r → RowRule p q r s u v

private theorem wheelNeg {a b x : ℤ} (hx : x ∈ wheel a b) : -x ∈ wheel a b := by
  simp only [wheel, mem_insert, mem_singleton] at *
  omega

private theorem mirrorRule {p q r s u v : ℤ}
    (h : RowRule (-s) (-r) (-q) (-p) u v) : RowRule p q r s (-v) (-u) := by
  unfold RowRule at *
  rw [show -u - -v = v-u by omega, show -v + -u = -(u+v) by omega]
  simp only [neg_eq_iff_eq_neg]
  ring_nf at *
  grind only

private theorem mirrorRows {a b u v : ℤ} (hr : RowsAt a b u v) :
    RowsAt a b (-v) (-u) := by
  intro p hp q hq r hr' s hs hpq hqr hrs hne
  apply mirrorRule
  exact hr (-s) (wheelNeg hs) (-r) (wheelNeg hr') (-q) (wheelNeg hq) (-p) (wheelNeg hp)
    (by omega) (by omega) (by omega) (by omega)

-- The row indices refer to the sorted wheel [-(a+b), -b, -a, 0, a, b, a+b].
private theorem positivePair {a b u v : ℤ}
    (ha : 0 < a) (hab : a < b) (hne : b ≠ 2*a)
    (hea : a % 2 = 0) (heb : b % 2 = 0) (hu : u % 2 = 1)
    (huv : u < v) (hs : 0 < u+v) (hr : RowsAt a b u v) :
    v-u = a ∨ v-u = b ∨ v-u = a+b ∨ v-u = 2*a+b := by
  by_contra! hout
  obtain ⟨h1, h2, h3, h4⟩ := hout
  have m0 : -(a+b) ∈ wheel a b := by simp [wheel]
  have m1 : -b ∈ wheel a b := by simp [wheel]
  have m2 : -a ∈ wheel a b := by simp [wheel]
  have m3 : 0 ∈ wheel a b := by simp [wheel]
  have m4 : a ∈ wheel a b := by simp [wheel]
  have m5 : b ∈ wheel a b := by simp [wheel]
  have m6 : a+b ∈ wheel a b := by simp [wheel]
  by_cases hlt : v-u < a+2*b
  · have hs1 : u+v = a ∨ u+v = a+b ∨ u+v = 2*a+b ∨ u+v = 3*a+2*b := by
      have h := hr _ m0 _ m3 _ m4 _ m6 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    have hs2 : u+v = a+b := by
      have h := hr _ m0 _ m3 _ m5 _ m6 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    clear hs1
    have hd : v-u = b-a ∨ v-u = 2*b := by
      have h := hr _ m0 _ m1 _ m2 _ m5 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    have h := hr _ m1 _ m2 _ m3 _ m4 (by omega) (by omega) (by omega) (by omega)
    unfold RowRule at h
    omega
  · have hs1 : u+v ≤ b := by
      have h := hr _ m1 _ m2 _ m3 _ m4 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    have hs2 : u+v = a := by
      by_contra hne'
      have hd : v-u = 3*a+b := by
        have h := hr _ m0 _ m2 _ m3 _ m4 (by omega) (by omega) (by omega) (by omega)
        unfold RowRule at h
        omega
      have h := hr _ m0 _ m3 _ m4 _ m6 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    have hd : v-u = a+2*b ∨ v-u = a+3*b := by
      have h := hr _ m0 _ m1 _ m3 _ m5 (by omega) (by omega) (by omega) (by omega)
      unfold RowRule at h
      omega
    have h := hr _ m0 _ m3 _ m5 _ m6 (by omega) (by omega) (by omega) (by omega)
    unfold RowRule at h
    omega

private theorem sixCover {B : Finset ℤ} {i j k l m n : ℤ}
    (hc : B.card = 6) (hs : B ⊆ {i,j,k,l,m,n}) : B = {i,j,k,l,m,n} := by
  apply eq_of_subset_of_card_le hs
  rw [hc]
  simpa using List.toFinset_card_le [i,j,k,l,m,n]

-- Compare the first three positive distances from L with the distances from U.
private theorem fourDistances {a b : ℤ} {B : Finset ℤ}
    (ha : 0 < a) (hab : a < b) (hc : B.card = 6)
    (hp : ∀ u ∈ B, ∀ v ∈ B, u < v →
      u+v = 0 ∨ v-u = a ∨ v-u = b ∨ v-u = a+b ∨ v-u = 2*a+b) :
    b = 2*a := by
  have hn : B.Nonempty := card_pos.mp (by omega)
  let L := B.min' hn
  let U := B.max' hn
  have hL : L ∈ B := B.min'_mem _
  have hU : U ∈ B := B.max'_mem _
  have hmin : ∀ x ∈ B, L ≤ x := fun x hx => B.min'_le _ hx
  have hmax : ∀ x ∈ B, x ≤ U := fun x hx => B.le_max' _ hx
  have hlow : B = {L, -L, L+a, L+b, L+(a+b), L+(2*a+b)} := by
    apply sixCover hc
    intro x hx
    simp only [mem_insert, mem_singleton]
    rcases (hmin x hx).eq_or_lt with he | hlt
    · exact Or.inl he.symm
    have h := hp L hL x hx hlt
    omega
  have hhigh : B = {U, -U, U-a, U-b, U-(a+b), U-(2*a+b)} := by
    apply sixCover hc
    intro x hx
    simp only [mem_insert, mem_singleton]
    rcases (hmax x hx).eq_or_lt with he | hlt
    · exact Or.inl he
    have h := hp x hx U hU hlt
    omega
  have hcenter : L+U = 0 := by
    have h₁ := hmax (-L) (by rw [hlow]; simp)
    have h₂ := hmin (-U) (by rw [hhigh]; simp)
    omega
  have hwidth := hmax (L+(2*a+b)) (by rw [hlow]; simp)
  have ha' := hp (L+a) (by rw [hlow]; simp) U hU (by omega)
  have hb' := hp (L+b) (by rw [hlow]; simp) U hU (by omega)
  have hc' := hp (L+(a+b)) (by rw [hlow]; simp) U hU (by omega)
  omega

theorem ratio {a b : ℤ} {B : Finset ℤ} (ha : 0 < a) (hab : a < b) (hea : a % 2 = 0)
    (heb : b % 2 = 0) (ho : ∀ x ∈ B, x % 2 = 1) (hc : B.card = 6)
    (hr : AllRows (wheel a b) B) : b = 2*a := by
  by_contra hne
  apply hne
  apply fourDistances ha hab hc
  intro u hu v hv huv
  have h : RowsAt a b u v := hr u hu v hv huv
  rcases lt_trichotomy (u+v) 0 with hs | hs | hs
  · have hv' : (-v) % 2 = 1 := by have := ho v hv; omega
    have h' := positivePair ha hab hne hea heb hv' (by omega) (by omega) (mirrorRows h)
    omega
  · exact Or.inl hs
  · exact Or.inr (positivePair ha hab hne hea heb (ho u hu) huv hs h)


end Private963

-- IntervalProof
open Finset
namespace Private963

-- A cover of six points by six candidates is exact, even without a distinctness proof.
private lemma interval_cover {B : Finset ℤ} {a L U p q : ℤ} (hc : B.card = 6)
    (hb : ∀ z ∈ B, L ≤ z ∧ z ≤ U)
    (h : ∀ z ∈ B, L < z → z < U → z = U-a ∨ z = U-2*a ∨ z = p ∨ z = q) :
    U-a ∈ B ∧ U-2*a ∈ B ∧ q ∈ B := by
  have hsub : B ⊆ {L,U,U-a,U-2*a,p,q} := by
    intro z hz
    obtain ⟨hl, hu⟩ := hb z hz
    simp only [mem_insert, mem_singleton]
    rcases hl.eq_or_lt with he | hl
    · exact Or.inl he.symm
    rcases hu.eq_or_lt with he | hu
    · exact Or.inr (Or.inl he)
    exact Or.inr (Or.inr (h z hz hl hu))
  have heq := eq_of_subset_of_card_le hsub (by
    rw [hc]
    repeat apply le_trans (card_insert_le _ _) ∘ Nat.succ_le_succ
    simp)
  rw [heq]
  simp

private lemma interval_pos {a L z U : ℤ} (ha : 0 < a) (hs : L+U = 0)
    (hx : 3*a ≤ z-L) (hy : 3*a ≤ U-z)
    (h : ThreeRule 0 a (2*a) L z U) : z-L = 3*a := by
  unfold ThreeRule at h
  omega

private lemma interval_neg {a L z U : ℤ} (ha : 0 < a) (hs : L+U = 0)
    (hx : 3*a ≤ z-L) (hy : 3*a ≤ U-z)
    (h : ThreeRule (-(2*a)) (-a) 0 L z U) : U-z = 3*a := by
  unfold ThreeRule at h
  omega

private lemma interval_three {a L z U : ℤ} (ha : 0 < a) (hs : L+U = a)
    (hx : 3*a ≤ z-L) (hy : U-z = 3*a)
    (h : ThreeRule (-(a+2*a)) (-(2*a)) (-a) L z U) : False := by
  unfold ThreeRule at h
  omega

private lemma interval_end {a U : ℤ} (ha : 0 < a) (hea : a % 2 = 0)
    (hu : U % 2 = 1) (hd : 4*a ≤ 2*U)
    (h : ThreeRule (-(a+2*a)) 0 (a+2*a) (U-2*a) (U-a) U) : 2*U = 5*a := by
  unfold ThreeRule at h
  omega

-- In each diameter range the four interior points have at most four locations.
private lemma interval_top {a : ℤ} {B : Finset ℤ} {L U : ℤ}
    (ha : 0 < a) (hea : a % 2 = 0) (hu : U % 2 = 1)
    (hc : B.card = 6) (hp : InterPairs a B) (ht : AllTriples (wheel a (2*a)) B)
    (hL : L ∈ B) (hU : U ∈ B) (hb : ∀ z ∈ B, L ≤ z ∧ z ≤ U) (hs : 0 ≤ L+U) :
    4*a ≤ 2*U ∧ U-a ∈ B ∧ U-2*a ∈ B := by
  by_cases hd : U-L ≤ 5*a
  · obtain ⟨h1, h2, h4⟩ := interval_cover (a := a) (p := U-3*a) (q := U-4*a) hc hb (by
      intro z hz hl hr
      have := hp z hz U hU hr
      omega)
    have := (hb _ h4).1
    exact ⟨by omega, h1, h2⟩
  refine ⟨by omega, ?_⟩
  have he := hp L hL U hU (by omega)
  rcases (show L+U = 0 ∨ (L+U = a ∧ 6*a ≤ U-L) by omega) with h0 | ⟨h1, h6⟩
  · -- With opposite endpoints, each interior point is close to an endpoint.
    obtain ⟨hA, hB, _⟩ := interval_cover (a := a) (p := L+a) (q := L+2*a) hc hb (by
      intro z hz hl hr
      by_contra h
      have hx : 3*a ≤ z-L := by
        have := hp L hL z hz hl
        omega
      have hy : 3*a ≤ U-z := by
        have := hp z hz U hU hr
        omega
      have tri := ht L hL z hz U hU hl hr
      have x3 := interval_pos ha h0 hx hy (tri 0 (by simp [wheel]) a (by simp [wheel])
        (2*a) (by simp [wheel]) ha (by omega))
      have y3 := interval_neg ha h0 hx hy (tri (-(2*a)) (by simp [wheel])
        (-a) (by simp [wheel]) 0 (by simp [wheel]) (by omega) (by omega))
      omega)
    exact ⟨hA, hB⟩
  · -- When the endpoint sum is a, the only interior gap to exclude is 3a.
    obtain ⟨hA, hB, _⟩ := interval_cover (a := a) (p := U-4*a) (q := U-5*a) hc hb (by
      intro z hz hl hr
      have h3 : U-z ≠ 3*a := by
        intro hy
        exact interval_three ha h1 (by omega) hy
          (ht L hL z hz U hU hl hr (-(a+2*a)) (by simp [wheel]) (-(2*a))
            (by simp [wheel]) (-a) (by simp [wheel]) (by omega) (by omega))
      have := hp z hz U hU hr
      omega)
    exact ⟨hA, hB⟩

theorem interval {a : ℤ} {B : Finset ℤ} (ha : 0 < a) (hea : a % 2 = 0)
    (ho : ∀ x ∈ B, x % 2 = 1) (hc : B.card = 6) (hp : InterPairs a B)
    (ht : AllTriples (wheel a (2*a)) B) (L U : ℤ) (hL : L ∈ B) (hU : U ∈ B)
    (hb : ∀ z ∈ B, L ≤ z ∧ z ≤ U) (hs : 0 ≤ L+U) : Centered a B := by
  obtain ⟨hd, h1, h2⟩ := interval_top ha hea (ho U hU) hc hp ht hL hU hb hs
  have h5 := interval_end ha hea (ho U hU) hd
    (ht (U-2*a) h2 (U-a) h1 U hU (by omega) (by omega)
      (-(a+2*a)) (by simp [wheel]) 0 (by simp [wheel]) (a+2*a)
      (by simp [wheel]) (by omega) (by omega))
  intro z hz
  obtain ⟨hl, hr⟩ := hb z hz
  rcases hr.eq_or_lt with h | h
  · omega
  have := hp z hz U hU h
  omega

end Private963

-- Normalize963
open Finset
namespace Private963

def Has13 (X : Finset ℤ) : Prop :=
  ∃ m d : ℤ, d ≠ 0 ∧ ∀ i : ℤ, 0 ≤ i → i ≤ 12 → m + d * i ∈ X

lemma has13_image {Z : Finset ℤ} {r q : ℤ} (hq : q ≠ 0) (h : Has13 Z) :
    Has13 (Z.image (W33.aff r q)) := by
  obtain ⟨m, d, hd, H⟩ := h
  refine ⟨r + q*m, q*d, mul_ne_zero hq hd, ?_⟩
  intro i hi hi'
  exact mem_image.mpr ⟨m+d*i, H i hi hi', by unfold W33.aff; ring⟩

lemma has13_center {B : Finset ℤ} {a : ℤ} (ha : 0 < a)
    (hea : a % 2 = 0) (hc : B.card = 6) (hc' : Centered a B) :
    Has13 (wheel a (2*a) ∪ B) := by
  let S : Finset ℤ := {-5*a, -3*a, -a, a, 3*a, 5*a}
  have hsub : B.image (W33.aff 0 2) ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa only [S, W33.aff, zero_add, mem_insert, mem_singleton] using hc' x hx
  have heq : B.image (W33.aff 0 2) = S := by
    apply eq_of_subset_of_card_le hsub
    rw [W33.card_image_aff (by decide : (2:ℤ) ≠ 0), hc]
    unfold S
    have h₁ := card_insert_le (-5*a) ({-3*a, -a, a, 3*a, 5*a} : Finset ℤ)
    have h₂ := card_insert_le (-3*a) ({-a, a, 3*a, 5*a} : Finset ℤ)
    have h₃ := card_insert_le (-a) ({a, 3*a, 5*a} : Finset ℤ)
    have h₄ := card_insert_le a ({3*a, 5*a} : Finset ℤ)
    have h₅ := card_insert_le (3*a) ({5*a} : Finset ℤ)
    rw [card_singleton] at h₅
    omega
  have cover : ∀ x : ℤ, 2*x ∈ S → x ∈ B := by
    intro x hx
    rw [← heq] at hx
    obtain ⟨y,hy,h⟩ := mem_image.mp hx
    unfold W33.aff at h
    rwa [show x = y by omega]
  refine ⟨-3*a, a/2, by omega, ?_⟩
  intro i hi hj
  have both : ∀ x, x ∈ wheel a (2*a) ∨ 2*x ∈ S → x ∈ wheel a (2*a) ∪ B :=
    fun x hx => mem_union.mpr (hx.imp_right (cover x))
  apply both
  simp only [wheel, S, mem_insert, mem_singleton]
  interval_cases i <;> omega

def OrientedRule : Prop :=
  ∀ (a b : ℤ) (B : Finset ℤ), 0 < a → a < b → a % 2 = 0 → b % 2 = 0 →
    (∀ y ∈ B, y % 2 = 1) → B.card = 6 → W33.Free 6 (wheel a b ∪ B) →
    ∀ L U : ℤ, L ∈ B → U ∈ B → (∀ z ∈ B, L ≤ z ∧ z ≤ U) → 0 ≤ L + U →
    b = 2*a ∧ Centered a B

private lemma center_any (rule : OrientedRule) {a b : ℤ} {B : Finset ℤ}
    (ha : 0 < a) (hab : a < b) (hea : a % 2 = 0) (heb : b % 2 = 0)
    (ho : ∀ y ∈ B, y % 2 = 1) (hc : B.card = 6) (hf : W33.Free 6 (wheel a b ∪ B)) :
    b = 2*a ∧ Centered a B := by
  have hn : B.Nonempty := card_pos.mp (by omega)
  let L := B.min' hn
  let U := B.max' hn
  have hL := B.min'_mem hn
  have hU := B.max'_mem hn
  have bounds : ∀ z ∈ B, L ≤ z ∧ z ≤ U := fun z hz => ⟨B.min'_le z hz, B.le_max' z hz⟩
  by_cases hs : 0 ≤ L + U
  · exact rule a b B ha hab hea heb ho hc hf L U hL hU bounds hs
  let f := W33.aff 0 (-1)
  have neg : ∀ x, f x = -x := by intro x; simp [f, W33.aff]
  have heq : (wheel a b).image f = wheel a b := by
    ext x
    simp only [wheel, image_insert, image_singleton, neg, neg_zero, neg_neg,
      mem_insert, mem_singleton]
    tauto
  have hf' : W33.Free 6 (wheel a b ∪ B.image f) := by
    have h : W33.Free 6 ((wheel a b ∪ B).image f) :=
      (W33.free_image_iff (by decide : (-1:ℤ) ≠ 0)).mpr hf
    rwa [image_union, heq] at h
  have ho' : ∀ y ∈ B.image f, y % 2 = 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [neg]
    have := ho z hz
    omega
  have hc' : (B.image f).card = 6 :=
    (W33.card_image_aff (by decide : (-1:ℤ) ≠ 0) B).trans hc
  have H : ∀ z ∈ B.image f, -U ≤ z ∧ z ≤ -L := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [neg]
    have := bounds x hx
    omega
  obtain ⟨h, c⟩ := rule a b _ ha hab hea heb ho' hc' hf' (-U) (-L)
    (mem_image.mpr ⟨U, hU, neg _⟩) (mem_image.mpr ⟨L, hL, neg _⟩) H (by omega)
  refine ⟨h, ?_⟩
  intro x hx
  have := c (f x) (mem_image_of_mem f hx)
  rw [neg] at this
  omega

theorem class_from_oriented (rule : OrientedRule) : Class13 := by
  intro X hX free
  obtain ⟨A, B, r, q, hq, he, ho, -, -, hle, hc, him, hsplit⟩ :=
    W33.normal_form (by omega : 2 ≤ X.card)
  have freeA := (hsplit 5 free).1
  have h7 := W33.card_le_seven_of_free5 freeA
  obtain ⟨m, a, b, ha, hab, hA⟩ := W33.classify_seven_no_aff_five (by omega : A.card = 7) freeA
  have hm := he m (by simp [hA])
  have hea : a % 2 = 0 := by have := he (m+a) (by simp [hA]); omega
  have heb : b % 2 = 0 := by have := he (m+b) (by simp [hA]); omega
  let f := W33.aff (-m) 1
  have hA' : A.image f = wheel a b := by
    rw [hA]
    simp only [wheel, image_insert, image_singleton, f, W33.aff, one_mul]
    congr 1 <;> ring_nf
  have hf : W33.Free 6 (A ∪ B) := (W33.free_image_iff hq.ne').mp (him ▸ free)
  have hfree : W33.Free 6 (wheel a b ∪ B.image f) := by
    have h : W33.Free 6 ((A ∪ B).image f) :=
      (W33.free_image_iff (by decide : (1:ℤ) ≠ 0)).mpr hf
    rwa [image_union, hA'] at h
  have ho' : ∀ y ∈ B.image f, y % 2 = 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have := ho z hz
    simp only [f, W33.aff, one_mul]
    omega
  have hc' : (B.image f).card = 6 :=
    (W33.card_image_aff (by decide : (1:ℤ) ≠ 0) B).trans (by omega)
  obtain ⟨hb, hcenter⟩ := center_any rule ha hab hea heb ho' hc' hfree
  have hp : Has13 ((A ∪ B).image f) := by
    rw [image_union, hA', hb]
    exact has13_center ha hea hc' hcenter
  have hx : Has13 (A ∪ B) := by
    obtain ⟨t, d, hd, H⟩ := hp
    refine ⟨m+t, d, hd, ?_⟩
    intro i hi hi'
    obtain ⟨x,hx,h⟩ := mem_image.mp (H i hi hi')
    simp only [f, W33.aff, one_mul] at h
    rwa [show m+t+d*i = x by omega]
  rw [him]
  exact has13_image hq.ne' hx

end Private963

-- Affine963
open Finset
namespace Private963

theorem oriented : OrientedRule := by
  intro a b B ha hab hea heb ho hc hf L U hL hU bounds hs
  have he : ∀ x ∈ wheel a b, x % 2 = 0 := by
    intro x hx
    simp only [wheel, mem_insert, mem_singleton] at hx
    omega
  have hr := allRows he ho hf
  have ht := allTriples he ho hf
  have hb := ratio ha hab hea heb ho hc hr
  subst b
  exact ⟨rfl, interval ha hea ho hc (interPairs ha hr) ht L U hL hU bounds hs⟩

theorem class13 : Class13 := class_from_oriented oriented
theorem affine25 : Affine25 := join25 transfer class13


end Private963

-- Large963
-- Credit: @jleguina, open-math-agents PR 67185.
-- Core963 contains the original comments and credits for W33.
open Finset
namespace W33
lemma exists_two_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, ∃ E ⊆ X, D.card = 4 ∧ E.card = 4 ∧ Aff D ∧ Aff E ∧ D.sum id ≠ E.sum id := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h2 : 2 ≤ X₁.card
  · obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < X₁.card by omega)
    have hFaff := aff_of_card_le_three (by omega : F.card ≤ 3)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₁ ha₁) hFaff
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₂ ha₂) hFaff
    refine ⟨insert a₁ F, insert_subset (hX₁ ha₁) (hF.trans hX₀),
      insert a₂ F, insert_subset (hX₁ ha₂) (hF.trans hX₀),
      by rw [card_insert_of_notMem hn1, hFc], by rw [card_insert_of_notMem hn2, hFc],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq]
    omega
  · obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨G, hG, hGc⟩ := exists_subset_card_eq (show 4 ≤ X₀.card by omega)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
    let F₁ := G.erase x₁
    let F₂ := G.erase x₂
    have hF₁c : F₁.card = 3 := by rw [card_erase_of_mem hx₁, hGc]
    have hF₂c : F₂.card = 3 := by rw [card_erase_of_mem hx₂, hGc]
    have hF₁ : F₁ ⊆ X₀ := (erase_subset _ _).trans hG
    have hF₂ : F₂ ⊆ X₀ := (erase_subset _ _).trans hG
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₁ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₂ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    have hs1 := sum_erase_add G id hx₁
    have hs2 := sum_erase_add G id hx₂
    refine ⟨insert a F₁, insert_subset (hX₁ ha) (hF₁.trans hX₀),
      insert a F₂, insert_subset (hX₁ ha) (hF₂.trans hX₀),
      by rw [card_insert_of_notMem hn1, hF₁c], by rw [card_insert_of_notMem hn2, hF₂c],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    dsimp only [F₁, F₂]
    simp only [id_eq] at hs1 hs2 ⊢
    omega
lemma form_singleton {a σ v : ℤ} :
    Form {a} σ v ↔ (σ = 0 ∧ v = 0) ∨ (σ = 1 ∧ v = a) ∨ (σ = -1 ∧ v = -a) := by
  rw [← insert_empty_eq a, form_insert (notMem_empty a), form_empty, form_empty, form_empty]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
lemma form4_three {a b c d v : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h : Form {a, b, c, d} 3 v) :
    v = b + c + d ∨ v = a + c + d ∨ v = a + b + d ∨ v = a + b + c := by
  simp only [form_insert (show a ∉ ({b, c, d} : Finset ℤ) by simp [hab, hac, had]),
    form_insert (show b ∉ ({c, d} : Finset ℤ) by simp [hbc, hbd]),
    form_insert (show c ∉ ({d} : Finset ℤ) by simp [hcd]), form_singleton] at h
  omega
lemma card_le_four_of_free {X : Finset ℤ} (h : ∀ F ⊆ X, F.card = 4 → ¬ Aff F) : X.card ≤ 4 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_four (by omega : 5 ≤ X.card)
  exact h D hD hDc hDa
lemma aff_three_one {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : a % 2 = b % 2) (hpb : b % 2 = c % 2) (hy : y % 2 ≠ a % 2) :
    Aff ({a, b, c, y} : Finset ℤ) := by
  have hK : Aff ({a, b, c} : Finset ℤ) := aff_of_card_le_three (card_le_three)
  have hres : ∀ x ∈ ({a, b, c} : Finset ℤ), x ≡ a % 2 [ZMOD 2 * 1] := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [Int.ModEq]
    rcases hx with rfl | rfl | rfl <;> omega
  have hya : y ≡ a % 2 + 1 [ZMOD 2 * 1] := by simp only [Int.ModEq]; omega
  obtain ⟨_, h⟩ := aff_insert_of_split (by norm_num) hres hya hK
  have he : ({a, b, c, y} : Finset ℤ) = insert y {a, b, c} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  rw [he]; exact h
lemma common_pair4 {a b c d t : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (h1 : t = c + d ∨ t = b + d ∨ t = b + c)
    (h2 : t = c + d ∨ t = a + d ∨ t = a + c) (h3 : t = b + d ∨ t = a + d ∨ t = a + b)
    (h4 : t = b + c ∨ t = a + c ∨ t = a + b) : t = a + d := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
lemma K1_four {a b c d y1 y2 w : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2)
    (F : ∀ y, y = y1 ∨ y = y2 → Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 w ∧
      Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 w ∧ Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 w ∧
      Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 w) : False := by
  have key : ∀ y, y = y1 ∨ y = y2 →
      (∀ e, w = 2 * e → False) ∧ (∀ e, w = 2 * e + 1 → e - y = a + d) := by
    intro y hyy
    obtain ⟨f1, f2, f3, f4⟩ := F y hyy
    have g1 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
    have g2 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
    have g3 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
    have g4 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
    clear f1 f2 f3 f4 F hy
    constructor
    · intro e he
      subst he
      clear g3 g4
      omega
    · intro e he
      subst he
      apply common_pair4 hab hbc hcd hrel <;> omega
  rcases Int.emod_two_eq_zero_or_one w with hw | hw
  · exact (key y1 (Or.inl rfl)).1 (w / 2) (by omega)
  · have := (key y1 (Or.inl rfl)).2 (w / 2) (by omega)
    have := (key y2 (Or.inr rfl)).2 (w / 2) (by omega)
    omega
lemma k1t_two_ne {x y : ℤ} (h : x ≠ y) : 2 * x ≠ 2 * y := fun e ↦ h (by omega)
lemma k1t_odd_ne {x y : ℤ} (h : x ≠ y) : 2 * x + 1 ≠ 2 * y + 1 := fun e ↦ h (by omega)
lemma k1t_even_odd (x y : ℤ) : 2 * x ≠ 2 * y + 1 := by omega
lemma k1t_odd_even (x y : ℤ) : 2 * y + 1 ≠ 2 * x := by omega
lemma k1t_par (c t : ℤ) (h : 2 * c = 2 * t + 3) : False := by omega
lemma k1t_F_even {x1 x2 x3 y w c : ℤ} (hw : w = 2 * c)
    (h : w = 2 * x2 + 2 * x3 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x3 + (2 * y + 1) ∨
      w = 2 * x1 + 2 * x2 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x2 + 2 * x3) :
    c = x1 + x2 + x3 := by
  subst hw
  rcases h with h | h | h | h <;> omega
lemma k1t_F_odd {x1 x2 x3 y w c : ℤ} (hw : w = 2 * c + 1)
    (h : w = 2 * x2 + 2 * x3 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x3 + (2 * y + 1) ∨
      w = 2 * x1 + 2 * x2 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x2 + 2 * x3) :
    c = x2 + x3 + y ∨ c = x1 + x3 + y ∨ c = x1 + x2 + y := by
  subst hw
  rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exfalso; omega
lemma k1t_G_even {y1 y2 y3 x w c : ℤ} (hw : w = 2 * c)
    (h : w = 2 * y2 + 1 + (2 * y3 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y3 + 1) + 2 * x ∨
      w = 2 * y1 + 1 + (2 * y2 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y2 + 1) + (2 * y3 + 1)) :
    c = y2 + y3 + 1 + x ∨ c = y1 + y3 + 1 + x ∨ c = y1 + y2 + 1 + x := by
  subst hw
  rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exfalso; omega
lemma k1t_G_odd {y1 y2 y3 x w c : ℤ} (hw : w = 2 * c + 1)
    (h : w = 2 * y2 + 1 + (2 * y3 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y3 + 1) + 2 * x ∨
      w = 2 * y1 + 1 + (2 * y2 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y2 + 1) + (2 * y3 + 1)) :
    c = y1 + y2 + y3 + 1 := by
  subst hw
  rcases h with h | h | h | h <;> omega
lemma k1t_close {x1 x2 x3 p1 p2 p3 c : ℤ} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : c = p1 + x1 ∨ c = p2 + x1 ∨ c = p3 + x1)
    (e2 : c = p1 + x2 ∨ c = p2 + x2 ∨ c = p3 + x2)
    (e3 : c = p1 + x3 ∨ c = p2 + x3 ∨ c = p3 + x3)
    (hperm : c + c + c ≠ p1 + p2 + p3 + (x1 + x2 + x3)) : False := by
  rcases e1 with h1 | h1 | h1 <;> rcases e2 with h2 | h2 | h2
  · exact h12 (by linear_combination h2 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact h13 (by linear_combination h3 - h1)
    · exact h23 (by linear_combination h3 - h2)
    · exact hperm (by linear_combination h1 + h2 + h3)
  · rcases e3 with h3 | h3 | h3
    · exact h13 (by linear_combination h3 - h1)
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h23 (by linear_combination h3 - h2)
  · rcases e3 with h3 | h3 | h3
    · exact h23 (by linear_combination h3 - h2)
    · exact h13 (by linear_combination h3 - h1)
    · exact hperm (by linear_combination h1 + h2 + h3)
  · exact h12 (by linear_combination h2 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h13 (by linear_combination h3 - h1)
    · exact h23 (by linear_combination h3 - h2)
  · rcases e3 with h3 | h3 | h3
    · exact h23 (by linear_combination h3 - h2)
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h13 (by linear_combination h3 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h23 (by linear_combination h3 - h2)
    · exact h13 (by linear_combination h3 - h1)
  · exact h12 (by linear_combination h2 - h1)
lemma K1_three {a1 a2 a3 b1 b2 b3 w : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3)
    (F1 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b1 + 1} 3 w)
    (G1 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a1} 3 w)
    (G2 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a2} 3 w)
    (G3 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a3} 3 w)
    (F2 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b2 + 1} 3 w)
    (F3 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b3 + 1} 3 w) : False := by
  have k1 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b1)
    (k1t_two_ne h23) (k1t_even_odd a2 b1) (k1t_even_odd a3 b1) F1
  have k2 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b2)
    (k1t_two_ne h23) (k1t_even_odd a2 b2) (k1t_even_odd a3 b2) F2
  have k3 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b3)
    (k1t_two_ne h23) (k1t_even_odd a2 b3) (k1t_even_odd a3 b3) F3
  have e1 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a1 b1)
    (k1t_odd_ne g23) (k1t_odd_even a1 b2) (k1t_odd_even a1 b3) G1
  have e2 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a2 b1)
    (k1t_odd_ne g23) (k1t_odd_even a2 b2) (k1t_odd_even a2 b3) G2
  have e3 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a3 b1)
    (k1t_odd_ne g23) (k1t_odd_even a3 b2) (k1t_odd_even a3 b3) G3
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' w
  · exact k1t_close h12 h13 h23 (k1t_G_even hc e1) (k1t_G_even hc e2) (k1t_G_even hc e3)
      fun h ↦ k1t_par c (b1 + b2 + b3) (by linear_combination h - k1t_F_even hc k1)
  · exact k1t_close g12 g13 g23 (k1t_F_odd hc k1) (k1t_F_odd hc k2) (k1t_F_odd hc k3)
      fun h ↦ k1t_par c (a1 + a2 + a3 - 2) (by linear_combination h - k1t_G_odd hc e1)
lemma transfer_forms {Y Z : Finset ℤ} {r q σ v : ℤ} {k : ℕ} (hq : q ≠ 0)
    (hYZ : Y = Z.image (aff r q)) (hv : ∀ H ⊆ Y, H.card = k → Aff H → Form H σ v)
    {H0 : Finset ℤ} (hH0 : H0 ⊆ Z) (hH0c : H0.card = k) (hH0a : Aff H0) :
    ∃ w, v = σ * r + q * w ∧ ∀ H ⊆ Z, H.card = k → Aff H → Form H σ w := by
  have himg : ∀ H ⊆ Z, H.card = k → Aff H → ∃ w, v = σ * r + q * w ∧ Form H σ w := by
    intro H hH hc ha
    exact (form_image_aff hq).mp (hv _ (hYZ ▸ image_subset_image hH)
      (by rw [card_image_aff hq]; exact hc) ((aff_image_aff_iff hq).mpr ha))
  obtain ⟨w, hw, -⟩ := himg H0 hH0 hH0c hH0a
  refine ⟨w, hw, fun H hH hc ha => ?_⟩
  obtain ⟨w', hw', hf⟩ := himg H hH hc ha
  have : w' = w := mul_left_cancel₀ hq (by linarith)
  rwa [this] at hf
lemma even_four {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 0) (hc : Z.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ Z = {2 * a, 2 * b, 2 * c, 2 * d} := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := finset_card_four_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp)
  have hc' := hZ c (by simp); have hd := hZ d (by simp)
  refine ⟨a / 2, b / 2, c / 2, d / 2, by omega, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega,
    show 2 * (c / 2) = c by omega, show 2 * (d / 2) = d by omega]
lemma even_three {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 0) (hc : Z.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ Z = {2 * a, 2 * b, 2 * c} := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp); have hc' := hZ c (by simp)
  refine ⟨a / 2, b / 2, c / 2, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega,
    show 2 * (c / 2) = c by omega]
lemma odd_three {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 1) (hc : Z.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ Z = {2 * a + 1, 2 * b + 1, 2 * c + 1} := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp); have hc' := hZ c (by simp)
  refine ⟨a / 2, b / 2, c / 2, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) + 1 = a by omega, show 2 * (b / 2) + 1 = b by omega,
    show 2 * (c / 2) + 1 = c by omega]
lemma odd_two {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 1) (hc : 2 ≤ Z.card) :
    ∃ a b : ℤ, a ≠ b ∧ 2 * a + 1 ∈ Z ∧ 2 * b + 1 ∈ Z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  have h1 := hZ x hx; have h2 := hZ y hy
  refine ⟨x / 2, y / 2, by omega, ?_, ?_⟩
  · rw [show 2 * (x / 2) + 1 = x by omega]; exact hx
  · rw [show 2 * (y / 2) + 1 = y by omega]; exact hy
lemma card_four_of {a b c d : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset ℤ).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
lemma aff_eeeo {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Aff ({2 * a, 2 * b, 2 * c, 2 * y + 1} : Finset ℤ) :=
  aff_three_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma aff_oooe {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Aff ({2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * y} : Finset ℤ) :=
  aff_three_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem K1 {Y : Finset ℤ} (hY : ∀ F ⊆ Y, F.card = 5 → ¬ Aff F) (h6 : 6 ≤ Y.card) {v : ℤ}
    (hv : ∀ H ⊆ Y, H.card = 4 → Aff H → Form H 3 v) : False := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ Y.card)
  have hcard : X₀.card + X₁.card = Y.card := by rw [← card_union_of_disjoint hdisj, hunion]
  have f0 := child_free hq hX₀ hX₁ h0 h1 hX₁ne hY
  have f1 := child_free' hq hX₀ hX₁ h0 h1 hX₀ne hY
  have c0 := card_le_four_of_free f0
  have c1 := card_le_four_of_free f1
  obtain ⟨Z₀, Z₁, e0, o1, rfl, rfl⟩ := normalize_split hq h0 h1
  have hq' : q ≠ 0 := hq.ne'
  rw [card_image_aff hq'] at c0 hle hcard
  rw [card_image_aff hq'] at c1 hle hcard
  have hYZ : Y = (Z₀ ∪ Z₁).image (aff r q) := by rw [image_union, hunion]
  have h3 : 3 ≤ Z₀.card := by omega
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := even_three (fun z hz => e0 z (hK hz)) hKc
  obtain ⟨y, hy⟩ := (card_pos.mp (show 0 < Z₁.card by
    have := card_pos.mpr hX₁ne; rwa [card_image_aff hq'] at this))
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by have := o1 y hy; omega⟩
  have hH0 : ({2 * a, 2 * b, 2 * c, 2 * y' + 1} : Finset ℤ) ⊆ Z₀ ∪ Z₁ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_right _ hy
  obtain ⟨w, -, hw⟩ := transfer_forms hq' hYZ hv hH0
    (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (aff_eeeo (by omega) (by omega) (by omega))
  clear hK hKc hH0 hy
  rcases (show Z₀.card = 4 ∨ (Z₀.card = 3 ∧ Z₁.card = 3) by omega) with h4 | ⟨h3', h3''⟩
  · obtain ⟨α, β, γ, δ, h1', h2', h3', rfl⟩ := even_four e0 h4
    have hna : ¬ Aff ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) := by
      intro ha
      exact f0 _ (subset_refl _) (by rw [card_image_aff hq', h4])
        ((aff_image_aff_iff hq').mpr ha)
    have hrel : α + δ = β + γ := by
      by_contra hne
      exact hna ((aff_four_iff (by omega) (by omega) (by omega)).mpr (by omega))
    obtain ⟨y1, y2, hy12, hy1, hy2⟩ := odd_two o1 (by omega)
    refine K1_four (w := w) h1' h2' h3' hrel hy12 (fun t ht => ?_)
    have hyt : 2 * t + 1 ∈ Z₁ := by rcases ht with rfl | rfl <;> assumption
    have mem : ∀ x ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ), x ∈
        ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) ∪ Z₁ := fun x hx => mem_union_left _ hx
    have sub : ∀ u v' z : ℤ, u ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        v' ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        z ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        ({u, v', z, 2 * t + 1} : Finset ℤ) ⊆ {2 * α, 2 * β, 2 * γ, 2 * δ} ∪ Z₁ := by
      intro u v' z hu hv' hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact mem _ hu
      · exact mem _ hv'
      · exact mem _ hz
      · exact mem_union_right _ hyt
    refine ⟨hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega))⟩
  · obtain ⟨a1, a2, a3, g1, g2, rfl⟩ := even_three e0 h3'
    obtain ⟨b1, b2, b3, k1, k2, rfl⟩ := odd_three o1 h3''
    have sub1 : ∀ z, z ∈ ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} : Finset ℤ) →
        ({2 * a1, 2 * a2, 2 * a3, z} : Finset ℤ) ⊆
          {2 * a1, 2 * a2, 2 * a3} ∪ {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} := by
      intro z hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (by simp)
      · exact mem_union_left _ (by simp)
      · exact mem_union_left _ (by simp)
      · exact mem_union_right _ hz
    have sub2 : ∀ z, z ∈ ({2 * a1, 2 * a2, 2 * a3} : Finset ℤ) →
        ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, z} : Finset ℤ) ⊆
          {2 * a1, 2 * a2, 2 * a3} ∪ {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} := by
      intro z hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (by simp)
      · exact mem_union_right _ (by simp)
      · exact mem_union_right _ (by simp)
      · exact mem_union_left _ hz
    exact K1_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
lemma K1p_four_one {a b c d y w : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c)
    (f1 : Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 w) (f2 : Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 w)
    (f3 : Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 w) (f4 : Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 w) :
    w = 2 * y + 1 + 2 * (a + d) := by
  have g1 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
  have g2 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
  have g3 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
  have g4 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
  clear f1 f2 f3 f4
  rcases Int.emod_two_eq_zero_or_one w with hw | hw
  · exfalso; clear g3 g4; omega
  · obtain ⟨e, rfl⟩ : ∃ e, w = 2 * e + 1 := ⟨w / 2, by omega⟩
    clear hw
    have := common_pair4 (t := e - y) hab hbc hcd hrel (by omega) (by omega) (by omega) (by omega)
    omega
lemma sum_perm3 {u1 u2 u3 p1 p2 p3 : ℤ} (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (k1 : u1 = p1 ∨ u1 = p2 ∨ u1 = p3) (k2 : u2 = p1 ∨ u2 = p2 ∨ u2 = p3)
    (k3 : u3 = p1 ∨ u3 = p2 ∨ u3 = p3) : u1 + u2 + u3 = p1 + p2 + p3 := by
  rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;>
    rcases k3 with k3 | k3 | k3 <;> omega
lemma K1p_three_two {a1 a2 a3 y1 y2 w1 w2 w3 w4 : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3)
    (h23 : a2 ≠ a3) (hy : y1 ≠ y2)
    (hw : ∀ w, w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 →
      Form {2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1} 3 w ∧ Form {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1} 3 w)
    (d12 : w1 ≠ w2) (d13 : w1 ≠ w3) (d14 : w1 ≠ w4) (d23 : w2 ≠ w3) (d24 : w2 ≠ w4)
    (d34 : w3 ≠ w4) : False := by
  have key : ∀ w, w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 →
      w = 2 * (a1 + a2 + a3) ∨ ∃ x, w = 2 * x + 1 ∧
        (x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2) := by
    intro w hw'
    obtain ⟨f1, f2⟩ := hw w hw'
    clear hw hw' d12 d13 d14 d23 d24 d34
    have e12 : 2 * a1 ≠ 2 * a2 := by omega
    have e13 : 2 * a1 ≠ 2 * a3 := by omega
    have e23 : 2 * a2 ≠ 2 * a3 := by omega
    have o1 : ∀ a y : ℤ, 2 * a ≠ 2 * y + 1 := fun a y => by omega
    have g1 := form4_three e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f1
    have g2 := form4_three e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f2
    clear f1 f2 e12 e13 e23 o1 h12 h13 h23 hy
    rcases Int.emod_two_eq_zero_or_one w with h | h
    · left; clear g2; omega
    · right
      refine ⟨w / 2, by omega, ?_, ?_⟩
      · clear g2; omega
      · clear g1; omega
  have hp12 : a2 + a3 ≠ a1 + a3 := by omega
  have hp13 : a2 + a3 ≠ a1 + a2 := by omega
  have hp23 : a1 + a3 ≠ a1 + a2 := by omega
  have three : ∀ x x' x'' : ℤ, x ≠ x' → x ≠ x'' → x' ≠ x'' →
      ((x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2)) →
      ((x' - y1 = a2 + a3 ∨ x' - y1 = a1 + a3 ∨ x' - y1 = a1 + a2) ∧
        (x' - y2 = a2 + a3 ∨ x' - y2 = a1 + a3 ∨ x' - y2 = a1 + a2)) →
      ((x'' - y1 = a2 + a3 ∨ x'' - y1 = a1 + a3 ∨ x'' - y1 = a1 + a2) ∧
        (x'' - y2 = a2 + a3 ∨ x'' - y2 = a1 + a3 ∨ x'' - y2 = a1 + a2)) → False := by
    intro x x' x'' n1 n2 n3 ⟨u1, v1⟩ ⟨u2, v2⟩ ⟨u3, v3⟩
    have s1 := sum_perm3 (sub_left_injective.ne n1) (sub_left_injective.ne n2)
      (sub_left_injective.ne n3) u1 u2 u3
    have s2 := sum_perm3 (sub_left_injective.ne n1) (sub_left_injective.ne n2)
      (sub_left_injective.ne n3) v1 v2 v3
    exact hy (by linarith)
  have odd_of : ∀ w, (w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4) → w ≠ 2 * (a1 + a2 + a3) →
      ∃ x, w = 2 * x + 1 ∧
        ((x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2)) := by
    intro w hw' hne
    rcases key w hw' with h | ⟨x, hx, h⟩
    · exact absurd h hne
    · exact ⟨x, hx, h⟩
  have dist : ∀ x x' : ℤ, 2 * x + 1 ≠ 2 * x' + 1 → x ≠ x' := fun x x' h e => h (by rw [e])
  have m1 : w1 = w1 ∨ w1 = w2 ∨ w1 = w3 ∨ w1 = w4 := Or.inl rfl
  have m2 : w2 = w1 ∨ w2 = w2 ∨ w2 = w3 ∨ w2 = w4 := Or.inr (Or.inl rfl)
  have m3 : w3 = w1 ∨ w3 = w2 ∨ w3 = w3 ∨ w3 = w4 := Or.inr (Or.inr (Or.inl rfl))
  have m4 : w4 = w1 ∨ w4 = w2 ∨ w4 = w3 ∨ w4 = w4 := Or.inr (Or.inr (Or.inr rfl))
  by_cases e1 : w1 = 2 * (a1 + a2 + a3)
  · obtain ⟨x2, rfl, p2⟩ := odd_of _ m2 (fun h => d12 (by rw [e1, h]))
    obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 (fun h => d13 (by rw [e1, h]))
    obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d14 (by rw [e1, h]))
    exact three _ _ _ (dist _ _ d23) (dist _ _ d24) (dist _ _ d34) p2 p3 p4
  · obtain ⟨x1, rfl, p1⟩ := odd_of _ m1 e1
    by_cases e2 : w2 = 2 * (a1 + a2 + a3)
    · obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 (fun h => d23 (by rw [e2, h]))
      obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d24 (by rw [e2, h]))
      exact three _ _ _ (dist _ _ d13) (dist _ _ d14) (dist _ _ d34) p1 p3 p4
    · obtain ⟨x2, rfl, p2⟩ := odd_of _ m2 e2
      by_cases e3 : w3 = 2 * (a1 + a2 + a3)
      · obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d34 (by rw [e3, h]))
        exact three _ _ _ (dist _ _ d12) (dist _ _ d14) (dist _ _ d24) p1 p2 p4
      · obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 e3
        exact three _ _ _ (dist _ _ d12) (dist _ _ d13) (dist _ _ d23) p1 p2 p3
def TauC (X : Finset ℤ) (p : ℤ) : Prop := ∀ G ⊆ X, G.card = 5 → Aff G → Form G (-3) p
lemma card_le_four_of_free4 {X : Finset ℤ} (h : Free 4 X) : X.card ≤ 4 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_four (by omega : 5 ≤ X.card)
  exact h D hD hDc hDa
lemma form_top {G : Finset ℤ} {v : ℤ} (h : Form G (G.card : ℤ) v) : v = G.sum id := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hT' : T.card ≤ G.card := card_le_card hT
  have hS0 : S.card = 0 := by omega
  have hTG : T = G := eq_of_subset_of_card_le hT (by omega)
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero, hTG] at hv
  exact hv
lemma form_top1 {G : Finset ℤ} {v : ℤ} (h : Form G ((G.card : ℤ) - 1) v) :
    ∃ g ∈ G, v = G.sum id - g := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hS0 : S.card = 0 := by omega
  have hT1 : T.card + 1 = G.card := by omega
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero] at hv
  have hdiff : (G \ T).card = 1 := by rw [card_sdiff_of_subset hT]; omega
  obtain ⟨g, hg⟩ := card_eq_one.mp hdiff
  refine ⟨g, (mem_sdiff.mp (hg ▸ mem_singleton_self g)).1, ?_⟩
  have := sum_sdiff hT (f := id)
  rw [hg, sum_singleton] at this
  simp only [id_eq] at this hv ⊢; linarith
lemma aff_insert_parity {G : Finset ℤ} {a c : ℤ} (hG : ∀ x ∈ G, x % 2 = c % 2)
    (ha : a % 2 ≠ c % 2) (hGa : Aff G) : a ∉ G ∧ Aff (insert a G) := by
  refine aff_insert_of_split (q := 1) (r := c) (by norm_num) (fun x hx => ?_) ?_ hGa
  · have := hG x hx; simp only [Int.ModEq]; omega
  · simp only [Int.ModEq]; omega
lemma card_le_seven' (a b c d e f g : ℤ) : ({a, b, c, d, e, f, g} : Finset ℤ).card ≤ 7 := by
  have : ({a, b, c, d, e, f, g} : Finset ℤ) = [a, b, c, d, e, f, g].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma card_le_three' (a b c : ℤ) : ({a, b, c} : Finset ℤ).card ≤ 3 := by
  have : ({a, b, c} : Finset ℤ) = [a, b, c].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma sum_four {a b c d : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset ℤ).sum id = a + b + c + d := by
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]
  simp only [id_eq]; ring
lemma form4_m2 {a b c d v : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h : Form {a, b, c, d} (-2) v) :
    v = -(a + b) ∨ v = -(a + c) ∨ v = -(a + d) ∨ v = -(b + c) ∨ v = -(b + d) ∨ v = -(c + d) ∨
    v = a - b - c - d ∨ v = b - a - c - d ∨ v = c - a - b - d ∨ v = d - a - b - c := by
  simp [form_insert (show a ∉ ({b, c, d} : Finset ℤ) by simp [hab, hac, had]),
    form_insert (show b ∉ ({c, d} : Finset ℤ) by simp [hbc, hbd]),
    form_insert (show c ∉ ({d} : Finset ℤ) by simp [hcd]), form_singleton, ← eq_sub_iff_add_eq,
    sub_eq_iff_eq_add] at h
  rcases h with (h | h | h) | h | (h | h) | h | h | h | h <;> subst h <;> omega
lemma trans_bound {T D S : Finset ℤ} (hD : D.Nonempty) (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ S) :
    T.card + D.card ≤ S.card + 1 ∨ T.card = 0 := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; rw [hT]; rfl
  left
  have hdm : D.min' hD ∈ D := min'_mem D hD
  have htM : T.max' hT ∈ T := max'_mem T hT
  have hU1 : T.image (· + D.min' hD) ⊆ S := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact h t ht _ hdm
  have hU2 : D.image (T.max' hT + ·) ⊆ S := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact h _ htM d hd
  have hI : T.image (· + D.min' hD) ∩ D.image (T.max' hT + ·) ⊆ {T.max' hT + D.min' hD} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have h1 : t ≤ T.max' hT := le_max' T t ht
    have h2 : D.min' hD ≤ d := min'_le D d hd
    rw [mem_singleton]
    linarith
  have c1 : (T.image (· + D.min' hD)).card = T.card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : (D.image (T.max' hT + ·)).card = D.card :=
    card_image_of_injective _ (add_right_injective _)
  have h3 := card_union_add_card_inter (T.image (· + D.min' hD)) (D.image (T.max' hT + ·))
  have h4 := card_le_card (union_subset hU1 hU2)
  have h5 := card_le_card hI
  rw [card_singleton] at h5
  omega
lemma trans_parity {T D Se So : Finset ℤ}
    (he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Se)
    (ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ So) (hSo : So.card ≤ 7) :
    (Se.card ≤ 3 → 4 ≤ D.card → T.card ≤ 4) ∧ (Se.card ≤ 3 → 3 ≤ D.card → T.card ≤ 6) ∧
    (Se.card ≤ 1 → 2 ≤ D.card → T.card ≤ 6) := by
  have hT : (T.filter (fun t => t % 2 = 0)).card + (T.filter (fun t => ¬ t % 2 = 0)).card =
      T.card := card_filter_add_card_filter_not _
  have hD : (D.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card =
      D.card := card_filter_add_card_filter_not _
  have k1 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤ Se.card + 1 ∨
      (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  have k2 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k3 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k4 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        Se.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  generalize (T.filter (fun t => t % 2 = 0)).card = te at hT k1 k2
  generalize (T.filter (fun t => ¬ t % 2 = 0)).card = tod at hT k3 k4
  rcases (D.filter (fun t => t % 2 = 0)).eq_empty_or_nonempty with z1 | p1 <;>
    rcases (D.filter (fun t => ¬ t % 2 = 0)).eq_empty_or_nonempty with z2 | p2
  · simp only [z1, z2, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a2 := k2 p2
    have a4 := k4 p2
    simp only [z1, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a3 := k3 p1
    simp only [z2, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a2 := k2 p2
    have a3 := k3 p1
    have a4 := k4 p2
    have q1 := card_pos.mpr p1
    have q2 := card_pos.mpr p2
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
lemma esPoint {E : Finset ℤ} {r2 q2 w b : ℤ} (hq2 : 0 < q2) (hq2e : q2 % 2 = 0)
    (hr2 : r2 % 2 = 0) (hb : b % 2 = 1)
    {H1 H2 : Finset ℤ} (hH1 : H1 ⊆ E) (hH2 : H2 ⊆ E) (hH1c : H1.card = 4) (hH2c : H2.card = 4)
    (hH1a : Aff H1) (hH2a : Aff H2) (hne : H1.sum id ≠ H2.sum id)
    (hcond : ∀ H ⊆ E, H.card = 4 → Aff H →
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') :
    q2 ∣ (w + b + 2 * r2) ∧ ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H ⊆ E, H.card = 4 → Aff H → Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s := by
  have hq0 : q2 ≠ 0 := hq2.ne'
  by_cases hP : q2 ∣ (w + b + 2 * r2)
  · refine ⟨hP, ?_⟩
    obtain ⟨z, hz⟩ := hP
    have hzq : (w + b + 2 * r2) / q2 = z := by rw [hz]; exact Int.mul_ediv_cancel_left z hq0
    rw [hzq]
    have R2 : ∀ H ⊆ E, H.card = 4 → Aff H →
        (∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') → Form H (-2) z := by
      rintro H - - - ⟨z', hz', hf⟩
      have : z' = z := mul_left_cancel₀ hq0 (by linarith)
      rwa [this] at hf
    by_cases hQ : q2 ∣ (w - b + 4 * r2)
    · obtain ⟨y, hy⟩ := hQ
      refine ⟨-y, ?_, fun H hH hHc hHa => ?_⟩
      · have h1 : q2 * (z - y) = 2 * b - 2 * r2 := by linarith
        by_contra hpar
        obtain ⟨k, hk⟩ : ∃ k, z - y = 2 * k := ⟨(z - y) / 2, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, q2 = 2 * m := ⟨q2 / 2, by omega⟩
        rw [hk, hm] at h1
        have h2 : b - r2 = 2 * (m * k) := by linarith
        have h3 : (b - r2) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 (m * k)
        omega
      · rcases hcond H hH hHc hHa with h | h
        · right
          apply mul_left_cancel₀ hq0
          linarith
        · left; exact R2 H hH hHc hHa h
    · refine ⟨z + 1, by omega, fun H hH hHc hHa => ?_⟩
      rcases hcond H hH hHc hHa with h | h
      · exact absurd ⟨-(H.sum id), by linarith⟩ hQ
      · left; exact R2 H hH hHc hHa h
  · exfalso
    have R1 : ∀ H ⊆ E, H.card = 4 → Aff H → w - b = -(4 * r2 + q2 * H.sum id) := by
      intro H hH hHc hHa
      rcases hcond H hH hHc hHa with h | ⟨z', hz', -⟩
      · exact h
      · exact absurd ⟨z', by linarith⟩ hP
    have e1 := R1 H1 hH1 hH1c hH1a
    have e2 := R1 H2 hH2 hH2c hH2a
    exact hne (mul_left_cancel₀ hq0 (by linarith))
lemma zm_two_ne {x y : ℤ} (h : x ≠ y) : 2 * x ≠ 2 * y := fun e ↦ h (by omega)
lemma zm_two_lt {x y : ℤ} (h : x < y) : 2 * x < 2 * y := by omega
lemma zm_even_odd (x y : ℤ) : 2 * x ≠ 2 * y + 1 := by omega
lemma zm_ne_last {p q r u v : ℤ} (h : u ≠ v) : p + q + r + (2 * u + 1) ≠ p + q + r + (2 * v + 1) :=
  fun e ↦ h (by omega)
lemma zm_tri {C D : Finset ℤ} {u v t y : ℤ} (hu : 2 * u ∈ C) (hv : 2 * v ∈ C) (ht : 2 * t ∈ C)
    (hy : 2 * y + 1 ∈ D) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ) ⊆ C ∪ D ∧
      ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).card = 4 ∧
      Aff ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ) :=
  ⟨insert_subset (mem_union_left _ hu) (insert_subset (mem_union_left _ hv)
      (insert_subset (mem_union_left _ ht) (singleton_subset_iff.2 (mem_union_right _ hy)))),
    card_four_of (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt)
      (zm_even_odd v y) (zm_even_odd t y),
    aff_eeeo huv hut hvt⟩
lemma zm_sum {u v t y : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).sum id = 2 * u + 2 * v + 2 * t + (2 * y + 1) :=
  sum_four (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt) (zm_even_odd v y)
    (zm_even_odd t y)
lemma zm_val {u v t y z s : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hzs : (z + s) % 2 = 1)
    (h : Form {2 * u, 2 * v, 2 * t, 2 * y + 1} (-2) z ∨
      ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).sum id = s) :
    (z % 2 = 0 → (z = -(2 * u + 2 * v) ∨ z = -(2 * u + 2 * t) ∨ z = -(2 * v + 2 * t)) ∨
        2 * u + 2 * v + 2 * t + (2 * y + 1) = s) ∧
    (z % 2 = 1 → z ∈ ({-(2 * u + (2 * y + 1)), -(2 * v + (2 * y + 1)), -(2 * t + (2 * y + 1)),
      2 * u - 2 * v - 2 * t - (2 * y + 1), 2 * v - 2 * u - 2 * t - (2 * y + 1),
      2 * t - 2 * u - 2 * v - (2 * y + 1), (2 * y + 1) - 2 * u - 2 * v - 2 * t} : Finset ℤ)) := by
  rcases h with h | h
  · have k := form4_m2 (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt)
      (zm_even_odd v y) (zm_even_odd t y) h
    clear h hzs huv hut hvt
    simp only [mem_insert, mem_singleton]
    rcases k with k | k | k | k | k | k | k | k | k | k
    · exact ⟨fun _ ↦ Or.inl (Or.inl k), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr (Or.inl k)), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inl k⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr (Or.inr k)), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inl k)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inr (Or.inl k))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl k)))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k)))))⟩
  · rw [zm_sum huv hut hvt] at h
    clear huv hut hvt
    exact ⟨fun _ ↦ Or.inr h, fun hz ↦ absurd hz (by omega)⟩
lemma zm_four_even {a b c d y z s : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c)
    (T1 : (z = -(2 * b + 2 * c) ∨ z = -(2 * b + 2 * d) ∨ z = -(2 * c + 2 * d)) ∨
      2 * b + 2 * c + 2 * d + (2 * y + 1) = s)
    (T2 : (z = -(2 * a + 2 * c) ∨ z = -(2 * a + 2 * d) ∨ z = -(2 * c + 2 * d)) ∨
      2 * a + 2 * c + 2 * d + (2 * y + 1) = s)
    (T3 : (z = -(2 * a + 2 * b) ∨ z = -(2 * a + 2 * d) ∨ z = -(2 * b + 2 * d)) ∨
      2 * a + 2 * b + 2 * d + (2 * y + 1) = s)
    (T4 : (z = -(2 * a + 2 * b) ∨ z = -(2 * a + 2 * c) ∨ z = -(2 * b + 2 * c)) ∨
      2 * a + 2 * b + 2 * c + (2 * y + 1) = s) :
    z = -(2 * a + 2 * d) := by
  rcases T1 with (h1 | h1 | h1) | h1
  · linarith
  · rcases T2 with (h2 | h2 | h2) | h2
    · linarith
    · exact h2
    · linarith
    · rcases T4 with (h4 | h4 | h4) | h4 <;> linarith
  · rcases T3 with (h3 | h3 | h3) | h3
    · linarith
    · exact h3
    · linarith
    · rcases T4 with (h4 | h4 | h4) | h4 <;> linarith
  · rcases T2 with (h2 | h2 | h2) | h2
    · rcases T3 with (h3 | h3 | h3) | h3
      · linarith
      · exact h3
      · linarith
      · linarith
    · exact h2
    · rcases T3 with (h3 | h3 | h3) | h3
      · linarith
      · exact h3
      · linarith
      · linarith
    · linarith
lemma zmem {C D : Finset ℤ} (eC : ∀ z ∈ C, z % 2 = 0) (oD : ∀ z ∈ D, z % 2 = 1)
    (fC : Free 4 C) (hle : D.card ≤ C.card) (h5 : 5 ≤ C.card + D.card) (cC : C.card ≤ 4) :
    ∃ Se So : Finset ℤ, (4 ≤ C.card → Se.card ≤ 1) ∧ Se.card ≤ 3 ∧ So.card ≤ 7 ∧
      ∀ z s : ℤ, (z + s) % 2 = 1 →
        (∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H (-2) z ∨ H.sum id = s) →
        (z % 2 = 0 → z ∈ Se) ∧ (z % 2 = 1 → z ∈ So) := by
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hab.trans hbd
    have hrel : a + d = b + c := by
      by_contra hne
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
        (zm_two_lt hcd)).mpr fun e ↦ hne (by linarith only [e]))
    obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨y, rfl⟩ : ∃ y, y0 = 2 * y + 1 := ⟨y0 / 2, by have := oD y0 hy0; omega⟩
    have ma : 2 * a ∈ C := by rw [hC]; exact mem_insert_self _ _
    have mb : 2 * b ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have mc : 2 * c ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have md : 2 * d ∈ C := by
      rw [hC]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    refine ⟨{-(2 * a + 2 * d)}, {-(2 * a + (2 * y + 1)), -(2 * b + (2 * y + 1)),
      -(2 * c + (2 * y + 1)), 2 * a - 2 * b - 2 * c - (2 * y + 1), 2 * b - 2 * a - 2 * c - (2 * y + 1),
      2 * c - 2 * a - 2 * b - (2 * y + 1), (2 * y + 1) - 2 * a - 2 * b - 2 * c},
      fun _ ↦ (card_singleton _).le, (card_singleton _).trans_le (by norm_num),
      card_le_seven' _ _ _ _ _ _ _, ?_⟩
    intro z s hzs hH
    have P1 := zm_tri mb mc md hy0 hbc.ne hbd.ne hcd.ne
    have P2 := zm_tri ma mc md hy0 hac.ne had.ne hcd.ne
    have P3 := zm_tri ma mb md hy0 hab.ne had.ne hbd.ne
    have P4 := zm_tri ma mb mc hy0 hab.ne hac.ne hbc.ne
    have V1 := zm_val hbc.ne hbd.ne hcd.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
    have V2 := zm_val hac.ne had.ne hcd.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
    have V3 := zm_val hab.ne had.ne hbd.ne hzs (hH _ P3.1 P3.2.1 P3.2.2)
    have V4 := zm_val hab.ne hac.ne hbc.ne hzs (hH _ P4.1 P4.2.1 P4.2.2)
    exact ⟨fun hz ↦ mem_singleton.2
      (zm_four_even hab hbc hcd hrel (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)), V4.2⟩
  · obtain ⟨a1, a2, a3, h12, h23, hC⟩ := even_three eC h3
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have h13 := h12.trans h23
    have m1 : 2 * a1 ∈ C := by rw [hC]; exact mem_insert_self _ _
    have m2 : 2 * a2 ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have m3 : 2 * a3 ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨{-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)},
      {-(2 * a1 + (2 * y1 + 1)), -(2 * a2 + (2 * y1 + 1)), -(2 * a3 + (2 * y1 + 1)),
        2 * a1 - 2 * a2 - 2 * a3 - (2 * y1 + 1), 2 * a2 - 2 * a1 - 2 * a3 - (2 * y1 + 1),
        2 * a3 - 2 * a1 - 2 * a2 - (2 * y1 + 1), (2 * y1 + 1) - 2 * a1 - 2 * a2 - 2 * a3},
      fun h ↦ absurd h (by rw [h3]; norm_num), card_le_three' _ _ _, card_le_seven' _ _ _ _ _ _ _,
      ?_⟩
    intro z s hzs hH
    have P1 := zm_tri m1 m2 m3 hy1 h12.ne h13.ne h23.ne
    have P2 := zm_tri m1 m2 m3 hy2 h12.ne h13.ne h23.ne
    have V1 := zm_val h12.ne h13.ne h23.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
    have V2 := zm_val h12.ne h13.ne h23.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
    refine ⟨fun hz ↦ ?_, V1.2⟩
    simp only [mem_insert, mem_singleton]
    rcases V1.1 hz with h1 | h1
    · exact h1
    · rcases V2.1 hz with h2 | h2
      · exact h2
      · exact absurd (h1.trans h2.symm) (zm_ne_last hy)
theorem eside {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A) (hA5 : 5 ≤ A.card)
    (oB : ∀ x ∈ B, x % 2 = 1) (hB2 : 2 ≤ B.card) (h9 : 9 ≤ A.card + B.card)
    (hQ : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b)) :
    Q.card ≤ 6 ∧ (4 ≤ B.card → Q.card ≤ 4) := by
  obtain ⟨C, D, r2, q2, hq2, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q2 ≠ 0 := hq2.ne'
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨d0, hd0⟩ := hDne
  have hc0A : aff r2 q2 c0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_left _ hc0)
  have hd0A : aff r2 q2 d0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_right _ hd0)
  obtain ⟨k, hk⟩ : ∃ k, c0 = 2 * k := ⟨c0 / 2, by have := eC c0 hc0; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, d0 = 2 * j + 1 := ⟨d0 / 2, by have := oD d0 hd0; omega⟩
  have e1 := eA _ hc0A
  have e2 := eA _ hd0A
  simp only [aff] at e1 e2
  rw [hk, show q2 * (2 * k) = 2 * (q2 * k) by ring] at e1
  rw [hj, show q2 * (2 * j + 1) = q2 + 2 * (q2 * j) by ring] at e2
  have hr2 : r2 % 2 = 0 := by omega
  have hq2e : q2 % 2 = 0 := by omega
  have hdCD : Disjoint C D := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oD x hx'; omega
  have hCDc : (C ∪ D).card = A.card := by rw [card_union_of_disjoint hdCD]; omega
  obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ :=
    exists_two_aff_four (by omega : 5 ≤ (C ∪ D).card)
  have hcond : ∀ w ∈ Q, ∀ b ∈ B, ∀ H ⊆ C ∪ D, H.card = 4 → Aff H →
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z' := by
    intro w hw b hb H hH hHc hHa
    have hHA : H.image (aff r2 q2) ⊆ A := by rw [hACD]; exact image_subset_image hH
    rcases hQ w hw _ hHA (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa) b hb
      with h | h
    · left
      rw [sum_image_aff hq0, hHc] at h
      push_cast at h
      linarith
    · right
      obtain ⟨z', hz', hf⟩ := (form_image_aff hq0).mp h
      exact ⟨z', by linarith, hf⟩
  have hpt : ∀ w ∈ Q, ∀ b ∈ B, q2 ∣ (w + b + 2 * r2) ∧
      ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s :=
    fun w hw b hb => esPoint hq2 hq2e hr2 (oB b hb) hH1 hH2 hH1c hH2c hH1a hH2a hne
      (fun H hH hHc hHa => hcond w hw b hb H hH hHc hHa)
  obtain ⟨Se, So, hSe4, hSe3, hSo, hz⟩ := zmem eC oD fC hle (by omega) cC
  rcases Q.eq_empty_or_nonempty with hQe | ⟨w0, hw0⟩
  · rw [hQe, card_empty]; exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨b1, hb1⟩ := card_pos.mp (show 0 < B.card by omega)
  have hdvd : ∀ b ∈ B, q2 ∣ (b - b1) := by
    intro b hb
    have := dvd_sub (hpt w0 hw0 b hb).1 (hpt w0 hw0 b1 hb1).1
    rwa [show w0 + b + 2 * r2 - (w0 + b1 + 2 * r2) = b - b1 by ring] at this
  have hdiv : ∀ x : ℤ, q2 ∣ x → q2 * (x / q2) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := Q.image (fun w => (w + b1 + 2 * r2) / q2) with hTdef
  set D' := B.image (fun b => (b - b1) / q2) with hD'def
  have hTc : T.card = Q.card := by
    refine card_image_of_injOn (fun w hw w' hw' he => ?_)
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hpt w' hw' b1 hb1).1
    rw [he] at h1
    linarith
  have hDc : D'.card = B.card := by
    refine card_image_of_injOn (fun b hb b' hb' he => ?_)
    have h1 := hdiv _ (hdvd b hb)
    have h2 := hdiv _ (hdvd b' hb')
    rw [he] at h1
    linarith
  have hsum : ∀ w ∈ Q, ∀ b ∈ B,
      (w + b1 + 2 * r2) / q2 + (b - b1) / q2 = (w + b + 2 * r2) / q2 := by
    intro w hw b hb
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hdvd b hb)
    have h3 := hdiv _ (hpt w hw b hb).1
    apply mul_left_cancel₀ hq0
    rw [mul_add]
    linarith
  have he : ∀ t ∈ T, ∀ d ∈ D', (t + d) % 2 = 0 → t + d ∈ Se := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).1 hpar
  have ho : ∀ t ∈ T, ∀ d ∈ D', (t + d) % 2 = 1 → t + d ∈ So := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).2 hpar
  obtain ⟨k4, k3, k2⟩ := trans_parity he ho hSo
  rw [hTc, hDc] at *
  refine ⟨?_, fun h4 => k4 hSe3 h4⟩
  rcases (show 4 ≤ B.card ∨ B.card = 3 ∨ B.card = 2 by omega) with h | h | h
  · have := k4 hSe3 h; omega
  · exact k3 hSe3 (by omega)
  ·
    exact k2 (hSe4 (by omega)) (by omega)
theorem K1p {Y V : Finset ℤ} (fY : Free 5 Y) (h5 : Y.card = 5)
    (hV : ∀ v ∈ V, ∀ H ⊆ Y, H.card = 4 → Aff H → Form H 3 v) : V.card ≤ 3 := by
  obtain ⟨C, D, r, q, hq, eC, oD, hCne, hDne, hle, hcard, hY, hfree⟩ :=
    normal_form (by omega : 2 ≤ Y.card)
  obtain ⟨fC, -⟩ := hfree 4 fY
  have cC := card_le_four_of_free4 fC
  have hq0 : q ≠ 0 := hq.ne'
  by_contra hV4
  obtain ⟨V4, hV4s, hV4c⟩ := exists_subset_card_eq (show 4 ≤ V.card by omega)
  obtain ⟨v1, v2, v3, v4, h12, h23, h34, hV4⟩ := finset_card_four_sorted hV4c
  have mV : ∀ v, v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 → v ∈ V := by
    intro v hv; apply hV4s; rw [hV4]; simp only [mem_insert, mem_singleton]; exact hv
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hrel : a + d = b + c := by
      by_contra hne
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (by omega) (by omega) (by omega)).mpr
        (by omega))
    obtain ⟨y0, hy0⟩ := hDne
    obtain ⟨y, rfl⟩ : ∃ y, y0 = 2 * y + 1 := ⟨y0 / 2, by have := oD y0 hy0; omega⟩
    have sub : ∀ u v t : ℤ, u ∈ C → v ∈ C → t ∈ C →
        ({u, v, t, 2 * y + 1} : Finset ℤ) ⊆ C ∪ D := by
      intro u v t hu hv ht x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ hu
      · exact mem_union_left _ hv
      · exact mem_union_left _ ht
      · exact mem_union_right _ hy0
    have mC : ∀ x, x = 2 * a ∨ x = 2 * b ∨ x = 2 * c ∨ x = 2 * d → x ∈ C := by
      intro x hx; rw [hC]; simp only [mem_insert, mem_singleton]; exact hx
    have key : ∀ v ∈ V, ∃ w, v = 3 * r + q * w ∧ w = 2 * y + 1 + 2 * (a + d) := by
      intro v hv
      obtain ⟨w, hw, hall⟩ := transfer_forms hq0 hY (hV v hv) (H0 := {2 * a, 2 * b, 2 * c, 2 * y + 1})
        (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))
      refine ⟨w, hw, K1p_four_one hab hbc hcd hrel ?_ ?_ ?_ ?_⟩
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
    obtain ⟨w1, e1, f1⟩ := key v1 (mV _ (by tauto))
    obtain ⟨w2, e2, f2⟩ := key v2 (mV _ (by tauto))
    rw [f1] at e1
    rw [f2] at e2
    linarith
  · obtain ⟨a1, a2, a3, h12', h23', hC⟩ := even_three eC h3
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have sub : ∀ yy, 2 * yy + 1 ∈ D →
        ({2 * a1, 2 * a2, 2 * a3, 2 * yy + 1} : Finset ℤ) ⊆ C ∪ D := by
      intro yy hyy x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_right _ hyy
    have key : ∀ v ∈ V, ∃ w, v = 3 * r + q * w ∧ Form {2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1} 3 w ∧
        Form {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1} 3 w := by
      intro v hv
      obtain ⟨w, hw, hall⟩ := transfer_forms hq0 hY (hV v hv) (sub y1 hy1)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))
      exact ⟨w, hw, hall _ (sub y1 hy1)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega)), hall _ (sub y2 hy2)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))⟩
    obtain ⟨w1, e1, f1, g1⟩ := key v1 (mV _ (by tauto))
    obtain ⟨w2, e2, f2, g2⟩ := key v2 (mV _ (by tauto))
    obtain ⟨w3, e3, f3, g3⟩ := key v3 (mV _ (by tauto))
    obtain ⟨w4, e4, f4, g4⟩ := key v4 (mV _ (by tauto))
    have dne : ∀ {x x' y y' : ℤ}, x < x' → x = 3 * r + q * y → x' = 3 * r + q * y' → y ≠ y' :=
      fun hlt hx hx' hyy => by rw [hyy] at hx; linarith
    refine K1p_three_two (a1 := a1) (a2 := a2) (a3 := a3) (y1 := y1) (y2 := y2)
      (by omega) (by omega) (by omega) hy (fun w hw => ?_)
      (dne h12 e1 e2) (dne (by omega) e1 e3) (dne (by omega) e1 e4) (dne h23 e2 e3)
      (dne (by omega) e2 e4) (dne h34 e3 e4)
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨f1, g1⟩
    · exact ⟨f2, g2⟩
    · exact ⟨f3, g3⟩
    · exact ⟨f4, g4⟩
lemma card_le_four_of_form3 {H V : Finset ℤ} (hH : H.card = 4) (hV : ∀ v ∈ V, Form H 3 v) :
    V.card ≤ 4 := by
  have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hH]; norm_num
  have hsub : V ⊆ H.image (fun h => H.sum id - h) := by
    intro v hv
    obtain ⟨g, hg, he⟩ := form_top1 (G := H) (by rw [h3]; exact hV v hv)
    exact mem_image.mpr ⟨g, hg, he.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans hH.le)
theorem tauZ {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (fB : Free 5 B) (hle : B.card ≤ A.card) (hBne : B.Nonempty)
    (h9 : 9 ≤ A.card + B.card)
    (hQ : ∀ w ∈ Q, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Form G (-3) w) :
    Q.card + A.card + B.card ≤ 16 ∧
      (11 ≤ A.card + B.card → Q.card + A.card + B.card ≤ 15) := by
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.mp (by omega)
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  have hQc : (Q.filter (fun w => w % 2 = 0)).card + (Q.filter (fun w => ¬ w % 2 = 0)).card =
      Q.card := card_filter_add_card_filter_not _
  have treeA : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form H (-3) w ∨ Form H (-4) (w - b) ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    have hf := hQ w hw (insert b H)
      (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have treeB : ∀ w ∈ Q, ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      Form H (-3) w ∨ Form H (-4) (w - a) ∨ Form H (-2) (w + a) := by
    intro w hw H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    have hf := hQ w hw (insert a H)
      (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
      (by rw [card_insert_of_notMem haH, hHc]) hGa
    rcases (form_insert haH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hQ0 : ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwe⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b0 hb0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
  have hQ1B : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ B, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeB w hwQ H hH hHc hHa a0 ha0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
  have hQ1A : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b hb with h | h | h
    · have := form_parity (hparA H hH) h; omega
    · left
      have h' := form_neg h
      have h4 : -(-4 : ℤ) = (H.card : ℤ) := by rw [hHc]; norm_num
      rw [h4] at h'
      have := form_top h'
      linarith
    · exact Or.inr h
  have bQ0 : (Q.filter (fun w => w % 2 = 0)).card ≤ 3 ∧
      (6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
    have z6 : 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0 := by
      intro h6
      by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fA h6 (v := -w) (fun H hH hHc hHa => hQ0 w hw H hH hHc hHa)
    refine ⟨?_, z6⟩
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with h | h
    · have := K1p fA h (V := (Q.filter (fun w => w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ0 w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · rw [z6 h]; omega
  have bQ1 : (6 ≤ B.card → (Q.filter (fun w => ¬ w % 2 = 0)).card = 0) ∧
      (B.card = 5 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 3) ∧
      (B.card ≤ 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 6 ∧
        (B.card = 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 4)) := by
    refine ⟨fun h6 => ?_, fun h5 => ?_, fun h4 => ?_⟩
    · by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fB h6 (v := -w) (fun H hH hHc hHa => hQ1B w hw H hH hHc hHa)
    · have := K1p fB h5 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ1B w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · have hes := eside eA fA (by omega) oB (by omega) h9 hQ1A
      by_cases hBa : B.card = 4 ∧ Aff B
      · have := card_le_four_of_form3 hBa.1 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact hQ1B w hw B (subset_refl _) hBa.1 hBa.2)
        rw [card_image_of_injective _ neg_injective] at this
        exact ⟨hes.1, fun _ => this⟩
      · exact ⟨hes.1, fun h => hes.2 (by omega)⟩
  obtain ⟨b0a, b0b⟩ := bQ0
  obtain ⟨b1a, b1b, b1c⟩ := bQ1
  rcases (show 6 ≤ B.card ∨ B.card = 5 ∨ B.card = 4 ∨ B.card ≤ 3 by omega) with h | h | h | h
  · have := b1a h; have := b0b (by omega); exact ⟨by omega, fun _ => by omega⟩
  · have := b1b h
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with ha | ha
    · exact ⟨by omega, fun _ => by omega⟩
    · have := b0b ha; exact ⟨by omega, fun _ => by omega⟩
  · have := (b1c (by omega)).2 h
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with ha | ha
    · exact ⟨by omega, fun _ => by omega⟩
    · have := b0b ha; exact ⟨by omega, fun _ => by omega⟩
  · have := (b1c (by omega)).1
    have := b0b (by omega)
    exact ⟨by omega, fun _ => by omega⟩
theorem CL_tau {X P : Finset ℤ} (hX : Free 6 X) (h9 : 9 ≤ X.card) (hP : ∀ p ∈ P, TauC X p) :
    P.card + X.card ≤ 16 ∧ (11 ≤ X.card → P.card + X.card ≤ 15) := by
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) (c := 0)
    (fun x hx => by have := eA x (hH0 hx); omega) (by have := oB b0 hb0; omega) hH0a
  have hG0 : insert b0 H0 ⊆ A ∪ B :=
    insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
  have key : ∀ p ∈ P, p = -3 * r + s * ((p + 3 * r) / s) ∧
      ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Form G (-3) ((p + 3 * r) / s) := by
    intro p hp
    obtain ⟨w, hw, hall⟩ := transfer_forms hs0 hXAB (hP p hp) hG0
      (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
    have hw' : (p + 3 * r) / s = w := by
      rw [show p + 3 * r = s * w by linarith]
      exact Int.mul_ediv_cancel_left w hs0
    rw [hw']
    exact ⟨by linarith, hall⟩
  have hQc : (P.image (fun p => (p + 3 * r) / s)).card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := (key p hp).1
    have h2 := (key p' hp').1
    rw [he] at h1
    linarith
  have := tauZ eA oB fA fB hle ⟨b0, hb0⟩ (by omega) (Q := P.image (fun p => (p + 3 * r) / s))
    (fun w hw G hG hGc hGa => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      exact (key p hp).2 G hG hGc hGa)
  rw [hQc] at this
  constructor
  · omega
  · intro h; have := this.2 (by omega); omega
lemma K1x_four {a b c d y1 y2 t σ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2)
    (F : ∀ y, y = y1 ∨ y = y2 →
      (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ 2 * b + 2 * c + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ 2 * a + 2 * c + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t ∨ 2 * a + 2 * b + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t ∨ 2 * a + 2 * b + 2 * c + (2 * y + 1) = σ)) :
    False := by
  have key : ∀ y, y = y1 ∨ y = y2 → t % 2 = 1 ∧ t - (2 * y + 1) = 2 * a + 2 * d := by
    intro y hyy
    obtain ⟨f1, f2, f3, f4⟩ := F y hyy
    have V : ∀ u v w : ℤ, u < v → v < w →
        (Form {2 * u, 2 * v, 2 * w, 2 * y + 1} 3 t ∨ 2 * u + 2 * v + 2 * w + (2 * y + 1) = σ) →
        t = 2 * u + 2 * v + 2 * w ∨ t = 2 * v + 2 * w + (2 * y + 1) ∨
          t = 2 * u + 2 * w + (2 * y + 1) ∨ t = 2 * u + 2 * v + (2 * y + 1) ∨
          2 * u + 2 * v + 2 * w + (2 * y + 1) = σ := by
      intro u v w huv hvw h
      rcases h with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have g1 := V b c d hbc hcd f1
    have g2 := V a c d (by omega) hcd f2
    have g3 := V a b d hab (by omega) f3
    have g4 := V a b c hab hbc f4
    clear f1 f2 f3 f4 V F hy
    rcases Int.emod_two_eq_zero_or_one t with ht | ht
    · exfalso
      rcases g1 with g1 | g1 | g1 | g1 | g1 <;> rcases g2 with g2 | g2 | g2 | g2 | g2 <;> omega
    · refine ⟨ht, ?_⟩
      rcases g1 with g1 | g1 | g1 | g1 | g1 <;> rcases g2 with g2 | g2 | g2 | g2 | g2 <;> omega
  have k1 := key y1 (Or.inl rfl)
  have k2 := key y2 (Or.inr rfl)
  omega
lemma K1x_three {a1 a2 a3 b1 b2 b3 t σ : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3)
    (F : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 →
      Form {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} 3 t ∨ 2 * a1 + 2 * a2 + 2 * a3 + (2 * b + 1) = σ)
    (G : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 →
      Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} 3 t ∨
        (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a = σ) :
    t = 2 * a1 + 2 * a2 + 2 * a3 ∨ t = (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) := by
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · left
    have e : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → 2 * a1 + 2 * a2 + 2 * a3 + (2 * b + 1) ≠ σ →
        t = 2 * a1 + 2 * a2 + 2 * a3 := by
      intro b hb hs
      rcases F b hb with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact absurd h hs
    by_cases hs : 2 * a1 + 2 * a2 + 2 * a3 + (2 * b1 + 1) = σ
    · exact e b2 (by tauto) (by omega)
    · exact e b1 (by tauto) hs
  · right
    have e : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 →
        (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a ≠ σ →
        t = (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) := by
      intro a ha hs
      rcases G a ha with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact absurd h hs
    by_cases hs : (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a1 = σ
    · exact e a2 (by tauto) (by omega)
    · exact e a1 (by tauto) hs
lemma kx_odd_ne {x y : ℤ} (h : x ≠ y) : 2 * x + 1 ≠ 2 * y + 1 := fun e ↦ h (by omega)
lemma kx_odd_even (x y : ℤ) : 2 * y + 1 ≠ 2 * x := by omega
lemma kx_tri_odd {C D : Finset ℤ} {u v t x : ℤ} (hu : 2 * u + 1 ∈ D) (hv : 2 * v + 1 ∈ D)
    (ht : 2 * t + 1 ∈ D) (hx : 2 * x ∈ C) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ) ⊆ C ∪ D ∧
      ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ).card = 4 ∧
      Aff ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ) :=
  ⟨insert_subset (mem_union_right _ hu) (insert_subset (mem_union_right _ hv)
      (insert_subset (mem_union_right _ ht) (singleton_subset_iff.2 (mem_union_left _ hx)))),
    card_four_of (kx_odd_ne huv) (kx_odd_ne hut) (kx_odd_even x u) (kx_odd_ne hvt)
      (kx_odd_even x v) (kx_odd_even x t),
    aff_oooe huv hut hvt⟩
lemma kx_sum_odd {u v t x : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ).sum id =
      (2 * u + 1) + (2 * v + 1) + (2 * t + 1) + 2 * x :=
  sum_four (kx_odd_ne huv) (kx_odd_ne hut) (kx_odd_even x u) (kx_odd_ne hvt) (kx_odd_even x v)
    (kx_odd_even x t)
theorem K1x {A Q : Finset ℤ} (fA : Free 5 A) (h6 : 6 ≤ A.card)
    (hQ : ∀ w ∈ Q, ∃ s, ∀ H ⊆ A, H.card = 4 → Aff H → Form H 3 w ∨ H.sum id = s) :
    Q.card ≤ 2 ∧ (A.card = 7 → Q.card = 0) := by
  obtain ⟨C, D, r, q, hq, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q ≠ 0 := hq.ne'
  have hdCD : Disjoint C D := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oD x hx'; omega
  have hCDc : (C ∪ D).card = A.card := by rw [card_union_of_disjoint hdCD]; omega
  obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ :=
    exists_two_aff_four (by omega : 5 ≤ (C ∪ D).card)
  have hnorm : ∀ w ∈ Q, ∃ t σ : ℤ, w = 3 * r + q * t ∧
      ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H 3 t ∨ H.sum id = σ := by
    intro w hw
    obtain ⟨s, hs⟩ := hQ w hw
    have img : ∀ H ⊆ C ∪ D, H.card = 4 → Aff H →
        (∃ t', w = 3 * r + q * t' ∧ Form H 3 t') ∨ 4 * r + q * H.sum id = s := by
      intro H hH hHc hHa
      have hHA : H.image (aff r q) ⊆ A := by rw [hACD]; exact image_subset_image hH
      rcases hs _ hHA (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa) with
        h | h
      · left
        obtain ⟨t', ht', hf⟩ := (form_image_aff hq0).mp h
        exact ⟨t', by linarith, hf⟩
      · right
        rw [sum_image_aff hq0, hHc] at h
        push_cast at h
        linarith
    obtain ⟨t, ht⟩ : ∃ t, w = 3 * r + q * t := by
      rcases img H1 hH1 hH1c hH1a with ⟨t', ht', -⟩ | h1
      · exact ⟨t', ht'⟩
      rcases img H2 hH2 hH2c hH2a with ⟨t', ht', -⟩ | h2
      · exact ⟨t', ht'⟩
      exact absurd (mul_left_cancel₀ hq0 (by linarith)) hne
    by_cases hd : q ∣ (s - 4 * r)
    · obtain ⟨σ, hσ⟩ := hd
      refine ⟨t, σ, ht, fun H hH hHc hHa => ?_⟩
      rcases img H hH hHc hHa with ⟨t', ht', hf⟩ | h
      · left
        have : t' = t := mul_left_cancel₀ hq0 (by linarith)
        rwa [this] at hf
      · right
        exact mul_left_cancel₀ hq0 (by linarith)
    · refine ⟨t, 0, ht, fun H hH hHc hHa => ?_⟩
      rcases img H hH hHc hHa with ⟨t', ht', hf⟩ | h
      · left
        have : t' = t := mul_left_cancel₀ hq0 (by linarith)
        rwa [this] at hf
      · exact absurd ⟨H.sum id, by linarith⟩ hd
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  ·
    obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hab.trans hbd
    have hrel : a + d = b + c := by
      by_contra hne'
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
        (zm_two_lt hcd)).mpr fun e ↦ hne' (by linarith only [e]))
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have ma : 2 * a ∈ C := hC ▸ mem_insert_self _ _
    have mb : 2 * b ∈ C := hC ▸ mem_insert_of_mem (mem_insert_self _ _)
    have mc : 2 * c ∈ C := hC ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have md : 2 * d ∈ C :=
      hC ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have empty : Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨t, σ, -, hall⟩ := hnorm w hw
      refine K1x_four (t := t) (σ := σ) hab hbc hcd hrel hy (fun y hyy => ?_)
      have hyD : 2 * y + 1 ∈ D := by rcases hyy with rfl | rfl <;> assumption
      obtain ⟨s1, c1, a1⟩ := zm_tri mb mc md hyD hbc.ne hbd.ne hcd.ne
      obtain ⟨s2, c2, a2⟩ := zm_tri ma mc md hyD hac.ne had.ne hcd.ne
      obtain ⟨s3, c3, a3⟩ := zm_tri ma mb md hyD hab.ne had.ne hbd.ne
      obtain ⟨s4, c4, a4⟩ := zm_tri ma mb mc hyD hab.ne hac.ne hbc.ne
      rw [← zm_sum hbc.ne hbd.ne hcd.ne, ← zm_sum hac.ne had.ne hcd.ne,
        ← zm_sum hab.ne had.ne hbd.ne, ← zm_sum hab.ne hac.ne hbc.ne]
      exact ⟨hall _ s1 c1 a1, hall _ s2 c2 a2, hall _ s3 c3 a3, hall _ s4 c4 a4⟩
    rw [empty, card_empty]
    exact ⟨by omega, fun _ => rfl⟩
  ·
    have hD3 : D.card = 3 := by omega
    obtain ⟨a1, a2, a3, h12, h23, hC⟩ := even_three eC h3
    obtain ⟨b1, b2, b3, g12, g23, hD⟩ := odd_three oD hD3
    have h13 := h12.trans h23
    have g13 := g12.trans g23
    have mC : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 → 2 * a ∈ C := by
      rintro a (rfl | rfl | rfl) <;> rw [hC]
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have mD : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → 2 * b + 1 ∈ D := by
      rintro b (rfl | rfl | rfl) <;> rw [hD]
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hsub : Q ⊆ {3 * r + q * (2 * a1 + 2 * a2 + 2 * a3),
        3 * r + q * ((2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1))} := by
      intro w hw
      obtain ⟨t, σ, ht, hall⟩ := hnorm w hw
      have key := K1x_three (t := t) (σ := σ) h12.ne h13.ne h23.ne g12.ne g13.ne g23.ne
        (fun b hb ↦ by
          obtain ⟨s, c, f⟩ := zm_tri (mC _ (.inl rfl)) (mC _ (.inr (.inl rfl)))
            (mC _ (.inr (.inr rfl))) (mD b hb) h12.ne h13.ne h23.ne
          rw [← zm_sum h12.ne h13.ne h23.ne]
          exact hall _ s c f)
        (fun a ha ↦ by
          obtain ⟨s, c, f⟩ := kx_tri_odd (mD _ (.inl rfl)) (mD _ (.inr (.inl rfl)))
            (mD _ (.inr (.inr rfl))) (mC a ha) g12.ne g13.ne g23.ne
          rw [← kx_sum_odd g12.ne g13.ne g23.ne]
          exact hall _ s c f)
      simp only [mem_insert, mem_singleton]
      rcases key with h | h
      · left; rw [ht, h]
      · right; rw [ht, h]
    refine ⟨(card_le_card hsub).trans (card_le_two), fun h7 => by omega⟩
lemma card_le_four_of_form3_inj {H C : Finset ℤ} (hH : H.card = 4) {f : ℤ → ℤ}
    (hf : Function.Injective f) (h : ∀ u ∈ C, Form H 3 (f u)) : C.card ≤ 4 := by
  have := card_le_four_of_form3 hH (V := C.image f) (fun v hv => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv; exact h u hu)
  rwa [card_image_of_injective _ hf] at this
lemma trans_exc {T D P S : Finset ℤ} {δ : ℤ} (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P ∨ t - d - δ ∈ S) :
    T.card + D.card ≤ P.card + 1 + 2 * S.card ∨ T.card = 0 ∨ D.card = 0 := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; left; rw [hT]; rfl
  rcases D.eq_empty_or_nonempty with hD | hD
  · right; right; rw [hD]; rfl
  left
  set d0 := D.min' hD with hd0
  set t1 := T.max' hT with ht1
  have hdm : d0 ∈ D := min'_mem D hD
  have htM : t1 ∈ T := max'_mem T hT
  have hX1 : (T.filter (fun t => t - d0 - δ ∈ S)).card ≤ S.card := by
    have hsub : (T.filter (fun t => t - d0 - δ ∈ S)).image (fun t => t - d0 - δ) ⊆ S := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ht).2
    have := card_le_card hsub
    rwa [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
  have hX2 : (D.filter (fun d => t1 - d - δ ∈ S)).card ≤ S.card := by
    have hsub : (D.filter (fun d => t1 - d - δ ∈ S)).image (fun d => t1 - d - δ) ⊆ S := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd).2
    have := card_le_card hsub
    rwa [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
  have hU1 : (T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0) ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', ht2⟩ := mem_filter.mp ht
    exact (h t ht1' d0 hdm).resolve_right ht2
  have hU2 : (D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·) ⊆ P := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    exact (h t1 htM d hd1).resolve_right hd2
  have hI : (T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0) ∩
      (D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·) ⊆ {t1 + d0} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have h1 : t ≤ t1 := le_max' T t (mem_filter.mp ht).1
    have h2 : d0 ≤ d := min'_le D d (mem_filter.mp hd).1
    rw [mem_singleton]
    linarith
  have c1 : ((T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0)).card =
      (T.filter (fun t => ¬ t - d0 - δ ∈ S)).card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : ((D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·)).card =
      (D.filter (fun d => ¬ t1 - d - δ ∈ S)).card :=
    card_image_of_injective _ (add_right_injective _)
  have s1 := card_filter_add_card_filter_not (s := T) (fun t => t - d0 - δ ∈ S)
  have s2 := card_filter_add_card_filter_not (s := D) (fun d => t1 - d - δ ∈ S)
  have h3 := card_union_add_card_inter ((T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0))
    ((D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·))
  have h4 := card_le_card (union_subset hU1 hU2)
  have h5 := card_le_card hI
  rw [card_singleton] at h5
  omega
lemma sum_four_even {H : Finset ℤ} {c : ℤ} (hH : ∀ x ∈ H, x % 2 = c % 2) (hc : H.card = 4) :
    H.sum id % 2 = 0 := by
  have hf : Form H (H.card : ℤ) (H.sum id) :=
    ⟨H, subset_refl _, ∅, empty_subset _, disjoint_empty_right _, by simp, by simp⟩
  have := form_parity hH hf
  rw [hc] at this
  push_cast at this
  omega
lemma noT4x {X : Finset ℤ} (hX : Free 6 X) (h12 : 12 ≤ X.card) {v σ : ℤ}
    (h : ∀ G ⊆ X, G.card = 5 → Aff G → Form G 4 v ∨ G.sum id = σ) : False := by
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  have img : ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      (∃ g ∈ G, v - 4 * r = s * (G.sum id - g)) ∨ 5 * r + s * G.sum id = σ := by
    intro G hG hGc hGa
    have hGX : G.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG
    rcases h _ hGX (by rw [card_image_aff hs0, hGc]) ((aff_image_aff_iff hs0).mpr hGa) with
      hf | hf
    · left
      obtain ⟨t, ht, hft⟩ := (form_image_aff hs0).mp hf
      have h4 : ((G.card : ℤ) - 1) = 4 := by rw [hGc]; norm_num
      obtain ⟨g, hg, hge⟩ := form_top1 (G := G) (by rw [h4]; exact hft)
      exact ⟨g, hg, by rw [← hge]; linarith⟩
    · right
      rw [sum_image_aff hs0, hGc] at hf
      push_cast at hf
      linarith
  have kill : ∀ Y Z : Finset ℤ, Disjoint Y Z → 5 ≤ Y.card → 5 ≤ Z.card →
      (∀ H ⊆ Y, H.card = 4 → Aff H → ∀ z ∈ Z,
        ∃ g ∈ insert z H, v - 4 * r = s * ((insert z H).sum id - g)) → False := by
    intro Y Z hYZ hY5 hZ5 hall
    have key : ∀ H ⊆ Y, H.card = 4 → Aff H → v - 4 * r = s * H.sum id := by
      intro H hH hHc hHa
      by_contra hne
      have hsub : Z ⊆ H.image (fun h => (v - 4 * r) / s - H.sum id + h) := by
        intro z hz
        have hzH : z ∉ H := fun hz' => disjoint_left.mp hYZ (hH hz') hz
        obtain ⟨g, hg, hge⟩ := hall H hH hHc hHa z hz
        rw [sum_insert hzH, id_eq] at hge
        rcases mem_insert.mp hg with rfl | hgH
        · exact absurd (by rw [hge]; ring) hne
        · have hdiv : s ∣ v - 4 * r := ⟨z + H.sum id - g, hge⟩
          have hq := Int.mul_ediv_cancel' hdiv
          have h1 : s * ((v - 4 * r) / s) = s * (z + H.sum id - g) := by rw [hq, hge]
          have h2 := mul_left_cancel₀ hs0 h1
          exact mem_image.mpr ⟨g, hgH, by linarith⟩
      have := (card_le_card hsub).trans card_image_le
      omega
    obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ := exists_two_aff_four hY5
    have k1 := key H1 hH1 hH1c hH1a
    have k2 := key H2 hH2 hH2c hH2a
    exact hne (mul_left_cancel₀ hs0 (by linarith))
  have hdAB : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have := eA x hx; have := oB x hx'; omega
  have treeA : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      insert b H ⊆ A ∪ B ∧ (insert b H).card = 5 ∧ Aff (insert b H) ∧ b ∉ H := by
    intro H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
      by rw [card_insert_of_notMem hbH, hHc], hGa, hbH⟩
  have treeB : ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      insert a H ⊆ A ∪ B ∧ (insert a H).card = 5 ∧ Aff (insert a H) ∧ a ∉ H := by
    intro H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    exact ⟨insert_subset (mem_union_left _ ha) (hH.trans subset_union_right),
      by rw [card_insert_of_notMem haH, hHc], hGa, haH⟩
  by_cases hσ : ∃ H ⊆ A, H.card = 4 ∧ Aff H ∧ ∃ b ∈ B, 5 * r + s * (insert b H).sum id = σ
  ·
    obtain ⟨H0, hH0, hH0c, hH0a, b0, hb0, hs0'⟩ := hσ
    refine kill B A hdAB.symm (by omega) (by omega) (fun H hH hHc hHa a ha => ?_)
    obtain ⟨hs1, hc1, ha1, haH⟩ := treeB H hH hHc hHa a ha
    rcases img _ hs1 hc1 ha1 with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨-, -, -, hbH0⟩ := treeA H0 hH0 hH0c hH0a b0 hb0
      rw [sum_insert haH, id_eq] at h1
      rw [sum_insert hbH0, id_eq] at hs0'
      have e1 := sum_four_even (hparB H hH) hHc
      have e2 := sum_four_even (hparA H0 hH0) hH0c
      have e3 := eA a ha
      have e4 := oB b0 hb0
      have h2 : s * (a + H.sum id) = s * (b0 + H0.sum id) := by linear_combination h1 - hs0'
      have h3 := mul_left_cancel₀ hs0 h2
      omega
  · push_neg at hσ
    refine kill A B hdAB (by omega) (by omega) (fun H hH hHc hHa b hb => ?_)
    obtain ⟨hs1, hc1, ha1, -⟩ := treeA H hH hHc hHa b hb
    rcases img _ hs1 hc1 ha1 with h1 | h1
    · exact h1
    · exact absurd h1 (hσ H hH hHc hHa b hb)
lemma card_le_six' (a b c d e f : ℤ) : ({a, b, c, d, e, f} : Finset ℤ).card ≤ 6 := by
  have : ({a, b, c, d, e, f} : Finset ℤ) = [a, b, c, d, e, f].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma trans_L {T D P Bt Bd : Finset ℤ} {tr dc : ℤ}
    (hov : ∀ t ∈ T, ∀ d ∈ D, t + dc = tr + d → t = tr)
    (hc : ∀ t ∈ T, t ∉ Bt → t + dc ∈ P) (hr : ∀ d ∈ D, d ∉ Bd → tr + d ∈ P) :
    T.card + D.card ≤ P.card + 1 + Bt.card + Bd.card := by
  classical
  have h1 : (T \ Bt).image (· + dc) ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht
    exact hc t ht1 ht2
  have h2 : (D \ Bd).image (tr + ·) ⊆ P := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1, hd2⟩ := mem_sdiff.mp hd
    exact hr d hd1 hd2
  have h3 : (T \ Bt).image (· + dc) ∩ (D \ Bd).image (tr + ·) ⊆ {tr + dc} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have := hov t (mem_sdiff.mp ht).1 d (mem_sdiff.mp hd).1 he.symm
    rw [mem_singleton, this]
  have c1 : ((T \ Bt).image (· + dc)).card = (T \ Bt).card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : ((D \ Bd).image (tr + ·)).card = (D \ Bd).card :=
    card_image_of_injective _ (add_right_injective _)
  have s1 : T.card ≤ (T \ Bt).card + Bt.card := card_le_card_sdiff_add_card
  have s2 : D.card ≤ (D \ Bd).card + Bd.card := card_le_card_sdiff_add_card
  have h4 := card_union_add_card_inter ((T \ Bt).image (· + dc)) ((D \ Bd).image (tr + ·))
  have h5 := card_le_card (union_subset h1 h2)
  have h6 := card_le_card h3
  rw [card_singleton] at h6
  omega
lemma filter_split {S : Finset ℤ} {δ c : ℤ} :
    (S.filter (fun s => c ≤ s + δ)).card + (S.filter (fun s => s + δ ≤ c)).card ≤ S.card + 1 := by
  classical
  have h1 := card_union_add_card_inter (S.filter (fun s => c ≤ s + δ))
    (S.filter (fun s => s + δ ≤ c))
  have h2 : S.filter (fun s => c ≤ s + δ) ∪ S.filter (fun s => s + δ ≤ c) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h3 : S.filter (fun s => c ≤ s + δ) ∩ S.filter (fun s => s + δ ≤ c) ⊆ {c - δ} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    have := (mem_filter.mp hx1).2
    have := (mem_filter.mp hx2).2
    rw [mem_singleton]
    omega
  have h4 := card_le_card h2
  have h5 := card_le_card h3
  rw [card_singleton] at h5
  omega
lemma trans_exc2 {T D P S : Finset ℤ} {δ : ℤ}
    (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P ∨ t - d - δ ∈ S) :
    T.card + D.card ≤ P.card + S.card + 2 ∨ T.card = 0 ∨ D.card = 0 := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; left; rw [hT]; rfl
  rcases D.eq_empty_or_nonempty with hD | hD
  · right; right; rw [hD]; rfl
  left
  set t0 := T.min' hT with ht0d
  set t1 := T.max' hT with ht1d
  set d0 := D.min' hD with hd0d
  set d1 := D.max' hD with hd1d
  have mt0 : t0 ∈ T := min'_mem T hT
  have mt1 : t1 ∈ T := max'_mem T hT
  have md0 : d0 ∈ D := min'_mem D hD
  have md1 : d1 ∈ D := max'_mem D hD
  have lt0 : ∀ t ∈ T, t0 ≤ t := fun t ht => min'_le T t ht
  have lt1 : ∀ t ∈ T, t ≤ t1 := fun t ht => le_max' T t ht
  have ld0 : ∀ d ∈ D, d0 ≤ d := fun d hd => min'_le D d hd
  have ld1 : ∀ d ∈ D, d ≤ d1 := fun d hd => le_max' D d hd
  have L1 := trans_L (P := P) (Bt := T.filter (fun t => t - d0 - δ ∈ S))
    (Bd := D.filter (fun d => t1 - d - δ ∈ S)) (tr := t1) (dc := d0)
    (fun t ht d hd he => by have := lt1 t ht; have := ld0 d hd; omega)
    (fun t ht hn => (h t ht d0 md0).resolve_right fun hs => hn (mem_filter.mpr ⟨ht, hs⟩))
    (fun d hd hn => (h t1 mt1 d hd).resolve_right fun hs => hn (mem_filter.mpr ⟨hd, hs⟩))
  have L2 := trans_L (P := P) (Bt := T.filter (fun t => t - d1 - δ ∈ S))
    (Bd := D.filter (fun d => t0 - d - δ ∈ S)) (tr := t0) (dc := d1)
    (fun t ht d hd he => by have := lt0 t ht; have := ld1 d hd; omega)
    (fun t ht hn => (h t ht d1 md1).resolve_right fun hs => hn (mem_filter.mpr ⟨ht, hs⟩))
    (fun d hd hn => (h t0 mt0 d hd).resolve_right fun hs => hn (mem_filter.mpr ⟨hd, hs⟩))
  have b1 : (T.filter (fun t => t - d0 - δ ∈ S)).card ≤
      (S.filter (fun s => t0 - d0 ≤ s + δ)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun t : ℤ => t - d0 - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs, by have := lt0 t ht1'; omega⟩
  have b2 : (D.filter (fun d => t1 - d - δ ∈ S)).card ≤
      (S.filter (fun s => t1 - d1 ≤ s + δ)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun d : ℤ => t1 - d - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1', hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hs, by have := ld1 d hd1'; omega⟩
  have b3 : (T.filter (fun t => t - d1 - δ ∈ S)).card ≤
      (S.filter (fun s => s + δ ≤ t1 - d1)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun t : ℤ => t - d1 - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs, by have := lt1 t ht1'; omega⟩
  have b4 : (D.filter (fun d => t0 - d - δ ∈ S)).card ≤
      (S.filter (fun s => s + δ ≤ t0 - d0)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun d : ℤ => t0 - d - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1', hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hs, by have := ld0 d hd1'; omega⟩
  have e1 := filter_split (S := S) (δ := δ) (c := t0 - d0)
  have e2 := filter_split (S := S) (δ := δ) (c := t1 - d1)
  omega
def triG (k1 k2 k3 : ℤ) : Finset ℤ :=
  {-k1, -k2, -k3, k1 - k2 - k3, k2 - k1 - k3, k3 - k1 - k2}
def triE (k1 k2 k3 : ℤ) : Finset ℤ := {-(k1 + k2), -(k1 + k3), -(k2 + k3)}
lemma form3_m1 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} (-1) w) : w ∈ triG k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  simp only [triG, mem_insert, mem_singleton]
  omega
lemma form3_m2 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} (-2) w) : w ∈ triE k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  simp only [triE, mem_insert, mem_singleton]
  omega
def triD (k1 k2 k3 : ℤ) : Finset ℤ := {0, k1 - k2, k2 - k1, k1 - k3, k3 - k1, k2 - k3, k3 - k2}
lemma mem_triD {k1 k2 k3 w : ℤ} :
    w ∈ triD k1 k2 k3 ↔ w = 0 ∨ w = k1 - k2 ∨ w = k2 - k1 ∨ w = k1 - k3 ∨ w = k3 - k1 ∨
      w = k2 - k3 ∨ w = k3 - k2 := by
  simp only [triD, mem_insert, mem_singleton]
lemma mem_triG {k1 k2 k3 w : ℤ} :
    w ∈ triG k1 k2 k3 ↔ w = -k1 ∨ w = -k2 ∨ w = -k3 ∨ w = k1 - k2 - k3 ∨ w = k2 - k1 - k3 ∨
      w = k3 - k1 - k2 := by
  simp only [triG, mem_insert, mem_singleton]
lemma form3_0 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} 0 w) : w ∈ triD k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  rw [mem_triD]
  omega
lemma even_core {H : Finset ℤ} {z c x y : ℤ} (hH : ∀ h ∈ H, h % 2 = c % 2) (hz : z % 2 ≠ c % 2)
    (hHc : H.card = 4) (hx : x % 2 = 0) (hy : y % 2 = 1) (hn : ¬ Form H (-2) x)
    (h : Form (insert z H) (-2) x ∨ Form (insert z H) 4 y) : Form H 3 (y - z) := by
  have hzH : z ∉ H := fun hm => hz (hH z hm)
  rcases h with h | h
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · exact absurd h1 hn
    · have := form_parity hH h1; omega
    · have := form_parity hH h1; omega
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · have h4 : ((H.card : ℤ)) = 4 := by rw [hHc]; norm_num
      have := form_top (G := H) (by rw [h4]; exact h1)
      have := sum_four_even hH hHc
      omega
    · rwa [show (4 : ℤ) - 1 = 3 by norm_num] at h1
    · have := form_card_le h1; rw [hHc] at this; norm_num at this
lemma odd_core {H : Finset ℤ} {z c x y : ℤ} (hH : ∀ h ∈ H, h % 2 = c % 2) (hz : z % 2 ≠ c % 2)
    (hHc : H.card = 4) (hx : x % 2 = 1) (hy : y % 2 = 0)
    (h : Form (insert z H) (-2) x ∨ Form (insert z H) 4 y) :
    (Form H (-1) (x + z) ∨ Form H (-3) (x - z)) ∨ y = H.sum id := by
  have hzH : z ∉ H := fun hm => hz (hH z hm)
  rcases h with h | h
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · have := form_parity hH h1; omega
    · left; right; rwa [show (-2 : ℤ) - 1 = -3 by norm_num] at h1
    · left; left; rwa [show (-2 : ℤ) + 1 = -1 by norm_num] at h1
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · right
      have h4 : ((H.card : ℤ)) = 4 := by rw [hHc]; norm_num
      exact form_top (G := H) (by rw [h4]; exact h1)
    · have := form_parity hH h1; omega
    · have := form_card_le h1; rw [hHc] at this; norm_num at this
lemma evenA {A B : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (hB5 : 5 ≤ B.card) {x y : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (h : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form (insert b H) (-2) x ∨ Form (insert b H) 4 y) :
    ∀ H ⊆ A, H.card = 4 → Aff H → Form H (-2) x := by
  intro H hH hHc hHa
  by_contra hn
  have hpar : ∀ h ∈ H, h % 2 = 0 % 2 := fun h hh => by have := eA h (hH hh); omega
  have := card_le_four_of_form3_inj hHc (C := B) (f := fun b => y - b)
    (fun a b hab => by simpa using hab)
    (fun b hb => even_core hpar (by have := oB b hb; omega) hHc hx hy hn (h H hH hHc hHa b hb))
  omega
lemma trans_plain {T D P : Finset ℤ} (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P) :
    T.card + D.card ≤ P.card + 1 ∨ T.card = 0 ∨ D.card = 0 := by
  have := trans_exc (T := T) (D := D) (P := P) (S := ∅) (δ := 0)
    (fun t ht d hd => Or.inl (h t ht d hd))
  rw [card_empty] at this
  omega
lemma beta_core {T D I0 I1 : Finset ℤ} {e0 : ℤ} {k0 k1 o0 o1 : ℕ} (hI0 : I0.card ≤ k0)
    (hI1 : I1.card ≤ k1)
    (he0 : ∀ t ∈ T, (t - e0) % 2 = 0 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I0)
    (he1 : ∀ t ∈ T, (t - e0) % 2 = 1 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I1)
    (ho0 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 0) → T'.card + D.card ≤ o0 ∨ T'.card = 0)
    (ho1 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 1) → T'.card + D.card ≤ o1 ∨ T'.card = 0)
    (hD : 0 < D.card) (hD8 : D.card ≤ 8) :
    T.card + D.card ≤ k0 + k1 + 2 ∨ T.card + D.card ≤ k0 + 8 ∨ T.card + D.card ≤ k1 + 8 ∨
      T.card + 2 * D.card ≤ o0 + k1 + 1 ∨ T.card + 2 * D.card ≤ o1 + k0 + 1 ∨
      T.card + D.card ≤ o0 ∨ T.card + D.card ≤ o1 := by
  set T0 := T.filter (fun t => t % 2 = 0) with hT0
  set T1 := T.filter (fun t => ¬ t % 2 = 0) with hT1
  set D0 := D.filter (fun d => d % 2 = 0) with hD0
  set D1 := D.filter (fun d => ¬ d % 2 = 0) with hD1
  have sT : T0.card + T1.card = T.card := card_filter_add_card_filter_not _
  have sD : D0.card + D1.card = D.card := card_filter_add_card_filter_not _
  have mT0 : ∀ t ∈ T0, t ∈ T ∧ t % 2 = 0 := fun t ht => mem_filter.mp ht
  have mT1 : ∀ t ∈ T1, t ∈ T ∧ t % 2 = 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.mp ht; exact ⟨h1, by omega⟩
  have mD0 : ∀ d ∈ D0, d ∈ D ∧ d % 2 = 0 := fun d hd => mem_filter.mp hd
  have mD1 : ∀ d ∈ D1, d ∈ D ∧ d % 2 = 1 := fun d hd => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hd; exact ⟨h1, by omega⟩
  have all0 : D1.card = 0 → ∀ d ∈ D, d % 2 = 0 % 2 := fun h0 d hd => by
    by_contra hne
    have hm : d ∈ D1 := mem_filter.mpr ⟨hd, by omega⟩
    rw [card_eq_zero] at h0
    rw [h0] at hm
    simp at hm
  have all1 : D0.card = 0 → ∀ d ∈ D, d % 2 = 1 % 2 := fun h0 d hd => by
    by_contra hne
    have hm : d ∈ D0 := mem_filter.mpr ⟨hd, by omega⟩
    rw [card_eq_zero] at h0
    rw [h0] at hm
    simp at hm
  rcases Int.emod_two_eq_zero_or_one e0 with he | he
  ·
    have g00 : T0.card + D0.card ≤ I0.card + 1 ∨ T0.card = 0 ∨ D0.card = 0 :=
      trans_plain (fun t ht d hd => he0 t (mT0 t ht).1 (by have := (mT0 t ht).2; omega) d
        (mD0 d hd).1 (by have := (mT0 t ht).2; have := (mD0 d hd).2; omega))
    have g11 : T1.card + D1.card ≤ I1.card + 1 ∨ T1.card = 0 ∨ D1.card = 0 :=
      trans_plain (fun t ht d hd => he1 t (mT1 t ht).1 (by have := (mT1 t ht).2; omega) d
        (mD1 d hd).1 (by have := (mT1 t ht).2; have := (mD1 d hd).2; omega))
    have q1 : D1.card = 0 → T1.card + D.card ≤ o1 ∨ T1.card = 0 := fun h0 =>
      ho1 0 (all0 h0) T1 (filter_subset _ _) (fun t ht => by
        have := (mT1 t ht).2; omega)
    have q0 : D0.card = 0 → T0.card + D.card ≤ o0 ∨ T0.card = 0 := fun h0 =>
      ho0 1 (all1 h0) T0 (filter_subset _ _) (fun t ht => by
        have := (mT0 t ht).2; omega)
    omega
  ·
    have g00 : T0.card + D0.card ≤ I1.card + 1 ∨ T0.card = 0 ∨ D0.card = 0 :=
      trans_plain (fun t ht d hd => he1 t (mT0 t ht).1 (by have := (mT0 t ht).2; omega) d
        (mD0 d hd).1 (by have := (mT0 t ht).2; have := (mD0 d hd).2; omega))
    have g11 : T1.card + D1.card ≤ I0.card + 1 ∨ T1.card = 0 ∨ D1.card = 0 :=
      trans_plain (fun t ht d hd => he0 t (mT1 t ht).1 (by have := (mT1 t ht).2; omega) d
        (mD1 d hd).1 (by have := (mT1 t ht).2; have := (mD1 d hd).2; omega))
    have q1 : D1.card = 0 → T1.card + D.card ≤ o0 ∨ T1.card = 0 := fun h0 =>
      ho0 0 (all0 h0) T1 (filter_subset _ _) (fun t ht => by
        have := (mT1 t ht).2; omega)
    have q0 : D0.card = 0 → T0.card + D.card ≤ o1 ∨ T0.card = 0 := fun h0 =>
      ho1 1 (all1 h0) T0 (filter_subset _ _) (fun t ht => by
        have := (mT0 t ht).2; omega)
    omega
end W33

-- Short proof of the count in betaCount53. Two boundary paths count
-- sums that must appear in two or three distinct lists.
open Finset W33
namespace Private963

-- W33.classify_seven_no_aff_five and W33.form4_m2 are from @jleguina
-- (open-math-agents PR 67185). W33.aff_four_iff and W33.sorted_list_strict
-- come from @dasante78 (PR 11523). See the original credits in Core963.
private def Cover (C : Finset ℤ) (n : ℕ) : Prop :=
  ∃ H ⊆ C, ∃ J ⊆ C, H.card = 4 ∧ Aff H ∧ J.card = 4 ∧ Aff J ∧
    ∃ S : Finset ℤ, S.card ≤ n ∧ ∀ v : ℤ, Form H 2 v → Form J 2 v → v ∈ S

private lemma fourGood {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hne : a+d ≠ b+c) : ({a,b,c,d} : Finset ℤ).card = 4 ∧ Aff {a,b,c,d} := by
  refine ⟨?_, (aff_four_iff hab hbc hcd).mpr hne⟩
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_pair (by omega)]

private lemma card5 (a b c d e : ℤ) : ({a,b,c,d,e} : Finset ℤ).card ≤ 5 := by
  have he : ({a,b,c,d,e} : Finset ℤ) = [a,b,c,d,e].toFinset := by simp
  rw [he]
  exact List.toFinset_card_le _

private lemma list2 {a b c d v : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : Form {a,b,c,d} 2 v) :
    v = a+b ∨ v = a+c ∨ v = a+d ∨ v = b+c ∨ v = b+d ∨ v = c+d ∨
    v = -a+b+c+d ∨ v = a-b+c+d ∨ v = a+b-c+d ∨ v = a+b+c-d := by
  have h' := form4_m2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (form_neg h)
  rcases h' with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> omega

private lemma affineCover {C : Finset ℤ} {n : ℕ} {r q : ℤ} (hq : q ≠ 0)
    (h : Cover C n) : Cover (C.image (aff r q)) n := by
  obtain ⟨H,hH,J,hJ,hc,ha,jc,ja,S,hs,hv⟩ := h
  refine ⟨H.image (aff r q), image_subset_image hH, J.image (aff r q), image_subset_image hJ,
    by rw [card_image_aff hq, hc], (aff_image_aff_iff hq).mpr ha,
    by rw [card_image_aff hq, jc], (aff_image_aff_iff hq).mpr ja,
    S.image (fun x => 2*r+q*x), card_image_le.trans hs, ?_⟩
  intro v hp hq'
  obtain ⟨x,hx,hfx⟩ := (form_image_aff hq).mp hp
  obtain ⟨y,hy,hfy⟩ := (form_image_aff hq).mp hq'
  have : x = y := mul_left_cancel₀ hq (add_left_cancel (hx.symm.trans hy))
  subst y
  exact mem_image.mpr ⟨x,hv x hfx hfy,hx.symm⟩

private lemma reverseCover {a b c d e f : ℤ} (h : Cover {-f,-e,-d,-c,-b,-a} 5) :
    Cover {a,b,c,d,e,f} 5 := by
  have hh := affineCover (r := 0) (q := -1) (by decide) h
  have he : ({-f,-e,-d,-c,-b,-a} : Finset ℤ).image (aff 0 (-1)) = {a,b,c,d,e,f} := by
    ext x
    simp [aff]
    tauto
  rwa [he] at hh

private lemma sevenCover {C : Finset ℤ} (hf : Free 5 C) (hc : C.card = 7) :
    Cover C 3 := by
  obtain ⟨x,a,b,ha,hab,hC⟩ := classify_seven_no_aff_five hc hf
  obtain ⟨hH,haH⟩ := fourGood (a := x-(a+b)) (b := x-b) (c := x-a) (d := x+a)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hJ,haJ⟩ := fourGood (a := x-a) (b := x+a) (c := x+b) (d := x+(a+b))
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, ?_, _, ?_, hH, haH, hJ, haJ, _, card_le_three' (2*x-a) (2*x) (2*x+a), ?_⟩
  · rw [hC]; simp [insert_subset_iff]
  · rw [hC]; simp [insert_subset_iff]
  intro v hv hw
  have hleft : v ≤ 2*x ∨ v = 2*x+a := by
    have := list2 (by omega) (by omega) (by omega) hv
    omega
  have hright : 2*x ≤ v ∨ v = 2*x-a := by
    have := list2 (by omega) (by omega) (by omega) hw
    omega
  simp only [mem_insert, mem_singleton]
  omega

-- For a < b < c < k ≤ e and c < d < e < f, the first four has
-- at most one sum above c+e. The other has at most four at or below it.
private lemma separate {a b c d e f k : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (hk : k = d ∨ k = e) (h1 : a+k ≠ b+c) (h2 : c+f ≠ d+e) :
    Cover {a,b,c,d,e,f} 5 := by
  have hck : c < k := by omega
  obtain ⟨hH,haH⟩ := fourGood hab hbc hck h1
  obtain ⟨hJ,haJ⟩ := fourGood hcd hde hef h2
  refine ⟨_, ?_, _, ?_, hH, haH, hJ, haJ, _,
    card5 (-a+b+c+k) (c+d) (c+e) (c+d-e+f) (c+d+e-f), ?_⟩
  · rcases hk with rfl|rfl <;> simp [insert_subset_iff]
  · simp [insert_subset_iff]
  intro v hv hw
  have hleft : v ≤ c+e ∨ v = -a+b+c+k := by
    have := list2 hab hbc hck hv
    omega
  have hright := list2 hcd hde hef hw
  simp only [mem_insert, mem_singleton]
  omega

-- Adapt the sorted-list argument of W33.finset_card_four_sorted.
private lemma sortedSix {M : Finset ℤ} (hM : M.card = 6) :
    ∃ a b c d e f : ℤ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ M = {a,b,c,d,e,f} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a,b,c,d,e,f] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a,b,c,d,e,f,hp.1.1,hp.2.1.1,hp.2.2.1.1,hp.2.2.2.1.1,hp.2.2.2.2.1,?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    rw [hl] at hlen; simp at hlen

-- With both end fours ineligible, put the third point at zero.
-- The positive gaps in order are h, d, h, f, h. Orient so d ≤ f.
private lemma sixOptions {d h f v : ℤ} (hd : 0 < d) (hh : 0 < h) (hdf : d ≤ f)
    (hv : Form {-d-h,-d,0,h+f} 2 v) (hw : Form {-d,h,h+f,2*h+f} 2 v) :
    v = -d ∨ v = h+f-d ∨ v = 2*h+f ∨ v = h-d ∨ v = 2*h-d ∨ v = 2*h+f-d := by
  have hmax : v ≤ 2*h+f := by
    have := list2 (by omega) (by omega) (by omega) hv
    omega
  have := list2 (by omega) (by omega) (by omega) hw
  omega

private lemma reducedOptions {d h f : ℤ} (hd : 0 < d) (hh : 0 < h) (hdf : d ≤ f)
    (he : ¬ (d = h ∧ f = 2*d)) :
    ∃ S : Finset ℤ, S.card ≤ 5 ∧ ∀ v : ℤ, Form {-d-h,-d,0,h+f} 2 v →
      Form {-d,h,h+f,2*h+f} 2 v → v ∈ S := by
  by_cases hd' : d = h ∨ d = 2*h
  · by_cases hf : f = h ∨ f = h+d
    · refine ⟨_, card5 (-d) (h+f-d) (2*h+f) (h-d) (2*h+f-d), ?_⟩
      intro v hv hw
      have hopt := sixOptions hd hh hdf hv hw
      have heq : v = 2*h-d → v = h+f-d := by
        have := list2 (by omega) (by omega) (by omega) hv
        omega
      simp only [mem_insert, mem_singleton]
      omega
    · refine ⟨_, card5 (-d) (h+f-d) (2*h+f) (2*h-d) (2*h+f-d), ?_⟩
      intro v hv hw
      have hopt := sixOptions hd hh hdf hv hw
      have hne : v ≠ h-d := by
        have := list2 (by omega) (by omega) (by omega) hv
        omega
      simp only [mem_insert, mem_singleton]
      omega
  · refine ⟨_, card5 (-d) (h+f-d) (2*h+f) (h-d) (2*h-d), ?_⟩
    intro v hv hw
    have hopt := sixOptions hd hh hdf hv hw
    have hne : v ≠ 2*h+f-d := by
      have := list2 (by omega) (by omega) (by omega) hv
      omega
    simp only [mem_insert, mem_singleton]
    omega

-- In the exceptionalOverlap shape, use indices 0135 and 0235 instead.
private lemma exceptionalOverlap {h : ℤ} (hh : 0 < h) :
    Cover {-h-h,-h,0,h,h+2*h,2*h+2*h} 5 := by
  obtain ⟨hH,haH⟩ := fourGood (a := -h-h) (b := -h) (c := h) (d := 2*h+2*h)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hJ,haJ⟩ := fourGood (a := -h-h) (b := 0) (c := h) (d := 2*h+2*h)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, ?_, _, ?_, hH, haH, hJ, haJ, _, card5 (-h) (2*h) (3*h) (4*h) (5*h), ?_⟩
  · simp [insert_subset_iff]
  · simp [insert_subset_iff]
  intro v hv hw
  have hleft := list2 (by omega) (by omega) (by omega) hv
  have hright := list2 (by omega) (by omega) (by omega) hw
  simp only [mem_insert, mem_singleton]
  omega

private lemma centered {d h f : ℤ} (hd : 0 < d) (hh : 0 < h) (hdf : d ≤ f) :
    Cover {-d-h,-d,0,h,h+f,2*h+f} 5 := by
  by_cases he : d = h ∧ f = 2*d
  · rw [he.2, he.1]
    exact exceptionalOverlap hh
  obtain ⟨hH,haH⟩ := fourGood (a := -d-h) (b := -d) (c := 0) (d := h+f)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hJ,haJ⟩ := fourGood (a := -d) (b := h) (c := h+f) (d := 2*h+f)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨_, by simp [insert_subset_iff], _, by simp [insert_subset_iff],
    hH, haH, hJ, haJ, reducedOptions hd hh hdf he⟩

private lemma bothFail {a b c d e f : ℤ} (hbc : b < c) (hcd : c < d)
    (hl : a+d = b+c) (hr : c+f = d+e) (hor : c-b ≤ e-d) :
    Cover {a,b,c,d,e,f} 5 := by
  have h := centered (sub_pos.mpr hbc) (sub_pos.mpr hcd) hor
  have h' := affineCover (r := c) (q := 1) (by decide) h
  simp only [image_insert, image_singleton, aff, one_mul, add_zero] at h'
  rw [show c + (-(c-b)-(d-c)) = a by omega, show c + -(c-b) = b by omega,
    show c + (d-c) = d by omega, show c + (d-c+(e-d)) = e by omega,
    show c + (2*(d-c)+(e-d)) = f by omega] at h'
  exact h'

private lemma sixOverlap {C : Finset ℤ} (hc : C.card = 6) : Cover C 5 := by
  obtain ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,rfl⟩ := sortedSix hc
  by_cases hr : c+f = d+e
  · by_cases hl : a+d = b+c
    · by_cases hor : c-b ≤ e-d
      · exact bothFail hbc hcd hl hr hor
      · apply reverseCover
        apply bothFail <;> omega
    · apply reverseCover
      apply separate (k := -b) <;> omega
  · by_cases hl : a+d = b+c
    · exact separate (k := e) hab hbc hcd hde hef (Or.inr rfl) (by omega) hr
    · exact separate (k := d) hab hbc hcd hde hef (Or.inl rfl) hl hr

theorem twoFours {C : Finset ℤ} (hf : Free 5 C) (hc : 6 ≤ C.card) :
    ∃ H ⊆ C, ∃ J ⊆ C, H.card = 4 ∧ Aff H ∧ J.card = 4 ∧ Aff J ∧
    ∃ S : Finset ℤ, S.card ≤ (if C.card = 7 then 3 else 5) ∧
      ∀ v : ℤ, Form H 2 v → Form J 2 v → v ∈ S := by
  change Cover C (if C.card = 7 then 3 else 5)
  split
  · exact sevenCover hf ‹C.card = 7›
  · have := card_le_seven_of_free5 hf
    exact sixOverlap (by omega)


end Private963

open Finset
namespace Private963

-- Move across the bottom edge and then up the right edge. The sums
-- on the two edges have at most the corner sum in common.
private lemma edgeSums {A B : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ P : Finset ℤ, A.card+B.card ≤ P.card+1 ∧
      ∀ x ∈ P, ∃ a ∈ A, ∃ b ∈ B, x = a+b ∧ (a = A.max' ha ∨ b = B.min' hb) := by
  let L := A.image (· + B.min' hb)
  let R := B.image (A.max' ha + ·)
  refine ⟨L ∪ R, ?_, ?_⟩
  · have corner : L ∩ R ⊆ {A.max' ha + B.min' hb} := by
      intro x hx
      obtain ⟨hl,hr⟩ := mem_inter.mp hx
      obtain ⟨a,hA,ea⟩ := mem_image.mp hl
      obtain ⟨b,hB,eb⟩ := mem_image.mp hr
      exact mem_singleton.mpr (by have := le_max' A a hA; have := min'_le B b hB; omega)
    have hi := card_le_card corner
    rw [card_singleton] at hi
    have h := card_union_add_card_inter L R
    rw [show L.card = A.card from card_image_of_injective _ (fun _ _ e => add_right_cancel e),
        show R.card = B.card from card_image_of_injective _ (fun _ _ e => add_left_cancel e)] at h
    omega
  · intro x hx
    rcases mem_union.mp hx with l | r
    · obtain ⟨a,h,e⟩ := mem_image.mp l
      exact ⟨a,h,_,min'_mem B hb,e.symm,Or.inr rfl⟩
    · obtain ⟨b,h,e⟩ := mem_image.mp r
      exact ⟨_,max'_mem A ha,b,h,e.symm,Or.inl rfl⟩

theorem fewPaths {T D R S U : Finset ℤ} {r s u : ℤ}
    (hd : 7 ≤ D.card) (hd' : D.card ≤ 8) (rs : r ≠ s)
    (hr : ∀ t ∈ T, ∀ d ∈ D, t+d ∈ R ∨ t-d = r)
    (hs : ∀ t ∈ T, ∀ d ∈ D, t+d ∈ S ∨ t-d = s)
    (h : (R.card ≤ 15 ∧ S.card ≤ 15) ∨
      (R.card ≤ 16 ∧ S.card ≤ 16 ∧ U.card ≤ 16 ∧ r ≠ u ∧ s ≠ u ∧
       ∀ t ∈ T, ∀ d ∈ D, t+d ∈ U ∨ t-d = u)) :
    T.card + D.card ≤ 17 := by
  by_contra bad
  have ht : T.Nonempty := card_pos.mp (by omega)
  have hD : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨P,hP,p⟩ := edgeSums ht hD
  obtain ⟨Q,hQ,q⟩ := edgeSums hD ht
  have cell : ∀ x ∈ P ∪ Q, ∃ t ∈ T, ∃ d ∈ D, x = t+d := by
    intro x hx
    rcases mem_union.mp hx with hp | hq
    · obtain ⟨t,a,d,b,e,_⟩ := p x hp
      exact ⟨t,a,d,b,e⟩
    · obtain ⟨d,b,t,a,e,_⟩ := q x hq
      exact ⟨t,a,d,b,e.trans (add_comm _ _)⟩
  -- Only the endpoints can have the same representing pair on both paths.
  let E : Finset ℤ := {T.min' ht + D.min' hD, T.max' ht + D.max' hD}
  let F := (P ∩ Q) \ E
  have many : (P ∩ Q).card ≤ F.card + 2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (show E.card ≤ 2 from card_le_two) _)
  have forced : ∀ {V : Finset ℤ} {v : ℤ},
      (∀ t ∈ T, ∀ d ∈ D, t+d ∈ V ∨ t-d = v) → F ⊆ V := by
    intro V v hv x hx
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
    obtain ⟨t,a,d,b,e,l⟩ := p x (mem_inter.mp hi).1
    obtain ⟨d',b',t',a',e',l'⟩ := q x (mem_inter.mp hi).2
    by_contra he
    have := (hv t a d b).resolve_left (by rwa [← e])
    have := (hv t' a' d' b').resolve_left (by rwa [add_comm, ← e'])
    have := T.min'_lt_max'_of_card (by omega)
    have := D.min'_lt_max'_of_card (by omega)
    simp only [E,mem_insert,mem_singleton] at hn
    omega
  have cover : P ∪ Q ⊆ R ∪ S := by
    intro x hx
    obtain ⟨t,a,d,b,rfl⟩ := cell x hx
    rcases hr t a d b with h | e
    · exact mem_union_left _ h
    exact mem_union_right _ ((hs t a d b).resolve_right (by omega))
  have h1 := card_le_card cover
  have h2 := card_union_add_card_inter P Q
  have h3 := card_union_add_card_inter R S
  have both := subset_inter (forced hr) (forced hs)
  rcases h with h | ⟨hR,hS,hU,ru,su,hu⟩
  · have := card_le_card both
    omega
  · have cover' : P ∪ Q ⊆ (R ∩ S) ∪ U := by
      intro x hx
      obtain ⟨t,a,d,b,rfl⟩ := cell x hx
      rcases hu t a d b with h | e
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_inter.mpr ⟨(hr t a d b).resolve_right (by omega),
        (hs t a d b).resolve_right (by omega)⟩)
    have := card_le_card cover'
    have := card_le_card (subset_inter both (forced hu))
    have := card_union_add_card_inter (R ∩ S) U
    have := card_le_card (show P ⊆ P ∪ Q from subset_union_left)
    omega

end Private963

open Finset W33
namespace Private963

-- Extend the argument of @dasante78 for W33.exists_two_aff_four.
-- Vary the singleton if possible. Otherwise vary the omitted point in a four-set.
theorem threeTotals {B : Finset ℤ} (hb : 6 ≤ B.card) :
    ∃ H ⊆ B, ∃ J ⊆ B, ∃ K ⊆ B, H.card = 4 ∧ Aff H ∧ J.card = 4 ∧ Aff J ∧
      K.card = 4 ∧ Aff K ∧ H.sum id ≠ J.sum id ∧ H.sum id ≠ K.sum id ∧ J.sum id ≠ K.sum id := by
  obtain ⟨U,V,q,r,hq,hU,hV,hd,hu,_,hv,hle,eu,ov⟩ := two_adic_split (by omega : 2 ≤ B.card)
  have size : U.card + V.card = B.card := by rw [← card_union_of_disjoint hd, hu]
  let good := fun s => ∃ H ⊆ B, H.card = 4 ∧ Aff H ∧ H.sum id = s
  have extend : ∀ F ⊆ U, F.card = 3 → ∀ a ∈ V, good (a + F.sum id) := by
    intro F hf hc a ha
    obtain ⟨hn,af⟩ := aff_insert_of_split hq (fun x hx => eu x (hf hx)) (ov a ha)
      (aff_of_card_le_three hc.le)
    exact ⟨insert a F, insert_subset (hV ha) (hf.trans hU),
      by rw [card_insert_of_notMem hn, hc], af, sum_insert hn⟩
  obtain ⟨S,hs,ok⟩ : ∃ S : Finset ℤ, 3 ≤ S.card ∧ ∀ s ∈ S, good s := by
    by_cases h3 : 3 ≤ V.card
    · obtain ⟨F,hf,hc⟩ := exists_subset_card_eq (by omega : 3 ≤ U.card)
      refine ⟨V.image (· + F.sum id), ?_, ?_⟩
      · rwa [card_image_of_injective _ (fun _ _ e => add_right_cancel e)]
      · intro s h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact extend F hf hc a ha
    · obtain ⟨F,hf,hc⟩ := exists_subset_card_eq (by omega : 4 ≤ U.card)
      obtain ⟨a,ha⟩ := hv
      refine ⟨F.image (fun x => a + F.sum id - x), ?_, ?_⟩
      · rw [card_image_of_injective _ (by intro x y e; simpa using e), hc]; decide
      · intro s h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        have e := sum_erase_add F id hx
        change (F.erase x).sum id + x = F.sum id at e
        rw [show a + F.sum id - x = a + (F.erase x).sum id by omega]
        exact extend _ ((erase_subset _ _).trans hf) (by rw [card_erase_of_mem hx,hc]) a ha
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq hs
  obtain ⟨x,y,z,hxy,hyz,rfl⟩ := finset_card_three_sorted hc
  obtain ⟨H,hH,cH,aH,eH⟩ := ok x (hR (by simp))
  obtain ⟨J,hJ,cJ,aJ,eJ⟩ := ok y (hR (by simp))
  obtain ⟨K,hK,cK,aK,eK⟩ := ok z (hR (by simp))
  exact ⟨H,hH,J,hJ,K,hK,cH,aH,cJ,aJ,cK,aK,by omega,by omega,by omega⟩

-- Reuse rect_m1 and rect_m3 from rectangle/RectangleProof.lean.
-- W33 is due to @jleguina (PR 67185), with the credits in Core963.
private lemma row_m1 {H : Finset ℤ} (hH : H.card = 4) :
    ∃ M : Finset ℤ, M.card ≤ 16 ∧ ∀ w, Form H (-1) w → w ∈ M := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩ := finset_card_four_sorted hH
  refine ⟨triG b c d ∪ (triE b c d).image (· + a) ∪ (triD b c d).image (· - a), ?_, ?_⟩
  · have cG : (triG b c d).card ≤ 6 := card_le_six
    have cE : ((triE b c d).image (· + a)).card ≤ 3 := card_image_le.trans card_le_three
    have cD : ((triD b c d).image (· - a)).card ≤ 7 :=
      card_image_le.trans (card_le_seven' _ _ _ _ _ _ _)
    exact (card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cG cE)) cD)
  · intro w hw
    have hbd : b ≠ d := by omega
    have ha : a ∉ ({b,c,d} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
    rcases (form_insert ha).mp hw with h | h | h
    · exact mem_union_left _ (mem_union_left _ (form3_m1 hbc.ne hbd hcd.ne h))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨w-a, form3_m2 hbc.ne hbd hcd.ne h, by omega⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨w+a, form3_0 hbc.ne hbd hcd.ne h, by omega⟩)

private lemma row_m3 {H : Finset ℤ} (hH : H.card = 4) :
    ∃ M : Finset ℤ, M.card ≤ 4 ∧ ∀ w, Form H 3 (-w) → w ∈ M := by
  refine ⟨H.image (· - H.sum id), card_image_le.trans hH.le, ?_⟩
  intro w hw
  have h3 : (H.card : ℤ) - 1 = 3 := by rw [hH]; norm_num
  rw [← h3] at hw
  obtain ⟨g,hg,he⟩ := form_top1 hw
  exact mem_image.mpr ⟨g,hg,by omega⟩

theorem rowRange {Y Z T D H : Finset ℤ} {c κ : ℤ}
    (hy : ∀ y ∈ Y, y % 2 = c % 2) (hz : ∀ z ∈ Z, z % 2 ≠ c % 2)
    (hH : H ⊆ Y) (hc : H.card = 4) (ha : Aff H) (hs : 6 ≤ Z.card) (hk : κ % 2 = 1)
    (odd : ∀ t ∈ T, ∀ d ∈ D, (t+d)%2=1)
    (h : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ Y ∪ Z, G.card = 5 → Aff G →
      Form G (-2) (t+d) ∨ Form G 4 (κ-t+d)) :
    ∃ R : Finset ℤ, R.card + min Z.card 7 ≤ 22 ∧
      ∀ t ∈ T, ∀ d ∈ D, t+d ∈ R ∨ t-d = κ-H.sum id := by
  obtain ⟨P,hP,mP⟩ := row_m1 hc
  obtain ⟨Q,hQ,mQ⟩ := row_m3 hc
  let R := ((T ×ˢ D).image (fun p => p.1+p.2)).filter
    (fun x => ∀ z ∈ Z, x+z ∈ P ∨ x-z ∈ Q)
  refine ⟨R, ?_, ?_⟩
  · have lim := trans_exc2 (T := R) (D := Z) (P := P) (S := Q) (δ := 0)
      (fun x hx z hZ => by rw [sub_zero]; exact (mem_filter.mp hx).2 z hZ)
    omega
  intro t ht d hd
  by_cases ex : t-d = κ-H.sum id
  · exact Or.inr ex
  refine Or.inl (mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩,?_⟩)
  intro z hZ
  have par : ∀ x ∈ H, x % 2 = c % 2 := fun x hx => hy x (hH hx)
  obtain ⟨hn,aff⟩ := aff_insert_parity par (hz z hZ) ha
  have row := h t ht d hd (insert z H)
    (insert_subset (mem_union_right _ hZ) (hH.trans subset_union_left))
    (by rw [card_insert_of_notMem hn,hc]) aff
  have ho := odd t ht d hd
  rcases odd_core par (hz z hZ) hc ho (by omega : (κ-t+d)%2 = 0) row with (f | f) | e
  · exact Or.inl (mP _ f)
  · exact Or.inr (mQ _ (form_neg f))
  · exact absurd (by omega) ex


end Private963

-- The split, evenA and beta_core are from jleguina, PR 67185.
-- For odd sums, use boundary paths and eligible fours of the smaller child.
open Finset W33
namespace Private963

theorem shortBeta {A B T D : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (hle : B.card ≤ A.card)
    (h12 : 12 ≤ A.card + B.card) (hD7 : 7 ≤ D.card) (hD8 : D.card ≤ 8) {κ : ℤ} (hκ : κ % 2 = 1)
    (hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d)) :
    T.card + D.card ≤ 17 := by
  classical
  have cA := card_le_seven_of_free5 fA
  have hparA : ∀ H ⊆ A, ∀ h ∈ H, h % 2 = 0 % 2 := fun H hH h hh => by
    have := eA h (hH hh); omega
  have treeA : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      insert b H ⊆ A ∪ B ∧ (insert b H).card = 5 ∧ Aff (insert b H) ∧ b ∉ H := by
    intro H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
      by rw [card_insert_of_notMem hbH, hHc], hGa, hbH⟩
  set Ie := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun z => ∀ H ⊆ A, H.card = 4 → Aff H → Form H (-2) z) with hIedef
  have he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Ie := by
    intro t ht d hd hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, ?_⟩
    refine evenA eA oB (by omega) hx (y := κ - t + d) (by omega) (fun H hH hHc hHa b hb => ?_)
    obtain ⟨hs, hc, haf, -⟩ := treeA H hH hHc hHa b hb
    exact hT t ht d hd _ hs hc haf
  have hIc : Ie.card ≤ 5 := by
    obtain ⟨H,hH,J,hJ,cH,aH,cJ,aJ,S,ns,hit⟩ := twoFours fA (by omega)
    have sub : Ie.image Neg.neg ⊆ S := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have row := (mem_filter.mp hx).2
      exact hit _ (form_neg (row H hH cH aH)) (form_neg (row J hJ cJ aJ))
    have h := card_le_card sub
    rw [card_image_of_injective _ neg_injective] at h
    split_ifs at ns <;> omega
  have ho : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T, (∀ t ∈ T', (t + p) % 2 = 1) →
      T'.card + D.card ≤ 17 ∨ T'.card = 0 := by
    intro p hp T' hT' hT'p
    left
    have odd : ∀ t ∈ T', ∀ d ∈ D, (t+d)%2=1 := by
      intro t ht d hd
      have := hT'p t ht
      have := hp d hd
      omega
    have row : ∀ H ⊆ B, H.card = 4 → Aff H →
        ∃ R : Finset ℤ, R.card + min A.card 7 ≤ 22 ∧
          ∀ t ∈ T', ∀ d ∈ D, t+d ∈ R ∨ t-d = κ-H.sum id := by
      intro H hH hc ha
      apply rowRange (c := 1) (Y := B) (Z := A) oB (fun z hz => by have := eA z hz; omega)
        hH hc ha (by omega) hκ odd
      rw [union_comm B A]
      exact fun t ht => hT t (hT' ht)
    by_cases big : 7 ≤ A.card
    · obtain ⟨H,hH,J,hJ,cH,cJ,aH,aJ,ne⟩ := exists_two_aff_four (show 5 ≤ B.card by omega)
      obtain ⟨R,nr,hr⟩ := row H hH cH aH
      obtain ⟨S,ns,hs⟩ := row J hJ cJ aJ
      exact fewPaths (U := ∅) (u := 0) hD7 hD8 (by omega) hr hs (Or.inl ⟨by omega, by omega⟩)
    · obtain ⟨H,hH,J,hJ,K,hK,cH,aH,cJ,aJ,cK,aK,n1,n2,n3⟩ := threeTotals (show 6 ≤ B.card by omega)
      obtain ⟨R,nr,hr⟩ := row H hH cH aH
      obtain ⟨S,ns,hs⟩ := row J hJ cJ aJ
      obtain ⟨U,nu,hu⟩ := row K hK cK aK
      exact fewPaths (U := U) (u := κ-K.sum id) hD7 hD8 (by omega) hr hs
        (Or.inr ⟨by omega, by omega, by omega, by omega, by omega, hu⟩)
  have := beta_core (e0 := 0) hIc hIc (fun t ht _ d hd hx => he t ht d hd hx)
    (fun t ht _ d hd hx => he t ht d hd hx)
    (fun p hp T' hT' h => ho p hp T' hT' fun t ht => (h t ht).1)
    (fun p hp T' hT' h => ho p hp T' hT' fun t ht => (h t ht).1) (by omega) hD8
  omega

end Private963

namespace W33
lemma kappa_odd {X U A B : Finset ℤ} {r s u0 : ℤ} (hs : 0 < s)
    (hXAB : X = (A ∪ B).image (aff r s)) (eA : ∀ z ∈ A, z % 2 = 0) (oB : ∀ z ∈ B, z % 2 = 1)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hu0 : u0 ∈ U)
    (hcls : ∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x) :
    ∃ κ : ℤ, κ % 2 = 1 ∧ (s ∣ 2 * u0 - 2 * r → s * κ = 2 * u0 - 2 * r) := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have hx0 : aff r s a0 ∈ X := by rw [hXAB]; exact mem_image_of_mem _ (mem_union_left _ ha0)
  have hy0 : aff r s b0 ∈ X := by rw [hXAB]; exact mem_image_of_mem _ (mem_union_right _ hb0)
  have hq : aff r s b0 - aff r s a0 = s * (b0 - a0) := by simp only [aff]; ring
  have hnd : ¬ s ∣ u0 - aff r s a0 := by
    refine hcls s hs _ hx0 _ hy0 ⟨b0 - a0, hq⟩ ?_ u0 hu0
    rw [hq, Int.mul_ediv_cancel_left _ hs.ne']
    have := eA a0 ha0; have := oB b0 hb0; omega
  by_cases hk : s ∣ 2 * u0 - 2 * r
  · obtain ⟨m, hm⟩ := hk
    refine ⟨m, ?_, fun _ => hm.symm⟩
    by_contra hev
    apply hnd
    refine ⟨m / 2 - a0, ?_⟩
    have hm2 : m = 2 * (m / 2) := by omega
    rw [hm2] at hm
    have h2 : 2 * (u0 - aff r s a0) = 2 * (s * (m / 2 - a0)) := by
      simp only [aff]; linear_combination hm
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
  · exact ⟨1, by norm_num, fun h => absurd h hk⟩
theorem CL_beta53 {X P U : Finset ℤ} (hX : Free 6 X) (h12 : 12 ≤ X.card) (hU7 : 7 ≤ U.card)
    (hU8 : U.card ≤ 8)
    (hcls : ∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x)
    (hP : ∀ p ∈ P, ∀ u ∈ U, ∀ G ⊆ X, G.card = 5 → Aff G →
      Form G 4 (u - p) ∨ Form G (-2) (p + u)) : P.card + U.card ≤ 17 := by
  rcases P.eq_empty_or_nonempty with hPe | ⟨p0, hp0⟩
  · rw [hPe, card_empty]; omega
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, -⟩ := hfree 5 hX
  have hs0 : s ≠ 0 := hs.ne'
  have opt3 : ∀ G ⊆ X, G.card = 5 → Aff G → ∀ v, Form G (-2) v → s ∣ v + 2 * r := by
    intro G hG hGc hGa v hv
    obtain ⟨G', -, rfl⟩ := subset_image_aff (hXAB ▸ hG)
    obtain ⟨z, hz, -⟩ := (form_image_aff hs0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have hD3 : ∀ p ∈ P, ∀ u ∈ U, s ∣ p + u + 2 * r := by
    intro p hp u hu
    by_contra hn
    refine noT4x hX h12 (v := u - p) (σ := 0) (fun G hG hGc hGa => ?_)
    rcases hP p hp u hu G hG hGc hGa with h | h
    · exact Or.inl h
    · exact absurd (opt3 G hG hGc hGa _ h) hn
  obtain ⟨u0, hu0⟩ : U.Nonempty := card_pos.mp (by omega)
  have hsh : ∀ u ∈ U, s ∣ u - u0 := by
    intro u hu
    have := dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
    rwa [show p0 + u + 2 * r - (p0 + u0 + 2 * r) = u - u0 by ring] at this
  have hdiv : ∀ x : ℤ, s ∣ x → s * (x / s) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := P.image (fun p => (p + u0 + 2 * r) / s) with hTdef
  set D := U.image (fun u => (u - u0) / s) with hDdef
  have hTc : T.card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := hdiv _ (hD3 p hp u0 hu0)
    have h2 := hdiv _ (hD3 p' hp' u0 hu0)
    rw [he] at h1
    linarith
  have hDc : D.card = U.card := by
    refine card_image_of_injOn (fun u hu u' hu' he => ?_)
    have h1 := hdiv _ (hsh u hu)
    have h2 := hdiv _ (hsh u' hu')
    rw [he] at h1
    linarith
  obtain ⟨κ, hκ, hκk⟩ := kappa_odd hs hXAB eA oB hAne hBne hu0 hcls
  have hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d) := by
    intro t ht d hd G' hG' hG'c hG'a
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hGX : G'.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG'
    have hGc : (G'.image (aff r s)).card = 5 := by rw [card_image_aff hs0, hG'c]
    have hGa : Aff (G'.image (aff r s)) := (aff_image_aff_iff hs0).mpr hG'a
    have ht' := hdiv _ (hD3 p hp u0 hu0)
    have hd' := hdiv _ (hsh u hu)
    rcases hP p hp u hu _ hGX hGc hGa with h | h
    ·
      obtain ⟨y, hy, hf⟩ := (form_image_aff hs0).mp h
      have hk : s ∣ 2 * u0 - 2 * r :=
        ⟨y + (p + u0 + 2 * r) / s - (u - u0) / s, by rw [mul_sub, mul_add, ht', hd']; linarith⟩
      have hk' := hκk hk
      right
      have : y = κ - (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, mul_sub, hk', ht', hd']; linarith)
      rwa [this] at hf
    ·
      obtain ⟨z, hz, hf⟩ := (form_image_aff hs0).mp h
      left
      have : z = (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, ht', hd']; linarith)
      rwa [this] at hf
  have := Private963.shortBeta eA oB fA hle (by omega) (by omega) (by omega) hκ hT
  omega
theorem L53 {X P : Finset ℤ} (hX : Free 7 X) (h20 : 20 ≤ X.card)
    (hP : ∀ q ∈ P, ∀ D ⊆ X, D.card = 6 → Aff D → Form D (-3) q) : P.card + X.card ≤ 32 := by
  obtain ⟨Y0, Y1, r, s, hs, e0, o1, hY0ne, hY1ne, hle, hcard, hXY, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨f0, f1⟩ := hfree 6 hX
  have c0 := card_le_13_of_free6 f0
  have c1 := card_le_13_of_free6 f1
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨D0, hD0, hD0c, hD0a⟩ := exists_aff_six (by omega : 14 ≤ X.card)
  have hres : ∀ q ∈ P, s ∣ q + 3 * r := by
    intro q hq
    obtain ⟨D0', -, rfl⟩ := subset_image_aff (hXY ▸ hD0)
    obtain ⟨w, hw, -⟩ := (form_image_aff hs0).mp (hP q hq _ hD0 hD0c hD0a)
    exact ⟨w, by rw [hw]; ring⟩
  have key : ∀ q ∈ P, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) ((q + 3 * r) / s) := by
    intro q hq D hD hDc hDa
    have hDX : D.image (aff r s) ⊆ X := by rw [hXY]; exact image_subset_image hD
    obtain ⟨w, hw, hf⟩ := (form_image_aff hs0).mp
      (hP q hq _ hDX (by rw [card_image_aff hs0, hDc]) ((aff_image_aff_iff hs0).mpr hDa))
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have : w = (q + 3 * r) / s := mul_left_cancel₀ hs0 (by linarith)
    rwa [← this]
  set W := P.image (fun q => (q + 3 * r) / s) with hWdef
  have hWc : W.card = P.card := by
    refine card_image_of_injOn (fun q hq q' hq' he => ?_)
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have h2 := Int.mul_ediv_cancel' (hres q' hq')
    rw [he] at h1
    linarith
  have hW : ∀ w ∈ W, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) w := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    exact key q hq
  have hpar0 : ∀ G ⊆ Y0, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => by
    have := e0 x (hG hx); omega
  have hpar1 : ∀ G ⊆ Y1, ∀ x ∈ G, x % 2 = 1 % 2 := fun G hG x hx => by
    have := o1 x (hG hx); omega
  have tree0 : ∀ w ∈ W, ∀ G ⊆ Y0, G.card = 5 → Aff G → ∀ y ∈ Y1,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar0 G hG) (by have := o1 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_right _ hy) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have tree1 : ∀ w ∈ W, ∀ G ⊆ Y1, G.card = 5 → Aff G → ∀ y ∈ Y0,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar1 G hG) (by have := e0 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_left _ hy) (hG.trans subset_union_right))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hWe : ∀ w ∈ W.filter (fun w => w % 2 = 0), ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwe⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY1ne
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
  have hWo1 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ G ⊆ Y1, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY0ne
    rcases tree1 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
  have hWo0 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ y ∈ Y1, ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G 4 (y - w) ∨ Form G (-2) (w + y) := by
    intro w hw y hy G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · have := form_parity (hpar0 G hG) h; omega
    · left
      have h' := form_neg h
      rwa [show -(-4 : ℤ) = 4 by norm_num, show -(w - y) = y - w by ring] at h'
    · right; exact h
  have hcls : ∀ s' : ℤ, 0 < s' → ∀ x ∈ Y0, ∀ y ∈ Y0, s' ∣ y - x → ((y - x) / s') % 2 = 1 →
      ∀ u ∈ Y1, ¬ s' ∣ u - x := by
    intro s' hs' x hx y hy hxy hodd u hu hux
    obtain ⟨m, hm⟩ := hxy
    rw [hm, Int.mul_ediv_cancel_left _ hs'.ne'] at hodd
    have hev : (s' * m) % 2 = 0 := by rw [← hm]; have := e0 x hx; have := e0 y hy; omega
    have hs2 : s' % 2 = 0 := by rw [Int.mul_emod, hodd] at hev; omega
    obtain ⟨k, hk⟩ := hux
    have hk2 : (s' * k) % 2 = 0 := by rw [Int.mul_emod, hs2]; simp
    rw [← hk] at hk2
    have := e0 x hx; have := o1 u hu; omega
  have hsplit := card_filter_add_card_filter_not (s := W) (fun w => w % 2 = 0)
  have te := CL_tau f0 (by omega : 9 ≤ Y0.card) hWe
  rw [← hWc]
  rcases (show 9 ≤ Y1.card ∨ Y1.card ≤ 8 by omega) with h9 | h8
  · have tw := CL_tau f1 h9 hWo1
    have := te.1
    have := tw.1
    omega
  · have tb := CL_beta53 f0 (by omega : 12 ≤ Y0.card) (by omega : 7 ≤ Y1.card) h8 hcls hWo0
    have := te.2 (by omega)
    omega
end W33

-- BoundsStatement
namespace Private963

def Common (k : ℕ) (j : ℤ) (A T : Finset ℤ) : Prop :=
  ∀ t ∈ T, ∀ D ⊆ A, D.card = k → W33.Aff D → W33.Form D j t

def SmallChild : Prop :=
  ∀ A T : Finset ℤ, W33.Free 7 A → 17 ≤ A.card → A.card ≤ 19 →
    W33.Free 7 T → Common 6 (-3) A T → T.card ≤ 21

def SplitBound : Prop :=
  ∀ R Y : Finset ℤ, W33.Free 8 R → 33 ≤ R.card →
    W33.Free 7 Y → Common 7 (-3) R Y → R.card + Y.card ≤ 64

def NoFive : Prop :=
  ∀ R : Finset ℤ, W33.Free 8 R → 33 ≤ R.card → ∀ t : ℤ, ¬ Common 7 5 R {t}

def NoTotal : Prop :=
  ∀ R : Finset ℤ, W33.Free 8 R → 33 ≤ R.card → ∀ t : ℤ, ¬ Common 7 (-7) R {t}

def LargeResidue : Prop :=
  ∀ (W : Finset ℤ) (u : ℤ), (∀ w ∈ W, w % 4 = 1) →
    33 ≤ (W.filter (fun w => w % 16 = u % 16)).card →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 64

def SignedTarget : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 64

end Private963

-- SmallInterfaces
open Finset W33
namespace Private963

def Rectangle : Prop :=
  ∀ {A B T D : Finset ℤ}, (∀ x ∈ A, x % 2 = 0) → (∀ x ∈ B, x % 2 = 1) →
    Free 5 A → B.card ≤ A.card → 10 ≤ A.card + B.card → A.card + B.card ≤ 13 →
    17 ≤ A.card + B.card + D.card → 4 ≤ D.card → D.card ≤ 7 → Free 7 T →
    ∀ {κ : ℤ}, κ % 2 = 1 →
    (∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d)) → T.card ≤ 21

def WeakBeta : Prop :=
  ∀ {X P U : Finset ℤ}, Free 6 X → 10 ≤ X.card → 17 ≤ X.card + U.card →
    4 ≤ U.card → U.card ≤ 7 → Free 7 P →
    (∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x) →
    (∀ p ∈ P, ∀ u ∈ U, ∀ G ⊆ X, G.card = 5 → Aff G →
      Form G 4 (u - p) ∨ Form G (-2) (p + u)) → P.card ≤ 21

end Private963

-- WeakProof
-- Adapted from @jleguina's W33.noT4_10 and W33.CL_beta53, PR 67185.
-- W33 includes the credited work of @dasante78. See base/Core963.lean.
-- The first argument works from size 9 without the preliminary split at 11.
-- The second retains freeness of the target set and changes the final size bound.
open Finset W33
namespace Private963

lemma noCommonFour9 {Y : Finset ℤ} (hY : Free 6 Y) (h9 : 9 ≤ Y.card) {t : ℤ}
    (ht : ∀ G ⊆ Y, G.card = 5 → Aff G → Form G 4 t) : False := by
  obtain ⟨A, B, r, q, hq, eA, oB, hAne, hBne, hle, hcard, hYAB, hfree⟩ := normal_form
    (by omega : 2 ≤ Y.card)
  obtain ⟨fA, fB⟩ := hfree 5 hY
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  have hpar : ∀ x ∈ H0, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH0 hx); omega
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) hpar (by have := oB b0 hb0; omega) hH0a
  obtain ⟨t', -, ht'⟩ := transfer_forms hq.ne' hYAB ht
    (H0 := insert b0 H0) (insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left))
    (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
  have tree : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B, Form H 4 t' ∨ Form H 3 (t' - b) := by
    intro H hH hHc hHa b hb
    have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) hp (by have := oB b hb; omega) hHa
    have hf := ht' (insert b H) (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
    · have := form_card_le h; rw [hHc] at this; norm_num at this
  rcases Int.emod_two_eq_zero_or_one t' with he | ho
  · obtain ⟨D, hD, E, hE, hDc, hEc, hDa, hEa, hne⟩ := exists_two_aff_four (by omega : 5 ≤ A.card)
    have key : ∀ H ⊆ A, H.card = 4 → Aff H → t' = H.sum id := by
      intro H hH hHc hHa
      have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
      rcases tree H hH hHc hHa b0 hb0 with h | h
      · exact form_top (by rw [hHc]; exact h)
      · have := form_parity hp h; have := oB b0 hb0; omega
    exact hne ((key D hD hDc hDa).symm.trans (key E hE hEc hEa))
  · have odd3 : ∀ b ∈ B, ∀ H ⊆ A, H.card = 4 → Aff H → Form H 3 (t' - b) := by
      intro b hb H hH hHc hHa
      have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
      rcases tree H hH hHc hHa b hb with h | h
      · have := form_parity hp h; omega
      · exact h
    rcases (show 6 ≤ A.card ∨ A.card = 5 by omega) with hA | hA
    · exact K1 fA hA (v := t' - b0) (fun H hH hHc hHa => odd3 b0 hb0 H hH hHc hHa)
    · have := K1p fA hA (V := B.image (fun b => t' - b)) (fun v hv H hH hHc hHa => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
        exact odd3 b hb H hH hHc hHa)
      rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
      omega

theorem weakFromRectangle (rect : Rectangle) : WeakBeta := by
  intro X P U hX h10 h17 hU4 hU7 hfreeP hcls hP
  have cap := card_le_13_of_free6 hX
  rcases P.eq_empty_or_nonempty with hPe | ⟨p0, hp0⟩
  · rw [hPe, card_empty]; omega
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, -⟩ := hfree 5 hX
  have hs0 : s ≠ 0 := hs.ne'
  have opt3 : ∀ G ⊆ X, G.card = 5 → Aff G → ∀ v, Form G (-2) v → s ∣ v + 2 * r := by
    intro G hG hGc hGa v hv
    obtain ⟨G', -, rfl⟩ := subset_image_aff (hXAB ▸ hG)
    obtain ⟨z, hz, -⟩ := (form_image_aff hs0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have hD3 : ∀ p ∈ P, ∀ u ∈ U, s ∣ p + u + 2 * r := by
    intro p hp u hu
    by_contra hn
    refine noCommonFour9 hX (by omega) (t := u - p) (fun G hG hGc hGa => ?_)
    rcases hP p hp u hu G hG hGc hGa with h | h
    · exact h
    · exact absurd (opt3 G hG hGc hGa _ h) hn
  obtain ⟨u0, hu0⟩ : U.Nonempty := card_pos.mp (by omega)
  have hsh : ∀ u ∈ U, s ∣ u - u0 := by
    intro u hu
    have := dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
    rwa [show p0 + u + 2 * r - (p0 + u0 + 2 * r) = u - u0 by ring] at this
  have hdiv : ∀ x : ℤ, s ∣ x → s * (x / s) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := P.image (fun p => (p + u0 + 2 * r) / s) with hTdef
  set D := U.image (fun u => (u - u0) / s) with hDdef
  have hTc : T.card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := hdiv _ (hD3 p hp u0 hu0)
    have h2 := hdiv _ (hD3 p' hp' u0 hu0)
    rw [he] at h1
    linarith
  have hDc : D.card = U.card := by
    refine card_image_of_injOn (fun u hu u' hu' he => ?_)
    have h1 := hdiv _ (hsh u hu)
    have h2 := hdiv _ (hsh u' hu')
    rw [he] at h1
    linarith
  obtain ⟨κ, hκ, hκk⟩ := kappa_odd hs hXAB eA oB hAne hBne hu0 hcls
  have hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d) := by
    intro t ht d hd G' hG' hG'c hG'a
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hGX : G'.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG'
    have hGc : (G'.image (aff r s)).card = 5 := by rw [card_image_aff hs0, hG'c]
    have hGa : Aff (G'.image (aff r s)) := (aff_image_aff_iff hs0).mpr hG'a
    have ht' := hdiv _ (hD3 p hp u0 hu0)
    have hd' := hdiv _ (hsh u hu)
    rcases hP p hp u hu _ hGX hGc hGa with h | h
    ·
      obtain ⟨y, hy, hf⟩ := (form_image_aff hs0).mp h
      have hk : s ∣ 2 * u0 - 2 * r :=
        ⟨y + (p + u0 + 2 * r) / s - (u - u0) / s, by rw [mul_sub, mul_add, ht', hd']; linarith⟩
      have hk' := hκk hk
      right
      have : y = κ - (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, mul_sub, hk', ht', hd']; linarith)
      rwa [this] at hf
    ·
      obtain ⟨z, hz, hf⟩ := (form_image_aff hs0).mp h
      left
      have : z = (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, ht', hd']; linarith)
      rwa [this] at hf
  have htback : T.image (aff (-u0-2*r) s) = P := by
    rw [hTdef, image_image]
    have he : ∀ p ∈ P, aff (-u0-2*r) s ((p+u0+2*r)/s) = p := by
      intro p hp
      unfold aff
      rw [hdiv _ (hD3 p hp u0 hu0)]
      ring
    exact (image_congr (g := id) he).trans image_id
  have fT : Free 7 T := (free_image_iff hs0).mp (htback.symm ▸ hfreeP)
  have := rect eA oB fA hle (by omega) (by omega) (by omega) (by omega)
    (by omega) fT hκ hT
  omega

end Private963

-- RectangleProof
-- The W33 lemmas and the parity split in betaCount53 are due to @jleguina
-- (open-math-agents PR 67185). See Core963 for the original credits.
open Finset W33
namespace Private963

private lemma rect_m2 {H : Finset ℤ} (hH : H.card = 4) :
    ∃ M : Finset ℤ, M.card ≤ 10 ∧ ∀ w, Form H (-2) w → w ∈ M := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩ := finset_card_four_sorted hH
  refine ⟨{-(a+b), -(a+c), -(a+d), -(b+c), -(b+d), -(c+d),
    a-b-c-d, b-a-c-d, c-a-b-d, d-a-b-c}, ?_, ?_⟩
  · repeat apply le_trans (card_insert_le _ _) ∘ Nat.succ_le_succ
    simp
  · intro w hw
    simp only [mem_insert, mem_singleton]
    exact form4_m2 hab.ne (by omega) (by omega) hbc.ne (by omega) hcd.ne hw

-- A fixed pair d,z suffices when all the sums t+d are odd.
private lemma rect_odd {H I : Finset ℤ} {κ z d : ℤ}
    (hH : H.card = 4) (eH : ∀ x ∈ H, x % 2 = 0 % 2) (oz : z % 2 = 1)
    (ok : κ % 2 = 1) (o : ∀ t ∈ I, (t+d) % 2 = 1)
    (h : ∀ t ∈ I, Form (insert z H) (-2) (t+d) ∨ Form (insert z H) 4 (κ-t+d)) :
    I.card ≤ 21 := by
  obtain ⟨P,hP,mP⟩ := row_m1 hH
  obtain ⟨Q,hQ,mQ⟩ := row_m3 hH
  have hsub : I ⊆ insert (κ+d-H.sum id)
      (P.image (fun p => p-d-z) ∪ Q.image (fun q => q-d+z)) := by
    intro t ht
    have hx := o t ht
    rcases odd_core eH (by omega : z % 2 ≠ 0 % 2) hH hx (by omega : (κ-t+d) % 2 = 0)
        (h t ht) with (h1 | h3) | h4
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨t+d+z,mP _ h1,by omega⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨t+d-z,mQ _ (form_neg h3),by omega⟩))
    · exact mem_insert.mpr (Or.inl (by omega))
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hP) (card_image_le.trans hQ)))))

-- If t+d is even and misses F₋₂(H), then every z in B gives
-- t-d-κ+z in the negative of F₃(H). The set of such exceptions is small.
private lemma rect_even {H B I J : Finset ℤ} {κ : ℤ}
    (hH : H.card = 4) (eH : ∀ x ∈ H, x % 2 = 0 % 2)
    (oB : ∀ z ∈ B, z % 2 = 1) (hb : 0 < B.card) (ok : κ % 2 = 1)
    (e : ∀ t ∈ I, ∀ d ∈ J, (t+d) % 2 = 0)
    (h : ∀ t ∈ I, ∀ d ∈ J, ∀ z ∈ B,
      Form (insert z H) (-2) (t+d) ∨ Form (insert z H) 4 (κ-t+d)) :
    I.card + J.card ≤ 12 + (5 - B.card) ∨ I.card = 0 ∨ J.card = 0 := by
  obtain ⟨P,hP,mP⟩ := rect_m2 hH
  obtain ⟨Q,hQ,mQ⟩ := row_m3 hH
  let S := ((I ×ˢ J).image (fun p => p.1 - p.2 - κ)).filter (fun v => ∀ z ∈ B, v+z ∈ Q)
  have hs : S.card ≤ 5 - B.card := by
    have := trans_plain (T := S) (D := B) (P := Q) (fun v hv => (mem_filter.mp hv).2)
    omega
  have hcover : ∀ t ∈ I, ∀ d ∈ J, t+d ∈ P ∨ t-d-κ ∈ S := by
    intro t ht d hd
    by_cases hp : Form H (-2) (t+d)
    · exact Or.inl (mP _ hp)
    refine Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩,?_⟩)
    intro z hz
    have hx := e t ht d hd
    have oz := oB z hz
    apply mQ
    rw [show -(t-d-κ+z) = κ-t+d-z by omega]
    exact even_core eH (by omega) hH hx (by omega) hp (h t ht d hd z hz)
  have := trans_exc2 hcover
  omega

-- Use the two matching parity classes when both occur. If a class of D
-- is empty, the opposite class of T has size at most 13 when T is mixed.
private lemma rect_join {T D : Finset ℤ} {K : ℕ} (fT : Free 7 T)
    (h4 : 4 ≤ D.card) (h7 : D.card ≤ 7) (hk : K ≤ 8 + D.card) (hk' : 2*K ≤ 21 + D.card)
    (e : ∀ I ⊆ T, ∀ J ⊆ D, (∀ t ∈ I, ∀ d ∈ J, (t+d) % 2 = 0) →
      I.card + J.card ≤ K ∨ I.card = 0 ∨ J.card = 0)
    (o : ∀ I ⊆ T, ∀ d ∈ D, (∀ t ∈ I, (t+d) % 2 = 1) → I.card ≤ 21) :
    T.card ≤ 21 := by
  let T0 := T.filter (fun t => t % 2 = 0)
  let T1 := T.filter (fun t => ¬ t % 2 = 0)
  let D0 := D.filter (fun d => d % 2 = 0)
  let D1 := D.filter (fun d => ¬ d % 2 = 0)
  have sT : T0.card + T1.card = T.card := card_filter_add_card_filter_not _
  have sD : D0.card + D1.card = D.card := card_filter_add_card_filter_not _
  have s0 : T0 ⊆ T := filter_subset _ _
  have s1 : T1 ⊆ T := filter_subset _ _
  have h0 : ∀ t ∈ T0, t % 2 = 0 := fun t ht => (mem_filter.mp ht).2
  have h1 : ∀ t ∈ T1, t % 2 = 1 := by
    intro t ht
    have ht' : ¬ t % 2 = 0 := (mem_filter.mp ht).2
    omega
  have g0 := e T0 s0 D0 (filter_subset _ _) (fun t ht d hd => by
    have := h0 t ht
    have : d % 2 = 0 := (mem_filter.mp hd).2
    omega)
  have g1 := e T1 s1 D1 (filter_subset _ _) (fun t ht d hd => by
    have := h1 t ht
    have : ¬ d % 2 = 0 := (mem_filter.mp hd).2
    omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
  by_cases ht0 : T0.card = 0
  · by_cases he : d % 2 = 0
    · have := o T1 s1 d hd (fun t ht => by have := h1 t ht; omega)
      omega
    · have : 0 < D1.card := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,he⟩⟩
      omega
  by_cases ht1 : T1.card = 0
  · by_cases he : d % 2 = 0
    · have : 0 < D0.card := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,he⟩⟩
      omega
    · have := o T0 s0 d hd (fun t ht => by have := h0 t ht; omega)
      omega
  have c0 : T0.card ≤ 13 := card_le_13_of_free6
    (child_free (q := 1) (r := 0) (by norm_num) s0 s1 h0 h1 (card_pos.mp (by omega)) fT)
  have c1 : T1.card ≤ 13 := card_le_13_of_free6
    (child_free' (q := 1) (r := 0) (by norm_num) s0 s1 h0 h1 (card_pos.mp (by omega)) fT)
  omega

theorem rectangle : Rectangle := by
  intro A B T D eA oB fA hle h10 _h13 h17 h4 h7 fT κ ok h
  have hA := card_le_seven_of_free5 fA
  have hb : 0 < B.card := by omega
  obtain ⟨H, hHA, hH, hAff⟩ := exists_aff_four (show 5 ≤ A.card by omega)
  have eH : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => eA x (hHA hx)
  have hrow : ∀ t ∈ T, ∀ d ∈ D, ∀ z ∈ B,
      Form (insert z H) (-2) (t+d) ∨ Form (insert z H) 4 (κ-t+d) := by
    intro t ht d hd z hz
    obtain ⟨hn, ha⟩ := aff_insert_parity (a := z) eH (by have := oB z hz; omega) hAff
    exact h t ht d hd _ (insert_subset (mem_union_right _ hz) (hHA.trans subset_union_left))
      (by rw [card_insert_of_notMem hn, hH]) ha
  refine rect_join (K := 12 + (5 - B.card)) fT h4 h7 (by omega) (by omega) ?_ ?_
  · intro I hI J hJ e
    exact rect_even hH eH oB hb ok e (fun t ht d hd => hrow t (hI ht) d (hJ hd))
  · intro I hI d hd o
    obtain ⟨z,hz⟩ := card_pos.mp hb
    exact rect_odd hH eH (oB z hz) ok o (fun t ht => hrow t (hI ht) d hd z hz)

end Private963

-- SmallProof
open Finset W33
namespace Private963

-- A form of index -3 on five points either subtracts a triple from zero
-- or adds a single point and subtracts the other four.
lemma card_le_15_of_form_m3 {G V : Finset ℤ} (hG : G.card = 5)
    (hV : ∀ v ∈ V, Form G (-3) v) : V.card ≤ 15 := by
  let M := (G.powersetCard 3).image (fun S => -(S.sum id))
  let N := G.image (fun x => 2 * x - G.sum id)
  have hm : M.card ≤ 10 := by
    refine card_image_le.trans ?_
    rw [card_powersetCard, hG]
    decide
  have hn : N.card ≤ 5 := card_image_le.trans hG.le
  have hsub : V ⊆ M ∪ N := by
    intro v hv
    obtain ⟨T, hT, S, hS, hd, hc, rfl⟩ := hV v hv
    have hb := card_le_card (union_subset hT hS)
    rw [card_union_of_disjoint hd] at hb
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with h0 | h1
    · have hs : S.card = 3 := by omega
      exact mem_union_left _ (mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨hS, hs⟩,
        by simp [card_eq_zero.mp h0]⟩)
    · have he : T ∪ S = G :=
        eq_of_subset_of_card_le (union_subset hT hS) (by rw [card_union_of_disjoint hd]; omega)
      have hsum : G.sum id = T.sum id + S.sum id := he ▸ sum_union hd
      obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      refine mem_union_right _ (mem_image.mpr ⟨x, hT (mem_singleton_self _), ?_⟩)
      rw [hsum, sum_singleton, id_eq]
      ring
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

private lemma oddTargets {W : Finset ℤ} (h : Free 7 W)
    (he : (W.filter (fun w => w % 2 = 0)).Nonempty) :
    (W.filter (fun w => ¬ w % 2 = 0)).card ≤ 13 := by
  obtain ⟨x, hx⟩ := he
  obtain ⟨hxW, hxe⟩ := mem_filter.mp hx
  apply card_le_13_of_free6
  intro G hG hGc hGa
  have hp : ∀ g ∈ G, g % 2 = (1 : ℤ) % 2 := by
    intro g hg
    have := (mem_filter.mp (hG hg)).2
    omega
  obtain ⟨hxG, hXa⟩ := aff_insert_parity (a := x) hp (by omega) hGa
  exact h (insert x G) (insert_subset hxW (hG.trans (filter_subset _ _)))
    (by rw [card_insert_of_notMem hxG, hGc]) hXa

-- Adapted from @jleguina's W33.L53, open-math-agents PR 67185.
-- The normalization and parity split follow that proof. The estimates below
-- use Free 7 on the target set and WeakBeta in place of the larger threshold.
theorem smallFromBeta (beta : WeakBeta) : SmallChild := by
  intro X P hX h17 _ hPf hP
  obtain ⟨Y0, Y1, r, s, hs, e0, o1, hY0ne, hY1ne, hle, hcard, hXY, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨f0, f1⟩ := hfree 6 hX
  have c0 := card_le_13_of_free6 f0
  have c1 := card_le_13_of_free6 f1
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨D0, hD0, hD0c, hD0a⟩ := exists_aff_six (by omega : 14 ≤ X.card)
  have hres : ∀ q ∈ P, s ∣ q + 3 * r := by
    intro q hq
    obtain ⟨D0', -, rfl⟩ := subset_image_aff (hXY ▸ hD0)
    obtain ⟨w, hw, -⟩ := (form_image_aff hs0).mp (hP q hq _ hD0 hD0c hD0a)
    exact ⟨w, by rw [hw]; ring⟩
  have key : ∀ q ∈ P, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) ((q + 3 * r) / s) := by
    intro q hq D hD hDc hDa
    have hDX : D.image (aff r s) ⊆ X := by rw [hXY]; exact image_subset_image hD
    obtain ⟨w, hw, hf⟩ := (form_image_aff hs0).mp
      (hP q hq _ hDX (by rw [card_image_aff hs0, hDc]) ((aff_image_aff_iff hs0).mpr hDa))
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have : w = (q + 3 * r) / s := mul_left_cancel₀ hs0 (by linarith)
    rwa [← this]
  set W := P.image (fun q => (q + 3 * r) / s) with hWdef
  have hWc : W.card = P.card := by
    refine card_image_of_injOn (fun q hq q' hq' he => ?_)
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have h2 := Int.mul_ediv_cancel' (hres q' hq')
    rw [he] at h1
    linarith
  have hWf : Free 7 W := by
    apply (free_image_iff (r := -3 * r) hs0).mp
    apply hPf.mono
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    rw [aff, Int.mul_ediv_cancel' (hres q hq), show -3 * r + (q + 3 * r) = q by ring]
    exact hq
  have hW : ∀ w ∈ W, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) w := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    exact key q hq
  have hpar0 : ∀ G ⊆ Y0, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => by
    have := e0 x (hG hx); omega
  have hpar1 : ∀ G ⊆ Y1, ∀ x ∈ G, x % 2 = 1 % 2 := fun G hG x hx => by
    have := o1 x (hG hx); omega
  have tree0 : ∀ w ∈ W, ∀ G ⊆ Y0, G.card = 5 → Aff G → ∀ y ∈ Y1,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar0 G hG) (by have := o1 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_right _ hy) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have tree1 : ∀ w ∈ W, ∀ G ⊆ Y1, G.card = 5 → Aff G → ∀ y ∈ Y0,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar1 G hG) (by have := e0 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_left _ hy) (hG.trans subset_union_right))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hWe : ∀ w ∈ W.filter (fun w => w % 2 = 0), ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwe⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY1ne
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
  have hWo1 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ G ⊆ Y1, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY0ne
    rcases tree1 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
  have hWo0 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ y ∈ Y1, ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G 4 (y - w) ∨ Form G (-2) (w + y) := by
    intro w hw y hy G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · have := form_parity (hpar0 G hG) h; omega
    · left
      have h' := form_neg h
      rwa [show -(-4 : ℤ) = 4 by norm_num, show -(w - y) = y - w by ring] at h'
    · right; exact h
  have hcls : ∀ s' : ℤ, 0 < s' → ∀ x ∈ Y0, ∀ y ∈ Y0, s' ∣ y - x → ((y - x) / s') % 2 = 1 →
      ∀ u ∈ Y1, ¬ s' ∣ u - x := by
    intro s' hs' x hx y hy hxy hodd u hu hux
    obtain ⟨m, hm⟩ := hxy
    rw [hm, Int.mul_ediv_cancel_left _ hs'.ne'] at hodd
    have hev : (s' * m) % 2 = 0 := by rw [← hm]; have := e0 x hx; have := e0 y hy; omega
    have hs2 : s' % 2 = 0 := by rw [Int.mul_emod, hodd] at hev; omega
    obtain ⟨k, hk⟩ := hux
    have hk2 : (s' * k) % 2 = 0 := by rw [Int.mul_emod, hs2]; simp
    rw [← hk] at hk2
    have := e0 x hx; have := o1 u hu; omega
  have hsplit := card_filter_add_card_filter_not (s := W) (fun w => w % 2 = 0)
  have te := CL_tau f0 (by omega : 9 ≤ Y0.card) hWe
  have ec := te.1
  by_cases he : (W.filter (fun w => w % 2 = 0)).Nonempty
  · have oc := oddTargets hWf he
    omega
  have he0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  by_cases h8 : 8 ≤ Y1.card
  · obtain ⟨G, hG, hGc, hGa⟩ := exists_aff_five h8
    have oc := card_le_15_of_form_m3 hGc (fun w hw => hWo1 w hw G hG hGc hGa)
    omega
  have oc := beta f0 (by omega) (by omega : 17 ≤ Y0.card + Y1.card)
    (by omega) (by omega) (hWf.mono (filter_subset (fun w => ¬ w % 2 = 0) W)) hcls hWo0
  omega

end Private963

-- SplitProof
open Finset W33
namespace Private963

-- Use the sign convention and normalization in @jleguina's W33.L53 (PR 67185).
-- For each target y, transfer_forms gives y = -3*r + s*w with w integral.
private theorem splitTargets {R Y Z : Finset ℤ} {r s : ℤ} (hs : s ≠ 0)
    (hR : R = Z.image (aff r s)) (hY : Free 7 Y) (hc : Common 7 (-3) R Y)
    (hZ : ∃ D ⊆ Z, D.card = 7 ∧ Aff D) :
    ∃ T : Finset ℤ, T.card = Y.card ∧ Free 7 T ∧ Common 7 (-3) Z T := by
  obtain ⟨D, hD, hDc, hDa⟩ := hZ
  have move := fun y hy => transfer_forms hs hR (hc y hy) hD hDc hDa
  choose! f heq hform using move
  let T := Y.image f
  have back : T.image (aff (-3 * r) s) = Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
      exact (show aff (-3 * r) s (f z) = z from (heq z hz).symm).symm ▸ hz
    · intro hy
      exact mem_image.mpr ⟨f y, mem_image_of_mem f hy, (heq y hy).symm⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [← back, card_image_aff hs]
  · exact (free_image_iff hs).mp (back.symm ▸ hY)
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact hform y hy

-- A target of the child's parity cannot use the singleton from the other child.
private theorem splitChild {Z T A U : Finset ℤ} {x c : ℤ}
    (common : Common 7 (-3) Z T) (sub : A ⊆ Z) (hx : x ∈ Z) (px : x % 2 ≠ c % 2)
    (pa : ∀ y ∈ A, y % 2 = c % 2) (ut : U ⊆ T) (pu : ∀ y ∈ U, y % 2 = c % 2) :
    Common 6 (-3) A U := by
  intro t ht D hD hDc hDa
  have pd : ∀ y ∈ D, y % 2 = c % 2 := fun y hy => pa y (hD hy)
  have pt := pu t ht
  obtain ⟨hnot, haff⟩ := aff_insert_parity pd px hDa
  rcases (form_insert hnot).mp (common t (ut ht) (insert x D)
    (insert_subset hx (hD.trans sub)) (by rw [card_insert_of_notMem hnot, hDc]) haff) with
    h | h | h
  · exact h
  · have := form_parity pd h
    omega
  · have := form_parity pd h
    omega

theorem splitFromSmall (aff25 : Affine25) (small : SmallChild) : SplitBound := by
  intro R Y fR hR fY common
  have cap : ∀ X : Finset ℤ, Free 7 X → X.card ≤ 24 := by
    intro X hf
    by_contra h
    obtain ⟨D, hD, hDc, hDa⟩ := aff25 X (by omega)
    exact hf D hD hDc hDa
  by_contra hlarge
  have cY := cap Y fY
  have cR : 41 ≤ R.card := by omega
  obtain ⟨A, B, r, s, hs, evenA, oddB, ⟨a, ha⟩, ⟨b, hb⟩, hle, hcard, hImage, children⟩ :=
    normal_form (by omega : 2 ≤ R.card)
  obtain ⟨fA, fB⟩ := children 7 fR
  have cA := cap A fA
  have cAB : (A ∪ B).card = R.card := by rw [hImage, card_image_aff hs.ne']
  obtain ⟨T, hT, fT, comT⟩ := splitTargets hs.ne' hImage fY common
    (aff25 (A ∪ B) (by omega))
  let U := T.filter (fun t => t % 2 = 0)
  let V := T.filter (fun t => ¬ t % 2 = 0)
  have cUV : U.card + V.card = T.card := card_filter_add_card_filter_not _
  have evenU : ∀ t ∈ U, t % 2 = 0 := fun _ ht => (mem_filter.mp ht).2
  have oddV : ∀ t ∈ V, t % 2 = 1 := by
    intro t ht
    have := (mem_filter.mp ht).2
    omega
  have comU : Common 6 (-3) A U := splitChild (c := 0) comT subset_union_left
    (mem_union_right _ hb) (by have := oddB b hb; omega) evenA (filter_subset _ _) evenU
  have comV : Common 6 (-3) B V := splitChild (c := 1) comT subset_union_right
    (mem_union_left _ ha) (by have := evenA a ha; omega) oddB (filter_subset _ _) oddV
  have left := L53 fA (by omega) comU
  by_cases big : 20 ≤ B.card
  · have right := L53 fB big comV
    omega
  rcases U.eq_empty_or_nonempty with hU | ⟨u, hu⟩
  · have cV := small B V fB (by omega) (by omega) (fT.mono (filter_subset _ _)) comV
    rw [hU, card_empty] at cUV
    omega
  · have fV : Free 6 V := by
      intro D hD hDc hDa
      have pd : ∀ y ∈ D, y % 2 = 1 % 2 := fun y hy => oddV y (hD hy)
      obtain ⟨hnot, haff⟩ := aff_insert_parity (a := u) pd (by have := evenU u hu; omega) hDa
      exact fT (insert u D) (insert_subset (mem_filter.mp hu).1 (hD.trans (filter_subset _ _)))
        (by rw [card_insert_of_notMem hnot, hDc]) haff
    have cV := card_le_13_of_free6 fV
    omega


end Private963

-- Split963
namespace Private963

theorem smallChild : SmallChild := smallFromBeta (weakFromRectangle rectangle)
theorem splitBound : SplitBound := splitFromSmall affine25 smallChild

end Private963

-- CommonProof
-- W33 is due to @jleguina (open-math-agents PR 67185), with results of
-- @dasante78 (PR 11523) as credited in Core963. The split below follows
-- W33.L55. WeakProof adapts W33.noT4_10 to a child of size nine.
open Finset W33
namespace Private963

private theorem capSeven (aff25 : Affine25) {X : Finset ℤ} (hf : Free 7 X) : X.card ≤ 24 := by
  by_contra h
  obtain ⟨D, hD, hDc, hDa⟩ := aff25 X (by omega)
  exact hf D hD hDc hDa

-- Two distinct choices of the last point produce different totals.
private theorem varyingTotal {X : Finset ℤ} {k : ℕ} {t : ℤ} (h2 : 2 ≤ X.card)
    (hf : Free (k+1+1) X)
    (pick : ∀ A : Finset ℤ, X.card ≤ A.card + A.card → ∃ G ⊆ A, G.card = k ∧ Aff G)
    (cap : ∀ A : Finset ℤ, Free (k+1) A → A.card + 2 ≤ X.card)
    (ht : ∀ D ⊆ X, D.card = k+1 → Aff D → t = D.sum id) : False := by
  obtain ⟨A, B, q, r, hq, hA, hB, hd, hu, _, hn, hle, eA, oB⟩ := two_adic_split h2
  have hab : A.card + B.card = X.card := by rw [← card_union_of_disjoint hd, hu]
  have hcap := cap A (child_free hq hA hB eA oB hn hf)
  obtain ⟨G, hG, hGc, hGa⟩ := pick A (by omega)
  have key : ∀ b ∈ B, t = b + G.sum id := by
    intro b hb
    obtain ⟨hnot, ha⟩ := aff_insert_of_split hq (fun x hx => eA x (hG hx)) (oB b hb) hGa
    have he := ht (insert b G) (insert_subset (hB hb) (hG.trans hA))
      (by rw [card_insert_of_notMem hnot, hGc]) ha
    rwa [sum_insert hnot] at he
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < B.card)
  exact hne (add_right_cancel ((key x hx).symm.trans (key y hy)))

theorem noTotal (aff25 : Affine25) : NoTotal := by
  intro R fR hR t ht
  refine varyingTotal (k := 6) (t := -t) (by omega) fR
    (fun A h => exists_aff_six (by omega)) (fun A fA => by have := capSeven aff25 fA; omega) ?_
  intro D hD hDc hDa
  apply form_top
  rw [hDc]
  exact form_neg (ht t (mem_singleton_self _) D hD hDc hDa)

private theorem noCommonFive17 {E : Finset ℤ} (hE : Free 7 E) (hc : 17 ≤ E.card) {t : ℤ}
    (ht : ∀ D ⊆ E, D.card = 6 → Aff D → Form D 5 t) : False := by
  obtain ⟨C, Z, r, s, hs, eC, oZ, _, ⟨z, hz⟩, hle, he, hEZ, children⟩ :=
    normal_form (by omega : 2 ≤ E.card)
  have fC := (children 6 hE).1
  obtain ⟨H, hH, hHc, hHa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  have ep : ∀ G ⊆ C, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => eC x (hG hx)
  have zp : z % 2 ≠ 0 % 2 := by have := oZ z hz; omega
  obtain ⟨hn, ha⟩ := aff_insert_parity (ep H hH) zp hHa
  obtain ⟨w, -, hw⟩ := transfer_forms hs.ne' hEZ ht (H0 := insert z H)
    (insert_subset (mem_union_right _ hz) (hH.trans subset_union_left))
    (by rw [card_insert_of_notMem hn, hHc]) ha
  have tree : ∀ G ⊆ C, G.card = 5 → Aff G → Form G 5 w ∨ Form G 4 (w-z) := by
    intro G hG hGc hGa
    obtain ⟨hn', ha'⟩ := aff_insert_parity (ep G hG) zp hGa
    have h := hw (insert z G) (insert_subset (mem_union_right _ hz) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hn', hGc]) ha'
    rcases (form_insert hn').mp h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := form_card_le h
      rw [hGc] at this
      norm_num at this
  rcases Int.emod_two_eq_zero_or_one w with heven | hodd
  · refine varyingTotal (k := 4) (t := w) (by omega) fC
      (fun A h => exists_aff_four (by omega))
      (fun A fA => by have := card_le_seven_of_free5 fA; omega) ?_
    intro G hG hGc hGa
    rcases tree G hG hGc hGa with h | h
    · exact form_top (by rw [hGc]; exact h)
    · have := form_parity (ep G hG) h
      omega
  · apply noCommonFour9 fC (by omega) (t := w-z)
    intro G hG hGc hGa
    rcases tree G hG hGc hGa with h | h
    · have := form_parity (ep G hG) h
      omega
    · exact h

-- Every form of weight three on five points is the total minus two entries.
-- Repetition is allowed when one coefficient is negative.
private theorem form3cover {G : Finset ℤ} (hc : G.card = 5) {v : ℤ} (hf : Form G 3 v) :
    -v ∈ (G ×ˢ G).image (fun xy => xy.1 + xy.2 - G.sum id) := by
  obtain ⟨T, hT, S, hS, hd, hcnt, hv⟩ := hf
  have hle : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset hT hS)
  have hcard := card_sdiff_of_subset hT
  have he := sum_sdiff hT (f := id)
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
  · rw [card_eq_zero.mp h0, sum_empty] at hv
    obtain ⟨x, y, hxy, h⟩ := card_eq_two.mp (by omega : (G \ T).card = 2)
    have hx : x ∈ G := (mem_sdiff.mp (by rw [h]; simp : x ∈ G \ T)).1
    have hy : y ∈ G := (mem_sdiff.mp (by rw [h]; simp : y ∈ G \ T)).1
    rw [h, sum_insert (by simpa using hxy), sum_singleton] at he
    simp only [id_eq] at he hv ⊢
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, by dsimp; omega⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp (by omega : (G \ T).card = 1)
    obtain ⟨y, rfl⟩ := card_eq_one.mp h1
    rw [hx, sum_singleton] at he
    rw [sum_singleton] at hv
    simp only [id_eq] at he hv ⊢
    have hx' : x ∈ G := (mem_sdiff.mp (by rw [hx]; simp : x ∈ G \ T)).1
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx', hS (mem_singleton_self y)⟩, by dsimp; omega⟩

private theorem countContradiction {p z c q : ℕ}
    (h1 : 33 ≤ c+z+p) (h2 : c+z ≤ 24) (h3 : 17 ≤ c+z)
    (h4 : z ≤ c) (h5 : c ≤ 13) (h6 : q+c ≤ 16)
    (h7 : p*z ≤ 25+q*z+z) : False := by
  have hz : 4 ≤ z := by omega
  have hz' : z ≤ 12 := by omega
  have h8 : (q+17)*z ≤ (p+z)*z := Nat.mul_le_mul_right z (by omega)
  have h9 : z*z + 48 ≤ 16*z := by
    nlinarith [Nat.mul_le_mul_right (12-z) hz, Nat.sub_add_cancel hz']
  nlinarith

-- A difference with two representations must work on every five-set,
-- because the two corresponding sums cannot both equal its total.
private theorem countPairs {C Z P : Finset ℤ} (fC : Free 6 C)
    (h1 : 33 ≤ C.card + Z.card + P.card) (h2 : C.card + Z.card ≤ 24)
    (h3 : 17 ≤ C.card + Z.card) (h4 : Z.card ≤ C.card)
    (tree : ∀ w ∈ P, ∀ z ∈ Z, ∀ H ⊆ C, H.card = 5 → Aff H →
      Form H 3 (w-z) ∨ w+z = H.sum id) : False := by
  classical
  have hc : 9 ≤ C.card := by omega
  obtain ⟨G, hG, hGc, hGa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  let D := P ×ˢ Z
  let δ (x : ℤ × ℤ) := x.2 - x.1
  let Q := (D.image δ).filter (TauC C)
  have cq := (CL_tau fC hc (P := Q) (fun y hy => (mem_filter.mp hy).2)).1
  let U := D.filter (fun x => ¬ TauC C (δ x) ∧ x.1 + x.2 ≠ G.sum id)
  have hU : U.card ≤ 25 := by
    have hi : Set.InjOn δ U := by
      rintro ⟨w,z⟩ hx ⟨w',z'⟩ hy he
      obtain ⟨hx, hn, _⟩ := mem_filter.mp hx
      obtain ⟨hw, hz⟩ := mem_product.mp hx
      obtain ⟨hw', hz'⟩ := mem_product.mp (mem_filter.mp hy).1
      dsimp only [δ] at he hn
      by_contra hne
      apply hn
      intro H hH hHc hHa
      rcases tree w hw z hz H hH hHc hHa with h | h
      · simpa using form_neg h
      rcases tree w' hw' z' hz' H hH hHc hHa with h' | h'
      · rw [he]
        simpa using form_neg h'
      exact (hne (Prod.ext (by dsimp; omega) (by dsimp; omega))).elim
    have hsub : U.image δ ⊆ (G ×ˢ G).image (fun xy => xy.1 + xy.2 - G.sum id) := by
      intro y hy
      obtain ⟨⟨w,z⟩, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hx, _, hne⟩ := mem_filter.mp hx
      obtain ⟨hw, hz⟩ := mem_product.mp hx
      have h := (tree w hw z hz G hG hGc hGa).resolve_right hne
      simpa [δ] using form3cover hGc h
    rw [← card_image_of_injOn hi]
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product, hGc]))
  let V := (Q ×ˢ Z).image (fun yz => (yz.2 - yz.1, yz.2))
  let W := Z.image (fun z => (G.sum id - z, z))
  have hsub : D ⊆ U ∪ V ∪ W := by
    rintro ⟨w,z⟩ hx
    obtain ⟨hw, hz⟩ := mem_product.mp hx
    by_cases hq : TauC C (δ (w,z))
    · have hy : δ (w,z) ∈ Q := mem_filter.mpr ⟨mem_image_of_mem δ hx, hq⟩
      apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨(δ (w,z),z), mem_product.mpr ⟨hy,hz⟩, by simp [δ]⟩
    by_cases he : w+z = G.sum id
    · exact mem_union_right _ (mem_image.mpr ⟨z,hz,by rw [← he]; simp⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hq,he⟩))
  have hv : V.card ≤ Q.card*Z.card := card_image_le.trans (by rw [card_product])
  have hw : W.card ≤ Z.card := card_image_le
  have hb := (card_le_card hsub).trans (card_union_le (U ∪ V) W)
  have hu := card_union_le U V
  rw [show D.card = P.card*Z.card from card_product _ _] at hb
  exact countContradiction h1 h2 h3 h4 (card_le_13_of_free6 fC) cq (by omega)

-- An even normalized target cannot use the point z. Vary z to avoid
-- the single exceptional equality before applying noCommonFour9.
private theorem regularTarget {C Z : Finset ℤ} {r s p t : ℤ}
    (hs : s ≠ 0) (hsp : s % 2 = 0) (hr : r % 2 = 0) (hp : p % 2 = 1)
    (eC : ∀ x ∈ C, x % 2 = 0) (oZ : ∀ z ∈ Z, z % 2 = 1)
    (fC : Free 6 C) (hC : 9 ≤ C.card) (hZ : 2 ≤ Z.card)
    (raw : ∀ H ⊆ C, H.card = 5 → Aff H → ∀ z ∈ Z,
      (∃ w, t-p = 4*r + s*w ∧ Form (insert z H) 4 w) ∨ t+p = 6*r + s*(z+H.sum id)) :
    ∃ w, t-p = 4*r + s*w ∧ ∀ z ∈ Z, ∀ H ⊆ C, H.card = 5 → Aff H →
      Form H 3 (w-z) ∨ w+z = H.sum id := by
  have someZ : ∀ H : Finset ℤ, ∃ z ∈ Z, t+p ≠ 6*r + s*(z+H.sum id) := by
    intro H
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < Z.card)
    by_cases h : t+p = 6*r + s*(x+H.sum id)
    · exact ⟨y, hy, fun e => hne (add_right_cancel
        (mul_left_cancel₀ hs (add_left_cancel (h.symm.trans e))))⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨G, hG, hGc, hGa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  obtain ⟨z0, hz0, hne⟩ := someZ G
  obtain ⟨w, hw, _⟩ := (raw G hG hGc hGa z0 hz0).resolve_right hne
  have tree : ∀ H ⊆ C, H.card = 5 → Aff H → ∀ z ∈ Z, t+p ≠ 6*r + s*(z+H.sum id) →
      Form H 4 w ∨ Form H 3 (w-z) ∨ Form H 5 (w+z) := by
    intro H hH hHc hHa z hz hne'
    obtain ⟨w', hw', h⟩ := (raw H hH hHc hHa z hz).resolve_right hne'
    have he : w' = w := mul_left_cancel₀ hs (add_left_cancel (hw'.symm.trans hw))
    subst w'
    have hn : z ∉ H := fun h => by have := eC z (hH h); have := oZ z hz; omega
    exact (form_insert hn).mp h
  have ep : ∀ H ⊆ C, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => eC x (hH hx)
  have odd : w % 2 = 1 := by
    by_contra hodd
    refine noCommonFour9 fC hC (t := w) ?_
    intro H hH hHc hHa
    obtain ⟨z, hz, hne'⟩ := someZ H
    have := oZ z hz
    rcases tree H hH hHc hHa z hz hne' with h | h | h
    · exact h
    · have := form_parity (ep H hH) h; omega
    · have := form_parity (ep H hH) h; omega
  refine ⟨w, hw, ?_⟩
  intro z hz H hH hHc hHa
  have hexc : t+p ≠ 6*r + s*(z+H.sum id) := by
    intro he
    have hsum := subset_sum_congr (q := 2) (r := 0) hH (fun x hx => eC x hx)
    have hpar : H.sum id % 2 = 0 := by simpa only [Int.ModEq, mul_zero, Int.zero_emod] using hsum
    have := oZ z hz
    obtain ⟨k, hk⟩ : ∃ k, z+H.sum id - w = 2*k := ⟨(z+H.sum id-w)/2, by omega⟩
    have he' : 2*p = 2*(r + s*k) := by
      linear_combination he - hw + s * hk
    have heven : (s*k) % 2 = 0 := by rw [Int.mul_emod, hsp]; simp
    omega
  rcases tree H hH hHc hHa z hz hexc with h | h | h
  · have := form_parity (ep H hH) h; omega
  · exact Or.inl h
  · exact Or.inr (form_top (by rw [hHc]; exact h))

private theorem oddCase {E B : Finset ℤ} {t : ℤ} (eE : ∀ x ∈ E, x % 2 = 0)
    (oB : ∀ p ∈ B, p % 2 = 1) (fE : Free 7 E) (h17 : 17 ≤ E.card)
    (h24 : E.card ≤ 24) (h33 : 33 ≤ E.card + B.card)
    (tree : ∀ p ∈ B, ∀ D ⊆ E, D.card = 6 → Aff D → Form D 4 (t-p) ∨ t+p = D.sum id) :
    False := by
  obtain ⟨C, Z, r, s, hs, eC, oZ, ⟨c, hc⟩, ⟨z, hz⟩, hle, hcard, hEZ, children⟩ :=
    normal_form (by omega : 2 ≤ E.card)
  have fC := (children 6 fE).1
  have cap := card_le_13_of_free6 fC
  have ec := eE (aff r s c) (by rw [hEZ]; exact mem_image_of_mem _ (mem_union_left _ hc))
  have ez := eE (aff r s z) (by rw [hEZ]; exact mem_image_of_mem _ (mem_union_right _ hz))
  rw [aff, Int.add_emod, Int.mul_emod, eC c hc] at ec
  rw [aff, Int.add_emod, Int.mul_emod, oZ z hz] at ez
  simp only [mul_zero, mul_one] at ec ez
  have hr : r % 2 = 0 := by omega
  have hsp : s % 2 = 0 := by omega
  have key : ∀ p ∈ B, ∃ w, t-p = 4*r + s*w ∧ ∀ z ∈ Z, ∀ H ⊆ C, H.card = 5 → Aff H →
      Form H 3 (w-z) ∨ w+z = H.sum id := by
    intro p hp
    apply regularTarget hs.ne' hsp hr (oB p hp) eC oZ fC (by omega) (by omega)
    intro H hH hHc hHa y hy
    obtain ⟨hn, ha⟩ := aff_insert_parity (a := y) (c := 0)
      (fun x hx => eC x (hH hx)) (by have := oZ y hy; omega) hHa
    have hsub : insert y H ⊆ C ∪ Z := insert_subset (mem_union_right _ hy) (hH.trans subset_union_left)
    have hsize : (insert y H).card = 6 := by rw [card_insert_of_notMem hn, hHc]
    have hh := tree p hp ((insert y H).image (aff r s))
      (by rw [hEZ]; exact image_subset_image hsub) (by rw [card_image_aff hs.ne', hsize])
      ((aff_image_aff_iff hs.ne').mpr ha)
    rcases hh with h | h
    · exact Or.inl ((form_image_aff hs.ne').mp h)
    · right
      rw [sum_image_aff hs.ne', hsize, sum_insert hn] at h
      exact h
  choose! w hw hpair using key
  have hinj : Set.InjOn w B := by
    intro p hp q hq he
    have h := hw p hp
    rw [he] at h
    exact sub_right_inj.mp (h.trans (hw q hq).symm)
  refine countPairs (P := B.image w) (Z := Z) fC
    (by rw [card_image_of_injOn hinj]; omega) (by omega) (by omega) hle ?_
  intro u hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  exact hpair p hp

theorem noFive (aff25 : Affine25) : NoFive := by
  intro R fR hR t ht
  obtain ⟨E, B, r, s, hs, eE, oB, _, ⟨b, hb⟩, hle, hcard, hRE, children⟩ :=
    normal_form (by omega : 2 ≤ R.card)
  have fE := (children 7 fR).1
  have hcap := capSeven aff25 fE
  have hsize : (E ∪ B).card = R.card := by rw [hRE, card_image_aff hs.ne']
  obtain ⟨D, hD, hDc, hDa⟩ := aff25 (E ∪ B) (by omega)
  obtain ⟨v, -, hv⟩ := transfer_forms hs.ne' hRE (ht t (mem_singleton_self _)) hD hDc hDa
  have ep : ∀ G ⊆ E, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => eE x (hG hx)
  have tree : ∀ p ∈ B, ∀ G ⊆ E, G.card = 6 → Aff G →
      Form G 5 v ∨ Form G 4 (v-p) ∨ Form G 6 (v+p) := by
    intro p hp G hG hGc hGa
    obtain ⟨hn, ha⟩ := aff_insert_parity (a := p) (ep G hG) (by have := oB p hp; omega) hGa
    exact (form_insert hn).mp (hv (insert p G)
      (insert_subset (mem_union_right _ hp) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hn, hGc]) ha)
  rcases Int.emod_two_eq_zero_or_one v with he | ho
  · apply noCommonFive17 fE (by omega) (t := v)
    intro G hG hGc hGa
    have := oB b hb
    rcases tree b hb G hG hGc hGa with h | h | h
    · exact h
    · have := form_parity (ep G hG) h; omega
    · have := form_parity (ep G hG) h; omega
  · apply oddCase (t := v) eE oB fE (by omega) hcap (by omega)
    intro p hp G hG hGc hGa
    rcases tree p hp G hG hGc hGa with h | h | h
    · have := form_parity (ep G hG) h; omega
    · exact Or.inl h
    · exact Or.inr (form_top (by rw [hGc]; exact h))


end Private963

-- OuterProof
open Finset W33

namespace Private963

-- If r = 1 + 4k then r(2 - r) = 1 - 16k².
private lemma cancel16 {r a b : ℤ} (hr : r % 4 = 1)
    (h : a * r ≡ b * r [ZMOD 16]) : a ≡ b [ZMOD 16] := by
  have hu : r * (2 - r) ≡ 1 [ZMOD 16] := by
    refine Int.modEq_iff_dvd.mpr ⟨(r / 4) ^ 2, ?_⟩
    have he : r = 1 + 4 * (r / 4) := by omega
    conv_lhs => rw [he]
    ring
  have hm := h.mul_right (2 - r)
  rw [mul_assoc, mul_assoc] at hm
  simpa using (hu.mul_left a).symm.trans (hm.trans (hu.mul_left b))

-- Adapted from @jleguina's W33.diss_of_aff and W33.cross_form,
-- open-math-agents PR 67185, with Aff and subset_sum_congr from @dasante78.
lemma diss16 {F : Finset ℤ} {r : ℤ} (hr : r % 4 = 1)
    (hF : ∀ x ∈ F, x ≡ r [ZMOD 16]) (hc : F.card ≤ 8) (ha : Aff F) :
    AddDissociated (F : Set ℤ) := by
  rw [← not_not (a := AddDissociated _), not_addDissociated_iff_exists_disjoint]
  rintro ⟨T, S, hT, hS, hd, hne, hs⟩
  rw [coe_subset] at hT hS
  have hTS : T.card + S.card ≤ 8 := by
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset hT hS)).trans hc
  have hmod := (subset_sum_congr hT hF).symm.trans (hs ▸ subset_sum_congr hS hF)
  have he := (cancel16 hr hmod).eq
  exact hne (ha T hT S hS hd (by omega) hs)

lemma exists_form_of_dependent_insert {D : Finset ℤ} {p : ℤ}
    (hdiss : AddDissociated (D : Set ℤ))
    (hdep : ¬ AddDissociated ((insert p D : Finset ℤ) : Set ℤ)) :
    ∃ σ, Form D σ p := by
  rw [not_addDissociated_iff_exists_disjoint] at hdep
  obtain ⟨T, S, hT, hS, hd, hne, hs⟩ := hdep
  rw [coe_subset] at hT hS
  have drop : ∀ A : Finset ℤ, A ⊆ insert p D → p ∉ A → A ⊆ D := by
    intro A hA hp x hx
    rcases mem_insert.mp (hA hx) with rfl | hm
    · exact absurd hx hp
    · exact hm
  have key : ∀ T S : Finset ℤ, T ⊆ insert p D → S ⊆ insert p D → Disjoint T S →
      T.sum id = S.sum id → p ∈ T → ∃ σ, Form D σ p := by
    intro T S hT hS hd hs hpT
    have hS' := drop S hS (fun h => disjoint_left.mp hd hpT h)
    have hT' := drop (T.erase p) ((erase_subset _ _).trans hT) (notMem_erase _ _)
    refine ⟨(S.card : ℤ) - (T.erase p).card, S, hS', T.erase p, hT',
      (hd.mono_left (erase_subset _ _)).symm, rfl, ?_⟩
    have := sum_erase_add T id hpT
    rw [id_eq, hs] at this
    linarith only [this]
  by_cases hpT : p ∈ T
  · exact key T S hT hS hd hs hpT
  by_cases hpS : p ∈ S
  · exact key S T hS hT hd.symm hs.symm hpS
  exact absurd (hdiss (coe_subset.mpr (drop T hT hpT))
    (coe_subset.mpr (drop S hS hpS)) hs) hne

lemma cross16 {D : Finset ℤ} {p r j : ℤ} (hr : r % 4 = 1)
    (hD : ∀ x ∈ D, x ≡ r [ZMOD 16]) (hp : p ≡ j * r [ZMOD 16])
    (hj : |j| ≤ 7) (hc : D.card = 7) (ha : Aff D)
    (hdep : ¬ AddDissociated ((insert p D : Finset ℤ) : Set ℤ)) :
    Form D j p := by
  obtain ⟨σ, hf⟩ := exists_form_of_dependent_insert (diss16 hr hD (by omega) ha) hdep
  have hmod := (cancel16 hr ((form_mod hD hf).symm.trans hp)).eq
  have hσ := form_card_le hf
  rw [abs_le] at hσ hj
  have : σ = j := by omega
  exact this ▸ hf

-- A coefficient sum of five on seven points omits two points or reverses one.
lemma card_form5_seven {D V : Finset ℤ} (hc : D.card = 7)
    (hV : ∀ x ∈ V, Form D 5 x) : V.card ≤ 28 := by
  have hsub : V ⊆ D.sym2.image (fun z => D.sum id - z.add) := by
    intro v hv
    obtain ⟨T, hT, S, hS, hd, hcard, hsum⟩ := hV v hv
    have hle : T.card + S.card ≤ D.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset hT hS)
    have hc' := card_sdiff_of_subset hT
    have he := sum_sdiff hT (f := id)
    rcases show S.card = 0 ∨ S.card = 1 by omega with h0 | h1
    · obtain ⟨a, b, hab, hab'⟩ := card_eq_two.mp (show (D \ T).card = 2 by omega)
      have hsub : ({a,b} : Finset ℤ) ⊆ D := hab' ▸ sdiff_subset
      refine mem_image.mpr ⟨s(a, b), mk_mem_sym2_iff.mpr
        ⟨hsub (by simp), hsub (by simp)⟩, ?_⟩
      rw [hab', sum_pair hab, id_eq, id_eq] at he
      rw [card_eq_zero.mp h0, sum_empty] at hsum
      rw [Sym2.add_mk]
      linarith only [he, hsum]
    · have hsub : S ⊆ D \ T := fun x hx =>
        mem_sdiff.mpr ⟨hS hx, fun ht => disjoint_left.mp hd ht hx⟩
      have heq : D \ T = S := (eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      have ha := hS (mem_singleton_self a)
      refine mem_image.mpr ⟨s(a, a), mk_mem_sym2_iff.mpr ⟨ha, ha⟩, ?_⟩
      rw [heq, sum_singleton, id_eq] at he
      rw [sum_singleton, id_eq] at hsum
      rw [Sym2.add_mk]
      linarith only [he, hsum]
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_sym2, hc]; decide))

private lemma remaining16 {u y : ℤ} (hu : u % 4 = 1) (hy : y % 4 = 1)
    (hneq : y % 16 ≠ u % 16) :
    y ≡ 5 * u [ZMOD 16] ∨ y ≡ -7 * u [ZMOD 16] ∨ y ≡ -3 * u [ZMOD 16] := by
  unfold Int.ModEq
  have hu16 : u % 16 = 1 ∨ u % 16 = 5 ∨ u % 16 = 9 ∨ u % 16 = 13 := by omega
  rw [Int.mul_emod 5, Int.mul_emod (-7), Int.mul_emod (-3)]
  rcases hu16 with h | h | h | h <;> rw [h] <;> norm_num <;> omega

theorem largeFromBounds (split : SplitBound) (nf : NoFive) (nt : NoTotal) : LargeResidue := by
  intro W u h4 hsize hdep
  let R := W.filter (fun w => w % 16 = u % 16)
  let Y := W.filter (fun w => ¬ w % 16 = u % 16)
  change 33 ≤ R.card at hsize
  have hR : R ⊆ W := filter_subset _ _
  have hY : Y ⊆ W := filter_subset _ _
  have hRu : ∀ x ∈ R, x ≡ u [ZMOD 16] := fun _ hx => (mem_filter.mp hx).2
  have hYu : ∀ y ∈ Y, y % 16 ≠ u % 16 := fun _ hy => (mem_filter.mp hy).2
  have hu : u % 4 = 1 := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < R.card)
    have hx4 := h4 x (hR hx)
    have hx16 := (hRu x hx).eq
    omega
  have hfree : Free 8 R := by
    intro D hD hc ha
    exact hdep D (hD.trans hR) hc (diss16 hu (fun x hx => hRu x (hD hx)) hc.le ha)
  have hcross : ∀ y ∈ Y, ∀ j : ℤ, |j| ≤ 7 → y ≡ j * u [ZMOD 16] → Common 7 j R {y} := by
    intro y hy j hj hym z hz D hD hc ha
    obtain rfl := mem_singleton.mp hz
    have hn : z ∉ D := fun hzD => hYu z hy (hRu z (hD hzD))
    exact cross16 hu (fun x hx => hRu x (hD hx)) hym hj hc ha
      (hdep _ (insert_subset (hY hy) (hD.trans hR)) (by rw [card_insert_of_notMem hn, hc]))
  have hres : ∀ y ∈ Y, y ≡ -3 * u [ZMOD 16] := by
    intro y hy
    rcases remaining16 hu (h4 y (hY hy)) (hYu y hy) with h5 | ht | h3
    · exact absurd (hcross y hy 5 (by decide) h5) (nf R hfree hsize y)
    · exact absurd (hcross y hy (-7) (by decide) ht) (nt R hfree hsize y)
    · exact h3
  have hcommon : Common 7 (-3) R Y := by
    intro y hy
    exact hcross y hy (-3) (by decide) (hres y hy) y (mem_singleton_self y)
  have hfreeY : Free 7 Y := by
    intro D hD hc ha
    have hf : ∀ x ∈ R, Form D 5 x := by
      intro x hx
      have hn : x ∉ D := fun hxD => hYu x (hD hxD) (hRu x hx)
      have hmul : x ≡ 5 * (-3 * u) [ZMOD 16] :=
        (hRu x hx).trans (Int.modEq_iff_dvd.mpr ⟨-u, by ring⟩)
      exact cross16 (by omega : (-3 * u) % 4 = 1) (fun y hy => hres y (hD hy)) hmul
        (by decide) hc ha
        (hdep _ (insert_subset (hR hx) (hD.trans hY)) (by rw [card_insert_of_notMem hn, hc]))
    have := card_form5_seven hc hf
    omega
  have hcard : R.card + Y.card = W.card :=
    card_filter_add_card_filter_not (fun w => w % 16 = u % 16)
  rw [← hcard]
  exact split R Y hfree hsize hfreeY hcommon


end Private963

-- LargeResidue963
namespace Private963

theorem noCommonFive : NoFive := noFive affine25
theorem noCommonTotal : NoTotal := noTotal affine25
theorem largeResidue : LargeResidue :=
  largeFromBounds splitBound noCommonFive noCommonTotal

end Private963

-- ProfileStatement
open Finset
namespace Private963

def fiber (W : Finset ℤ) (u : ℤ) : Finset ℤ :=
  W.filter (fun w => w % 32 = u % 32)

def count32 (W : Finset ℤ) (u : ℤ) : ℕ := (fiber W u).card

structure Test65 (W : Finset ℤ) : Prop where
  size : W.card = 65
  residue : ∀ w ∈ W, w % 4 = 1
  failure : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)
  cap : ∀ u : ℤ, (W.filter (fun w => w % 16 = u % 16)).card ≤ 32

def Remaining : Prop := ∀ W : Finset ℤ, Test65 W → False

def FourClasses : Prop :=
  ∀ W : Finset ℤ, Test65 W → ∀ u : ℤ, u % 4 = 1 →
    let a := count32 W u + count32 W (17*u)
    let b := count32 W (-3*u) + count32 W (13*u)
    let c := count32 W (9*u) + count32 W (25*u)
    let d := count32 W (5*u) + count32 W (21*u)
    a + b + c + d = 65 ∧ a ≤ 32 ∧ (25 ≤ a → c ≤ 1) ∧ (27 ≤ a → c = 0)

def Adjacent : Prop :=
  ∀ W : Finset ℤ, Test65 W → ∀ u : ℤ, u % 4 = 1 →
    let a := count32 W u + count32 W (17*u)
    let d := count32 W (5*u) + count32 W (21*u)
    28 ≤ a → a + d ≤ 40

end Private963

-- SparseStatement
open Finset
namespace Private963

structure Local (a y z p t v x q : ℕ) : Prop where
  opp : a + t ≤ 32
  opp25 : 25 ≤ a + t → z + x ≤ 1
  adj28 : 28 ≤ a + t → a + t + (p + q) ≤ 40
  tx : 14 ≤ a → t * x ≤ 1
  tz : 14 ≤ a → t * z ≤ 1
  xv : 14 ≤ a → x * v ≤ 1
  sz : 14 ≤ a → 1 ≤ z → 1 ≤ v → z + v ≤ 22
  sx : 14 ≤ a → 1 ≤ x → 1 ≤ q → x + q ≤ 22
  cut : 15 ≤ a → 6 ≤ z → 6 ≤ v → z + v ≤ 21
  cz : 17 ≤ a → 1 ≤ z → 1 ≤ v → a + z + v ≤ 32
  cx : 17 ≤ a → 1 ≤ x → 1 ≤ q → a + x + q ≤ 32
  af : 25 ≤ a → q + v + t + z = 0
  large : 20 ≤ a → (1 ≤ v ∨ 1 ≤ t ∨ 1 ≤ q ∨ 2 ≤ z) → a + y ≤ 32
  pq1 : 14 ≤ a → 1 ≤ q → p ≤ 7
  pq2 : 14 ≤ a → 2 ≤ q → p ≤ 6
  beta7 : 12 ≤ a → 7 ≤ t → 7 ≤ z → v ≤ 10
  beta8 : 12 ≤ a → 8 ≤ t → 7 ≤ z → v ≤ 9
  zp : 14 ≤ a → 7 ≤ p → 1 ≤ z → z + p ≤ 28
  tau : 9 ≤ a → 2 ≤ t → 6 ≤ x → a + y ≤ 16

def Around (W : Finset ℤ) (u : ℤ) (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  R (count32 W u) (count32 W (-3*u)) (count32 W (9*u)) (count32 W (5*u))
    (count32 W (17*u)) (count32 W (13*u)) (count32 W (25*u)) (count32 W (21*u))

def LocalRules : Prop :=
  ∀ (W : Finset ℤ), Test65 W → ∀ u : ℤ, u % 4 = 1 → Around W u Local

def support (a y z p t v x q : ℕ) : ℕ :=
  ([a,y,z,p,t,v,x,q].filter (fun n => n ≠ 0)).length

def SparseCount : Prop :=
  ∀ a y z p t v x q : ℕ, a+y+z+p+t+v+x+q = 65 → support a y z p t v x q ≤ 5 →
    Local a y z p t v x q → Local y z p t v x q a →
    Local z p t v x q a y → Local p t v x q a y z →
    Local t v x q a y z p → Local v x q a y z p t →
    Local x q a y z p t v → Local q a y z p t v x → False

def Sparse : Prop :=
  ∀ W : Finset ℤ, Test65 W → ∀ u : ℤ, u % 4 = 1 →
    Around W u (fun a y z p t v x q => 6 ≤ support a y z p t v x q)

end Private963

-- FourProof
open Finset W33
namespace Private963

-- W33's parity lemmas come from @dasante78's PR 11523 via
-- @jleguina's PR 67185. Core963 records the original credits.
private theorem splitCount (W : Finset ℤ) (q r s : ℤ) (hq : 0 < q)
    (hs : s ≡ r + q [ZMOD 2*q]) :
    (W.filter (fun w => w % q = r % q)).card =
    (W.filter (fun w => w % (2*q) = r % (2*q))).card +
    (W.filter (fun w => w % (2*q) = s % (2*q))).card := by
  let A := W.filter (fun w => w % (2*q) = r % (2*q))
  let B := W.filter (fun w => w % (2*q) = s % (2*q))
  have ha : ∀ x ∈ A, x ≡ r [ZMOD 2*q] := fun _ hx => (mem_filter.mp hx).2
  have hb : ∀ x ∈ B, x ≡ r + q [ZMOD 2*q] := by
    intro x hx
    exact (show x ≡ s [ZMOD 2*q] from (mem_filter.mp hx).2).trans hs
  have hd := (split_parity hq ha hb).1
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨hxW, hxq⟩ := mem_filter.mp hx
    rcases mod_two_split (show x ≡ r [ZMOD q] from hxq) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hxW, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxW, h.trans hs.symm⟩)
  · intro hx
    rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (ha x h).of_dvd (dvd_mul_left _ _)⟩
    · have hr : r + q ≡ r [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, ((hb x h).of_dvd (dvd_mul_left _ _)).trans hr⟩

theorem lifts (W : Finset ℤ) (u : ℤ) (hu : u % 4 = 1) :
    (W.filter (fun w => w % 16 = u % 16)).card = count32 W u + count32 W (17*u) := by
  exact splitCount W 16 u (17*u) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨-2 * (u/4), by omega⟩)

private theorem liftPair (W : Finset ℤ) (u v : ℤ) (hu : u % 4 = 1)
    (hv : 17*u ≡ v [ZMOD 32]) :
    (W.filter (fun w => w % 16 = u % 16)).card = count32 W u + count32 W v := by
  rw [lifts W u hu]
  unfold count32 fiber
  rw [hv.eq]

private theorem sumFour {W : Finset ℤ} (hW : Test65 W) {u : ℤ} (hu : u % 4 = 1) :
    (W.filter (fun w => w % 16 = u % 16)).card +
    (W.filter (fun w => w % 16 = (-3*u) % 16)).card +
    (W.filter (fun w => w % 16 = (9*u) % 16)).card +
    (W.filter (fun w => w % 16 = (5*u) % 16)).card = 65 := by
  have h4 : W.filter (fun w => w % 4 = u % 4) = W :=
    filter_true_of_mem (fun w hw => (hW.residue w hw).trans hu.symm)
  have h8 := splitCount W 4 u (-3*u) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨1 + 2*(u/4), by omega⟩)
  have hac := splitCount W 8 u (9*u) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨-2*(u/4), by omega⟩)
  have hbd := splitCount W 8 (-3*u) (5*u) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨-2*(u/4), by omega⟩)
  rw [h4, hW.size] at h8
  norm_num only [show (2:ℤ)*4 = 8 by decide, show (2:ℤ)*8 = 16 by decide] at h8 hac hbd
  omega

-- Specialize the argument of varyingTotal in common/CommonProof.lean to 27 points.
theorem varyingSeven {X : Finset ℤ} (hsize : 27 ≤ X.card) (hf : Free 8 X) (t : ℤ)
    (ht : ∀ D ⊆ X, D.card = 7 → Aff D → t = D.sum id) : False := by
  obtain ⟨A, B, q, r, hq, hA, hB, hd, hu, _, hn, hle, eA, oB⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hab : A.card + B.card = X.card := by rw [← card_union_of_disjoint hd, hu]
  have hcap : A.card ≤ 24 := by
    by_contra h
    obtain ⟨F, hF, hFc, hFa⟩ := affine25 A (by omega)
    exact child_free (k := 7) hq hA hB eA oB hn hf F hF hFc hFa
  obtain ⟨G, hG, hGc, hGa⟩ := exists_aff_six (by omega : 14 ≤ A.card)
  have key : ∀ b ∈ B, t = b + G.sum id := by
    intro b hb
    obtain ⟨hnot, ha⟩ := aff_insert_of_split hq (fun x hx => eA x (hG hx)) (oB b hb) hGa
    have he := ht (insert b G) (insert_subset (hB hb) (hG.trans hA))
      (by rw [card_insert_of_notMem hnot, hGc]) ha
    rwa [sum_insert hnot] at he
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < B.card)
  exact hne (add_right_cancel ((key x hx).symm.trans (key y hy)))

theorem fourClasses : FourClasses := by
  intro W hW u hu
  dsimp only
  have hb := liftPair W (-3*u) (13*u) (by omega) (Int.modEq_iff_dvd.mpr ⟨2*u, by ring⟩)
  have hc := liftPair W (9*u) (25*u) (by omega) (Int.modEq_iff_dvd.mpr ⟨-4*u, by ring⟩)
  have hd := liftPair W (5*u) (21*u) (by omega) (Int.modEq_iff_dvd.mpr ⟨-2*u, by ring⟩)
  rw [← lifts W u hu, ← hb, ← hc, ← hd]
  refine ⟨sumFour hW hu, hW.cap u, ?_⟩
  let R := W.filter (fun w => w % 16 = u % 16)
  let C := W.filter (fun w => w % 16 = (9*u) % 16)
  have hR : R ⊆ W := filter_subset _ _
  have hres : ∀ x ∈ R, x ≡ u [ZMOD 16] := fun _ hx => (mem_filter.mp hx).2
  have total : ∀ y ∈ C, ∀ D ⊆ R, D.card = 7 → Aff D → -y = D.sum id := by
    intro y hy D hD hDc hDa
    have hy9 : y ≡ 9*u [ZMOD 16] := (mem_filter.mp hy).2
    have hy7 : y ≡ -7*u [ZMOD 16] := hy9.trans (Int.modEq_iff_dvd.mpr ⟨-u, by ring⟩)
    have hn : y ∉ D := by
      intro hym
      have h : (9*u) % 16 = u % 16 := hy9.symm.trans (hres y (hD hym))
      omega
    have hform := cross16 hu (fun x hx => hres x (hD hx)) hy7 (by decide) hDc hDa
      (hW.failure _ (insert_subset (mem_filter.mp hy).1 (hD.trans hR))
        (by rw [card_insert_of_notMem hn, hDc]))
    apply form_top
    rw [hDc]
    exact form_neg hform
  constructor
  · intro h25
    obtain ⟨D,hD,hDc,hDa⟩ := affine25 R h25
    apply card_le_one.mpr
    intro y hy z hz
    exact neg_injective ((total y hy D hD hDc hDa).trans (total z hz D hD hDc hDa).symm)
  · intro h27
    have hf : Free 8 R := by
      intro D hD hDc hDa
      exact hW.failure D (hD.trans hR) hDc
        (diss16 hu (fun x hx => hres x (hD hx)) hDc.le hDa)
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun y hy => varyingSeven h27 hf (-y) (total y hy)

theorem signedFromRemaining (large : LargeResidue) (rem : Remaining) : SignedTarget := by
  intro W h4 hdep
  by_contra h
  obtain ⟨X, hX, hc⟩ := exists_subset_card_eq (by omega : 65 ≤ W.card)
  have hx4 := fun x hx => h4 x (hX hx)
  have hxdep : ∀ D ⊆ X, D.card = 8 → ¬ AddDissociated (D : Set ℤ) :=
    fun D hD => hdep D (hD.trans hX)
  apply rem X
  refine ⟨hc, hx4, hxdep, ?_⟩
  intro u
  by_contra hcap
  have := large X u hx4 (by omega) hxdep
  omega


end Private963

-- AdjacentProof
-- The binary splits and the counting lemmas use @jleguina's W33 (PR 67185)
-- and the results of @dasante78 credited there (PR 11523). WeakProof adapts
-- W33.noT4_10. The two local helpers varyingTotal and regularTarget below
-- use the same proofs as the private helpers in CommonProof.
open Finset W33
namespace Private963
namespace AdjacentAux

-- A weight k form on k+2 points either selects k of them, or negates
-- one of them and uses all remaining points with coefficient one.
private theorem support {G : Finset ℤ} {k : ℕ} (hc : G.card = k+2) :
    ∃ V : Finset ℤ, V.card ≤ (k+2).choose k + (k+2) ∧ ∀ y, Form G k y → y ∈ V := by
  let U := (G.powersetCard k).image (fun T => T.sum id)
  let W := G.image (fun x => G.sum id - 2*x)
  refine ⟨U ∪ W, ?_, ?_⟩
  · have hu : U.card ≤ (k+2).choose k := card_image_le.trans (by rw [card_powersetCard, hc])
    have hw : W.card ≤ k+2 := card_image_le.trans hc.le
    exact (card_union_le U W).trans (Nat.add_le_add hu hw)
  · rintro y ⟨T, hT, S, hS, hd, hcnt, hv⟩
    have hle : T.card + S.card ≤ G.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset hT hS)
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · rw [card_eq_zero.mp h0, sum_empty, sub_zero] at hv
      exact mem_union_left _ (mem_image.mpr ⟨T, mem_powersetCard.mpr ⟨hT, by omega⟩, hv.symm⟩)
    · have heq : T ∪ S = G := eq_of_subset_of_card_le (union_subset hT hS)
        (by rw [card_union_of_disjoint hd]; omega)
      have he : G.sum id = T.sum id + S.sum id := heq ▸ sum_union hd
      obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      rw [sum_singleton] at he hv
      exact mem_union_right _ (mem_image.mpr ⟨x, hS (mem_singleton_self x), by
        change G.sum id = T.sum id + x at he
        change y = T.sum id - x at hv
        omega⟩)

private theorem grid {G T B : Finset ℤ} {k : ℕ} (hc : G.card = k+2) (hb : B.Nonempty)
    (tree : ∀ t ∈ T, ∀ b ∈ B, Form G k (t-b) ∨ t+b = G.sum id) :
    T.card+B.card ≤ (k+2).choose k + (k+2) + 3 ∨ T.card = 0 := by
  obtain ⟨V, hv, hV⟩ := support hc
  have h : ∀ t ∈ T, ∀ d ∈ B.image Neg.neg, t+d ∈ V ∨ t-d-0 ∈ ({G.sum id} : Finset ℤ) := by
    intro t ht d hd
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rcases tree t ht b hb with h | h
    · exact Or.inl (hV _ h)
    · right
      rw [mem_singleton, sub_zero, sub_neg_eq_add, h]
  have hbound := trans_exc2 h
  rw [card_image_of_injective _ neg_injective, card_singleton] at hbound
  have := card_pos.mpr hb
  omega

private theorem moveTargets {X Y P : Finset ℤ} {k : ℕ} {r s : ℤ} (hs : s ≠ 0)
    (hX : X = Y.image (aff r s)) (hp : Common k 5 X P)
    (hy : ∃ D ⊆ Y, D.card = k ∧ Aff D) :
    ∃ T, T.card = P.card ∧ Common k 5 Y T := by
  obtain ⟨D, hD, hc, ha⟩ := hy
  have move := fun p h => transfer_forms hs hX (hp p h) hD hc ha
  choose! f he hf using move
  refine ⟨P.image f, card_image_of_injOn ?_, ?_⟩
  · intro p hp' p' hp'' heq
    exact (he p hp').trans (by rw [heq, ← he p' hp''])
  · intro t ht
    obtain ⟨p, h, rfl⟩ := mem_image.mp ht
    exact hf p h

private theorem oneOmission {G A : Finset ℤ} {k : ℕ} {f : ℤ → ℤ}
    (hc : G.card = k+1) (hinj : Function.Injective f) (hf : ∀ x ∈ A, Form G k (f x)) :
    A.card ≤ k+1 := by
  have hsub : A.image f ⊆ G.image (fun g => G.sum id - g) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have he : (G.card : ℤ) - 1 = k := by omega
    obtain ⟨g, hg, e⟩ := form_top1 (G := G) (v := f x) (by rw [he]; exact hf x hx)
    exact mem_image.mpr ⟨g, hg, e.symm⟩
  rw [← card_image_of_injective _ hinj]
  exact (card_le_card hsub).trans (card_image_le.trans hc.le)

-- Extend a five-set by an element of the other parity.
private theorem onFive {C Z V : Finset ℤ} {c : ℤ}
    (ec : ∀ x ∈ C, x % 2 = c % 2) (oz : ∀ z ∈ Z, z % 2 ≠ c % 2)
    (hv : Common 6 5 (C ∪ Z) V) {v : ℤ} (h : v ∈ V)
    {G : Finset ℤ} (hG : G ⊆ C) (hc : G.card = 5) (ha : Aff G) {z : ℤ} (hz : z ∈ Z) :
    (v % 2 = c % 2 → v = G.sum id) ∧ (v % 2 ≠ c % 2 → Form G 4 (v-z)) := by
  have ep : ∀ x ∈ G, x % 2 = c % 2 := fun x hx => ec x (hG hx)
  obtain ⟨hn, ha'⟩ := aff_insert_parity ep (oz z hz) ha
  have hform := hv v h (insert z G) (insert_subset (mem_union_right _ hz) (hG.trans subset_union_left))
    (by rw [card_insert_of_notMem hn, hc]) ha'
  have hzp := oz z hz
  rcases (form_insert hn).mp hform with h | h | h
  · have := form_parity ep h
    exact ⟨fun _ => form_top (by rw [hc]; exact h), fun hne => by omega⟩
  · have := form_parity ep h
    exact ⟨fun he => by omega, fun _ => h⟩
  · have := form_card_le h
    rw [hc] at this
    norm_num at this

-- Two distinct choices of the last point produce different totals.
private theorem varyingTotal {X : Finset ℤ} {k : ℕ} {t : ℤ} (h2 : 2 ≤ X.card)
    (hf : Free (k+1+1) X)
    (pick : ∀ A : Finset ℤ, X.card ≤ A.card + A.card → ∃ G ⊆ A, G.card = k ∧ Aff G)
    (cap : ∀ A : Finset ℤ, Free (k+1) A → A.card + 2 ≤ X.card)
    (ht : ∀ D ⊆ X, D.card = k+1 → Aff D → t = D.sum id) : False := by
  obtain ⟨A, B, q, r, hq, hA, hB, hd, hu, _, hn, hle, eA, oB⟩ := two_adic_split h2
  have hab : A.card + B.card = X.card := by rw [← card_union_of_disjoint hd, hu]
  have hcap := cap A (child_free hq hA hB eA oB hn hf)
  obtain ⟨G, hG, hGc, hGa⟩ := pick A (by omega)
  have key : ∀ b ∈ B, t = b + G.sum id := by
    intro b hb
    obtain ⟨hnot, ha⟩ := aff_insert_of_split hq (fun x hx => eA x (hG hx)) (oB b hb) hGa
    have he := ht (insert b G) (insert_subset (hB hb) (hG.trans hA))
      (by rw [card_insert_of_notMem hnot, hGc]) ha
    rwa [sum_insert hnot] at he
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < B.card)
  exact hne (add_right_cancel ((key x hx).symm.trans (key y hy)))

-- An even normalized target cannot use the point z. Vary z to avoid
-- the single exceptional equality before applying noCommonFour9.
private theorem regularTarget {C Z : Finset ℤ} {r s p t : ℤ}
    (hs : s ≠ 0) (hsp : s % 2 = 0) (hr : r % 2 = 0) (hp : p % 2 = 1)
    (eC : ∀ x ∈ C, x % 2 = 0) (oZ : ∀ z ∈ Z, z % 2 = 1)
    (fC : Free 6 C) (hC : 9 ≤ C.card) (hZ : 2 ≤ Z.card)
    (raw : ∀ H ⊆ C, H.card = 5 → Aff H → ∀ z ∈ Z,
      (∃ w, t-p = 4*r + s*w ∧ Form (insert z H) 4 w) ∨ t+p = 6*r + s*(z+H.sum id)) :
    ∃ w, t-p = 4*r + s*w ∧ ∀ z ∈ Z, ∀ H ⊆ C, H.card = 5 → Aff H →
      Form H 3 (w-z) ∨ w+z = H.sum id := by
  have someZ : ∀ H : Finset ℤ, ∃ z ∈ Z, t+p ≠ 6*r + s*(z+H.sum id) := by
    intro H
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < Z.card)
    by_cases h : t+p = 6*r + s*(x+H.sum id)
    · exact ⟨y, hy, fun e => hne (add_right_cancel
        (mul_left_cancel₀ hs (add_left_cancel (h.symm.trans e))))⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨G, hG, hGc, hGa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  obtain ⟨z0, hz0, hne⟩ := someZ G
  obtain ⟨w, hw, _⟩ := (raw G hG hGc hGa z0 hz0).resolve_right hne
  have tree : ∀ H ⊆ C, H.card = 5 → Aff H → ∀ z ∈ Z, t+p ≠ 6*r + s*(z+H.sum id) →
      Form H 4 w ∨ Form H 3 (w-z) ∨ Form H 5 (w+z) := by
    intro H hH hHc hHa z hz hne'
    obtain ⟨w', hw', h⟩ := (raw H hH hHc hHa z hz).resolve_right hne'
    have he : w' = w := mul_left_cancel₀ hs (add_left_cancel (hw'.symm.trans hw))
    subst w'
    have hn : z ∉ H := fun h => by have := eC z (hH h); have := oZ z hz; omega
    exact (form_insert hn).mp h
  have ep : ∀ H ⊆ C, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => eC x (hH hx)
  have odd : w % 2 = 1 := by
    by_contra hodd
    refine noCommonFour9 fC hC (t := w) ?_
    intro H hH hHc hHa
    obtain ⟨z, hz, hne'⟩ := someZ H
    have := oZ z hz
    rcases tree H hH hHc hHa z hz hne' with h | h | h
    · exact h
    · have := form_parity (ep H hH) h; omega
    · have := form_parity (ep H hH) h; omega
  refine ⟨w, hw, ?_⟩
  intro z hz H hH hHc hHa
  have hexc : t+p ≠ 6*r + s*(z+H.sum id) := by
    intro he
    have hsum := subset_sum_congr (q := 2) (r := 0) hH (fun x hx => eC x hx)
    have hpar : H.sum id % 2 = 0 := by simpa only [Int.ModEq, mul_zero, Int.zero_emod] using hsum
    have := oZ z hz
    obtain ⟨k, hk⟩ : ∃ k, z+H.sum id - w = 2*k := ⟨(z+H.sum id-w)/2, by omega⟩
    have he' : 2*p = 2*(r + s*k) := by
      linear_combination he - hw + s * hk
    have heven : (s*k) % 2 = 0 := by rw [Int.mul_emod, hsp]; simp
    omega
  rcases tree H hH hHc hHa z hz hexc with h | h | h
  · have := form_parity (ep H hH) h; omega
  · exact Or.inl h
  · exact Or.inr (form_top (by rw [hHc]; exact h))

private theorem fewOmissions {E X : Finset ℤ} (fE : Free 7 E) (h15 : 15 ≤ E.card)
    (hx : Common 6 5 E X) : X.card = 0 ∨ (E.card = 15 ∧ X.card ≤ 1) := by
  obtain ⟨C, Z, r, s, hs, eC, oZ, _, ⟨z,hz⟩, hle, he, hEZ, children⟩ :=
    normal_form (by omega : 2 ≤ E.card)
  have fC := (children 6 fE).1
  have hsize : (C ∪ Z).card = E.card := by rw [hEZ, card_image_aff hs.ne']
  obtain ⟨V, hv, hV⟩ := moveTargets hs.ne' hEZ hx (exists_aff_six (by omega))
  obtain ⟨H,hH,hHc,hHa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  have ep : ∀ x ∈ C, x % 2 = 0 % 2 := fun x hx => eC x hx
  have op : ∀ y ∈ Z, y % 2 ≠ 0 % 2 := fun y hy => by have := oZ y hy; omega
  have key : ∀ v ∈ V, v % 2 = 0 ∧ v = H.sum id := by
    intro v h
    have heven : v % 2 = 0 := by
      by_contra ho
      have all : ∀ G ⊆ C, G.card = 5 → Aff G → ∀ y ∈ Z, Form G 4 (v-y) := by
        intro G hG hGc hGa y hy
        exact (onFive ep op hV h hG hGc hGa hy).2 ho
      have hsmall := oneOmission (k := 4) hHc (f := fun y => v-y)
        (fun x y hxy => sub_right_inj.mp hxy) (all H hH hHc hHa)
      exact noCommonFour9 fC (by omega) (t := v-z) (fun G a b c => all G a b c z hz)
    exact ⟨heven, (onFive ep op hV h hH hHc hHa hz).1 heven⟩
  rcases V.eq_empty_or_nonempty with h | ⟨v,hv'⟩
  · left; rw [← hv, h, card_empty]
  have hC8 : C.card ≤ 8 := by
    by_contra h9
    refine varyingTotal (k := 4) (t := v) (by omega) fC
      (fun A h => exists_aff_four (by omega))
      (fun A fA => by have := card_le_seven_of_free5 fA; omega) ?_
    intro G hG hGc hGa
    exact (onFive ep op hV hv' hG hGc hGa hz).1 (key v hv').1
  have hZ7 : Z.card ≤ 7 := by
    by_contra h8
    obtain ⟨G,hG,hGc,hGa⟩ := exists_aff_five (by omega : 8 ≤ Z.card)
    have ep' : ∀ y ∈ Z, y % 2 = 1 % 2 := fun y hy => oZ y hy
    have op' : ∀ x ∈ C, x % 2 ≠ 1 % 2 := fun x hx => by have := eC x hx; omega
    have hV' : Common 6 5 (Z ∪ C) V := by rwa [union_comm]
    have all : ∀ x ∈ C, Form G 4 (v-x) := by
      intro x hx
      exact (onFive ep' op' hV' hv' hG hGc hGa hx).2 (by have := (key v hv').1; omega)
    have := oneOmission (k := 4) hGc (f := fun x => v-x)
      (fun x y hxy => sub_right_inj.mp hxy) all
    omega
  right
  refine ⟨by omega, ?_⟩
  rw [← hv]
  exact card_le_one.mpr (fun x hx y hy => (key x hx).2.trans (key y hy).2.symm)

private theorem sameParity {C Z V : Finset ℤ} {c : ℤ}
    (ec : ∀ x ∈ C, x % 2 = c % 2) (oz : ∀ z ∈ Z, z % 2 ≠ c % 2) (hn : Z.Nonempty)
    (hv : Common 7 5 (C ∪ Z) V) {T : Finset ℤ} (hsub : T ⊆ V)
    (ht : ∀ v ∈ T, v % 2 = c % 2) : Common 6 5 C T := by
  obtain ⟨z,hz⟩ := hn
  intro v h G hG hc ha
  have ep : ∀ x ∈ G, x % 2 = c % 2 := fun x hx => ec x (hG hx)
  obtain ⟨hn, ha'⟩ := aff_insert_parity ep (oz z hz) ha
  have hform := hv v (hsub h) (insert z G)
    (insert_subset (mem_union_right _ hz) (hG.trans subset_union_left))
    (by rw [card_insert_of_notMem hn, hc]) ha'
  have hzp := oz z hz
  have hvp := ht v h
  rcases (form_insert hn).mp hform with h | h | h
  · exact h
  · have := form_parity ep h; omega
  · have := form_parity ep h; omega

private theorem otherParity {E B V T : Finset ℤ}
    (eE : ∀ x ∈ E, x % 2 = 0) (oB : ∀ p ∈ B, p % 2 = 1)
    (hv : Common 7 5 (E ∪ B) V) (hsub : T ⊆ V) (ht : ∀ t ∈ T, t % 2 = 1) :
    ∀ t ∈ T, ∀ p ∈ B, ∀ G ⊆ E, G.card = 6 → Aff G →
      Form G 4 (t-p) ∨ t+p = G.sum id := by
  intro t h p hp G hG hc ha
  have ep : ∀ x ∈ G, x % 2 = 0 % 2 := fun x hx => eE x (hG hx)
  obtain ⟨hn, ha'⟩ := aff_insert_parity (a := p) ep (by have := oB p hp; omega) ha
  have hform := hv t (hsub h) (insert p G)
    (insert_subset (mem_union_right _ hp) (hG.trans subset_union_left))
    (by rw [card_insert_of_notMem hn, hc]) ha'
  rcases (form_insert hn).mp hform with h | h | h
  · have := form_parity ep h; have := ht t ‹t ∈ T›; omega
  · exact Or.inl h
  · exact Or.inr (form_top (by rw [hc]; exact h))

-- The differences t-p all have the form 4*r+s*w. The first use of
-- trans_bound counts the distinct w. The five-point grid bounds them above.
private theorem manyEven {E B T : Finset ℤ} (eE : ∀ x ∈ E, x % 2 = 0)
    (oB : ∀ p ∈ B, p % 2 = 1) (fE : Free 7 E) (h17 : 17 ≤ E.card)
    (hb : B.Nonempty) (ht : T.Nonempty)
    (tree : ∀ t ∈ T, ∀ p ∈ B, ∀ D ⊆ E, D.card = 6 → Aff D →
      Form D 4 (t-p) ∨ t+p = D.sum id) :
    E.card + B.card + T.card ≤ 32 := by
  obtain ⟨C, Z, r, s, hs, eC, oZ, ⟨c, hc⟩, ⟨z, hz⟩, hle, hcard, hEZ, children⟩ :=
    normal_form (by omega : 2 ≤ E.card)
  have fC := (children 6 fE).1
  have cap := card_le_13_of_free6 fC
  have ec := eE (aff r s c) (by rw [hEZ]; exact mem_image_of_mem _ (mem_union_left _ hc))
  have ez := eE (aff r s z) (by rw [hEZ]; exact mem_image_of_mem _ (mem_union_right _ hz))
  rw [aff, Int.add_emod, Int.mul_emod, eC c hc] at ec
  rw [aff, Int.add_emod, Int.mul_emod, oZ z hz] at ez
  simp only [mul_zero, mul_one] at ec ez
  have hr : r % 2 = 0 := by omega
  have hsp : s % 2 = 0 := by omega
  have key : ∀ t ∈ T, ∀ p ∈ B, ∃ w, t-p = 4*r + s*w ∧ ∀ z ∈ Z, ∀ H ⊆ C, H.card = 5 → Aff H →
      Form H 3 (w-z) ∨ w+z = H.sum id := by
    intro t htp p hp
    apply regularTarget hs.ne' hsp hr (oB p hp) eC oZ fC (by omega) (by omega)
    intro H hH hHc hHa y hy
    obtain ⟨hn, ha⟩ := aff_insert_parity (a := y) (c := 0)
      (fun x hx => eC x (hH hx)) (by have := oZ y hy; omega) hHa
    have hsub : insert y H ⊆ C ∪ Z := insert_subset (mem_union_right _ hy) (hH.trans subset_union_left)
    have hsize : (insert y H).card = 6 := by rw [card_insert_of_notMem hn, hHc]
    have hh := tree t htp p hp ((insert y H).image (aff r s))
      (by rw [hEZ]; exact image_subset_image hsub) (by rw [card_image_aff hs.ne', hsize])
      ((aff_image_aff_iff hs.ne').mpr ha)
    rcases hh with h | h
    · exact Or.inl ((form_image_aff hs.ne').mp h)
    · right
      rw [sum_image_aff hs.ne', hsize, sum_insert hn] at h
      exact h
  choose! w hw hpair using key
  let U := (T ×ˢ B).image (fun x => w x.1 x.2)
  have hlow := trans_bound (T := T) (D := B.image Neg.neg) (S := U.image (aff (4*r) s))
    (hb.image _) (by
      intro t h d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      have hy : w t p ∈ U := mem_image.mpr ⟨(t,p), mem_product.mpr ⟨h,hp⟩, rfl⟩
      exact mem_image.mpr ⟨w t p, hy, (hw t h p hp).symm⟩)
  rw [card_image_of_injective _ neg_injective, card_image_aff hs.ne'] at hlow
  obtain ⟨G,hG,hGc,hGa⟩ := exists_aff_five (by omega : 8 ≤ C.card)
  have hhigh := grid (T := U) (k := 3) hGc (show Z.Nonempty from ⟨z,hz⟩) (by
    intro u hu y hy
    obtain ⟨⟨t,p⟩, hm, rfl⟩ := mem_image.mp hu
    obtain ⟨ht',hp⟩ := mem_product.mp hm
    exact hpair t ht' p hp y hy G hG hGc hGa)
  change U.card+Z.card ≤ 18 ∨ U.card = 0 at hhigh
  have := card_pos.mpr ht
  have := card_pos.mpr hb
  omega

end AdjacentAux
open AdjacentAux

theorem adjacentBound (aff25 : Affine25) {R P : Finset ℤ} (fr : W33.Free 8 R)
    (ha : 28 ≤ R.card) (hp : Common 7 5 R P) : R.card + P.card ≤ 40 ∨ P = ∅ := by
  rcases P.eq_empty_or_nonempty with h | h
  · exact Or.inr h
  left
  have hpos := card_pos.mpr h
  obtain ⟨E, B, r, s, hs, eE, oB, hnE, hnB, hle, hcard, hRE, children⟩ :=
    normal_form (by omega : 2 ≤ R.card)
  have fE := (children 7 fr).1
  have hsize : (E ∪ B).card = R.card := by rw [hRE, card_image_aff hs.ne']
  obtain ⟨V, hv, hV⟩ := moveTargets hs.ne' hRE hp (aff25 (E ∪ B) (by omega))
  let X := V.filter (fun x => x % 2 = 0)
  let T := V.filter (fun x => ¬ x % 2 = 0)
  have htot : X.card + T.card = V.card := card_filter_add_card_filter_not _
  have hX : Common 6 5 E X :=
    sameParity (c := 0) eE (fun b hb => by have := oB b hb; omega) hnB hV
      (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  have oT : ∀ t ∈ T, t % 2 = 1 := by
    intro t ht
    have := (mem_filter.mp ht).2
    omega
  obtain ⟨G,hG,hGc,hGa⟩ := exists_aff_six (by omega : 14 ≤ E.card)
  by_cases he : E.card = 14
  · have hV' : Common 7 5 (B ∪ E) V := by rwa [union_comm]
    have hT : Common 6 5 B T :=
      sameParity (c := 1) oB (fun x hx => by have := eE x hx; omega) hnE hV'
        (filter_subset _ _) oT
    obtain ⟨H,hH,hHc,hHa⟩ := exists_aff_six (by omega : 14 ≤ B.card)
    have hx := oneOmission (k := 5) (A := X) (f := id) hGc Function.injective_id
      (fun x hx => hX x hx G hG hGc hGa)
    have ht := oneOmission (k := 5) (A := T) (f := id) hHc Function.injective_id
      (fun t ht => hT t ht H hH hHc hHa)
    omega
  have h15 : 15 ≤ E.card := by omega
  have hsmall := fewOmissions fE h15 hX
  have tree := otherParity eE oB hV (filter_subset _ _) oT
  by_cases he' : 17 ≤ E.card
  · have ht : T.Nonempty := card_pos.mp (by omega)
    have := manyEven eE oB fE he' hnB ht tree
    omega
  · have ht := grid (k := 4) (T := T) hGc hnB
      (fun t ht b hb => tree t ht b hb G hG hGc hGa)
    change T.card+B.card ≤ 24 ∨ T.card = 0 at ht
    omega

end Private963

-- Rows963
open Finset W33
namespace Private963

def Away (k r : ℤ) : Prop :=
  ∀ j : ℤ, -k ≤ j → j ≤ k → j % 32 ≠ r % 32

def Away2 (r s : ℤ) : Prop :=
  ∀ j b : ℤ, -5 ≤ j → j ≤ 5 → -1 ≤ b → b ≤ 1 → (j+b*r) % 32 ≠ s % 32

def RowSeven : Prop :=
  ∀ {W : Finset ℤ} {u : ℤ}, Test65 W → u % 4 = 1 →
  ∀ {r : ℤ} {D : Finset ℤ}, D ⊆ fiber W u → D.card = 7 → Aff D →
    ∀ y ∈ fiber W (r*u), r % 32 ≠ 1 →
    ∃ j : ℤ, -7 ≤ j ∧ j ≤ 7 ∧ j % 32 = r % 32 ∧ Form D j y

def RowSix : Prop :=
  ∀ {W : Finset ℤ} {u : ℤ}, Test65 W → u % 4 = 1 →
  ∀ {r s : ℤ} {D : Finset ℤ}, D ⊆ fiber W u → D.card = 6 → Aff D →
    ∀ x ∈ fiber W (r*u), ∀ y ∈ fiber W (s*u), Away 6 r → s % 32 ≠ 1 → r % 32 ≠ s % 32 →
    ∃ j b : ℤ, -6 ≤ j ∧ j ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (j+b*r) % 32 = s % 32 ∧
      Form D j (y-b*x)

def RowFive : Prop :=
  ∀ {W : Finset ℤ} {u : ℤ}, Test65 W → u % 4 = 1 →
  ∀ {r s t : ℤ} {D : Finset ℤ}, D ⊆ fiber W u → D.card = 5 → Aff D →
    ∀ x ∈ fiber W (r*u), ∀ y ∈ fiber W (s*u), ∀ z ∈ fiber W (t*u),
    Away 5 r → Away2 r s → t % 32 ≠ 1 → r % 32 ≠ t % 32 → s % 32 ≠ t % 32 →
    ∃ j b c : ℤ, -5 ≤ j ∧ j ≤ 5 ∧ -1 ≤ b ∧ b ≤ 1 ∧ -1 ≤ c ∧ c ≤ 1 ∧
      (j+b*r+c*s) % 32 = t % 32 ∧ Form D j (z-b*x-c*y)
end Private963

-- LocalBase
open Finset W33
namespace Private963

theorem adjacent : Adjacent := by
  intro W hw u hu
  let R := W.filter (fun w => w % 16 = u % 16)
  let P := W.filter (fun w => w % 16 = (5*u) % 16)
  have hR : R.card = count32 W u + count32 W (17*u) := lifts _ _ hu
  have hP : P.card = count32 W (5*u) + count32 W (21*u) := by
    rw [show P.card = _ from lifts W (5*u) (by omega)]
    unfold count32 fiber
    rw [show (17*(5*u))%32=(21*u)%32 by omega]
  dsimp only
  rw [← hR, ← hP]
  intro ha
  have hr : ∀ w ∈ R, w ≡ u [ZMOD 16] := fun _ h => (mem_filter.mp h).2
  have sub : R ⊆ W := filter_subset _ _
  have fr : Free 8 R := fun D hD hc hA =>
    hw.failure D (hD.trans sub) hc (diss16 hu (fun x hx => hr x (hD hx)) hc.le hA)
  have cp : Common 7 5 R P := by
    intro p hp D hD hc hA
    obtain ⟨hpW, hp5⟩ := mem_filter.mp hp
    have hn : p ∉ D := by
      intro h
      have := (hr p (hD h)).eq
      omega
    exact cross16 hu (fun x hx => hr x (hD hx)) hp5 (by decide) hc hA
      (hw.failure _ (insert_subset hpW (hD.trans sub)) (by rw [card_insert_of_notMem hn, hc]))
  rcases adjacentBound affine25 fr ha cp with h | h
  · exact h
  · rw [h, card_empty]
    exact le_trans (hw.cap u) (by decide)

lemma forceFree (r7 : RowSeven) {W : Finset ℤ} {u r : ℤ}
    (hw : Test65 W) (hu : u%4=1) (hr : Away 7 r) (hm : 1 ≤ count32 W (r*u)) :
    Free 7 (fiber W u) := by
  intro D hD hc ha
  obtain ⟨p,hp⟩ := card_pos.mp hm
  obtain ⟨j,h1,h2,h3,_⟩ := r7 hw hu hD hc ha p hp (Ne.symm (hr 1 (by decide) (by decide)))
  exact hr j h1 h2 h3

lemma banFour (r7 : RowSeven) {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1)
    (h : 1 ≤ count32 W (13*u) ∨ 1 ≤ count32 W (17*u) ∨
      1 ≤ count32 W (21*u) ∨ 1 ≤ count32 W (9*u)) : Free 7 (fiber W u) := by
  rcases h with h|h|h|h <;> exact forceFree r7 hw hu (by intro j h1 h2; omega) h

lemma sumFull {D : Finset ℤ} {t : ℤ} (hc : D.card = 6) (h : Form D 6 t) :
    t = D.sum id := form_top (by rw [hc]; exact h)

lemma sumFullNeg {D : Finset ℤ} {t : ℤ} (hc : D.card = 6) (h : Form D (-6) t) :
    -t = D.sum id := sumFull hc (form_neg h)

lemma multOne {S T : Finset ℤ} (f : ℤ → ℤ → ℤ) (k : ℤ)
    (l : ∀ a b c, f a b = f a c → b = c) (r : ∀ a b c, f a c = f b c → a = b)
    (h : ∀ a ∈ S, ∀ b ∈ T, f a b = k) : S.card * T.card ≤ 1 := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · simp [h0]
  rcases T.eq_empty_or_nonempty with h0 | ⟨y,hy⟩
  · simp [h0]
  have hS : S.card ≤ 1 :=
    card_le_one.mpr (fun a ha b hb => r a b y ((h a ha y hy).trans (h b hb y hy).symm))
  have hT : T.card ≤ 1 :=
    card_le_one.mpr (fun a ha b hb => l x a b ((h x hx a ha).trans (h x hx b hb).symm))
  simpa only [one_mul] using Nat.mul_le_mul hS hT

lemma atMostSix {D : Finset ℤ} (hc : D.card = 6) :
    ∃ S : Finset ℤ, S.card ≤ 6 ∧ ∀ v, Form D 5 v → v ∈ S := by
  refine ⟨D.image (D.sum id - ·), card_image_le.trans hc.le, ?_⟩
  intro v hv
  obtain ⟨g,hg,h⟩ := form_top1 (G := D) (v := v) (by rw [hc]; exact hv)
  exact mem_image.mpr ⟨g,hg,h.symm⟩

end Private963

-- RowLemmas
open Finset W33
namespace Private963

-- If u = 1 + 4k, then (u - 1)^4 is a multiple of 32.
lemma cancel32 {u a b : ℤ} (hu : u % 4 = 1)
    (h : a*u ≡ b*u [ZMOD 32]) : a ≡ b [ZMOD 32] := by
  let v := (2-u) * (1+(u-1)^2)
  have hi : u*v ≡ 1 [ZMOD 32] := by
    refine Int.modEq_iff_dvd.mpr ⟨8*(u/4)^4, ?_⟩
    have he : u = 1 + 4*(u/4) := by omega
    unfold v
    conv_lhs => rw [he]
    ring
  have hm := h.mul_right v
  rw [mul_assoc, mul_assoc] at hm
  simpa using (hi.mul_left a).symm.trans (hm.trans (hi.mul_left b))

private lemma res32 {W : Finset ℤ} {r x : ℤ} (h : x ∈ fiber W r) :
    x ≡ r [ZMOD 32] := (mem_filter.mp h).2

private lemma diff32 {W : Finset ℤ} {u r s x y : ℤ} (hu : u % 4 = 1)
    (hx : x ∈ fiber W (r*u)) (hy : y ∈ fiber W (s*u)) (hne : r % 32 ≠ s % 32) :
    y ≠ x := by
  rintro rfl
  exact hne (cancel32 hu ((res32 hx).symm.trans (res32 hy)))

private lemma outside32 {W D : Finset ℤ} {u s y : ℤ} (hu : u % 4 = 1)
    (hD : D ⊆ fiber W u) (hy : y ∈ fiber W (s*u)) (hne : s % 32 ≠ 1) :
    y ∉ D := by
  intro hym
  have h : y ≡ 1*u [ZMOD 32] := by rw [one_mul]; exact res32 (hD hym)
  exact hne (cancel32 hu ((res32 hy).symm.trans h))

private lemma baseDiss {W D : Finset ℤ} {u : ℤ} (hu : u % 4 = 1)
    (hD : D ⊆ fiber W u) (hc : D.card ≤ 8) (ha : Aff D) :
    AddDissociated (D : Set ℤ) :=
  diss16 hu (fun _ hx => (res32 (hD hx)).of_dvd (by decide)) hc ha

private lemma addAway {W D : Finset ℤ} {u r x : ℤ} (hu : u % 4 = 1)
    (hD : D ⊆ fiber W u) (hp : 1 ≤ D.card) (hdiss : AddDissociated (D : Set ℤ))
    (hx : x ∈ fiber W (r*u)) (haw : Away D.card r) :
    x ∉ D ∧ AddDissociated ((insert x D : Finset ℤ) : Set ℤ) := by
  refine ⟨outside32 hu hD hx (haw 1 (by omega) (by omega)).symm, ?_⟩
  by_contra hdep
  obtain ⟨j,hj⟩ := exists_form_of_dependent_insert hdiss hdep
  obtain ⟨hl,hh⟩ := abs_le.mp (form_card_le hj)
  have hm := form_mod (fun _ hm => res32 (hD hm)) hj
  exact haw j hl hh (cancel32 hu (hm.symm.trans (res32 hx)))

-- Strip one point from a ternary form. The witness b is its coefficient.
-- form_insert, form_mod and form_card_le come from @jleguina's W33 (PR 67185).
private lemma peel {D : Finset ℤ} {x v σ : ℤ} (hn : x ∉ D) (h : Form (insert x D) σ v) :
    ∃ j b : ℤ, -1 ≤ b ∧ b ≤ 1 ∧ Form D j (v-b*x) := by
  rcases (form_insert hn).mp h with h | h | h
  · exact ⟨σ, 0, by decide, by decide, by simpa using h⟩
  · exact ⟨σ-1, 1, by decide, by decide, by simpa using h⟩
  · exact ⟨σ+1, -1, by decide, by decide, by simpa using h⟩

private lemma restore {u r j b x v : ℤ}
    (h : v - b*x ≡ j*u [ZMOD 32]) (hx : x ≡ r*u [ZMOD 32]) :
    v ≡ (j+b*r)*u [ZMOD 32] := by
  have hm := h.add (hx.mul_left b)
  rwa [sub_add_cancel, ← mul_assoc b, ← add_mul] at hm

private lemma addAway2 {W D : Finset ℤ} {u r s x y : ℤ} (hu : u % 4 = 1)
    (hD : D ⊆ fiber W u) (hc : D.card = 5)
    (hx : x ∈ fiber W (r*u)) (hy : y ∈ fiber W (s*u)) (hn : x ∉ D)
    (hdiss : AddDissociated ((insert x D : Finset ℤ) : Set ℤ)) (haw : Away2 r s) :
    y ∉ insert x D ∧ AddDissociated ((insert y (insert x D) : Finset ℤ) : Set ℤ) := by
  constructor
  · have hrs : r % 32 ≠ s % 32 := by
      simpa using haw 0 1 (by decide) (by decide) (by decide) (by decide)
    have hs : s % 32 ≠ 1 := by
      simpa using (haw 1 0 (by decide) (by decide) (by decide) (by decide)).symm
    exact fun h => (mem_insert.mp h).elim (diff32 hu hx hy hrs) (outside32 hu hD hy hs)
  · by_contra hdep
    obtain ⟨σ,hσ⟩ := exists_form_of_dependent_insert hdiss hdep
    obtain ⟨j,b,hbl,hbh,hj⟩ := peel hn hσ
    have hjb := abs_le.mp (form_card_le hj)
    have hm := restore (form_mod (fun _ hm => res32 (hD hm)) hj) (res32 hx)
    exact haw j b (by omega) (by omega) hbl hbh (cancel32 hu (hm.symm.trans (res32 hy)))

theorem rowSeven : RowSeven := by
  intro W u hW hu r D hD hc ha y hy hne
  have hn := outside32 hu hD hy hne
  have hdep := hW.failure (insert y D)
    (insert_subset (mem_filter.mp hy).1 (hD.trans (filter_subset _ _)))
    (by rw [card_insert_of_notMem hn, hc])
  obtain ⟨j,hj⟩ := exists_form_of_dependent_insert (baseDiss hu hD (by omega) ha) hdep
  have hjb := abs_le.mp (form_card_le hj)
  have hm := form_mod (fun _ hm => res32 (hD hm)) hj
  exact ⟨j, by omega, by omega, cancel32 hu (hm.symm.trans (res32 hy)), hj⟩

theorem rowSix : RowSix := by
  intro W u hW hu r s D hD hc ha x hx y hy hr hs hrs
  obtain ⟨hn, hdiss⟩ := addAway hu hD (by omega) (baseDiss hu hD (by omega) ha) hx
    (by rw [hc]; exact hr)
  have hyn : y ∉ insert x D := fun h =>
    (mem_insert.mp h).elim (diff32 hu hx hy hrs) (outside32 hu hD hy hs)
  have hdep := hW.failure (insert y (insert x D))
    (insert_subset (mem_filter.mp hy).1
      (insert_subset (mem_filter.mp hx).1 (hD.trans (filter_subset _ _))))
    (by rw [card_insert_of_notMem hyn, card_insert_of_notMem hn, hc])
  obtain ⟨σ,hσ⟩ := exists_form_of_dependent_insert hdiss hdep
  obtain ⟨j,b,hbl,hbh,hj⟩ := peel hn hσ
  have hjb := abs_le.mp (form_card_le hj)
  have hm := restore (form_mod (fun _ hm => res32 (hD hm)) hj) (res32 hx)
  exact ⟨j, b, by omega, by omega, hbl, hbh, cancel32 hu (hm.symm.trans (res32 hy)), hj⟩

theorem rowFive : RowFive := by
  intro W u hW hu r s t D hD hc ha x hx y hy z hz hr hs ht hrt hst
  obtain ⟨hn, hxdis⟩ := addAway hu hD (by omega) (baseDiss hu hD (by omega) ha) hx
    (by rw [hc]; exact hr)
  obtain ⟨hyn, hdiss⟩ := addAway2 hu hD hc hx hy hn hxdis hs
  have hzn : z ∉ insert y (insert x D) := fun h =>
    (mem_insert.mp h).elim (diff32 hu hy hz hst) fun h' =>
      (mem_insert.mp h').elim (diff32 hu hx hz hrt) (outside32 hu hD hz ht)
  have hdep := hW.failure (insert z (insert y (insert x D)))
    (insert_subset (mem_filter.mp hz).1 (insert_subset (mem_filter.mp hy).1
      (insert_subset (mem_filter.mp hx).1 (hD.trans (filter_subset _ _)))))
    (by rw [card_insert_of_notMem hzn, card_insert_of_notMem hyn, card_insert_of_notMem hn, hc])
  obtain ⟨σ,hσ⟩ := exists_form_of_dependent_insert hdiss hdep
  obtain ⟨k,c,hcl,hch,hk⟩ := peel hyn hσ
  obtain ⟨j,b,hbl,hbh,hj⟩ := peel hn hk
  have hjb := abs_le.mp (form_card_le hj)
  have hm := restore (restore (form_mod (fun _ hm => res32 (hD hm)) hj) (res32 hx)) (res32 hy)
  rw [sub_right_comm] at hj
  exact ⟨j, b, c, by omega, by omega, hbl, hbh, hcl, hch,
    cancel32 hu (hm.symm.trans (res32 hz)), hj⟩


end Private963

-- Pairs963
open Finset W33
namespace Private963

lemma row_tx {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (17*u)) (hy : y ∈ fiber W (25*u)) :
    False := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  interval_cases b <;> omega

lemma row_tz {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (17*u)) (hy : y ∈ fiber W (9*u)) :
    Form D (-6) (y+x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -6 ∧ b = -1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_xv {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (25*u)) (hy : y ∈ fiber W (13*u)) :
    Form D (6) (y+x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = 6 ∧ b = -1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_zv {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (9*u)) (hy : y ∈ fiber W (13*u)) :
    Form D (4) (y-x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = 4 ∧ b = 1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_xq {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (25*u)) (hy : y ∈ fiber W (21*u)) :
    Form D (-4) (y-x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -4 ∧ b = 1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_ty {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (17*u)) (hy : y ∈ fiber W (-3*u)) :
    Form D (-3) y := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -3 ∧ b = 0) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_vy {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (13*u)) (hy : y ∈ fiber W (-3*u)) :
    Form D (-3) y := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -3 ∧ b = 0) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_qy {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (21*u)) (hy : y ∈ fiber W (-3*u)) :
    Form D (-3) y := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -3 ∧ b = 0) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩
  · simpa using h6

lemma row_zy {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (9*u)) (hy : y ∈ fiber W (-3*u)) :
    Form D (-3) y ∨ Form D (6) (y+x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = -3 ∧ b = 0) ∨ (j = 6 ∧ b = -1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; simpa using h6
  · right; simpa using h6

lemma row_qp {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (21*u)) (hy : y ∈ fiber W (5*u)) :
    Form D (5) y ∨ Form D (-6) (y+x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = 5 ∧ b = 0) ∨ (j = -6 ∧ b = -1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; simpa using h6
  · right; simpa using h6

lemma row_zp {W D : Finset ℤ} {u x y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (hx : x ∈ fiber W (9*u)) (hy : y ∈ fiber W (5*u)) :
    Form D (5) y ∨ Form D (-4) (y-x) := by
  obtain ⟨j,b,h1,h2,h3,h4,h5,h6⟩ := rowSix hw hu hD hc ha x hx y hy
    (by intro j l r; omega) (by decide) (by decide)
  have hs : (j = 5 ∧ b = 0) ∨ (j = -4 ∧ b = 1) := by interval_cases b <;> omega
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; simpa using h6
  · right; simpa using h6

end Private963

-- LocalSix
open Finset W33
namespace Private963

theorem strongProducts {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ z _ t v x _ =>
      14 ≤ a → t*x = 0 ∧ t*z ≤ 1 ∧ x*v ≤ 1 ∧
        (15 ≤ a → t*z = 0 ∧ x*v = 0)) := by
  unfold Around count32
  intro ha
  obtain ⟨D,hD,hc,hf⟩ := exists_aff_six ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨a,b,h1,h2⟩ := (show ∃ a b, a ∈ fiber W (17*u) ∧ b ∈ fiber W (25*u) by
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := nonempty_product.mp (card_pos.mp
        (by rw [card_product]; omega : 0 < (fiber W (17*u) ×ˢ fiber W (25*u)).card))
      exact ⟨a,b,ha,hb⟩)
    exact row_tx hw hu hD hc hf h1 h2
  · exact multOne (fun a b => -(b+a)) (D.sum id)
      (by intros; omega) (by intros; omega)
      (fun _ ht _ hz => sumFullNeg hc (row_tz hw hu hD hc hf ht hz))
  · exact multOne (fun a b => b+a) (D.sum id)
      (by intros; omega) (by intros; omega)
      (fun _ hx _ hv => sumFull hc (row_xv hw hu hD hc hf hx hv))
  · intro h15
    have diff : ∀ t : ℤ, (∀ G ⊆ fiber W u, G.card = 6 → Aff G → t = G.sum id) → False := by
      intro t h
      obtain ⟨A,B,q,r,hq,hA,hB,hdAB,he,_,hne,hle,ea,ob⟩ := two_adic_split (by omega : 2 ≤ (fiber W u).card)
      have hcard : A.card + B.card = (fiber W u).card := by rw [← card_union_of_disjoint hdAB, he]
      obtain ⟨F,hF,hFc,hFa⟩ := exists_aff_five (by omega : 8 ≤ A.card)
      have key : ∀ b ∈ B, t = b+F.sum id := by
        intro b hb
        obtain ⟨hn,hh⟩ := aff_insert_of_split hq (fun x hx => ea x (hF hx)) (ob b hb) hFa
        have := h (insert b F) (insert_subset (hB hb) (hF.trans hA))
          (by rw [card_insert_of_notMem hn,hFc]) hh
        rwa [sum_insert hn] at this
      by_cases hb : 2 ≤ B.card
      · obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp hb
        exact hn (add_right_cancel ((key b hb).symm.trans (key c hc)))
      obtain ⟨G,hG,hGc,hGa⟩ := exists_aff_six (by omega : 14 ≤ A.card)
      obtain ⟨p,hp⟩ := hne
      obtain ⟨_,hext⟩ := aff_insert_of_split hq (fun x hx => ea x (hG hx)) (ob p hp) hGa
      obtain ⟨g,hg⟩ := card_pos.mp (by omega : 0 < G.card)
      have hn : p ∉ G := fun h => disjoint_left.mp hdAB (hG h) hp
      have hc' : (insert p G).card = 7 := by rw [card_insert_of_notMem hn,hGc]
      have hs : insert p G ⊆ fiber W u := insert_subset (hB hp) (hG.trans hA)
      have mg : g ∈ insert p G := mem_insert_of_mem hg
      have k := h _ ((erase_subset g _).trans hs)
        (by rw [card_erase_of_mem mg,hc']) (Aff.mono (erase_subset g _) hext)
      have hk := sum_erase_add (insert p G) id mg
      rw [sum_insert hn] at hk
      rw [h G (hG.trans hA) hGc hGa] at k
      change ((insert p G).erase g).sum id + g = p + G.sum id at hk
      rw [← k] at hk
      have eq : g = p := add_left_cancel (hk.trans (add_comm _ _))
      exact hn (eq ▸ hg)
    constructor
    · by_contra h
      obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := nonempty_product.mp (card_pos.mp (by
        rw [card_product]; omega : 0 < (fiber W (17*u) ×ˢ fiber W (9*u)).card))
      exact diff (-(z+x)) (fun G hg hc hA => sumFullNeg hc (row_tz hw hu hg hc hA hx hz))
    · by_contra h
      obtain ⟨⟨x,hx⟩,⟨v,hv⟩⟩ := nonempty_product.mp (card_pos.mp (by
        rw [card_product]; omega : 0 < (fiber W (25*u) ×ˢ fiber W (13*u)).card))
      exact diff (v+x) (fun G hg hc hA => sumFull hc (row_xv hw hu hg hc hA hx hv))

theorem bigClass {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a y z _ t v _ q =>
      (25 ≤ a → q+v+t+z = 0) ∧
      (20 ≤ a → (1 ≤ v ∨ 1 ≤ t ∨ 1 ≤ q ∨ 2 ≤ z) → a+y ≤ 32)) := by
  unfold Around
  constructor
  · intro ha
    by_contra h
    have fr := banFour rowSeven hw hu (by omega)
    obtain ⟨D,hD,hc,hf⟩ := affine25 (fiber W u) ha
    exact fr D hD hc hf
  · intro ha h
    have fr := banFour rowSeven hw hu (by omega)
    have key : Common 6 (-3) (fiber W u) (fiber W (-3*u)) := by
      intro y hy D hD hc hf
      rcases h with hv | ht | hq | hz
      · obtain ⟨v,hv⟩ := card_pos.mp hv
        exact row_vy hw hu hD hc hf hv hy
      · obtain ⟨t,ht⟩ := card_pos.mp ht
        exact row_ty hw hu hD hc hf ht hy
      · obtain ⟨q,hq⟩ := card_pos.mp hq
        exact row_qy hw hu hD hc hf hq hy
      · obtain ⟨z,hz,w,hw',hne⟩ := one_lt_card.mp (show 1 < (fiber W (9*u)).card from hz)
        rcases row_zy hw hu hD hc hf hz hy with h | h
        · exact h
        rcases row_zy hw hu hD hc hf hw' hy with h' | h'
        · exact h'
        exact absurd (add_left_cancel ((sumFull hc h).trans (sumFull hc h').symm)) hne
    exact (Nat.add_comm _ _).trans_le (L53 fr ha key)

theorem pqCase {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ _ p _ _ _ q =>
      (14 ≤ a → 1 ≤ q → p ≤ 7) ∧ (14 ≤ a → 2 ≤ q → p ≤ 6)) := by
  unfold Around count32
  by_cases ha : 14 ≤ (fiber W u).card
  · obtain ⟨D,hD,hc,hf⟩ := exists_aff_six ha
    obtain ⟨S,hs,he⟩ := atMostSix hc
    have key : ∀ p ∈ fiber W (5*u), ∀ q ∈ fiber W (21*u), p ∈ S ∨ -(p+q) = D.sum id := by
      intro p hp q hq
      exact (row_qp hw hu hD hc hf hq hp).imp (he p) (sumFullNeg hc)
    constructor
    · intro _ hq
      obtain ⟨q,hq⟩ := card_pos.mp hq
      have sub : fiber W (5*u) ⊆ insert (-D.sum id-q) S := by
        intro p hp
        have := key p hp q hq
        rw [mem_insert]; rcases this with h|h
        · exact Or.inr h
        · exact Or.inl (by omega)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
    · intro _ hq
      obtain ⟨q,hq,v,hv,hn⟩ := one_lt_card.mp hq
      have sub : fiber W (5*u) ⊆ S := by
        intro p hp
        rcases key p hp q hq with h|h
        · exact h
        rcases key p hp v hv with h'|h'
        · exact h'
        omega
      exact (card_le_card sub).trans hs
  · exact ⟨fun h => absurd h ha, fun h => absurd h ha⟩

end Private963

-- FiveLocal
open Finset W33
namespace Private963

-- CL_tau, CL_beta53 and the form lemmas come from @jleguina's W33 (PR 67185).
-- See Core963 for the original credits, including @dasante78.

-- Values represented at imbalance four lie in a translate of G.
-- At imbalance five, one exception fixes t and one fixed t fixes the exception.
private theorem fiveExceptions {G C T : Finset ℤ} {y : ℤ} (hc : G.card = 5)
    (ht : T.Nonempty) (row : ∀ x ∈ C, ∀ t ∈ T,
      Form G 4 (y - x) ∨ Form G 5 (y - t + x)) :
    C.card ≤ 5 ∨ (C.card ≤ 6 ∧ T.card ≤ 1) := by
  let S := G.image (fun g => y - G.sum id + g)
  have cap : S.card ≤ 5 := card_image_le.trans hc.le
  by_cases h : C ⊆ S
  · exact Or.inl ((card_le_card h).trans cap)
  have eq : ∀ x ∈ C, x ∉ S → ∀ t ∈ T, y - t + x = G.sum id := by
    intro x hx hs t hT
    rcases row x hx t hT with h4 | h5
    · obtain ⟨g, hg, he⟩ := form_top1 (G := G) (v := y - x)
        (by rw [hc]; exact h4)
      exact absurd (mem_image.mpr ⟨g, hg, by omega⟩ : x ∈ S) hs
    · exact form_top (G := G) (by rw [hc]; exact h5)
  obtain ⟨x, hx, hn⟩ := not_subset.mp h
  obtain ⟨t, hT⟩ := ht
  have hxt := eq x hx hn t hT
  have sub : C ⊆ insert x S := by
    intro z hz
    by_cases hs : z ∈ S
    · exact mem_insert_of_mem hs
    · have := eq z hz hs t hT
      exact mem_insert.mpr (Or.inl (by omega))
  have one : T ⊆ {t} := by
    intro w hw
    have := eq x hx hn w hw
    exact mem_singleton.mpr (by omega)
  exact Or.inr ⟨(card_le_card sub).trans (by rw [card_insert_of_notMem hn]; omega),
    (card_le_card one).trans (by simp)⟩

private theorem sixAway : Away 6 17 := by
  intro j hlo hhi
  omega

private theorem fiveAway : Away 5 17 := by
  intro j hlo hhi
  omega

private theorem tauFree (r6 : RowSix) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1)
    (ht : (fiber W (17*u)).Nonempty) (hx : (fiber W (25*u)).Nonempty) :
    Free 6 (fiber W u) := by
  intro G hG hc ha
  obtain ⟨t, hT⟩ := ht
  obtain ⟨x, hX⟩ := hx
  obtain ⟨j, b, hj, hj', hb, hb', he, _⟩ :=
    r6 hw hu hG hc ha t hT x hX sixAway (by decide) (by decide)
  interval_cases b <;> omega

private theorem tauForms (r5 : RowFive) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1)
    (hsize : (1 ≤ (fiber W (17*u)).card ∧ 7 ≤ (fiber W (25*u)).card) ∨
      (2 ≤ (fiber W (17*u)).card ∧ 6 ≤ (fiber W (25*u)).card)) :
    ∀ y ∈ fiber W (-3*u), TauC (fiber W u) y := by
  intro y hy G hG hc ha
  by_contra hn
  have away : Away2 17 25 := by
    intro j b hj hj' hb hb'
    interval_cases b <;> omega
  have h := fiveExceptions (C := fiber W (25*u)) (T := fiber W (17*u))
    (y := y) hc (card_pos.mp (by omega)) (by
      intro x hx t ht
      obtain ⟨j, b, c, hj, hj', hb, hb', hc₁, hc₂, he, hf⟩ :=
        r5 hw hu hG hc ha t ht x hx y hy fiveAway away (by decide) (by decide) (by decide)
      have cases : (j = -3 ∧ b = 0 ∧ c = 0) ∨ (j = 4 ∧ b = 0 ∧ c = 1) ∨
          (j = 5 ∧ b = 1 ∧ c = -1) := by
        interval_cases b <;> interval_cases c <;> omega
      rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd (by simpa using hf) hn
      · exact Or.inl (by simpa using hf)
      · exact Or.inr (by simpa using hf))
  omega

theorem tauBound (r6 : RowSix) (r5 : RowFive) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1) :
    Around W u (fun a y _ _ t _ x _ => 9 ≤ a →
      ((1 ≤ t ∧ 7 ≤ x) ∨ (2 ≤ t ∧ 6 ≤ x)) → a + y ≤ 16 ∧ (11 ≤ a → a + y ≤ 15)) := by
  unfold Around count32
  intro ha hs
  have free := tauFree r6 hw hu (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have result := CL_tau free ha (tauForms r5 hw hu hs)
  omega

private theorem betaFree (r6 : RowSix) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1)
    (ht : (fiber W (17*u)).Nonempty) (hz : 7 ≤ (fiber W (9*u)).card) :
    Free 6 (fiber W u) := by
  intro G hG hc ha
  obtain ⟨t, hT⟩ := ht
  have eq : ∀ z ∈ fiber W (9*u), -(z + t) = G.sum id := by
    intro z hZ
    obtain ⟨j, b, hj, hj', hb, hb', he, hf⟩ :=
      r6 hw hu hG hc ha t hT z hZ sixAway (by decide) (by decide)
    obtain ⟨rfl, rfl⟩ : j = -6 ∧ b = -1 := by interval_cases b <;> omega
    exact form_top (G := G) (by rw [hc]; simpa using form_neg hf)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by omega : 1 < (fiber W (9*u)).card)
  have := eq x hx
  have := eq y hy
  omega

private theorem betaForms (r5 : RowFive) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1) (hz : 7 ≤ (fiber W (9*u)).card)
    {v : ℤ} (hv : v ∈ fiber W (13*u)) {t : ℤ} (ht : t ∈ fiber W (17*u))
    {G : Finset ℤ} (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G) :
    Form G 4 (t - v) ∨ Form G (-2) (v + t) := by
  by_contra hn
  have away : Away2 17 9 := by
    intro j b hj hj' hb hb'
    interval_cases b <;> omega
  have h := fiveExceptions (C := fiber W (9*u)) (T := {t}) (y := v) hc
    (singleton_nonempty t) (by
      intro z hz' t' ht'
      have teq : t' = t := mem_singleton.mp ht'
      subst t'
      obtain ⟨j, b, c, hj, hj', hb, hb', hc₁, hc₂, he, hf⟩ :=
        r5 hw hu hG hc ha t ht z hz' v hv fiveAway away (by decide) (by decide) (by decide)
      have cases : (j = -4 ∧ b = 1 ∧ c = 0) ∨ (j = -2 ∧ b = -1 ∧ c = 0) ∨
          (j = 4 ∧ b = 0 ∧ c = 1) ∨ (j = 5 ∧ b = 1 ∧ c = -1) := by
        interval_cases b <;> interval_cases c <;> omega
      rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (hn (Or.inl (by simpa using form_neg hf))).elim
      · exact (hn (Or.inr (by simpa using hf))).elim
      · exact Or.inl (by simpa using hf)
      · exact Or.inr (by simpa using hf))
  omega

private theorem betaDiv {W : Finset ℤ} {u : ℤ} (hu : u % 4 = 1)
    {s : ℤ} (hs : 0 < s) {x y : ℤ} (hx : x ∈ fiber W u) (hy : y ∈ fiber W u)
    (hd : s ∣ y - x) (ho : ((y - x) / s) % 2 = 1)
    {t : ℤ} (ht : t ∈ fiber W (17*u)) : ¬ s ∣ t - x := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, Int.mul_ediv_cancel_left _ hs.ne'] at ho
  have cop : IsCoprime (2 : ℤ) k := ⟨-(k/2), 1, by omega⟩
  have cop32 : IsCoprime (32 : ℤ) k := by
    rw [show (32 : ℤ) = 2^5 by decide]
    exact cop.pow_left
  have xmod := (mem_filter.mp hx).2
  have ymod := (mem_filter.mp hy).2
  have tmod := (mem_filter.mp ht).2
  have div : (32 : ℤ) ∣ s := cop32.dvd_of_dvd_mul_right (by rw [← hk]; omega)
  intro bad
  have := dvd_trans div bad
  omega

private theorem betaBound (r6 : RowSix) (r5 : RowFive) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1) (ha : 12 ≤ (fiber W u).card)
    (hz : 7 ≤ (fiber W (9*u)).card) (k : ℕ) (hk : k ≤ (fiber W (17*u)).card)
    (hlo : 7 ≤ k) (hhi : k ≤ 8) : (fiber W (13*u)).card + k ≤ 17 := by
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hk
  have free := betaFree r6 hw hu (card_pos.mp (by omega)) hz
  rw [← hUc]
  exact CL_beta53 free ha (by omega) (by omega)
    (fun _ hs _ hx _ hy hd ho _ ht => betaDiv hu hs hx hy hd ho (hU ht))
    (fun _ hv _ ht _ hG hc haff => betaForms r5 hw hu hz hv (hU ht) hG hc haff)

theorem fiveLocal (r6 : RowSix) (r5 : RowFive) {W : Finset ℤ} {u : ℤ}
    (hw : Test65 W) (hu : u % 4 = 1) :
    Around W u (fun a y z _ t v x _ => (12 ≤ a → 7 ≤ t → 7 ≤ z → v ≤ 10) ∧
      (12 ≤ a → 8 ≤ t → 7 ≤ z → v ≤ 9) ∧ (9 ≤ a → 2 ≤ t → 6 ≤ x → a + y ≤ 16)) := by
  unfold Around count32
  refine ⟨?_, ?_, ?_⟩
  · intro ha ht hz
    have := betaBound r6 r5 hw hu ha hz 7 ht (by decide) (by decide)
    omega
  · intro ha ht hz
    have := betaBound r6 r5 hw hu ha hz 8 ht (by decide) (by decide)
    omega
  · intro ha ht hx
    exact (tauBound r6 r5 hw hu ha (Or.inr ⟨ht, hx⟩)).1


end Private963

-- CountProof
-- Replay the frozen support trees. The variables in each branch are predecessors.
namespace Private963
namespace CountAux

private structure C (a y z p t v x q : ℕ) : Prop where
  total : a+y+z+p+t+v+x+q = 65
  l0 : Local a y z p t v x q
  l1 : Local y z p t v x q a
  l2 : Local z p t v x q a y
  l3 : Local p t v x q a y z
  l4 : Local t v x q a y z p
  l5 : Local v x q a y z p t
  l6 : Local x q a y z p t v
  l7 : Local q a y z p t v x

private lemma C.r {a y z p t v x q : ℕ} (h : C a y z p t v x q) :
    C y z p t v x q a :=
  ⟨by have := h.total; omega, h.l1, h.l2, h.l3, h.l4, h.l5, h.l6, h.l7, h.l0⟩

private lemma pl {a b c : ℕ} (h : 14 ≤ a → b*c ≤ 1) :
    a ≤ 13 ∨ b ≤ 1 ∨ c ≤ 0 := by
  by_cases ha : 14 ≤ a
  · by_cases hb : 2 ≤ b
    · have := Nat.mul_le_mul_right c hb
      have := h ha
      omega
    · omega
  · omega

private lemma pr {a b c : ℕ} (h : 14 ≤ a → b*c ≤ 1) :
    a ≤ 13 ∨ c ≤ 1 ∨ b ≤ 0 :=
  pl (by rw [Nat.mul_comm c b]; exact h)

private lemma m0 (h:C 0 0 0 0 0 0 0 0):False:=by
 have:=h.total
 omega
private lemma m1 {a:ℕ} (h:C (a+1) 0 0 0 0 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 omega
private lemma m2 {a y:ℕ} (h:C (a+1) (y+1) 0 0 0 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l1.opp
 omega
private lemma m3 {a z:ℕ} (h:C (a+1) 0 (z+1) 0 0 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l2.opp
 omega
private lemma m4 {a p:ℕ} (h:C (a+1) 0 0 (p+1) 0 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l3.opp
 omega
private lemma m5 {a t:ℕ} (h:C (a+1) 0 0 0 (t+1) 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 omega
private lemma m6 {a y z:ℕ} (h:C (a+1) (y+1) (z+1) 0 0 0 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:z≤31:=by have:=h.l2.opp;omega
 have:z≤12:=by have:=h.l2.sx;omega
 have:=h.l1.adj28
 have:=h.l0.opp25
 omega
private lemma m7 {a y p:ℕ} (h:C (a+1) (y+1) 0 (p+1) 0 0 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:p≤31:=by have:=h.l3.opp;omega
 by_cases y≤23
 have:=h.l0.adj28
 have:=pl h.l3.xv
 omega
 have:=h.l1.opp25
 have:=h.l1.adj28
 omega
private lemma m8 {a z p:ℕ} (h:C (a+1) 0 (z+1) (p+1) 0 0 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:z≤31:=by have:=h.l2.opp;omega
 by_cases z≤23
 have:=h.l0.zp
 have:=h.l3.adj28
 omega
 have:=h.l2.opp25
 have:=h.l3.adj28
 omega
private lemma m9 {a y t:ℕ} (h:C (a+1) (y+1) 0 0 (t+1) 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l1.opp
 omega
private lemma m10 {a z t:ℕ} (h:C (a+1) 0 (z+1) 0 (t+1) 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l2.opp
 omega
private lemma m11 {a p t:ℕ} (h:C (a+1) 0 0 (p+1) (t+1) 0 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l3.opp
 omega
private lemma m12 {a z v:ℕ} (h:C (a+1) 0 (z+1) 0 0 (v+1) 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:v≤31:=by have:=h.l1.opp;omega
 have:a≤12:=by have:=h.l0.sz;omega
 have:z≤26:=by have:=h.l2.adj28;omega
 have:=h.l2.opp25
 have:=h.l1.adj28
 omega
private lemma m13 {a y z p:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) 0 0 0 0):False:=by
 have:=h.total
 have:z≤31:=by have:=h.l2.opp;omega
 have:a≤23:=by have:=h.l0.af;omega
 by_cases a≤0
 by_cases y≤23
 by_cases z≤26
 by_cases p≤26
 have:=pl h.l3.xv
 have:=h.l2.sx
 omega
 have:=h.l3.adj28
 have:=pl h.l3.xv
 omega
 have:y+z≤38:=by have:=h.l2.adj28;omega
 have:=pl h.l3.xv
 have:=h.l3.adj28
 omega
 have:p≤0:=by have:=h.l1.opp25;omega
 have:z≤26:=by have:=h.l2.adj28;omega
 have:=h.l2.sx
 have:=h.l1.large
 omega
 have:z≤23:=by have:=h.l2.opp25;omega
 have:p≤12:=by have:=pr h.l3.xv;omega
 have:z≤12:=by have:=h.l2.sx;omega
 by_cases y≤23
 have:=h.l0.large
 have:=h.l1.large
 omega
 have:=h.l1.opp25
 have:=h.l1.large
 omega
private lemma m14 {a y z t:ℕ} (h:C (a+1) (y+1) (z+1) 0 (t+1) 0 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:z≤23:=by have:=h.l2.opp25;omega
 have:y≤26:=by have:=h.l1.adj28;omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:=pr h.l4.tx
 have:=h.l2.sx
 omega
private lemma m15 {a y p t:ℕ} (h:C (a+1) (y+1) 0 (p+1) (t+1) 0 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:p≤31:=by have:=h.l3.opp;omega
 by_cases y≤23
 have:=h.l0.adj28
 have:=pl h.l3.xv
 omega
 have:=h.l1.opp25
 have:=h.l1.adj28
 omega
private lemma m16 {a z p t:ℕ} (h:C (a+1) 0 (z+1) (p+1) (t+1) 0 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:z≤23:=by have:=h.l2.opp25;omega
 have:p≤23:=by have:=h.l3.af;omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:a≤12:=by have:=pr h.l0.tz;omega
 have:=h.l2.large
 have:=h.l3.large
 omega
private lemma m17 {a y z v:ℕ} (h:C (a+1) (y+1) (z+1) 0 0 (v+1) 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:y+v≤30:=by have:=h.l1.opp;omega
 by_cases a≤23
 have:z≤26:=by have:=h.l2.adj28;omega
 have:z≤23:=by have:=h.l2.opp25;omega
 have:y+v≤25:=by have:=h.l1.adj28;omega
 have:=h.l0.sz
 have:=h.l2.sx
 omega
 have:=h.l0.opp25
 have:=h.l1.adj28
 omega
private lemma m18 {a y p v:ℕ} (h:C (a+1) (y+1) 0 (p+1) 0 (v+1) 0 0):False:=by
 have:=h.total
 have:a≤31:=by have:=h.l0.opp;omega
 have:p≤31:=by have:=h.l3.opp;omega
 by_cases y+v≤22
 have:=h.l0.adj28
 have:=pr h.l3.xv
 omega
 have:=h.l1.opp25
 have:=h.l1.adj28
 omega
private lemma m19 {a z p v:ℕ} (h:C (a+1) 0 (z+1) (p+1) 0 (v+1) 0 0):False:=by
 have:=h.total
 have:v≤31:=by have:=h.l1.opp;omega
 have:z≤31:=by have:=h.l2.opp;omega
 have:p≤15:=by have:=h.l3.cz;omega
 by_cases z≤23
 have:p≤12:=by have:=h.l3.sz;omega
 by_cases a≤26
 have:=h.l0.sz
 have:=pr h.l5.xv
 omega
 have:=h.l0.adj28
 have:=h.l0.sz
 omega
 have:=h.l2.opp25
 have:=pr h.l5.xv
 omega
private lemma m20 {a y t v:ℕ} (h:C (a+1) (y+1) 0 0 (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l1.opp
 omega
private lemma m21 {a z t v:ℕ} (h:C (a+1) 0 (z+1) 0 (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:z≤23:=by have:=h.l2.opp25;omega
 have:v≤26:=by have:=h.l1.adj28;omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:=h.l5.pq1
 have:=h.l2.zp
 omega
private lemma m22 {a z t x:ℕ} (h:C (a+1) 0 (z+1) 0 (t+1) 0 (x+1) 0):False:=by
 have:=h.total
 have:=h.l0.opp
 have:=h.l2.opp
 omega
private lemma m23 {a y z p t:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) (t+1) 0 0 0):False:=by
 have:=h.total
 have:p≤31:=by have:=h.l3.opp;omega
 have:a≤23:=by have:=h.l0.af;omega
 by_cases z≤0
 by_cases y≤0
 have:=h.l0.adj28
 omega
 have:p≤23:=by have:=h.l3.opp25;omega
 have:t≤12:=by have:=pr h.l4.xv;omega
 by_cases p≤12
 by_cases y≤23
 have:=pl h.l0.tz
 omega
 have:p≤0:=by have:=h.l1.opp25;omega
 have:=h.l1.large
 have:=pl h.l0.tz
 omega
 have:=h.l1.opp25
 have:=pr h.l3.xv
 omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:t≤12:=by have:=pr h.l4.tx;omega
 have:a≤12:=by have:=pr h.l0.tz;omega
 by_cases p≤12
 have:z≤15:=by have:=h.l2.cx;omega
 have:z≤12:=by have:=h.l2.sx;omega
 by_cases y≤23
 have:=h.l1.pq2
 have:=h.l1.large
 omega
 have:=h.l1.opp25
 have:=h.l1.large
 omega
 have:y≤23:=by have:=h.l1.opp25;omega
 have:a≤0:=by have:=pr h.l3.xv;omega
 have:y+z≤20:=by have:=h.l3.sx;omega
 have:=h.l3.opp25
 have:=h.l3.adj28
 omega
private lemma m24 {a y z p v:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) 0 (v+1) 0 0):False:=by
 have:=h.total
 have:y+v≤30:=by have:=h.l1.opp;omega
 have:p≤23:=by have:=h.l3.opp25;omega
 have:y≤23:=by have:=h.l1.af;omega
 by_cases p≤0
 have:a≤15:=by have:=h.l0.cz;omega
 have:v≤12:=by have:=pr h.l5.xv;omega
 have:a≤12:=by have:=h.l0.sz;omega
 have:=h.l2.sx
 have:=h.l2.cx
 omega
 have:y+v≤22:=by have:=h.l1.opp25;omega
 have:y≤12:=by have:=pr h.l1.tz;omega
 by_cases p≤12
 have:a≤15:=by have:=h.l0.cz;omega
 have:v≤12:=by have:=pr h.l5.xv;omega
 have:a≤12:=by have:=h.l0.sz;omega
 have:=h.l2.sx
 have:=h.l2.cx
 omega
 have:a≤0:=by have:=pr h.l3.xv;omega
 have:=pr h.l5.xv
 have:=h.l3.sx
 omega
private lemma m25 {a y z t v:ℕ} (h:C (a+1) (y+1) (z+1) 0 (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 by_cases z≤0
 have:=h.l1.adj28
 omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:t≤12:=by have:=pr h.l4.tx;omega
 by_cases z≤12
 have:=h.l1.adj28
 omega
 have:a+y≤20:=by have:=h.l2.sx;omega
 have:=h.l2.pq1
 have:=h.l2.cx
 omega
private lemma m26 {a y p t v:ℕ} (h:C (a+1) (y+1) 0 (p+1) (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:p≤23:=by have:=h.l3.opp25;omega
 have:y+v≤25:=by have:=h.l1.adj28;omega
 have:y+v≤22:=by have:=h.l1.opp25;omega
 have:a+t≤25:=by have:=h.l0.adj28;omega
 have:v≤12:=by have:=pr h.l5.tx;omega
 have:y≤0:=by have:=pl h.l3.xv;omega
 have:=pr h.l3.xv
 have:=h.l4.af
 omega
private lemma m27 {a z p t v:ℕ} (h:C (a+1) 0 (z+1) (p+1) (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:z≤23:=by have:=h.l2.opp25;omega
 by_cases z≤0
 by_cases a+t≤25
 by_cases v≤26
 have:v≤12:=by have:=pl h.l5.xv;omega
 have:a+v≤20:=by have:=h.l3.sz;omega
 have:=h.l4.sx
 have:=h.l3.cz
 omega
 have:=h.l1.adj28
 have:=pl h.l5.xv
 omega
 have:a+p+t≤37:=by have:=h.l0.adj28;omega
 have:=pl h.l5.xv
 have:=h.l1.adj28
 omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:a≤12:=by have:=pr h.l0.tz;omega
 have:v≤12:=by have:=pr h.l5.xv;omega
 have:t≤12:=by have:=h.l4.sx;omega
 by_cases p≤12
 by_cases z≤18
 have:=h.l4.tau
 have:=h.l0.beta7
 omega
 have:z+p≤30:=by have:=h.l2.large;omega
 have:=h.l4.tau
 have:=h.l0.beta7
 omega
 have:a+v≤20:=by have:=h.l3.sz;omega
 by_cases p≤15
 by_cases z≤18
 have:=h.l4.tau
 have:=h.l3.cut
 omega
 have:=h.l2.large
 have:=h.l4.tau
 omega
 have:a+p+v≤29:=by have:=h.l3.cz;omega
 have:z+p≤30:=by have:=h.l2.large;omega
 have:=h.l3.cut
 have:=h.l4.tau
 omega
private lemma m28 {a y z t x:ℕ} (h:C (a+1) (y+1) (z+1) 0 (t+1) 0 (x+1) 0):False:=by
 have:=h.total
 have:y≤31:=by have:=h.l1.opp;omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:z+x≤22:=by have:=h.l2.opp25;omega
 by_cases a≤0
 have:x≤12:=by have:=pr h.l6.tx;omega
 by_cases t≤12
 have:=h.l1.large
 omega
 have:=pr h.l4.tx
 have:=pr h.l4.tz
 omega
 have:z≤12:=by have:=pr h.l2.tx;omega
 have:x≤12:=by have:=pr h.l6.tz;omega
 have:t≤5:=by have:=h.l1.pq2;omega
 by_cases a≤12
 have:=h.l1.large
 omega
 have:=pr h.l0.tx
 have:=h.l1.large
 omega
private lemma m29 {a y p t x:ℕ} (h:C (a+1) (y+1) 0 (p+1) (t+1) 0 (x+1) 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.opp;omega
 have:p≤31:=by have:=h.l3.opp;omega
 have:x≤23:=by have:=h.l2.opp25;omega
 have:y≤15:=by have:=h.l1.cz;omega
 by_cases x≤0
 have:=h.l0.adj28
 have:=pl h.l3.xv
 omega
 have:a+t≤22:=by have:=h.l0.opp25;omega
 have:a≤12:=by have:=pr h.l0.tx;omega
 have:t≤12:=by have:=pr h.l4.tz;omega
 have:y≤12:=by have:=h.l1.sz;omega
 by_cases p≤12
 have:=pl h.l6.xv
 omega
 have:y≤0:=by have:=pl h.l3.xv;omega
 have:=pr h.l3.xv
 have:=pl h.l6.xv
 omega
set_option maxHeartbeats 1500000 in
private lemma b0 {p t v x q:ℕ} (hs:support 0 0 0 p t v x q≤5)(h:C 0 0 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m0 h
 exact m1 h.r.r.r.r.r.r.r
 exact m1 h.r.r.r.r.r.r
 exact m2 h.r.r.r.r.r.r
 exact m1 h.r.r.r.r.r
 exact m3 h.r.r.r.r.r
 exact m2 h.r.r.r.r.r
 exact m6 h.r.r.r.r.r
 exact m1 h.r.r.r.r
 exact m4 h.r.r.r.r
 exact m3 h.r.r.r.r
 exact m8 h.r.r.r.r
 exact m2 h.r.r.r.r
 exact m7 h.r.r.r.r
 exact m6 h.r.r.r.r
 exact m13 h.r.r.r.r
 exact m1 h.r.r.r
 exact m5 h.r.r.r
 exact m4 h.r.r.r
 exact m11 h.r.r.r
 exact m3 h.r.r.r
 exact m10 h.r.r.r
 exact m8 h.r.r.r
 exact m16 h.r.r.r
 exact m2 h.r.r.r
 exact m9 h.r.r.r
 exact m7 h.r.r.r
 exact m15 h.r.r.r
 exact m6 h.r.r.r
 exact m14 h.r.r.r
 exact m13 h.r.r.r
 exact m23 h.r.r.r
set_option maxHeartbeats 1500000 in
private lemma b1 {a p t v x q:ℕ} (hs:support (a+1) 0 0 p t v x q≤5)(h:C (a+1) 0 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m1 h
 exact m2 h.r.r.r.r.r.r.r
 exact m3 h.r.r.r.r.r.r
 exact m6 h.r.r.r.r.r.r
 exact m4 h.r.r.r.r.r
 exact m8 h.r.r.r.r.r
 exact m7 h.r.r.r.r.r
 exact m13 h.r.r.r.r.r
 exact m5 h
 exact m11 h.r.r.r.r
 exact m10 h.r.r.r.r
 exact m16 h.r.r.r.r
 exact m9 h.r.r.r.r
 exact m15 h.r.r.r.r
 exact m14 h.r.r.r.r
 exact m23 h.r.r.r.r
 exact m4 h
 exact m9 h.r.r.r.r.r.r.r
 exact m12 h.r.r.r.r.r.r
 exact m17 h.r.r.r.r.r.r
 exact m12 h.r.r.r
 exact m21 h.r.r.r
 exact m19 h.r.r.r
 exact m27 h.r.r.r
 exact m11 h
 exact m20 h.r.r.r
 exact m18 h.r.r.r
 exact m26 h.r.r.r
 exact m17 h.r.r.r
 exact m25 h.r.r.r
 exact m24 h.r.r.r
set_option maxHeartbeats 1500000 in
private lemma b2 {y p t v x q:ℕ} (hs:support 0 (y+1) 0 p t v x q≤5)(h:C 0 (y+1) 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m1 h.r
 exact m3 h.r.r.r.r.r.r.r
 exact m4 h.r.r.r.r.r.r
 exact m7 h.r.r.r.r.r.r
 exact m5 h.r
 exact m10 h.r.r.r.r.r
 exact m9 h.r.r.r.r.r
 exact m14 h.r.r.r.r.r
 exact m4 h.r
 exact m12 h.r.r.r.r.r.r.r
 exact m12 h.r.r.r.r
 exact m19 h.r.r.r.r
 exact m11 h.r
 exact m18 h.r.r.r.r
 exact m17 h.r.r.r.r
 exact m24 h.r.r.r.r
 exact m3 h.r
 exact m10 h.r.r.r.r.r.r.r
 exact m12 h.r
 exact m18 h.r.r.r.r.r.r
 exact m10 h.r
 exact m22 h.r
 exact m21 h.r
 exact m28 h.r.r.r.r.r
 exact m8 h.r
 exact m21 h.r.r.r.r.r.r.r
 exact m19 h.r
 exact m29 h.r.r.r
 exact m16 h.r
 exact m28 h.r.r.r
 exact m27 h.r
set_option maxHeartbeats 1500000 in
private lemma b3 {a y p t v x q:ℕ} (hs:support (a+1) (y+1) 0 p t v x q≤5)(h:C (a+1) (y+1) 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m2 h
 exact m6 h.r.r.r.r.r.r.r
 exact m8 h.r.r.r.r.r.r
 exact m13 h.r.r.r.r.r.r
 exact m11 h.r.r.r.r.r
 exact m16 h.r.r.r.r.r
 exact m15 h.r.r.r.r.r
 exact m23 h.r.r.r.r.r
 exact m9 h
 exact m17 h.r.r.r.r.r.r.r
 exact m21 h.r.r.r.r
 exact m27 h.r.r.r.r
 exact m20 h
 exact m26 h.r.r.r.r
 exact m25 h.r.r.r.r
 exact m7 h
 exact m14 h.r.r.r.r.r.r.r
 exact m19 h.r.r.r.r.r.r
 exact m24 h.r.r.r.r.r.r
 exact m18 h
 exact m28 h.r.r.r.r.r.r.r
 exact m29 h.r.r.r.r.r
 exact m15 h
 exact m25 h.r.r.r.r.r.r.r
 exact m29 h
 exact m26 h
set_option maxHeartbeats 1500000 in
private lemma b4 {z p t v x q:ℕ} (hs:support 0 0 (z+1) p t v x q≤5)(h:C 0 0 (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m1 h.r.r
 exact m4 h.r.r.r.r.r.r.r
 exact m5 h.r.r
 exact m9 h.r.r.r.r.r.r
 exact m4 h.r.r
 exact m12 h.r.r.r.r.r
 exact m11 h.r.r
 exact m17 h.r.r.r.r.r
 exact m3 h.r.r
 exact m12 h.r.r
 exact m10 h.r.r
 exact m21 h.r.r
 exact m8 h.r.r
 exact m19 h.r.r
 exact m16 h.r.r
 exact m27 h.r.r
 exact m2 h.r.r
 exact m11 h.r.r.r.r.r.r.r
 exact m9 h.r.r
 exact m20 h.r.r
 exact m7 h.r.r
 exact m18 h.r.r
 exact m15 h.r.r
 exact m26 h.r.r
 exact m6 h.r.r
 exact m17 h.r.r
 exact m14 h.r.r
 exact m25 h.r.r
 exact m13 h.r.r
 exact m24 h.r.r
 exact m23 h.r.r
set_option maxHeartbeats 1500000 in
private lemma b5 {a z p t v x q:ℕ} (hs:support (a+1) 0 (z+1) p t v x q≤5)(h:C (a+1) 0 (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m3 h
 exact m7 h.r.r.r.r.r.r.r
 exact m10 h.r.r.r.r.r.r
 exact m14 h.r.r.r.r.r.r
 exact m12 h
 exact m19 h.r.r.r.r.r
 exact m18 h.r.r.r.r.r
 exact m24 h.r.r.r.r.r
 exact m10 h
 exact m18 h.r.r.r.r.r.r.r
 exact m22 h
 exact m28 h.r.r.r.r.r.r
 exact m21 h
 exact m29 h.r.r.r.r
 exact m28 h.r.r.r.r
 exact m8 h
 exact m15 h.r.r.r.r.r.r.r
 exact m21 h.r.r.r.r.r.r
 exact m25 h.r.r.r.r.r.r
 exact m19 h
 exact m29 h.r.r.r.r.r.r.r
 exact m29 h.r.r
 exact m16 h
 exact m26 h.r.r.r.r.r.r.r
 exact m28 h.r.r
 exact m27 h
set_option maxHeartbeats 1500000 in
private lemma b6 {y z p t v x q:ℕ} (hs:support 0 (y+1) (z+1) p t v x q≤5)(h:C 0 (y+1) (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m2 h.r
 exact m8 h.r.r.r.r.r.r.r
 exact m11 h.r.r.r.r.r.r
 exact m15 h.r.r.r.r.r.r
 exact m9 h.r
 exact m21 h.r.r.r.r.r
 exact m20 h.r
 exact m25 h.r.r.r.r.r
 exact m7 h.r
 exact m19 h.r.r.r.r.r.r.r
 exact m18 h.r
 exact m29 h.r.r.r.r.r.r
 exact m15 h.r
 exact m29 h.r
 exact m26 h.r
 exact m6 h.r
 exact m16 h.r.r.r.r.r.r.r
 exact m17 h.r
 exact m26 h.r.r.r.r.r.r
 exact m14 h.r
 exact m28 h.r
 exact m25 h.r
 exact m13 h.r
 exact m27 h.r.r.r.r.r.r.r
 exact m24 h.r
 exact m23 h.r
set_option maxHeartbeats 1500000 in
private lemma b7 {a y z p t v x q:ℕ} (hs:support (a+1) (y+1) (z+1) p t v x q≤5)(h:C (a+1) (y+1) (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m6 h
 exact m13 h.r.r.r.r.r.r.r
 exact m16 h.r.r.r.r.r.r
 exact m23 h.r.r.r.r.r.r
 exact m17 h
 exact m27 h.r.r.r.r.r
 exact m26 h.r.r.r.r.r
 exact m14 h
 exact m24 h.r.r.r.r.r.r.r
 exact m28 h
 exact m25 h
 exact m13 h
 exact m23 h.r.r.r.r.r.r.r
 exact m27 h.r.r.r.r.r.r
 exact m24 h
 exact m23 h
end CountAux
open CountAux
theorem sparseCount : SparseCount := by
 intro a y z p t v x q ht hs h0 h1 h2 h3 h4 h5 h6 h7
 have h:C a y z p t v x q:=⟨ht,h0,h1,h2,h3,h4,h5,h6,h7⟩
 clear ht h0 h1 h2 h3 h4 h5 h6 h7
 cases a <;> cases y <;> cases z
 exact b0 hs h
 exact b4 hs h
 exact b2 hs h
 exact b6 hs h
 exact b1 hs h
 exact b5 hs h
 exact b3 hs h
 exact b7 hs h
end Private963

-- DiffProof
-- W33 is due to @jleguina (PR 67185), with contributions credited
-- to @dasante78 in Core963. The proof uses the normalization pattern
-- of AdjacentProof and the pair count of OuterProof.card_form5_seven.
open Finset W33
namespace Private963

-- A form two below the size omits a pair or reverses one coefficient.
-- The diagonal pairs of sym2 handle the second case.
private lemma diff_pair {D : Finset ℤ} {j v : ℤ} (hc : (D.card : ℤ) = j + 2)
    (h : Form D j v) : v ∈ D.sym2.image (fun z => D.sum id - z.add) := by
  obtain ⟨T, hT, S, hS, hd, hcard, hsum⟩ := h
  have hle : T.card + S.card ≤ D.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset hT hS)
  have hc' := card_sdiff_of_subset hT
  have he := sum_sdiff hT (f := id)
  rcases show S.card = 0 ∨ S.card = 1 by omega with h0 | h1
  · obtain ⟨a, b, hab, hab'⟩ := card_eq_two.mp (show (D \ T).card = 2 by omega)
    have hsub : ({a,b} : Finset ℤ) ⊆ D := hab' ▸ sdiff_subset
    refine mem_image.mpr ⟨s(a, b), mk_mem_sym2_iff.mpr
      ⟨hsub (by simp), hsub (by simp)⟩, ?_⟩
    rw [hab', sum_pair hab, id_eq, id_eq] at he
    rw [card_eq_zero.mp h0, sum_empty] at hsum
    rw [Sym2.add_mk]
    linarith only [he, hsum]
  · have hsub : S ⊆ D \ T := fun x hx =>
      mem_sdiff.mpr ⟨hS hx, fun ht => disjoint_left.mp hd ht hx⟩
    have heq : D \ T = S := (eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have ha := hS (mem_singleton_self a)
    refine mem_image.mpr ⟨s(a, a), mk_mem_sym2_iff.mpr ⟨ha, ha⟩, ?_⟩
    rw [heq, sum_singleton, id_eq] at he
    rw [sum_singleton, id_eq] at hsum
    rw [Sym2.add_mk]
    linarith only [he, hsum]

theorem cardForm4Six {D T : Finset ℤ} (hc : D.card = 6) (hh : ∀ t ∈ T, Form D 4 t) :
    T.card ≤ 21 := by
  have hsub : T ⊆ D.sym2.image (fun z => D.sum id - z.add) :=
    fun t ht => diff_pair (by omega) (hh t ht)
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_sym2, hc]; decide))

-- Bound the odd normalized targets by the ordered sum and difference lemma.
private lemma diff_odd {G B O : Finset ℤ} (hc : G.card = 5) (hb : B.Nonempty)
    (h : ∀ t ∈ O, ∀ b ∈ B, Form G 3 (t-b) ∨ t+b = G.sum id) :
    O.card + B.card ≤ 18 ∨ O.card = 0 := by
  let P := G.sym2.image (fun z => G.sum id - z.add)
  have hp : P.card ≤ 15 := card_image_le.trans (by rw [card_sym2,hc]; decide)
  have grid : ∀ t ∈ O, ∀ d ∈ B.image Neg.neg, t+d ∈ P ∨ t-d-0 ∈ ({G.sum id} : Finset ℤ) := by
    intro t ht d hd
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hd
    rcases h t ht b hb' with hf | he
    · left
      rw [← sub_eq_add_neg]
      exact diff_pair (by omega) hf
    · right
      rw [mem_singleton, sub_zero, sub_neg_eq_add, he]
  have hbound := trans_exc2 grid
  rw [card_image_of_injective _ neg_injective, card_singleton] at hbound
  have := card_pos.mpr hb
  omega

-- A target common to the affine sixes has the same scaling for every six.
private lemma diff_move {A Y T : Finset ℤ} {q r : ℤ} (hq : q ≠ 0)
    (hA : A = Y.image (aff r q)) (hY : 14 ≤ Y.card) (hh : Common 6 4 A T) :
    ∃ U, U.card = T.card ∧ Common 6 4 Y U := by
  obtain ⟨D, hD, hc, ha⟩ := exists_aff_six hY
  have move := fun t ht => transfer_forms hq hA (hh t ht) hD hc ha
  choose! f he hf using move
  refine ⟨T.image f, card_image_of_injOn ?_, ?_⟩
  · intro t ht t' ht' eq
    exact (he t ht).trans (by rw [eq, ← he t' ht'])
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact hf t ht

-- The two parts of the common target set have complementary bounds.
-- Even targets together with E cost at most 13, odd targets with B at most 18.
private lemma diff_normalized {E B U : Finset ℤ}
    (eE : ∀ x ∈ E, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (hb : B.Nonempty) (hle : B.card ≤ E.card) (h8 : 8 ≤ E.card)
    (fE : Free 6 E) (hh : Common 6 4 (E ∪ B) U) :
    E.card + B.card + U.card ≤ 31 := by
  have ce := card_le_13_of_free6 fE
  let U0 := U.filter (fun t => t % 2 = 0)
  let U1 := U.filter (fun t => ¬ t % 2 = 0)
  have su : U0.card + U1.card = U.card := card_filter_add_card_filter_not _
  have tree : ∀ t ∈ U, ∀ G ⊆ E, G.card = 5 → Aff G → ∀ b ∈ B,
      (t % 2 = 0 → Form G 4 t) ∧
      (t % 2 ≠ 0 → Form G 3 (t-b) ∨ t+b = G.sum id) := by
    intro t ht G hG hc ha b hb'
    have ep : ∀ x ∈ G, x % 2 = 0 % 2 := fun x hx => eE x (hG hx)
    have op := oB b hb'
    obtain ⟨hn,ha'⟩ := aff_insert_parity (a := b) ep (by omega) ha
    have h := hh t ht (insert b G) (insert_subset (mem_union_right _ hb') (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hn, hc]) ha'
    rcases (form_insert hn).mp h with h | h | h
    · have := form_parity ep h
      exact ⟨fun _ => h, fun hne => by omega⟩
    · have := form_parity ep h
      exact ⟨fun he => by omega, fun _ => Or.inl h⟩
    · have := form_parity ep h
      exact ⟨fun he => by omega, fun _ => Or.inr (form_top (by rw [hc]; exact h))⟩
  obtain ⟨G, hG, hc, ha⟩ := exists_aff_five h8
  have c0 : U0.card + E.card ≤ 13 := by
    obtain ⟨b,hb'⟩ := hb
    have evenForms : Common 5 4 E U0 := by
      intro t ht H hH hHc hHa
      obtain ⟨hu,he⟩ := mem_filter.mp ht
      exact (tree t hu H hH hHc hHa b hb').1 he
    by_cases h9 : 9 ≤ E.card
    · have hempty : U0.card = 0 := by
        by_contra hn
        obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U0.card by omega)
        exact noCommonFour9 fE h9 (evenForms t ht)
      omega
    have sub : U0 ⊆ G.image (fun g => G.sum id - g) := by
      intro t ht
      have hf := evenForms t ht G hG hc ha
      obtain ⟨g,hg,he⟩ := form_top1 (G := G) (v := t) (by rw [hc]; exact hf)
      exact mem_image.mpr ⟨g,hg,he.symm⟩
    have := (card_le_card sub).trans card_image_le
    omega
  have c1 : U1.card + B.card ≤ 18 := by
    have bound := diff_odd (O := U1) hc hb (by
      intro t ht b hb'
      obtain ⟨hu,ho⟩ := mem_filter.mp ht
      exact (tree t hu G hG hc ha b hb').2 ho)
    omega
  omega

private lemma diff_set {A Z V : Finset ℤ} (hz : 1 ≤ Z.card) (hv : 1 ≤ V.card)
    (hh : ∀ v ∈ V, ∀ z ∈ Z, ∀ D ⊆ A, D.card = 6 → Aff D → Form D 4 (v-z)) :
    ∃ T : Finset ℤ, Common 6 4 A T ∧ Z.card + V.card ≤ T.card + 1 := by
  let T := (V ×ˢ Z).image (fun p => p.1-p.2)
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨v,z⟩,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hv',hz'⟩ := mem_product.mp hp
    exact hh v hv' z hz'
  · have bound := trans_plain (T := V) (D := Z.image Neg.neg) (P := T) (by
      intro v hv' z hz'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨(v,u),mem_product.mpr ⟨hv',hu⟩,sub_eq_add_neg _ _⟩)
    rw [card_image_of_injective _ neg_injective] at bound
    omega

theorem strongDiff {A Z V : Finset ℤ} (ha : 14 ≤ A.card) (hz : 1 ≤ Z.card)
    (hv : 1 ≤ V.card) (fr : Free 7 A)
    (hh : ∀ v ∈ V, ∀ z ∈ Z, ∀ D ⊆ A, D.card = 6 → Aff D → Form D 4 (v-z)) :
    15 ≤ A.card → A.card + Z.card + V.card ≤ 32 := by
  intro h15
  obtain ⟨T,hT,hc⟩ := diff_set hz hv hh
  obtain ⟨E,B,r,q,hq,eE,oB,_,hb,hle,hs,hA,children⟩ :=
    normal_form (show 2 ≤ A.card from le_trans (by decide) ha)
  have hsize : (E ∪ B).card = A.card := by rw [hA, card_image_aff hq.ne']
  obtain ⟨U, hu, hU⟩ := diff_move hq.ne' hA (hsize.symm ▸ ha) hT
  have := diff_normalized eE oB hb hle (by omega) (children 6 fr).1 hU
  omega

theorem setDiffBounds {A Z V : Finset ℤ} (ha : 14 ≤ A.card) (hz : 1 ≤ Z.card)
    (hv : 1 ≤ V.card) (fr : Free 7 A)
    (hh : ∀ v ∈ V, ∀ z ∈ Z, ∀ D ⊆ A, D.card = 6 → Aff D → Form D 4 (v-z)) :
    Z.card + V.card ≤ 22 ∧
    (15 ≤ A.card → 6 ≤ Z.card → 6 ≤ V.card → Z.card + V.card ≤ 21) ∧
    (17 ≤ A.card → A.card + Z.card + V.card ≤ 32) := by
  obtain ⟨T,hT,hc⟩ := diff_set hz hv hh
  obtain ⟨D,hD,hDc,hDa⟩ := exists_aff_six ha
  have := cardForm4Six (T := T) hDc (fun t ht => hT t ht D hD hDc hDa)
  have bound := strongDiff ha hz hv fr hh
  omega

end Private963

-- LocalProof
open Finset W33
namespace Private963

theorem compareZ {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ z _ _ v _ _ =>
      14 ≤ a → 1 ≤ z → 1 ≤ v → z+v ≤ 22 ∧ (15 ≤ a → a+z+v ≤ 32)) := by
  unfold Around count32
  intro ha hz hv
  have fr := banFour rowSeven hw hu (Or.inl hv)
  have key : ∀ v ∈ fiber W (13*u), ∀ z ∈ fiber W (9*u), ∀ D ⊆ fiber W u,
      D.card = 6 → Aff D → Form D 4 (v-z) :=
    fun _ hv _ hz _ hs hc hf => row_zv hw hu hs hc hf hz hv
  exact ⟨(setDiffBounds ha hz hv fr key).1, strongDiff ha hz hv fr key⟩

theorem compareX {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ _ _ _ _ x q =>
      14 ≤ a → 1 ≤ x → 1 ≤ q → x+q ≤ 22 ∧ (15 ≤ a → a+x+q ≤ 32)) := by
  unfold Around count32
  intro ha hx hq
  have fr := banFour rowSeven hw hu (Or.inr (Or.inr (Or.inl hq)))
  have key : ∀ x ∈ fiber W (25*u), ∀ q ∈ fiber W (21*u), ∀ D ⊆ fiber W u,
      D.card = 6 → Aff D → Form D 4 (x-q) := by
    intro x hx q hq D hs hc hf
    simpa using form_neg (row_xq hw hu hs hc hf hx hq)
  have h₁ := (setDiffBounds ha hq hx fr key).1
  have h₂ := strongDiff ha hq hx fr key
  exact ⟨by omega, fun h => by have := h₂ h; omega⟩

theorem limitZP {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ z p _ _ _ _ => 14 ≤ a → 7 ≤ p → 1 ≤ z → z+p ≤ 28) := by
  unfold Around count32
  intro ha hp hz
  obtain ⟨D,hD,hc,hf⟩ := exists_aff_six ha
  obtain ⟨S,hs,he⟩ := atMostSix hc
  let Z := fiber W (9*u)
  let P := fiber W (5*u)
  let U := P \ S
  let T := U.image Neg.neg
  let M := (Z ×ˢ T).image (fun e => e.1+e.2)
  have ht : T.card = U.card := card_image_of_injective _ neg_injective
  have hu' : P.card - S.card ≤ U.card := le_card_sdiff _ _
  have hM : M.card ≤ 21 := by
    apply cardForm4Six hc
    intro t h
    obtain ⟨⟨z,b⟩,hzb,rfl⟩ := mem_image.mp h
    obtain ⟨hZ,hT⟩ := mem_product.mp hzb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨hP,hS⟩ := mem_sdiff.mp hp
    rcases row_zp hw hu hD hc hf hZ hP with h5|h4
    · exact absurd (he _ h5) hS
    · simpa [sub_eq_add_neg, add_comm] using form_neg h4
  have hsum := trans_plain (T := Z) (D := T) (P := M) (fun z hz t ht =>
    mem_image.mpr ⟨(z,t),mem_product.mpr ⟨hz,ht⟩,rfl⟩)
  change 7 ≤ P.card at hp
  change 1 ≤ Z.card at hz
  change Z.card + P.card ≤ 28
  omega

theorem localRules : LocalRules := by
  intro W hw u hu
  obtain ⟨-,opp,opp25,-⟩ := fourClasses W hw u hu
  have adj := adjacent W hw u hu
  have mul := strongProducts hw hu
  have zc := compareZ hw hu
  have xc := compareX hw hu
  obtain ⟨af,large⟩ := bigClass hw hu
  obtain ⟨pq1,pq2⟩ := pqCase hw hu
  obtain ⟨beta7,beta8,tau⟩ := fiveLocal rowSix rowFive hw hu
  have zp := limitZP hw hu
  unfold Around
  exact ⟨opp,opp25,adj,fun h => (mul h).1.le.trans (by decide),
    fun h => (mul h).2.1,fun h => (mul h).2.2.1,
    fun h i j => (zc h i j).1,fun h i j => (xc h i j).1,
    fun h i j => by have := (zc (by omega) (by omega) (by omega)).2 h; omega,
    fun h i j => (zc (by omega) i j).2 (by omega),
    fun h i j => (xc (by omega) i j).2 (by omega),
    af,large,pq1,pq2,beta7,beta8,zp,tau⟩

end Private963

-- Sparse963
open Finset W33
namespace Private963

abbrev CyclePred := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
def rot (R : CyclePred) : CyclePred := fun a y z p t v x q => R y z p t v x q a

lemma stepAround {W : Finset ℤ} {u : ℤ} {R : CyclePred}
    (h : Around W (-3*u) R) : Around W u (rot R) := by
  unfold Around count32 fiber at *
  unfold rot
  rw [show (-3*(-3*u))%32 = (9*u)%32 by omega,
      show (9*(-3*u))%32 = (5*u)%32 by omega,
      show (5*(-3*u))%32 = (17*u)%32 by omega,
      show (17*(-3*u))%32 = (13*u)%32 by omega,
      show (13*(-3*u))%32 = (25*u)%32 by omega,
      show (25*(-3*u))%32 = (21*u)%32 by omega,
      show (21*(-3*u))%32 = u%32 by omega] at h
  exact h

def AllBases (W : Finset ℤ) (R : CyclePred) : Prop :=
  ∀ u : ℤ, u%4=1 → Around W u R

lemma nextBase {W : Finset ℤ} {R : CyclePred} (h : AllBases W R) : AllBases W (rot R) :=
  fun u hu => stepAround (h (-3*u) (by omega))

lemma allCount {W : Finset ℤ} (hw : Test65 W) {u : ℤ} (hu : u%4=1) :
    Around W u (fun a y z p t v x q => a+y+z+p+t+v+x+q = 65) := by
  obtain ⟨sum,_,_,_⟩ := fourClasses W hw u hu
  unfold Around
  omega

theorem sparse : Sparse := by
  intro W hw u hu
  have h0 : AllBases W Local := localRules W hw
  have h1 := nextBase h0
  have h2 := nextBase h1
  have h3 := nextBase h2
  have h4 := nextBase h3
  have h5 := nextBase h4
  have h6 := nextBase h5
  have h7 := nextBase h6
  unfold Around
  by_contra! h
  exact sparseCount _ _ _ _ _ _ _ _ (allCount hw hu) (by omega)
    (h0 u hu) (h1 u hu) (h2 u hu) (h3 u hu) (h4 u hu) (h5 u hu) (h6 u hu) (h7 u hu)

end Private963

-- DenseStatement
open Finset W33
namespace Private963

def Skew (G : Finset ℤ) : Prop :=
  ∃ (H : Finset ℤ) (p h s : ℤ), H.card = 4 ∧ p ∉ H ∧ G = insert p H ∧ 0 < s ∧
    (∀ x ∈ H, x ≡ h [ZMOD 2*s]) ∧ p ≡ h+s [ZMOD 2*s]

def Ceiling (a y : ℕ) : Prop :=
  a+y ≤ 16 ∧ (11 ≤ a → a+y ≤ 15) ∧ (13 ≤ a → y = 0)

def SkewTau : Prop :=
  ∀ {A Y : Finset ℤ}, Free 6 A → 9 ≤ A.card →
    (∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Skew G → Form G (-3) y) →
    Ceiling A.card Y.card


def XVGrid : Prop :=
  ∀ (W : Finset ℤ), Test65 W → ∀ u : ℤ, u%4=1 →
    Around W u (fun a y _ _ _ v x _ =>
      9 ≤ a → 10 ≤ x → 5 ≤ v → 18 ≤ x+v → Ceiling a y)

end Private963

-- EndStatement
open Finset W33
namespace Private963

def Projection : Prop :=
  ∀ (A : Finset ℤ) (m d : ℤ), d ≠ 0 →
    (∀ i : ℤ, 0 ≤ i → i ≤ 12 → m + d * i ∈ A) →
    ∀ w b c e : ℤ, (∀ G ⊆ A, G.card = 5 → Aff G →
      Form G 2 w ∨ Form G 3 b ∨ G.sum id = c ∨ G.sum id = e) →
    w ∈ (Icc (-7 : ℤ) 7).image (fun i => 2*(m+6*d)+d*i)

structure SmallCaps (a y t x : ℕ) : Prop where
  ten : 10 ≤ a → 2 ≤ t → 3 ≤ x → y ≤ 9
  eleven : 11 ≤ a → 2 ≤ t → 2 ≤ x → y ≤ 9
  sharp : 11 ≤ a → 2 ≤ t → 3 ≤ x → y ≤ 7
  twelve : 12 ≤ a → 2 ≤ t → 1 ≤ x → y ≤ 5

structure DenseRule (a y z p t v x q : ℕ) : Prop where
  base : Local a y z p t v x q
  p14 : 14 ≤ a → 1 ≤ t → p ≤ 6
  p15 : 15 ≤ a → 1 ≤ t → p ≤ 5
  yp : 13 ≤ a → 1 ≤ t → 7 ≤ p → 1 ≤ y → y+p ≤ 16
  xp : 13 ≤ a → 1 ≤ t → 1 ≤ p → 1 ≤ x → x+p ≤ 16
  caps : SmallCaps a y t x
  tau : 9 ≤ a → ((1 ≤ t ∧ 7 ≤ x) ∨ (2 ≤ t ∧ 6 ≤ x)) → Ceiling a y
  xv : 9 ≤ a → 10 ≤ x → 5 ≤ v → 18 ≤ x+v → Ceiling a y
  zt : 9 ≤ a → 3 ≤ t → 3 ≤ z → 13 ≤ t+z → 19 ≤ t+z+min t z → Ceiling a y

def DenseFacts : Prop :=
  ∀ (W : Finset ℤ), Test65 W → ∀ u : ℤ, u % 4 = 1 → Around W u DenseRule

def DenseCount : Prop :=
  ∀ a y z p t v x q : ℕ, a+y+z+p+t+v+x+q = 65 → 6 ≤ support a y z p t v x q →
    DenseRule a y z p t v x q → DenseRule y z p t v x q a →
    DenseRule z p t v x q a y → DenseRule p t v x q a y z →
    DenseRule t v x q a y z p → DenseRule v x q a y z p t →
    DenseRule x q a y z p t v → DenseRule q a y z p t v x → False
end Private963

-- SkewProof
open Finset W33
namespace Private963

-- Normalized skew rows use a four-set and one point of the other parity.
private lemma skewInsert {H : Finset ℤ} {p c : ℤ} (hc : H.card = 4) (hp : p ∉ H)
    (hH : ∀ x ∈ H, x % 2 = c % 2) (hpc : p % 2 ≠ c % 2) : Skew (insert p H) := by
  refine ⟨H, p, c, 1, hc, hp, rfl, by decide, ?_, ?_⟩
  · intro x hx
    simpa [Int.ModEq] using hH x hx
  · simp only [Int.ModEq]
    omega

-- A positive affine scale multiplies the witnessing modulus by the same factor.
lemma skewImage {G : Finset ℤ} {r q : ℤ} (hq : 0 < q) (hg : Skew G) :
    Skew (G.image (aff r q)) := by
  obtain ⟨H, p, h, s, hc, hp, rfl, hs, hH, hph⟩ := hg
  refine ⟨H.image (aff r q), aff r q p, aff r q h, q*s, ?_, ?_, ?_, mul_pos hq hs, ?_, ?_⟩
  · rwa [card_image_aff hq.ne']
  · intro hm
    obtain ⟨x, hx, he⟩ := mem_image.mp hm
    exact hp (aff_injective hq.ne' he ▸ hx)
  · rw [image_insert]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [show 2 * (q * s) = q * (2 * s) by ring]
    exact Int.ModEq.add_left r (Int.ModEq.mul_left' (hH x hx))
  · rw [show 2 * (q * s) = q * (2 * s) by ring, show aff r q h + q * s = aff r q (h+s) by
        unfold aff; ring]
    exact Int.ModEq.add_left r (Int.ModEq.mul_left' hph)

-- Adapted from W33.transfer_forms, W33.tauZ and W33.CL_tau by @jleguina
-- (open-math-agents PR 67185). Core963 records the original credits.
-- Require the form only on skew rows and keep the zero bound from K1.
private lemma skewTransfer {Y Z : Finset ℤ} {r q σ v : ℤ} {k : ℕ} (hq : 0 < q)
    (hYZ : Y = Z.image (aff r q)) (hv : ∀ H ⊆ Y, H.card = k → Aff H → Skew H → Form H σ v)
    {H0 : Finset ℤ} (hH0 : H0 ⊆ Z) (hH0c : H0.card = k) (hH0a : Aff H0) (hSk0 : Skew H0) :
    ∃ w, v = σ * r + q * w ∧ ∀ H ⊆ Z, H.card = k → Aff H → Skew H → Form H σ w := by
  have himg : ∀ H ⊆ Z, H.card = k → Aff H → Skew H → ∃ w, v = σ * r + q * w ∧ Form H σ w := by
    intro H hH hc ha hsk
    exact (form_image_aff hq.ne').mp (hv _ (hYZ ▸ image_subset_image hH)
      (by rw [card_image_aff hq.ne']; exact hc) ((aff_image_aff_iff hq.ne').mpr ha) (skewImage hq hsk))
  obtain ⟨w, hw, -⟩ := himg H0 hH0 hH0c hH0a hSk0
  refine ⟨w, hw, fun H hH hc ha hsk => ?_⟩
  obtain ⟨w', hw', hf⟩ := himg H hH hc ha hsk
  have : w' = w := mul_left_cancel₀ hq.ne' (by linarith)
  rwa [this] at hf

private theorem skewTauZ {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (fB : Free 5 B) (hle : B.card ≤ A.card) (hBne : B.Nonempty)
    (h9 : 9 ≤ A.card + B.card)
    (hQ : ∀ w ∈ Q, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Skew G → Form G (-3) w) :
    Ceiling (A.card + B.card) Q.card := by
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.mp (by omega)
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  have hQc : (Q.filter (fun w => w % 2 = 0)).card + (Q.filter (fun w => ¬ w % 2 = 0)).card =
      Q.card := card_filter_add_card_filter_not _
  have treeA : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form H (-3) w ∨ Form H (-4) (w - b) ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    have hf := hQ w hw (insert b H)
      (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
      (skewInsert hHc hbH (hparA H hH) (by have := oB b hb; omega))
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have treeB : ∀ w ∈ Q, ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      Form H (-3) w ∨ Form H (-4) (w - a) ∨ Form H (-2) (w + a) := by
    intro w hw H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    have hf := hQ w hw (insert a H)
      (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
      (by rw [card_insert_of_notMem haH, hHc]) hGa
      (skewInsert hHc haH (hparB H hH) (by have := eA a ha; omega))
    rcases (form_insert haH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hQ0 : ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwe⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b0 hb0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
  have hQ1B : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ B, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeB w hwQ H hH hHc hHa a0 ha0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
  have hQ1A : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b hb with h | h | h
    · have := form_parity (hparA H hH) h; omega
    · left
      have h' := form_neg h
      have h4 : -(-4 : ℤ) = (H.card : ℤ) := by rw [hHc]; norm_num
      rw [h4] at h'
      have := form_top h'
      linarith
    · exact Or.inr h
  have bQ0 : (Q.filter (fun w => w % 2 = 0)).card ≤ 3 ∧
      (6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
    have z6 : 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0 := by
      intro h6
      by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fA h6 (v := -w) (fun H hH hHc hHa => hQ0 w hw H hH hHc hHa)
    refine ⟨?_, z6⟩
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with h | h
    · have := K1p fA h (V := (Q.filter (fun w => w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ0 w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · rw [z6 h]; omega
  have bQ1 : (6 ≤ B.card → (Q.filter (fun w => ¬ w % 2 = 0)).card = 0) ∧
      (B.card = 5 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 3) ∧
      (B.card ≤ 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 6 ∧
        (B.card = 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 4)) := by
    refine ⟨fun h6 => ?_, fun h5 => ?_, fun h4 => ?_⟩
    · by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fB h6 (v := -w) (fun H hH hHc hHa => hQ1B w hw H hH hHc hHa)
    · have := K1p fB h5 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ1B w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · have hes := eside eA fA (by omega) oB (by omega) h9 hQ1A
      by_cases hBa : B.card = 4 ∧ Aff B
      · have := card_le_four_of_form3 hBa.1 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact hQ1B w hw B (subset_refl _) hBa.1 hBa.2)
        rw [card_image_of_injective _ neg_injective] at this
        exact ⟨hes.1, fun _ => this⟩
      · exact ⟨hes.1, fun h => hes.2 (by omega)⟩
  obtain ⟨b0a, b0b⟩ := bQ0
  obtain ⟨b1a, b1b, b1c⟩ := bQ1
  have h13 : 13 ≤ A.card + B.card → Q.card = 0 := by
    intro h
    have := b0b (by omega)
    have := b1a (by omega)
    omega
  unfold Ceiling
  omega

theorem skewTau : SkewTau := by
  intro X P hX h9 hP
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) (c := 0)
    (fun x hx => by have := eA x (hH0 hx); omega) (by have := oB b0 hb0; omega) hH0a
  have hG0 : insert b0 H0 ⊆ A ∪ B :=
    insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
  have key : ∀ p ∈ P, p = -3 * r + s * ((p + 3 * r) / s) ∧
      ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Skew G → Form G (-3) ((p + 3 * r) / s) := by
    intro p hp
    obtain ⟨w, hw, hall⟩ := skewTransfer hs hXAB (hP p hp) hG0
      (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
      (skewInsert (c := 0) hH0c hb0H (fun x hx => by have := eA x (hH0 hx); omega)
        (by have := oB b0 hb0; omega))
    have hw' : (p + 3 * r) / s = w := by
      rw [show p + 3 * r = s * w by linarith]
      exact Int.mul_ediv_cancel_left w hs0
    rw [hw']
    exact ⟨by linarith, hall⟩
  have hQc : (P.image (fun p => (p + 3 * r) / s)).card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := (key p hp).1
    have h2 := (key p' hp').1
    rw [he] at h1
    linarith
  have := skewTauZ eA oB fA fB hle ⟨b0, hb0⟩ (by omega) (Q := P.image (fun p => (p + 3 * r) / s))
    (fun w hw G hG hGc hGa => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      exact (key p hp).2 G hG hGc hGa)
  rwa [hQc, hcard] at this

end Private963

-- Sharp963
open Finset

namespace Private963

private lemma lowerEnd {A B P : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → a+b ∈ P) (hd : A.min' ha < B.min' hb) :
    A.card + B.card ≤ P.card + 2 := by
  let m := A.min' ha
  let M := B.max' hb
  let F := (A.erase m).erase M
  have hm : m ∈ A := min'_mem _ _
  have hM : M ∈ B := max'_mem _ _
  have small : ∀ b ∈ B, m < b := fun b hb' => lt_of_lt_of_le hd (min'_le B b hb')
  have sub : B.image (fun b => m+b) ∪ F.image (fun a => a+M) ⊆ P := by
    intro x hx
    rcases mem_union.mp hx with h1 | h2
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h1
      exact h _ hm _ hb (small b hb).ne
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h2
      exact h a (mem_of_mem_erase (mem_of_mem_erase ha)) M hM (mem_erase.mp ha).1
  have dis : Disjoint (B.image (fun b => m+b)) (F.image (fun a => a+M)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha',eq⟩ := mem_image.mp hy
    obtain ⟨ne,ma⟩ := mem_erase.mp (mem_of_mem_erase ha')
    have low : m ≤ a := min'_le _ _ ma
    have high : b ≤ M := le_max' B b hb'
    omega
  have n := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => add_left_cancel h),
      card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at n
  have c' : (A.erase m).card ≤ F.card + 1 := by
    by_cases h : M ∈ A.erase m
    · unfold F; rw [card_erase_of_mem h]; omega
    · unfold F; rw [erase_eq_of_notMem h]; omega
  rw [card_erase_of_mem hm] at c'
  omega

private lemma eqLower {A B P : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → a+b ∈ P) (hc : P.card + 2 < A.card+B.card) :
    A.min' ha = B.min' hb := by
  rcases lt_trichotomy (A.min' ha) (B.min' hb) with l|e|r
  · exact absurd (lowerEnd ha hb h l) (not_le.mpr hc)
  · exact e
  · have := lowerEnd hb ha (P := P) (fun b hb a ha n => by rw [add_comm]; exact h a ha b hb n.symm) r
    omega

private lemma sharpZero {A B P : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hp : P.card ≤ 4) (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → a+b ∈ P) :
    A.card + B.card ≤ 6 := by
  by_contra bad
  have lo := eqLower ha hb h (by omega)
  have hi : A.max' ha = B.max' hb := by
    have nh : ∀ a ∈ A.image Neg.neg, ∀ b ∈ B.image Neg.neg, a ≠ b → a+b ∈ P.image Neg.neg := by
      intro a hx b hy hn
      obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x+y, h x hxx y hyy (fun he => hn (congrArg Neg.neg he)), by ring⟩
    have he := eqLower (ha.image Neg.neg) (hb.image Neg.neg) nh (by
      simp only [card_image_of_injective _ neg_injective]; omega)
    have flip : ∀ (S : Finset ℤ) (hs : S.Nonempty), (S.image Neg.neg).min' (hs.image Neg.neg) = -S.max' hs := by
      intro S hs
      apply le_antisymm
      · exact min'_le _ _ (mem_image_of_mem _ (max'_mem S hs))
      · obtain ⟨x,hx,he⟩ := mem_image.mp (min'_mem _ (hs.image Neg.neg))
        rw [← he]
        exact neg_le_neg (le_max' S _ hx)
    rw [flip A ha,flip B hb] at he
    exact neg_injective he
  let U := A ∪ B
  let l := A.min' ha
  let r := A.max' ha
  have lA : l ∈ A := min'_mem _ _
  have rA : r ∈ A := max'_mem _ _
  have lB : l ∈ B := by unfold l; rw [lo]; exact min'_mem _ _
  have rB : r ∈ B := by unfold r; rw [hi]; exact max'_mem _ _
  have sub : ∀ p ∈ A, p ∈ B → (U.erase p).image (fun x => p+x) ⊆ P := by
    intro p hA hB y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨n,hx⟩ := mem_erase.mp hx
    rcases mem_union.mp hx with hx | hx
    · rw [add_comm]; exact h x hx p hB n
    · exact h p hA x hx n.symm
  have sub' := union_subset (sub l lA lB) ((image_subset_image (erase_subset l (U.erase r))).trans (sub r rA rB))
  have bnd : ∀ x ∈ U, l ≤ x ∧ x ≤ r := by
    intro x hx
    rcases mem_union.mp hx with ax | bx
    · exact ⟨min'_le A x ax,le_max' A x ax⟩
    · unfold l r; rw [lo,hi]; exact ⟨min'_le B x bx,le_max' B x bx⟩
  have d : Disjoint ((U.erase l).image (fun x => l+x)) (((U.erase r).erase l).image (fun x => r+x)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,e⟩ := mem_image.mp hx'
    have := (bnd y (mem_of_mem_erase hy)).2
    have low := (bnd z (mem_of_mem_erase (mem_of_mem_erase hz))).1
    have ne := (mem_erase.mp hz).1
    omega
  have hc := card_le_card sub'
  rw [card_union_of_disjoint d,card_image_of_injective _ (fun _ _ h => add_left_cancel h),
      card_image_of_injective _ (fun _ _ h => add_left_cancel h)] at hc
  have na : A.card ≤ U.card := card_le_card subset_union_left
  have nb : B.card ≤ U.card := card_le_card subset_union_right
  have ne : l ≠ r := by
    intro he
    have : U.card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb; have := bnd a ha; have := bnd b hb; omega)
    omega
  have ml : l ∈ U := mem_union_left _ lA
  have mr : r ∈ U := mem_union_left _ rA
  rw [card_erase_of_mem ml, card_erase_of_mem (mem_erase.mpr ⟨ne,ml⟩), card_erase_of_mem mr] at hc
  omega

theorem sharpExc {A B P : Finset ℤ} {δ : ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hp : P.card ≤ 4) (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ P ∨ a-b = δ) :
    A.card + B.card ≤ 6 := by
  let f := fun b : ℤ => b+δ
  have hi : Function.Injective f := fun _ _ e => add_right_cancel e
  have hh : ∀ a ∈ A, ∀ v ∈ B.image f, a ≠ v → a+v ∈ P.image f := by
    intro a ma v mv n
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mv
    unfold f at n
    exact mem_image.mpr ⟨a+b,(h _ ma _ mb).resolve_right (by omega),by unfold f; omega⟩
  have := sharpZero ha (hb.image f) ((card_image_of_injective _ hi).trans_le hp) hh
  rwa [card_image_of_injective _ hi] at this

end Private963

-- SkewF3
open Finset W33
namespace Private963

-- Adapt the private diff_pair lemma in counts/DiffProof.lean.
-- W33 is due to @jleguina (PR 67185), with credits in Core963.
private lemma skewPair {D : Finset ℤ} {j v : ℤ} (hc : (D.card : ℤ) = j + 2)
    (h : Form D j v) : v ∈ D.sym2.image (fun z => D.sum id - z.add) := by
  obtain ⟨T, hT, S, hS, hd, hcard, hsum⟩ := h
  have hle : T.card + S.card ≤ D.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset hT hS)
  have hc' := card_sdiff_of_subset hT
  have he := sum_sdiff hT (f := id)
  rcases show S.card = 0 ∨ S.card = 1 by omega with h0 | h1
  · obtain ⟨a, b, hab, hab'⟩ := card_eq_two.mp (show (D \ T).card = 2 by omega)
    have hsub : ({a,b} : Finset ℤ) ⊆ D := hab' ▸ sdiff_subset
    refine mem_image.mpr ⟨s(a, b), mk_mem_sym2_iff.mpr
      ⟨hsub (by simp), hsub (by simp)⟩, ?_⟩
    rw [hab', sum_pair hab, id_eq, id_eq] at he
    rw [card_eq_zero.mp h0, sum_empty] at hsum
    rw [Sym2.add_mk]
    linarith only [he, hsum]
  · have hsub : S ⊆ D \ T := fun x hx =>
      mem_sdiff.mpr ⟨hS hx, fun ht => disjoint_left.mp hd ht hx⟩
    have heq : D \ T = S := (eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have ha := hS (mem_singleton_self a)
    refine mem_image.mpr ⟨s(a, a), mk_mem_sym2_iff.mpr ⟨ha, ha⟩, ?_⟩
    rw [heq, sum_singleton, id_eq] at he
    rw [sum_singleton, id_eq] at hsum
    rw [Sym2.add_mk]
    linarith only [he, hsum]

theorem skewF3 {H : Finset ℤ} {p h s : ℤ} (hc : H.card = 4) (hp : p ∉ H)
    (_hs : 0 < s) (hm : ∀ x ∈ H, x ≡ h [ZMOD 2*s]) (hm' : p ≡ h+s [ZMOD 2*s]) :
    ∃ P Q : Finset ℤ, P.card ≤ 4 ∧ Q.card ≤ 11 ∧
      ∀ t, Form (insert p H) 3 t →
        (t ≡ 3*h [ZMOD 2*s] ∧ t ∈ P) ∨ (t ≡ 3*h+s [ZMOD 2*s] ∧ t ∈ Q) := by
  let P := H.image (fun x => H.sum id - x)
  let R := H.sym2.image (fun z => H.sum id - z.add)
  let Q := insert (H.sum id - p) (R.image (fun x => x + p))
  have hR : R.card ≤ 10 := card_image_le.trans (by rw [card_sym2, hc]; decide)
  have hQ : Q.card ≤ 11 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hR) 1)
  refine ⟨P, Q, card_image_le.trans hc.le, hQ, ?_⟩
  intro t ht
  rcases (form_insert hp).mp ht with f | f | f
  · obtain ⟨x, hx, he⟩ := form_top1 (G := H) (v := t) (by rw [hc]; exact f)
    exact Or.inl ⟨form_mod hm f, mem_image.mpr ⟨x, hx, he.symm⟩⟩
  · have e := (form_mod hm f).add hm'
    rw [sub_add_cancel, show (3 - 1) * h + (h+s) = 3*h+s by ring] at e
    have m : t-p ∈ R := skewPair (by omega) f
    exact Or.inr ⟨e, mem_insert_of_mem (mem_image.mpr ⟨t-p, m, sub_add_cancel _ _⟩)⟩
  · have e := (form_mod hm f).sub hm'
    rw [add_sub_cancel_right] at e
    have shift : (3 + 1) * h - (h+s) ≡ 3*h+s [ZMOD 2*s] :=
      Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
    have top : t+p = H.sum id := form_top (by rw [hc]; exact f)
    exact Or.inr ⟨e.trans shift, mem_insert.mpr (Or.inl (by omega))⟩


end Private963

-- XVProof
open Finset W33
namespace Private963

-- Suppose that the grid meets the smaller class at (x₀,v₀).
-- Partition each axis by the class reached on the line through that point.
-- Both diagonal rectangles land in P, which can hold at most four sums.
private theorem xvCorner {X V P : Finset ℤ} {a s x₀ v₀ : ℤ} (hs : 0 < s)
    (hx : 5 ≤ X.card) (hv : 5 ≤ V.card) (hp : P.card ≤ 4)
    (h : ∀ x ∈ X, ∀ v ∈ V,
      (x+v ≡ a [ZMOD 2*s] ∧ x+v ∈ P) ∨ x+v ≡ a+s [ZMOD 2*s])
    (hx₀ : x₀ ∈ X) (hv₀ : v₀ ∈ V) (e₀ : x₀+v₀ ≡ a [ZMOD 2*s]) :
    X.card + V.card ≤ 10 := by
  classical
  have diff : ¬ a ≡ a+s [ZMOD 2*s] := by
    intro e
    have d := e.dvd
    rw [add_sub_cancel_left] at d
    have := Int.le_of_dvd hs d
    omega
  have small : ∀ x ∈ X, ∀ v ∈ V, x+v ≡ a [ZMOD 2*s] → x+v ∈ P := by
    intro x he v hf e
    exact ((h x he v hf).resolve_right (fun f => diff (e.symm.trans f))).2
  let X₀ := X.filter (fun x => x+v₀ ≡ a [ZMOD 2*s])
  let X₁ := X.filter (fun x => ¬ x+v₀ ≡ a [ZMOD 2*s])
  let V₀ := V.filter (fun v => x₀+v ≡ a [ZMOD 2*s])
  let V₁ := V.filter (fun v => ¬ x₀+v ≡ a [ZMOD 2*s])
  have xsum : X₀.card + X₁.card = X.card := card_filter_add_card_filter_not _
  have vsum : V₀.card + V₁.card = V.card := card_filter_add_card_filter_not _
  have xne : 0 < X₀.card := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀,e₀⟩⟩
  have vne : 0 < V₀.card := card_pos.mpr ⟨v₀, mem_filter.mpr ⟨hv₀,e₀⟩⟩
  have diag₀ : ∀ x ∈ X₀, ∀ v ∈ V₀, x+v ∈ P := by
    intro x he v hf
    obtain ⟨hX, ex⟩ := mem_filter.mp he
    obtain ⟨hV, ev⟩ := mem_filter.mp hf
    apply small x hX v hV
    have e := (ex.add ev).sub e₀
    rwa [show x+v₀+(x₀+v)-(x₀+v₀) = x+v by ring, add_sub_cancel_right] at e
  have diag₁ : ∀ x ∈ X₁, ∀ v ∈ V₁, x+v ∈ P := by
    intro x he v hf
    obtain ⟨hX, nx⟩ := mem_filter.mp he
    obtain ⟨hV, nv⟩ := mem_filter.mp hf
    apply small x hX v hV
    have ex := (h x hX v₀ hv₀).resolve_left (fun e => nx e.1)
    have ev := (h x₀ hx₀ v hV).resolve_left (fun e => nv e.1)
    have e := (ex.add ev).sub e₀
    rw [show x+v₀+(x₀+v)-(x₀+v₀) = x+v by ring] at e
    exact e.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  have c₀ := trans_plain diag₀
  have c₁ := trans_plain diag₁
  omega

private theorem xvImpossible {G X V : Finset ℤ} (skew : Skew G)
    (hx : 5 ≤ X.card) (hv : 5 ≤ V.card) (hsum : 13 ≤ X.card + V.card)
    (h : ∀ x ∈ X, ∀ v ∈ V, Form G 3 (x+v)) : False := by
  obtain ⟨H,p,b,s,hc,hp,rfl,hs,hm,hm'⟩ := skew
  obtain ⟨P,Q,hP,hQ,cover⟩ := skewF3 hc hp hs hm hm'
  have big : ∀ x ∈ X, ∀ v ∈ V, x+v ∈ Q := by
    intro x hx' v hv'
    rcases cover _ (h x hx' v hv') with e | e
    · have c := xvCorner (a := 3*b) hs hx hv hP
        (fun x hX v hV => (cover _ (h x hX v hV)).imp_right And.left) hx' hv' e.1
      omega
    · exact e.2
  have := trans_plain big
  omega

private theorem xvRow {W G : Finset ℤ} {u x v y : ℤ} (hw : Test65 W) (hu : u%4 = 1)
    (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G)
    (hx : x ∈ fiber W (25*u)) (hv : v ∈ fiber W (13*u)) (hy : y ∈ fiber W (-3*u)) :
    Form G (-3) y ∨ Form G 4 (y-x) ∨ Form G 3 (y+x+v) := by
  have hr : Away 5 25 := by intro j hj hj'; omega
  have hs : Away2 25 13 := by
    intro j b hj hj' hb hb'
    interval_cases b <;> omega
  obtain ⟨j,b,c,hj,hj',hb,hb',hc₁,hc₂,he,hf⟩ :=
    rowFive hw hu hG hc ha x hx v hv y hy hr hs (by decide) (by decide) (by decide)
  have cases : (j = -3 ∧ b = 0 ∧ c = 0) ∨ (j = 4 ∧ b = 1 ∧ c = 0) ∨
      (j = 3 ∧ b = -1 ∧ c = -1) := by
    interval_cases b <;> interval_cases c <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl (by simpa using hf)
  · exact Or.inr (Or.inl (by simpa using hf))
  · exact Or.inr (Or.inr (by simpa using hf))

theorem xvFromTau (sk : SkewTau) : XVGrid := by
  intro W hw u hu
  unfold Around count32
  intro ha hx hv hsum
  have free : Free 6 (fiber W u) := by
    intro D hD hc hf
    obtain ⟨v,hv'⟩ := card_pos.mp (by omega : 0 < (fiber W (13*u)).card)
    obtain ⟨x,hx',z,hz,hn⟩ := one_lt_card.mp (by omega : 1 < (fiber W (25*u)).card)
    have := sumFull hc (row_xv hw hu hD hc hf hx' hv')
    have := sumFull hc (row_xv hw hu hD hc hf hz hv')
    omega
  refine sk free ha ?_
  intro y hy G hG hc hf skew
  by_contra bad
  let S := G.image (fun g => y - G.sum id + g)
  let X := fiber W (25*u)
  let X' := (X \ S).image (fun x => y+x)
  have cS : S.card ≤ 5 := card_image_le.trans hc.le
  have size : X.card ≤ X'.card + 5 := by
    have inj : Function.Injective (fun x : ℤ => y+x) := fun _ _ e => add_left_cancel e
    have cX : X'.card = (X \ S).card := card_image_of_injective _ inj
    have := (card_le_card_sdiff_add_card : X.card ≤ (X \ S).card + S.card)
    omega
  change 10 ≤ X.card at hx
  change 18 ≤ X.card + _ at hsum
  refine xvImpossible (X := X') skew (by omega) hv (by omega) ?_
  intro t ht v hv'
  obtain ⟨x,hx',rfl⟩ := mem_image.mp ht
  obtain ⟨hX,hn⟩ := mem_sdiff.mp hx'
  rcases xvRow hw hu hG hc hf hX hv' hy with h | h | h
  · exact absurd h bad
  · obtain ⟨g,hg,he⟩ := form_top1 (G := G) (v := y-x) (by rw [hc]; exact h)
    exact absurd (mem_image.mpr ⟨g,hg,by omega⟩ : x ∈ S) hn
  · exact h


end Private963

-- ZTProof
-- The form and counting lemmas in W33 are due to @jleguina (PR 67185)
-- and the collaborators credited in Core963, including @dasante78.
open Finset W33
namespace Private963

private lemma ztFree {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : 3 ≤ (fiber W (17*u)).card) (hz : 3 ≤ (fiber W (9*u)).card) :
    Free 6 (fiber W u) := by
  intro D hD hc ha
  obtain ⟨t,ht'⟩ := card_pos.mp (show 0 < (fiber W (17*u)).card by omega)
  obtain ⟨z,hz',z',hz'',hne⟩ := one_lt_card.mp (show 1 < (fiber W (9*u)).card by omega)
  have := sumFullNeg hc (row_tz hw hu hD hc ha ht' hz')
  have := sumFullNeg hc (row_tz hw hu hD hc ha ht' hz'')
  omega

private lemma ztRow {W G : Finset ℤ} {u y : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hy : y ∈ fiber W (-3*u)) (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G)
    (hn : ¬ Form G (-3) y) :
    ∀ z ∈ fiber W (9*u), ∀ t ∈ fiber W (17*u),
      Form G 3 (y-z-t) ∨ y-z+t = G.sum id := by
  intro z hz t ht
  have away : Away2 9 17 := by
    intro j b hj hj' hb hb'
    interval_cases b <;> omega
  obtain ⟨j,b,c,hj,hj',hb,hb',hc₁,hc₂,he,hf⟩ := rowFive hw hu hG hc ha z hz t ht y hy
    (by intro j l r; omega) away (by decide) (by decide) (by decide)
  have cases : (j = -3 ∧ b = 0 ∧ c = 0) ∨ (j = 3 ∧ b = 1 ∧ c = 1) ∨
      (j = 5 ∧ b = 1 ∧ c = -1) := by
    interval_cases b <;> interval_cases c <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact absurd (by simpa using hf) hn
  · exact Or.inl (by simpa using hf)
  · exact Or.inr (form_top (G := G) (by rw [hc]; simpa using hf))

-- The difference p-g is an odd multiple of s and vanishes modulo 32.
-- The difference t-g is 16 modulo 32 and therefore cannot be a multiple of s.
private lemma ztAway {p g t h u s : ℤ} (hu : u%4=1)
    (hpg : p%32 = u%32) (hgg : g%32 = u%32) (htt : t%32 = (17*u)%32)
    (hp : p ≡ h+s [ZMOD 2*s]) (hg : g ≡ h [ZMOD 2*s]) :
    ¬ t ≡ h [ZMOD s] := by
  intro he
  obtain ⟨k,hk⟩ := (he.sub (hg.of_dvd (show s ∣ 2*s by simp))).symm.dvd
  obtain ⟨m,hm⟩ := (hp.sub hg).symm.dvd
  have h1 : 32 ∣ (p-g)*k := dvd_mul_of_dvd_left (by omega) _
  have h2 : 32 ∣ (2*(t-g))*m := dvd_mul_of_dvd_left (by omega) _
  have hn : 32 ∣ t-g := by
    rw [show t-g = (p-g)*k - (2*(t-g))*m by
      linear_combination -k * hm + (1+2*m) * hk]
    exact dvd_sub h1 h2
  omega

-- An exceptional equality cannot have the second residue. It would force t ≡ h.
private lemma ztException {W H : Finset ℤ} {u p h s y z t : ℤ}
    (hu : u%4=1) (hc : H.card = 4) (hn : p ∉ H)
    (hG : insert p H ⊆ fiber W u)
    (hm : ∀ x ∈ H, x ≡ h [ZMOD 2*s]) (hp : p ≡ h+s [ZMOD 2*s])
    (ht : t ∈ fiber W (17*u)) (he : y-z+t = (insert p H).sum id)
    (h2 : y-z-t ≡ 3*h+s [ZMOD 2*s]) : False := by
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < H.card by omega)
  refine ztAway hu (mem_filter.mp (hG (mem_insert_self p H))).2
    (mem_filter.mp (hG (mem_insert_of_mem hg))).2 (mem_filter.mp ht).2 hp (hm g hg) ?_
  have hsum := subset_sum_congr (F := H) (T := H) (Subset.refl _) hm
  rw [hc] at hsum
  rw [sum_insert hn, id_eq] at he
  obtain ⟨k,hk⟩ := ((hp.add hsum).sub h2).dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k, ?_⟩
  push_cast at hk
  linarith only [hk,he]

-- For two fixed z values there is a common t avoiding both exceptions.
-- It follows that each coordinate has one residue modulo s.
private lemma ztPhases {Z T : Finset ℤ} {z₀ y h s S : ℤ}
    (hz : 3 ≤ Z.card) (ht : 3 ≤ T.card) (h₀ : z₀ ∈ Z)
    (hr : ∀ z ∈ Z, ∀ t ∈ T, y-z+t ≠ S → s ∣ y-z-t-3*h) :
    (∀ z ∈ Z, s ∣ z₀-z) ∧ (∀ t ∈ T, s ∣ y-z₀-t-3*h) := by
  have e : ∀ z ∈ Z, s ∣ z₀-z := by
    intro z hz'
    have hn : ¬ T ⊆ {S-y+z₀,S-y+z} := by
      intro hsub
      have := (card_le_card hsub).trans card_le_two
      omega
    obtain ⟨t,ht',hno⟩ := not_subset.mp hn
    simp only [mem_insert, mem_singleton] at hno
    rw [show z₀-z = (y-z-t-3*h) - (y-z₀-t-3*h) by omega]
    exact dvd_sub (hr z hz' t ht' (by omega)) (hr z₀ h₀ t ht' (by omega))
  refine ⟨e, ?_⟩
  intro t ht'
  have hn : ¬ Z ⊆ {y+t-S} := by
    intro hsub
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨z,hz',hno⟩ := not_subset.mp hn
  rw [mem_singleton] at hno
  rw [show y-z₀-t-3*h = (y-z-t-3*h)-(z₀-z) by omega]
  exact dvd_sub (hr z hz' t ht' (by omega)) (e z hz')

private lemma ztOther {x s : ℤ} (hd : s ∣ x) (hn : ¬ x ≡ 0 [ZMOD 2*s]) :
    x ≡ s [ZMOD 2*s] := by
  obtain ⟨m,rfl⟩ := hd
  obtain ⟨k,hk|hk⟩ := Int.even_or_odd' m
  · exact absurd (Int.modEq_iff_dvd.mpr ⟨-k, by rw [hk]; ring⟩) hn
  · exact Int.modEq_iff_dvd.mpr ⟨-k, by rw [hk]; ring⟩

private lemma ztDifferent {x h s : ℤ} (hs : 0 < s)
    (hx : x ≡ 3*h [ZMOD 2*s]) (hx' : x ≡ 3*h+s [ZMOD 2*s]) : False := by
  have h := (hx.symm.trans hx').dvd
  rw [add_sub_cancel_left] at h
  have := Int.le_of_dvd hs h
  omega

-- Adding the two phases determines which target list is available.
private lemma ztSame {z z₀ t y h s r : ℤ} (hr : r = 0 ∨ r = s)
    (hz : z₀-z ≡ r [ZMOD 2*s]) (ht : y-z₀-t-3*h ≡ r [ZMOD 2*s]) :
    y-z-t ≡ 3*h [ZMOD 2*s] := by
  have h0 : r+r ≡ 0 [ZMOD 2*s] := by
    rcases hr with rfl | rfl
    · simp [Int.ModEq]
    · exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  rw [show y-z-t = (z₀-z + (y-z₀-t-3*h)) + 3*h by ring]
  simpa only [zero_add] using ((hz.add ht).trans h0).add_right (3*h)

private lemma ztOpp {z z₀ t y h s i j : ℤ} (hr : i+j = s)
    (hz : z₀-z ≡ i [ZMOD 2*s]) (ht : y-z₀-t-3*h ≡ j [ZMOD 2*s]) :
    y-z-t ≡ 3*h+s [ZMOD 2*s] := by
  rw [show y-z-t = 3*h + (z₀-z + (y-z₀-t-3*h)) by ring]
  simpa only [hr] using (hz.add ht).add_left (3*h)

private lemma ztCounts {z t a b c d : ℕ}
    (hz : z = a+b) (ht : t = c+d)
    (ha : a+c ≤ 6 ∨ a = 0 ∨ c = 0) (hb : b+d ≤ 6 ∨ b = 0 ∨ d = 0)
    (hc : a+d ≤ 12 ∨ a = 0 ∨ d = 0) (hd : b+c ≤ 12 ∨ b = 0 ∨ c = 0)
    (h13 : 13 ≤ t+z) (h19 : 19 ≤ t+z+min t z) (hz3 : 3 ≤ z) (ht3 : 3 ≤ t) : False := by
  omega

private lemma ztBlocks {Z T : Finset ℤ} {y h s S : ℤ}
    (hz : 3 ≤ Z.card) (ht : 3 ≤ T.card) (h13 : 13 ≤ T.card+Z.card)
    (h19 : 19 ≤ T.card+Z.card+min T.card Z.card)
    (hr : ∀ z ∈ Z, ∀ t ∈ T, y-z+t ≠ S → s ∣ y-z-t-3*h)
    (first : ∀ A ⊆ Z, ∀ B ⊆ T, (∀ z ∈ A, ∀ t ∈ B, y-z-t ≡ 3*h [ZMOD 2*s]) →
      A.card + B.card ≤ 6 ∨ A.card = 0 ∨ B.card = 0)
    (second : ∀ A ⊆ Z, ∀ B ⊆ T, (∀ z ∈ A, ∀ t ∈ B, y-z-t ≡ 3*h+s [ZMOD 2*s]) →
      A.card + B.card ≤ 12 ∨ A.card = 0 ∨ B.card = 0) : False := by
  obtain ⟨z₀,h₀⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨dz,dt⟩ := ztPhases hz ht h₀ hr
  let A := Z.filter (fun z => z₀-z ≡ 0 [ZMOD 2*s])
  let B := Z.filter (fun z => ¬ z₀-z ≡ 0 [ZMOD 2*s])
  let C := T.filter (fun t => y-z₀-t-3*h ≡ 0 [ZMOD 2*s])
  let D := T.filter (fun t => ¬ y-z₀-t-3*h ≡ 0 [ZMOD 2*s])
  have a : ∀ z ∈ A, z₀-z ≡ 0 [ZMOD 2*s] := fun _ hz => (mem_filter.mp hz).2
  have b : ∀ z ∈ B, z₀-z ≡ s [ZMOD 2*s] := fun z hz =>
    ztOther (dz z (mem_filter.mp hz).1) (mem_filter.mp hz).2
  have c : ∀ t ∈ C, y-z₀-t-3*h ≡ 0 [ZMOD 2*s] := fun _ ht => (mem_filter.mp ht).2
  have d : ∀ t ∈ D, y-z₀-t-3*h ≡ s [ZMOD 2*s] := fun t ht =>
    ztOther (dt t (mem_filter.mp ht).1) (mem_filter.mp ht).2
  refine ztCounts (a := A.card) (b := B.card) (c := C.card) (d := D.card)
    (card_filter_add_card_filter_not _).symm (card_filter_add_card_filter_not _).symm
    ?_ ?_ ?_ ?_ h13 h19 hz ht
  · exact first A (filter_subset _ _) C (filter_subset _ _) (fun z hz t ht =>
      ztSame (Or.inl rfl) (a z hz) (c t ht))
  · exact first B (filter_subset _ _) D (filter_subset _ _) (fun z hz t ht =>
      ztSame (Or.inr rfl) (b z hz) (d t ht))
  · exact second A (filter_subset _ _) D (filter_subset _ _) (fun z hz t ht =>
      ztOpp (zero_add s) (a z hz) (d t ht))
  · exact second B (filter_subset _ _) C (filter_subset _ _) (fun z hz t ht =>
      ztOpp (add_zero s) (b z hz) (c t ht))

theorem ztStrong (sk : SkewTau) :
    ∀ W : Finset ℤ, Test65 W → ∀ u : ℤ, u%4=1 →
      Around W u (fun a y z _ t _ _ _ => 9 ≤ a → 3 ≤ t → 3 ≤ z →
        13 ≤ t+z → 19 ≤ t+z+min t z → Ceiling a y) := by
  intro W hw u hu
  unfold Around count32
  intro ha ht hz h13 h19
  refine sk (ztFree hw hu ht hz) ha ?_
  intro y hy G hG hc hGa hsk
  by_contra hn
  have row := ztRow hw hu hy hG hc hGa hn
  obtain ⟨H,p,h,s,hH,hp,rfl,hs,hm,hm'⟩ := hsk
  obtain ⟨P,Q,hP,hQ,hf⟩ := skewF3 hH hp hs hm hm'
  refine ztBlocks (s := s) (h := h) (y := y) (S := (insert p H).sum id) hz ht h13 h19 ?_ ?_ ?_
  · intro z hz' t ht' ne
    rcases hf _ ((row z hz' t ht').resolve_right ne) with ⟨h1,_⟩ | ⟨h2,_⟩
    · exact (h1.of_dvd (show s ∣ 2*s by simp)).symm.dvd
    · have h3 := (h2.of_dvd (show s ∣ 2*s by simp)).symm.dvd
      rw [show y-z-t-3*h = y-z-t-(3*h+s)+s by omega]
      exact dvd_add h3 (dvd_refl s)
  · intro A hA B hB first
    rcases A.eq_empty_or_nonempty with h0 | hA'
    · exact Or.inr (Or.inl (by rw [h0,card_empty]))
    rcases B.eq_empty_or_nonempty with h0 | hB'
    · exact Or.inr (Or.inr (by rw [h0,card_empty]))
    refine Or.inl (sharpExc (P := P.image (y - ·)) (δ := y - (insert p H).sum id)
      hA' hB' (card_image_le.trans hP) ?_)
    intro z az t bt
    rcases row z (hA az) t (hB bt) with hf' | he
    · rcases hf _ hf' with ⟨_,hm⟩ | ⟨h2,_⟩
      · exact Or.inl (mem_image.mpr ⟨y-z-t,hm,by omega⟩)
      · exact (ztDifferent hs (first z az t bt) h2).elim
    · exact Or.inr (by omega)
  · intro A hA B hB second
    have bound := trans_plain (T := A) (D := B) (P := Q.image (y - ·)) (by
      intro z az t bt
      have h2 := second z az t bt
      rcases row z (hA az) t (hB bt) with hf' | he
      · rcases hf _ hf' with ⟨h1,_⟩ | ⟨_,hm⟩
        · exact (ztDifferent hs h1 h2).elim
        · exact mem_image.mpr ⟨y-z-t,hm,by omega⟩
      · exact (ztException hu hH hp hG hm hm' (hB bt) he h2).elim)
    have : (Q.image (y - ·)).card ≤ 11 := card_image_le.trans hQ
    omega


end Private963

-- Grid963
open Finset W33
namespace Private963

lemma txFree {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : (fiber W (17*u)).Nonempty) (hx : (fiber W (25*u)).Nonempty) :
    Free 6 (fiber W u) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨x,hx⟩ := hx
  exact fun _ hG hc ha => row_tx hw hu hG hc ha ht hx

lemma txAlt {W G : Finset ℤ} {u y x t : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hy : y ∈ fiber W (-3*u)) (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G)
    (hn : ¬ Form G (-3) y) (hx : x ∈ fiber W (25*u)) (ht : t ∈ fiber W (17*u)) :
    Form G 4 (y - x) ∨ y - t + x = G.sum id := by
  obtain ⟨j,b,c,hj,hj',hb,hb',hc₁,hc₂,he,hf⟩ :=
    rowFive hw hu hG hc ha t ht x hx y hy (by intro j hl hr; omega)
      (by intro j b hl hr bl br; interval_cases b <;> omega) (by decide) (by decide) (by decide)
  have cases : (j = -3 ∧ b = 0 ∧ c = 0) ∨ (j = 4 ∧ b = 0 ∧ c = 1) ∨
      (j = 5 ∧ b = 1 ∧ c = -1) := by
    interval_cases b <;> interval_cases c <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact absurd (by simpa using hf) hn
  · exact Or.inl (by simpa using hf)
  · right; exact form_top (G := G) (by rw [hc]; simpa using hf)

lemma txRows {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : 2 ≤ (fiber W (17*u)).card) :
    ∀ y ∈ fiber W (-3*u), ∀ G ⊆ fiber W u, G.card = 5 → Aff G →
    Form G (-3) y ∨ ∀ x ∈ fiber W (25*u), Form G 4 (y-x) := by
  intro y hy G hG hc ha
  refine or_iff_not_imp_left.mpr fun hn x hx => ?_
  obtain ⟨t,ht,t',ht',ne⟩ := one_lt_card.mp ht
  have h := txAlt hw hu hy hG hc ha hn hx ht
  have h' := txAlt hw hu hy hG hc ha hn hx ht'
  by_contra bad
  have := h.resolve_left bad
  have := h'.resolve_left bad
  omega

theorem tauStrong {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a y _ _ t _ x _ => 9 ≤ a →
      ((1 ≤ t ∧ 7 ≤ x) ∨ (2 ≤ t ∧ 6 ≤ x)) → Ceiling a y) := by
  unfold Around count32
  intro ha hs
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (fiber W (17*u)).card by omega)
  refine skewTau (txFree hw hu ⟨t,ht⟩ (card_pos.mp (by omega))) ha ?_
  intro y hy G hG hc hA _
  by_contra hn
  let P := G.image (fun g => y - G.sum id + g)
  have hp : P.card ≤ 5 := card_image_le.trans hc.le
  have mem : ∀ x : ℤ, Form G 4 (y-x) → x ∈ P := by
    intro x h
    obtain ⟨g,hg,he⟩ := form_top1 (G := G) (v := y-x) (by rw [hc]; exact h)
    exact mem_image.mpr ⟨g,hg,by omega⟩
  rcases hs with h | h
  · have sub : fiber W (25*u) ⊆ insert (G.sum id + t - y) P := by
      intro x hx
      rcases txAlt hw hu hy hG hc hA hn hx ht with h4 | eq
      · exact mem_insert_of_mem (mem _ h4)
      · exact mem_insert.mpr (Or.inl (by omega))
    have n := (card_le_card sub).trans (card_insert_le _ _)
    omega
  · have sub : fiber W (25*u) ⊆ P := fun x hx =>
      mem _ ((txRows hw hu h.1 y hy G hG hc hA).resolve_left hn x hx)
    have n := card_le_card sub
    omega

theorem allXV : XVGrid := xvFromTau skewTau
theorem allZTStrong :
    ∀ W : Finset ℤ, Test65 W → ∀ u : ℤ, u%4=1 →
      Around W u (fun a y z _ t _ _ _ => 9 ≤ a → 3 ≤ t → 3 ≤ z →
        13 ≤ t+z → 19 ≤ t+z+min t z → Ceiling a y) := ztStrong skewTau

end Private963

-- Projection963
-- W33 is due to @jleguina (PR 67185), with the original credits to
-- @dasante78 in Core963. The injectivity check follows BoundsControls.
open Finset W33

namespace Private963
namespace ProjectionAux

-- Enumerate ternary linear combinations with coefficient total j.
private def values : List ℤ → ℤ → List ℤ
  | [], j => if j = 0 then [0] else []
  | x :: xs, j => values xs j ++ (values xs (j-1)).map (· + x) ++
      (values xs (j+1)).map (· - x)

private lemma covers {xs : List ℤ} {j w : ℤ} (h : Form xs.toFinset j w) :
    w ∈ values xs j := by
  induction xs generalizing j w with
  | nil =>
    rw [List.toFinset_nil] at h
    obtain ⟨rfl,rfl⟩ := form_empty.mp h
    simp [values]
  | cons x xs ih =>
    rw [List.toFinset_cons] at h
    simp only [values, List.mem_append, List.mem_map]
    by_cases hx : x ∈ xs.toFinset
    · rw [insert_eq_of_mem hx] at h
      exact Or.inl (Or.inl (ih h))
    rcases (form_insert hx).mp h with h | h | h
    · exact Or.inl (Or.inl (ih h))
    · exact Or.inl (Or.inr ⟨w-x,ih h,by omega⟩)
    · exact Or.inr ⟨w+x,ih h,by omega⟩

private structure Row where
  xs : List ℤ
  total : ℤ
  thirds : List ℤ

-- Generated by projection/rows.py from the 13 centered rows of CONCENTRATE.py.
private def rows : List Row := [
  ⟨[-1, 2, 4, 5, 6], 16, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18]⟩,
  ⟨[-5, 0, 2, 3, 4], 4, [-4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 9, 14]⟩,
  ⟨[-4, 0, 3, 5, 6], 10, [-2, -1, 0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 14, 18]⟩,
  ⟨[-2, 2, 4, 5, 6], 15, [3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 19]⟩,
  ⟨[-3, 2, 4, 5, 6], 14, [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 20]⟩,
  ⟨[-6, 1, 3, 4, 5], 7, [-3, -2, -1, 0, 1, 2, 3, 5, 8, 9, 10, 12, 19]⟩,
  ⟨[-6, 2, 4, 5, 6], 11, [-1, 0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 15, 23]⟩,
  ⟨[-2, 0, 1, 2, 6], 7, [-5, -1, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11]⟩,
  ⟨[-4, 0, 1, 2, 4], 3, [-5, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 11]⟩,
  ⟨[-4, -1, 4, 5, 6], 10, [-2, -1, 0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 15, 18]⟩,
  ⟨[-5, 1, 2, 3, 5], 6, [-4, -2, -1, 0, 1, 2, 3, 4, 6, 8, 9, 10, 16]⟩,
  ⟨[-5, 1, 3, 4, 5], 8, [-2, -1, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 18]⟩,
  ⟨[-5, 0, 3, 4, 5], 7, [-3, -2, -1, 0, 1, 2, 3, 4, 7, 8, 9, 12, 17]⟩]

private def missing (rs : List Row) (k : ℤ) : Finset ℤ :=
  ((rs.filter (fun r => decide (k ∉ r.thirds))).map Row.total).toFinset


-- The finite checks include all row data used by the proof.
private abbrev valid (r : Row) : Prop :=
  r.xs.toFinset.card = 5 ∧ (∀ x ∈ r.xs, -6 ≤ x ∧ x ≤ 6) ∧
  r.xs.toFinset.sum id = r.total ∧
  (r.xs.toFinset.powerset.image (fun T => (T.card,T.sum id))).card =
    r.xs.toFinset.powerset.card ∧
  (∀ x ∈ values r.xs 2, -7 ≤ x) ∧
  (∀ x ∈ values r.xs 3, -5 ≤ x ∧ x ≤ 23 ∧ x ∈ r.thirds)

set_option maxHeartbeats 2000000 in
private lemma checkRows : ∀ r ∈ rows, valid r := by decide +kernel

set_option maxHeartbeats 2000000 in
private lemma checkMissing : ∀ k ∈ Icc (-5 : ℤ) 23, 3 ≤ (missing rows k).card := by
  decide +kernel

private lemma eligible (r : Row) (hr : r ∈ rows) : Aff r.xs.toFinset := by
  have hi : Set.InjOn (fun T : Finset ℤ => (T.card, T.sum id))
      (r.xs.toFinset.powerset : Set (Finset ℤ)) :=
    card_image_iff.mp (checkRows r hr).2.2.2.1
  intro T hT S hS _ hc hs
  exact hi (mem_powerset.mpr hT) (mem_powerset.mpr hS) (Prod.ext hc hs)

-- There are three distinct missing totals. Two exceptions leave at least one.
private lemma pick (k c e : ℤ) (hk : -5 ≤ k ∧ k ≤ 23) :
    ∃ r ∈ rows, k ∉ r.thirds ∧ r.total ≠ c ∧ r.total ≠ e := by
  have h := checkMissing k (mem_Icc.mpr hk)
  have hn : ¬ missing rows k ⊆ {c,e} :=
    fun hs => by have := (card_le_card hs).trans card_le_two; omega
  obtain ⟨a,ha,hn⟩ := not_subset.mp hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
  simp only [mem_insert,mem_singleton] at hn
  exact ⟨r,hr,of_decide_eq_true hk,by omega,by omega⟩

-- Division recovers the exact index whenever the value has a representation.
private lemma indexEq {x k r d j : ℤ} (hd : d ≠ 0) (h : x = j*r+d*k) :
    (x-j*r)/d = k := by
  rw [h,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hd]

lemma lower {A : Finset ℤ} {r d w b c e : ℤ} (hd : d ≠ 0)
    (hA : ∀ x : ℤ, -6 ≤ x → x ≤ 6 → r+d*x ∈ A)
    (hyp : ∀ G ⊆ A, G.card = 5 → Aff G →
      Form G 2 w ∨ Form G 3 b ∨ G.sum id = c ∨ G.sum id = e) :
    ∃ i : ℤ, -7 ≤ i ∧ w = 2*r+d*i := by
  let k := max (-5) (min 23 ((b-3*r)/d))
  obtain ⟨R,hR,hk,hc,he⟩ := pick k ((c-5*r)/d) ((e-5*r)/d) (by unfold k; omega)
  obtain ⟨hsize,hrange,hsum,_,two,three⟩ := checkRows R hR
  have sub : R.xs.toFinset.image (aff r d) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := hrange i (List.mem_toFinset.mp hi)
    exact hA i hl hu
  have hsum' : (R.xs.toFinset.image (aff r d)).sum id = 5*r+d*R.total := by
    rw [sum_image_aff hd, hsize, hsum]
    norm_num
  rcases hyp _ sub (by rw [card_image_aff hd, hsize])
      ((aff_image_aff_iff hd).mpr (eligible R hR)) with h | h | h | h
  · obtain ⟨i,hi,hf⟩ := (form_image_aff hd).mp h
    exact ⟨i,two i (covers hf),hi⟩
  · obtain ⟨i,hi,hf⟩ := (form_image_aff hd).mp h
    obtain ⟨hl,hu,hm⟩ := three i (covers hf)
    have eq : k = i := by
      unfold k
      rw [indexEq hd hi]
      omega
    exact absurd (eq.symm ▸ hm) hk
  · exact absurd (indexEq hd (h.symm.trans hsum')).symm hc
  · exact absurd (indexEq hd (h.symm.trans hsum')).symm he

end ProjectionAux

-- Use the same rows in both directions. Reflection changes only the sign
-- of the step about the center, so the two recovered indices are opposite.
theorem projection : Projection := by
  intro A m d hd hA w b c e hyp
  let r := m+6*d
  have forward : ∀ x : ℤ, -6 ≤ x → x ≤ 6 → r+d*x ∈ A := by
    intro x hl hu
    rw [show r+d*x = m+d*(6+x) by unfold r; ring]
    exact hA _ (by omega) (by omega)
  have backward : ∀ x : ℤ, -6 ≤ x → x ≤ 6 → r+(-d)*x ∈ A := by
    intro x hl hu
    rw [show r+(-d)*x = m+d*(6-x) by unfold r; ring]
    exact hA _ (by omega) (by omega)
  obtain ⟨i,hi,eqi⟩ := ProjectionAux.lower hd forward hyp
  obtain ⟨j,hj,eqj⟩ := ProjectionAux.lower (neg_ne_zero.mpr hd) backward hyp
  have he : i = -j := mul_left_cancel₀ hd (by
    rw [mul_neg, ← neg_mul]
    exact add_left_cancel (eqi.symm.trans eqj))
  exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,eqi.symm⟩

end Private963

-- DenseProof
-- Replay the frozen support trees. The variables in each branch are predecessors.
namespace Private963
namespace DenseAux

private structure C (a y z p t v x q : ℕ) : Prop where
  total : a+y+z+p+t+v+x+q = 65
  l0 : DenseRule a y z p t v x q
  l1 : DenseRule y z p t v x q a
  l2 : DenseRule z p t v x q a y
  l3 : DenseRule p t v x q a y z
  l4 : DenseRule t v x q a y z p
  l5 : DenseRule v x q a y z p t
  l6 : DenseRule x q a y z p t v
  l7 : DenseRule q a y z p t v x

private lemma C.r {a y z p t v x q : ℕ} (h : C a y z p t v x q) :
    C y z p t v x q a :=
  ⟨by have := h.total; omega, h.l1, h.l2, h.l3, h.l4, h.l5, h.l6, h.l7, h.l0⟩

private lemma pl {a b c : ℕ} (h : 14 ≤ a → b*c ≤ 1) :
    a ≤ 13 ∨ b ≤ 1 ∨ c ≤ 0 := by
  by_cases ha : 14 ≤ a
  · by_cases hb : 2 ≤ b
    · have := Nat.mul_le_mul_right c hb
      have := h ha
      omega
    · omega
  · omega

private lemma pr {a b c : ℕ} (h : 14 ≤ a → b*c ≤ 1) :
    a ≤ 13 ∨ c ≤ 1 ∨ b ≤ 0 :=
  pl (by rw [Nat.mul_comm c b]; exact h)

private def Anchor (_a y z p t v x q : ℕ) : Prop :=
  y+z+p+t+v+x+q ≤ 56 ∧
  z+p+t+v+x+q ≤ 48 ∧
  p+t+v+x+q ≤ 40 ∧
  t+v+x+q ≤ 32 ∧
  v+x+q ≤ 24 ∧
  x+q ≤ 16 ∧
  q ≤ 8

-- A cyclic rotation beginning at a minimum score has each prefix above its mean.
-- The score at index i is 8 times the prefix sum plus 65 times (7-i).
private lemma rotateFull
    (bad : ∀ {a y z p t v x q : ℕ}, C (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) (q+1) →
      Anchor (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) (q+1) → False)
    {a y z p t v x q : ℕ} (h : C (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) (q+1)) : False := by
  have tot := h.total
  let scores : Finset ℕ := {455, 8*(a+1)+390, 8*(a+1+y+1)+325, 8*(a+1+y+1+z+1)+260, 8*(a+1+y+1+z+1+p+1)+195, 8*(a+1+y+1+z+1+p+1+t+1)+130, 8*(a+1+y+1+z+1+p+1+t+1+v+1)+65, 8*(a+1+y+1+z+1+p+1+t+1+v+1+x+1)+0}
  have hn : scores.Nonempty := ⟨455, by simp [scores]⟩
  let m := scores.min' hn
  have hm : m ∈ scores := scores.min'_mem hn
  have h0 : m ≤ 455 := scores.min'_le _ (by simp [scores])
  have h1 : m ≤ 8*(a+1)+390 := scores.min'_le _ (by simp [scores])
  have h2 : m ≤ 8*(a+1+y+1)+325 := scores.min'_le _ (by simp [scores])
  have h3 : m ≤ 8*(a+1+y+1+z+1)+260 := scores.min'_le _ (by simp [scores])
  have h4 : m ≤ 8*(a+1+y+1+z+1+p+1)+195 := scores.min'_le _ (by simp [scores])
  have h5 : m ≤ 8*(a+1+y+1+z+1+p+1+t+1)+130 := scores.min'_le _ (by simp [scores])
  have h6 : m ≤ 8*(a+1+y+1+z+1+p+1+t+1+v+1)+65 := scores.min'_le _ (by simp [scores])
  have h7 : m ≤ 8*(a+1+y+1+z+1+p+1+t+1+v+1+x+1)+0 := scores.min'_le _ (by simp [scores])
  simp only [scores, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
  · exact bad h (by unfold Anchor; omega)
  · exact bad h.r (by unfold Anchor; omega)
  · exact bad h.r.r (by unfold Anchor; omega)
  · exact bad h.r.r.r (by unfold Anchor; omega)
  · exact bad h.r.r.r.r (by unfold Anchor; omega)
  · exact bad h.r.r.r.r.r (by unfold Anchor; omega)
  · exact bad h.r.r.r.r.r.r (by unfold Anchor; omega)
  · exact bad h.r.r.r.r.r.r.r (by unfold Anchor; omega)


variable {a y z p t v x q : ℕ}
private lemma Z (h : DenseRule a y z p t v x q) :
    9≤a → 3≤t → 3≤z → 13≤t+z → 19≤t+z+min t z →
    a+y≤16 ∧ (11≤a → a+y≤15) ∧ (13≤a → y=0) := h.zt
private lemma T (h : DenseRule a y z p t v x q) :
    9≤a → ((1≤t ∧ 7≤x) ∨ (2≤t ∧ 6≤x)) →
    a+y≤16 ∧ (11≤a → a+y≤15) ∧ (13≤a → y=0) := h.tau
private lemma X (h : DenseRule a y z p t v x q) :
    9≤a → 10≤x → 5≤v → 18≤x+v →
    a+y≤16 ∧ (11≤a → a+y≤15) ∧ (13≤a → y=0) := h.xv
set_option maxHeartbeats 4000000 in
private lemma m0 {a y z p t v:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) 0 0):False:=by
 have:=h.total
 have:a+t≤30:=by have:=h.l0.base.opp;omega
 have:y+v≤30:=by have:=h.l1.base.opp;omega
 have:z≤23:=by have:=h.l2.base.opp25;omega
 have:p≤23:=by have:=h.l3.base.opp25;omega
 have:a≤23:=by have:=h.l0.base.af;omega
 have:y≤23:=by have:=h.l1.base.af;omega
 have:t≤23:=by have:=h.l4.base.af;omega
 by_cases v≤12
 by_cases z≤0
 by_cases y≤12
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 have:a≤13:=by have:=h.l0.p15;omega
 have:a≤11:=by have:=h.l0.yp;omega
 by_cases t≤12
 have:=pl h.l3.base.xv
 omega
 have:=pl h.l4.base.tx
 have:=pr h.l4.base.xv
 omega
 have:=pr h.l1.base.tz
 have:=h.l1.p14
 omega
 have:a+t≤22:=by have:=h.l0.base.opp25;omega
 have:t≤12:=by have:=pr h.l4.base.tx;omega
 have:a≤12:=by have:=pr h.l0.base.tz;omega
 by_cases y≤12
 by_cases p≤12
 by_cases z≤12
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 by_cases t≤9
 have:v≤11:=by have:=h.l5.xp;omega
 by_cases y≤11
 by_cases y≤7
 have:=Z h.l0
 omega
 have:p≤9:=by have:=Z h.l1;omega
 have:=Z h.l1
 have:=h.l4.base.tau
 omega
 have:p≤11:=by have:=Z h.l1;omega
 have:=Z h.l1
 have:=Z h.l0
 omega
 have:a≤11:=by have:=Z h.l0;omega
 have:v≤6:=by have:=h.l4.caps.sharp;omega
 have:a≤7:=by have:=Z h.l0;omega
 have:=T h.l4
 have:=h.l1.yp
 omega
 have:a+y≤20:=by have:=h.l2.base.sx;omega
 have:v≤6:=by have:=h.l2.base.pq1;omega
 have:t≤11:=by have:=T h.l4;omega
 have:z≤15:=by have:=h.l2.base.cx;omega
 have:v≤5:=by have:=h.l2.base.pq2;omega
 have:a≤7:=by have:=Z h.l0;omega
 have:=h.l1.yp
 have:=X h.l3
 omega
 have:y≤0:=by have:=pl h.l3.base.xv;omega
 have:a≤0:=by have:=pr h.l3.base.xv;omega
 have:=h.l3.base.cx
 have:=h.l2.base.large
 omega
 have:v≤0:=by have:=pl h.l1.base.tz;omega
 have:p≤0:=by have:=pr h.l1.base.tz;omega
 have:=h.l1.p14
 have:=h.l2.base.sx
 omega
 have:p≤0:=by have:=pr h.l5.base.tx;omega
 have:=pr h.l5.base.xv
 have:=h.l5.p14
 omega
set_option maxHeartbeats 4000000 in
private lemma m1 {a y z p t x:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) (t+1) 0 (x+1) 0):False:=by
 have:=h.total
 have:a+t≤22:=by have:=h.l0.base.opp25;omega
 have:z+x≤22:=by have:=h.l2.base.opp25;omega
 have:y≤23:=by have:=h.l1.base.af;omega
 have:p≤23:=by have:=h.l3.base.af;omega
 by_cases x≤12
 by_cases t≤12
 by_cases a≤12
 by_cases z≤12
 by_cases p≤12
 by_cases a≤11
 by_cases y≤12
 by_cases z≤11
 by_cases a≤9
 have:x≤11:=by have:=h.l6.xp;omega
 by_cases z≤9
 have:a≤7:=by have:=h.l0.base.tau;omega
 have:=Z h.l2
 have:=X h.l3
 omega
 have:=h.l2.base.tau
 have:=h.l2.caps.eleven
 omega
 have:y≤6:=by have:=h.l0.caps.sharp;omega
 have:=h.l2.base.tau
 have:=T h.l0
 omega
 have:=T h.l2
 have:=h.l2.caps.twelve
 omega
 have:p+x≤20:=by have:=h.l1.base.sz;omega
 have:t≤6:=by have:=h.l1.base.pq1;omega
 have:y≤15:=by have:=h.l1.base.cz;omega
 have:x≤11:=by have:=h.l6.xp;omega
 have:=h.l2.base.tau
 have:=h.l0.caps.ten
 omega
 have:x≤5:=by have:=T h.l0;omega
 have:z≤11:=by have:=T h.l2;omega
 have:=h.l0.yp
 have:=h.l0.caps.twelve
 omega
 have:=pl h.l3.base.xv
 have:=pr h.l3.base.xv
 omega
 have:a≤0:=by have:=pr h.l2.base.tx;omega
 have:t≤0:=by have:=pr h.l2.base.tz;omega
 have:=h.l2.base.sx
 have:=pl h.l3.base.xv
 omega
 have:x≤0:=by have:=pr h.l0.base.tx;omega
 have:=pr h.l0.base.tz
 have:=h.l0.p14
 omega
 have:=pr h.l4.base.tx
 have:=pr h.l4.base.xv
 omega
 have:=pr h.l6.base.xv
 have:=h.l6.p14
 omega
set_option maxHeartbeats 4000000 in
private lemma m2 {a y z p v x:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) 0 (v+1) (x+1) 0):False:=by
 have:=h.total
 have:y+v≤30:=by have:=h.l1.base.opp;omega
 have:z+x≤30:=by have:=h.l2.base.opp;omega
 have:a≤23:=by have:=h.l0.base.opp25;omega
 have:p≤23:=by have:=h.l3.base.opp25;omega
 have:y≤23:=by have:=h.l1.base.af;omega
 have:z≤23:=by have:=h.l2.base.af;omega
 have:v≤23:=by have:=h.l5.base.af;omega
 have:x≤23:=by have:=h.l6.base.af;omega
 by_cases p≤0
 by_cases x≤12
 by_cases z≤12
 have:z+x≤22:=by have:=h.l2.base.opp25;omega
 have:v≤13:=by have:=h.l5.p15;omega
 have:z≤11:=by have:=T h.l2;omega
 have:v≤11:=by have:=h.l5.yp;omega
 by_cases a≤12
 have:=pl h.l1.base.tz
 omega
 have:=pl h.l0.base.xv
 have:=pr h.l0.base.xv
 omega
 have:=pr h.l2.base.tx
 have:=h.l2.p14
 omega
 have:=pr h.l6.base.tz
 have:=h.l6.p14
 omega
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 have:y≤12:=by have:=pr h.l1.base.tz;omega
 by_cases x≤12
 by_cases z≤12
 by_cases p≤12
 have:z+x≤22:=by have:=h.l2.base.opp25;omega
 have:v≤11:=by have:=h.l5.xp;omega
 by_cases a≤12
 by_cases v≤9
 by_cases z≤9
 by_cases v≤7
 have:=h.l2.base.tau
 have:=X h.l0
 omega
 have:=h.l5.base.tau
 have:=Z h.l1
 omega
 have:=T h.l2
 have:=h.l2.caps.sharp
 omega
 have:y≤11:=by have:=Z h.l1;omega
 have:x≤6:=by have:=h.l5.caps.sharp;omega
 have:=h.l2.base.tau
 have:=Z h.l1
 omega
 have:x≤0:=by have:=pl h.l0.base.xv;omega
 have:=pr h.l0.base.xv
 have:=T h.l2
 omega
 have:y≤0:=by have:=pl h.l3.base.xv;omega
 have:=pr h.l3.base.xv
 have:=T h.l5
 omega
 have:x≤0:=by have:=pl h.l2.base.tx;omega
 have:a≤0:=by have:=pr h.l2.base.tx;omega
 have:=h.l2.p14
 have:=pl h.l3.base.xv
 omega
 have:z≤0:=by have:=pl h.l6.base.tz;omega
 have:=pr h.l6.base.tz
 have:=h.l3.base.pq1
 omega
set_option maxHeartbeats 4000000 in
private lemma m3 {a y z t v x:ℕ} (h:C (a+1) (y+1) (z+1) 0 (t+1) (v+1) (x+1) 0):False:=by
 have:=h.total
 have:a+t≤22:=by have:=h.l0.base.opp25;omega
 have:z+x≤22:=by have:=h.l2.base.opp25;omega
 have:y+v≤25:=by have:=h.l1.base.adj28;omega
 have:y≤23:=by have:=h.l1.base.af;omega
 have:v≤23:=by have:=h.l5.base.af;omega
 by_cases z≤12
 by_cases x≤12
 by_cases a≤12
 by_cases t≤12
 by_cases y≤18
 by_cases v≤18
 by_cases y≤12
 by_cases v≤12
 by_cases t≤11
 by_cases a≤9
 have:x≤11:=by have:=h.l6.xp;omega
 have:t≤10:=by have:=h.l4.caps.twelve;omega
 have:t≤7:=by have:=h.l4.base.tau;omega
 have:z≤11:=by have:=h.l2.xp;omega
 have:a≤7:=by have:=h.l0.base.tau;omega
 have:=h.l5.yp
 have:=h.l1.yp
 omega
 have:=T h.l0
 have:=h.l0.caps.eleven
 omega
 have:=T h.l4
 have:=h.l4.caps.twelve
 omega
 have:a≤5:=by have:=h.l5.p14;omega
 have:y≤11:=by have:=h.l1.yp;omega
 by_cases a≤0
 have:=X h.l4
 omega
 have:=h.l4.base.tau
 have:=h.l5.p15
 omega
 have:t≤5:=by have:=h.l1.p14;omega
 have:v≤11:=by have:=h.l5.yp;omega
 by_cases t≤0
 have:=X h.l0
 omega
 have:=h.l0.base.tau
 have:=h.l1.p15
 omega
 have:=h.l5.p15
 have:=T h.l4
 omega
 have:t≤4:=by have:=h.l1.p15;omega
 have:=T h.l0
 have:=h.l5.yp
 omega
 have:=pr h.l4.base.tx
 have:=pr h.l4.base.xv
 omega
 have:=pr h.l0.base.tz
 have:=pr h.l0.base.xv
 omega
 have:=pr h.l6.base.tx
 have:=pr h.l6.base.tz
 omega
 have:=pr h.l2.base.tx
 have:=pr h.l2.base.tz
 omega
set_option maxHeartbeats 4000000 in
private lemma m4 {a y z p t v x:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) 0):False:=by
 have:=h.total
 have:y+v≤30:=by have:=h.l1.base.opp;omega
 have:a+t≤22:=by have:=h.l0.base.opp25;omega
 have:z+x≤22:=by have:=h.l2.base.opp25;omega
 have:p≤23:=by have:=h.l3.base.opp25;omega
 have:y≤23:=by have:=h.l1.base.af;omega
 have:v≤23:=by have:=h.l5.base.af;omega
 by_cases x≤12
 by_cases a≤12
 by_cases t≤12
 by_cases z≤12
 by_cases v≤12
 by_cases y≤12
 by_cases p≤12
 by_cases a≤11
 by_cases z≤11
 by_cases v≤11
 by_cases p≤0
 by_cases a≤9
 have:x≤11:=by have:=h.l6.xp;omega
 by_cases t≤9
 have:a≤7:=by have:=h.l0.base.tau;omega
 have:t≤7:=by have:=h.l4.base.tau;omega
 have:=h.l5.caps.twelve
 have:=h.l1.yp
 omega
 have:=h.l4.base.tau
 have:=h.l4.caps.sharp
 omega
 have:=h.l0.caps.sharp
 have:=h.l4.base.tau
 omega
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 by_cases t≤11
 by_cases x≤11
 by_cases t≤9
 by_cases t≤7
 by_cases z≤9
 by_cases v≤9
 by_cases z≤7
 by_cases t≤0
 have:=Z h.l1
 omega
 by_cases a≤10
 by_cases a≤9
 by_cases y≤8
 have:v≤7:=by have:=h.l5.base.tau;omega
 by_cases a≤7
 have:=h.l6.base.beta7
 have:=Z h.l1
 omega
 have:=h.l0.base.tau
 have:=h.l6.base.beta7
 omega
 have:a≤8:=by have:=h.l0.caps.ten;omega
 by_cases v≤7
 by_cases a≤7
 by_cases y+z≤14
 have:=X h.l3
 omega
 have:p≤11:=by have:=Z h.l1;omega
 have:=Z h.l1
 have:=X h.l3
 omega
 have:=h.l0.base.tau
 omega
 have:=Z h.l1
 have:=h.l5.base.tau
 omega
 have:y≤8:=by have:=h.l0.caps.eleven;omega
 have:=T h.l0
 have:=h.l5.base.tau
 omega
 have:y≤4:=by have:=h.l0.caps.twelve;omega
 have:=h.l5.base.tau
 have:=T h.l0
 omega
 by_cases z+p≤14
 have:a≤7:=by have:=h.l0.base.tau;omega
 have:p≤4:=by have:=Z h.l1;omega
 have:=h.l5.caps.ten
 have:=Z h.l1
 omega
 have:a≤5:=by have:=T h.l2;omega
 have:a≤4:=by have:=h.l2.base.tau;omega
 have:=Z h.l2
 have:=Z h.l1
 omega
 by_cases y≤11
 by_cases p≤5
 have:p≤4:=by have:=h.l5.base.tau;omega
 have:=h.l5.caps.eleven
 have:=h.l0.base.tau
 omega
 have:v+x≤13:=by have:=T h.l5;omega
 have:=T h.l2
 have:=Z h.l1
 omega
 have:p≤2:=by have:=Z h.l1;omega
 have:=h.l5.caps.eleven
 have:=h.l0.base.tau
 omega
 by_cases a≤5
 by_cases a≤4
 by_cases v≤9
 by_cases v≤7
 have:t≤5:=by have:=Z h.l2;omega
 have:=h.l2.caps.twelve
 have:=Z h.l1
 omega
 have:=Z h.l1
 have:=h.l5.base.tau
 omega
 have:y≤11:=by have:=Z h.l1;omega
 have:x≤6:=by have:=h.l5.caps.sharp;omega
 have:=Z h.l1
 have:=h.l2.caps.sharp
 omega
 have:=T h.l2
 have:=h.l5.caps.sharp
 omega
 have:z+p≤13:=by have:=T h.l2;omega
 have:a≤7:=by have:=h.l0.base.tau;omega
 have:v≤10:=by have:=h.l5.caps.twelve;omega
 have:v≤9:=by have:=h.l5.caps.eleven;omega
 have:=h.l1.yp
 have:=h.l5.caps.ten
 omega
 by_cases t+v≤14
 by_cases y≤11
 by_cases a≤10
 by_cases z≤9
 by_cases a≤9
 by_cases y≤8
 have:z≤7:=by have:=Z h.l2;omega
 by_cases a≤7
 have:=h.l6.base.beta7
 have:=Z h.l1
 omega
 have:=h.l0.base.tau
 have:=h.l6.base.beta7
 omega
 have:a≤8:=by have:=h.l0.caps.ten;omega
 by_cases z≤7
 by_cases a≤7
 by_cases y+z≤14
 have:=X h.l3
 omega
 have:=Z h.l1
 have:=X h.l3
 omega
 have:=h.l0.base.tau
 omega
 have:z+p≤14:=by have:=Z h.l2;omega
 have:=Z h.l1
 have:=h.l0.base.tau
 omega
 have:y≤6:=by have:=h.l0.caps.sharp;omega
 have:=h.l2.base.tau
 have:=T h.l0
 omega
 by_cases z+p≤14
 have:=h.l0.base.tau
 omega
 have:=T h.l2
 have:=Z h.l2
 omega
 have:y≤4:=by have:=h.l0.caps.twelve;omega
 have:=h.l2.base.tau
 have:=T h.l0
 omega
 have:z+t≤14:=by have:=h.l1.yp;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 have:v≤5:=by have:=Z h.l1;omega
 have:=h.l0.caps.ten
 have:=X h.l3
 omega
 have:z≤5:=by have:=T h.l4;omega
 by_cases y≤11
 by_cases z≤4
 by_cases a≤9
 by_cases v≤9
 have:a≤7:=by have:=Z h.l4;omega
 have:v≤7:=by have:=h.l5.base.tau;omega
 have:=Z h.l4
 have:=h.l1.base.beta7
 omega
 have:x≤6:=by have:=h.l5.caps.sharp;omega
 have:=X h.l3
 have:=T h.l5
 omega
 have:=Z h.l4
 have:=X h.l3
 omega
 have:=h.l4.base.tau
 have:=h.l5.base.tau
 omega
 have:p≤4:=by have:=Z h.l1;omega
 have:=h.l0.caps.twelve
 have:=Z h.l4
 omega
 by_cases z≤5
 by_cases y≤11
 by_cases a≤10
 by_cases a≤9
 by_cases a≤7
 by_cases v≤9
 by_cases v≤8
 by_cases v≤7
 by_cases t+v≤14
 have:=X h.l3
 omega
 have:z≤4:=by have:=h.l4.base.tau;omega
 have:a≤5:=by have:=Z h.l4;omega
 have:y+z≤14:=by have:=Z h.l1;omega
 have:=Z h.l4
 have:=Z h.l4
 omega
 have:=h.l5.base.tau
 have:=X h.l3
 omega
 have:x≤8:=by have:=h.l5.caps.ten;omega
 have:=h.l4.caps.twelve
 have:=h.l4.caps.eleven
 omega
 have:x≤6:=by have:=h.l5.caps.sharp;omega
 have:=h.l4.caps.twelve
 have:=h.l4.caps.eleven
 omega
 by_cases t+v≤14
 have:=h.l0.base.tau
 omega
 have:z≤4:=by have:=h.l4.base.tau;omega
 have:x≤3:=by have:=Z h.l4;omega
 have:=X h.l3
 have:=h.l4.caps.sharp
 omega
 by_cases t+v≤14
 have:=h.l0.base.tau
 omega
 have:z≤4:=by have:=h.l4.base.tau;omega
 have:x≤2:=by have:=Z h.l4;omega
 have:=X h.l3
 have:=h.l4.caps.sharp
 omega
 have:=h.l0.caps.twelve
 have:=Z h.l4
 omega
 have:z+t≤14:=by have:=h.l1.yp;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 by_cases a≤9
 by_cases v≤9
 have:a≤8:=by have:=h.l0.caps.ten;omega
 have:v≤7:=by have:=Z h.l1;omega
 have:=Z h.l1
 have:=X h.l3
 omega
 have:=Z h.l1
 have:=h.l5.caps.sharp
 omega
 have:z≤2:=by have:=Z h.l0;omega
 have:=X h.l3
 have:=h.l0.caps.eleven
 omega
 have:t+v≤13:=by have:=T h.l4;omega
 have:y≤11:=by have:=h.l1.yp;omega
 by_cases a≤9
 by_cases z≤9
 by_cases a≤7
 have:z≤7:=by have:=Z h.l2;omega
 by_cases p≤9
 have:=h.l6.base.beta8
 omega
 have:v≤2:=by have:=Z h.l1;omega
 by_cases y≤8
 have:=h.l6.base.beta7
 omega
 have:=X h.l3
 have:=Z h.l1
 omega
 have:=Z h.l0
 have:=h.l2.base.tau
 omega
 have:=T h.l2
 have:=Z h.l2
 omega
 have:=Z h.l0
 have:=h.l2.base.tau
 omega
 have:y+t≤14:=by have:=h.l6.xp;omega
 by_cases y≤0
 by_cases z≤9
 have:t≤9:=by have:=Z h.l4;omega
 have:z≤7:=by have:=h.l2.base.tau;omega
 have:=T h.l5
 have:=h.l6.base.beta7
 omega
 have:=Z h.l2
 have:=h.l0.base.beta7
 omega
 have:v≤9:=by have:=h.l5.caps.eleven;omega
 have:v≤8:=by have:=h.l5.caps.ten;omega
 by_cases z≤9
 by_cases t≤7
 by_cases a≤9
 by_cases z≤7
 have:v≤7:=by have:=h.l5.base.tau;omega
 have:y≤11:=by have:=Z h.l1;omega
 have:z≤6:=by have:=h.l6.base.beta8;omega
 have:=h.l6.base.beta7
 have:=h.l0.base.tau
 omega
 have:a≤4:=by have:=h.l2.base.tau;omega
 have:=Z h.l2
 have:=h.l1.base.beta7
 omega
 have:a+y≤13:=by have:=T h.l0;omega
 have:=h.l6.base.beta7
 have:=h.l6.base.beta8
 omega
 have:t+v≤14:=by have:=Z h.l4;omega
 have:z≤7:=by have:=h.l2.base.tau;omega
 by_cases a≤7
 have:=h.l6.base.beta7
 omega
 have:=h.l0.base.tau
 have:=h.l6.base.beta7
 omega
 have:p≤6:=by have:=h.l2.caps.sharp;omega
 have:a+y≤14:=by have:=X h.l0;omega
 have:=T h.l2
 have:=h.l4.caps.twelve
 omega
 have:z≤5:=by have:=T h.l4;omega
 by_cases a≤0
 have:v≤7:=by have:=h.l5.base.tau;omega
 have:y≤11:=by have:=Z h.l1;omega
 have:=h.l6.xp
 have:=h.l1.base.beta7
 omega
 have:z≤4:=by have:=T h.l4;omega
 have:v≤4:=by have:=h.l4.caps.twelve;omega
 have:x≤11:=by have:=Z h.l4;omega
 have:a≤7:=by have:=Z h.l4;omega
 have:=Z h.l4
 have:=Z h.l4
 omega
 have:p≤5:=by have:=T h.l5;omega
 have:a+p≤14:=by have:=h.l5.xp;omega
 by_cases y≤11
 by_cases y≤0
 have:=h.l4.base.tau
 omega
 have:p≤4:=by have:=T h.l5;omega
 have:x≤4:=by have:=h.l5.caps.twelve;omega
 have:=h.l4.base.tau
 have:=Z h.l0
 omega
 have:p≤0:=by have:=h.l1.base.opp25;omega
 have:=h.l5.caps.twelve
 have:=h.l4.base.tau
 omega
 have:a≤5:=by have:=T h.l2;omega
 have:a+v≤14:=by have:=h.l2.xp;omega
 by_cases t≤9
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 by_cases t≤7
 have:a≤4:=by have:=h.l2.base.tau;omega
 have:=h.l2.caps.twelve
 have:=Z h.l2
 omega
 have:t+v≤14:=by have:=T h.l4;omega
 have:=Z h.l2
 have:=h.l1.yp
 omega
 have:t+v≤13:=by have:=T h.l4;omega
 have:=Z h.l2
 have:=h.l1.yp
 omega
 have:x≤5:=by have:=T h.l0;omega
 have:z≤11:=by have:=T h.l2;omega
 have:p+x≤14:=by have:=h.l0.xp;omega
 by_cases v≤11
 by_cases z≤9
 by_cases z≤7
 have:=h.l0.caps.twelve
 have:=h.l0.base.beta7
 omega
 have:=T h.l2
 have:=Z h.l0
 omega
 have:=T h.l2
 have:=Z h.l0
 omega
 have:a+x≤14:=by have:=h.l5.yp;omega
 have:=h.l5.xp
 have:=h.l0.base.beta7
 omega
 have:y≤0:=by have:=pl h.l3.base.xv;omega
 have:a≤0:=by have:=pr h.l3.base.xv;omega
 have:x≤6:=by have:=h.l3.base.pq1;omega
 have:v≤11:=by have:=T h.l5;omega
 have:=h.l3.base.cx
 have:=T h.l4
 omega
 have:v≤0:=by have:=pl h.l1.base.tz;omega
 have:p≤0:=by have:=pr h.l1.base.tz;omega
 have:=h.l1.p14
 have:=h.l0.base.tau
 omega
 have:y≤0:=by have:=pl h.l5.base.tx;omega
 have:=pr h.l5.base.tx
 have:=pr h.l5.base.xv
 omega
 have:x≤0:=by have:=pl h.l2.base.tx;omega
 have:a≤0:=by have:=pr h.l2.base.tx;omega
 have:t≤0:=by have:=pr h.l2.base.tz;omega
 have:a+y≤20:=by have:=h.l2.base.sx;omega
 have:v≤5:=by have:=h.l2.p14;omega
 have:=pr h.l1.base.tz
 have:=h.l2.base.cx
 omega
 have:a≤0:=by have:=pl h.l4.base.tx;omega
 have:z≤0:=by have:=pr h.l4.base.tx;omega
 have:x≤0:=by have:=pr h.l4.base.tz;omega
 have:y≤0:=by have:=pr h.l4.base.xv;omega
 have:=h.l4.base.sx
 have:=pr h.l5.base.tx
 omega
 have:t≤0:=by have:=pl h.l0.base.tx;omega
 have:x≤0:=by have:=pr h.l0.base.tx;omega
 have:z≤0:=by have:=pr h.l0.base.tz;omega
 have:=pr h.l0.base.xv
 have:=h.l0.p14
 omega
 have:t≤0:=by have:=pr h.l6.base.tx;omega
 have:=pr h.l6.base.tz
 have:=pr h.l6.base.xv
 omega
set_option maxHeartbeats 4000000 in
private lemma m5 {a y z p t v x q:ℕ} (h:C (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) (q+1))(ha:Anchor (a+1) (y+1) (z+1) (p+1) (t+1) (v+1) (x+1) (q+1)):False:=by
 have:=h.total
 unfold Anchor at ha
 have:a+t≤22:=by have:=h.l0.base.opp25;omega
 have:y+v≤22:=by have:=h.l1.base.opp25;omega
 have:t≤12:=by have:=pl h.l4.base.tx;omega
 have:p≤12:=by have:=pr h.l3.base.xv;omega
 have:v≤12:=by have:=h.l5.base.pq1;omega
 have:x≤5:=by have:=T h.l0;omega
 have:z≤11:=by have:=T h.l2;omega
 by_cases y≤12
 by_cases a≤12
 by_cases t≤11
 by_cases v≤11
 by_cases y≤11
 by_cases x≤4
 by_cases p≤11
 by_cases t≤9
 by_cases z≤7
 by_cases t≤7
 by_cases v≤7
 by_cases t≤4
 by_cases p≤7
 have:=h.l1.base.tau
 omega
 have:p+t≤14:=by have:=h.l3.base.tau;omega
 have:a≤11:=by have:=h.l0.yp;omega
 by_cases y≤9
 have:=h.l0.caps.sharp
 have:=h.l0.caps.ten
 omega
 have:=Z h.l1
 have:=h.l1.caps.sharp
 omega
 have:z≤5:=by have:=Z h.l0;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 have:p≤10:=by have:=h.l3.caps.twelve;omega
 by_cases p≤9
 by_cases y+z≤14
 have:=h.l3.base.tau
 omega
 have:=Z h.l1
 have:=h.l0.caps.eleven
 omega
 have:=h.l3.base.tau
 omega
 by_cases v+x≤14
 by_cases y≤7
 by_cases z≤5
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 have:t≤5:=by have:=Z h.l0;omega
 have:=T h.l3
 have:=h.l0.caps.sharp
 omega
 have:t≤4:=by have:=Z h.l0;omega
 by_cases v≤9
 by_cases p+t≤14
 by_cases p≤9
 have:=h.l0.caps.twelve
 have:=h.l0.caps.sharp
 omega
 have:p+t≤13:=by have:=Z h.l3;omega
 have:a≤11:=by have:=h.l0.yp;omega
 have:=h.l0.caps.twelve
 have:=h.l0.caps.sharp
 omega
 have:=h.l3.base.tau
 have:=Z h.l3
 omega
 have:v+x≤13:=by have:=T h.l5;omega
 by_cases p≤7
 have:=h.l0.caps.twelve
 omega
 have:p+t≤14:=by have:=Z h.l3;omega
 by_cases p≤9
 have:=h.l0.caps.twelve
 have:=h.l0.caps.sharp
 omega
 have:p+t≤13:=by have:=Z h.l3;omega
 have:a≤11:=by have:=h.l0.yp;omega
 have:p≤10:=by have:=h.l3.base.beta7;omega
 have:=h.l0.caps.twelve
 have:=h.l0.caps.sharp
 omega
 by_cases y+z≤14
 by_cases p≤7
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 have:z≤5:=by have:=Z h.l0;omega
 by_cases y≤9
 by_cases v≤9
 have:=h.l0.caps.sharp
 have:=h.l0.caps.ten
 omega
 have:v+x≤13:=by have:=T h.l5;omega
 have:=Z h.l0
 have:=h.l0.caps.sharp
 omega
 have:y+z≤13:=by have:=T h.l1;omega
 have:=h.l0.caps.eleven
 have:=T h.l5
 omega
 have:p+t≤14:=by have:=T h.l3;omega
 have:a≤11:=by have:=h.l0.yp;omega
 by_cases p≤9
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 by_cases v≤9
 have:a≤9:=by have:=h.l0.caps.sharp;omega
 have:=h.l0.caps.ten
 have:=Z h.l0
 omega
 have:v+x≤13:=by have:=T h.l5;omega
 by_cases a≤9
 have:=Z h.l0
 have:=h.l0.caps.ten
 omega
 have:x≤1:=by have:=h.l0.caps.sharp;omega
 have:=h.l0.caps.eleven
 have:=Z h.l0
 omega
 have:p+t≤13:=by have:=T h.l3;omega
 by_cases v≤9
 have:=h.l0.caps.sharp
 omega
 have:v+x≤13:=by have:=T h.l5;omega
 have:=h.l0.caps.twelve
 have:=h.l0.caps.sharp
 omega
 have:q≤4:=by have:=h.l1.base.tau;omega
 have:=Z h.l1
 have:=Z h.l0
 omega
 have:p≤4:=by have:=h.l5.base.tau;omega
 have:q≤4:=by have:=Z h.l5;omega
 have:=h.l0.caps.twelve
 have:=Z h.l0
 omega
 have:z≤3:=by have:=Z h.l0;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 by_cases p≤9
 by_cases v≤7
 have:p≤7:=by have:=h.l3.base.tau;omega
 have:=h.l0.caps.eleven
 have:=Z h.l4
 omega
 have:v+x≤14:=by have:=h.l5.base.tau;omega
 by_cases p≤7
 by_cases y≤9
 have:=h.l0.caps.eleven
 omega
 have:y+z≤13:=by have:=Z h.l1;omega
 have:x≤1:=by have:=h.l0.caps.ten;omega
 by_cases a≤9
 have:=h.l4.caps.ten
 omega
 have:=h.l0.caps.eleven
 have:=h.l4.caps.ten
 omega
 have:=h.l3.base.tau
 omega
 have:=X h.l3
 omega
 have:z+p≤14:=by have:=T h.l2;omega
 have:t≤3:=by have:=Z h.l0;omega
 have:y≤9:=by have:=h.l1.caps.sharp;omega
 have:=h.l0.caps.twelve
 have:=h.l0.caps.eleven
 omega
 have:z≤2:=by have:=Z h.l0;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 have:p≤7:=by have:=X h.l3;omega
 have:v≤8:=by have:=h.l4.caps.eleven;omega
 have:=h.l0.caps.ten
 have:=h.l4.caps.twelve
 omega
 have:y≤5:=by have:=T h.l3;omega
 have:a≤11:=by have:=h.l0.yp;omega
 have:z≤7:=by have:=T h.l2;omega
 have:t≤4:=by have:=Z h.l0;omega
 have:y≤4:=by have:=T h.l3;omega
 have:=Z h.l3
 have:=Z h.l3
 omega
 have:t≤0:=by have:=h.l0.base.tau;omega
 have:v≤10:=by have:=h.l5.caps.twelve;omega
 by_cases p≤11
 by_cases z≤9
 by_cases z≤7
 have:a≤11:=by have:=h.l0.yp;omega
 have:y≤9:=by have:=Z h.l1;omega
 by_cases y≤7
 have:=h.l3.base.beta7
 omega
 have:=Z h.l1
 have:=h.l3.base.beta7
 omega
 have:z+p≤14:=by have:=h.l2.base.tau;omega
 have:=h.l1.caps.twelve
 have:=h.l1.base.tau
 omega
 have:=T h.l2
 have:=h.l1.base.tau
 omega
 have:y≤5:=by have:=T h.l3;omega
 have:a≤11:=by have:=h.l0.yp;omega
 have:=h.l2.caps.ten
 have:=h.l3.base.beta7
 omega
 have:q≤5:=by have:=T h.l1;omega
 have:t+q≤14:=by have:=h.l1.xp;omega
 by_cases p≤9
 by_cases p≤7
 by_cases t≤0
 have:=h.l1.caps.twelve
 omega
 have:x≤4:=by have:=h.l0.base.tau;omega
 have:a≤10:=by have:=h.l0.caps.twelve;omega
 by_cases a≤9
 by_cases v≤0
 have:=h.l2.base.tau
 omega
 have:z≤4:=by have:=h.l1.caps.twelve;omega
 have:=Z h.l1
 have:=Z h.l1
 omega
 have:x≤0:=by have:=h.l0.caps.eleven;omega
 have:=Z h.l0
 have:=h.l1.caps.twelve
 omega
 have:p+t≤14:=by have:=X h.l3;omega
 have:v≤3:=by have:=Z h.l1;omega
 have:a≤11:=by have:=h.l0.yp;omega
 have:=h.l2.base.tau
 have:=h.l0.caps.eleven
 omega
 have:p+t≤13:=by have:=X h.l3;omega
 have:v≤2:=by have:=Z h.l1;omega
 have:=h.l0.yp
 have:=h.l2.base.tau
 omega
 have:p≤4:=by have:=T h.l5;omega
 have:a+p≤14:=by have:=h.l5.xp;omega
 have:x≤4:=by have:=h.l5.caps.twelve;omega
 have:t≤5:=by have:=Z h.l0;omega
 have:t≤4:=by have:=Z h.l0;omega
 have:q≤4:=by have:=Z h.l5;omega
 have:=h.l0.caps.twelve
 have:=Z h.l1
 omega
 have:z≤1:=by have:=Z h.l0;omega
 have:x≤3:=by have:=Z h.l4;omega
 have:=h.l4.caps.twelve
 have:=h.l3.base.tau
 omega
 have:z≤0:=by have:=pr h.l0.base.tz;omega
 have:=pr h.l0.base.xv
 have:=h.l0.p14
 omega
 have:v≤0:=by have:=pl h.l1.base.tx;omega
 have:q≤0:=by have:=pr h.l1.base.tx;omega
 have:=pr h.l1.base.tz
 have:=pr h.l1.base.xv
 omega
set_option maxHeartbeats 1500000 in
private lemma b0 {p t v x q:ℕ} (hs:6≤ support 0 0 0 p t v x q)(h:C 0 0 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
set_option maxHeartbeats 1500000 in
private lemma b1 {a p t v x q:ℕ} (hs:6≤ support (a+1) 0 0 p t v x q)(h:C (a+1) 0 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m0 h.r.r.r
set_option maxHeartbeats 1500000 in
private lemma b2 {y p t v x q:ℕ} (hs:6≤ support 0 (y+1) 0 p t v x q)(h:C 0 (y+1) 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m1 h.r.r.r
set_option maxHeartbeats 1500000 in
private lemma b3 {a y p t v x q:ℕ} (hs:6≤ support (a+1) (y+1) 0 p t v x q)(h:C (a+1) (y+1) 0 p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m0 h.r.r.r.r
 exact m1 h.r.r.r.r.r
 exact m2 h.r.r.r.r.r.r
 exact m3 h.r.r.r
 exact m2 h.r.r.r
 exact m4 h.r.r.r
set_option maxHeartbeats 1500000 in
private lemma b4 {z p t v x q:ℕ} (hs:6≤ support 0 0 (z+1) p t v x q)(h:C 0 0 (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m0 h.r.r
set_option maxHeartbeats 1500000 in
private lemma b5 {a z p t v x q:ℕ} (hs:6≤ support (a+1) 0 (z+1) p t v x q)(h:C (a+1) 0 (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m1 h.r.r.r.r
 exact m2 h.r.r.r.r.r
 exact m3 h.r.r
 exact m2 h.r.r
 exact m1 h.r.r
 exact m4 h.r.r
set_option maxHeartbeats 1500000 in
private lemma b6 {y z p t v x q:ℕ} (hs:6≤ support 0 (y+1) (z+1) p t v x q)(h:C 0 (y+1) (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m2 h.r.r.r.r
 exact m3 h.r
 exact m2 h.r
 exact m1 h.r
 exact m0 h.r
 exact m4 h.r
set_option maxHeartbeats 1500000 in
private lemma b7 {a y z p t v x q:ℕ} (hs:6≤ support (a+1) (y+1) (z+1) p t v x q)(h:C (a+1) (y+1) (z+1) p t v x q):False:=by
 cases p <;> cases t <;> cases v <;> cases x <;> cases q
 all_goals simp [support] at hs
 exact m0 h.r.r.r.r.r
 exact m1 h.r.r.r.r.r.r
 exact m2 h.r.r.r.r.r.r.r
 exact m3 h
 exact m4 h.r.r.r.r
 exact m0 h.r.r.r.r.r.r
 exact m1 h.r.r.r.r.r.r.r
 exact m2 h
 exact m4 h.r.r.r.r.r
 exact m0 h.r.r.r.r.r.r.r
 exact m1 h
 exact m4 h.r.r.r.r.r.r
 exact m0 h
 exact m4 h.r.r.r.r.r.r.r
 exact m4 h
 exact rotateFull m5 h
end DenseAux
open DenseAux
theorem denseCount : DenseCount := by
 intro a y z p t v x q ht hs h0 h1 h2 h3 h4 h5 h6 h7
 have h:C a y z p t v x q:=⟨ht,h0,h1,h2,h3,h4,h5,h6,h7⟩
 clear ht h0 h1 h2 h3 h4 h5 h6 h7
 cases a <;> cases y <;> cases z
 exact b0 hs h
 exact b4 hs h
 exact b2 hs h
 exact b6 hs h
 exact b1 hs h
 exact b5 hs h
 exact b3 hs h
 exact b7 hs h
end Private963

-- ProjectPairs
-- These row reductions use W33.form_insert, form_mod, form_top and form_top1
-- from @jleguina (PR 67185). See Core963 for the credits to @dasante78.
-- The residue cancellation and insertion arguments follow RowLemmas.
open Finset W33
namespace Private963

lemma row_tp {W D : Finset ℤ} {u t p : ℤ} (hw : Test65 W) (hu : u%4=1)
    (hD : D ⊆ fiber W u) (hc : D.card = 6) (ha : Aff D)
    (ht : t ∈ fiber W (17*u)) (hp : p ∈ fiber W (5*u)) :
    Form D 5 p := by
  obtain ⟨j,b,hj,hj',hb,hb',he,hf⟩ := rowSix hw hu hD hc ha t ht p hp
    (by intro j l r; omega) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ : j = 5 ∧ b = 0 := by interval_cases b <;> omega
  simpa using hf

private lemma noSixTP {W : Finset ℤ} {u t : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : t ∈ fiber W (17*u)) (hp : 7 ≤ (fiber W (5*u)).card) : Free 6 (fiber W u) := by
  intro D hD hc ha
  have hsub : fiber W (5*u) ⊆ D.image (D.sum id - ·) := by
    intro p hp'
    obtain ⟨g,hg,h⟩ := form_top1 (G := D) (v := p)
      (by rw [hc]; exact row_tp hw hu hD hc ha ht hp')
    exact mem_image.mpr ⟨g,hg,h.symm⟩
  have := (card_le_card hsub).trans card_image_le
  omega

private lemma xpRow {W G : Finset ℤ} {u t x p : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : t ∈ fiber W (17*u)) (hx : x ∈ fiber W (25*u)) (hp : p ∈ fiber W (5*u))
    (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G) :
    Form G 2 (-x-p) ∨ Form G 3 (-t+x-p) ∨ G.sum id = t+x-p ∨ G.sum id = p := by
  have away : Away2 17 25 := by
    intro j b hj hj' hb hb'
    interval_cases b <;> omega
  obtain ⟨j,b,c,hj,hj',hb,hb',hc₁,hc₂,he,hf⟩ := rowFive hw hu hG hc ha t ht x hx p hp
    (by intro j l r; omega) away (by decide) (by decide) (by decide)
  have cases : (j = -2 ∧ b = 0 ∧ c = -1) ∨ (j = -3 ∧ b = -1 ∧ c = 1) ∨
      (j = -5 ∧ b = 1 ∧ c = 1) ∨ (j = 5 ∧ b = 0 ∧ c = 0) := by
    interval_cases b <;> interval_cases c <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · left
    convert form_neg hf using 1 <;> ring
  · right; left
    convert form_neg hf using 1 <;> ring
  · right; right; left
    symm
    apply form_top
    rw [hc]
    convert form_neg hf using 1 <;> ring
  · right; right; right
    symm
    exact form_top (by rw [hc]; simpa using hf)

-- For these four residues the point t cannot occur with either sign.
private lemma strip17 {G : Finset ℤ} {u t v j r : ℤ} (hu : u%4=1)
    (hG : ∀ g ∈ G, g ≡ u [ZMOD 32]) (hc : G.card = 5)
    (ht : t ≡ 17*u [ZMOD 32]) (hn : t ∉ G)
    (hr : r = 5 ∨ r = -3 ∨ r = -8 ∨ r = 2) (hv : v ≡ r*u [ZMOD 32])
    (hf : Form (insert t G) j v) : Form G r v := by
  rcases (form_insert hn).mp hf with h | h | h
  · have hm := (cancel32 hu ((form_mod hG h).symm.trans hv)).eq
    have := abs_le.mp (form_card_le h)
    rwa [show r = j by omega]
  · have hvt := hv.sub ht
    rw [← sub_mul] at hvt
    have hm := (cancel32 hu ((form_mod hG h).symm.trans hvt)).eq
    have := abs_le.mp (form_card_le h)
    omega
  · have hvt := hv.add ht
    rw [← add_mul] at hvt
    have hm := (cancel32 hu ((form_mod hG h).symm.trans hvt)).eq
    have := abs_le.mp (form_card_le h)
    omega

-- The residue 5 already occurs among the five possible weights. If p is
-- the total, keep that exception. Otherwise inserting t and p is safe.
private lemma ypRow {W G : Finset ℤ} {u t y p : ℤ} (hw : Test65 W) (hu : u%4=1)
    (ht : t ∈ fiber W (17*u)) (hy : y ∈ fiber W (-3*u)) (hp : p ∈ fiber W (5*u))
    (hG : G ⊆ fiber W u) (hc : G.card = 5) (ha : Aff G) :
    Form G 2 (y+p) ∨ Form G 3 (-y) ∨ G.sum id = p := by
  by_cases hex : G.sum id = p
  · exact Or.inr (Or.inr hex)
  have gmod : ∀ g ∈ G, g ≡ u [ZMOD 32] := fun _ hg => (mem_filter.mp (hG hg)).2
  have tmod : t ≡ 17*u [ZMOD 32] := (mem_filter.mp ht).2
  have pmod : p ≡ 5*u [ZMOD 32] := (mem_filter.mp hp).2
  have ymod : y ≡ -3*u [ZMOD 32] := (mem_filter.mp hy).2
  have htG : t ∉ G := fun h => by have := (gmod t h).eq; have := tmod.eq; omega
  have hpG : p ∉ insert t G := by
    intro h
    have := pmod.eq
    rcases mem_insert.mp h with eq | hg
    · have := tmod.eq; omega
    · have := (gmod p hg).eq; omega
  have hyG : y ∉ insert p (insert t G) := by
    intro h
    have := ymod.eq
    simp only [mem_insert] at h
    rcases h with eq | eq | hg
    · have := pmod.eq; omega
    · have := tmod.eq; omega
    · have := (gmod y hg).eq; omega
  have dissG := diss16 hu (fun g hg => (gmod g hg).of_dvd (by decide)) (by omega) ha
  have dissT : AddDissociated ((insert t G : Finset ℤ) : Set ℤ) := by
    by_contra h
    obtain ⟨j,hj⟩ := exists_form_of_dependent_insert dissG h
    have := (cancel32 hu ((form_mod gmod hj).symm.trans tmod)).eq
    have := abs_le.mp (form_card_le hj)
    omega
  have dissP : AddDissociated ((insert p (insert t G) : Finset ℤ) : Set ℤ) := by
    by_contra h
    obtain ⟨j,hj⟩ := exists_form_of_dependent_insert dissT h
    have hf := strip17 hu gmod hc tmod htG (by omega) pmod hj
    exact hex (form_top (G := G) (v := p) (by rw [hc]; exact hf)).symm
  have dep := hw.failure (insert y (insert p (insert t G)))
    (insert_subset (mem_filter.mp hy).1 (insert_subset (mem_filter.mp hp).1
      (insert_subset (mem_filter.mp ht).1 (hG.trans (filter_subset _ _)))))
    (by rw [card_insert_of_notMem hyG,card_insert_of_notMem hpG,card_insert_of_notMem htG,hc])
  obtain ⟨j,hj⟩ := exists_form_of_dependent_insert dissP dep
  rcases (form_insert hpG).mp hj with h | h | h
  · exact Or.inr (Or.inl (form_neg (strip17 hu gmod hc tmod htG (by omega) ymod h)))
  · have hm := ymod.sub pmod
    rw [← sub_mul] at hm
    have hf := strip17 hu gmod hc tmod htG (by omega) hm h
    have := abs_le.mp (form_card_le hf)
    omega
  · have hm := ymod.add pmod
    rw [← add_mul] at hm
    exact Or.inl (strip17 hu gmod hc tmod htG (by omega) hm h)

-- One progression gives a common list of at most fifteen first targets.
private lemma projList {A : Finset ℤ} (h13 : 13 ≤ A.card) (hf : Free 6 A) :
    ∃ M : Finset ℤ, M.card ≤ 15 ∧ ∀ w b c e : ℤ, (∀ G ⊆ A, G.card = 5 → Aff G →
      Form G 2 w ∨ Form G 3 b ∨ G.sum id = c ∨ G.sum id = e) → w ∈ M := by
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq h13
  obtain ⟨m,d,hd,hA⟩ := class13 R hc (hf.mono hr)
  refine ⟨(Icc (-7 : ℤ) 7).image (fun i => 2*(m+6*d)+d*i), ?_, ?_⟩
  · exact card_image_le.trans (by decide +kernel)
  · exact projection A m d hd (fun i hi hi' => hr (hA i hi hi'))

theorem projPairs {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a y _ p t _ x _ =>
      (13 ≤ a → 1 ≤ t → 7 ≤ p → 1 ≤ y → y+p ≤ 16) ∧
      (13 ≤ a → 1 ≤ t → 1 ≤ p → 1 ≤ x → x+p ≤ 16)) := by
  unfold Around count32
  constructor
  · intro ha ht hp hy
    obtain ⟨t,ht'⟩ := card_pos.mp ht
    obtain ⟨M,hM,hm⟩ := projList ha (noSixTP hw hu ht' hp)
    have := trans_plain (T := fiber W (-3*u)) (D := fiber W (5*u)) (P := M) (by
      intro y hy' p hp'
      apply hm (y+p) (-y) p p
      intro G hG hc hA
      simpa only [or_self] using ypRow hw hu ht' hy' hp' hG hc hA)
    omega
  · intro ha ht hp hx
    obtain ⟨t,ht'⟩ := card_pos.mp ht
    obtain ⟨x,hx'⟩ := card_pos.mp hx
    have free : Free 6 (fiber W u) := fun D hD hc hA => row_tx hw hu hD hc hA ht' hx'
    obtain ⟨M,hM,hm⟩ := projList ha free
    have bound := trans_plain (T := fiber W (25*u)) (D := fiber W (5*u)) (P := M.image Neg.neg) (by
      intro x' hx'' p hp'
      have mem := hm (-x'-p) (-t+x'-p) (t+x'-p) p
        (fun G hG hc hA => xpRow hw hu ht' hx'' hp' hG hc hA)
      exact mem_image.mpr ⟨-x'-p,mem,by omega⟩)
    rw [card_image_of_injective _ neg_injective] at bound
    omega

end Private963

-- POmit
-- The varying-total argument is adapted from Private963.strongProducts
-- in LocalSix. Use the Free 7 consequence of T being nonempty to obtain
-- two points in the smaller child. See Core963 for the W33 credits.
open Finset W33
namespace Private963

private lemma pVary {X : Finset ℤ} (hc : 15 ≤ X.card) (hf : Free 7 X) {v : ℤ}
    (fixed : ∀ G ⊆ X, G.card = 6 → Aff G → v = G.sum id) : False := by
  obtain ⟨A,B,q,r,hq,hA,hB,hdAB,he,_,hne,hle,ea,ob⟩ := two_adic_split (by omega : 2 ≤ X.card)
  have hcard : A.card + B.card = X.card := by rw [← card_union_of_disjoint hdAB, he]
  have cap := card_le_13_of_free6 (child_free hq hA hB ea ob hne hf)
  obtain ⟨F,hF,hFc,hFa⟩ := exists_aff_five (by omega : 8 ≤ A.card)
  have key : ∀ b ∈ B, v = b+F.sum id := by
    intro b hb
    obtain ⟨hn,hh⟩ := aff_insert_of_split hq (fun x hx => ea x (hF hx)) (ob b hb) hFa
    have := fixed (insert b F) (insert_subset (hB hb) (hF.trans hA))
      (by rw [card_insert_of_notMem hn,hFc]) hh
    rwa [sum_insert hn] at this
  obtain ⟨b,hb,c,hc',hn⟩ := one_lt_card.mp (show 1 < B.card by omega)
  exact hn (add_right_cancel ((key b hb).symm.trans (key c hc')))

-- If all six omissions occur, summing counts each element five times.
private lemma omitTotal {D P : Finset ℤ} (hc : D.card = 6) (hp : 6 ≤ P.card)
    (h : ∀ p ∈ P, Form D 5 p) : P.sum id = 5 * D.sum id := by
  have sub : P ⊆ D.image (aff (D.sum id) (-1)) := by
    intro p hp'
    obtain ⟨g,hg,he⟩ := form_top1 (G := D) (v := p) (by rw [hc]; exact h p hp')
    exact mem_image.mpr ⟨g,hg,by simpa [aff,sub_eq_add_neg] using he.symm⟩
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (hc.le.trans hp))
  rw [eq, sum_image_aff (by decide), hc]
  push_cast
  ring

theorem pBounds {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a _ _ p t _ _ _ =>
      (14 ≤ a → 1 ≤ t → p ≤ 6) ∧ (15 ≤ a → 1 ≤ t → p ≤ 5)) := by
  unfold Around count32
  constructor
  · intro ha ht
    obtain ⟨t,ht'⟩ := card_pos.mp ht
    obtain ⟨D,hD,hc,hA⟩ := exists_aff_six ha
    obtain ⟨M,hM,hm⟩ := atMostSix hc
    have sub : fiber W (5*u) ⊆ M := fun p hp => hm p (row_tp hw hu hD hc hA ht' hp)
    exact (card_le_card sub).trans hM
  · intro ha ht
    by_contra h
    have free := banFour rowSeven hw hu (Or.inr (Or.inl ht))
    obtain ⟨t,ht'⟩ := card_pos.mp ht
    have key : ∀ G ⊆ fiber W u, G.card = 6 → Aff G →
        (fiber W (5*u)).sum id = 5 * G.sum id :=
      fun G hG hc hA => omitTotal hc (by omega) (fun p hp => row_tp hw hu hG hc hA ht' hp)
    obtain ⟨D,hD,hc,hA⟩ := exists_aff_six (show 14 ≤ (fiber W u).card by omega)
    refine pVary ha free (v := D.sum id) ?_
    intro G hG hGc hGa
    exact mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      ((key D hD hc hA).symm.trans (key G hG hGc hGa))

end Private963

-- PairTranslations
open Finset W33
namespace Private963

-- Distinct translates of a fixed pair must overlap in an affine set.
theorem affPairTranslations {H T : Finset ℤ} {x z : ℤ} (ha : Aff H) (hne : x ≠ z)
    (h : ∀ t ∈ T, x+t ∈ H ∧ z+t ∈ H) : T.card ≤ 2 := by
  have overlap : ∀ a ∈ T, ∀ b ∈ T, a < b → x+a = z+b ∨ x+b = z+a := by
    intro a h₁ b h₂ hab
    by_contra! bad
    have ha₁ := (h a h₁).1
    have ha₂ := (h a h₁).2
    have hb₁ := (h b h₂).1
    have hb₂ := (h b h₂).2
    have d : Disjoint ({x+a,z+b} : Finset ℤ) {x+b,z+a} := by
      simp only [disjoint_left, mem_insert, mem_singleton]
      intro w hw hw'
      omega
    have eq := ha _ (insert_subset ha₁ (singleton_subset_iff.mpr hb₂))
      _ (insert_subset hb₁ (singleton_subset_iff.mpr ha₂)) d
      (by rw [card_pair bad.1, card_pair bad.2])
      (by rw [sum_pair bad.1, sum_pair bad.2, id_eq, id_eq, id_eq, id_eq]; omega)
    exact disjoint_left.mp d (mem_insert_self (x+a) _) (eq ▸ mem_insert_self (x+a) _)
  by_contra hbig
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (by omega : 3 ≤ T.card)
  obtain ⟨a,b,c,hab,hbc,rfl⟩ := finset_card_three_sorted hc
  have h₁ : a ∈ T := hU (by simp)
  have h₂ : b ∈ T := hU (by simp)
  have h₃ : c ∈ T := hU (by simp)
  have := overlap a h₁ b h₂ hab
  have := overlap a h₁ c h₃ (hab.trans hbc)
  omega

theorem affTripleTranslations {H T X : Finset ℤ} (ha : Aff H) (hx : 3 ≤ X.card)
    (h : ∀ t ∈ T, ∀ x ∈ X, x+t ∈ H) : T.card ≤ 1 := by
  by_contra hn
  obtain ⟨t,ht,u,hu,ne⟩ := one_lt_card.mp (by omega : 1 < T.card)
  have lim := affPairTranslations (T := X) ha ne (by
    intro x hx'
    rw [add_comm t x, add_comm u x]
    exact ⟨h t ht x hx', h u hu x hx'⟩)
  omega

end Private963

-- Twelve963
open Finset W33
namespace Private963

-- W33.K1x, K1, K1p and the form lemmas are from @jleguina's PR 67185.
-- W33 credits @dasante78 for the binary split, extension and two-four-set argument.

-- Keep all sets in the original coordinates. If no extension of H works,
-- a fixed x can use the nonconstant form on at most four opposite points.
theorem parityTests {A C B X H : Finset ℤ} {q r y : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (hB : B ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q])
    (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q]) (hb : 5 ≤ B.card)
    (h : ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x))
    (hH : H ⊆ C) (hc : H.card = 4) (ha : Aff H) :
    (∃ b ∈ B, Form (insert b H) (-3) y) ∨ (∀ x ∈ X, H.sum id = y-x) := by
  by_cases hg : ∃ b ∈ B, Form (insert b H) (-3) y
  · exact Or.inl hg
  right
  intro x hx
  by_contra hn
  have h4 : B.card ≤ 4 := by
    refine card_le_four_of_form3_inj hc (f := fun b => y-x-b) (by intro b c he; change y-x-b = y-x-c at he; omega) ?_
    intro b hbb
    obtain ⟨hnB, hd⟩ := aff_insert_of_split hq (fun z hz => ec z (hH hz)) (ob b hbb) ha
    have bad := (h (insert b H) (insert_subset (hB hbb) (hH.trans hC))
      (by rw [card_insert_of_notMem hnB, hc]) hd).resolve_left (fun he => hg ⟨b,hbb,he⟩)
    rcases (form_insert hnB).mp (bad x hx) with f | f | f
    · exact absurd (form_top (G := H) (v := y-x) (by rw [hc]; exact f)).symm hn
    · exact f
    · have := form_card_le f
      rw [hc] at this
      norm_num at this
  omega

-- A matching target cannot use the point from the other class.
theorem parityMatch {H : Finset ℤ} {q r b y : ℤ} (hq : 0 < q)
    (hm : ∀ c ∈ H, c ≡ r [ZMOD 2*q]) (hb : b ≡ r+q [ZMOD 2*q])
    (hy : y ≡ -3*r [ZMOD 2*q]) (hf : Form (insert b H) (-3) y) :
    Form H 3 (-y) := by
  have diff : ¬ b ≡ r [ZMOD 2*q] := by
    intro e
    have d := (e.symm.trans hb).dvd
    rw [add_sub_cancel_left] at d
    have := Int.le_of_dvd hq d
    omega
  have hn : b ∉ H := fun h => diff (hm b h)
  rcases (form_insert hn).mp hf with f | f | f
  · simpa using form_neg f
  · have eq := hy.sub (form_mod hm f)
    rw [show y-(y-b) = b by ring, show -3*r-(-3-1)*r = r by ring] at eq
    exact absurd eq diff
  · have eq := (form_mod hm f).sub hy
    rw [show y+b-y = b by ring, show (-3+1)*r- -3*r = r by ring] at eq
    exact absurd eq diff

theorem parityCap {A C B Y X : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (hB : B ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q])
    (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q]) (ey : ∀ y ∈ Y, y ≡ -3*r [ZMOD 2*q])
    (hf : Free 5 C) (hc : 5 ≤ C.card) (hb : 5 ≤ B.card) (hx : X.Nonempty)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    Y.card ≤ 5 ∧ (6 ≤ C.card → Y.card ≤ 2) ∧ (C.card = 7 → Y.card = 0) ∧
    (2 ≤ X.card → Y.card ≤ 3 ∧ (6 ≤ C.card → Y.card = 0)) := by
  have key : ∀ y ∈ Y, ∀ H ⊆ C, H.card = 4 → Aff H →
      Form H 3 (-y) ∨ ∀ x ∈ X, H.sum id = y-x := by
    intro y hy H hH h4 ha
    rcases parityTests hq hC hB ec ob hb (h y hy) hH h4 ha with ⟨b,hb',good⟩ | bad
    · exact Or.inl (parityMatch hq (fun c h => ec c (hH h)) (ob b hb') (ey y hy) good)
    · exact Or.inr bad
  obtain ⟨x,hx'⟩ := hx
  have five : Y.card ≤ 5 := by
    obtain ⟨H,hH,h4,ha⟩ := exists_aff_four hc
    let S := insert (H.sum id + x) (H.image (fun g => g - H.sum id))
    have sub : Y ⊆ S := by
      intro y hy
      rcases key y hy H hH h4 ha with good | bad
      · obtain ⟨g,hg,he⟩ := form_top1 (G := H) (v := -y) (by rw [h4]; exact good)
        exact mem_insert_of_mem (mem_image.mpr ⟨g,hg,by omega⟩)
      · have := bad x hx'
        exact mem_insert.mpr (Or.inl (by omega))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans h4.le) 1))
  have six : 6 ≤ C.card → Y.card ≤ 2 ∧ (C.card = 7 → Y.card = 0) := by
    intro h6
    have k := K1x hf h6 (Q := Y.image Neg.neg) (by
      intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact ⟨y-x, fun H hH h4 ha => (key y hy H hH h4 ha).imp_right (fun bad => bad x hx')⟩)
    rwa [card_image_of_injective _ neg_injective] at k
  refine ⟨five, fun h6 => (six h6).1, fun h7 => (six (by omega)).2 h7, ?_⟩
  intro h2
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp h2
  have good : ∀ y ∈ Y, ∀ H ⊆ C, H.card = 4 → Aff H → Form H 3 (-y) := by
    intro y hy H hH h4 ha
    refine (key y hy H hH h4 ha).resolve_right ?_
    intro bad
    have := bad z hz
    have := bad w hw
    omega
  have zero : 6 ≤ C.card → Y.card = 0 := by
    intro h6
    by_contra hn
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact K1 hf h6 (good y hy)
  refine ⟨?_, zero⟩
  by_cases h6 : 6 ≤ C.card
  · rw [zero h6]; decide
  have k := K1p hf (by omega) (V := Y.image Neg.neg) (by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact good y hy)
  rwa [card_image_of_injective _ neg_injective] at k

-- Two different totals ensure that at least one extension is good.
theorem parityEither {C B : Finset ℤ} {q r y e : ℤ}
    (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q]) (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q])
    (hc : 5 ≤ C.card)
    (tests : ∀ H ⊆ C, H.card = 4 → Aff H →
      (∃ b ∈ B, Form (insert b H) (-3) y) ∨ H.sum id = e) :
    y ≡ -3*r [ZMOD 2*q] ∨ y ≡ -3*(r+q) [ZMOD 2*q] := by
  obtain ⟨H,hH,J,hJ,h4,j4,ha,ja,ne⟩ := exists_two_aff_four hc
  have good : ∃ G ⊆ C ∪ B, Form G (-3) y := by
    rcases tests H hH h4 ha with ⟨b,hb,hb'⟩ | bad
    · exact ⟨insert b H, insert_subset (mem_union_right _ hb) (hH.trans subset_union_left), hb'⟩
    rcases tests J hJ j4 ja with ⟨b,hb,hb'⟩ | bad'
    · exact ⟨insert b J, insert_subset (mem_union_right _ hb) (hJ.trans subset_union_left), hb'⟩
    exact absurd (bad.trans bad'.symm) ne
  obtain ⟨G,hG,hf⟩ := good
  have gm : ∀ g ∈ G, g ≡ r [ZMOD q] := by
    intro g hg
    rcases mem_union.mp (hG hg) with h | h
    · exact (ec g h).of_dvd (dvd_mul_left _ _)
    · exact ((ob g h).of_dvd (dvd_mul_left _ _)).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  rcases mod_two_split (form_mod gm hf) with e | e
  · exact Or.inl e
  · exact Or.inr (e.trans (Int.modEq_iff_dvd.mpr ⟨-2, by ring⟩))

theorem bothCaps {A C B Y X : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (hB : B ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q])
    (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q]) (fc : Free 5 C) (fb : Free 5 B)
    (hc : 5 ≤ C.card) (hb : 5 ≤ B.card) (hx : X.Nonempty)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    Y.card ≤ 10 ∧ (12 ≤ C.card+B.card → Y.card ≤ 5) ∧ (2 ≤ X.card → Y.card ≤ 6) := by
  classical
  let U := Y.filter (fun y => y ≡ -3*r [ZMOD 2*q])
  let V := Y.filter (fun y => ¬ y ≡ -3*r [ZMOD 2*q])
  have uv : U.card + V.card = Y.card := card_filter_add_card_filter_not _
  have ev : ∀ y ∈ V, y ≡ -3*(r+q) [ZMOD 2*q] := by
    intro y hy
    obtain ⟨hy',ny⟩ := mem_filter.mp hy
    obtain ⟨x,hx'⟩ := hx
    apply Or.resolve_left _ ny
    exact parityEither (e := y-x) ec ob hc (fun H hH h4 ha =>
      (parityTests hq hC hB ec ob hb (h y hy') hH h4 ha).imp_right (fun bad => bad x hx'))
  have rev : ∀ c ∈ C, c ≡ r+q+q [ZMOD 2*q] :=
    fun c hc => (ec c hc).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  have cu := parityCap (Y := U) hq hC hB ec ob (fun _ hu => (mem_filter.mp hu).2) fc hc hb hx
    (fun y hu => h y (mem_filter.mp hu).1)
  have cv := parityCap hq hB hC ob rev ev fb hb hc hx (fun y hv => h y (mem_filter.mp hv).1)
  have := card_le_seven_of_free5 fc
  have := card_le_seven_of_free5 fb
  omega

theorem twelveCap {A Y X : Finset ℤ} (hf : Free 6 A) (ha : 12 ≤ A.card) (hx : X.Nonempty)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    Y.card ≤ 5 := by
  obtain ⟨C,B,q,r,hq,hC,hB,hd,hu,cn,bn,_,ec,ob⟩ := two_adic_split (by omega : 2 ≤ A.card)
  have sum : C.card + B.card = A.card := by rw [← card_union_of_disjoint hd, hu]
  have fc : Free 5 C := child_free (k := 5) hq hC hB ec ob bn hf
  have fb : Free 5 B := child_free' (k := 5) hq hC hB ec ob cn hf
  have := card_le_seven_of_free5 fc
  have := card_le_seven_of_free5 fb
  exact (bothCaps hq hC hB ec ob fc fb (by omega) (by omega) hx h).2.1 (by omega)

end Private963

-- Unbalanced
open Finset W33
namespace Private963

-- W33.K1 and K1x are from @jleguina's PR 67185.
-- The four-set extension lemma is credited to @dasante78 in Core963.

-- If every extension of H is bad, at most one x can translate into H.
-- All the other x values must translate to the singleton b, forcing x=y-S(H).
theorem allBadParity {H B X : Finset ℤ} {q r y : ℤ} (hq : 0 < q)
    (hm : ∀ c ∈ H, c ≡ r [ZMOD 2*q]) (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q])
    (hc : H.card = 4) (ha : Aff H) (hb : 3 ≤ B.card) (hx : 2 ≤ X.card)
    (bad : ∀ b ∈ B, ∀ x ∈ X, Form (insert b H) 4 (y-x)) :
    X.card ≤ 2 ∧ (∃ x ∈ X, y-x ≡ 4*r [ZMOD 2*q]) ∧
      ∀ x ∈ X, y-x ≡ 4*r [ZMOD 2*q] → H.sum id = y-x := by
  have offset : ∀ x ∈ X, H.sum id ≠ y-x → ∀ b ∈ B,
      x + (H.sum id + b - y) ∈ H := by
    intro x hX hn b hB
    have nb := (aff_insert_of_split hq hm (ob b hB) ha).1
    obtain ⟨g,hg,he⟩ := form_top1 (G := insert b H) (v := y-x)
      (by rw [card_insert_of_notMem nb, hc]; exact bad b hB x hX)
    rw [sum_insert nb, id_eq] at he
    change y-x = b + H.sum id - g at he
    rcases mem_insert.mp hg with e | h
    · exact absurd (by omega) hn
    · rwa [show x + (H.sum id + b - y) = g by omega]
  have one : (X.erase (y-H.sum id)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx' z hz'
    by_contra nx
    obtain ⟨nx',mx⟩ := mem_erase.mp hx'
    obtain ⟨nz',mz⟩ := mem_erase.mp hz'
    have inj : Function.Injective (fun b => H.sum id + b - y) := by
      intro a b e
      change H.sum id + a - y = H.sum id + b - y at e
      omega
    have cap := affPairTranslations (T := B.image (fun b => H.sum id + b - y)) ha nx (by
      intro t ht
      obtain ⟨b,mb,rfl⟩ := mem_image.mp ht
      exact ⟨offset x mx (by omega) b mb, offset z mz (by omega) b mb⟩)
    rw [card_image_of_injective _ inj] at cap
    omega
  have ex : y-H.sum id ∈ X := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at one
    omega
  rw [card_erase_of_mem ex] at one
  have sum : H.sum id ≡ 4*r [ZMOD 2*q] := by
    have e := subset_sum_congr (Subset.refl H) hm
    rw [hc] at e
    exact e
  refine ⟨by omega, ⟨y-H.sum id, ex, by rwa [sub_sub_cancel]⟩, ?_⟩
  intro x mx he
  by_contra ne
  obtain ⟨b,mb⟩ := card_pos.mp (by omega : 0 < B.card)
  have shifted := hm _ (offset x mx ne b mb)
  have eq := (shifted.add he).sub sum
  rw [show x+(H.sum id+b-y)+(y-x)-H.sum id = b by ring,
    show r+4*r-4*r = r by ring] at eq
  have d := (eq.symm.trans (ob b mb)).dvd
  rw [add_sub_cancel_left] at d
  have := Int.le_of_dvd hq d
  omega

theorem unbalanced {A C B Y X : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (hB : B ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q])
    (ob : ∀ b ∈ B, b ≡ r+q [ZMOD 2*q]) (hf : Free 5 C)
    (sz : (C.card = 7 ∧ 4 ≤ B.card ∧ 2 ≤ X.card) ∨
      (6 ≤ C.card ∧ 3 ≤ B.card ∧ 3 ≤ X.card))
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    ∀ y ∈ Y, y ≡ -3*(r+q) [ZMOD 2*q] := by
  intro y hy
  have test : ∀ H ⊆ C, H.card = 4 → Aff H →
      (∃ b ∈ B, Form (insert b H) (-3) y) ∨
      (X.card ≤ 2 ∧ (∃ x ∈ X, y-x ≡ 4*r [ZMOD 2*q]) ∧
        ∀ x ∈ X, y-x ≡ 4*r [ZMOD 2*q] → H.sum id = y-x) := by
    intro H hH hc ha
    by_cases hg : ∃ b ∈ B, Form (insert b H) (-3) y
    · exact Or.inl hg
    have hm : ∀ c ∈ H, c ≡ r [ZMOD 2*q] := fun c h => ec c (hH h)
    right
    refine allBadParity hq hm ob hc ha (by omega) (by omega) ?_
    intro b mb
    obtain ⟨nb,aff⟩ := aff_insert_of_split hq hm (ob b mb) ha
    exact (h y hy _ (insert_subset (hB mb) (hH.trans hC))
      (by rw [card_insert_of_notMem nb, hc]) aff).resolve_left (fun f => hg ⟨b,mb,f⟩)
  have exception : ∃ e : ℤ, ∀ H ⊆ C, H.card = 4 → Aff H →
      (∃ b ∈ B, Form (insert b H) (-3) y) ∨ H.sum id = e := by
    by_cases matching : ∃ x ∈ X, y-x ≡ 4*r [ZMOD 2*q]
    · obtain ⟨x,mx,hx⟩ := matching
      exact ⟨y-x, fun H hH hc ha => (test H hH hc ha).imp_right (fun bad => bad.2.2 x mx hx)⟩
    · exact ⟨0, fun H hH hc ha => Or.inl ((test H hH hc ha).resolve_right
        (fun bad => matching bad.2.1))⟩
  obtain ⟨e, he⟩ := exception
  rcases parityEither ec ob (by omega) he with ey | ey
  · exfalso
    rcases sz with h7 | h6
    · have zero := (K1x hf (by omega) (Q := {-y}) (by
        intro w hw
        rw [mem_singleton.mp hw]
        refine ⟨e, ?_⟩
        intro H hH hc ha
        rcases he H hH hc ha with ⟨b,mb,hb⟩ | bad
        · exact Or.inl (parityMatch hq (fun c h => ec c (hH h)) (ob b mb) ey hb)
        · exact Or.inr bad)).2 h7.1
      simp at zero
    · apply K1 hf h6.1 (v := -y)
      intro H hH hc ha
      rcases test H hH hc ha with ⟨b,mb,hb⟩ | bad
      · exact parityMatch hq (fun c h => ec c (hH h)) (ob b mb) ey hb
      · omega
  · exact ey

end Private963

-- Overlap963
open Finset W33
namespace Private963

-- Exception to a three-term representation on five points. For a fixed
-- eligible five there is at most one shift of three given points, two of a pair.
private lemma exceptional {Y X G : Finset ℤ} (hc : G.card = 5) (ha : Aff G)
    (hx : 2 ≤ X.card)
    (h : ∀ y ∈ Y, Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    ∃ D : Finset ℤ, D.card ≤ (if 3 ≤ X.card then 1 else 2) ∧
      ∀ y ∈ Y, y ∉ D → Form G (-3) y := by
  classical
  let D := Y.filter fun y => ¬ Form G (-3) y
  refine ⟨D, ?_, fun y hy hd => by_contra fun bad => hd (mem_filter.mpr ⟨hy,bad⟩)⟩
  let T := D.image (fun y => G.sum id - y)
  have n : T.card = D.card := card_image_of_injective _ (fun _ _ e => by omega)
  have ht : ∀ t ∈ T, ∀ x ∈ X, x+t ∈ G := by
    intro t mt x mx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mt
    obtain ⟨hY,nb⟩ := mem_filter.mp hy
    have hr := (h y hY).resolve_left nb x mx
    obtain ⟨g,hg,eq⟩ := form_top1 (G := G) (v := y-x) (by rw [hc]; exact hr)
    rw [show x + (G.sum id - y) = g by omega]
    exact hg
  rw [← n]
  split
  · exact affTripleTranslations ha ‹3 ≤ X.card› ht
  · obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp hx
    exact affPairTranslations ha ne (fun t mt => ⟨ht t mt x hx, ht t mt z hz⟩)

-- A target from the opposite class must use the singleton.
private lemma oppositeForm {H : Finset ℤ} {q r b y : ℤ} (hq : 0 < q)
    (hm : ∀ c ∈ H, c ≡ r [ZMOD 2*q]) (hc : H.card = 4)
    (hy : y ≡ -3*(r+q) [ZMOD 2*q]) (hn : b ∉ H)
    (h : Form (insert b H) (-3) y) :
    y = b - H.sum id ∨ Form H 2 (-(y+b)) := by
  rcases (form_insert hn).mp h with f|f|f
  · have d := ((form_mod hm f).symm.trans hy).dvd
    rw [show -3 * (r+q) - -3*r = q - 2*(2*q) by ring] at d
    have dv : 2*q ∣ q := (dvd_sub_left (dvd_mul_left _ 2)).mp d
    have := Int.le_of_dvd hq dv
    omega
  · have eq := form_top (G := H) (v := -(y-b)) (by rw [hc]; simpa using form_neg f)
    exact Or.inl (by omega)
  · exact Or.inr (by simpa using form_neg f)

private lemma oneCover {A C Y X H : Finset ℤ} {q r b : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q]) (mb : b ∈ A)
    (ob : b ≡ r+q [ZMOD 2*q]) (ey : ∀ y ∈ Y, y ≡ -3*(r+q) [ZMOD 2*q])
    (hx : 2 ≤ X.card) (hH : H ⊆ C) (hc : H.card = 4) (ha : Aff H)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G →
      Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    ∃ D : Finset ℤ, D.card ≤ (if 3 ≤ X.card then 2 else 3) ∧
      ∀ y ∈ Y, y ∉ D → Form H 2 (-(y+b)) := by
  have hm : ∀ c ∈ H, c ≡ r [ZMOD 2*q] := fun c mc => ec c (hH mc)
  obtain ⟨hn,ag⟩ := aff_insert_of_split hq hm ob ha
  have cg : (insert b H).card = 5 := by rw [card_insert_of_notMem hn,hc]
  obtain ⟨D,cap,good⟩ := exceptional cg ag hx
    (fun y hy => h y hy _ (insert_subset mb (hH.trans hC)) cg ag)
  refine ⟨insert (b-H.sum id) D, (card_insert_le _ _).trans (by split_ifs at * <;> omega), ?_⟩
  intro y my nd
  simp only [mem_insert,not_or] at nd
  exact (oppositeForm hq hm hc (ey y my) hn (good y my nd.2)).resolve_left nd.1

theorem doubleCover {A C Y X : Finset ℤ} {q r b : ℤ} (hq : 0 < q)
    (hC : C ⊆ A) (ec : ∀ c ∈ C, c ≡ r [ZMOD 2*q]) (mb : b ∈ A)
    (ob : b ≡ r+q [ZMOD 2*q]) (ey : ∀ y ∈ Y, y ≡ -3*(r+q) [ZMOD 2*q])
    (hx : 2 ≤ X.card) (fc : Free 5 C) (hc : 6 ≤ C.card)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G →
      Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    Y.card ≤ (if C.card = 7 then 3 else 5) + 2*(if 3 ≤ X.card then 2 else 3) := by
  obtain ⟨H,hH,J,hJ,ch,ah,cj,aj,S,ns,hit⟩ := twoFours fc hc
  obtain ⟨D,nd,hd⟩ := oneCover hq hC ec mb ob ey hx hH ch ah h
  obtain ⟨E,ne,he⟩ := oneCover hq hC ec mb ob ey hx hJ cj aj h
  let R := S.image (fun s => -s-b)
  have nr : R.card ≤ S.card := card_image_le
  have sub : Y ⊆ R ∪ (D ∪ E) := by
    intro y my
    by_cases hy : y ∈ D ∪ E
    · exact mem_union_right _ hy
    simp only [mem_union,not_or] at hy
    exact mem_union_left _ (mem_image.mpr ⟨_, hit _ (hd y my hy.1) (he y my hy.2), by omega⟩)
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := card_union_le D E
  omega

end Private963

-- Caps963
open Finset W33
namespace Private963

-- At least ten points with a pair of outside choices. The two children
-- either both have at least five points, or the larger has six or seven.
private lemma lowCaps {A Y X : Finset ℤ} (hf : Free 6 A) (ha : 10 ≤ A.card) (hx : 2 ≤ X.card)
    (guard : 11 ≤ A.card ∨ 3 ≤ X.card)
    (h : ∀ y ∈ Y, ∀ G ⊆ A, G.card = 5 → Aff G → Form G (-3) y ∨ ∀ x ∈ X, Form G 4 (y-x)) :
    Y.card ≤ 9 ∧ (11 ≤ A.card → 3 ≤ X.card → Y.card ≤ 7) := by
  obtain ⟨C,B,q,r,hq,hC,hB,hd,hu,cn,bn,_,ec,ob⟩ := two_adic_split (by omega : 2 ≤ A.card)
  have sum : C.card+B.card = A.card := by rw [← card_union_of_disjoint hd,hu]
  have fc : Free 5 C := child_free (k := 5) hq hC hB ec ob bn hf
  have fb : Free 5 B := child_free' (k := 5) hq hC hB ec ob cn hf
  have sc := card_le_seven_of_free5 fc
  by_cases hb : 5 ≤ B.card
  · have := (bothCaps hq hC hB ec ob fc fb (by omega) hb (card_pos.mp (by omega)) h).2.2 hx
    omega
  have ey := unbalanced hq hC hB ec ob fc (by omega) h
  obtain ⟨b,mb⟩ := bn
  have n := doubleCover hq hC ec (hB mb) (ob b mb) ey hx fc (by omega) h
  split_ifs at n <;> omega

theorem caps963 {W : Finset ℤ} {u : ℤ} (hw : Test65 W) (hu : u%4=1) :
    Around W u (fun a y _ _ t _ x _ => SmallCaps a y t x) := by
  unfold Around count32
  constructor
  · intro ha ht hx
    exact (lowCaps (txFree hw hu (card_pos.mp (by omega)) (card_pos.mp (by omega)))
      ha (by omega) (Or.inr hx) (txRows hw hu ht)).1
  · intro ha ht hx
    exact (lowCaps (txFree hw hu (card_pos.mp (by omega)) (card_pos.mp (by omega)))
      (by omega) hx (Or.inl ha) (txRows hw hu ht)).1
  · intro ha ht hx
    exact (lowCaps (txFree hw hu (card_pos.mp (by omega)) (card_pos.mp (by omega)))
      (by omega) (by omega) (Or.inr hx) (txRows hw hu ht)).2 ha hx
  · intro ha ht hx
    exact twelveCap (txFree hw hu (card_pos.mp (by omega)) (card_pos.mp hx))
      ha (card_pos.mp hx) (txRows hw hu ht)

end Private963

-- Signed963
open Finset
namespace Private963

theorem denseFacts : DenseFacts := by
  intro W hw u hu
  have hp := pBounds hw hu
  have hj := projPairs hw hu
  unfold Around at hp hj ⊢
  exact ⟨localRules W hw u hu, hp.1, hp.2, hj.1, hj.2, caps963 hw hu,
    tauStrong hw hu, allXV W hw u hu, allZTStrong W hw u hu⟩

theorem remaining : Remaining := by
  intro W hw
  have h0 : AllBases W DenseRule := denseFacts W hw
  have h1 := nextBase h0
  have h2 := nextBase h1
  have h3 := nextBase h2
  have h4 := nextBase h3
  have h5 := nextBase h4
  have h6 := nextBase h5
  have h7 := nextBase h6
  have unit : (1:ℤ)%4 = 1 := by decide
  exact denseCount _ _ _ _ _ _ _ _ (allCount hw unit) (sparse W hw 1 unit)
    (h0 1 unit) (h1 1 unit) (h2 1 unit) (h3 1 unit) (h4 1 unit) (h5 1 unit) (h6 1 unit) (h7 1 unit)

theorem signedTarget : SignedTarget := signedFromRemaining largeResidue remaining


end Private963

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.H1 := Private963.signedTarget
