import OMAReductions.R_arxiv_2609_30098_R1
import Mathlib

-- Step arxiv-2609.30098.R1.H2: hypothesis H2 of reduction arxiv-2609.30098.R1
-- Credit: @gdyan2022

namespace OMA.Step_arxiv_2609_30098_R1_H2

open OMA.S_arxiv_2609_30098
open scoped Classical

-- ============================================================================
-- Section 1: Basic AttachmentChoices Combinatorics and Truncation
-- ============================================================================

private lemma card_attachmentChoices (n : ℕ) :
    Fintype.card (AttachmentChoices n) = (n - 1).factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  generalize n - 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private abbrev TailChoices (m s : ℕ) := (j : Fin (s - m)) → Fin (m - 1 + j.val + 1)

private def restrictChoices {m s : ℕ} (hms : m ≤ s) (a : AttachmentChoices s) :
    AttachmentChoices m :=
  fun i => a ⟨i.val, by omega⟩

private def splitChoices {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    AttachmentChoices s ≃ AttachmentChoices m × TailChoices m s where
  toFun a :=
    (restrictChoices hms a, fun j => a ⟨m - 1 + j.val, by omega⟩)
  invFun p i :=
    if h : i.val < m - 1 then
      p.1 ⟨i.val, h⟩
    else
      Fin.cast (by omega : m - 1 + (i.val - (m - 1)) + 1 = i.val + 1)
        (p.2 ⟨i.val - (m - 1), by omega⟩)
  left_inv a := by
    funext i
    dsimp only [restrictChoices]
    split_ifs with h
    · rfl
    · apply Fin.ext
      rw [Fin.val_cast]
      have hidx : (⟨m - 1 + (i.val - (m - 1)), by omega⟩ : Fin (s - 1)) = i :=
        Fin.ext (by dsimp; omega)
      exact congrArg (fun x => (a x).val) hidx
  right_inv := by
    rintro ⟨a₁, a₂⟩
    apply Prod.ext
    · funext i
      dsimp only [restrictChoices]
      rw [dif_pos i.isLt]
    · funext j
      have hnot : ¬ (m - 1 + j.val < m - 1) := by omega
      apply Fin.ext
      dsimp only
      rw [dif_neg hnot, Fin.val_cast]
      have hj : (⟨m - 1 + j.val - (m - 1), by omega⟩ : Fin (s - m)) = j :=
        Fin.ext (by dsimp; omega)
      exact congrArg (fun x => (a₂ x).val) hj

private lemma childOf_castLE_iff {m s : ℕ} (hms : m ≤ s) (a : AttachmentChoices s)
    (u v : Fin m) :
    ChildOf a (Fin.castLE hms u) (Fin.castLE hms v) ↔
      ChildOf (restrictChoices hms a) u v := by
  constructor
  · rintro ⟨i, hu, hv⟩
    simp only [Fin.val_castLE] at hu hv
    have hi : i.val < m - 1 := by omega
    exact ⟨⟨i.val, hi⟩, hu, hv⟩
  · rintro ⟨i, hu, hv⟩
    exact ⟨⟨i.val, by omega⟩, hu, hv⟩

private lemma adjacent_castLE_iff {m s : ℕ} (hms : m ≤ s) (a : AttachmentChoices s)
    (u v : Fin m) :
    Adjacent a (Fin.castLE hms u) (Fin.castLE hms v) ↔
      Adjacent (restrictChoices hms a) u v := by
  simp only [Adjacent, childOf_castLE_iff]

private lemma hasCommonSubtree_lift_restrict {m s₁ s₂ : ℕ}
    (h₁ : m ≤ s₁) (h₂ : m ≤ s₂)
    {a : AttachmentChoices s₁} {b : AttachmentChoices s₂} {size : ℕ}
    (h : HasCommonSubtree (restrictChoices h₁ a) (restrictChoices h₂ b) size) :
    ∃ T : SimpleGraph (Fin size), T.Connected ∧ T.IsAcyclic ∧
      ∃ left : Fin size ↪ Fin s₁, ∃ right : Fin size ↪ Fin s₂,
        (∀ i j, T.Adj i j ↔ Adjacent a (left i) (left j)) ∧
        (∀ i j, T.Adj i j ↔ Adjacent b (right i) (right j)) := by
  obtain ⟨T, hconn, hacyc, left, right, hl, hr⟩ := h
  refine ⟨T, hconn, hacyc, left.trans (Fin.castLEEmb h₁), right.trans (Fin.castLEEmb h₂), ?_, ?_⟩
  · intro i j
    simp only [Function.Embedding.trans_apply, Fin.castLEEmb_apply, adjacent_castLE_iff, hl]
  · intro i j
    simp only [Function.Embedding.trans_apply, Fin.castLEEmb_apply, adjacent_castLE_iff, hr]

private lemma hasCommonSubtree_of_restrict_same {m n : ℕ} (hmn : m ≤ n)
    {a b : AttachmentChoices n} {size : ℕ}
    (h : HasCommonSubtree (restrictChoices hmn a) (restrictChoices hmn b) size) :
    HasCommonSubtree a b size := by
  obtain ⟨T, hconn, hacyc, left, right, hl, hr⟩ := hasCommonSubtree_lift_restrict hmn hmn h
  exact ⟨T, hconn, hacyc, left, right, hl, hr⟩

-- ============================================================================
-- Section 2: Good / Bad Event Reformulation and k = 1 Case
-- ============================================================================

private def GoodPair (n : ℕ) (x : ℝ) (w : AttachmentChoices n × AttachmentChoices n) : Prop :=
  ∃ size : ℕ, (n : ℝ) ^ x ≤ (size : ℝ) ∧ HasCommonSubtree w.1 w.2 size

private def BadPair (n : ℕ) (x : ℝ) (w : AttachmentChoices n × AttachmentChoices n) : Prop :=
  ¬ GoodPair n x w

private lemma one_sub_prob_eq_bad_div (n : ℕ) (x : ℝ) :
    1 - probabilityOfLargeSubtree n x =
      ((Finset.univ.filter (BadPair n x)).card : ℝ) /
        (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
  unfold probabilityOfLargeSubtree
  change 1 - ((Finset.univ.filter (GoodPair n x)).card : ℝ) /
      (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) = _
  have hpos : (0 : ℝ) < (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
    have : Nonempty (AttachmentChoices n) := ⟨fun i => ⟨0, by omega⟩⟩
    exact_mod_cast Fintype.card_pos
  have hunion : (Finset.univ : Finset (AttachmentChoices n × AttachmentChoices n)) =
      Finset.univ.filter (GoodPair n x) ∪ Finset.univ.filter (BadPair n x) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, BadPair]
    exact (em (GoodPair n x w)).symm |> fun _ => by tauto
  have hdisj : Disjoint (Finset.univ.filter (GoodPair n x)) (Finset.univ.filter (BadPair n x)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcompl : (Finset.univ.filter (GoodPair n x)).card +
      (Finset.univ.filter (BadPair n x)).card =
      Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_univ]
  have hcast : ((Finset.univ.filter (BadPair n x)).card : ℝ) =
      (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) -
        ((Finset.univ.filter (GoodPair n x)).card : ℝ) := by
    have hsum : ((Finset.univ.filter (GoodPair n x)).card : ℝ) +
        ((Finset.univ.filter (BadPair n x)).card : ℝ) =
        (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
      exact_mod_cast hcompl
    linarith
  rw [hcast, sub_div, div_self (ne_of_gt hpos)]

private lemma prob_bounds (n : ℕ) (x : ℝ) :
    0 ≤ probabilityOfLargeSubtree n x ∧ probabilityOfLargeSubtree n x ≤ 1 := by
  unfold probabilityOfLargeSubtree
  constructor
  · positivity
  · have : Nonempty (AttachmentChoices n) := ⟨fun i => ⟨0, by omega⟩⟩
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast Finset.card_le_univ _

private lemma k_eq_one_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {x y : ℝ} (hxy : (n : ℝ) ^ x ≤ (m : ℝ) ^ y) :
    1 - probabilityOfLargeSubtree n x ≤ 1 - probabilityOfLargeSubtree m y := by
  rw [one_sub_prob_eq_bad_div n x, one_sub_prob_eq_bad_div m y]
  let e : AttachmentChoices n × AttachmentChoices n ≃
      (AttachmentChoices m × AttachmentChoices m) × (TailChoices m n × TailChoices m n) :=
    ((splitChoices hm hmn).prodCongr (splitChoices hm hmn)).trans
      (Equiv.prodProdProdComm _ _ _ _)
  have hsub : (Finset.univ.filter (BadPair n x)).map e.toEmbedding ⊆
      (Finset.univ.filter (BadPair m y)) ×ˢ Finset.univ := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    intro hgood
    apply hw.2
    obtain ⟨size, hsize, htree⟩ := hgood
    exact ⟨size, hxy.trans hsize, hasCommonSubtree_of_restrict_same hmn htree⟩
  have hcard_le : (Finset.univ.filter (BadPair n x)).card ≤
      (Finset.univ.filter (BadPair m y)).card *
        Fintype.card (TailChoices m n × TailChoices m n) := by
    have h1 := Finset.card_le_card hsub
    simpa [Finset.card_map, Finset.card_product] using h1
  have htot : Fintype.card (AttachmentChoices n × AttachmentChoices n) =
      Fintype.card (AttachmentChoices m × AttachmentChoices m) *
        Fintype.card (TailChoices m n × TailChoices m n) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hMpos : (0 : ℝ) < Fintype.card (AttachmentChoices m × AttachmentChoices m) := by
    have : Nonempty (AttachmentChoices m) := ⟨fun i => ⟨0, by omega⟩⟩
    exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < Fintype.card (TailChoices m n × TailChoices m n) := by
    have : Nonempty (TailChoices m n) := ⟨fun j => ⟨0, by omega⟩⟩
    exact_mod_cast Fintype.card_pos
  rw [htot, Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos hMpos hTpos) hMpos]
  have hcast : ((Finset.univ.filter (BadPair n x)).card : ℝ) ≤
      ((Finset.univ.filter (BadPair m y)).card : ℝ) *
        (Fintype.card (TailChoices m n × TailChoices m n) : ℝ) := by
    exact_mod_cast hcard_le
  nlinarith

-- ============================================================================
-- Section 3: Polya-Urn Cluster Counting and Tail Bound
-- ============================================================================

private def countVal {M k : ℕ} (c : Fin M → Fin k) (r : Fin k) : ℕ :=
  (Finset.univ.filter (fun t : Fin M => c t = r)).card

private abbrev clusterSize {M k : ℕ} (c : Fin M → Fin k) (r : Fin k) : ℕ :=
  countVal c r + 1

private def prodFact {M k : ℕ} (c : Fin M → Fin k) : ℕ :=
  ∏ r : Fin k, (countVal c r).factorial

private def snocVec {M k : ℕ} (g : Fin M → Fin k) (r₀ : Fin k) (t : Fin (M + 1)) : Fin k :=
  if h : t.val < M then g ⟨t.val, h⟩ else r₀

private lemma snocVec_castSucc {M k : ℕ} (g : Fin M → Fin k) (r₀ : Fin k) (s : Fin M) :
    snocVec g r₀ s.castSucc = g s :=
  dif_pos s.isLt

private lemma snocVec_last {M k : ℕ} (g : Fin M → Fin k) (r₀ : Fin k) :
    snocVec g r₀ (Fin.last M) = r₀ :=
  dif_neg (Nat.lt_irrefl M)

private lemma snocVec_init_self {M k : ℕ} (c : Fin (M + 1) → Fin k) :
    snocVec (fun s : Fin M => c s.castSucc) (c (Fin.last M)) = c := by
  funext t
  rcases Fin.eq_castSucc_or_eq_last t with ⟨s, rfl⟩ | rfl
  · exact snocVec_castSucc _ _ s
  · exact snocVec_last _ _

private def snocPiEquiv (M k : ℕ) : (Fin (M + 1) → Fin k) ≃ (Fin M → Fin k) × Fin k where
  toFun c := (fun s => c s.castSucc, c (Fin.last M))
  invFun p := snocVec p.1 p.2
  left_inv c := snocVec_init_self c
  right_inv := fun ⟨g, r₀⟩ =>
    Prod.ext (funext fun s => snocVec_castSucc g r₀ s) (snocVec_last g r₀)

private lemma countVal_snocVec {M k : ℕ} (g : Fin M → Fin k) (r₀ r : Fin k) :
    countVal (snocVec g r₀) r = if r = r₀ then countVal g r + 1 else countVal g r := by
  unfold countVal
  have huniv : (Finset.univ : Finset (Fin (M + 1))) =
      insert (Fin.last M) (Finset.univ.map Fin.castSuccEmb) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      true_and, true_iff]
    rcases Fin.eq_castSucc_or_eq_last t with ⟨s, rfl⟩ | rfl
    · exact Or.inr ⟨s, rfl⟩
    · exact Or.inl rfl
  have hnotmem : Fin.last M ∉ (Finset.univ : Finset (Fin M)).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and]
    rintro ⟨s, hs⟩
    exact (Fin.castSucc_lt_last s).ne hs
  rw [huniv, Finset.filter_insert]
  have hmap : ((Finset.univ : Finset (Fin M)).map Fin.castSuccEmb).filter
        (fun t => snocVec g r₀ t = r) =
      (Finset.univ.filter (fun s : Fin M => g s = r)).map Fin.castSuccEmb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hs⟩
      rw [snocVec_castSucc] at hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rw [snocVec_castSucc]
      exact ⟨⟨s, rfl⟩, hs⟩
  rw [snocVec_last, hmap]
  by_cases h1 : r = r₀
  · subst h1
    rw [if_pos rfl, if_pos rfl]
    have hnot2 : Fin.last M ∉
        (Finset.univ.filter (fun s : Fin M => g s = r)).map Fin.castSuccEmb :=
      fun hm => hnotmem (Finset.map_subset_map.mpr (Finset.filter_subset _ _) hm)
    rw [Finset.card_insert_of_notMem hnot2, Finset.card_map, add_comm]
  · have h1' : r₀ ≠ r := fun h => h1 h.symm
    rw [if_neg h1', if_neg h1, Finset.card_map]

private lemma prodFact_snocVec {M k : ℕ} (g : Fin M → Fin k) (r₀ : Fin k) :
    prodFact (snocVec g r₀) = (countVal g r₀ + 1) * prodFact g := by
  unfold prodFact
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  rw [countVal_snocVec, if_pos rfl, Nat.factorial_succ]
  have heq : ∏ x ∈ Finset.univ.erase r₀, (countVal (snocVec g r₀) x).factorial =
      ∏ x ∈ Finset.univ.erase r₀, (countVal g x).factorial := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [countVal_snocVec, if_neg (Finset.ne_of_mem_erase hx)]
  rw [heq]
  ring

private lemma sum_countVal {M k : ℕ} (g : Fin M → Fin k) :
    ∑ r : Fin k, countVal g r = M := by
  unfold countVal
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin k)))
    (f := g) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private lemma countVal_le {M k : ℕ} (g : Fin M → Fin k) (r : Fin k) :
    countVal g r ≤ M := by
  unfold countVal
  simpa using Finset.card_le_univ (Finset.univ.filter (fun t : Fin M => g t = r))

private lemma factorial_mul_sum_prodFact (k M : ℕ) (hk : 1 ≤ k) :
    (k - 1).factorial * ∑ c : Fin M → Fin k, prodFact c = (k + M - 1).factorial := by
  induction M with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Fin k)).card = 1 := by simp
    have hprod1 : ∀ c : Fin 0 → Fin k, prodFact c = 1 := by
      intro c
      unfold prodFact countVal
      simp
    simp only [hprod1, Finset.sum_const, huniq, smul_eq_mul, mul_one, add_zero]
  | succ M ih =>
    have hsum : ∑ c : Fin (M + 1) → Fin k, prodFact c =
        ∑ p : (Fin M → Fin k) × Fin k, prodFact (snocVec p.1 p.2) :=
      Fintype.sum_equiv (snocPiEquiv M k)
        (fun c => prodFact c) (fun p => prodFact (snocVec p.1 p.2))
        (fun c => by
          change prodFact c = prodFact (snocVec (fun s => c s.castSucc) (c (Fin.last M)))
          rw [snocVec_init_self])
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ g : Fin M → Fin k,
        ∑ r₀ : Fin k, prodFact (snocVec g r₀) = (k + M) * prodFact g := by
      intro g
      simp only [prodFact_snocVec, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_add_distrib, sum_countVal]
      simp [add_comm]
    simp only [hinner, ← Finset.mul_sum]
    calc
      (k - 1).factorial * ((k + M) * ∑ x : Fin M → Fin k, prodFact x)
        = (k + M) * ((k - 1).factorial * ∑ x : Fin M → Fin k, prodFact x) := by ring
      _ = (k + M) * (k + M - 1).factorial := by rw [ih]
      _ = (k + (M + 1) - 1).factorial := by
        conv_rhs => rw [show k + (M + 1) - 1 = (k + M - 1) + 1 by omega, Nat.factorial_succ]
        congr 1
        omega

private def fiberFactSum {k : ℕ} (r : Fin k) (M d : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin M → Fin k => countVal c r = d), prodFact c

private lemma fiberFactSum_eq_zero_of_gt {k : ℕ} (r : Fin k) {M d : ℕ} (hd : M < d) :
    fiberFactSum r M d = 0 := by
  unfold fiberFactSum
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_filter] at hc
  exact absurd (hc.2 ▸ countVal_le c r) (by omega)

private lemma fiberFactSum_succ {k : ℕ} (r : Fin k) (M d : ℕ) :
    fiberFactSum r (M + 1) d =
      (if d = 0 then 0 else d * fiberFactSum r M (d - 1)) +
        (if d ≤ M then (M - d + (k - 1)) * fiberFactSum r M d else 0) := by
  unfold fiberFactSum
  simp only [Finset.sum_filter]
  have h1 : ∑ c : Fin (M + 1) → Fin k, (if countVal c r = d then prodFact c else 0) =
      ∑ p : (Fin M → Fin k) × Fin k,
        (if countVal (snocVec p.1 p.2) r = d then prodFact (snocVec p.1 p.2) else 0) :=
    Fintype.sum_equiv (snocPiEquiv M k)
      (fun c => if countVal c r = d then prodFact c else 0)
      (fun p => if countVal (snocVec p.1 p.2) r = d then prodFact (snocVec p.1 p.2) else 0)
      (fun c => by
        change (if countVal c r = d then prodFact c else 0) =
          (if countVal (snocVec (fun s => c s.castSucc) (c (Fin.last M))) r = d then
            prodFact (snocVec (fun s => c s.castSucc) (c (Fin.last M))) else 0)
        rw [snocVec_init_self])
  rw [h1, Fintype.sum_prod_type]
  have hinner : ∀ g : Fin M → Fin k,
      (∑ r₀ : Fin k, if countVal (snocVec g r₀) r = d then prodFact (snocVec g r₀) else 0) =
        (if d = 0 then 0 else if countVal g r = d - 1 then d * prodFact g else 0) +
          (if d ≤ M then if countVal g r = d then (M - d + (k - 1)) * prodFact g else 0 else 0) := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · rw [countVal_snocVec, if_pos rfl, prodFact_snocVec]
      by_cases hd0 : d = 0
      · subst hd0
        rw [if_neg (Nat.succ_ne_zero _), if_pos rfl]
      · rw [if_neg hd0]
        by_cases hgd : countVal g r + 1 = d
        · have hgd' : countVal g r = d - 1 := by omega
          rw [if_pos hgd, if_pos hgd', hgd]
        · have hgd' : countVal g r ≠ d - 1 := by omega
          rw [if_neg hgd, if_neg hgd']
    · have herase : ∑ x ∈ Finset.univ.erase r,
          (if countVal (snocVec g x) r = d then prodFact (snocVec g x) else 0) =
          if countVal g r = d then
            (∑ x ∈ Finset.univ.erase r, (countVal g x + 1)) * prodFact g
          else 0 := by
        have hcongr : ∀ x ∈ Finset.univ.erase r,
            (if countVal (snocVec g x) r = d then prodFact (snocVec g x) else 0) =
              if countVal g r = d then (countVal g x + 1) * prodFact g else 0 := by
          intro x hx
          have hxr : r ≠ x := (Finset.ne_of_mem_erase hx).symm
          rw [countVal_snocVec, if_neg hxr, prodFact_snocVec]
        rw [Finset.sum_congr rfl hcongr]
        split_ifs
        · rw [← Finset.sum_mul]
        · simp
      rw [herase]
      by_cases hgd : countVal g r = d
      · have hdM : d ≤ M := hgd ▸ countVal_le g r
        rw [if_pos hgd, if_pos hdM, if_pos hgd]
        congr 1
        rw [Finset.sum_add_distrib]
        have hse := Finset.add_sum_erase Finset.univ (countVal g) (Finset.mem_univ r)
        rw [sum_countVal, hgd] at hse
        have hcard_e : (Finset.univ.erase r).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_const, hcard_e, smul_eq_mul, mul_one]
        omega
      · rw [if_neg hgd]
        split_ifs <;> rfl
  simp only [hinner, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hd0
    · simp
    · simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  · split_ifs with hdM
    · simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    · simp

private lemma factorial_mul_fiberFactSum_le {k : ℕ} (hk : 2 ≤ k) (r : Fin k) (M d : ℕ) :
    (k - 1).factorial * fiberFactSum r M d ≤ (k - 1) * (M + k - 2).factorial := by
  induction M generalizing d with
  | zero =>
    rcases d with _ | d
    · have h0 : fiberFactSum r 0 0 = 1 := by
        unfold fiberFactSum prodFact countVal
        simp
      rw [h0, mul_one, zero_add]
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, Nat.factorial_succ]
    · rw [fiberFactSum_eq_zero_of_gt r (by omega), mul_zero]
      exact Nat.zero_le _
  | succ M ih =>
    by_cases hdgt : M + 1 < d
    · rw [fiberFactSum_eq_zero_of_gt r hdgt, mul_zero]
      exact Nat.zero_le _
    · rw [fiberFactSum_succ, mul_add]
      have hfac : (M + 1 + k - 2).factorial = (M + k - 1) * (M + k - 2).factorial := by
        have h1 : M + 1 + k - 2 = (M + k - 2) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        congr 1
        omega
      rw [hfac]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp only [↓reduceIte, mul_zero, zero_add, Nat.zero_le, Nat.sub_zero]
        calc
          (k - 1).factorial * ((M + (k - 1)) * fiberFactSum r M 0)
            = (M + k - 1) * ((k - 1).factorial * fiberFactSum r M 0) := by
              have : M + (k - 1) = M + k - 1 := by omega
              rw [this]; ring
          _ ≤ (M + k - 1) * ((k - 1) * (M + k - 2).factorial) :=
              Nat.mul_le_mul_left _ (ih 0)
          _ = (k - 1) * ((M + k - 1) * (M + k - 2).factorial) := by ring
      · rw [if_neg hd0]
        by_cases hdM : d ≤ M
        · rw [if_pos hdM]
          have h1 : (k - 1).factorial * (d * fiberFactSum r M (d - 1)) ≤
              d * ((k - 1) * (M + k - 2).factorial) := by
            calc
              (k - 1).factorial * (d * fiberFactSum r M (d - 1))
                = d * ((k - 1).factorial * fiberFactSum r M (d - 1)) := by ring
              _ ≤ d * ((k - 1) * (M + k - 2).factorial) := Nat.mul_le_mul_left _ (ih (d - 1))
          have h2 : (k - 1).factorial * ((M - d + (k - 1)) * fiberFactSum r M d) ≤
              (M - d + (k - 1)) * ((k - 1) * (M + k - 2).factorial) := by
            calc
              (k - 1).factorial * ((M - d + (k - 1)) * fiberFactSum r M d)
                = (M - d + (k - 1)) * ((k - 1).factorial * fiberFactSum r M d) := by ring
              _ ≤ (M - d + (k - 1)) * ((k - 1) * (M + k - 2).factorial) :=
                  Nat.mul_le_mul_left _ (ih d)
          have hsum_coeff : d + (M - d + (k - 1)) = M + k - 1 := by omega
          calc
            (k - 1).factorial * (d * fiberFactSum r M (d - 1)) +
                (k - 1).factorial * ((M - d + (k - 1)) * fiberFactSum r M d)
              ≤ d * ((k - 1) * (M + k - 2).factorial) +
                  (M - d + (k - 1)) * ((k - 1) * (M + k - 2).factorial) := add_le_add h1 h2
            _ = (d + (M - d + (k - 1))) * ((k - 1) * (M + k - 2).factorial) := by ring
            _ = (k - 1) * ((M + k - 1) * (M + k - 2).factorial) := by rw [hsum_coeff]; ring
        · rw [if_neg hdM, mul_zero, add_zero]
          have hd_le : d ≤ M + k - 1 := by omega
          calc
            (k - 1).factorial * (d * fiberFactSum r M (d - 1))
              = d * ((k - 1).factorial * fiberFactSum r M (d - 1)) := by ring
            _ ≤ d * ((k - 1) * (M + k - 2).factorial) := Nat.mul_le_mul_left _ (ih (d - 1))
            _ ≤ (M + k - 1) * ((k - 1) * (M + k - 2).factorial) :=
                Nat.mul_le_mul_right _ hd_le
            _ = (k - 1) * ((M + k - 1) * (M + k - 2).factorial) := by ring

-- ============================================================================
-- Section 4: Cluster Bijection and Inducedness
-- ============================================================================

private abbrev Params (k n : ℕ) :=
  AttachmentChoices k × Σ c : Fin (n - k) → Fin k, (r : Fin k) → AttachmentChoices (clusterSize c r)

private def labelOf {k n : ℕ} (c : Fin (n - k) → Fin k) (v : Fin n) : Fin k :=
  if h : v.val < k then ⟨v.val, h⟩ else c ⟨v.val - k, by omega⟩

private lemma labelOf_lt {k n : ℕ} (c : Fin (n - k) → Fin k) (v : Fin n) (hv : v.val < k) :
    labelOf c v = ⟨v.val, hv⟩ :=
  dif_pos hv

private lemma labelOf_ge {k n : ℕ} (c : Fin (n - k) → Fin k) (v : Fin n) (hv : ¬ (v.val < k)) :
    labelOf c v = c ⟨v.val - k, by omega⟩ :=
  dif_neg hv

private def clusterFinset {k n : ℕ} (c : Fin (n - k) → Fin k) (r : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => labelOf c v = r)

private lemma mem_clusterFinset_iff {k n : ℕ} (c : Fin (n - k) → Fin k) (r : Fin k) (v : Fin n) :
    v ∈ clusterFinset c r ↔ labelOf c v = r := by
  simp [clusterFinset]

private lemma card_clusterFinset {k n : ℕ} (hkn : k ≤ n) (c : Fin (n - k) → Fin k) (r : Fin k) :
    (clusterFinset c r).card = clusterSize c r := by
  let r_n : Fin n := ⟨r.val, by omega⟩
  let tailEmb : Fin (n - k) ↪ Fin n :=
    ⟨fun t => ⟨k + t.val, by omega⟩, fun a b h => Fin.ext (by
      have hv : k + a.val = k + b.val := congrArg Fin.val h
      omega)⟩
  let S := (Finset.univ.filter (fun t : Fin (n - k) => c t = r)).map tailEmb
  have hnotmem : r_n ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨t, _, ht⟩
    have hv : k + t.val = r.val := congrArg Fin.val ht
    omega
  have heq : clusterFinset c r = insert r_n S := by
    ext v
    simp only [mem_clusterFinset_iff, Finset.mem_insert, S, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v.val < k
    · rw [labelOf_lt c v hv]
      constructor
      · intro hvr
        left
        apply Fin.ext
        exact congrArg (Fin.val (n := k)) hvr
      · rintro (rfl | ⟨t, _, ht⟩)
        · rfl
        · exfalso
          have htv : k + t.val = v.val := congrArg Fin.val ht
          omega
    · rw [labelOf_ge c v hv]
      constructor
      · intro hcr
        right
        refine ⟨⟨v.val - k, by omega⟩, hcr, ?_⟩
        apply Fin.ext
        change k + (v.val - k) = v.val
        omega
      · rintro (rfl | ⟨t, hct, ht⟩)
        · exfalso
          exact hv (by dsimp [r_n]; omega)
        · have htv : v.val - k = t.val := by
            have : k + t.val = v.val := congrArg Fin.val ht
            omega
          have hfin : (⟨v.val - k, by omega⟩ : Fin (n - k)) = t := Fin.ext htv
          rwa [hfin]
  rw [heq, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  unfold clusterSize countVal
  omega

private def headClusterFinset {k n : ℕ} (c : Fin (n - k) → Fin k) (L : ℕ) (hLn : L ≤ n)
    (r : Fin k) : Finset (Fin L) :=
  Finset.univ.filter (fun w : Fin L => labelOf c ⟨w.val, by omega⟩ = r)

private lemma mem_headClusterFinset_iff {k n : ℕ} (c : Fin (n - k) → Fin k) (L : ℕ) (hLn : L ≤ n)
    (r : Fin k) (w : Fin L) :
    w ∈ headClusterFinset c L hLn r ↔ labelOf c ⟨w.val, by omega⟩ = r := by
  simp [headClusterFinset]

private lemma headClusterFinset_pos {k n : ℕ} (c : Fin (n - k) → Fin k) {L : ℕ}
    (hkL : k ≤ L) (hLn : L ≤ n) (r : Fin k) :
    1 ≤ (headClusterFinset c L hLn r).card := by
  refine Finset.one_le_card.mpr ⟨⟨r.val, by omega⟩, ?_⟩
  rw [mem_headClusterFinset_iff]
  exact labelOf_lt c ⟨r.val, by omega⟩ r.isLt

private lemma headClusterFinset_lt_clusterSize {k n : ℕ} (hkn : k ≤ n)
    (c : Fin (n - k) → Fin k) (i : Fin (n - 1)) (hik : ¬ (i.val < k - 1)) :
    (headClusterFinset c (i.val + 1) (by omega) (c ⟨i.val + 1 - k, by omega⟩)).card <
      clusterSize c (c ⟨i.val + 1 - k, by omega⟩) := by
  let r := c ⟨i.val + 1 - k, by omega⟩
  rw [← card_clusterFinset hkn c r]
  have hsub : (headClusterFinset c (i.val + 1) (by omega) r).map
      (Fin.castLEEmb (by omega : i.val + 1 ≤ n)) ⊂ clusterFinset c r := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
      · rw [mem_clusterFinset_iff, labelOf_ge _ _ (by dsimp; omega)]
      · simp only [Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
        rintro ⟨w, _, hw⟩
        omega
    · intro v hv
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      rw [mem_headClusterFinset_iff] at hw
      rw [mem_clusterFinset_iff]
      exact hw
  simpa [Finset.card_map] using Finset.card_lt_card hsub

private def assemble {k n : ℕ} (hkn : k ≤ n) (p : Params k n) : AttachmentChoices n :=
  fun i =>
    if hik : i.val < k - 1 then
      p.1 ⟨i.val, hik⟩
    else
      let c := p.2.1
      let r := c ⟨i.val + 1 - k, by omega⟩
      let P := headClusterFinset c (i.val + 1) (by omega) r
      have hpos : 1 ≤ P.card := headClusterFinset_pos c (by omega) (by omega) r
      have hlt : P.card < clusterSize c r := headClusterFinset_lt_clusterSize hkn c i hik
      let idx : Fin (clusterSize c r - 1) := ⟨P.card - 1, by omega⟩
      have hcard_idx : P.card = idx.val + 1 := by dsimp [idx]; omega
      P.orderEmbOfFin hcard_idx (p.2.2 r idx)

private def rootCluster {k n : ℕ} (hk : 1 ≤ k) (a : AttachmentChoices n) (v : Fin n) : Fin k :=
  if h : v.val < k then
    ⟨v.val, h⟩
  else
    have hv1 : v.val - 1 < n - 1 := by omega
    have hp : (a ⟨v.val - 1, hv1⟩).val < v.val := by
      have hlt : (a ⟨v.val - 1, hv1⟩).val < (v.val - 1) + 1 := (a ⟨v.val - 1, hv1⟩).isLt
      omega
    rootCluster hk a ⟨(a ⟨v.val - 1, hv1⟩).val, lt_trans hp v.isLt⟩
termination_by v.val
decreasing_by exact hp

private lemma rootCluster_lt {k n : ℕ} (hk : 1 ≤ k) (a : AttachmentChoices n)
    (v : Fin n) (hv : v.val < k) :
    rootCluster hk a v = ⟨v.val, hv⟩ := by
  rw [rootCluster, dif_pos hv]

private lemma rootCluster_ge {k n : ℕ} (hk : 1 ≤ k) (a : AttachmentChoices n)
    (v : Fin n) (hv : ¬ (v.val < k)) :
    rootCluster hk a v =
      rootCluster hk a ⟨(a ⟨v.val - 1, by omega⟩).val, by
        have _hlt : (a ⟨v.val - 1, by omega⟩).val < (v.val - 1) + 1 :=
          (a ⟨v.val - 1, by omega⟩).isLt
        omega⟩ := by
  conv_lhs => rw [rootCluster]
  rw [dif_neg hv]

private lemma rootCluster_assemble {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Params k n) (v : Fin n) :
    rootCluster hk (assemble hkn p) v = labelOf p.2.1 v := by
  suffices ∀ m (hm : m < n), rootCluster hk (assemble hkn p) ⟨m, hm⟩ = labelOf p.2.1 ⟨m, hm⟩ from
    this v.val v.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hmk : m < k
    · rw [rootCluster_lt hk _ _ hmk, labelOf_lt _ _ hmk]
    · rw [rootCluster_ge hk _ _ hmk]
      have hik : ¬ (m - 1 < k - 1) := by omega
      let i : Fin (n - 1) := ⟨m - 1, by omega⟩
      have hlt_u : (assemble hkn p i).val < m := by
        have hlt : (assemble hkn p i).val < (m - 1) + 1 := (assemble hkn p i).isLt
        omega
      change rootCluster hk (assemble hkn p) ⟨(assemble hkn p i).val, _⟩ = _
      rw [ih (assemble hkn p i).val hlt_u (lt_trans hlt_u hm)]
      have hmem : assemble hkn p i ∈
          headClusterFinset p.2.1 (i.val + 1) (by omega)
            (p.2.1 ⟨i.val + 1 - k, by omega⟩) := by
        dsimp only [assemble]
        rw [dif_neg hik]
        exact Finset.orderEmbOfFin_mem _ _ _
      rw [mem_headClusterFinset_iff] at hmem
      rw [hmem, labelOf_ge _ _ hmk]
      exact congrArg p.2.1 (Fin.ext (by dsimp [i]; omega))

private lemma exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {s : Finset α} {L : ℕ}
    (hcard : s.card = L) {a : α} (ha : a ∈ s) :
    ∃ z : Fin L, s.orderEmbOfFin hcard z = a := by
  have hcoe : a ∈ (s : Set α) := Finset.mem_coe.mpr ha
  rw [← Finset.range_orderEmbOfFin s hcard] at hcoe
  exact hcoe

private lemma exists_orderEmbOfFin_iff {α : Type*} [LinearOrder α] {s : Finset α} {L : ℕ}
    (hcard : s.card = L) (a : α) :
    (∃ z : Fin L, s.orderEmbOfFin hcard z = a) ↔ a ∈ s := by
  rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]

private def clusterOrderEmb {k n : ℕ} (hkn : k ≤ n) (c : Fin (n - k) → Fin k) (r : Fin k) :
    Fin (clusterSize c r) ↪o Fin n :=
  (clusterFinset c r).orderEmbOfFin (card_clusterFinset hkn c r)

private lemma clusterOrderEmb_zero {k n : ℕ} (hkn : k ≤ n) (c : Fin (n - k) → Fin k) (r : Fin k) :
    clusterOrderEmb hkn c r ⟨0, Nat.zero_lt_succ _⟩ = ⟨r.val, by omega⟩ := by
  let z₀ : Fin (clusterSize c r) := ⟨0, Nat.zero_lt_succ _⟩
  let r_n : Fin n := ⟨r.val, by omega⟩
  have hr_mem : r_n ∈ clusterFinset c r := by
    rw [mem_clusterFinset_iff]
    exact labelOf_lt c r_n r.isLt
  obtain ⟨y, hy⟩ := exists_orderEmbOfFin_eq (card_clusterFinset hkn c r) hr_mem
  have hle : clusterOrderEmb hkn c r z₀ ≤ clusterOrderEmb hkn c r y :=
    (clusterOrderEmb hkn c r).map_rel_iff.mpr (Nat.zero_le y.val)
  change clusterOrderEmb hkn c r y = r_n at hy
  rw [hy] at hle
  have hge : r_n ≤ clusterOrderEmb hkn c r z₀ := by
    have hz_mem : clusterOrderEmb hkn c r z₀ ∈ clusterFinset c r :=
      Finset.orderEmbOfFin_mem _ _ _
    rw [mem_clusterFinset_iff] at hz_mem
    by_cases hlt : (clusterOrderEmb hkn c r z₀).val < k
    · rw [labelOf_lt _ _ hlt] at hz_mem
      have : (clusterOrderEmb hkn c r z₀).val = r.val := congrArg Fin.val hz_mem
      exact le_of_eq (Fin.ext this.symm)
    · exact Fin.le_def.mpr (by dsimp [r_n]; omega)
  exact le_antisymm hle hge

private lemma clusterOrderEmb_pos_ge_k {k n : ℕ} (hkn : k ≤ n) (c : Fin (n - k) → Fin k)
    (r : Fin k) (x : Fin (clusterSize c r)) (hx : 0 < x.val) :
    k ≤ (clusterOrderEmb hkn c r x).val := by
  by_contra! hlt
  have hmem : clusterOrderEmb hkn c r x ∈ clusterFinset c r := Finset.orderEmbOfFin_mem _ _ _
  rw [mem_clusterFinset_iff, labelOf_lt _ _ hlt] at hmem
  have heq : clusterOrderEmb hkn c r x = clusterOrderEmb hkn c r ⟨0, Nat.zero_lt_succ _⟩ := by
    rw [clusterOrderEmb_zero]
    apply Fin.ext
    exact congrArg (Fin.val (n := k)) hmem
  have hx0 := (clusterOrderEmb hkn c r).injective heq
  have hxval : x.val = 0 := congrArg Fin.val hx0
  omega

private lemma orderEmb_eq_of_range_eq {α : Type*} [LinearOrder α] {L : ℕ}
    (g₁ g₂ : Fin L ↪o α) (hrange : ∀ a, (∃ z, g₁ z = a) ↔ (∃ z, g₂ z = a)) (z : Fin L) :
    g₁ z = g₂ z := by
  suffices ∀ m (hm : m < L), g₁ ⟨m, hm⟩ = g₂ ⟨m, hm⟩ from this z.val z.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let z' : Fin L := ⟨m, hm⟩
    obtain ⟨w, hw⟩ := (hrange (g₁ z')).mp ⟨z', rfl⟩
    obtain ⟨w', hw'⟩ := (hrange (g₂ z')).mpr ⟨z', rfl⟩
    have hzw : z' ≤ w := by
      by_contra! hlt
      have heq := ih w.val hlt w.isLt
      rw [hw] at heq
      exact hlt.ne (g₁.injective heq)
    have hzw' : z' ≤ w' := by
      by_contra! hlt
      have heq := ih w'.val hlt w'.isLt
      rw [hw'] at heq
      exact hlt.ne (g₂.injective heq.symm)
    have h1 : g₂ z' ≤ g₁ z' := hw ▸ g₂.map_rel_iff.mpr hzw
    have h2 : g₁ z' ≤ g₂ z' := hw' ▸ g₁.map_rel_iff.mpr hzw'
    exact le_antisymm h2 h1

private lemma headCluster_step_eq {k n : ℕ} (hkn : k ≤ n) (c : Fin (n - k) → Fin k)
    (r : Fin k) (j : Fin (clusterSize c r - 1)) :
    let u := clusterOrderEmb hkn c r ⟨j.val + 1, by omega⟩
    let P := headClusterFinset c u.val (le_of_lt u.isLt) r
    P.card = j.val + 1 ∧
      ∀ (hcard : P.card = j.val + 1) (z : Fin (j.val + 1)),
        (P.orderEmbOfFin hcard z).val =
          (clusterOrderEmb hkn c r ⟨z.val, by omega⟩).val := by
  intro u P
  let g : Fin (j.val + 1) ↪o Fin u.val :=
    { toFun := fun z =>
        ⟨(clusterOrderEmb hkn c r ⟨z.val, by omega⟩).val, by
          have hlt : clusterOrderEmb hkn c r ⟨z.val, by omega⟩ < u :=
            (clusterOrderEmb hkn c r).strictMono (Fin.mk_lt_mk.mpr z.isLt)
          exact hlt⟩
      inj' := fun a b hab => by
        have hval : (clusterOrderEmb hkn c r ⟨a.val, by omega⟩).val =
            (clusterOrderEmb hkn c r ⟨b.val, by omega⟩).val := by
          simpa using congrArg Fin.val hab
        have h2 := (clusterOrderEmb hkn c r).injective (Fin.ext hval)
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      map_rel_iff' := by
        intro a b
        change clusterOrderEmb hkn c r ⟨a.val, by omega⟩ ≤
            clusterOrderEmb hkn c r ⟨b.val, by omega⟩ ↔ a ≤ b
        rw [(clusterOrderEmb hkn c r).map_rel_iff]
        exact Fin.mk_le_mk }
  have hP_eq : P = Finset.univ.map g.toEmbedding := by
    ext w
    simp only [P, mem_headClusterFinset_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hw
      have hw_mem : (⟨w.val, by omega⟩ : Fin n) ∈ clusterFinset c r :=
        (mem_clusterFinset_iff c r _).mpr hw
      obtain ⟨z', hz'⟩ := exists_orderEmbOfFin_eq (card_clusterFinset hkn c r) hw_mem
      change clusterOrderEmb hkn c r z' = ⟨w.val, _⟩ at hz'
      have hz'_lt : z'.val < j.val + 1 := by
        have hlt_u : clusterOrderEmb hkn c r z' < u := by
          rw [hz']
          exact w.isLt
        exact Fin.mk_lt_mk.mp ((clusterOrderEmb hkn c r).lt_iff_lt.mp hlt_u)
      refine ⟨⟨z'.val, hz'_lt⟩, ?_⟩
      apply Fin.ext
      change (clusterOrderEmb hkn c r ⟨z'.val, _⟩).val = w.val
      have hz'_eta : (⟨z'.val, by omega⟩ : Fin (clusterSize c r)) = z' := Fin.ext rfl
      rw [hz'_eta]
      exact congrArg (Fin.val (n := n)) hz'
    · rintro ⟨z, rfl⟩
      have hmem : clusterOrderEmb hkn c r ⟨z.val, by omega⟩ ∈ clusterFinset c r :=
        Finset.orderEmbOfFin_mem _ _ _
      rw [mem_clusterFinset_iff] at hmem
      exact hmem
  have hP_card : P.card = j.val + 1 := by
    rw [hP_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨hP_card, fun hcard z => ?_⟩
  have hrange : ∀ a : Fin u.val, (∃ z', P.orderEmbOfFin hcard z' = a) ↔ (∃ z', g z' = a) := by
    intro a
    rw [exists_orderEmbOfFin_iff, hP_eq, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    rfl
  have heq := orderEmb_eq_of_range_eq (P.orderEmbOfFin hcard) g hrange z
  exact congrArg Fin.val heq

private lemma orderEmbOfFin_eq_of_val_eq {α : Type*} [LinearOrder α] (s : Finset α)
    {L₁ L₂ : ℕ} (h₁ : s.card = L₁) (h₂ : s.card = L₂) (z₁ : Fin L₁) (z₂ : Fin L₂)
    (hz : z₁.val = z₂.val) :
    s.orderEmbOfFin h₁ z₁ = s.orderEmbOfFin h₂ z₂ := by
  have hL : L₁ = L₂ := h₁.symm.trans h₂
  subst hL
  have hfin : z₁ = z₂ := Fin.ext hz
  subst hfin
  rfl

private lemma assemble_val_at_cluster_step {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Params k n) (r : Fin k) (j : Fin (clusterSize p.2.1 r - 1)) :
    let u := clusterOrderEmb hkn p.2.1 r ⟨j.val + 1, by omega⟩
    have hu_ge : k ≤ u.val :=
      clusterOrderEmb_pos_ge_k hkn p.2.1 r ⟨j.val + 1, by omega⟩ (Nat.succ_pos _)
    (assemble hkn p ⟨u.val - 1, by omega⟩).val =
      (clusterOrderEmb hkn p.2.1 r ⟨(p.2.2 r j).val, by omega⟩).val := by
  intro u hu_ge
  let i : Fin (n - 1) := ⟨u.val - 1, by omega⟩
  have hik : ¬ (i.val < k - 1) := by dsimp [i]; omega
  have hi1 : i.val + 1 = u.val := by dsimp [i]; omega
  have hu_mem : u ∈ clusterFinset p.2.1 r := Finset.orderEmbOfFin_mem _ _ _
  have hcr : p.2.1 ⟨u.val - k, by omega⟩ = r := by
    rw [mem_clusterFinset_iff, labelOf_ge _ _ (by omega)] at hu_mem
    exact hu_mem
  have hstep := headCluster_step_eq hkn p.2.1 r j
  dsimp only at hstep
  dsimp only [assemble]
  rw [dif_neg hik]
  have h_eq_r : r = p.2.1 ⟨i.val + 1 - k, by omega⟩ :=
    ((congrArg p.2.1 (Fin.ext (by dsimp [i]; omega))).trans hcr).symm
  have hgen : ∀ (L : ℕ) (hLn : L ≤ n) (r' : Fin k),
      L = u.val → r = r' →
      ∀ (hpos' : 1 ≤ (headClusterFinset p.2.1 L hLn r').card)
        (hlt' : (headClusterFinset p.2.1 L hLn r').card < clusterSize p.2.1 r'),
      ((headClusterFinset p.2.1 L hLn r').orderEmbOfFin
        (by omega : (headClusterFinset p.2.1 L hLn r').card =
          ((headClusterFinset p.2.1 L hLn r').card - 1) + 1)
        (p.2.2 r' ⟨(headClusterFinset p.2.1 L hLn r').card - 1, by omega⟩)).val =
        (clusterOrderEmb hkn p.2.1 r ⟨(p.2.2 r j).val, by omega⟩).val := by
    intro L hLn r' hLu hr'
    subst hLu
    subst hr'
    intro hpos' hlt'
    obtain ⟨hP_card, hP_val⟩ := hstep
    have hcard_u : (headClusterFinset p.2.1 u.val hLn r).card = j.val + 1 := hP_card
    have hidx : (⟨(headClusterFinset p.2.1 u.val hLn r).card - 1, by omega⟩ :
        Fin (clusterSize p.2.1 r - 1)) = j :=
      Fin.ext (by change (headClusterFinset p.2.1 u.val hLn r).card - 1 = j.val; omega)
    have hval := hP_val hcard_u ⟨(p.2.2 r j).val, by omega⟩
    rw [← hval]
    apply congrArg (Fin.val (n := u.val))
    exact orderEmbOfFin_eq_of_val_eq (headClusterFinset p.2.1 u.val hLn r) _ hcard_u _ _
      (congrArg (fun x => (p.2.2 r x).val) hidx)
  exact hgen (i.val + 1) (by omega) (p.2.1 ⟨i.val + 1 - k, by omega⟩) hi1 h_eq_r
    (headClusterFinset_pos p.2.1 (by omega) (by omega) _)
    (headClusterFinset_lt_clusterSize hkn p.2.1 i hik)

private lemma assemble_injective {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Function.Injective (assemble hkn) := by
  rintro ⟨seed₁, c₁, int₁⟩ ⟨seed₂, c₂, int₂⟩ heq
  have hc : c₁ = c₂ := by
    funext t
    have hv := congrArg (fun a => rootCluster hk a ⟨k + t.val, by omega⟩) heq
    rw [rootCluster_assemble hk hkn, rootCluster_assemble hk hkn] at hv
    have hge : ¬ (k + t.val < k) := by omega
    rw [labelOf_ge _ _ hge, labelOf_ge _ _ hge] at hv
    have ht : (⟨k + t.val - k, by omega⟩ : Fin (n - k)) = t := Fin.ext (by dsimp; omega)
    rwa [ht] at hv
  subst hc
  have hseed : seed₁ = seed₂ := by
    funext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    dsimp only [assemble] at hi
    rw [dif_pos i.isLt, dif_pos i.isLt] at hi
    exact hi
  subst hseed
  congr 2
  funext r j
  let u := clusterOrderEmb hkn c₁ r ⟨j.val + 1, by omega⟩
  have hu_ge : k ≤ u.val :=
    clusterOrderEmb_pos_ge_k hkn c₁ r ⟨j.val + 1, by omega⟩ (Nat.succ_pos _)
  have hi := congrArg Fin.val (congrFun heq ⟨u.val - 1, by omega⟩)
  have h1 := assemble_val_at_cluster_step hk hkn ⟨seed₁, c₁, int₁⟩ r j
  have h2 := assemble_val_at_cluster_step hk hkn ⟨seed₁, c₁, int₂⟩ r j
  dsimp only at h1 h2
  rw [h1, h2] at hi
  have hinj := (clusterOrderEmb hkn c₁ r).injective (Fin.ext hi)
  exact Fin.ext (by simpa using congrArg Fin.val hinj)

private lemma card_params_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card (Params k n) = Fintype.card (AttachmentChoices n) := by
  rw [Fintype.card_prod, Fintype.card_sigma, card_attachmentChoices k, card_attachmentChoices n]
  have hinner : ∀ c : Fin (n - k) → Fin k,
      Fintype.card ((r : Fin k) → AttachmentChoices (clusterSize c r)) = prodFact c := by
    intro c
    rw [Fintype.card_pi]
    unfold prodFact clusterSize
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [card_attachmentChoices]
    simp
  simp only [hinner]
  have h := factorial_mul_sum_prodFact k (n - k) hk
  have hkM : k + (n - k) - 1 = n - 1 := by omega
  rwa [hkM] at h

private noncomputable def paramsEquiv {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Params k n ≃ AttachmentChoices n :=
  Equiv.ofBijective (assemble hkn)
    ((Fintype.bijective_iff_injective_and_card (assemble hkn)).mpr
      ⟨assemble_injective hk hkn, card_params_eq hk hkn⟩)

private lemma childOf_clusterOrderEmb_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Params k n) (r : Fin k) (x y : Fin (clusterSize p.2.1 r)) :
    ChildOf (assemble hkn p)
        (clusterOrderEmb hkn p.2.1 r x) (clusterOrderEmb hkn p.2.1 r y) ↔
      ChildOf (p.2.2 r) x y := by
  rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
  · let z₀ : Fin (clusterSize p.2.1 r) := ⟨0, Nat.zero_lt_succ _⟩
    have hx_eq : x = z₀ := Fin.ext hx0
    rw [hx_eq]
    constructor
    · rintro ⟨i, hu, hv⟩
      have hlt : (clusterOrderEmb hkn p.2.1 r y).val < (clusterOrderEmb hkn p.2.1 r z₀).val := by
        have hi_lt : (assemble hkn p i).val < i.val + 1 := (assemble hkn p i).isLt
        omega
      have hle : clusterOrderEmb hkn p.2.1 r z₀ ≤ clusterOrderEmb hkn p.2.1 r y :=
        (clusterOrderEmb hkn p.2.1 r).map_rel_iff.mpr (Nat.zero_le y.val)
      exact absurd hlt (not_lt_of_ge hle)
    · rintro ⟨j, hj, _⟩
      dsimp [z₀] at hj
      omega
  · let j : Fin (clusterSize p.2.1 r - 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
    let x₁ : Fin (clusterSize p.2.1 r) := ⟨j.val + 1, by omega⟩
    have hxj : x = x₁ := Fin.ext (by dsimp [x₁, j]; omega)
    rw [hxj]
    let u := clusterOrderEmb hkn p.2.1 r x₁
    have hu_ge : k ≤ u.val := clusterOrderEmb_pos_ge_k hkn p.2.1 r x₁ (Nat.succ_pos _)
    have hval := assemble_val_at_cluster_step hk hkn p r j
    dsimp only at hval
    have hu_lt : u.val - 1 < n - 1 := by have := u.isLt; omega
    constructor
    · rintro ⟨i, hu_eq, hv_eq⟩
      have hi_eq : i = ⟨u.val - 1, hu_lt⟩ := Fin.ext (by change i.val = u.val - 1; omega)
      rw [hi_eq, hval] at hv_eq
      have hy_eq := (clusterOrderEmb hkn p.2.1 r).injective (Fin.ext hv_eq)
      exact ⟨j, rfl, congrArg Fin.val hy_eq⟩
    · rintro ⟨j', hj', hy'⟩
      have hjj' : j' = j := Fin.ext (by dsimp [x₁] at hj'; omega)
      subst hjj'
      refine ⟨⟨u.val - 1, hu_lt⟩, by change u.val = (u.val - 1) + 1; omega, ?_⟩
      rw [hval]
      have hy_fin : y = ⟨(p.2.2 r j).val, by omega⟩ := Fin.ext hy'
      rw [hy_fin]

private lemma adjacent_clusterOrderEmb_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Params k n) (r : Fin k) (x y : Fin (clusterSize p.2.1 r)) :
    Adjacent (assemble hkn p)
        (clusterOrderEmb hkn p.2.1 r x) (clusterOrderEmb hkn p.2.1 r y) ↔
      Adjacent (p.2.2 r) x y := by
  simp only [Adjacent, childOf_clusterOrderEmb_iff hk hkn]

private lemma hasCommonSubtree_of_cluster {k n m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p₁ p₂ : Params k n) (r : Fin k)
    (hm₁ : m ≤ clusterSize p₁.2.1 r) (hm₂ : m ≤ clusterSize p₂.2.1 r)
    {size : ℕ}
    (h : HasCommonSubtree (restrictChoices hm₁ (p₁.2.2 r)) (restrictChoices hm₂ (p₂.2.2 r)) size) :
    HasCommonSubtree (assemble hkn p₁) (assemble hkn p₂) size := by
  obtain ⟨T, hconn, hacyc, left, right, hl, hr⟩ := hasCommonSubtree_lift_restrict hm₁ hm₂ h
  refine ⟨T, hconn, hacyc,
    left.trans (clusterOrderEmb hkn p₁.2.1 r).toEmbedding,
    right.trans (clusterOrderEmb hkn p₂.2.1 r).toEmbedding, ?_, ?_⟩
  · intro i j
    exact (hl i j).trans (adjacent_clusterOrderEmb_iff hk hkn p₁ r (left i) (left j)).symm
  · intro i j
    exact (hr i j).trans (adjacent_clusterOrderEmb_iff hk hkn p₂ r (right i) (right j)).symm

-- ============================================================================
-- Section 5: Size-Bad and Conditional Amplification Bounds
-- ============================================================================

private def SizeBad {k n : ℕ} (m : ℕ) (p : Params k n) : Prop :=
  ∃ r : Fin k, clusterSize p.2.1 r < m

private lemma card_sizeBad_le {k n m : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) :
    (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card ≤
      k * (k - 1) * (m - 1) * (n - 2).factorial := by
  have hcov : Finset.univ.filter (SizeBad (k := k) (n := n) m) ⊆
      Finset.univ.biUnion (fun r : Fin k =>
        Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨r, hr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hr⟩⟩
  have hsingle : ∀ r : Fin k,
      (Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m)).card ≤
        (m - 1) * ((k - 1) * (n - 2).factorial) := by
    intro r
    have hrew : (Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m)).card =
        (k - 1).factorial *
          ∑ d ∈ Finset.range (m - 1), fiberFactSum r (n - k) d := by
      have hprod_eq : Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m) =
          (Finset.univ : Finset (AttachmentChoices k)) ×ˢ
            Finset.univ.filter
              (fun q : Σ c : Fin (n - k) → Fin k, (r' : Fin k) → AttachmentChoices (clusterSize c r') =>
                countVal q.1 r < m - 1) := by
        ext ⟨s, c, intf⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        change countVal c r + 1 < m ↔ countVal c r < m - 1
        omega
      rw [hprod_eq, Finset.card_product, Finset.card_univ, card_attachmentChoices k]
      congr 1
      have hpart : Finset.univ.filter
          (fun q : Σ c : Fin (n - k) → Fin k, (r' : Fin k) → AttachmentChoices (clusterSize c r') =>
            countVal q.1 r < m - 1) =
          (Finset.range (m - 1)).biUnion (fun d =>
            (Finset.univ.filter (fun c : Fin (n - k) → Fin k => countVal c r = d)).sigma
              fun _ => Finset.univ) := by
        ext ⟨c, intf⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_sigma, and_true]
        exact ⟨fun h => ⟨countVal c r, h, rfl⟩, fun ⟨d, hd, hcd⟩ => hcd ▸ hd⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m - 1))) (fun d =>
          (Finset.univ.filter (fun c : Fin (n - k) → Fin k => countVal c r = d)).sigma
            fun c => (Finset.univ : Finset ((r' : Fin k) → AttachmentChoices (clusterSize c r')))) := by
        intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨c, intf⟩ h1 h2
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_sigma]
      unfold fiberFactSum
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_univ, Fintype.card_pi]
      unfold prodFact clusterSize
      refine Finset.prod_congr rfl fun r' _ => ?_
      rw [card_attachmentChoices]
      simp
    rw [hrew, Finset.mul_sum]
    have hsum_le : ∑ d ∈ Finset.range (m - 1), (k - 1).factorial * fiberFactSum r (n - k) d ≤
        ∑ _d ∈ Finset.range (m - 1), (k - 1) * (n - 2).factorial := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hb := factorial_mul_fiberFactSum_le hk r (n - k) d
      have hnk : n - k + k - 2 = n - 2 := by omega
      rwa [hnk] at hb
    simpa using hsum_le
  calc
    (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card
      ≤ (Finset.univ.biUnion (fun r : Fin k =>
          Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ r : Fin k,
          (Finset.univ.filter (fun p : Params k n => clusterSize p.2.1 r < m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin k, (m - 1) * ((k - 1) * (n - 2).factorial) :=
        Finset.sum_le_sum fun r _ => hsingle r
    _ = k * (k - 1) * (m - 1) * (n - 2).factorial := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private def AllBig {k n : ℕ} (m : ℕ) (c₁ c₂ : Fin (n - k) → Fin k) : Prop :=
  (∀ r : Fin k, m ≤ clusterSize c₁ r) ∧ (∀ r : Fin k, m ≤ clusterSize c₂ r)

private abbrev FiberRest (k n m : ℕ) (c₁ c₂ : Fin (n - k) → Fin k) :=
  AttachmentChoices k × AttachmentChoices k ×
    ((r : Fin k) → TailChoices m (clusterSize c₁ r)) ×
    ((r : Fin k) → TailChoices m (clusterSize c₂ r))

private def fiberEquiv {k n m : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ : Fin (n - k) → Fin k} (hc : AllBig m c₁ c₂) :
    ((AttachmentChoices k × ((r : Fin k) → AttachmentChoices (clusterSize c₁ r))) ×
      (AttachmentChoices k × ((r : Fin k) → AttachmentChoices (clusterSize c₂ r)))) ≃
      (Fin k → AttachmentChoices m × AttachmentChoices m) × FiberRest k n m c₁ c₂ where
  toFun q :=
    (fun r => (restrictChoices (hc.1 r) (q.1.2 r), restrictChoices (hc.2 r) (q.2.2 r)),
      (q.1.1, q.2.1,
        fun r => (splitChoices hm (hc.1 r) (q.1.2 r)).2,
        fun r => (splitChoices hm (hc.2 r) (q.2.2 r)).2))
  invFun z :=
    ((z.2.1, fun r => (splitChoices hm (hc.1 r)).symm ((z.1 r).1, z.2.2.2.1 r)),
      (z.2.2.1, fun r => (splitChoices hm (hc.2 r)).symm ((z.1 r).2, z.2.2.2.2 r)))
  left_inv q := by
    rcases q with ⟨⟨s₁, f₁⟩, ⟨s₂, f₂⟩⟩
    dsimp only
    congr 2
    · funext r
      exact (splitChoices hm (hc.1 r)).symm_apply_apply (f₁ r)
    · funext r
      exact (splitChoices hm (hc.2 r)).symm_apply_apply (f₂ r)
  right_inv z := by
    rcases z with ⟨pref, s₁, s₂, t₁, t₂⟩
    dsimp only
    have h1 : ∀ r, splitChoices hm (hc.1 r)
        ((splitChoices hm (hc.1 r)).symm ((pref r).1, t₁ r)) = ((pref r).1, t₁ r) :=
      fun r => (splitChoices hm (hc.1 r)).apply_symm_apply _
    have h2 : ∀ r, splitChoices hm (hc.2 r)
        ((splitChoices hm (hc.2 r)).symm ((pref r).2, t₂ r)) = ((pref r).2, t₂ r) :=
      fun r => (splitChoices hm (hc.2 r)).apply_symm_apply _
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
    · funext r
      have h1_fst := congrArg Prod.fst (h1 r)
      have h2_fst := congrArg Prod.fst (h2 r)
      dsimp only
      exact Prod.ext h1_fst h2_fst
    · funext r
      exact congrArg Prod.snd (h1 r)
    · funext r
      exact congrArg Prod.snd (h2 r)

private lemma card_allBig_bad_mul_le {k n m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    {x y : ℝ} (hxy : (n : ℝ) ^ x ≤ (m : ℝ) ^ y) :
    (Fintype.card (AttachmentChoices m × AttachmentChoices m)) ^ k *
      (Finset.univ.filter (fun pq : Params k n × Params k n =>
        AllBig m pq.1.2.1 pq.2.2.1 ∧
          BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card ≤
      (Finset.univ.filter (BadPair m y)).card ^ k *
        Fintype.card (Params k n × Params k n) := by
  let M_pair := Fintype.card (AttachmentChoices m × AttachmentChoices m)
  let b_m := (Finset.univ.filter (BadPair m y)).card
  let C_good := Finset.univ.filter
    (fun cc : (Fin (n - k) → Fin k) × (Fin (n - k) → Fin k) => AllBig m cc.1 cc.2)
  let Fib (cc : (Fin (n - k) → Fin k) × (Fin (n - k) → Fin k)) :=
    (AttachmentChoices k × ((r : Fin k) → AttachmentChoices (clusterSize cc.1 r))) ×
      (AttachmentChoices k × ((r : Fin k) → AttachmentChoices (clusterSize cc.2 r)))
  let mkPQ (cc : (Fin (n - k) → Fin k) × (Fin (n - k) → Fin k)) :
      Fib cc ↪ Params k n × Params k n :=
    ⟨fun q => ((q.1.1, ⟨cc.1, q.1.2⟩), (q.2.1, ⟨cc.2, q.2.2⟩)),
      fun q₁ q₂ h => by
        rcases q₁ with ⟨⟨s₁, f₁⟩, ⟨s₂, f₂⟩⟩
        rcases q₂ with ⟨⟨s₁', f₁'⟩, ⟨s₂', f₂'⟩⟩
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        have hs₁ : s₁ = s₁' := congrArg Prod.fst h1
        have hs₂ : s₂ = s₂' := congrArg Prod.fst h2
        subst hs₁ hs₂
        have hf₁ : f₁ = f₁' := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h1)).2
        have hf₂ : f₂ = f₂' := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h2)).2
        subst hf₁ hf₂
        rfl⟩
  let BadFib (cc : (Fin (n - k) → Fin k) × (Fin (n - k) → Fin k)) : Finset (Fib cc) :=
    Finset.univ.filter (fun q : Fib cc =>
      BadPair n x (assemble hkn (mkPQ cc q).1, assemble hkn (mkPQ cc q).2))
  have hpart_bad : Finset.univ.filter (fun pq : Params k n × Params k n =>
      AllBig m pq.1.2.1 pq.2.2.1 ∧ BadPair n x (assemble hkn pq.1, assemble hkn pq.2)) =
      C_good.biUnion (fun cc => (BadFib cc).map (mkPQ cc)) := by
    ext ⟨⟨s₁, c₁, f₁⟩, ⟨s₂, c₂, f₂⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, C_good,
      Finset.mem_map, BadFib, mkPQ]
    constructor
    · rintro ⟨hall, hbad⟩
      exact ⟨(c₁, c₂), hall, ((s₁, f₁), (s₂, f₂)), hbad, rfl⟩
    · rintro ⟨⟨c₁', c₂'⟩, hall, ⟨⟨s₁', f₁'⟩, ⟨s₂', f₂'⟩⟩, hbad, heq⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hc₁ : c₁' = c₁ := (Sigma.mk.inj (congrArg Prod.snd h1)).1
      have hc₂ : c₂' = c₂ := (Sigma.mk.inj (congrArg Prod.snd h2)).1
      subst hc₁ hc₂
      have hs₁ : s₁' = s₁ := congrArg Prod.fst h1
      have hs₂ : s₂' = s₂ := congrArg Prod.fst h2
      have hf₁ : f₁' = f₁ := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h1)).2
      have hf₂ : f₂' = f₂ := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h2)).2
      subst hs₁ hs₂ hf₁ hf₂
      exact ⟨hall, hbad⟩
  have hdisj_all : Set.PairwiseDisjoint (↑C_good)
      (fun cc => (Finset.univ : Finset (Fib cc)).map (mkPQ cc)) := by
    intro cc₁ _ cc₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro pq h1 h2
    rcases Finset.mem_map.mp h1 with ⟨q₁, _, heq₁⟩
    rcases Finset.mem_map.mp h2 with ⟨q₂, _, heq₂⟩
    have hc₁ : cc₁.1 = pq.1.2.1 := by rw [← heq₁]; rfl
    have hc₂ : cc₁.2 = pq.2.2.1 := by rw [← heq₁]; rfl
    have hd₁ : cc₂.1 = pq.1.2.1 := by rw [← heq₂]; rfl
    have hd₂ : cc₂.2 = pq.2.2.1 := by rw [← heq₂]; rfl
    exact hne (Prod.ext (hc₁.trans hd₁.symm) (hc₂.trans hd₂.symm))
  have hdisj_bad : Set.PairwiseDisjoint (↑C_good) (fun cc => (BadFib cc).map (mkPQ cc)) := by
    intro cc₁ h₁ cc₂ h₂ hne
    exact (hdisj_all h₁ h₂ hne).mono
      (Finset.map_subset_map.mpr (Finset.filter_subset _ _))
      (Finset.map_subset_map.mpr (Finset.filter_subset _ _))
  have hfib_bound : ∀ cc ∈ C_good,
      M_pair ^ k * (BadFib cc).card ≤ b_m ^ k * Fintype.card (Fib cc) := by
    intro cc hcc
    have hall : AllBig m cc.1 cc.2 := (Finset.mem_filter.mp hcc).2
    let e := fiberEquiv hm hall
    let B_pi : Finset (Fin k → AttachmentChoices m × AttachmentChoices m) :=
      Fintype.piFinset (fun _ : Fin k => Finset.univ.filter (BadPair m y))
    have hsub : (BadFib cc).map e.toEmbedding ⊆ B_pi ×ˢ Finset.univ := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨q, hq, rfl⟩
      have hbad : BadPair n x (assemble hkn (mkPQ cc q).1, assemble hkn (mkPQ cc q).2) :=
        (Finset.mem_filter.mp hq).2
      rw [Finset.mem_product]
      refine ⟨Fintype.mem_piFinset.mpr fun r => ?_, Finset.mem_univ _⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hgood => hbad ?_⟩
      obtain ⟨size, hsize, htree⟩ := hgood
      exact ⟨size, hxy.trans hsize,
        hasCommonSubtree_of_cluster hk hkn (mkPQ cc q).1 (mkPQ cc q).2 r (hall.1 r) (hall.2 r) htree⟩
    have hbad_le : (BadFib cc).card ≤ b_m ^ k * Fintype.card (FiberRest k n m cc.1 cc.2) := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_product, Fintype.card_piFinset] at h1
      simpa [b_m] using h1
    have htot : Fintype.card (Fib cc) = M_pair ^ k * Fintype.card (FiberRest k n m cc.1 cc.2) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [htot]
    calc
      M_pair ^ k * (BadFib cc).card
        ≤ M_pair ^ k * (b_m ^ k * Fintype.card (FiberRest k n m cc.1 cc.2)) :=
          Nat.mul_le_mul_left _ hbad_le
      _ = b_m ^ k * (M_pair ^ k * Fintype.card (FiberRest k n m cc.1 cc.2)) := by ring
  have hsum_all_le : ∑ cc ∈ C_good, Fintype.card (Fib cc) ≤ Fintype.card (Params k n × Params k n) := by
    have h1 : ∑ cc ∈ C_good, Fintype.card (Fib cc) =
        (C_good.biUnion (fun cc => (Finset.univ : Finset (Fib cc)).map (mkPQ cc))).card := by
      rw [Finset.card_biUnion hdisj_all]
      refine Finset.sum_congr rfl fun cc _ => ?_
      rw [Finset.card_map, Finset.card_univ]
    rw [h1]
    exact Finset.card_le_univ _
  rw [hpart_bad, Finset.card_biUnion hdisj_bad]
  simp only [Finset.card_map]
  rw [Finset.mul_sum]
  calc
    ∑ cc ∈ C_good, M_pair ^ k * (BadFib cc).card
      ≤ ∑ cc ∈ C_good, b_m ^ k * Fintype.card (Fib cc) := Finset.sum_le_sum hfib_bound
    _ = b_m ^ k * ∑ cc ∈ C_good, Fintype.card (Fib cc) := (Finset.mul_sum _ _ _).symm
    _ ≤ b_m ^ k * Fintype.card (Params k n × Params k n) := Nat.mul_le_mul_left _ hsum_all_le

-- ============================================================================
-- Section 6: Final Assembly of H2
-- ============================================================================

theorem prove_H2 : OMA.R_arxiv_2609_30098_R1.H2 := by
  intro n m k hn hk1 hkn hm1 hmn x y hxy
  have hPn := prob_bounds n x
  have hPm := prob_bounds m y
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_nonneg : 0 ≤ (1 - probabilityOfLargeSubtree m y) ^ k :=
    pow_nonneg (by linarith [hPm.2]) k
  by_cases htriv : 1 ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) / ((n : ℝ) - 1)
  · linarith [hPn.1]
  · rcases eq_or_lt_of_le hk1 with rfl | hk2_lt
    · have hk1_bound := k_eq_one_bound hm1 hmn hxy
      have herr_nonneg : 0 ≤ 2 * ((1 : ℕ) : ℝ) ^ 2 * (m : ℝ) / ((n : ℝ) - 1) := by positivity
      rw [pow_one]
      linarith
    · have hk2 : 2 ≤ k := hk2_lt
      let P_tot := Fintype.card (Params k n)
      let N_pair := Fintype.card (AttachmentChoices n × AttachmentChoices n)
      let M_pair := Fintype.card (AttachmentChoices m × AttachmentChoices m)
      have hP_tot_eq : P_tot = (n - 1).factorial := by
        dsimp [P_tot]
        rw [card_params_eq hk1 hkn, card_attachmentChoices]
      have hN_pair_eq : Fintype.card (Params k n × Params k n) = N_pair :=
        Fintype.card_congr ((paramsEquiv hk1 hkn).prodCongr (paramsEquiv hk1 hkn))
      have hev : (Finset.univ.filter (BadPair n x)).card =
          (Finset.univ.filter (fun pq : Params k n × Params k n =>
            BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card := by
        let e2 := (paramsEquiv hk1 hkn).prodCongr (paramsEquiv hk1 hkn)
        have hmap : Finset.univ.filter (BadPair n x) =
            (Finset.univ.filter (fun pq : Params k n × Params k n =>
              BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).map e2.toEmbedding := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · intro hw
            refine ⟨e2.symm w, ?_, e2.apply_symm_apply w⟩
            have hws : (assemble hkn (e2.symm w).1, assemble hkn (e2.symm w).2) = w :=
              e2.apply_symm_apply w
            rwa [hws]
          · rintro ⟨pq, hpq, rfl⟩
            exact hpq
        rw [hmap, Finset.card_map]
      have hsplit_union : Finset.univ.filter (fun pq : Params k n × Params k n =>
          BadPair n x (assemble hkn pq.1, assemble hkn pq.2)) ⊆
          (Finset.univ.filter (SizeBad (k := k) (n := n) m) ×ˢ Finset.univ) ∪
            (Finset.univ ×ˢ Finset.univ.filter (SizeBad (k := k) (n := n) m)) ∪
            Finset.univ.filter (fun pq : Params k n × Params k n =>
              AllBig m pq.1.2.1 pq.2.2.1 ∧ BadPair n x (assemble hkn pq.1, assemble hkn pq.2)) := by
        intro pq hpq
        have hbad := (Finset.mem_filter.mp hpq).2
        by_cases hall : AllBig m pq.1.2.1 pq.2.2.1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall, hbad⟩)
        · apply Finset.mem_union_left
          unfold AllBig at hall
          rw [not_and_or] at hall
          rcases hall with h1 | h2
          · push Not at h1
            exact Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩)
          · push Not at h2
            exact Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
      have hbad_split_card : (Finset.univ.filter (BadPair n x)).card ≤
          2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot +
            (Finset.univ.filter (fun pq : Params k n × Params k n =>
              AllBig m pq.1.2.1 pq.2.2.1 ∧ BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card := by
        rw [hev]
        have h1 := Finset.card_le_card hsplit_union
        have h2 := Finset.card_union_le
          ((Finset.univ.filter (SizeBad (k := k) (n := n) m) ×ˢ (Finset.univ : Finset (Params k n))) ∪
            ((Finset.univ : Finset (Params k n)) ×ˢ Finset.univ.filter (SizeBad (k := k) (n := n) m)))
          (Finset.univ.filter (fun pq : Params k n × Params k n =>
            AllBig m pq.1.2.1 pq.2.2.1 ∧ BadPair n x (assemble hkn pq.1, assemble hkn pq.2)))
        have h3 := Finset.card_union_le
          (Finset.univ.filter (SizeBad (k := k) (n := n) m) ×ˢ (Finset.univ : Finset (Params k n)))
          ((Finset.univ : Finset (Params k n)) ×ˢ Finset.univ.filter (SizeBad (k := k) (n := n) m))
        simp only [Finset.card_product, Finset.card_univ] at h3
        change _ at h3
        have hcomm : P_tot * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card =
            (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot := Nat.mul_comm _ _
        have hmul2 : 2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot =
            (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot +
              (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot := by ring
        linarith
      have hsize_nat : (n - 1) * (2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot) ≤
          2 * k ^ 2 * m * N_pair := by
        have hsb := card_sizeBad_le hn hk2 hkn hm1
        have hn_fac : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hN_prod : N_pair = P_tot * P_tot := by
          rw [← hN_pair_eq, Fintype.card_prod]
        have hkm_le : k * (k - 1) * (m - 1) ≤ k ^ 2 * m := by
          have hk_le : k - 1 ≤ k := Nat.sub_le k 1
          have hm_le : m - 1 ≤ m := Nat.sub_le m 1
          calc
            k * (k - 1) * (m - 1) ≤ k * k * m :=
              Nat.mul_le_mul (Nat.mul_le_mul_left k hk_le) hm_le
            _ = k ^ 2 * m := by ring
        calc
          (n - 1) * (2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot)
            = 2 * ((Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * (n - 1) * P_tot) := by ring
          _ ≤ 2 * ((k * (k - 1) * (m - 1) * (n - 2).factorial) * (n - 1) * P_tot) := by
              gcongr
          _ = 2 * (k * (k - 1) * (m - 1)) * ((n - 1) * (n - 2).factorial * P_tot) := by ring
          _ = 2 * (k * (k - 1) * (m - 1)) * N_pair := by rw [hn_fac, ← hP_tot_eq, hN_prod]
          _ ≤ 2 * (k ^ 2 * m) * N_pair :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkm_le)
          _ = 2 * k ^ 2 * m * N_pair := by ring
      have hN_pos : (0 : ℝ) < (N_pair : ℝ) := by
        dsimp [N_pair]
        have : Nonempty (AttachmentChoices n) := ⟨fun i => ⟨0, by omega⟩⟩
        exact_mod_cast Fintype.card_pos
      have hM_pos : (0 : ℝ) < (M_pair : ℝ) := by
        dsimp [M_pair]
        have : Nonempty (AttachmentChoices m) := ⟨fun i => ⟨0, by omega⟩⟩
        exact_mod_cast Fintype.card_pos
      have hterm1 : ((2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot : ℕ) : ℝ) /
          (N_pair : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) / ((n : ℝ) - 1) := by
        rw [div_le_div_iff₀ hN_pos hn1_pos]
        have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hcast : ((n - 1 : ℕ) : ℝ) *
            ((2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot : ℕ) : ℝ) ≤
            (2 : ℝ) * (k : ℝ) ^ 2 * (m : ℝ) * (N_pair : ℝ) := by
          exact_mod_cast hsize_nat
        rw [hn1_cast] at hcast
        linarith
      have hcond_nat := card_allBig_bad_mul_le hk1 hkn hm1 hxy
      rw [hN_pair_eq] at hcond_nat
      have hterm2 : (((Finset.univ.filter (fun pq : Params k n × Params k n =>
          AllBig m pq.1.2.1 pq.2.2.1 ∧
            BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card : ℕ) : ℝ) / (N_pair : ℝ) ≤
          (1 - probabilityOfLargeSubtree m y) ^ k := by
        rw [one_sub_prob_eq_bad_div m y, div_pow]
        change _ / (N_pair : ℝ) ≤ _ / (M_pair : ℝ) ^ k
        rw [div_le_div_iff₀ hN_pos (pow_pos hM_pos k)]
        have hcast : (M_pair : ℝ) ^ k *
            (((Finset.univ.filter (fun pq : Params k n × Params k n =>
              AllBig m pq.1.2.1 pq.2.2.1 ∧
                BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card : ℕ) : ℝ) ≤
            ((Finset.univ.filter (BadPair m y)).card : ℝ) ^ k * (N_pair : ℝ) := by
          exact_mod_cast hcond_nat
        linarith
      rw [one_sub_prob_eq_bad_div n x]
      change ((Finset.univ.filter (BadPair n x)).card : ℝ) / (N_pair : ℝ) ≤ _
      have hsplit_real : ((Finset.univ.filter (BadPair n x)).card : ℝ) / (N_pair : ℝ) ≤
          ((2 * (Finset.univ.filter (SizeBad (k := k) (n := n) m)).card * P_tot : ℕ) : ℝ) / (N_pair : ℝ) +
            (((Finset.univ.filter (fun pq : Params k n × Params k n =>
              AllBig m pq.1.2.1 pq.2.2.1 ∧
                BadPair n x (assemble hkn pq.1, assemble hkn pq.2))).card : ℕ) : ℝ) / (N_pair : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hN_pos.le
        exact_mod_cast hbad_split_card
      linarith

end OMA.Step_arxiv_2609_30098_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_30098_R1.H2 :=
  OMA.Step_arxiv_2609_30098_R1_H2.prove_H2
