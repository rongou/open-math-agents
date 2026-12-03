import OMAStatements.S_arxiv_1911_11038
import Mathlib

namespace StrictPartitionBounds

open Finset
open scoped BigOperators

private def ground (N : ℕ) : Finset ℕ := Icc 1 N

private def top (N x : ℕ) : Finset ℕ := (ground N).filter (x ≤ ·)

private def lower (N x : ℕ) : Finset ℕ := (ground N).filter (· < x)

private def subpart (A μ : Finset ℕ) : Prop :=
  ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card

private noncomputable def good (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) := by
  classical exact (ground N).powerset.filter (subpart A)

private noncomputable def bad (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) := by
  classical exact (ground N).powerset.filter (fun μ => ¬ subpart A μ)

private noncomputable def event (N x i : ℕ) : Finset (Finset ℕ) := by
  classical exact (ground N).powerset.filter (fun μ => ((top N x) \ μ).card < i)

private lemma good_bad (N : ℕ) (A : Finset ℕ) :
    (bad N A).card + (good N A).card = 2 ^ N := by
  classical
  rw [show 2^N = ((ground N).powerset).card by simp [ground]]
  rw [add_comm]
  exact card_filter_add_card_filter_not _

private lemma ncard_good (N : ℕ) (A : Finset ℕ) :
    {μ : Finset ℕ | μ ⊆ Icc 1 N ∧ subpart A μ}.ncard = (good N A).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr
  ext μ
  simp [good, ground]

private lemma top_filter_sdiff (N x : ℕ) (A : Finset ℕ) :
    ((ground N \ A).filter (x ≤ ·)) = top N x \ A := by
  ext y
  simp only [top, mem_filter, mem_sdiff]
  aesop

private lemma threshold_violation {N : ℕ} {A μ : Finset ℕ}
    (hA : A ⊆ ground N) (hμ : μ ⊆ ground N) {x : ℕ}
    (h : (A.filter (x ≤ ·)).card < (μ.filter (x ≤ ·)).card) :
    ((top N x) \ μ).card < (((ground N) \ A).filter (x ≤ ·)).card := by
  have hf (B : Finset ℕ) (hB : B ⊆ ground N) : B.filter (x ≤ ·) ⊆ top N x :=
    filter_subset_filter _ hB
  have ho (B : Finset ℕ) : top N x \ B.filter (x ≤ ·) = top N x \ B := by
    ext y
    simp only [top,mem_sdiff,mem_filter]
    constructor
    · intro h
      exact ⟨h.1, fun hb => h.2 ⟨hb,h.1.2⟩⟩
    · intro h
      exact ⟨h.1, fun hh => h.2 hh.1⟩
  have hAc := card_sdiff_add_card_eq_card (hf A hA)
  have hμc := card_sdiff_add_card_eq_card (hf μ hμ)
  rw [ho] at hAc hμc
  rw [top_filter_sdiff]
  omega

private lemma bad_subset_events {N : ℕ} {A : Finset ℕ} (hA : A ⊆ ground N) :
    bad N A ⊆ ((ground N) \ A).biUnion (fun y =>
      event N y ((((ground N) \ A).filter (y ≤ ·)).card)) := by
  classical
  intro μ hm
  have hspec : μ ⊆ ground N ∧ ¬ subpart A μ := by simpa [bad] using hm
  obtain ⟨x,hx,hviol⟩ : ∃ x ∈ μ, (A.filter (x ≤ ·)).card < (μ.filter (x ≤ ·)).card := by
    simpa [subpart, not_le] using hspec.2
  let T := ((ground N) \ A).filter (x ≤ ·)
  have hT : ((top N x) \ μ).card < T.card := threshold_violation hA hspec.1 hviol
  have hne : T.Nonempty := card_pos.mp (by omega)
  let y := T.min' hne
  have hy : y ∈ T := min'_mem _ _
  have hyx : x ≤ y := (mem_filter.mp hy).2
  have hyeq : T = (((ground N) \ A).filter (y ≤ ·)) := by
    ext z
    constructor
    · intro hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, min'_le _ _ hz⟩
    · intro hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, hyx.trans (mem_filter.mp hz).2⟩
  have hle : ((top N y) \ μ).card ≤ ((top N x) \ μ).card := by
    apply card_le_card
    simp only [top,subset_iff,mem_filter,mem_sdiff]
    exact fun _ h => ⟨⟨h.1.1, hyx.trans h.1.2⟩, h.2⟩
  rw [mem_biUnion]
  refine ⟨y, (mem_filter.mp hy).1, ?_⟩
  have hybad := hle.trans_lt hT
  rw [hyeq] at hybad
  simpa [event] using And.intro hspec.1 hybad

private lemma lower_eq {N x : ℕ} (hx : x ≤ N) : lower N x = Ico 1 x := by
  ext y
  simp [lower, ground]
  omega

private lemma split_card {N x i : ℕ} (hx : x ≤ N) :
    (event N x i).card ≤ 2^(x-1) *
      (((top N x).powerset).filter (fun F => F.card < i)).card := by
  classical
  let tgt := ((lower N x).powerset) ×ˢ (((top N x).powerset).filter (fun F => F.card < i))
  have hcard : (event N x i).card ≤ tgt.card := by
    apply card_le_card_of_injOn (fun μ => (μ.filter (· < x), (top N x) \ μ))
    · intro μ hμ
      have hm : μ ⊆ ground N ∧ ((top N x) \ μ).card < i := by simpa [event] using hμ
      refine mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ hm.1), ?_⟩
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hm.2⟩
    · intro A hA B hB eq
      have hAs : A ⊆ ground N := (by simpa [event] using hA : A ⊆ ground N ∧ ((top N x) \ A).card < i).1
      have hBs : B ⊆ ground N := (by simpa [event] using hB : B ⊆ ground N ∧ ((top N x) \ B).card < i).1
      have eq1 := congrArg Prod.fst eq
      have eq2 := congrArg Prod.snd eq
      change top N x \ A = top N x \ B at eq2
      ext y
      by_cases hy : y < x
      · have he := congrArg (fun F : Finset ℕ => y ∈ F) eq1
        simpa [hy] using he
      · constructor
        · intro hm
          have ht : y ∈ top N x := mem_filter.mpr ⟨hAs hm, by omega⟩
          have hn : y ∉ (top N x) \ A := fun h => (mem_sdiff.mp h).2 hm
          rw [eq2] at hn
          by_contra hh
          exact hn (mem_sdiff.mpr ⟨ht,hh⟩)
        · intro hm
          have ht : y ∈ top N x := mem_filter.mpr ⟨hBs hm, by omega⟩
          have hn : y ∉ (top N x) \ B := fun h => (mem_sdiff.mp h).2 hm
          rw [← eq2] at hn
          by_contra hh
          exact hn (mem_sdiff.mpr ⟨ht,hh⟩)
  simpa [tgt, lower_eq hx] using hcard

end StrictPartitionBounds

namespace StrictPartitionBounds

open Finset
open scoped BigOperators

private lemma small_subsets_card {N r : ℕ} (hr : r ≤ N) {T : Finset ℕ} (hT : T.card ≤ N) :
    (T.powerset.filter (fun F => F.card < r)).card ≤ (N+1)^(r+1) := by
  classical
  have hincl : T.powerset.filter (fun F => F.card < r) ⊆
      (range r).biUnion (fun k => T.powersetCard k) := by
    intro F hF
    obtain ⟨hs,hc⟩ := mem_filter.mp hF
    exact mem_biUnion.mpr ⟨F.card, mem_range.mpr hc, mem_powersetCard.mpr ⟨mem_powerset.mp hs,rfl⟩⟩
  refine (card_le_card hincl).trans (card_biUnion_le.trans ?_)
  have hbound (j : ℕ) (hj : j ∈ range r) : (T.powersetCard j).card ≤ (N+1)^r := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans <|
      (Nat.pow_le_pow_left (by omega : T.card ≤ N+1) j).trans <|
        Nat.pow_le_pow_right (by omega) (mem_range.mp hj).le
  calc
    _ ≤ ∑ j ∈ range r, (N+1)^r := sum_le_sum hbound
    _ = r*(N+1)^r := by simp
    _ ≤ (N+1)^(r+1) := by
      rw [pow_succ, Nat.mul_comm r]
      exact Nat.mul_le_mul_left _ (by omega)

private lemma singleton_event_le {N x : ℕ} (hx : x ≤ N) :
    (event N x 1).card ≤ 2^(x-1) := by
  have hF : (top N x).powerset.filter (fun F => F.card < 1) ⊆ {∅} := by
    intro F hf
    have hz : F.card = 0 := by
      have h := (mem_filter.mp hf).2
      omega
    simp [card_eq_zero.mp hz]
  have hcard := card_le_card hF
  have hle : ((top N x).powerset.filter (fun F => F.card < 1)).card ≤ 1 := by simpa using hcard
  exact (split_card hx).trans (by simpa using Nat.mul_le_mul_left (2^(x-1)) hle)

private lemma revlex_bad_lower {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    2^(d-1) ≤ (bad N ((ground N).erase d)).card := by
  classical
  have hdl : d ∈ top N d := by simp [top,ground,show 1 ≤ d by omega,hdN]
  have hsub : (lower N d).powerset.card ≤ (bad N ((ground N).erase d)).card := by
    apply card_le_card_of_injOn (fun F => F ∪ top N d)
    · intro F hf
      have hincl : F ⊆ lower N d := by simpa only [SetLike.mem_coe,mem_powerset] using hf
      have hX : F ∪ top N d ⊆ ground N :=
        union_subset (hincl.trans (filter_subset ..)) (filter_subset ..)
      have hm : (F ∪ top N d).filter (d ≤ ·) = top N d := by
        ext z
        simp only [mem_filter,mem_union]
        constructor
        · rintro ⟨hz | hz,hle⟩
          · have := (mem_filter.mp (hincl hz)).2
            omega
          · exact hz
        · intro hz
          exact ⟨Or.inr hz,(mem_filter.mp hz).2⟩
      have hm' : ((ground N).erase d).filter (d ≤ ·) = (top N d).erase d := by
        ext z
        simp [top, and_left_comm, and_comm]
      have hviol : ¬ subpart ((ground N).erase d) (F ∪ top N d) := by
        intro h
        have hh := h d (mem_union_right _ hdl)
        rw [hm,hm',card_erase_of_mem hdl] at hh
        have hpos := card_pos.mpr (show (top N d).Nonempty from ⟨d,hdl⟩)
        omega
      simpa [bad] using And.intro hX hviol
    · intro F hF G hG eq
      change F ∪ top N d = G ∪ top N d at eq
      have hFl : F ⊆ lower N d := by simpa only [SetLike.mem_coe,mem_powerset] using hF
      have hGl : G ⊆ lower N d := by simpa only [SetLike.mem_coe,mem_powerset] using hG
      have inter (T : Finset ℕ) (hT : T ⊆ lower N d) :
          (T ∪ top N d).filter (· < d) = T := by
        ext x
        simp only [mem_filter,mem_union]
        constructor
        · rintro ⟨hx | hx,hlt⟩
          · exact hx
          · have := (mem_filter.mp hx).2
            omega
        · intro hx
          exact ⟨Or.inl hx,(mem_filter.mp (hT hx)).2⟩
      rw [← inter F hFl,← inter G hGl,eq]
  simpa [lower_eq hdN] using hsub

private lemma card_missing_sq {N : ℕ} {M : Finset ℕ} (hM : M ⊆ ground N) :
    M.card^2 ≤ 2 * ∑ x ∈ M, x := by
  let e := M.orderIsoOfFin rfl
  have lowerEntry (i : ℕ) (hi : i < M.card) : i+1 ≤ (e ⟨i,hi⟩).val := by
    induction i with
    | zero =>
      exact (mem_Icc.mp (hM (e ⟨0,hi⟩).property)).1
    | succ i ih =>
      have hi' : i < M.card := by omega
      have hmono := e.strictMono (show (⟨i,hi'⟩ : Fin M.card) < ⟨i+1,hi⟩ by simp)
      have hprev := ih hi'
      change (e ⟨i,hi'⟩).val < (e ⟨i+1,hi⟩).val at hmono
      omega
  have hle : (∑ i : Fin M.card, (i.val+1)) ≤ ∑ i : Fin M.card, (e i).val :=
    sum_le_sum (s := univ) (f := fun i : Fin M.card => i.val+1)
      (g := fun i => (e i).val) (fun i _ => lowerEntry i.val i.isLt)
  have hsum : (∑ i : Fin M.card, (e i).val) = ∑ x ∈ M, x := by
    rw [show (∑ i : Fin M.card, (e i).val) = ∑ x : M, x.val from Equiv.sum_comp e.toEquiv _]
    exact sum_coe_sort M (fun x => x)
  have hpoly : (∑ i : Fin M.card, (i.val+1)) * 2 = M.card*(M.card+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1)]
    have hh : (∑ i ∈ range (M.card+1), i) = ∑ i ∈ range M.card, (i+1) := by
      simpa only [id_eq, Nat.add_zero] using sum_range_succ' (fun i : ℕ => i) M.card
    rw [← hh, sum_range_id_mul_two]
    rw [Nat.add_sub_cancel]
    ac_rfl
  rw [hsum] at hle
  nlinarith

end StrictPartitionBounds

namespace StrictPartitionBounds

open Finset
open scoped BigOperators

private lemma ground_sum (N : ℕ) : ∑ x ∈ ground N, x = (N+1).choose 2 := by
  have hEq : ground N = (range (N+1)).erase 0 := by
    ext x
    simp [ground]
    omega
  rw [hEq]
  have hz := sum_erase_add (range (N+1)) (fun x : ℕ => x) (mem_range.mpr (show 0 < N+1 by omega))
  rw [Nat.add_zero, sum_range_id] at hz
  rw [hz, Nat.choose_two_right]

private lemma ground_erase_sum {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    ∑ x ∈ (ground N).erase d, x = (N+1).choose 2 - d := by
  have hs := sum_erase_add (ground N) (fun x : ℕ => x)
    (show d ∈ ground N from mem_Icc.mpr ⟨by omega,hdN⟩)
  rw [ground_sum] at hs
  omega

/-- A single missing part minimizes the subpartition count in the large-deficit regime. -/
theorem singleton_minimizes (N d : ℕ) (hd : 2 ≤ d) (hdN : d ≤ N)
    (threshold : 2^(d/2) * (N+1)^((2*d).sqrt+2) ≤ 2^(d-2))
    (A : Finset ℕ) (hA : A ⊆ ground N) (hsum : ∑ x ∈ (ground N) \ A, x = d) :
    (good N ((ground N).erase d)).card ≤ (good N A).card := by
  classical
  let M := (ground N) \ A
  have hM : M ⊆ ground N := sdiff_subset
  have hsM : ∑ x ∈ M, x = d := hsum
  by_cases hsingle : M = {d}
  · have hdmem : d ∈ ground N := mem_Icc.mpr ⟨by omega,hdN⟩
    have heq : A = (ground N).erase d := by
      ext x
      have hh : x ∈ M ↔ x = d := by simp [hsingle]
      rw [mem_erase]
      constructor
      · intro hx
        refine ⟨?_, hA hx⟩
        intro he
        have hnot := (mem_sdiff.mp (hh.mpr he)).2
        exact hnot hx
      · rintro ⟨hx, hg⟩
        by_contra hn
        exact hx (hh.mp (mem_sdiff.mpr ⟨hg,hn⟩))
    simp [heq]
  have hne : M.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hsM
    simp at hsM
    omega
  let s := M.max' hne
  have hs : s ∈ M := max'_mem _ _
  have hp (y : ℕ) (hy : y ∈ M) : 1 ≤ y ∧ y ≤ N := mem_Icc.mp (hM hy)
  have hbound (y : ℕ) (hy : y ∈ M.erase s) :
      y ≤ d/2 := by
    have hym := mem_of_mem_erase hy
    have hy_s : y ≤ s := le_max' _ _ hym
    have htot : (∑ x ∈ M.erase s, x) + s = d := by rwa [sum_erase_add M (fun x : ℕ => x) hs]
    have hy_sum : y ≤ ∑ x ∈ M.erase s, x := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hy
    omega
  have hs_d : s < d := by
    have hmore : (M.erase s).Nonempty := by
      by_contra hn
      have hem := not_nonempty_iff_eq_empty.mp hn
      have hS : M = {s} := by
        rw [← insert_erase hs, hem, insert_empty_eq]
      have hd_s : s = d := by simpa [hS] using hsM
      exact hsingle (by simp [hS,hd_s])
    obtain ⟨y,hy⟩ := hmore
    have hyp := (hp y (mem_of_mem_erase hy)).1
    have htot : (∑ x ∈ M.erase s, x) + s = d := by rwa [sum_erase_add M (fun x : ℕ => x) hs]
    have hy_sum : y ≤ ∑ x ∈ M.erase s, x := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hy
    omega
  have htop_s : M.filter (s ≤ ·) = {s} := by
    ext y
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,hys⟩
      exact le_antisymm (le_max' _ _ hy) hys
    · rintro rfl
      exact ⟨hs,le_rfl⟩
  let R := (2*d).sqrt
  have hr : M.card ≤ R := by
    apply Nat.le_sqrt'.mpr
    rw [← hsM]
    exact card_missing_sq hM
  have hrN : M.card ≤ N := by simpa [ground] using card_le_card hM
  let family y := (event N y ((M.filter (y ≤ ·)).card)).card
  let B := 2^(d/2) * (N+1)^(R+1)
  have hsmall (y : ℕ) (hy : y ∈ M.erase s) : family y ≤ B := by
    have hyN := (hp y (mem_of_mem_erase hy)).2
    have hiN : (M.filter (y ≤ ·)).card ≤ N := card_filter_le _ _ |>.trans hrN
    have hR : (M.filter (y ≤ ·)).card ≤ R := card_filter_le _ _ |>.trans hr
    have htN : (top N y).card ≤ N := by simpa [ground,top] using card_filter_le (ground N) (y ≤ ·)
    have hbound2 : ((top N y).powerset.filter (fun F => F.card < (M.filter (y ≤ ·)).card)).card ≤
        (N+1)^(R+1) := (small_subsets_card hiN htN).trans <|
      Nat.pow_le_pow_right (by omega) (by omega)
    exact (split_card hyN).trans <|
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by have := hbound y hy; omega)) hbound2
  have hSlarge : family s ≤ 2^(d-2) := by
    have hnS : s ≤ N := (hp s hs).2
    unfold family
    rw [htop_s,card_singleton]
    exact (singleton_event_le hnS).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrest : (∑ y ∈ M.erase s, family y) ≤ 2^(d-2) := by
    calc
      _ ≤ (M.erase s).card * B := by
        calc
          _ ≤ ∑ _y ∈ M.erase s, B := sum_le_sum hsmall
          _ = _ := by simp
      _ ≤ (N+1)*B := by
        apply Nat.mul_le_mul_right
        exact (card_le_card (erase_subset _ _)).trans (by omega)
      _ = 2^(d/2) * (N+1)^(R+2) := by
        dsimp [B]
        rw [show R+2=(R+1)+1 by omega, pow_succ (N+1) (R+1)]
        ac_rfl
      _ ≤ _ := threshold
  have hb : (bad N A).card ≤ 2^(d-1) := by
    calc
      _ ≤ ∑ y ∈ M, family y := (card_le_card (bad_subset_events hA)).trans card_biUnion_le
      _ = (∑ y ∈ M.erase s, family y) + family s := (sum_erase_add M family hs).symm
      _ ≤ 2^(d-2) + 2^(d-2) := Nat.add_le_add hrest hSlarge
      _ = _ := by rw [show d-1=(d-2)+1 by omega,pow_succ]; omega
  have hl := revlex_bad_lower (by omega : 0 < d) hdN
  have hg0 := good_bad N ((ground N).erase d)
  have hg1 := good_bad N A
  omega

end StrictPartitionBounds

namespace OMA.R_arxiv_1911_11038_R1

open Finset
open scoped BigOperators
open StrictPartitionBounds

private def admissible (N v : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (∑ x ∈ A, x) = v

private def shape (N : ℕ) (A : Finset ℕ) : Prop :=
  (∃ i ≤ N, A = (Icc 1 N).erase i) ∨
  (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧ A = Icc j N ∪ (if k = 0 then ∅ else {k}))

private noncomputable def count (N : ℕ) (A : Finset ℕ) : ℕ :=
  {μ : Finset ℕ | μ ⊆ Icc 1 N ∧ subpart A μ}.ncard

private def conclusion (N v : ℕ) : Prop :=
  ∃ A : Finset ℕ, admissible N v A ∧ shape N A ∧
    ∀ μ : Finset ℕ, admissible N v μ → count N A ≤ count N μ

private lemma omissions {N v : ℕ} {A : Finset ℕ} (h : admissible N v A) :
    (∑ x ∈ ground N \ A, x) = (N+1).choose 2 - v := by
  have hs := sum_sdiff (f := fun x : ℕ => x) h.1
  change (∑ x ∈ ground N \ A, x) + (∑ x ∈ A, x) = ∑ x ∈ ground N, x at hs
  rw [ground_sum,h.2] at hs
  omega

private lemma small_deficit {N v : ℕ} (d : ℕ) (hd : d ≤ 1) (hdN : d ≤ N)
    (hv : v ≤ (N+1).choose 2) (heq : d = (N+1).choose 2 - v) :
    conclusion N v := by
  let A := (ground N).erase d
  have hsum : (∑ x ∈ A, x) = v := by
    by_cases hz : d = 0
    · have hnot : 0 ∉ ground N := by simp [ground]
      rw [show A = ground N by simp [A,hz,hnot], ground_sum]
      omega
    · rw [ground_erase_sum (by omega : 0 < d) hdN]
      omega
  refine ⟨A, ⟨erase_subset _ _, hsum⟩, Or.inl ⟨d,hdN,rfl⟩, ?_⟩
  intro μ hμ
  have hsμ := omissions hμ
  rw [← heq] at hsμ
  have he : μ = A := by
    ext x
    constructor
    · intro hx
      rw [mem_erase]
      refine ⟨?_,hμ.1 hx⟩
      intro hxd
      by_cases hz : d = 0
      · have q := mem_Icc.mp (hμ.1 hx)
        omega
      · have hsubset : ground N \ μ = ∅ := by
          by_contra hn
          obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
          have hy1 : 1 ≤ y := (mem_Icc.mp (mem_sdiff.mp hy).1).1
          have hy2 : y ≤ d := by
            rw [← hsμ]
            exact single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hy
          have hyx : y = x := by omega
          exact (mem_sdiff.mp hy).2 (by rwa [hyx])
        simp [hsubset] at hsμ
        omega
    · intro hx
      obtain ⟨hxd,hxg⟩ := mem_erase.mp hx
      by_contra hn
      have hmem : x ∈ ground N \ μ := mem_sdiff.mpr ⟨hxg,hn⟩
      have hx1 := (mem_Icc.mp hxg).1
      have hx2 : x ≤ d := by
        rw [← hsμ]
        exact single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hmem
      omega
  simp [he]

/-- Small positive deficits in the range of Nicklasson's Theorem 3.8. -/
def H1 : Prop :=
  ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N+1).choose 2 →
    let d := (N+1).choose 2 - v
    2 ≤ d → d ≤ 25 →
    let admissible (A : Finset ℕ) := A ⊆ Finset.Icc 1 N ∧ (∑ x ∈ A, x) = v
    let count (A : Finset ℕ) := {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧
      ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card}.ncard
    ∃ A : Finset ℕ, admissible A ∧
      ((∃ i ≤ N, A = (Finset.Icc 1 N).erase i) ∨
        (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧
          A = Finset.Icc j N ∪ (if k = 0 then ∅ else {k}))) ∧
      ∀ μ : Finset ℕ, admissible μ → count A ≤ count μ

/-- Remaining larger deficits for which the power bound fails. -/
def H2 : Prop :=
  ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N+1).choose 2 →
    let d := (N+1).choose 2 - v
    25 < d → 2^(d/2) * (N+1)^((2*d).sqrt+2) > 2^(d-2) →
    let admissible (A : Finset ℕ) := A ⊆ Finset.Icc 1 N ∧ (∑ x ∈ A, x) = v
    let count (A : Finset ℕ) := {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧
      ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card}.ncard
    ∃ A : Finset ℕ, admissible A ∧
      ((∃ i ≤ N, A = (Finset.Icc 1 N).erase i) ∨
        (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧
          A = Finset.Icc j N ∪ (if k = 0 then ∅ else {k}))) ∧
      ∀ μ : Finset ℕ, admissible μ → count A ≤ count μ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_11038.main := by
  intro hsmall hrest
  change ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N+1).choose 2 →
    conclusion N v
  intro N v hN hv hlo hhi
  let d := (N+1).choose 2 - v
  have hdc : (N+1).choose 2 = N.choose 2 + N := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hdN : d ≤ N := by dsimp [d]; omega
  by_cases hd : 2 ≤ d
  · by_cases he : 2^(d/2) * (N+1)^((2*d).sqrt+2) ≤ 2^(d-2)
    · refine ⟨(ground N).erase d, ⟨erase_subset _ _, ?_⟩, Or.inl ⟨d,hdN,rfl⟩, ?_⟩
      · rw [ground_erase_sum (by omega : 0 < d) hdN]
        dsimp [d]
        omega
      · intro μ hμ
        unfold count
        rw [ncard_good, ncard_good]
        exact singleton_minimizes N d hd hdN he μ hμ.1 (omissions hμ)
    · by_cases h25 : d ≤ 25
      · exact hsmall N v hN hv hlo hhi hd h25
      · exact hrest N v hN hv hlo hhi (lt_of_not_ge h25) (lt_of_not_ge he)
  · exact small_deficit d (by omega) hdN hhi rfl

end OMA.R_arxiv_1911_11038_R1
