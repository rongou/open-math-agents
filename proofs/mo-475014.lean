import OMAStatements.S_mo_475014
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators Topology
open OMA.S_mo_475014
namespace OMAMo475014
abbrev FS := Finset
abbrev UI := unitInterval
lemma p2lt {a b : ℕ} : 2 ^ a < 2 ^ b ↔ a < b := Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)
lemma p2le {a b : ℕ} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)
lemma p2inj : Function.Injective (fun n : ℕ => 2 ^ n) := Nat.pow_right_injective (by norm_num : 2 ≤ 2)
lemma p2ltR {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) h
lemma p2leR {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
abbrev mI := @Finset.mem_image
abbrev mF := @Finset.mem_filter
abbrev mIn := @Finset.mem_insert
abbrev mS := @Finset.mem_singleton
abbrev mU := @Finset.mem_union
abbrev mTL := @Finset.mem_toList
abbrev mIt := @Finset.mem_inter
abbrev mEr := @Finset.mem_of_mem_erase
abbrev nEr := @Finset.ne_of_mem_erase
abbrev eqSC := @Finset.eq_of_subset_of_card_le
abbrev cII := @Finset.card_image_of_injective
abbrev cIO := @Finset.card_image_of_injOn
abbrev cIn := @Finset.card_insert_of_notMem
abbrev iSI := @Finset.image_subset_image
abbrev mIM := @Finset.mem_image_of_mem
abbrev cLC := @Finset.card_le_card
abbrev cLtC := @Finset.card_lt_card
abbrev ssN := @Finset.ssubset_iff_subset_ne
abbrev sSub := @Finset.singleton_subset_iff
abbrev cUD := @Finset.card_union_of_disjoint
abbrev cEr := @Finset.card_erase_of_mem
abbrev mInS := @Finset.mem_insert_self
abbrev mInO := @Finset.mem_insert_of_mem
abbrev mSS := @Finset.mem_singleton_self
abbrev mUv := @Finset.mem_univ
abbrev fSF := @Finset.filter_subset_filter
abbrev dL := @Finset.disjoint_left
abbrev sIn := @Finset.subset_insert
abbrev iEr := @Finset.insert_erase
abbrev eSb := @Finset.empty_subset
abbrev sRfl := @Finset.Subset.rfl
abbrev sAsy := @Finset.Subset.antisymm
abbrev mUL := @Finset.mem_union_left
abbrev mUR := @Finset.mem_union_right
abbrev mE := @Finset.mem_erase
abbrev mRg := @Finset.mem_range
abbrev mIc := @Finset.mem_Icc
abbrev mPr := @Finset.mem_product
abbrev mSd := @Finset.mem_sdiff
abbrev mPw := @Finset.mem_powerset
abbrev cSg := @Finset.card_singleton
abbrev cUv := @Finset.card_univ
abbrev nTL := @Finset.nodup_toList
abbrev lTL := @Finset.length_toList
abbrev fErS := @Finset.erase_subset
abbrev fCP := @Finset.card_pos
abbrev fC1 := @Finset.card_eq_one
abbrev fFS := @Finset.filter_subset
abbrev fSAD := @Finset.sum_add_distrib
abbrev fSSb := @Finset.sum_subset
abbrev fSAt := @Finset.sum_attach
abbrev fSNn := @Finset.sum_nonneg
abbrev fSCg := @Finset.sum_congr
abbrev fMSm := @Finset.mul_sum
abbrev fEqS := @Finset.eq_singleton_iff_unique_mem
abbrev fNNE := @Finset.not_nonempty_iff_eq_empty
abbrev fCSd := @Finset.card_sdiff_of_subset
abbrev fImI := @Finset.image_injective
abbrev fCFl := @Finset.card_filter
abbrev fSPr := @Finset.sum_pair
abbrev fDF := @Finset.disjoint_filter
abbrev fCRg := @Finset.card_range
abbrev fUN := @Finset.univ_nonempty
abbrev lMM := @List.mem_map
abbrev lMFM := @List.mem_flatMap
abbrev lMGE := @List.mem_iff_getElem
abbrev lGEM := @List.getElem_mem
abbrev lMMO := @List.mem_map_of_mem
abbrev lMA := @List.mem_append
abbrev lLA := @List.length_append
abbrev lGAL := @List.getElem_append_left
abbrev lGAR := @List.getElem_append_right
abbrev lTA := @List.take_append
abbrev lLM := @List.length_map
abbrev lGM := @List.getElem_map
abbrev lNI := @List.Nodup.getElem_inj_iff
abbrev lMCS := @List.mem_cons_self
abbrev lMCO := @List.mem_cons_of_mem
abbrev lMFR := @List.mem_finRange
abbrev lGT := @List.getElem_take
abbrev lLT := @List.length_take
abbrev lTLl := @List.length_take_le
abbrev lTAL := @List.take_append_of_le_length
abbrev lMAL := @List.mem_append_left
abbrev lMAR := @List.mem_append_right
abbrev lMTF := @List.mem_toFinset
abbrev lNMo := @List.Nodup.map_on
abbrev lNFM := @List.nodup_flatMap
abbrev lEMn := @List.exists_mem_of_ne_nil
abbrev lNNm := @List.ne_nil_of_mem
abbrev csv := @continuous_subtype_val
abbrev ccst := @continuous_const
abbrev cAp := @continuous_apply
abbrev cSn := @continuous_snd
abbrev cFs := @continuous_fst
abbrev cPi := @continuous_pi
abbrev z01 := @zero_ne_one
abbrev stE := @Subtype.ext
abbrev prE := @Prod.ext
abbrev fInj := @Function.Injective
abbrev sIO := @Set.InjOn
abbrev cAg := @congrArg
abbrev ltLL := @lt_of_lt_of_le
section TopHelpers
lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : FS ι}
    (hs : s.Nonempty) {f : ι -> X -> ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (mSS a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t); have h2 : Continuous (fun x => t.inf' ht (fun i => f i x)) := ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))
    have heq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) = fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
      funext x; exact Finset.inf'_cons (f := fun i => f i x) ht
    rw [heq]; exact h1.min h2
lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : FS ι}
    (hs : s.Nonempty) {f : ι -> X -> ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (mSS a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t); have h2 : Continuous (fun x => t.sup' ht (fun i => f i x)) := ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))
    have heq : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) = fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
      funext x; exact Finset.sup'_cons (f := fun i => f i x) ht
    rw [heq]; exact h1.max h2
lemma cCl2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S1 S2 : Set X} (h1 : IsClosed S1) (h2 : IsClosed S2) (hcov : S1 ∪ S2 = Set.univ)
    {f : X -> Y} (hf1 : ContinuousOn f S1) (hf2 : ContinuousOn f S2) : Continuous f := by
  rw [← continuousOn_univ, <- hcov]; exact hf1.union_of_isClosed hf2 h1 h2
lemma cOnBiU {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : FS ι) {S : ι -> Set X} (hclosed : ∀ i ∈ s, IsClosed (S i))
    {f : X -> Y} (hf : ∀ i ∈ s, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hun : (⋃ i ∈ insert a t, S i) = S a ∪ ⋃ i ∈ t, S i := by ext x; simp
    rw [hun]; refine (hf a (mInS a t)).union_of_isClosed ?_
      (hclosed a (mInS a t)) ?_
    . exact ih (fun i hi => hclosed i (mInO hi))
        (fun i hi => hf i (mInO hi))
    . exact isClosed_biUnion_finset (fun i hi => hclosed i (mInO hi))
lemma cClFS {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : FS ι) {S : ι -> Set X} (hclosed : ∀ i ∈ s, IsClosed (S i))
    (hcov : (⋃ i ∈ s, S i) = Set.univ) {f : X -> Y}
    (hf : ∀ i ∈ s, ContinuousOn f (S i)) : Continuous f := by
  rw [← continuousOn_univ, <- hcov]; exact cOnBiU s hclosed hf
lemma cAtLe {X : Type*} [TopologicalSpace X] {f g : X -> ℝ} {x0 : X}
    (hf0 : f x0 = 0) (hg0 : g x0 = 0) (hg : ContinuousAt g x0)
    (hle : ∀ x, |f x| ≤ g x) : ContinuousAt f x0 := by
  rw [ContinuousAt, hf0]; have hgt : Filter.Tendsto g (nhds x0) (nhds 0) := by simpa [hg0] using hg.tendsto
  exact squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hle x) hgt
end TopHelpers
section ShellingEngine
variable {P : Type*} [Fintype P] [DecidableEq P]
abbrev SR (F : List (FS P)) : Type _ :=
  {f : P -> ℝ // (∀ s, 0 ≤ f s) /\ (∑ s, f s) = 1 /\ ∃ σ ∈ F, ∀ s, f s ≠ 0 -> s ∈ σ}
def rSet (prev : List (FS P)) (σ : FS P) : FS P := σ.filter (fun v => ∃ τ ∈ prev, σ.erase v ⊆ τ)
structure PSh (r : ℕ) (F : List (FS P)) : Prop where
  nonempty : F ≠ []
  nodup : F.Nodup
  card_eq : ∀ σ ∈ F, σ.card = r + 1
  shell : ∀ (j : ℕ) (hj : j < F.length), 0 < j →
    (rSet (F.take j) F[j]).Nonempty ∧
    ∀ τ ∈ F.take j, ∃ v ∈ rSet (F.take j) F[j], v ∉ τ
structure IsContractibleShelling (r : ℕ) (A : List (FS P)) : Prop where
  nonempty : A ≠ []
  nodup : A.Nodup
  card_eq : ∀ σ ∈ A, σ.card = r + 1
  shell : ∀ (j : ℕ) (hj : j < A.length), 0 < j →
    (rSet (A.take j) A[j]).Nonempty ∧
    rSet (A.take j) A[j] ≠ A[j] ∧
    ∀ τ ∈ A.take j, ∃ v ∈ rSet (A.take j) A[j], v ∉ τ
structure ShSp (r : ℕ) (F A B : List (FS P)) : Prop where
  core : IsContractibleShelling r A
  mem_iff : ∀ σ, σ ∈ F ↔ σ ∈ A \/ σ ∈ B
  nodup_B : B.Nodup
  disjoint_AB : ∀ σ ∈ B, σ ∉ A
  card_B : ∀ σ ∈ B, σ.card = r + 1
  boundary_in_A : ∀ σ ∈ B, ∀ v ∈ σ, ∃ τ ∈ A, σ.erase v ⊆ τ
omit [Fintype P] in
lemma erase_subset_eq_erase {σ τ : FS P} {r : ℕ}
    (hσ : σ.card = r + 1) (hτ : τ.card = r + 1)
    {v : P} (hv : v ∈ σ) (hsub : σ.erase v ⊆ τ) :
    ∃ w ∈ τ, σ.erase v = τ.erase w := by
  have hcard : (σ.erase v).card = r := by rw [cEr hv, hσ]; omega
  have hsdiff : (τ \ σ.erase v).card = 1 := by
    rw [fCSd hsub, hτ, hcard]; omega
  obtain ⟨w, hw⟩ := fC1.mp hsdiff; have hw_sdiff : w ∈ τ \ σ.erase v := by rw [hw]; simp
  have hwτ : w ∈ τ := (mSd.mp hw_sdiff).1; have hw_not : w ∉ σ.erase v := (mSd.mp hw_sdiff).2; refine ⟨w, hwτ, ?_⟩; ext x; constructor
  . intro hx; refine mE.mpr ⟨?_, hsub hx⟩; intro hxw; exact hw_not (hxw ▸ hx)
  . intro hx; obtain ⟨hxw, hxτ⟩ := mE.mp hx; by_contra hxnot; have : x ∈ τ \ σ.erase v := mSd.mpr ⟨hxτ, hxnot⟩; rw [hw, mS] at this; exact hxw this
lemma shSpl {r : ℕ} {F : List (FS P)} (hF : PSh r F) : ∃ A B : List (FS P), ShSp r F A B ∧
      (∀ (j : ℕ) (hj : j < F.length), 0 < j -> rSet (F.take j) F[j] = F[j] -> F[j] ∈ B) := by
  suffices h : ∀ k (hk : k ≤ F.length), 1 ≤ k →
      ∃ A B : List (FS P), ShSp r (F.take k) A B ∧
        (∀ σ ∈ F.take k, ∀ v ∈ σ, ∃ τ ∈ A, σ.erase v ⊆ τ) ∧
        (∀ (j : ℕ) (hj : j < k), 0 < j → rSet (F.take j) (F[j]'(ltLL hj hk)) = F[j]'(ltLL hj hk) → F[j]'(ltLL hj hk) ∈ B) by
    have hpos : 1 ≤ F.length := by
      cases F with
      | nil => exact absurd rfl hF.nonempty
      | cons _ _ => simp
    obtain ⟨A, B, hsp, _, hspan⟩ := h F.length le_rfl hpos; rw [List.take_length] at hsp; exact ⟨A, B, hsp, fun j hj hjp hR => hspan j hj hjp hR⟩
  intro k; induction k with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro hk _; by_cases hk0 : k = 0
    . subst hk0; have hlen : 0 < F.length := by omega
      let σ₀ := F[0]; have htake1 : F.take 1 = [σ₀] := by
        cases F with
        | nil => simp at hlen
        | cons x xs => rfl
      refine ⟨[σ₀], [], ?_, ?_, ?_⟩
      . refine ⟨⟨by simp, by simp, ?_, ?_⟩, ?_, by simp, by simp, by simp, by simp⟩
        . intro σ hσ; rw [List.mem_singleton.mp hσ]; exact hF.card_eq _ (lGEM hlen)
        . intro j hj hjp; simp at hj; omega
        . intro σ; rw [htake1]; simp
      . intro σ hσ v _; rw [htake1, List.mem_singleton] at hσ; subst hσ; exact ⟨σ₀, by simp, fErS _ _⟩
      . intro j hj hjp; omega
    . have hk1 : 1 ≤ k := by omega
      have hkle : k ≤ F.length := by omega
      obtain ⟨A, B, hsp, hcodim, hspan⟩ := ih hkle hk1; have hkl : k < F.length := by omega
      let σ := F[k]; have hσ_mem : σ ∈ F := lGEM hkl; have hsCd : σ.card = r + 1 := hF.card_eq σ hσ_mem; have htake_succ : F.take (k + 1) = F.take k ++ [σ] := List.take_succ_eq_append_getElem hkl; have hσ_not_prev : σ ∉ F.take k := by
        intro hmem; obtain ⟨i, hi, hi_eq⟩ := lMGE.mp hmem; have hi_lt : i < k := by rw [lLT] at hi; omega
        have hi_ltF : i < F.length := lt_trans hi_lt hkl; have hget : (F.take k)[i] = F[i] := lGT; rw [hget] at hi_eq; have hnd := List.nodup_iff_getElem?_ne_getElem?.mp hF.nodup i k hi_lt hkl; rw [List.getElem?_eq_getElem hi_ltF, List.getElem?_eq_getElem hkl] at hnd; exact hnd (cAg some hi_eq)
      have hσ_not_A : σ ∉ A := fun h => hσ_not_prev ((hsp.mem_iff σ).mpr (Or.inl h))
      have hσ_not_B : σ ∉ B := fun h => hσ_not_prev ((hsp.mem_iff σ).mpr (Or.inr h))
      have hrestr_eq : rSet A σ = rSet (F.take k) σ := by
        ext v; simp only [rSet, mF]; constructor
        . rintro ⟨hv, τ, hτA, hsub⟩; exact ⟨hv, τ, (hsp.mem_iff τ).mpr (Or.inl hτA), hsub⟩
        . rintro ⟨hv, τ, hτprev, hsub⟩; have hτF : τ ∈ F := List.mem_of_mem_take hτprev; have hτ_card : τ.card = r + 1 := hF.card_eq τ hτF; obtain ⟨w, hwτ, heq⟩ := erase_subset_eq_erase hsCd hτ_card hv hsub; obtain ⟨τ', hτ'A, hsub'⟩ := hcodim τ hτprev w hwτ; exact ⟨hv, τ', hτ'A, heq ▸ hsub'⟩
      obtain ⟨hRne, hRcov⟩ := hF.shell k hkl (by omega)
      by_cases hfull : rSet (F.take k) σ = σ
      . refine ⟨A, B ++ [σ], ?_, ?_, ?_⟩
        . refine ⟨hsp.core, ?_, ?_, ?_, ?_, ?_⟩
          . intro τ; rw [htake_succ, lMA, List.mem_singleton, lMA, List.mem_singleton, hsp.mem_iff]
            tauto
          . rw [List.nodup_append]; refine ⟨hsp.nodup_B, List.nodup_singleton σ, ?_⟩; intro x hx y hy; rw [List.mem_singleton.mp hy]; rintro rfl; exact hσ_not_B hx
          . intro τ hτ; rw [lMA, List.mem_singleton] at hτ; rcases hτ with hτB | rfl
            . exact hsp.disjoint_AB τ hτB
            . exact hσ_not_A
          . intro τ hτ; rw [lMA, List.mem_singleton] at hτ; rcases hτ with hτB | rfl
            . exact hsp.card_B τ hτB
            . exact hsCd
          . intro τ hτ v hv; rw [lMA, List.mem_singleton] at hτ; rcases hτ with hτB | rfl
            . exact hsp.boundary_in_A τ hτB v hv
            . have hvR : v ∈ rSet A σ := by rw [hrestr_eq, hfull]; exact hv
              exact (mF.mp hvR).2
        . intro τ hτ v hv; rw [htake_succ, lMA, List.mem_singleton] at hτ; rcases hτ with hτprev | rfl
          . exact hcodim τ hτprev v hv
          . have hvR : v ∈ rSet A σ := by rw [hrestr_eq, hfull]; exact hv
            exact (mF.mp hvR).2
        . intro j hj hjp hRj; by_cases hjk : j = k
          . subst hjk; simp [σ]
          . exact lMAL _ (hspan j (by omega) hjp hRj)
      . refine ⟨A ++ [σ], B, ?_, ?_, ?_⟩
        . refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, hsp.nodup_B, ?_, hsp.card_B, ?_⟩
          . rw [List.nodup_append]; refine ⟨hsp.core.nodup, List.nodup_singleton σ, ?_⟩; intro x hx y hy; rw [List.mem_singleton.mp hy]; rintro rfl; exact hσ_not_A hx
          . intro τ hτ; rw [lMA, List.mem_singleton] at hτ; rcases hτ with hτA | rfl
            . exact hsp.core.card_eq τ hτA
            . exact hsCd
          . intro j hj hjp; rw [lLA, List.length_singleton] at hj; by_cases hjeq : j = A.length
            . subst hjeq; have htakeA : (A ++ [σ]).take A.length = A := by simp
              have hgetA : (A ++ [σ])[A.length] = σ := by simp
              rw [htakeA, hgetA, hrestr_eq]; refine ⟨hRne, hfull, ?_⟩; intro τ hτA; exact hRcov τ ((hsp.mem_iff τ).mpr (Or.inl hτA))
            . have hjlt : j < A.length := by omega
              have htakeA : (A ++ [σ]).take j = A.take j := lTAL (le_of_lt hjlt); have hgetA : (A ++ [σ])[j] = A[j] := lGAL hjlt; rw [htakeA, hgetA]; exact hsp.core.shell j hjlt hjp
          . intro τ; rw [htake_succ, lMA, List.mem_singleton, lMA, List.mem_singleton, hsp.mem_iff]
            tauto
          . intro τ hτB hτA'; rw [lMA, List.mem_singleton] at hτA'; rcases hτA' with hτA | rfl
            . exact hsp.disjoint_AB τ hτB hτA
            . exact hσ_not_B hτB
          . intro τ hτB v hv; obtain ⟨τ', hτ'A, hsub'⟩ := hsp.boundary_in_A τ hτB v hv; exact ⟨τ', lMAL _ hτ'A, hsub'⟩
        . intro τ hτ v hv; rw [htake_succ, lMA, List.mem_singleton] at hτ; rcases hτ with hτprev | rfl
          . obtain ⟨τ', hτ'A, hsub'⟩ := hcodim τ hτprev v hv; exact ⟨τ', lMAL _ hτ'A, hsub'⟩
          . exact ⟨σ, by simp, fErS _ _⟩
        . intro j hj hjp hRj; by_cases hjk : j = k
          . subst hjk; exact absurd hRj hfull
          . exact hspan j (by omega) hjp hRj
lemma isClosed_simplex_sub {F : List (FS P)} (σ : FS P) : IsClosed {x : SR F | ∀ s, x.1 s ≠ 0 -> s ∈ σ} := by
  have heq : {x : SR F | ∀ s, x.1 s ≠ 0 -> s ∈ σ} = ⋂ s : {s : P // s ∉ σ}, {x : SR F | x.1 s.1 = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; constructor
    . intro h ⟨s, hs⟩; by_contra hne; exact hs (h s hne)
    . intro h s hne; by_contra hs; exact hne (h ⟨s, hs⟩)
  rw [heq]; exact isClosed_iInter fun s =>
    isClosed_eq ((cAp s.1).comp csv) ccst
lemma isClosed_subcomplex {F : List (FS P)} (L : List (FS P)) : IsClosed {x : SR F | ∃ τ ∈ L, ∀ s, x.1 s ≠ 0 -> s ∈ τ} := by
  have heq : {x : SR F | ∃ τ ∈ L, ∀ s, x.1 s ≠ 0 -> s ∈ τ} = ⋃ τ ∈ L.toFinset, {x : SR F | ∀ s, x.1 s ≠ 0 -> s ∈ τ} := by
    ext x; simp
  rw [heq]; exact isClosed_biUnion_finset fun τ _ => isClosed_simplex_sub τ
lemma step_retract {A : List (FS P)} {σ : FS P}
    (hRne : (rSet A σ).Nonempty)
    (hRprop : rSet A σ ≠ σ)
    (hRcov : ∀ τ ∈ A, ∃ v ∈ rSet A σ, v ∉ τ) :
    ∃ (D : C(UI × SR (A ++ [σ]), SR (A ++ [σ])))
      (ret : C(SR (A ++ [σ]), SR A)),
      (∀ x, D (0, x) = x) ∧
      (∀ x, (D (1, x)).1 = (ret x).1) ∧
      (∀ x : SR (A ++ [σ]), (∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ) → ∀ t : UI, D (t, x) = x) := by
  classical
  set R := rSet A σ with hR_def
  have hRsub : R ⊆ σ := fFS _ _; have hfree_ex : ∃ v ∈ σ, v ∉ R := by
    by_contra hall; push Not at hall
    exact hRprop (sAsy hRsub hall)
  obtain ⟨v_free, hv_free_mem, hv_free_notR⟩ := hfree_ex; let μ : (P -> ℝ) -> ℝ := fun f => R.inf' hRne f
  have hμ_cont : Continuous μ := continuous_finset_inf' hRne (fun v _ => cAp v)
  have hμ_zero_of_A : ∀ f : P -> ℝ, (∃ τ ∈ A, ∀ s, f s ≠ 0 -> s ∈ τ) →
      (∀ s, 0 ≤ f s) -> μ f = 0 := by
    intro f ⟨τ, hτA, hsupp⟩ hnn; obtain ⟨v, hvR, hvτ⟩ := hRcov τ hτA; have hfv : f v = 0 := by by_contra hne; exact hvτ (hsupp v hne)
    have hle : μ f ≤ 0 := hfv ▸ Finset.inf'_le f hvR; have hge : 0 ≤ μ f := Finset.le_inf' hRne _ fun u _ => hnn u
    linarith
  let gFun : ℝ -> (P -> ℝ) -> (P -> ℝ) := fun t f s =>
    if s ∈ R then f s - t * μ f
    else if s = v_free then f s + t * (R.card : ℝ) * μ f
    else f s
  have hg_cont : Continuous (fun p : UI × SR (A ++ [σ]) => gFun p.1.1 p.2.1) := by
    refine cPi fun s => ?_
    by_cases hsR : s ∈ R
    . have heq : (fun p : UI × SR (A ++ [σ]) => gFun p.1.1 p.2.1 s) = fun p => p.2.1 s - p.1.1 * μ p.2.1 := funext fun p => by simp [gFun, hsR]
      rw [heq]; exact ((cAp s).comp (csv.comp cSn)).sub
        ((csv.comp cFs).mul (hμ_cont.comp (csv.comp cSn)))
    . by_cases hsf : s = v_free
      . have heq : (fun p : UI × SR (A ++ [σ]) => gFun p.1.1 p.2.1 s) = fun p => p.2.1 s + p.1.1 * (R.card : ℝ) * μ p.2.1 :=
          funext fun p => by simp [gFun, hsf, hv_free_notR]
        rw [heq]; exact ((cAp s).comp (csv.comp cSn)).add
          (((csv.comp cFs).mul ccst).mul (hμ_cont.comp (csv.comp cSn)))
      . have heq : (fun p : UI × SR (A ++ [σ]) => gFun p.1.1 p.2.1 s) = fun p => p.2.1 s := funext fun p => by simp [gFun, hsR, hsf]
        rw [heq]; exact (cAp s).comp (csv.comp cSn)
  have hg_valid : ∀ (t : UI) (x : SR (A ++ [σ])), (∀ s, x.1 s ≠ 0 -> s ∈ σ) →
      (∀ s, 0 ≤ gFun t.1 x.1 s) /\ (∑ s, gFun t.1 x.1 s) = 1 ∧
        ∀ s, gFun t.1 x.1 s ≠ 0 -> s ∈ σ := by
    intro t x hxσ; have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2; have hμ0 : 0 ≤ μ x.1 := Finset.le_inf' hRne _ fun u _ => x.2.1 u
    refine ⟨?_, ?_, ?_⟩
    . intro s; by_cases hsR : s ∈ R
      . simp only [gFun, hsR, ↓reduceIte]; have hle : μ x.1 ≤ x.1 s := Finset.inf'_le x.1 hsR
        nlinarith
      . by_cases hsf : s = v_free
        . simp only [gFun, hsf, hv_free_notR, ↓reduceIte]; have : 0 ≤ (t : ℝ) * (R.card : ℝ) * μ x.1 := by positivity
          linarith [x.2.1 v_free]
        . simp only [gFun, hsR, hsf, ↓reduceIte]; exact x.2.1 s
    . have hsum : ∑ s : P, gFun t.1 x.1 s = (∑ s : P, x.1 s) + ∑ s : P, (if s ∈ R then -(t.1 * μ x.1) else if s = v_free then t.1 * (R.card : ℝ) * μ x.1 else 0) := by
        rw [← fSAD]; refine fSCg rfl fun s _ => ?_
        by_cases hsR : s ∈ R
        . simp [gFun, hsR]; ring
        . by_cases hsf : s = v_free
          . simp [gFun, hsf, hv_free_notR]
          . simp [gFun, hsR, hsf]
      rw [hsum, x.2.2.1]; have hdelta : ∑ s : P, (if s ∈ R then -(t.1 * μ x.1) else if s = v_free then t.1 * (R.card : ℝ) * μ x.1 else 0) = 0 := by
        have h1 : ∀ s : P, (if s ∈ R then -(t.1 * μ x.1) else if s = v_free then t.1 * (R.card : ℝ) * μ x.1 else 0) = (if s ∈ R then -(t.1 * μ x.1) else 0) + (if s = v_free then t.1 * (R.card : ℝ) * μ x.1 else 0) := by
          intro s; by_cases hsR : s ∈ R
          . have hne : s ≠ v_free := fun h => hv_free_notR (h ▸ hsR)
            simp [hsR, hne]
          . simp [hsR]
        simp_rw [h1]; rw [fSAD, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']; simp only [mUv, ↓reduceIte]; ring
      linarith
    . intro s hne; by_cases hsR : s ∈ R
      . exact hRsub hsR
      . by_cases hsf : s = v_free
        . exact hsf ▸ hv_free_mem
        . simp only [gFun, hsR, hsf, ↓reduceIte] at hne; exact hxσ s hne
  let Dval : UI × SR (A ++ [σ]) -> P -> ℝ := fun p =>
    if ∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ then p.2.1 else gFun p.1.1 p.2.1
  have hD_agree : ∀ p : UI × SR (A ++ [σ]), (∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ) -> gFun p.1.1 p.2.1 = p.2.1 := by
    intro p hA; have hμ0 : μ p.2.1 = 0 := hμ_zero_of_A p.2.1 hA p.2.2.1; funext s; by_cases hsR : s ∈ R
    . simp [gFun, hsR, hμ0]
    . by_cases hsf : s = v_free
      . simp [gFun, hsf, hμ0]
      . simp [gFun, hsR, hsf]
  have hD_mem : ∀ p : UI × SR (A ++ [σ]), (∀ s, 0 ≤ Dval p s) /\ (∑ s, Dval p s) = 1 ∧
        ∃ τ ∈ A ++ [σ], ∀ s, Dval p s ≠ 0 -> s ∈ τ := by
    intro p; by_cases hA : ∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ
    . simp only [Dval, hA, ↓reduceIte]; exact p.2.2
    . simp only [Dval, hA, ↓reduceIte]; have hxσ : ∀ s, p.2.1 s ≠ 0 -> s ∈ σ := by
        obtain ⟨τ, hτmem, hsupp⟩ := p.2.2.2.2; rw [lMA, List.mem_singleton] at hτmem; rcases hτmem with hτA | rfl
        . exact absurd ⟨τ, hτA, hsupp⟩ hA
        . exact hsupp
      obtain ⟨hnn, hsum, hsupp⟩ := hg_valid p.1 p.2 hxσ; exact ⟨hnn, hsum, σ, by simp, hsupp⟩
  have hD_cont : Continuous Dval := by
    let S1 : Set (UI × SR (A ++ [σ])) := Prod.snd ⁻¹' {x : SR (A ++ [σ]) | ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ}; let S2 : Set (UI × SR (A ++ [σ])) := Prod.snd ⁻¹' {x : SR (A ++ [σ]) | ∀ s, x.1 s ≠ 0 -> s ∈ σ}; have hS1 : IsClosed S1 := (isClosed_subcomplex A).preimage cSn; have hS2 : IsClosed S2 := (isClosed_simplex_sub σ).preimage cSn; have hcov : S1 ∪ S2 = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, S2]; obtain ⟨τ, hτmem, hsupp⟩ := p.2.2.2.2; rw [lMA, List.mem_singleton] at hτmem; rcases hτmem with hτA | rfl
      . exact Or.inl ⟨τ, hτA, hsupp⟩
      . exact Or.inr hsupp
    refine cCl2 hS1 hS2 hcov ?_ ?_
    . have heq : Set.EqOn Dval (fun p => p.2.1) S1 := by
        intro p hp; have hp' : ∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ := hp; change (if ∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ then p.2.1 else gFun p.1.1 p.2.1) = p.2.1; rw [if_pos hp']
      exact (csv.comp cSn).continuousOn.congr heq
    . have heq : Set.EqOn Dval (fun p => gFun p.1.1 p.2.1) S2 := by
        intro p _; simp only [Dval]; by_cases hA : ∃ τ ∈ A, ∀ s, p.2.1 s ≠ 0 -> s ∈ τ
        . rw [if_pos hA, hD_agree p hA]
        . rw [if_neg hA]
      exact hg_cont.continuousOn.congr heq
  let D : C(UI × SR (A ++ [σ]), SR (A ++ [σ])) := ⟨fun p => ⟨Dval p, hD_mem p⟩, hD_cont.subtype_mk _⟩
  have hret_mem : ∀ x : SR (A ++ [σ]), ∃ τ ∈ A, ∀ s, Dval (1, x) s ≠ 0 -> s ∈ τ := by
    intro x; by_cases hA : ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ
    . simp only [Dval, hA, ↓reduceIte]
    . simp only [Dval, hA, ↓reduceIte]; have hxσ : ∀ s, x.1 s ≠ 0 -> s ∈ σ := by
        obtain ⟨τ, hτmem, hsupp⟩ := x.2.2.2; rw [lMA, List.mem_singleton] at hτmem; rcases hτmem with hτA | rfl
        . exact absurd ⟨τ, hτA, hsupp⟩ hA
        . exact hsupp
      obtain ⟨_, _, hsupp⟩ := hg_valid 1 x hxσ; obtain ⟨v0, hv0R, hv0eq⟩ := Finset.exists_mem_eq_inf' hRne x.1; have hzero : gFun (1 : UI).1 x.1 v0 = 0 := by
        simp only [gFun, hv0R, ↓reduceIte, Set.Icc.coe_one, one_mul]; change x.1 v0 - R.inf' hRne x.1 = 0; linarith [hv0eq]
      obtain ⟨_, τ, hτA, hsub⟩ := mF.mp hv0R; refine ⟨τ, hτA, fun s hs => hsub (mE.mpr ⟨?_, hsupp s hs⟩)⟩
      rintro rfl; exact hs hzero
  let ret : C(SR (A ++ [σ]), SR A) := ⟨fun x => ⟨Dval (1, x), (hD_mem (1, x)).1, (hD_mem (1, x)).2.1, hret_mem x⟩, (hD_cont.comp (ccst.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨D, ret, ?_, ?_, ?_⟩
  . intro x; apply stE; by_cases hA : ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ
    . simp [D, Dval, hA]
    . funext s; change (if ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ then x.1 else gFun (0 : UI).1 x.1) s = x.1 s; rw [if_neg hA]; simp only [gFun, Set.Icc.coe_zero, zero_mul]; split_ifs <;> ring
  . intro x; rfl
  . intro x hA t; apply stE; simp [D, Dval, hA]
lemma contractible_of_shelling {r : ℕ} {A : List (FS P)}
    (hA : IsContractibleShelling r A) :
    ∃ (y0 : SR A) (H : C(UI × SR A, SR A)), (∀ x, H (0, x) = x) /\ (∀ x, H (1, x) = y0) /\ (∀ t, H (t, y0) = y0) := by
  induction A using List.reverseRecOn with
  | nil => exact absurd rfl hA.nonempty
  | append_singleton A' σ ih =>
    by_cases hA'nil : A' = []
    . subst hA'nil; have hcard : σ.card = r + 1 := hA.card_eq σ (by simp)
      have hne : σ.Nonempty := fCP.mp (by omega)
      obtain ⟨v0, hv₀⟩ := hne; let y0 : SR [σ] := ⟨fun s => if s = v0 then 1 else 0, fun s => by by_cases h : s = v0 <;> simp [h], by simp, σ, by simp, fun s hs => by
            by_cases h : s = v0
            . exact h ▸ hv₀
            . simp [h] at hs⟩
      let Hfun : UI × SR [σ] -> P -> ℝ := fun p s => (1 - p.1.1) * p.2.1 s + p.1.1 * y0.1 s
      have hHcont : Continuous Hfun := by
        refine cPi fun s => ?_
        have h1 : Continuous (fun p : UI × SR [σ] => (1 - p.1.1) * p.2.1 s) := (ccst.sub (csv.comp cFs)).mul
            ((cAp s).comp (csv.comp cSn))
        have h2 : Continuous (fun p : UI × SR [σ] => p.1.1 * y0.1 s) := (csv.comp cFs).mul ccst
        exact h1.add h2
      have hHmem : ∀ p : UI × SR [σ], (∀ s, 0 ≤ Hfun p s) /\ (∑ s, Hfun p s) = 1 ∧
            ∃ τ ∈ ([σ] : List (FS P)), ∀ s, Hfun p s ≠ 0 -> s ∈ τ := by
        intro p; have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1; have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2; refine ⟨fun s => by nlinarith [p.2.2.1 s, y0.2.1 s], ?_, σ, by simp, ?_⟩
        . simp only [Hfun, fSAD, <- fMSm, p.2.2.2.1, y0.2.2.1]; ring
        . intro s hne; by_contra hs; obtain ⟨τ, hτ, hsupp⟩ := p.2.2.2.2; rw [List.mem_singleton] at hτ; subst hτ; have h1 : p.2.1 s = 0 := by by_contra h; exact hs (hsupp s h)
          have h2 : y0.1 s = 0 := by
            have : s ≠ v0 := fun h => hs (h ▸ hv₀)
            simp [y0, this]
          simp [Hfun, h1, h2] at hne
      refine ⟨y0, ⟨fun p => ⟨Hfun p, hHmem p⟩, hHcont.subtype_mk _⟩, ?_, ?_, ?_⟩
      . intro x; apply stE; funext s; simp [Hfun]
      . intro x; apply stE; funext s; simp [Hfun]
      . intro t; apply stE; funext s; change (1 - t.1) * y0.1 s + t.1 * y0.1 s = y0.1 s; ring
    . have hA' : IsContractibleShelling r A' := by
        refine ⟨hA'nil, (List.nodup_append.mp hA.nodup).1, fun τ hτ => hA.card_eq τ (lMAL _ hτ), ?_⟩
        intro j hj hjp; have hj' : j < (A' ++ [σ]).length := by simp; omega
        have htake : (A' ++ [σ]).take j = A'.take j := lTAL (le_of_lt hj); have hget : (A' ++ [σ])[j] = A'[j] := lGAL hj; simpa [htake, hget] using hA.shell j hj' hjp
      obtain ⟨y0', H', hH'0, hH'1, hH'fix⟩ := ih hA'; have hlen_pos : 0 < A'.length := List.length_pos_of_ne_nil hA'nil; have hj : A'.length < (A' ++ [σ]).length := by simp
      have hsh := hA.shell A'.length hj hlen_pos; have htakeA' : (A' ++ [σ]).take A'.length = A' := by simp
      have hgetA' : (A' ++ [σ])[A'.length] = σ := by simp
      rw [htakeA', hgetA'] at hsh; obtain ⟨D, ret, hD0, hD1, hDfix⟩ := step_retract hsh.1 hsh.2.1 hsh.2.2; let incl : C(SR A', SR (A' ++ [σ])) := ⟨fun x => ⟨x.1, x.2.1, x.2.2.1,
            let ⟨τ, hτ, hs⟩ := x.2.2.2; ⟨τ, lMAL _ hτ, hs⟩⟩,
          csv.subtype_mk _⟩
      let y0 : SR (A' ++ [σ]) := incl y0'; let clamp : ℝ -> UI := fun u =>
        ⟨max 0 (min 1 u), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hclamp_cont : Continuous clamp := (ccst.max (ccst.min continuous_id)).subtype_mk _; let H1 : UI × SR (A' ++ [σ]) -> SR (A' ++ [σ]) := fun p => D (clamp (2 * p.1.1), p.2)
      let H2 : UI × SR (A' ++ [σ]) -> SR (A' ++ [σ]) := fun p => incl (H' (clamp (2 * p.1.1 - 1), ret p.2))
      let Hfun : UI × SR (A' ++ [σ]) -> SR (A' ++ [σ]) := fun p => if p.1.1 ≤ 1 / 2 then H1 p else H2 p
      have hH_cont : Continuous Hfun := by
        let S1 : Set (UI × SR (A' ++ [σ])) := {p | p.1.1 ≤ 1 / 2}; let S2 : Set (UI × SR (A' ++ [σ])) := {p | 1 / 2 ≤ p.1.1}; have hS1 : IsClosed S1 := isClosed_le (csv.comp cFs) ccst; have hS2 : IsClosed S2 := isClosed_le ccst (csv.comp cFs); have hcov : S1 ∪ S2 = Set.univ := by
          ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, S2]; exact le_total _ _
        refine cCl2 hS1 hS2 hcov ?_ ?_
        . have heq : Set.EqOn Hfun H1 S1 := fun p hp => if_pos hp
          exact (D.continuous.comp ((hclamp_cont.comp (ccst.mul (csv.comp cFs))).prodMk cSn)).continuousOn.congr heq
        . have heq : Set.EqOn Hfun H2 S2 := by
            intro p hp; simp only [Hfun]; by_cases hle : p.1.1 ≤ 1 / 2
            . rw [if_pos hle]; have heq12 : p.1.1 = 1 / 2 := le_antisymm hle hp; have hc1 : clamp (2 * p.1.1) = 1 := by
                apply stE; simp [clamp, heq12]
              have hc0 : clamp (2 * p.1.1 - 1) = 0 := by
                apply stE; simp [clamp, heq12]
              apply stE; simp only [H1, H2, hc1, hc0, hH'0, incl, ContinuousMap.coe_mk]; exact hD1 p.2
            . rw [if_neg hle]
          exact (incl.continuous.comp (H'.continuous.comp ((hclamp_cont.comp ((ccst.mul (csv.comp cFs)).sub ccst)).prodMk (ret.continuous.comp cSn)))).continuousOn.congr heq
      refine ⟨y0, ⟨Hfun, hH_cont⟩, ?_, ?_, ?_⟩
      . intro x; have h0 : (0 : UI).1 ≤ 1 / 2 := by norm_num
        have hc0 : clamp (2 * (0 : UI).1) = 0 := by apply stE; simp [clamp]
        change (if (0 : UI).1 ≤ 1 / 2 then H1 (0, x) else H2 (0, x)) = x; rw [if_pos h0]; simp only [H1, hc0, hD0]
      . intro x; have h1 : ¬ ((1 : UI).1 ≤ 1 / 2) := by norm_num
        have hc1 : clamp (2 * (1 : UI).1 - 1) = 1 := by apply stE; simp [clamp]; norm_num
        change (if (1 : UI).1 ≤ 1 / 2 then H1 (1, x) else H2 (1, x)) = y0; rw [if_neg h1]; simp only [H2, hc1, hH'1, y0]
      . intro t; have hy0A : ∃ τ ∈ A', ∀ s, y0.1 s ≠ 0 -> s ∈ τ := y0'.2.2.2; have hret_y0 : ret y0 = y0' := by
          apply stE; rw [← hD1 y0, hDfix y0 hy0A 1]; rfl
        change (if t.1 ≤ 1 / 2 then H1 (t, y0) else H2 (t, y0)) = y0; by_cases hle : t.1 ≤ 1 / 2
        . rw [if_pos hle]; exact hDfix y0 hy0A _
        . rw [if_neg hle]; simp only [H2, hret_y0, hH'fix, y0]
abbrev StdS (r : ℕ) : Type :=
  {t : Fin (r + 1) -> ℝ // (∀ i, 0 ≤ t i) /\ (∑ i, t i) = 1}
abbrev UBR (r : ℕ) : Type :=
  {w : Fin r -> ℝ // (∑ i, w i ^ 2) ≤ 1}
noncomputable def eN {r : ℕ} (w : Fin r -> ℝ) : ℝ := Real.sqrt (∑ i, w i ^ 2)
lemma eNnn {r : ℕ} (w : Fin r -> ℝ) : 0 ≤ eN w := Real.sqrt_nonneg _
lemma eNsq {r : ℕ} (w : Fin r -> ℝ) : eN w ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt (fSNn fun _ _ => sq_nonneg _)
lemma abs_le_euclidNorm {r : ℕ} (w : Fin r -> ℝ) (i : Fin r) : |w i| ≤ eN w := by
  have h1 : w i ^ 2 ≤ ∑ j : Fin r, w j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (mUv i)
  have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq_eq_abs] at h2
lemma euclidNorm_eq_zero {r : ℕ} {w : Fin r -> ℝ} : eN w = 0 ↔ w = 0 := by
  constructor
  . intro h; funext i; have hle := abs_le_euclidNorm w i; rw [h] at hle; exact abs_nonpos_iff.mp hle
  . rintro rfl; simp [eN]
lemma ceN (r : ℕ) : Continuous (eN (r := r)) := Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (cAp i).pow 2)
lemma eNle1 {r : ℕ} (w : UBR r) : eN w.1 ≤ 1 := by
  calc eN w.1 = Real.sqrt (∑ i, w.1 i ^ 2) := rfl
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt w.2
    _ = 1 := Real.sqrt_one
lemma eNsm {r : ℕ} {c : ℝ} (hc : 0 ≤ c) (w : Fin r -> ℝ) : eN (fun i => c * w i) = c * eN w := by
  unfold eN; have h : ∑ i : Fin r, (c * w i) ^ 2 = c ^ 2 * ∑ i : Fin r, w i ^ 2 := by
    rw [fMSm]; refine fSCg rfl fun i _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
noncomputable def s2bVl {r : ℕ} (t : StdS r) : Fin r -> ℝ :=
  let c : ℝ := 1 / (r + 1 : ℝ)
  let m : ℝ := Finset.univ.inf' fUN t.1
  let ρ : ℝ := 1 - (r + 1 : ℝ) * m
  let L : Fin r -> ℝ := fun i => t.1 i.succ - c
  let nL : ℝ := eN L
  fun i => if nL = 0 then 0 else (ρ / nL) * L i
lemma simplexToBall_norm {r : ℕ} (t : StdS r) : eN (s2bVl t) = 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN t.1 := by
  set c : ℝ := 1 / (r + 1 : ℝ); set m : ℝ := Finset.univ.inf' fUN t.1; set ρ : ℝ := 1 - (r + 1 : ℝ) * m; set L : Fin r -> ℝ := fun i => t.1 i.succ - c
  set nL : ℝ := eN L; have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hm_le : (r + 1 : ℝ) * m ≤ 1 := by
    have hsum : ∑ _i : Fin (r + 1), m ≤ ∑ i : Fin (r + 1), t.1 i := Finset.sum_le_sum fun i _ => Finset.inf'_le t.1 (mUv i)
    simp only [Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, t.2.2] at hsum; exact hsum
  have hρ_nn : 0 ≤ ρ := by linarith
  by_cases hnL : nL = 0
  . have hL0 : L = 0 := euclidNorm_eq_zero.mp hnL; have ht_succ : ∀ i : Fin r, t.1 i.succ = c := fun i => by
      have : L i = 0 := congrFun hL0 i; linarith
    have ht0 : t.1 0 = c := by
      have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum; simp_rw [ht_succ] at hsum; simp only [Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul] at hsum; have hc : (r + 1 : ℝ) * c = 1 := by simp only [c]; field_simp [hrpos.ne']
      linarith
    have ht_all : ∀ j : Fin (r + 1), t.1 j = c := fun j =>
      Fin.cases ht0 ht_succ j
    have hm_eq : m = c := by
      apply le_antisymm
      . calc m ≤ t.1 0 := Finset.inf'_le t.1 (mUv 0)
          _ = c := ht0
      . exact Finset.le_inf' fUN _ fun j _ => le_of_eq (ht_all j).symm
    have hρ0 : ρ = 0 := by simp only [ρ, hm_eq, c]; field_simp [hrpos.ne']; ring
    have hval0 : s2bVl t = 0 := funext fun i => by
      change (if nL = 0 then 0 else _) = 0; rw [if_pos hnL]
    rw [hval0, hρ0]; simp [eN]
  . have hnL_pos : 0 < nL := lt_of_le_of_ne (eNnn L) (Ne.symm hnL); have heq : s2bVl t = fun i => (ρ / nL) * L i := by
      funext i; simp only [s2bVl, hnL, ↓reduceIte, c, m, ρ, L, nL]
    rw [heq, eNsm (div_nonneg hρ_nn hnL_pos.le)]; change ρ / nL * nL = ρ
    field_simp [hnL]
lemma simplexToBall_mem {r : ℕ} (t : StdS r) : (∑ i, s2bVl t i ^ 2) ≤ 1 := by
  rw [← eNsq, simplexToBall_norm]; have hm_nn : 0 ≤ Finset.univ.inf' fUN t.1 := Finset.le_inf' fUN _ fun j _ => t.2.1 j
  have hsum : ∑ _i : Fin (r + 1), Finset.univ.inf' fUN t.1 ≤ ∑ i, t.1 i := Finset.sum_le_sum fun i _ => Finset.inf'_le t.1 (mUv i)
  simp only [Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, t.2.2] at hsum; have hρ0 : 0 ≤ 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN t.1 := by linarith
  have hρ1 : 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN t.1 ≤ 1 := by nlinarith
  nlinarith
lemma continuous_simplexToBallVal (r : ℕ) : Continuous (s2bVl (r := r)) := by
  refine cPi fun i => continuous_iff_continuousAt.mpr fun t0 => ?_
  set c : ℝ := 1 / (r + 1 : ℝ); let L : StdS r -> Fin r -> ℝ := fun t j => t.1 j.succ - c
  let nL : StdS r -> ℝ := fun t => eN (L t)
  let ρ : StdS r -> ℝ := fun t => 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN t.1
  have hLcont : Continuous L := cPi fun j => ((cAp j.succ).comp csv).sub ccst
  have hnLcont : Continuous nL := (ceN r).comp hLcont; have hρcont : Continuous ρ := ccst.sub (ccst.mul (continuous_finset_inf' fUN fun j _ =>
        (cAp j).comp csv))
  by_cases hnL0 : nL t0 = 0
  . refine cAtLe (g := ρ) ?_ ?_ hρcont.continuousAt ?_
    . change (if nL t0 = 0 then 0 else (ρ t0 / nL t0) * L t0 i) = 0; rw [if_pos hnL0]
    . have hnorm := simplexToBall_norm t0; have hval0 : s2bVl t0 = 0 := funext fun j => by
        change (if nL t0 = 0 then 0 else (ρ t0 / nL t0) * L t0 j) = 0; rw [if_pos hnL0]
      rw [hval0] at hnorm; simp [eN] at hnorm; exact hnorm.symm
    . intro t
      calc |s2bVl t i| ≤ eN (s2bVl t) := abs_le_euclidNorm _ i
        _ = ρ t := simplexToBall_norm t
  . have hopen : {t : StdS r | nL t ≠ 0} ∈ nhds t0 := (isOpen_ne.preimage hnLcont).mem_nhds hnL0; have hcontAt : ContinuousAt (fun t => (ρ t / nL t) * L t i) t0 := ((hρcont.continuousAt.div hnLcont.continuousAt hnL0).mul ((cAp i).comp hLcont).continuousAt)
    refine hcontAt.congr ?_
    filter_upwards [hopen] with t ht
    change (ρ t / nL t) * L t i = if nL t = 0 then 0 else (ρ t / nL t) * L t i; rw [if_neg ht]
noncomputable def s2b (r : ℕ) : C(StdS r, UBR r) := ⟨fun t => ⟨s2bVl t, simplexToBall_mem t⟩, (continuous_simplexToBallVal r).subtype_mk _⟩
noncomputable def b2sV {r : ℕ} (w : UBR r) : Fin (r + 1) -> ℝ := Fin.cons (- ∑ i : Fin r, w.1 i) w.1
noncomputable def b2sM {r : ℕ} (w : UBR r) : ℝ := Finset.univ.sup' fUN (fun j => - b2sV w j)
noncomputable def b2sVl {r : ℕ} (w : UBR r) : Fin (r + 1) -> ℝ :=
  let c : ℝ := 1 / (r + 1 : ℝ)
  fun j => if b2sM w = 0 then c
    else c + (eN w.1 / ((r + 1 : ℝ) * b2sM w)) * b2sV w j
lemma ballToSimplex_M_pos {r : ℕ} {w : UBR r} (hw : w.1 ≠ 0) : 0 < b2sM w := by
  unfold b2sM b2sV; set v : Fin (r + 1) -> ℝ := Fin.cons (- ∑ i : Fin r, w.1 i) w.1; have hvsum : ∑ j : Fin (r + 1), v j = 0 := by
    rw [Fin.sum_univ_succ]; simp [v]
  have hvne : ∃ j, v j ≠ 0 := by
    have : ∃ i : Fin r, w.1 i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨i, hi⟩ := this; exact ⟨i.succ, by simpa [v] using hi⟩
  have hneg : ∃ j, v j < 0 := by
    by_contra h; push Not at h
    have hall0 : ∀ j ∈ Finset.univ, v j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hvsum
    obtain ⟨j, hj⟩ := hvne; exact hj (hall0 j (mUv j))
  obtain ⟨j, hj⟩ := hneg; exact ltLL (neg_pos.mpr hj) (Finset.le_sup' (fun k => - v k) (mUv j))
lemma ballToSimplex_mem {r : ℕ} (w : UBR r) : (∀ j, 0 ≤ b2sVl w j) /\ (∑ j, b2sVl w j) = 1 := by
  set c : ℝ := 1 / (r + 1 : ℝ); set v : Fin (r + 1) -> ℝ := b2sV w; set M : ℝ := b2sM w; have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hcpos : 0 < c := by positivity
  have hvsum : ∑ j : Fin (r + 1), v j = 0 := by
    rw [Fin.sum_univ_succ]; simp [v, b2sV]
  by_cases hM : M = 0
  . refine ⟨fun j => ?_, ?_⟩
    . change 0 ≤ if M = 0 then c else _; rw [if_pos hM]; exact hcpos.le
    . have hfn : b2sVl w = fun _ => c := funext fun j => by
        change (if M = 0 then c else _) = c; rw [if_pos hM]
      rw [hfn, Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; simp only [c]; field_simp [hrpos.ne']
  . have hwne : w.1 ≠ 0 := by
      rintro hw0; apply hM; have hv0 : v = 0 := funext fun j => Fin.cases (by simp [v, b2sV, hw0]) (fun i => by simp [v, b2sV, hw0]) j
      apply le_antisymm
      . exact Finset.sup'_le fUN _ fun j _ => by change - v j ≤ 0; simp [hv0]
      . exact le_trans (by change 0 ≤ - v 0; simp [hv0]) (Finset.le_sup' (fun j => - v j) (mUv 0))
    have hMpos : 0 < M := ballToSimplex_M_pos hwne; have hnw_le : eN w.1 ≤ 1 := eNle1 w; have hnw_nn : 0 ≤ eN w.1 := eNnn w.1; refine ⟨?_, ?_⟩
    . intro j; change 0 ≤ if M = 0 then c else c + (eN w.1 / ((r + 1 : ℝ) * M)) * v j; rw [if_neg hM]; have hle : - v j ≤ M := Finset.le_sup' (fun k => - b2sV w k) (mUv j)
      have hvj : - M ≤ v j := by linarith
      have h1 : -(eN w.1 / (r + 1 : ℝ)) ≤ (eN w.1 / ((r + 1 : ℝ) * M)) * v j := by
        have hmul := mul_le_mul_of_nonneg_left hvj
          (div_nonneg hnw_nn (mul_pos hrpos hMpos).le)
        calc -(eN w.1 / (r + 1 : ℝ))
            = eN w.1 / ((r + 1 : ℝ) * M) * -M := by field_simp [hMpos.ne', hrpos.ne']
          _ ≤ eN w.1 / ((r + 1 : ℝ) * M) * v j := hmul
      have h2 : eN w.1 / (r + 1 : ℝ) ≤ c := div_le_div_of_nonneg_right hnw_le hrpos.le; linarith
    . have hfn : b2sVl w = fun j => c + (eN w.1 / ((r + 1 : ℝ) * M)) * v j :=
        funext fun j => by change (if M = 0 then c else c + (eN w.1 / ((r + 1 : ℝ) * M)) * v j) = _; rw [if_neg hM]
      rw [hfn, fSAD, <- fMSm, hvsum, mul_zero, add_zero, Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; simp only [c]; field_simp [hrpos.ne']
lemma continuous_ballToSimplexV (r : ℕ) : Continuous (b2sV (r := r)) := by
  refine cPi fun k => Fin.cases ?_ ?_ k
  . exact (continuous_finsetSum _ fun i _ =>
      (cAp i).comp csv).neg
  . intro i; exact (cAp i).comp csv
lemma continuous_ballToSimplexM (r : ℕ) : Continuous (b2sM (r := r)) := continuous_finset_sup' fUN fun k _ =>
    ((cAp k).comp (continuous_ballToSimplexV r)).neg
lemma continuous_ballToSimplexVal (r : ℕ) : Continuous (b2sVl (r := r)) := by
  refine cPi fun j => continuous_iff_continuousAt.mpr fun w0 => ?_
  set c : ℝ := 1 / (r + 1 : ℝ); have hvcont := continuous_ballToSimplexV r; have hMcont := continuous_ballToSimplexM r; by_cases hM0 : b2sM w0 = 0
  . have hw00 : w0.1 = 0 := by
      by_contra hne; exact (ballToSimplex_M_pos hne).ne' hM0
    have hf0 : b2sVl w0 j - c = 0 := by
      unfold b2sVl; rw [if_pos hM0]; ring
    have hg0 : eN w0.1 = 0 := by simp [hw00, eN]
    have hg_cont : ContinuousAt (fun w : UBR r => eN w.1) w0 := ((ceN r).comp csv).continuousAt
    have hshift : ContinuousAt (fun w : UBR r => b2sVl w j - c) w0 := by
      refine cAtLe (f := fun w : UBR r => b2sVl w j - c)
        (g := fun w : UBR r => eN w.1) hf0 hg0 hg_cont fun w => ?_
      by_cases hMw : b2sM w = 0
      . unfold b2sVl; rw [if_pos hMw]; simp [c, eNnn]
      . have hwne : w.1 ≠ 0 := by
          rintro hw0; apply hMw; have hv0 : b2sV w = 0 := funext fun k =>
            Fin.cases (by simp [b2sV, hw0]) (fun i => by simp [b2sV, hw0]) k
          unfold b2sM; apply le_antisymm
          . exact Finset.sup'_le fUN _ fun k _ => by simp [hv0]
          . exact le_trans (by simp [hv0]) (Finset.le_sup' (fun k => - b2sV w k) (mUv 0))
        have hMpos : 0 < b2sM w := ballToSimplex_M_pos hwne; have hle_neg : ∀ k, - b2sV w k ≤ b2sM w := fun k => Finset.le_sup' (fun k' => - b2sV w k') (mUv k)
        have hvsum : ∑ k : Fin (r + 1), b2sV w k = 0 := by
          rw [Fin.sum_univ_succ]; simp [b2sV]
        have hv_upper : b2sV w j ≤ (r : ℝ) * b2sM w := by
          have h1 : b2sV w j = ∑ k ∈ Finset.univ.erase j, (- b2sV w k) := by
            rw [Finset.sum_neg_distrib]; have hadd := Finset.add_sum_erase Finset.univ (b2sV w) (mUv j); linarith
          rw [h1]
          calc ∑ k ∈ Finset.univ.erase j, (- b2sV w k)
              ≤ ∑ _k ∈ Finset.univ.erase j, b2sM w := Finset.sum_le_sum fun k _ => hle_neg k
            _ = (r : ℝ) * b2sM w := by
              simp [cEr (mUv j)]
        have hv_abs : |b2sV w j| ≤ (r + 1 : ℝ) * b2sM w := by
          rw [abs_le]; constructor <;> nlinarith [hle_neg j, hv_upper]
        have hdiff : b2sVl w j - c = (eN w.1 / ((r + 1 : ℝ) * b2sM w)) * b2sV w j := by
          unfold b2sVl; rw [if_neg hMw]; ring
        have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
        rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (eNnn _) (mul_pos hrpos hMpos).le)]
        calc eN w.1 / ((r + 1 : ℝ) * b2sM w) * |b2sV w j|
            ≤ eN w.1 / ((r + 1 : ℝ) * b2sM w) * ((r + 1 : ℝ) * b2sM w) := mul_le_mul_of_nonneg_left hv_abs (div_nonneg (eNnn _) (mul_pos hrpos hMpos).le)
          _ = eN w.1 := by field_simp [hMpos.ne', hrpos.ne']
    have hadd := hshift.add (continuousAt_const (y := c)); exact hadd.congr (Filter.Eventually.of_forall fun w => by simp)
  . have hopen : {w : UBR r | b2sM w ≠ 0} ∈ nhds w0 := (isOpen_ne.preimage hMcont).mem_nhds hM0; have hden_ne : ((r + 1 : ℝ) * b2sM w0) ≠ 0 := mul_ne_zero (by positivity) hM0
    have hcontAt : ContinuousAt
        (fun w : UBR r => c + (eN w.1 / ((r + 1 : ℝ) * b2sM w)) * b2sV w j) w0 :=
      continuousAt_const.add
        ((((ceN r).comp csv).continuousAt.div (continuousAt_const.mul hMcont.continuousAt) hden_ne).mul ((cAp j).comp hvcont).continuousAt)
    refine hcontAt.congr ?_
    filter_upwards [hopen] with w hw
    simp only [b2sVl, hw, ↓reduceIte, c]
noncomputable def b2s (r : ℕ) : C(UBR r, StdS r) := ⟨fun w => ⟨b2sVl w, ballToSimplex_mem w⟩, (continuous_ballToSimplexVal r).subtype_mk _⟩
lemma b2s_s2b {r : ℕ} (t : StdS r) : b2s r (s2b r t) = t := by
  apply stE; set c : ℝ := 1 / (r + 1 : ℝ); set m : ℝ := Finset.univ.inf' fUN t.1; set ρ : ℝ := 1 - (r + 1 : ℝ) * m; set L : Fin r -> ℝ := fun i => t.1 i.succ - c
  set nL : ℝ := eN L; have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hc_mul : (r + 1 : ℝ) * c = 1 := by simp only [c]; field_simp [hrpos.ne']
  by_cases hnL : nL = 0
  . have hL0 : L = 0 := euclidNorm_eq_zero.mp hnL; have ht_succ : ∀ i : Fin r, t.1 i.succ = c := fun i => by
      have : L i = 0 := congrFun hL0 i; linarith
    have ht0 : t.1 0 = c := by
      have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum; simp_rw [ht_succ] at hsum; simp only [Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
    have hw0 : (s2b r t).1 = 0 := funext fun i => by
      change (if nL = 0 then 0 else _) = 0; rw [if_pos hnL]
    have hM0 : b2sM (s2b r t) = 0 := by
      have hv0 : b2sV (s2b r t) = 0 :=
        funext fun j => Fin.cases (by simp [b2sV, hw0]) (fun i => by simp [b2sV, hw0]) j
      unfold b2sM; apply le_antisymm
      . exact Finset.sup'_le fUN _ fun j _ => by simp [hv0]
      . exact le_trans (by change 0 ≤ - b2sV (s2b r t) 0; simp [hv0])
          (Finset.le_sup' (fun j => - b2sV (s2b r t) j) (mUv 0))
    funext j; change b2sVl (s2b r t) j = t.1 j; unfold b2sVl; rw [if_pos hM0]; refine Fin.cases ht0.symm (fun i => (ht_succ i).symm) j
  . have hnL_pos : 0 < nL := lt_of_le_of_ne (eNnn L) (Ne.symm hnL); have hρ_pos : 0 < ρ := by
      by_contra hle; push Not at hle
      have hsum : ∑ _i : Fin (r + 1), m ≤ ∑ i, t.1 i := Finset.sum_le_sum fun i _ => Finset.inf'_le t.1 (mUv i)
      simp only [Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, t.2.2] at hsum; have hm_eq : m = c := by
        have hrm : (r + 1 : ℝ) * m = 1 := le_antisymm hsum (by linarith)
        have : (r + 1 : ℝ) * (m - c) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        . exact absurd h hrpos.ne'
        . linarith
      have hall_ge : ∀ j, c ≤ t.1 j := fun j => hm_eq ▸ Finset.inf'_le t.1 (mUv j)
      have hall_eq : ∀ j ∈ Finset.univ, t.1 j - c = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by linarith [hall_ge j]).mp ?_
        rw [Finset.sum_sub_distrib, t.2.2, Finset.sum_const, cUv, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; linarith
      apply hnL; rw [euclidNorm_eq_zero]; funext i; exact hall_eq i.succ (mUv _)
    set k : ℝ := ρ / nL; have hk_pos : 0 < k := div_pos hρ_pos hnL_pos; have hw_eq : (s2b r t).1 = fun i => k * (t.1 i.succ - c) := funext fun i => by
      change (if nL = 0 then 0 else k * (t.1 i.succ - c)) = _; rw [if_neg hnL]
    have hv_eq : b2sV (s2b r t) = fun j => k * (t.1 j - c) := by
      funext j; refine Fin.cases ?_ ?_ j
      . simp only [b2sV, Fin.cons_zero, hw_eq, <- fMSm]; have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum; have hsub : ∑ i : Fin r, (t.1 i.succ - c) = (1 - t.1 0) - (r : ℝ) * c := by
          rw [Finset.sum_sub_distrib]; simp; linarith
        rw [hsub]; have hrc : (r : ℝ) * c = 1 - c := by linarith [hc_mul]
        rw [hrc]; ring
      . intro i; simp [b2sV, hw_eq]
    have hM_eq : b2sM (s2b r t) = k * (c - m) := by
      unfold b2sM; simp_rw [hv_eq]; apply le_antisymm
      . refine Finset.sup'_le fUN _ fun j _ => ?_
        have hmj : m ≤ t.1 j := Finset.inf'_le t.1 (mUv j)
        nlinarith
      . obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' fUN t.1
        calc k * (c - m) = - (k * (t.1 j0 - c)) := by rw [← hj0]; ring
          _ ≤ _ := Finset.le_sup' (fun j => - (k * (t.1 j - c))) (mUv j0)
    have hrcm : (r + 1 : ℝ) * (c - m) = ρ := by linarith
    have hM_pos : 0 < k * (c - m) := mul_pos hk_pos (by nlinarith)
    have hnorm : eN (s2b r t).1 = ρ := simplexToBall_norm t; funext j; change b2sVl (s2b r t) j = t.1 j; unfold b2sVl; rw [hM_eq, if_neg hM_pos.ne', hnorm, hv_eq]; have hratio : ρ / ((r + 1 : ℝ) * (k * (c - m))) * k = 1 := by
      have hden : (r + 1 : ℝ) * (k * (c - m)) = k * ρ := by rw [← hrcm]; ring
      rw [hden]
      field_simp [hk_pos.ne', hρ_pos.ne']
    calc c + ρ / ((r + 1 : ℝ) * (k * (c - m))) * (k * (t.1 j - c))
        = c + (ρ / ((r + 1 : ℝ) * (k * (c - m))) * k) * (t.1 j - c) := by ring
      _ = t.1 j := by rw [hratio]; ring
lemma s2b_b2s {r : ℕ} (w : UBR r) : s2b r (b2s r w) = w := by
  apply stE; set c : ℝ := 1 / (r + 1 : ℝ); set v : Fin (r + 1) -> ℝ := b2sV w; set M : ℝ := b2sM w; have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hc_mul : (r + 1 : ℝ) * c = 1 := by simp only [c]; field_simp [hrpos.ne']
  by_cases hw0 : w.1 = 0
  . have hM0 : M = 0 := by
      have hv0 : v = 0 := funext fun j => Fin.cases (by simp [v, b2sV, hw0]) (fun i => by simp [v, b2sV, hw0]) j
      apply le_antisymm
      . exact Finset.sup'_le fUN _ fun j _ => by change - v j ≤ 0; simp [hv0]
      . exact le_trans (by change 0 ≤ - v 0; simp [hv0]) (Finset.le_sup' (fun j => - v j) (mUv 0))
    have ht_eq : (b2s r w).1 = fun _ => c := funext fun j => by
      change (if M = 0 then c else _) = c; rw [if_pos hM0]
    have hL0 : (fun i : Fin r => (b2s r w).1 i.succ - c) = 0 := funext fun i => by
      simp [ht_eq]
    have hnL0 : eN (fun i : Fin r => (b2s r w).1 i.succ - c) = 0 := by
      rw [hL0]; simp [eN]
    funext i; change (if eN (fun i : Fin r => (b2s r w).1 i.succ - c) = 0 then 0 else _) = w.1 i
    rw [if_pos hnL0, hw0]; rfl
  . have hMpos : 0 < M := ballToSimplex_M_pos hw0; have hnw_pos : 0 < eN w.1 := lt_of_le_of_ne (eNnn w.1) (Ne.symm (mt euclidNorm_eq_zero.mp hw0)); set α : ℝ := eN w.1 / ((r + 1 : ℝ) * M); have hα_pos : 0 < α := div_pos hnw_pos (mul_pos hrpos hMpos); have ht_eq : (b2s r w).1 = fun j => c + α * v j := funext fun j => by
      change (if M = 0 then c else c + α * v j) = _; rw [if_neg hMpos.ne']
    have hL_eq : (fun i : Fin r => (b2s r w).1 i.succ - c) = fun i => α * w.1 i := by
      funext i; simp [ht_eq, v, b2sV]
    have hnL_eq : eN (fun i : Fin r => (b2s r w).1 i.succ - c) = α * eN w.1 := by
      rw [hL_eq, eNsm hα_pos.le]
    have hm_eq : Finset.univ.inf' fUN (b2s r w).1 = c - α * M := by
      rw [ht_eq]; apply le_antisymm
      . obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' fUN (fun j => - v j)
        have hMv : M = - v j0 := hj0
        calc Finset.univ.inf' fUN (fun j => c + α * v j)
            ≤ c + α * v j0 := Finset.inf'_le _ (mUv j0)
          _ = c - α * M := by rw [hMv]; ring
      . refine Finset.le_inf' fUN _ fun j _ => ?_
        have hle : - v j ≤ M := Finset.le_sup' (fun k => - b2sV w k) (mUv j)
        nlinarith
    have hρ_eq : 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN (b2s r w).1 = eN w.1 := by
      rw [hm_eq]; have hαM : (r + 1 : ℝ) * (α * M) = eN w.1 := by
        simp only [α]; field_simp [hrpos.ne', hMpos.ne']
      linarith
    have hnL_ne : eN (fun i : Fin r => (b2s r w).1 i.succ - c) ≠ 0 := by
      rw [hnL_eq]; exact mul_ne_zero hα_pos.ne' hnw_pos.ne'
    funext i; change (if eN (fun i : Fin r => (b2s r w).1 i.succ - c) = 0 then 0 else _) = w.1 i
    rw [if_neg hnL_ne, hρ_eq, hnL_eq]; have hLi : (b2s r w).1 i.succ - 1 / (r + 1 : ℝ) = α * w.1 i := congrFun hL_eq i; dsimp only; rw [hLi]
    field_simp [hα_pos.ne', hnw_pos.ne']
noncomputable def b2spV {r : ℕ} (w : UBR r) : Fin (r + 1) -> ℝ :=
  let ρ := eN w.1
  Fin.cons (2 * ρ - 1) (fun i =>
    if ρ = 0 then 0 else (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) * w.1 i)
lemma ballToSphere_mem {r : ℕ} (w : UBR r) : (∑ j : Fin (r + 1), b2spV w j ^ 2) = 1 := by
  set ρ := eN w.1; have hρ0 : 0 ≤ ρ := eNnn w.1; have hρ1 : ρ ≤ 1 := eNle1 w; rw [Fin.sum_univ_succ]; simp only [b2spV, Fin.cons_zero, Fin.cons_succ]; by_cases h0 : ρ = 0
  . simp [h0, ρ]
  . have hmul : ∑ i : Fin r, (if ρ = 0 then 0 else 2 * Real.sqrt (ρ * (1 - ρ)) / ρ * w.1 i) ^ 2 = (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) ^ 2 * ∑ i : Fin r, w.1 i ^ 2 := by
      rw [fMSm]; refine fSCg rfl fun i _ => by rw [if_neg h0]; ring
    change (2 * ρ - 1) ^ 2 + ∑ i : Fin r, (if ρ = 0 then 0 else 2 * Real.sqrt (ρ * (1 - ρ)) / ρ * w.1 i) ^ 2 = 1; rw [hmul, <- eNsq]; have hsq : Real.sqrt (ρ * (1 - ρ)) ^ 2 = ρ * (1 - ρ) := Real.sq_sqrt (mul_nonneg hρ0 (by linarith))
    have h2 : (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) ^ 2 * ρ ^ 2 = 4 * ρ * (1 - ρ) := by
      have : (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) ^ 2 * ρ ^ 2 = 4 * Real.sqrt (ρ * (1 - ρ)) ^ 2 := by field_simp [h0]; ring
      rw [this, hsq]; ring
    change (2 * ρ - 1) ^ 2 + (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) ^ 2 * ρ ^ 2 = 1; rw [h2]; ring
lemma continuous_ballToSphereVal (r : ℕ) : Continuous (b2spV (r := r)) := by
  refine cPi fun j => Fin.cases ?_ ?_ j
  . simp only [b2spV, Fin.cons_zero]; exact (ccst.mul ((ceN r).comp csv)).sub
      ccst
  . intro i; simp only [b2spV, Fin.cons_succ]; refine continuous_iff_continuousAt.mpr fun w0 => ?_
    let ρ : UBR r -> ℝ := fun w => eN w.1
    have hρcont : Continuous ρ := (ceN r).comp csv; by_cases h0 : ρ w0 = 0
    . refine cAtLe (g := fun w => 2 * Real.sqrt (ρ w * (1 - ρ w))) ?_ ?_ ?_ ?_
      . simp [h0, ρ]
      . simp [h0, ρ]
      . exact (ccst.mul (Real.continuous_sqrt.comp (hρcont.mul (ccst.sub hρcont)))).continuousAt
      . intro w; by_cases hw : ρ w = 0
        . simp [hw, ρ]
        . have hρpos : 0 < ρ w := lt_of_le_of_ne (eNnn w.1) (Ne.symm hw); simp only [hw, ↓reduceIte, ρ]; rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hρpos.le)]
          calc 2 * Real.sqrt (eN w.1 * (1 - eN w.1)) / eN w.1 * |w.1 i|
              ≤ 2 * Real.sqrt (eN w.1 * (1 - eN w.1)) / eN w.1 *
                eN w.1 :=
                mul_le_mul_of_nonneg_left (abs_le_euclidNorm w.1 i) (by positivity)
            _ = 2 * Real.sqrt (eN w.1 * (1 - eN w.1)) := by
                have hne : eN w.1 ≠ 0 := hρpos.ne'
                field_simp [hne]
    . have hopen : {w : UBR r | ρ w ≠ 0} ∈ nhds w0 := (isOpen_ne.preimage hρcont).mem_nhds h0; have hcontAt : ContinuousAt
          (fun w : UBR r => (2 * Real.sqrt (ρ w * (1 - ρ w)) / ρ w) * w.1 i) w0 :=
        (((ccst.mul (Real.continuous_sqrt.comp (hρcont.mul (ccst.sub hρcont)))).continuousAt.div hρcont.continuousAt h0).mul ((cAp i).comp csv).continuousAt)
      refine hcontAt.congr ?_
      filter_upwards [hopen] with w hw
      simp [hw, ρ]
noncomputable def ballToSphere (r : ℕ) : C(UBR r, Sphere r) := ⟨fun w => ⟨b2spV w, ballToSphere_mem w⟩, (continuous_ballToSphereVal r).subtype_mk _⟩
lemma ballToSphere_boundary {r : ℕ} {w : UBR r} (hw : eN w.1 = 1) : ballToSphere r w = pole r := by
  apply stE; funext j; refine Fin.cases ?_ ?_ j
  . simp [ballToSphere, b2spV, pole, hw]; norm_num
  . intro i; simp [ballToSphere, b2spV, pole, hw]
noncomputable def f2st {F : List (FS P)} {r : ℕ} (σ : FS P)
    (e : Fin (r + 1) ≃ σ) (x : SR F) (hx : ∀ s, x.1 s ≠ 0 -> s ∈ σ) : StdS r :=
  ⟨fun i => x.1 (e i).1, fun i => x.2.1 _, by
      have h1 : ∑ i : Fin (r + 1), x.1 (e i).1 = ∑ s ∈ σ, x.1 s := by
        rw [← fSAt σ (fun s => x.1 s)]
        exact Fintype.sum_equiv e (fun i => x.1 (e i).1) (fun s => x.1 s.1) (fun _ => rfl)
      rw [h1]; have h2 : ∑ s ∈ σ, x.1 s = ∑ s : P, x.1 s := fSSb (Finset.subset_univ σ) fun s _ hs => by
          by_contra hne; exact hs (hx s hne)
      rw [h2, x.2.2.1]⟩
noncomputable def st2fV {r : ℕ} (σ : FS P) (e : Fin (r + 1) ≃ σ)
    (t : StdS r) : P -> ℝ :=
  fun s => if hs : s ∈ σ then t.1 (e.symm ⟨s, hs⟩) else 0
lemma st2fVp {r : ℕ} (σ : FS P) (e : Fin (r + 1) ≃ σ) (t : StdS r) : (∀ s, 0 ≤ st2fV σ e t s) /\ (∑ s, st2fV σ e t s) = 1 ∧
      ∀ s, st2fV σ e t s ≠ 0 -> s ∈ σ := by
  refine ⟨fun s => by unfold st2fV; split_ifs; exact t.2.1 _; rfl, ?_, ?_⟩
  . have h1 : ∑ s : P, st2fV σ e t s = ∑ s ∈ σ, st2fV σ e t s := (fSSb (Finset.subset_univ σ) fun s _ hs => by simp [st2fV, hs]).symm
    rw [h1, <- fSAt σ]; have h2 : ∑ s ∈ σ.attach, st2fV σ e t s.1 = ∑ s : σ, t.1 (e.symm s) := fSCg rfl fun s _ => by simp [st2fV, s.2]
    rw [h2]; exact (Fintype.sum_equiv e.symm (fun s => t.1 (e.symm s)) t.1 (fun _ => rfl)).trans t.2.2
  . intro s hne; unfold st2fV at hne; split_ifs at hne with hs; exact hs; exact absurd rfl hne
omit [Fintype P] in
lemma continuous_stdToFacetVal {r : ℕ} (σ : FS P) (e : Fin (r + 1) ≃ σ) : Continuous (st2fV σ e) := by
  refine cPi fun s => ?_
  unfold st2fV; by_cases hs : s ∈ σ
  . simp only [hs, ↓reduceDIte]; exact (cAp (e.symm ⟨s, hs⟩)).comp csv
  . simp only [hs, ↓reduceDIte]; exact ccst
lemma st2f_f2st {F : List (FS P)} {r : ℕ} (σ : FS P)
    (e : Fin (r + 1) ≃ σ) (x : SR F) (hx : ∀ s, x.1 s ≠ 0 -> s ∈ σ) :
    st2fV σ e (f2st σ e x hx) = x.1 := by
  funext s; unfold st2fV f2st; by_cases hs : s ∈ σ
  . simp [hs]
  . simp only [hs, ↓reduceDIte]
    symm; by_contra hne; exact hs (hx s hne)
lemma facetToStd_stdToFacet {F : List (FS P)} {r : ℕ} (σ : FS P)
    (e : Fin (r + 1) ≃ σ) (t : StdS r) (hσ : σ ∈ F) :
    f2st σ e
      ⟨st2fV σ e t, (st2fVp σ e t).1, (st2fVp σ e t).2.1, σ, hσ, (st2fVp σ e t).2.2⟩
      (st2fVp σ e t).2.2 = t := by
  apply stE; funext i; simp [f2st, st2fV]
lemma sphere_zero_sq_le_one {r : ℕ} (s : Sphere r) : s.1 0 ^ 2 ≤ 1 := by
  have h := s.2; rw [Fin.sum_univ_succ] at h; have hnn : 0 ≤ ∑ i : Fin r, s.1 i.succ ^ 2 := fSNn fun _ _ => sq_nonneg _
  linarith
lemma sphere_zero_mem_Icc {r : ℕ} (s : Sphere r) : -1 ≤ s.1 0 /\ s.1 0 ≤ 1 := by
  have h := sphere_zero_sq_le_one s; exact ⟨by nlinarith, by nlinarith⟩
noncomputable def spT {r : ℕ} (s : Sphere r) : Fin r -> ℝ := fun i => s.1 i.succ
lemma sphereTail_norm_sq {r : ℕ} (s : Sphere r) : eN (spT s) ^ 2 = 1 - s.1 0 ^ 2 := by
  rw [eNsq]; have h := s.2; rw [Fin.sum_univ_succ] at h; simp only [spT]; linarith
lemma sphereTail_norm_eq {r : ℕ} (s : Sphere r) : eN (spT s) = Real.sqrt (1 - s.1 0 ^ 2) := by
  unfold eN; congr 1; have h := s.2; rw [Fin.sum_univ_succ] at h; simp only [spT]; linarith
noncomputable def sbV {r : ℕ} (s : Sphere r) : Fin r -> ℝ := fun i =>
    let tn := eN (spT s)
    if tn = 0 then 0 else ((s.1 0 + 1) / tn) * spT s i
lemma southBallVal_norm {r : ℕ} (s : Sphere r) (hs0 : s.1 0 ≤ 0) : eN (sbV s) = s.1 0 + 1 := by
  have hge : -1 ≤ s.1 0 := (sphere_zero_mem_Icc s).1; set tn := eN (spT s); by_cases htn : tn = 0
  . have hsq := sphereTail_norm_sq s; change tn ^ 2 = 1 - s.1 0 ^ 2 at hsq; rw [htn] at hsq; have hs0m1 : s.1 0 = -1 := by nlinarith
    have hval0 : sbV s = 0 := funext fun i => by
      change (if tn = 0 then 0 else _) = 0; rw [if_pos htn]
    rw [hval0, hs0m1]; simp [eN]
  . have htn_pos : 0 < tn := lt_of_le_of_ne (eNnn _) (Ne.symm htn); have heq : sbV s = fun i => ((s.1 0 + 1) / tn) * spT s i := funext fun i => by
      change (if tn = 0 then 0 else _) = _; rw [if_neg htn]
    rw [heq, eNsm (div_nonneg (by linarith) htn_pos.le)]
    change (s.1 0 + 1) / tn * tn = s.1 0 + 1
    field_simp [htn]
lemma sbVm {r : ℕ} (s : Sphere r) (hs0 : s.1 0 ≤ 0) : (∑ i, sbV s i ^ 2) ≤ 1 := by
  rw [← eNsq, southBallVal_norm s hs0]; have hge := (sphere_zero_mem_Icc s).1
  nlinarith
lemma continuousOn_southBallVal (r : ℕ) : ContinuousOn (sbV (r := r)) {s : Sphere r | s.1 0 ≤ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]; refine cPi fun i => continuous_iff_continuousAt.mpr fun s0 => ?_
  let tn : {s : Sphere r // s.1 0 ≤ 0} -> ℝ := fun s => eN (spT s.1)
  have htn_cont : Continuous tn := (ceN r).comp (cPi fun j =>
      (cAp j.succ).comp (csv.comp csv))
  by_cases h0 : tn s0 = 0
  . refine cAtLe (g := fun s => s.1.1 0 + 1) ?_ ?_
      (((cAp 0).comp (csv.comp csv)).add ccst).continuousAt ?_
    . change (if tn s0 = 0 then 0 else _) = 0; rw [if_pos h0]
    . have hsq := sphereTail_norm_sq s0.1; rw [show eN (spT s0.1) = 0 from h0] at hsq; have hge := (sphere_zero_mem_Icc s0.1).1; have hle0 : s0.1.1 0 ≤ 0 := s0.2
      nlinarith
    . intro s
      calc |sbV s.1 i| ≤ eN (sbV s.1) := abs_le_euclidNorm _ i
        _ = s.1.1 0 + 1 := southBallVal_norm s.1 s.2
  . have hopen : {s : {s : Sphere r // s.1 0 ≤ 0} | tn s ≠ 0} ∈ nhds s0 := (isOpen_ne.preimage htn_cont).mem_nhds h0; have hcontAt : ContinuousAt
        (fun s : {s : Sphere r // s.1 0 ≤ 0} => ((s.1.1 0 + 1) / tn s) * spT s.1 i) s0 :=
      ((((((cAp 0).comp (csv.comp csv)).add ccst).continuousAt).div htn_cont.continuousAt h0).mul ((cAp i.succ).comp (csv.comp csv)).continuousAt)
    refine hcontAt.congr ?_
    filter_upwards [hopen] with s hs
    change ((s.1.1 0 + 1) / tn s) * spT s.1 i = if tn s = 0 then 0 else _; rw [if_neg hs]
noncomputable def eqBV {r : ℕ} (s : Sphere r) : Fin r -> ℝ := fun i =>
    let tn := eN (spT s)
    if tn = 0 then 0 else (1 / tn) * spT s i
lemma eqBVn {r : ℕ} (s : Sphere r) (hs0 : 0 ≤ s.1 0) (hs12 : s.1 0 ≤ 1 / 2) : eN (eqBV s) = 1 := by
  have htn_pos : 0 < eN (spT s) := by
    rw [sphereTail_norm_eq]; exact Real.sqrt_pos.mpr (by nlinarith)
  have heq : eqBV s = fun i => (1 / eN (spT s)) * spT s i :=
    funext fun i => by simp [eqBV, htn_pos.ne']
  rw [heq, eNsm (div_nonneg zero_le_one htn_pos.le)]
  field_simp [htn_pos.ne']
lemma eqBallVal_mem {r : ℕ} (s : Sphere r) (hs0 : 0 ≤ s.1 0) (hs12 : s.1 0 ≤ 1 / 2) : (∑ i, eqBV s i ^ 2) ≤ 1 := by
  rw [← eNsq, eqBVn s hs0 hs12]; norm_num
noncomputable def latVal {r : ℕ} (τ : UI) (s : Sphere r) : Fin (r + 1) -> ℝ :=
  let s0 := s.1 0
  let α := (1 - τ.1) * s0 + τ.1 * min 1 (2 * s0 + 1)
  let tn := eN (spT s)
  Fin.cons α (fun i => if tn = 0 then 0 else (Real.sqrt (1 - α ^ 2) / tn) * spT s i)
lemma latVal_α_Icc {r : ℕ} (τ : UI) (s : Sphere r) : -1 ≤ (1 - τ.1) * s.1 0 + τ.1 * min 1 (2 * s.1 0 + 1) ∧
    (1 - τ.1) * s.1 0 + τ.1 * min 1 (2 * s.1 0 + 1) ≤ 1 := by
  obtain ⟨hge, hle⟩ := sphere_zero_mem_Icc s; have hmin_ge : -1 ≤ min 1 (2 * s.1 0 + 1) := le_min (by norm_num) (by linarith)
  have hmin_le : min 1 (2 * s.1 0 + 1) ≤ 1 := min_le_left _ _; exact ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩
lemma latVal_mem {r : ℕ} (τ : UI) (s : Sphere r) : (∑ j : Fin (r + 1), latVal τ s j ^ 2) = 1 := by
  set α := (1 - τ.1) * s.1 0 + τ.1 * min 1 (2 * s.1 0 + 1); set tn := eN (spT s); obtain ⟨hαge, hαle⟩ := latVal_α_Icc τ s; rw [Fin.sum_univ_succ]; change α ^ 2 + ∑ i : Fin r, (if tn = 0 then 0 else (Real.sqrt (1 - α ^ 2) / tn) * spT s i) ^ 2 = 1; by_cases htn : tn = 0
  . have hsq := sphereTail_norm_sq s; change tn ^ 2 = 1 - s.1 0 ^ 2 at hsq; rw [htn] at hsq; have hs0pm : s.1 0 = 1 \/ s.1 0 = -1 := by
      have : (s.1 0 - 1) * (s.1 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    simp only [htn, ↓reduceIte, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]; rcases hs0pm with h1 | hm1
    . have hα1 : α = 1 := by
        dsimp only [α]; rw [h1]; norm_num
      rw [hα1]; norm_num
    . have hαm1 : α = -1 := by
        dsimp only [α]; rw [hm1]; norm_num; ring
      rw [hαm1]; norm_num
  . have hmul : ∑ i : Fin r, (if tn = 0 then 0 else (Real.sqrt (1 - α ^ 2) / tn) * spT s i) ^ 2 = (Real.sqrt (1 - α ^ 2) / tn) ^ 2 * ∑ i : Fin r, spT s i ^ 2 := by
      rw [fMSm]; refine fSCg rfl fun i _ => by rw [if_neg htn]; ring
    rw [hmul, <- eNsq]; have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α; have h2 : (Real.sqrt (1 - α ^ 2) / tn) ^ 2 * tn ^ 2 = 1 - α ^ 2 := by
      have : (Real.sqrt (1 - α ^ 2) / tn) ^ 2 * tn ^ 2 = Real.sqrt (1 - α ^ 2) ^ 2 := by
        field_simp [htn]
      rw [this, hsq]
    change α ^ 2 + (Real.sqrt (1 - α ^ 2) / tn) ^ 2 * tn ^ 2 = 1; rw [h2]; ring
lemma continuous_latVal (r : ℕ) : Continuous (fun p : UI × Sphere r => latVal p.1 p.2) := by
  let α : UI × Sphere r -> ℝ := fun p =>
    (1 - p.1.1) * p.2.1 0 + p.1.1 * min 1 (2 * p.2.1 0 + 1)
  let tn : UI × Sphere r -> ℝ := fun p => eN (spT p.2)
  have h0c : Continuous (fun p : UI × Sphere r => p.2.1 0) := (cAp 0).comp (csv.comp cSn)
  have hαc : Continuous α := ((ccst.sub (csv.comp cFs)).mul h0c).add
      ((csv.comp cFs).mul (ccst.min ((ccst.mul h0c).add ccst)))
  have htnc : Continuous tn := (ceN r).comp (cPi fun j =>
      (cAp j.succ).comp (csv.comp cSn))
  refine cPi fun j => Fin.cases ?_ ?_ j
  . exact hαc
  . intro i; refine continuous_iff_continuousAt.mpr fun p0 => ?_
    by_cases h0 : tn p0 = 0
    . refine cAtLe (g := fun p => Real.sqrt (1 - α p ^ 2)) ?_ ?_ ?_ ?_
      . change (if tn p0 = 0 then 0 else _) = 0; rw [if_pos h0]
      . have hsq := sphereTail_norm_sq p0.2; rw [show eN (spT p0.2) = 0 from h0] at hsq; have hs0pm : p0.2.1 0 = 1 \/ p0.2.1 0 = -1 := by
          have : (p0.2.1 0 - 1) * (p0.2.1 0 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        rcases hs0pm with h1 | hm1
        . have : α p0 = 1 := by dsimp only [α]; rw [h1]; norm_num
          simp [this]
        . have : α p0 = -1 := by dsimp only [α]; rw [hm1]; norm_num; ring
          simp [this]
      . exact (Real.continuous_sqrt.comp (ccst.sub (hαc.pow 2))).continuousAt
      . intro p; by_cases hp : tn p = 0
        . change |if tn p = 0 then 0 else _| ≤ _; rw [if_pos hp, abs_zero]; exact Real.sqrt_nonneg _
        . have htn_pos : 0 < tn p := lt_of_le_of_ne (eNnn _) (Ne.symm hp); change |if tn p = 0 then 0 else (Real.sqrt (1 - α p ^ 2) / tn p) * spT p.2 i| ≤ _; rw [if_neg hp, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) htn_pos.le)]
          calc Real.sqrt (1 - α p ^ 2) / tn p * |spT p.2 i|
              ≤ Real.sqrt (1 - α p ^ 2) / tn p * tn p := mul_le_mul_of_nonneg_left (abs_le_euclidNorm _ i) (by positivity)
            _ = Real.sqrt (1 - α p ^ 2) := by field_simp [htn_pos.ne']
    . have hopen : {p : UI × Sphere r | tn p ≠ 0} ∈ nhds p0 := (isOpen_ne.preimage htnc).mem_nhds h0; have hcontAt : ContinuousAt
          (fun p : UI × Sphere r =>
            (Real.sqrt (1 - α p ^ 2) / tn p) * spT p.2 i) p0 :=
        (((Real.continuous_sqrt.comp (ccst.sub (hαc.pow 2))).continuousAt.div htnc.continuousAt h0).mul ((cAp i.succ).comp (csv.comp cSn)).continuousAt)
      refine hcontAt.congr ?_
      filter_upwards [hopen] with p hp
      change (Real.sqrt (1 - α p ^ 2) / tn p) * spT p.2 i = if tn p = 0 then 0 else (Real.sqrt (1 - α p ^ 2) / tn p) * spT p.2 i; rw [if_neg hp]
theorem heWdg {r : ℕ} {F : List (FS P)}
    (hF : PSh r F)
    (hspan_ex : ∃ (j : ℕ) (hj : j < F.length), 0 < j /\ rSet (F.take j) F[j] = F[j]) :
    ∃ m : ℕ, 0 < m /\ Nonempty (ContinuousMap.HomotopyEquiv (SR F) (Wedge m r)) := by
  classical
  obtain ⟨A, B, hsp, hBmem⟩ := shSpl hF; obtain ⟨j0, hj0, hj0p, hj0R⟩ := hspan_ex; have hBne : B ≠ [] := by
    intro hnil; have := hBmem j0 hj0 hj0p hj0R; rw [hnil] at this; simp at this
  let m := B.length; have hm_pos : 0 < m := List.length_pos_of_ne_nil hBne; refine ⟨m, hm_pos, ?_⟩; obtain ⟨y0A, H_A, hHA0, hHA1, hHAfix⟩ := contractible_of_shelling hsp.core; have he_ex : ∀ k : Fin m, Nonempty (Fin (r + 1) ≃ (B[k.1]'k.2)) := fun k => by
    have hcard : (B[k.1]'k.2).card = r + 1 := hsp.card_B _ (lGEM k.2); exact ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm⟩
  let e : ∀ k : Fin m, Fin (r + 1) ≃ (B[k.1]'k.2) := fun k => Classical.choice (he_ex k)
  let inclA : C(SR A, SR F) := ⟨fun x => ⟨x.1, x.2.1, x.2.2.1,
        let ⟨τ, hτ, hs⟩ := x.2.2.2; ⟨τ, (hsp.mem_iff τ).mpr (Or.inl hτ), hs⟩⟩,
      csv.subtype_mk _⟩
  let embedB : Fin m -> C(UBR r, SR F) := fun k =>
    ⟨fun w =>
      let t := b2s r w
      ⟨st2fV (B[k.1]'k.2) (e k) t, (st2fVp _ _ t).1, (st2fVp _ _ t).2.1, B[k.1]'k.2, (hsp.mem_iff _).mpr (Or.inr (lGEM k.2)), (st2fVp _ _ t).2.2⟩,
      ((continuous_stdToFacetVal _ (e k)).comp (b2s r).continuous).subtype_mk _⟩
  have hembedB_bdry : ∀ (k : Fin m) (w : UBR r), eN w.1 = 1 →
      ∃ τ ∈ A, ∀ s, (embedB k w).1 s ≠ 0 -> s ∈ τ := by
    intro k w hw1; let t := b2s r w; have hρ1 : 1 - (r + 1 : ℝ) * Finset.univ.inf' fUN t.1 = 1 := by
      have h1 := simplexToBall_norm t; rw [show s2bVl t = (s2b r t).1 from rfl, s2b_b2s w, hw1] at h1; exact h1.symm
    have hm0 : Finset.univ.inf' fUN t.1 = 0 := by
      have hrpos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
      nlinarith
    obtain ⟨i0, _, hi₀⟩ := Finset.exists_mem_eq_inf' fUN t.1; have hti0 : t.1 i0 = 0 := by linarith
    let v0 : P := (e k i0).1; have hv0mem : v0 ∈ B[k.1]'k.2 := (e k i0).2; obtain ⟨τ, hτA, hsub⟩ := hsp.boundary_in_A _ (lGEM k.2) v0 hv0mem; refine ⟨τ, hτA, fun s hs => ?_⟩
    have hsB : s ∈ B[k.1]'k.2 := (st2fVp _ _ t).2.2 s hs; refine hsub (mE.mpr ⟨?_, hsB⟩); rintro rfl; apply hs; change st2fV (B[k.1]'k.2) (e k) t v0 = 0; simp only [st2fV, hv0mem, ↓reduceDIte]; have : (e k).symm ⟨v0, hv0mem⟩ = i0 := by change (e k).symm (e k i0) = i0; simp
    rw [this, hti0]
  have hinter_in_A : ∀ (x : SR F) (k1 k2 : Fin m), k1 ≠ k2 →
      (∀ s, x.1 s ≠ 0 -> s ∈ B[k1.1]'k1.2) -> (∀ s, x.1 s ≠ 0 -> s ∈ B[k2.1]'k2.2) →
      ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ := by
    intro x k1 k2 hne h1 h2; have hBne' : B[k1.1]'k1.2 ≠ B[k2.1]'k2.2 := fun heq => by
      have hnd := List.nodup_iff_injective_getElem.mp hsp.nodup_B; exact hne (Fin.ext (cAg Fin.val (hnd (show B[k1.1]'k1.2 = B[k2.1]'k2.2 from heq))))
    have hex : ∃ v ∈ B[k1.1]'k1.2, v ∉ B[k2.1]'k2.2 := by
      by_contra hall; push Not at hall
      have hcard1 : (B[k1.1]'k1.2).card = r + 1 := hsp.card_B _ (lGEM k1.2); have hcard2 : (B[k2.1]'k2.2).card = r + 1 := hsp.card_B _ (lGEM k2.2); exact hBne' (eqSC hall (by omega))
    obtain ⟨v, hv1, hv2⟩ := hex; obtain ⟨τ, hτA, hsub⟩ := hsp.boundary_in_A _ (lGEM k1.2) v hv1; refine ⟨τ, hτA, fun s hs => hsub (mE.mpr ⟨?_, h1 s hs⟩)⟩
    rintro rfl; exact hv2 (h2 s hs)
  have hnorm_one_of_A : ∀ (k : Fin m) (x : SR F) (hxB : ∀ s, x.1 s ≠ 0 -> s ∈ B[k.1]'k.2), (∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ) →
      eN (s2b r (f2st (B[k.1]'k.2) (e k) x hxB)).1 = 1 := by
    intro k x hxB ⟨τ, hτA, hxτ⟩; have hne : B[k.1]'k.2 ≠ τ := fun heq => hsp.disjoint_AB _ (lGEM k.2) (heq ▸ hτA)
    have hex : ∃ v ∈ B[k.1]'k.2, v ∉ τ := by
      by_contra hall; push Not at hall
      have hc1 := hsp.card_B _ (lGEM k.2); have hc2 := hsp.core.card_eq τ hτA; exact hne (eqSC hall (by omega))
    obtain ⟨v, hvB, hvτ⟩ := hex; have hxv : x.1 v = 0 := by by_contra h; exact hvτ (hxτ v h)
    let i0 : Fin (r + 1) := (e k).symm ⟨v, hvB⟩; have ht0 : (f2st (B[k.1]'k.2) (e k) x hxB).1 i0 = 0 := by
      simp [f2st, i0, hxv]
    have hm0 : Finset.univ.inf' fUN
        (f2st (B[k.1]'k.2) (e k) x hxB).1 = 0 := by
      apply le_antisymm
      . calc Finset.univ.inf' fUN (f2st (B[k.1]'k.2) (e k) x hxB).1
            ≤ (f2st (B[k.1]'k.2) (e k) x hxB).1 i0 := Finset.inf'_le _ (mUv i0)
          _ = 0 := ht0
      . exact Finset.le_inf' fUN _ fun i _ => (f2st _ _ x hxB).2.1 i
    rw [show (s2b r _).1 = s2bVl _ from rfl, simplexToBall_norm, hm0]; ring
  let baseW : Wedge m r := Quot.mk (wedgeRel m r) (⟨0, hm_pos⟩, pole r); have hbaseW_eq : ∀ k : Fin m, Quot.mk (wedgeRel m r) (k, pole r) = baseW := fun k => Quot.sound (Or.inr ⟨rfl, rfl⟩)
  let CA : Set (SR F) := {x | ∃ τ ∈ A, ∀ s, x.1 s ≠ 0 -> s ∈ τ}; let CB : Fin m -> Set (SR F) := fun k => {x | ∀ s, x.1 s ≠ 0 -> s ∈ B[k.1]'k.2}
  have hCA_closed : IsClosed CA := isClosed_subcomplex A; have hCB_closed : ∀ k : Fin m, IsClosed (CB k) := fun k => isClosed_simplex_sub _
  have hcover_F : (⋃ i ∈ (Finset.univ : FS (Option (Fin m))), Option.elim i CA CB) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, mUv, exists_true_left, Set.mem_univ, iff_true]; obtain ⟨σ, hσF, hsupp⟩ := x.2.2.2; rcases (hsp.mem_iff σ).mp hσF with hσA | hσB
    . exact ⟨none, σ, hσA, hsupp⟩
    . obtain ⟨k, hk, rfl⟩ := lMGE.mp hσB; exact ⟨some ⟨k, hk⟩, hsupp⟩
  let toFunRaw : SR F -> Wedge m r := fun x =>
    if h : ∃ k : Fin m, ∀ s, x.1 s ≠ 0 -> s ∈ B[k.1]'k.2 then
      let k := Classical.choose h; let hxB := Classical.choose_spec h
      (Quot.mk (wedgeRel m r) (k, ballToSphere r (s2b r (f2st (B[k.1]'k.2) (e k) x hxB))) : Wedge m r)
    else baseW
  have htoFun_on_A : ∀ x ∈ CA, toFunRaw x = baseW := by
    intro x hxA; by_cases h : ∃ k : Fin m, ∀ s, x.1 s ≠ 0 -> s ∈ B[k.1]'k.2
    . simp only [toFunRaw, h, ↓reduceDIte]; rw [ballToSphere_boundary (hnorm_one_of_A (Classical.choose h) x (Classical.choose_spec h) hxA), hbaseW_eq]
    . simp only [toFunRaw, h, ↓reduceDIte]
  have htoFun_on_Bk : ∀ (k : Fin m) (x : SR F) (hxB : x ∈ CB k), toFunRaw x = Quot.mk (wedgeRel m r)
        (k, ballToSphere r (s2b r (f2st (B[k.1]'k.2) (e k) x hxB))) := by
    intro k x hxB; have hex : ∃ k' : Fin m, ∀ s, x.1 s ≠ 0 -> s ∈ B[k'.1]'k'.2 := ⟨k, hxB⟩; simp only [toFunRaw, hex, ↓reduceDIte]; by_cases hkk : Classical.choose hex = k
    . generalize_proofs hspec
      subst hkk; rfl
    . have hxA : x ∈ CA := hinter_in_A x (Classical.choose hex) k hkk (Classical.choose_spec hex) hxB; rw [ballToSphere_boundary (hnorm_one_of_A (Classical.choose hex) x (Classical.choose_spec hex) hxA), ballToSphere_boundary (hnorm_one_of_A k x hxB hxA), hbaseW_eq, hbaseW_eq]
  have htoFun_cont : Continuous toFunRaw := by
    refine cClFS (Finset.univ : FS (Option (Fin m)))
      (fun i _ => Option.casesOn i hCA_closed hCB_closed) hcover_F fun i _ => ?_
    cases i with
    | none =>
      exact ccst.continuousOn.congr fun x hx => htoFun_on_A x hx
    | some k =>
      let f_k : CB k -> Wedge m r := fun x =>
        Quot.mk (wedgeRel m r)
          (k, ballToSphere r (s2b r (f2st (B[k.1]'k.2) (e k) x.1 x.2)))
      have hf_k_cont : Continuous f_k := by
        have h1 : Continuous (fun x : CB k => f2st (B[k.1]'k.2) (e k) x.1 x.2) := by
          refine Continuous.subtype_mk ?_ _; refine cPi fun i =>
            (cAp (e k i).1).comp (csv.comp csv)
        exact continuous_quot_mk.comp (ccst.prodMk ((ballToSphere r).continuous.comp ((s2b r).continuous.comp h1)))
      rw [continuousOn_iff_continuous_domRestrict]; exact hf_k_cont.congr fun x => (htoFun_on_Bk k x.1 x.2).symm
  let toFun : C(SR F, Wedge m r) := ⟨toFunRaw, htoFun_cont⟩; let clamp : ℝ -> UI := fun u =>
    ⟨max 0 (min 1 u), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp := (ccst.max (ccst.min continuous_id)).subtype_mk _; let invPair : Fin m × Sphere r -> SR F := fun p =>
    let k := p.1; let s := p.2
    if h1 : s.1 0 ≤ 0 then
      embedB k ⟨sbV s, sbVm s h1⟩
    else if h2 : s.1 0 ≤ 1 / 2 then
      have hs0 : 0 ≤ s.1 0 := le_of_not_ge h1; let w : UBR r := ⟨eqBV s, eqBallVal_mem s hs0 h2⟩; let xA : SR A := ⟨(embedB k w).1, (embedB k w).2.1, (embedB k w).2.2.1, hembedB_bdry k w (eqBVn s hs0 h2)⟩
      inclA (H_A (clamp (2 * s.1 0), xA))
    else
      inclA y0A
  have hinvPair_cont : Continuous invPair := by
    let S1 : Set (Fin m × Sphere r) := {p | p.2.1 0 ≤ 0}; let S2 : Set (Fin m × Sphere r) := {p | 0 ≤ p.2.1 0 /\ p.2.1 0 ≤ 1 / 2}; let S₃ : Set (Fin m × Sphere r) := {p | 1 / 2 ≤ p.2.1 0}; have h0cont : Continuous (fun p : Fin m × Sphere r => p.2.1 0) := (cAp 0).comp (csv.comp cSn)
    have hS1 : IsClosed S1 := isClosed_le h0cont ccst; have hS2 : IsClosed S2 := (isClosed_le ccst h0cont).inter (isClosed_le h0cont ccst); have hS₃ : IsClosed S₃ := isClosed_le ccst h0cont; have hcov : S1 ∪ (S2 ∪ S₃) = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, S2, S₃]; by_cases h1 : p.2.1 0 ≤ 0
      . exact Or.inl h1
      . by_cases h2 : p.2.1 0 ≤ 1 / 2
        . exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
        . exact Or.inr (Or.inr (le_of_not_ge h2))
    refine cCl2 hS1 (hS2.union hS₃) hcov ?_ ?_
    . rw [continuousOn_iff_continuous_domRestrict]; have hsub : Continuous (fun p : S1 => (⟨sbV p.1.2, sbVm p.1.2 p.2⟩ : UBR r)) := by
        refine Continuous.subtype_mk ?_ _; have hcomp : Continuous (fun p : S1 => (⟨p.1.2, p.2⟩ : {s : Sphere r // s.1 0 ≤ 0})) := (cSn.comp csv).subtype_mk _
        exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_southBallVal r)).comp hcomp
      have hfin : Continuous (fun p : S1 => embedB p.1.1 ⟨sbV p.1.2, sbVm p.1.2 p.2⟩) := by
        refine continuous_iff_continuousAt.mpr fun p0 => ?_
        have hopen : {p : S1 | p.1.1 = p0.1.1} ∈ nhds p0 := by
          have ho : IsOpen {p : S1 | p.1.1 = p0.1.1} := (isOpen_discrete ({p0.1.1} : Set (Fin m))).preimage
              (cFs.comp csv)
          exact ho.mem_nhds rfl
        have hcontAt : ContinuousAt
            (fun p : S1 => embedB p0.1.1 ⟨sbV p.1.2, sbVm p.1.2 p.2⟩) p0 :=
          ((embedB p0.1.1).continuous.comp hsub).continuousAt
        refine hcontAt.congr ?_
        filter_upwards [hopen] with p hp; simp [hp]
      exact hfin.congr fun p => by
        have hp : p.1.2.1 0 ≤ 0 := p.2; change embedB p.1.1 ⟨sbV p.1.2, sbVm p.1.2 hp⟩ = invPair p.1; simp only [invPair, hp, ↓reduceDIte]
    . refine ContinuousOn.union_of_isClosed ?_ ?_ hS2 hS₃
      . rw [continuousOn_iff_continuous_domRestrict]; have heq_cont : Continuous (fun p : S2 =>
            (⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩ : UBR r)) := by
          refine Continuous.subtype_mk (cPi fun i => ?_) _
          have htn_cont : Continuous (fun p : S2 => eN (spT p.1.2)) := (ceN r).comp (cPi fun j =>
              (cAp j.succ).comp
                (csv.comp (cSn.comp csv)))
          have htn_ne : ∀ p : S2, eN (spT p.1.2) ≠ 0 := fun p => by
            rw [sphereTail_norm_eq]; exact (Real.sqrt_pos.mpr (by nlinarith [p.2.1, p.2.2])).ne'
          have hfun : (fun p : S2 => eqBV p.1.2 i) = fun p : S2 => (1 / eN (spT p.1.2)) * spT p.1.2 i := by
            funext p; simp [eqBV, htn_ne p]
          rw [hfun]; exact (ccst.div htn_cont htn_ne).mul
            ((cAp i.succ).comp (csv.comp (cSn.comp csv)))
        have hmid_cont : Continuous (fun p : S2 =>
            let w : UBR r := ⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩; let xA : SR A := ⟨(embedB p.1.1 w).1, (embedB p.1.1 w).2.1, (embedB p.1.1 w).2.2.1, hembedB_bdry p.1.1 w (eqBVn p.1.2 p.2.1 p.2.2)⟩
            inclA (H_A (clamp (2 * p.1.2.1 0), xA))) := by
          refine continuous_iff_continuousAt.mpr fun p0 => ?_
          have hopen : {p : S2 | p.1.1 = p0.1.1} ∈ nhds p0 := by
            have ho : IsOpen {p : S2 | p.1.1 = p0.1.1} := (isOpen_discrete ({p0.1.1} : Set (Fin m))).preimage
                (cFs.comp csv)
            exact ho.mem_nhds rfl
          have hxA_cont : Continuous (fun p : S2 =>
              (⟨(embedB p0.1.1 ⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩).1, (embedB p0.1.1 _).2.1, (embedB p0.1.1 _).2.2.1, hembedB_bdry p0.1.1 _ (eqBVn p.1.2 p.2.1 p.2.2)⟩ : SR A)) :=
            (csv.comp ((embedB p0.1.1).continuous.comp heq_cont)).subtype_mk _
          have hc : Continuous (fun p : S2 =>
              inclA (H_A (clamp (2 * p.1.2.1 0), ⟨(embedB p0.1.1 ⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩).1, (embedB p0.1.1 _).2.1, (embedB p0.1.1 _).2.2.1, hembedB_bdry p0.1.1 _ (eqBVn p.1.2 p.2.1 p.2.2)⟩))) :=
            inclA.continuous.comp (H_A.continuous.comp ((hclamp_cont.comp (ccst.mul (h0cont.comp csv))).prodMk hxA_cont))
          refine hc.continuousAt.congr ?_
          filter_upwards [hopen] with p hp; simp [hp]
        refine hmid_cont.congr fun p => ?_
        simp only [Set.domRestrict_apply, invPair]; by_cases h1 : p.1.2.1 0 ≤ 0
        . rw [dif_pos h1]; have hs0 : p.1.2.1 0 = 0 := le_antisymm h1 p.2.1; have hc0 : clamp (2 * p.1.2.1 0) = 0 := by apply stE; simp [clamp, hs0]
          have hw_eq : (⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩ : UBR r) = ⟨sbV p.1.2, sbVm p.1.2 h1⟩ := by
            apply stE; funext i; simp [eqBV, sbV, hs0]
          rw [hc0, hHA0]; apply stE; change (embedB p.1.1 ⟨eqBV p.1.2, eqBallVal_mem p.1.2 p.2.1 p.2.2⟩).1 = _; rw [hw_eq]
        . rw [dif_neg h1, dif_pos p.2.2]
      . refine (ccst (y := inclA y0A)).continuousOn.congr fun p hp => ?_
        simp only [invPair]; have hp' : 1 / 2 ≤ p.2.1 0 := hp; have hnot1 : ¬ (p.2.1 0 ≤ 0) := by linarith
        rw [dif_neg hnot1]; by_cases h2 : p.2.1 0 ≤ 1 / 2
        . rw [dif_pos h2]; have hs12 : p.2.1 0 = 1 / 2 := le_antisymm h2 hp; have hc1 : clamp (2 * p.2.1 0) = 1 := by apply stE; simp [clamp, hs12]
          rw [hc1, hHA1]
        . rw [dif_neg h2]
  have hinv_respect : ∀ a b : Fin m × Sphere r, wedgeRel m r a b -> invPair a = invPair b := by
    rintro ⟨ka, sa⟩ ⟨kb, sb⟩ hab; rcases hab with h | ⟨ha, hb⟩
    . rw [h]
    . simp only at ha hb; have hpole : ∀ k : Fin m, invPair (k, pole r) = inclA y0A := fun k => by
        have h1 : (pole r).1 0 = 1 := by simp [pole]
        have hnot1 : ¬ ((pole r).1 0 ≤ 0) := by linarith
        have hnot2 : ¬ ((pole r).1 0 ≤ 1 / 2) := by linarith
        simp only [invPair, hnot1, hnot2, ↓reduceDIte]
      rw [ha, hb, hpole, hpole]
  let invFun : C(Wedge m r, SR F) := ⟨Quot.lift invPair hinv_respect, continuous_quot_lift _ hinvPair_cont⟩; let K_pair : UI × (Fin m × Sphere r) -> Wedge m r := fun p => Quot.mk (wedgeRel m r) (p.2.1, ⟨latVal p.1 p.2.2, latVal_mem p.1 p.2.2⟩)
  have hK_pair_cont : Continuous K_pair := continuous_quot_mk.comp ((cFs.comp cSn).prodMk (((continuous_latVal r).comp (cFs.prodMk (cSn.comp cSn))).subtype_mk _)); have hK_pole : ∀ (τ : UI) (k : Fin m), K_pair (τ, (k, pole r)) = baseW := fun τ k => by
    have heq : (⟨latVal τ (pole r), latVal_mem τ (pole r)⟩ : Sphere r) = pole r := by
      apply stE; funext j; have hp0 : (pole r).1 0 = 1 := by simp [pole]
      have htn0 : eN (spT (pole r)) = 0 := by
        rw [sphereTail_norm_eq, hp0]; simp
      refine Fin.cases ?_ ?_ j
      . have hmin : min (1 : ℝ) (2 * (pole r).1 0 + 1) = 1 := by rw [hp0]; norm_num
        change (1 - τ.1) * (pole r).1 0 + τ.1 * min 1 (2 * (pole r).1 0 + 1) = (pole r).1 0; rw [hmin, hp0]; ring
      . intro i; simp [latVal, pole]
    simp only [K_pair, heq]; exact hbaseW_eq k
  let K_fun : UI × Wedge m r -> Wedge m r := fun p =>
    Quot.lift (fun q => K_pair (p.1, q)) (fun a b hab => by
      rcases a with ⟨ka, sa⟩; rcases b with ⟨kb, sb⟩
      rcases hab with h | ⟨ha, hb⟩
      . rw [h]
      . simp only at ha hb; rw [ha, hb, hK_pole, hK_pole]) p.2
  have hK_cont : Continuous K_fun := (Topology.IsQuotientMap.continuous_lift_prod_right (isQuotientMap_quot_mk) (g := K_fun) (by simpa [K_fun] using hK_pair_cont))
  have hright_homotopy : ContinuousMap.Homotopy (toFun.comp invFun) (ContinuousMap.id _) := by
    refine ⟨⟨fun p => K_fun (⟨1 - p.1.1, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2), hK_cont.comp (((ccst.sub (csv.comp cFs)).subtype_mk _).prodMk cSn)⟩, ?_, ?_⟩
    . intro x; induction x using Quot.ind with
      | _ q =>
        rcases q with ⟨k, s⟩
        have h1 : (⟨1 - (0 : UI).1, by norm_num, by norm_num⟩ : UI) = 1 := stE (by simp)
        change K_pair (⟨1 - (0 : UI).1, by norm_num, by norm_num⟩, (k, s)) = toFun (invPair (k, s))
        rw [h1]; by_cases hs0 : s.1 0 ≤ 0
        . have hinv : invPair (k, s) = embedB k ⟨sbV s, sbVm s hs0⟩ := by
            simp only [invPair, dif_pos hs0]
          rw [hinv]; have hB : embedB k ⟨sbV s, sbVm s hs0⟩ ∈ CB k := (st2fVp _ _ _).2.2; change K_pair (1, (k, s)) = toFunRaw (embedB k ⟨sbV s, sbVm s hs0⟩); rw [htoFun_on_Bk k _ hB]; have hfs : f2st (B[k.1]'k.2) (e k) (embedB k ⟨sbV s, sbVm s hs0⟩) hB = b2s r ⟨sbV s, sbVm s hs0⟩ := facetToStd_stdToFacet _ _ _ ((hsp.mem_iff _).mpr (Or.inr (lGEM k.2))); rw [hfs, s2b_b2s]; dsimp only [K_pair]; congr 1; congr 1; apply stE; funext j; have hsn := southBallVal_norm s hs0; have hmin : min 1 (2 * s.1 0 + 1) = 2 * s.1 0 + 1 := min_eq_right (by linarith)
          refine Fin.cases ?_ ?_ j
          . change (1 - (1 : UI).1) * s.1 0 + (1 : UI).1 * min 1 (2 * s.1 0 + 1) = 2 * eN (sbV s) - 1; rw [hmin, hsn]; simp; ring
          . intro i; change (if eN (spT s) = 0 then 0 else Real.sqrt (1 - ((1 - (1 : UI).1) * s.1 0 + (1 : UI).1 * min 1 (2 * s.1 0 + 1)) ^ 2) / eN (spT s) * spT s i) = if eN (sbV s) = 0 then 0 else
                2 * Real.sqrt (eN (sbV s) * (1 - eN (sbV s))) /
                  eN (sbV s) * sbV s i
            rw [hmin, hsn]; set tn := eN (spT s); by_cases htn : tn = 0
            . have hsq := sphereTail_norm_sq s; change tn ^ 2 = 1 - s.1 0 ^ 2 at hsq; rw [htn] at hsq; have hm1 : s.1 0 = -1 := by nlinarith
              simp [htn, hm1]
            . by_cases hs1 : s.1 0 + 1 = 0
              . have h1m : 1 - (2 * s.1 0 + 1) ^ 2 = 0 := by nlinarith [hs1]
                simp [hs1, htn, h1m]
              . rw [if_neg htn, if_neg hs1]; have hrad : (1 - ((1 - (1 : UI).1) * s.1 0 + (1 : UI).1 * (2 * s.1 0 + 1)) ^ 2) = 4 * ((s.1 0 + 1) * (1 - (s.1 0 + 1))) := by simp; ring
                have hsb : sbV s i = (s.1 0 + 1) / tn * spT s i := by
                  change (if tn = 0 then 0 else _) = _; rw [if_neg htn]
                rw [hrad, hsb, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                field_simp [hs1, htn]
        . have hpos : 0 < s.1 0 := lt_of_not_ge hs0; have hinA : invPair (k, s) ∈ CA := by
            simp only [invPair, hs0, ↓reduceDIte]; split_ifs with h2
            . exact (H_A _).2.2.2
            . exact y0A.2.2.2
          change K_pair (1, (k, s)) = toFunRaw (invPair (k, s)); rw [htoFun_on_A _ hinA]; have hmin : min 1 (2 * s.1 0 + 1) = 1 := min_eq_left (by linarith)
          have hlat1 : (⟨latVal 1 s, latVal_mem 1 s⟩ : Sphere r) = pole r := by
            apply stE; funext j; refine Fin.cases ?_ ?_ j
            . change (1 - (1 : UI).1) * s.1 0 + (1 : UI).1 * min 1 (2 * s.1 0 + 1) = 1; rw [hmin]; simp
            . intro i; change (if eN (spT s) = 0 then 0 else Real.sqrt (1 - ((1 - (1 : UI).1) * s.1 0 + (1 : UI).1 * min 1 (2 * s.1 0 + 1)) ^ 2) / eN (spT s) * spT s i) = (pole r).1 i.succ; rw [hmin]; simp [pole]
          change Quot.mk (wedgeRel m r) (k, ⟨latVal 1 s, latVal_mem 1 s⟩) = baseW; rw [hlat1, hbaseW_eq]
    . intro x; induction x using Quot.ind with
      | _ q =>
        rcases q with ⟨k, s⟩
        have h0 : (⟨1 - (1 : UI).1, by norm_num, by norm_num⟩ : UI) = 0 := stE (by simp)
        change K_pair (⟨1 - (1 : UI).1, by norm_num, by norm_num⟩, (k, s)) = Quot.mk (wedgeRel m r) (k, s)
        rw [h0]; dsimp only [K_pair]; congr 1; congr 1; apply stE; funext j; refine Fin.cases ?_ ?_ j
        . simp [latVal]
        . intro i; simp only [latVal, Fin.cons_succ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; by_cases htn : eN (spT s) = 0
          . rw [if_pos htn]; have h0 : spT s = 0 := euclidNorm_eq_zero.mp htn; exact (congrFun h0 i).symm
          . rw [if_neg htn, <- sphereTail_norm_eq s, div_self htn, one_mul]; rfl
  let G_ball : Fin m -> UI × UBR r -> SR F := fun k p =>
    let τ := p.1; let w := p.2; let ρ := eN w.1; let a := 1 - τ.1 / 2
    if h : ρ ≤ a then
      have ha_pos : 0 < a := by dsimp only [a]; linarith [τ.2.2]
      embedB k ⟨fun i => (1 / a) * w.1 i, by
        rw [← eNsq, eNsm (div_nonneg zero_le_one ha_pos.le)]; have h1 : 1 / a * eN w.1 ≤ 1 := by
          rw [one_div_mul_eq_div]; exact (div_le_one ha_pos).mpr h
        have h0 : 0 ≤ 1 / a * eN w.1 := mul_nonneg (div_nonneg zero_le_one ha_pos.le) (eNnn w.1)
        nlinarith⟩
    else
      have hρ_pos : 0 < ρ := by dsimp only [a] at h; linarith [τ.2.2, not_le.mp h]
      let u : UBR r := ⟨fun i => (1 / ρ) * w.1 i, by
        rw [← eNsq, eNsm (div_nonneg zero_le_one hρ_pos.le)]; have : 1 / ρ * ρ = 1 := by field_simp [hρ_pos.ne']
        rw [this]; norm_num⟩
      have hu_norm : eN u.1 = 1 := by
        change eN (fun i => (1 / ρ) * w.1 i) = 1
        rw [eNsm (div_nonneg zero_le_one hρ_pos.le)]; change 1 / ρ * ρ = 1; field_simp [hρ_pos.ne']
      let xA : SR A := ⟨(embedB k u).1, (embedB k u).2.1, (embedB k u).2.2.1, hembedB_bdry k u hu_norm⟩
      inclA (H_A (clamp (min τ.1 (4 * (ρ - a))), xA))
  have hG_ball_cont : ∀ k : Fin m, Continuous (G_ball k) := fun k => by
    let S1 : Set (UI × UBR r) := {p | eN p.2.1 ≤ 1 - p.1.1 / 2}; let S2 : Set (UI × UBR r) := {p | 1 - p.1.1 / 2 ≤ eN p.2.1}; have hρc : Continuous (fun p : UI × UBR r => eN p.2.1) := (ceN r).comp (csv.comp cSn)
    have hac : Continuous (fun p : UI × UBR r => 1 - p.1.1 / 2) := ccst.sub ((csv.comp cFs).div_const 2)
    have hS1 : IsClosed S1 := isClosed_le hρc hac; have hS2 : IsClosed S2 := isClosed_le hac hρc; have hcov : S1 ∪ S2 = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, S2]; exact le_total _ _
    refine cCl2 hS1 hS2 hcov ?_ ?_
    . rw [continuousOn_iff_continuous_domRestrict]; have hw1_cont : Continuous (fun p : S1 =>
          (⟨fun i => (1 / (1 - p.1.1.1 / 2)) * p.1.2.1 i, by
            have ha_pos : 0 < 1 - p.1.1.1 / 2 := by linarith [p.1.1.2.2]
            rw [← eNsq, eNsm (div_nonneg zero_le_one ha_pos.le)]; have h1 : 1 / (1 - p.1.1.1 / 2) * eN p.1.2.1 ≤ 1 := by
              rw [one_div_mul_eq_div]; exact (div_le_one ha_pos).mpr p.2
            have h0 : 0 ≤ 1 / (1 - p.1.1.1 / 2) * eN p.1.2.1 := mul_nonneg (div_nonneg zero_le_one ha_pos.le) (eNnn p.1.2.1)
            nlinarith⟩ : UBR r)) := by
        refine Continuous.subtype_mk (cPi fun i => ?_) _
        exact (ccst.div (hac.comp csv) fun p => by
          have : (p.1.1 : ℝ) ≤ 1 := p.1.1.2.2; change 1 - p.1.1.1 / 2 ≠ 0; linarith).mul
          ((cAp i).comp (csv.comp (cSn.comp csv)))
      exact ((embedB k).continuous.comp hw1_cont).congr fun p => by
        have hp : eN p.1.2.1 ≤ 1 - p.1.1.1 / 2 := p.2; change embedB k ⟨fun i => (1 / (1 - p.1.1.1 / 2)) * p.1.2.1 i, _⟩ = G_ball k p.1
        simp only [G_ball, hp, ↓reduceDIte]
    . rw [continuousOn_iff_continuous_domRestrict]; have hρ_pos : ∀ p : S2, 0 < eN p.1.2.1 := fun p => by
        have hp1 : (p.1.1 : ℝ) ≤ 1 := p.1.1.2.2; have hp2 : 1 - p.1.1.1 / 2 ≤ eN p.1.2.1 := p.2; linarith
      have hu_cont : Continuous (fun p : S2 =>
          (⟨fun i => (1 / eN p.1.2.1) * p.1.2.1 i, by
            rw [← eNsq, eNsm (div_nonneg zero_le_one (hρ_pos p).le)]; have : 1 / eN p.1.2.1 * eN p.1.2.1 = 1 := by
              field_simp [(hρ_pos p).ne']
            rw [this]; norm_num⟩ : UBR r)) := by
        refine Continuous.subtype_mk (cPi fun i => ?_) _
        exact (ccst.div (hρc.comp csv) fun p =>
          (hρ_pos p).ne').mul
          ((cAp i).comp (csv.comp (cSn.comp csv)))
      have hu_norm : ∀ p : S2, eN (fun i => (1 / eN p.1.2.1) * p.1.2.1 i) = 1 := fun p => by
        rw [eNsm (div_nonneg zero_le_one (hρ_pos p).le)]
        field_simp [(hρ_pos p).ne']
      have hxA_cont : Continuous (fun p : S2 =>
          (⟨(embedB k ⟨fun i => (1 / eN p.1.2.1) * p.1.2.1 i, _⟩).1, (embedB k _).2.1, (embedB k _).2.2.1, hembedB_bdry k _ (hu_norm p)⟩ : SR A)) :=
        (csv.comp ((embedB k).continuous.comp hu_cont)).subtype_mk _
      have hc2 : Continuous (fun p : S2 =>
          inclA (H_A (clamp (min p.1.1.1 (4 * (eN p.1.2.1 - (1 - p.1.1.1 / 2)))), ⟨(embedB k ⟨fun i => (1 / eN p.1.2.1) * p.1.2.1 i, _⟩).1, (embedB k _).2.1, (embedB k _).2.2.1, hembedB_bdry k _ (hu_norm p)⟩))) :=
        inclA.continuous.comp (H_A.continuous.comp ((hclamp_cont.comp ((csv.comp (cFs.comp csv)).min (ccst.mul ((hρc.comp csv).sub (hac.comp csv))))).prodMk hxA_cont))
      refine hc2.congr fun p => ?_
      change _ = G_ball k p.1; simp only [G_ball]; by_cases hle : eN p.1.2.1 ≤ 1 - p.1.1.1 / 2
      . rw [dif_pos hle]; have heq : eN p.1.2.1 = 1 - p.1.1.1 / 2 := le_antisymm hle p.2; have hmin0 : min p.1.1.1 (4 * (eN p.1.2.1 - (1 - p.1.1.1 / 2))) = 0 := by
          rw [heq, sub_self, mul_zero, min_eq_right p.1.1.2.1]
        have hc0 : clamp (min p.1.1.1 (4 * (eN p.1.2.1 - (1 - p.1.1.1 / 2)))) = 0 := by
          apply stE; simp [clamp, hmin0]
        rw [hc0, hHA0]; apply stE; have hsum1 : (∑ i : Fin r, ((1 / eN p.1.2.1) * p.1.2.1 i) ^ 2) ≤ 1 := by
          have := hu_norm p; rw [← eNsq, this]; norm_num
        have hsum2 : (∑ i : Fin r, ((1 / (1 - p.1.1.1 / 2)) * p.1.2.1 i) ^ 2) ≤ 1 := by
          simpa [heq] using hsum1
        change (embedB k ⟨fun i => (1 / eN p.1.2.1) * p.1.2.1 i, hsum1⟩).1 = _
        have hw_eq : (⟨fun i => (1 / eN p.1.2.1) * p.1.2.1 i, hsum1⟩ : UBR r) = ⟨fun i => (1 / (1 - p.1.1.1 / 2)) * p.1.2.1 i, hsum2⟩ := by
          apply stE; funext i; dsimp only; rw [heq]
        rw [hw_eq]
      . rw [dif_neg hle]
  let G_raw : UI × SR F -> SR F := fun p =>
    if hA : p.2 ∈ CA then
      inclA (H_A (p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, hA⟩))
    else if hB : ∃ k : Fin m, p.2 ∈ CB k then
      let k := Classical.choose hB; let hxB := Classical.choose_spec hB
      G_ball k (p.1, s2b r (f2st (B[k.1]'k.2) (e k) p.2 hxB))
    else p.2
  have hG_on_A : ∀ (τ : UI) (x : SR F) (hxA : x ∈ CA), G_raw (τ, x) = inclA (H_A (τ, ⟨x.1, x.2.1, x.2.2.1, hxA⟩)) := fun τ x hxA => by
    simp [G_raw, hxA]
  have hG_on_Bk : ∀ (k : Fin m) (τ : UI) (x : SR F) (hxB : x ∈ CB k), G_raw (τ, x) = G_ball k (τ, s2b r (f2st (B[k.1]'k.2) (e k) x hxB)) := by
    intro k τ x hxB; by_cases hxA : x ∈ CA
    . rw [hG_on_A τ x hxA]; set w := s2b r (f2st (B[k.1]'k.2) (e k) x hxB); have hw1 : eN w.1 = 1 := hnorm_one_of_A k x hxB hxA; have hembed_eq : embedB k w = x := by
        apply stE; change st2fV (B[k.1]'k.2) (e k) (b2s r w) = x.1; rw [b2s_s2b, st2f_f2st]
      simp only [G_ball, hw1]; by_cases hle : (1 : ℝ) ≤ 1 - τ.1 / 2
      . rw [dif_pos hle]; have hτ0 : τ = 0 := stE (by have := τ.2.1; change τ.1 = 0; linarith)
        subst hτ0; have hw_id : (⟨fun i => (1 / (1 - (0 : UI).1 / 2)) * w.1 i, by simpa using w.2⟩ : UBR r) = w := by
          apply stE; funext i; simp
        rw [hHA0, hw_id, hembed_eq]; rfl
      . rw [dif_neg hle]; have hmin : min τ.1 (4 * (1 - (1 - τ.1 / 2))) = τ.1 := min_eq_left (by linarith [τ.2.1])
        have hcτ : clamp (min τ.1 (4 * (1 - (1 - τ.1 / 2)))) = τ := by
          apply stE; rw [hmin]; change max 0 (min 1 τ.1) = τ.1; rw [min_eq_right τ.2.2, max_eq_right τ.2.1]
        have h1w : (∑ i : Fin r, ((1 / (1 : ℝ)) * w.1 i) ^ 2) ≤ 1 := by simpa using w.2
        have hu_eq : (⟨fun i => (1 / (1 : ℝ)) * w.1 i, h1w⟩ : UBR r) = w := by
          apply stE; funext i; simp
        rw [hcτ]; congr 2; refine prE rfl (stE ?_); change x.1 = (embedB k ⟨fun i => (1 / (1 : ℝ)) * w.1 i, h1w⟩).1
        rw [hu_eq, hembed_eq]
    . simp only [G_raw, hxA, ↓reduceDIte]; have hex : ∃ k' : Fin m, x ∈ CB k' := ⟨k, hxB⟩; rw [dif_pos hex]; let k' := Classical.choose hex; have hxB' := Classical.choose_spec hex; have hkk : k' = k := by
        by_contra hne; exact hxA (hinter_in_A x k' k hne hxB' hxB)
      subst hkk; rfl
  have hG_cont : Continuous G_raw := by
    have hcover_prod : (⋃ i ∈ (Finset.univ : FS (Option (Fin m))), (Prod.snd : UI × SR F -> SR F) ⁻¹' (Option.elim i CA CB : Set (SR F))) = Set.univ := by
      ext p; simp only [Set.mem_iUnion, mUv, exists_true_left, Set.mem_preimage, Set.mem_univ, iff_true]; have : p.2 ∈ (⋃ i ∈ (Finset.univ : FS (Option (Fin m))), Option.elim i CA CB) := by
        rw [hcover_F]; trivial
      simpa using this
    refine cClFS (Finset.univ : FS (Option (Fin m)))
      (fun i _ => match i with
        | none => hCA_closed.preimage cSn
        | some k => (hCB_closed k).preimage cSn)
      hcover_prod fun i _ => ?_
    cases i with
    | none =>
      rw [continuousOn_iff_continuous_domRestrict]; have h1 : Continuous (fun p : (Prod.snd ⁻¹' CA : Set (UI × SR F)) =>
          inclA (H_A (p.1.1, ⟨p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.2⟩))) :=
        inclA.continuous.comp (H_A.continuous.comp ((cFs.comp csv).prodMk ((csv.comp (cSn.comp csv)).subtype_mk _)))
      exact h1.congr fun p => (hG_on_A p.1.1 p.1.2 p.2).symm
    | some k =>
      rw [continuousOn_iff_continuous_domRestrict]; have hfs : Continuous (fun p : (Prod.snd ⁻¹' CB k : Set (UI × SR F)) =>
          f2st (B[k.1]'k.2) (e k) p.1.2 p.2) := by
        refine Continuous.subtype_mk (cPi fun j => ?_) _
        exact (cAp (e k j).1).comp
          (csv.comp (cSn.comp csv))
      have h2 : Continuous (fun p : (Prod.snd ⁻¹' CB k : Set (UI × SR F)) =>
          G_ball k (p.1.1, s2b r (f2st (B[k.1]'k.2) (e k) p.1.2 p.2))) :=
        (hG_ball_cont k).comp
          ((cFs.comp csv).prodMk ((s2b r).continuous.comp hfs))
      exact h2.congr fun p => (hG_on_Bk k p.1.1 p.1.2 p.2).symm
  have hleft_homotopy : ContinuousMap.Homotopy (invFun.comp toFun) (ContinuousMap.id _) := by
    refine ⟨⟨fun p => G_raw (⟨1 - p.1.1, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2), hG_cont.comp (((ccst.sub (csv.comp cFs)).subtype_mk _).prodMk cSn)⟩, ?_, ?_⟩
    . intro x; have h1 : (⟨1 - (0 : UI).1, by norm_num, by norm_num⟩ : UI) = 1 := stE (by simp)
      change G_raw (⟨1 - (0 : UI).1, by norm_num, by norm_num⟩, x) = invFun (toFun x)
      rw [h1]; by_cases hxA : x ∈ CA
      . rw [hG_on_A 1 x hxA, hHA1]; change inclA y0A = invFun (toFunRaw x); rw [htoFun_on_A x hxA]; change inclA y0A = invPair (⟨0, hm_pos⟩, pole r); have hp0 : (pole r).1 0 = 1 := by simp [pole]
        have hn1 : ¬ ((pole r).1 0 ≤ 0) := by linarith
        have hn2 : ¬ ((pole r).1 0 ≤ 1 / 2) := by linarith
        simp only [invPair, hn1, hn2, ↓reduceDIte]
      . obtain ⟨σ, hσF, hsupp⟩ := x.2.2.2; have hσB : σ ∈ B := by
          rcases (hsp.mem_iff σ).mp hσF with hσA | hσB
          . exact absurd ⟨σ, hσA, hsupp⟩ hxA
          . exact hσB
        obtain ⟨k, hk, rfl⟩ := lMGE.mp hσB; let kf : Fin m := ⟨k, hk⟩; have hxB : x ∈ CB kf := hsupp; rw [hG_on_Bk kf 1 x hxB]; change G_ball kf (1, s2b r (f2st (B[kf.1]'kf.2) (e kf) x hxB)) = invFun (toFunRaw x); rw [htoFun_on_Bk kf x hxB]; set w := s2b r (f2st (B[kf.1]'kf.2) (e kf) x hxB); set ρ := eN w.1; set s := ballToSphere r w; change G_ball kf (1, w) = invPair (kf, s); have hs0 : s.1 0 = 2 * ρ - 1 := by simp [s, ballToSphere, b2spV, ρ]
        have htn : eN (spT s) = 2 * Real.sqrt (ρ * (1 - ρ)) := by
          rw [sphereTail_norm_eq, hs0]; have : 1 - (2 * ρ - 1) ^ 2 = 4 * (ρ * (1 - ρ)) := by ring
          rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hρ0 : 0 ≤ ρ := eNnn w.1; have hρ1 : ρ ≤ 1 := eNle1 w; have ha1 : (1 : ℝ) - (1 : UI).1 / 2 = 1 / 2 := by norm_num
        by_cases hle : ρ ≤ 1 / 2
        . have hsle : s.1 0 ≤ 0 := by linarith
          have hle' : eN w.1 ≤ 1 - (1 : UI).1 / 2 := by
            change ρ ≤ 1 - (1 : ℝ) / 2; linarith
          simp only [G_ball, dif_pos hle', invPair, dif_pos hsle]; congr 1; apply stE; funext i; by_cases hρz : ρ = 0
          . have hw0 : w.1 = 0 := euclidNorm_eq_zero.mp hρz; simp [hw0, sbV, htn, hρz]
          . have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz); have h1mρ : 0 < 1 - ρ := by linarith
            have htn_ne : eN (spT s) ≠ 0 := by
              rw [htn]; exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hρpos h1mρ)).ne'
            have hsb : sbV s i = (s.1 0 + 1) / eN (spT s) * spT s i := by
              unfold sbV; rw [if_neg htn_ne]
            have hst : spT s i = (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) * w.1 i := by
              change b2spV w i.succ = _; unfold b2spV; change (if ρ = 0 then 0 else (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) * w.1 i) = _; rw [if_neg hρz]
            change 1 / (1 - (1 : UI).1 / 2) * w.1 i = sbV s i; rw [ha1, hsb, hst, hs0, htn]; have hrt_ne : Real.sqrt (ρ * (1 - ρ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hρpos h1mρ)).ne'
            field_simp [hρpos.ne', hrt_ne]; ring
        . have hρgt : 1 / 2 < ρ := lt_of_not_ge hle; have hsgt : ¬ (s.1 0 ≤ 0) := by linarith
          have hle' : ¬ (eN w.1 ≤ 1 - (1 : UI).1 / 2) := by
            change ¬ (ρ ≤ 1 - (1 : ℝ) / 2); linarith
          have hρlt1 : ρ < 1 := by
            by_contra hge1
            have hρeq1 : ρ = 1 := le_antisymm hρ1 (le_of_not_gt hge1); have hem : embedB kf w = x := by
              apply stE; change st2fV (B[kf.1]'kf.2) (e kf) (b2s r w) = x.1; rw [b2s_s2b, st2f_f2st]
            exact hxA (hem ▸ hembedB_bdry kf w hρeq1)
          have h1mρ : 0 < 1 - ρ := by linarith
          have htn_ne : eN (spT s) ≠ 0 := by
            rw [htn]; exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos (by linarith) h1mρ)).ne'
          have hρw : (∑ i : Fin r, ((1 / ρ) * w.1 i) ^ 2) ≤ 1 := by
            rw [← eNsq, eNsm (by positivity)]
            have : 1 / ρ * ρ = 1 := by field_simp [(show ρ ≠ 0 by linarith)]
            change (1 / ρ * ρ) ^ 2 ≤ 1; rw [this]; norm_num
          have heqB : (∑ i : Fin r, eqBV s i ^ 2) ≤ 1 := by
            have heq_fn : eqBV s = fun i => (1 / eN (spT s)) * spT s i :=
              funext fun i => by unfold eqBV; rw [if_neg htn_ne]
            rw [← eNsq, heq_fn, eNsm (div_nonneg zero_le_one (eNnn _))]; have : 1 / eN (spT s) * eN (spT s) = 1 := by
              field_simp [htn_ne]
            rw [this]; norm_num
          have hu_eq : (⟨fun i => (1 / ρ) * w.1 i, hρw⟩ : UBR r) = ⟨eqBV s, heqB⟩ := by
            apply stE; funext i; have heqv : eqBV s i = (1 / eN (spT s)) * spT s i := by
              unfold eqBV; rw [if_neg htn_ne]
            have hst : spT s i = (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) * w.1 i := by
              change b2spV w i.succ = _; unfold b2spV; change (if ρ = 0 then 0 else (2 * Real.sqrt (ρ * (1 - ρ)) / ρ) * w.1 i) = _; rw [if_neg (show ρ ≠ 0 by linarith)]
            change (1 / ρ) * w.1 i = eqBV s i; rw [heqv, hst, htn]; have hrt_ne : Real.sqrt (ρ * (1 - ρ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by linarith) h1mρ)).ne'
            field_simp [(show ρ ≠ 0 by linarith), hrt_ne]
          simp only [G_ball, dif_neg hle', ha1, invPair, dif_neg hsgt]; by_cases hle34 : ρ ≤ 3 / 4
          . have hs12 : s.1 0 ≤ 1 / 2 := by linarith
            rw [dif_pos hs12]; have hmin : min (1 : ℝ) (4 * (ρ - 1 / 2)) = 4 * (ρ - 1 / 2) := min_eq_right (by linarith)
            have hparam : clamp (min (1 : UI).1 (4 * (ρ - 1 / 2))) = clamp (2 * s.1 0) := by
              congr 1; simp only [Set.Icc.coe_one, hs0, hmin]; ring
            change inclA (H_A (clamp (min (1 : UI).1 (4 * (ρ - 1 / 2))), _)) = inclA (H_A (clamp (2 * s.1 0), _)); rw [hparam]; congr 2; refine prE rfl (stE ?_); change (embedB kf ⟨fun i => (1 / ρ) * w.1 i, hρw⟩).1 = (embedB kf ⟨eqBV s, heqB⟩).1
            exact cAg (fun z => (embedB kf z).1) hu_eq
          . have hs12 : ¬ (s.1 0 ≤ 1 / 2) := by linarith
            rw [dif_neg hs12]; have hmin : min (1 : ℝ) (4 * (ρ - 1 / 2)) = 1 := min_eq_left (by linarith)
            have hc1 : clamp (min (1 : UI).1 (4 * (ρ - 1 / 2))) = 1 := by
              apply stE; simp only [clamp, Set.Icc.coe_one, hmin]; norm_num
            change inclA (H_A (clamp (min (1 : UI).1 (4 * (ρ - 1 / 2))), _)) = inclA y0A; rw [hc1, hHA1]
    . intro x; have h0 : (⟨1 - (1 : UI).1, by norm_num, by norm_num⟩ : UI) = 0 := stE (by simp)
      change G_raw (⟨1 - (1 : UI).1, by norm_num, by norm_num⟩, x) = x
      rw [h0]; by_cases hxA : x ∈ CA
      . rw [hG_on_A 0 x hxA, hHA0]; rfl
      . obtain ⟨σ, hσF, hsupp⟩ := x.2.2.2; have hσB : σ ∈ B := by
          rcases (hsp.mem_iff σ).mp hσF with hσA | hσB
          . exact absurd ⟨σ, hσA, hsupp⟩ hxA
          . exact hσB
        obtain ⟨k, hk, rfl⟩ := lMGE.mp hσB; let kf : Fin m := ⟨k, hk⟩; have hxB : x ∈ CB kf := hsupp; rw [hG_on_Bk kf 0 x hxB]; set w := s2b r (f2st (B[kf.1]'kf.2) (e kf) x hxB); have hle : eN w.1 ≤ 1 - (0 : UI).1 / 2 := by
          simp [eNle1 w]
        simp only [G_ball, hle, ↓reduceDIte]; have hw_id : (⟨fun i => (1 / (1 - (0 : UI).1 / 2)) * w.1 i, by simpa using w.2⟩ : UBR r) = w := by
          apply stE; funext i; simp
        rw [hw_id]; apply stE; change st2fV (B[kf.1]'kf.2) (e kf) (b2s r w) = x.1; rw [b2s_s2b, st2f_f2st]
  exact ⟨⟨toFun, invFun, ⟨hleft_homotopy⟩, ⟨hright_homotopy⟩⟩⟩
end ShellingEngine
lemma flatMap_decompose {α β : Type*} (l : List α) (f : α -> List β)
    (J : ℕ) (hJ : J < (l.flatMap f).length) :
    ∃ (m : ℕ) (hm : m < l.length) (k : ℕ) (hk : k < (f l[m]).length), (l.flatMap f)[J] = (f l[m])[k] ∧
      (l.flatMap f).take J = (l.take m).flatMap f ++ (f l[m]).take k := by
  induction l generalizing J with
  | nil => simp at hJ
  | cons a l' ih =>
    have hJ' : J < (f a ++ l'.flatMap f).length := by simpa [List.flatMap_cons] using hJ
    by_cases hlt : J < (f a).length
    . refine ⟨0, Nat.zero_lt_succ _, J, hlt, ?_, ?_⟩
      . simp [List.flatMap_cons, lGAL hlt]
      . simp [List.flatMap_cons, lTAL hlt.le]
    . have hle : (f a).length ≤ J := Nat.le_of_not_lt hlt; have hJ2 : J - (f a).length < (l'.flatMap f).length := by
        rw [lLA] at hJ'; omega
      obtain ⟨m, hm, k, hk, hget, htake⟩ := ih (J - (f a).length) hJ2; refine ⟨m + 1, Nat.succ_lt_succ hm, k, hk, ?_, ?_⟩
      . have h1 : (List.flatMap f (a :: l'))[J] = (f a ++ l'.flatMap f)[J]'hJ' := by
          simp [List.flatMap_cons]
        rw [h1, lGAR hle]; exact hget
      . rw [List.flatMap_cons, lTA, List.take_of_length_le hle, htake, List.take_succ_cons, List.flatMap_cons, List.append_assoc]; simp only [List.getElem_cons_succ]
lemma coneS {P : Type*} [DecidableEq P] {r N : ℕ} (hN : 0 < N)
    (b : Fin N -> P) (hb_inj : fInj b)
    (L1 L2 : Fin N -> List (FS P))
    (hLsh : ∀ t : Fin N, PSh (r - 1) (L1 t ++ L2 t))
    (hr_pos : 1 ≤ r)
    (hdisj : ∀ (t i : Fin N) (σ : FS P), σ ∈ L1 t ++ L2 t -> b i ∉ σ)
    (hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [])
    (hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i)
    (hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 → ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ') :
    let F := (List.finRange N).flatMap (fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ))
    PSh r F ∧
    (∀ (t : Fin N), 0 < t.1 -> L2 t = [] → (∃ j : ℕ, ∃ hj : j < (L1 t).length, 0 < j /\ rSet ((L1 t).take j) (L1 t)[j] = (L1 t)[j]) → ∃ J : ℕ, ∃ hJ : J < F.length, 0 < J /\ rSet (F.take J) F[J] = F[J]) := by
  intro F; let block : Fin N -> List (FS P) := fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)
  have hbNe : ∀ t : Fin N, block t ≠ [] := fun t => by
    simp only [block, ne_eq, List.map_eq_nil_iff]; exact (hLsh t).nonempty
  have hbCd : ∀ t σ, σ ∈ block t -> σ.card = r + 1 := by
    intro t _ hmem; obtain ⟨σ, hσ, rfl⟩ := lMM.mp hmem; rw [cIn (hdisj t t σ hσ), (hLsh t).card_eq σ hσ]; omega
  have hbNd : ∀ t, (block t).Nodup := fun t => by
    refine lNMo ?_ (hLsh t).nodup; intro σ₁ h₁ σ₂ h₂ h12; have he := congr_arg (fun s => s.erase (b t)) h12
    simpa only [Finset.erase_insert (hdisj t t σ₁ h₁), Finset.erase_insert (hdisj t t σ₂ h₂)] using he
  have hF_ne : F ≠ [] := by
    intro hnil; have ht0 : (⟨0, hN⟩ : Fin N) ∈ List.finRange N := lMFR _; have hmem_nil : block ⟨0, hN⟩ = [] := (List.flatMap_eq_nil_iff.mp hnil) _ ht0; exact hbNe ⟨0, hN⟩ hmem_nil
  have hFNd : F.Nodup := by
    refine lNFM.mpr ⟨fun t _ => hbNd t, ?_⟩
    refine (List.nodup_finRange N).pairwise_of_forall_ne fun t1 _ t2 _ hne => ?_
    intro X hX1 hX₂; obtain ⟨σ₁, hσ₁, rfl⟩ := lMM.mp hX1; obtain ⟨σ₂, hσ₂, hXeq⟩ := lMM.mp hX₂; have hb1_in : b t1 ∈ insert (b t2) σ₂ := hXeq ▸ mInS (b t1) σ₁; rcases mIn.mp hb1_in with heq | hmem2
    . exact hne (hb_inj heq)
    . exact hdisj t2 t1 σ₂ hσ₂ hmem2
  have hFCd : ∀ σ ∈ F, σ.card = r + 1 := by
    intro σ hσ; obtain ⟨t, _, hmem⟩ := lMFM.mp hσ; exact hbCd t σ hmem
  have hrLf : ∀ (t : Fin N) (k : ℕ) (hk : k < (L1 t ++ L2 t).length)
      (pref : List (FS P)),
      rSet ((L1 t ++ L2 t).take k) (L1 t ++ L2 t)[k] ⊆ rSet (pref ++ (block t).take k) (insert (b t) (L1 t ++ L2 t)[k]) := by
    intro t k hk pref v hv; simp only [rSet, mF] at hv ⊢; obtain ⟨hvσ, τ₀, hτ₀, hsub⟩ := hv; have hv_ne : v ≠ b t := fun h => hdisj t t _ (lGEM hk) (h ▸ hvσ)
    refine ⟨mInO hvσ, insert (b t) τ₀, ?_, ?_⟩
    . refine lMAR pref ?_; rw [show (block t).take k = ((L1 t ++ L2 t).take k).map (fun σ => insert (b t) σ) by
        simp [block, List.map_take]]
      exact lMMO hτ₀
    . intro x hx; rw [mE] at hx; rcases mIn.mp hx.2 with rfl | hxσ
      . exact mInS _ _
      . exact mInO (hsub (mE.mpr ⟨hx.1, hxσ⟩))
  have hbRs : ∀ (t : Fin N) (ht : 0 < t.1) (σ₀ : FS P) (hσ₀ : σ₀ ∈ L1 t)
      (tail : List (FS P)),
      b t ∈ rSet (((List.finRange N).take t.1).flatMap block ++ tail) (insert (b t) σ₀) := by
    intro t ht σ₀ hσ₀ tail; simp only [rSet, mF]; refine ⟨mInS _ _, ?_⟩; obtain ⟨i, hit, hi_mem⟩ := hL1p t ht σ₀ hσ₀; refine ⟨insert (b i) σ₀, lMAL tail ?_, ?_⟩
    . refine lMFM.mpr ⟨i, ?_, lMMO hi_mem⟩; rw [lMGE]; refine ⟨i.1, by simp [List.length_take]; exact hit, ?_⟩
      simp [List.getElem_take, List.getElem_finRange]
    . rw [Finset.erase_insert (hdisj t t σ₀ (lMAL _ hσ₀))]; exact sIn (b i) σ₀
  have hF_shell : ∀ (J : ℕ) (hJ : J < F.length), 0 < J →
      (rSet (F.take J) F[J]).Nonempty ∧
      ∀ τ ∈ F.take J, ∃ v ∈ rSet (F.take J) F[J], v ∉ τ := by
    intro J hJ hJpos; obtain ⟨m, hm, k, hk_blk, hget, htake⟩ := flatMap_decompose (List.finRange N) block J hJ; have hmN : m < N := by simpa [List.length_finRange] using hm
    set t : Fin N := ⟨m, hmN⟩; have htm : (List.finRange N)[m] = t := by simp [t, List.getElem_finRange]
    simp only [htm] at hk_blk hget htake; have hk : k < (L1 t ++ L2 t).length := by simpa [block, lLM] using hk_blk
    set σ₀ : FS P := (L1 t ++ L2 t)[k]; have hFJ : F[J] = insert (b t) σ₀ := by
      rw [hget]; simp only [block, lGM, σ₀]
    rw [hFJ, htake]; set pref := ((List.finRange N).take t.1).flatMap block; have htake_blk : (block t).take k = ((L1 t ++ L2 t).take k).map (fun σ => insert (b t) σ) := by
      simp [block, List.map_take]
    by_cases ht0 : t.1 = 0
    . have hpref_nil : pref = [] := by simp [pref, ht0]
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hlen : (F.take J).length = J := List.length_take_of_le hJ.le; rw [htake, hpref_nil, hk0] at hlen; simp at hlen; omega
      obtain ⟨hne_r, hcov_r⟩ := (hLsh t).shell k hk hkpos; refine ⟨hne_r.mono (hrLf t k hk pref), fun τ hτ => ?_⟩
      rw [hpref_nil, List.nil_append, htake_blk] at hτ; obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hτ; obtain ⟨v, hv, hv_not⟩ := hcov_r τ₀ hτ₀; have hvσ : v ∈ σ₀ := (mF.mp hv).1; have hv_ne : v ≠ b t := fun h => hdisj t t σ₀ (lGEM hk) (h ▸ hvσ)
      refine ⟨v, hrLf t k hk pref hv, ?_⟩; simp [Finset.mem_insert, hv_ne, hv_not]
    . have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht0; by_cases hkL1 : k < (L1 t).length
      . have hσ₀_L1 : σ₀ ∈ L1 t := by
          have : σ₀ = (L1 t)[k] := by simp [σ₀, lGAL hkL1]
          rw [this]; exact lGEM hkL1
        have hbt_in : b t ∈ rSet (pref ++ (block t).take k) (insert (b t) σ₀) := hbRs t htpos σ₀ hσ₀_L1 ((block t).take k); refine ⟨⟨b t, hbt_in⟩, fun τ hτ => ?_⟩
        rcases lMA.mp hτ with hτ_pref | hτ_blk
        . refine ⟨b t, hbt_in, ?_⟩; obtain ⟨i, hi_take, hi_blk⟩ := lMFM.mp hτ_pref; obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hi_blk; have hit : i.1 < t.1 := by
            obtain ⟨idx, hidx, hget_i⟩ := lMGE.mp hi_take; have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); have hidx_N : idx < N := lt_trans hidx_lt t.2; have hi_eq : i = ⟨idx, hidx_N⟩ := by
              rw [← hget_i]; simp [List.getElem_take, List.getElem_finRange]
            rw [hi_eq]; exact hidx_lt
          have hne_bi : b t ≠ b i := fun h => (Nat.ne_of_gt hit) (congr_arg Fin.val (hb_inj h))
          simp [Finset.mem_insert, hne_bi, hdisj i t τ₀ hτ₀]
        . rw [htake_blk] at hτ_blk; obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hτ_blk; have hkpos : 0 < k := by
            by_contra h0; have hk0 : k = 0 := by omega
            simp [hk0] at hτ₀
          obtain ⟨_, hcov_r⟩ := (hLsh t).shell k hk hkpos; obtain ⟨v, hv, hv_not⟩ := hcov_r τ₀ hτ₀; have hvσ : v ∈ σ₀ := (mF.mp hv).1; have hv_ne : v ≠ b t := fun h => hdisj t t σ₀ (lGEM hk) (h ▸ hvσ)
          refine ⟨v, hrLf t k hk pref hv, ?_⟩; simp [Finset.mem_insert, hv_ne, hv_not]
      . have hleL1 : (L1 t).length ≤ k := Nat.le_of_not_lt hkL1; have hL1_pos : 0 < (L1 t).length := List.length_pos_of_ne_nil (hL1n t htpos); have hkpos : 0 < k := ltLL hL1_pos hleL1; have hσ₀_L2 : σ₀ ∈ L2 t := by
          have hk2 : k - (L1 t).length < (L2 t).length := by
            rw [lLA] at hk; omega
          have : σ₀ = (L2 t)[k - (L1 t).length] := by simp [σ₀, lGAR hleL1]
          rw [this]; exact lGEM hk2
        obtain ⟨hne_r, hcov_r⟩ := (hLsh t).shell k hk hkpos; refine ⟨hne_r.mono (hrLf t k hk pref), fun τ hτ => ?_⟩
        rcases lMA.mp hτ with hτ_pref | hτ_blk
        . obtain ⟨i, hi_take, hi_blk⟩ := lMFM.mp hτ_pref; obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hi_blk; have hit : i.1 < t.1 := by
            obtain ⟨idx, hidx, hget_i⟩ := lMGE.mp hi_take; have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); have hidx_N : idx < N := lt_trans hidx_lt t.2; have hi_eq : i = ⟨idx, hidx_N⟩ := by
              rw [← hget_i]; simp [List.getElem_take, List.getElem_finRange]
            rw [hi_eq]; exact hidx_lt
          obtain ⟨σ', hσ'_L1, hsub_inter⟩ := hL2c t htpos σ₀ hσ₀_L2 i hit τ₀ hτ₀; have hσ'_take : σ' ∈ (L1 t ++ L2 t).take k := by
            rw [lTA, List.take_of_length_le hleL1]; exact lMAL _ hσ'_L1
          obtain ⟨v, hv, hv_not_σ'⟩ := hcov_r σ' hσ'_take; have hvσ : v ∈ σ₀ := (mF.mp hv).1; have hv_not_τ₀ : v ∉ τ₀ := fun h => hv_not_σ' (hsub_inter (mIt.mpr ⟨h, hvσ⟩))
          have hv_ne_bi : v ≠ b i := fun h => hdisj t i σ₀ (lGEM hk) (h ▸ hvσ)
          refine ⟨v, hrLf t k hk pref hv, ?_⟩; simp [Finset.mem_insert, hv_ne_bi, hv_not_τ₀]
        . rw [htake_blk] at hτ_blk; obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hτ_blk; obtain ⟨v, hv, hv_not⟩ := hcov_r τ₀ hτ₀; have hvσ : v ∈ σ₀ := (mF.mp hv).1; have hv_ne : v ≠ b t := fun h => hdisj t t σ₀ (lGEM hk) (h ▸ hvσ)
          refine ⟨v, hrLf t k hk pref hv, ?_⟩; simp [Finset.mem_insert, hv_ne, hv_not]
  refine ⟨⟨hF_ne, hFNd, hFCd, hF_shell⟩, ?_⟩; intro t htpos hL2nil ⟨j, hj, hjpos, hspan⟩; set pref := ((List.finRange N).take t.1).flatMap block; set suf := ((List.finRange N).drop (t.1 + 1)).flatMap block; have hfin_split : List.finRange N = (List.finRange N).take t.1 ++ [t] ++ (List.finRange N).drop (t.1 + 1) := by
    have h1 := (List.take_append_drop t.1 (List.finRange N)).symm; have ht_lt : t.1 < (List.finRange N).length := by simp [List.length_finRange, t.2]
    have hdrop : (List.finRange N).drop t.1 = (List.finRange N)[t.1] :: (List.finRange N).drop (t.1 + 1) := List.drop_eq_getElem_cons ht_lt; have hget_t : (List.finRange N)[t.1] = t := by simp [List.getElem_finRange]
    rw [hdrop, hget_t] at h1; simpa [List.append_assoc] using h1
  have hF_split : F = pref ++ block t ++ suf := by
    conv_lhs => rw [show F = (List.finRange N).flatMap block from rfl, hfin_split]
    simp [pref, suf, List.flatMap_append]
  have hblk_eq : block t = (L1 t).map (fun σ => insert (b t) σ) := by
    simp [block, hL2nil]
  have hj_blk : j < (block t).length := by rw [hblk_eq, lLM]; exact hj
  set J := pref.length + j; have hJ : J < F.length := by
    rw [hF_split, lLA, lLA]; omega
  have hJpos : 0 < J := by omega
  have hFJ : F[J] = insert (b t) (L1 t)[j] := by
    have h1 : F[J] = (pref ++ (block t ++ suf))[pref.length + j]'(by
        rw [← List.append_assoc, <- hF_split]; exact hJ) := by
      simp only [hF_split, List.append_assoc, J]
    rw [h1, lGAR (Nat.le_add_right _ _)]; have hsub : pref.length + j - pref.length = j := Nat.add_sub_cancel_left _ _; simp only [hsub]; rw [lGAL hj_blk]; simp only [hblk_eq, lGM]
  have hFtake : F.take J = pref ++ (block t).take j := by
    rw [hF_split, List.append_assoc, lTA, List.take_of_length_le (Nat.le_add_right _ _)]; have hsub : pref.length + j - pref.length = j := Nat.add_sub_cancel_left _ _; rw [hsub, lTAL hj_blk.le]
  refine ⟨J, hJ, hJpos, ?_⟩; rw [hFJ, hFtake]; apply sAsy
  . exact fFS _ _
  . intro x hx; rcases mIn.mp hx with rfl | hx0
    . exact hbRs t htpos (L1 t)[j] (lGEM hj) ((block t).take j)
    . have hkL : j < (L1 t ++ L2 t).length := by simp [hL2nil, hj]
      have hsub := hrLf t j hkL pref; have hgetL : (L1 t ++ L2 t)[j] = (L1 t)[j] := by simp [hL2nil]
      have htakeL : (L1 t ++ L2 t).take j = (L1 t).take j := by simp [hL2nil]
      rw [hgetL, htakeL, hspan] at hsub; exact hsub hx0
structure QS where
  V : Type
  [addCommGroup : AddCommGroup V]
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  char2 : ∀ x : V, x + x = 0
  Q : V -> ZMod 2
  Q_zero : Q 0 = 0
  B_add_left : ∀ x y z : V, (Q (x + y + z) + Q (x + y) + Q z) = (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z)
  B_nondeg : ∀ x : V, x ≠ 0 -> ∃ y : V, Q (x + y) + Q x + Q y = 1
local instance (S : QS) : AddCommGroup S.V := S.addCommGroup
local instance (S : QS) : Fintype S.V := S.fintype
local instance (S : QS) : DecidableEq S.V := S.decEq
namespace QS
lemma z2c (a : ZMod 2) : a = 0 \/ a = 1 := by
  fin_cases a
  . left; rfl
  . right; rfl
lemma z2as (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide
lemma z2n0 (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases z2c a with rfl | rfl <;> decide
lemma z2n1 (a : ZMod 2) : a ≠ 1 ↔ a = 0 := by
  rcases z2c a with rfl | rfl <;> decide
def B (S : QS) (x y : S.V) : ZMod 2 := S.Q (x + y) + S.Q x + S.Q y
lemma neg_eq_self (S : QS) (x : S.V) : -x = x := neg_eq_of_add_eq_zero_right (S.char2 x)
lemma acR (S : QS) (x y : S.V) : x + y + y = x := by
  rw [add_assoc, S.char2 y, add_zero]
lemma acL (S : QS) (x y : S.V) : x + (x + y) = y := by
  rw [← add_assoc, S.char2 x, zero_add]
lemma Q_add (S : QS) (x y : S.V) : S.Q (x + y) = S.Q x + S.Q y + S.B x y := by
  unfold B; have h1 := z2as (S.Q x); have h2 := z2as (S.Q y)
  calc S.Q (x + y) = S.Q (x + y) + (S.Q x + S.Q x) + (S.Q y + S.Q y) := by rw [h1, h2, add_zero, add_zero]
    _ = S.Q x + S.Q y + (S.Q (x + y) + S.Q x + S.Q y) := by ring
lemma Bsy (S : QS) (x y : S.V) : S.B x y = S.B y x := by
  unfold B; rw [add_comm x y]; ring
lemma B_self (S : QS) (x : S.V) : S.B x x = 0 := by
  unfold B; rw [S.char2 x, S.Q_zero, zero_add, z2as]
lemma Bzl (S : QS) (x : S.V) : S.B 0 x = 0 := by
  unfold B; rw [zero_add, S.Q_zero, add_zero, z2as]
lemma Bzr (S : QS) (x : S.V) : S.B x 0 = 0 := by
  rw [Bsy, Bzl]
lemma B_add_left' (S : QS) (x y z : S.V) : S.B (x + y) z = S.B x z + S.B y z := S.B_add_left x y z
lemma Bar (S : QS) (x y z : S.V) : S.B x (y + z) = S.B x y + S.B x z := by
  rw [S.Bsy x (y + z), S.B_add_left' y z x, S.Bsy y x, S.Bsy z x]
def sm2 (S : QS) (a : ZMod 2) (x : S.V) : S.V := if a = 0 then 0 else x
lemma smul2_zero (S : QS) (x : S.V) : S.sm2 0 x = 0 := by simp [sm2]
lemma smul2_one (S : QS) (x : S.V) : S.sm2 1 x = x := by simp [sm2]
lemma Q_smul2 (S : QS) (a : ZMod 2) (x : S.V) : S.Q (S.sm2 a x) = a * S.Q x := by
  fin_cases a
  . change S.Q (S.sm2 0 x) = 0 * S.Q x; simp [sm2, S.Q_zero]
  . change S.Q (S.sm2 1 x) = 1 * S.Q x; simp [sm2]
lemma Bsl (S : QS) (a : ZMod 2) (x y : S.V) : S.B (S.sm2 a x) y = a * S.B x y := by
  fin_cases a
  . change S.B (S.sm2 0 x) y = 0 * S.B x y; simp [sm2, Bzl]
  . change S.B (S.sm2 1 x) y = 1 * S.B x y; simp [sm2]
lemma Bsr (S : QS) (a : ZMod 2) (x y : S.V) : S.B x (S.sm2 a y) = a * S.B x y := by
  rw [S.Bsy, S.Bsl, S.Bsy]
lemma exPt (S : QS) {p : S.V} (hp0 : p ≠ 0) (hpQ : S.Q p = 0) : ∃ q : S.V, q ≠ 0 /\ S.Q q = 0 /\ S.B p q = 1 := by
  obtain ⟨y, hy⟩ := S.B_nondeg p hp0; have hBy : S.B p y = 1 := hy; let q := y + S.sm2 (S.Q y) p; have hBq : S.B p q = 1 := by
    simp only [q, Bar, Bsr, B_self, mul_zero, add_zero, hBy]
  have hQq : S.Q q = 0 := by
    rw [show q = y + S.sm2 (S.Q y) p from rfl, S.Q_add, S.Q_smul2, hpQ, mul_zero, add_zero, S.Bsy y, S.Bsl, hBy, mul_one]; exact z2as (S.Q y)
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, Bzr] at hBq; exact z01 hBq
  exact ⟨q, hq0, hQq, hBq⟩
def link (S : QS) (p q : S.V) (_hpQ : S.Q p = 0) (_hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : QS where
  V := {x : S.V // S.B p x = 0 /\ S.B q x = 0}
  addCommGroup := letI : Zero {x : S.V // S.B p x = 0 /\ S.B q x = 0} := ⟨⟨0, Bzr S p, Bzr S q⟩⟩
    letI : Add {x : S.V // S.B p x = 0 /\ S.B q x = 0} := ⟨fun x y => ⟨x.1 + y.1, by rw [Bar, x.2.1, y.2.1, add_zero], by rw [Bar, x.2.2, y.2.2, add_zero]⟩⟩
    letI : Neg {x : S.V // S.B p x = 0 /\ S.B q x = 0} := ⟨fun x => x⟩
    { add_assoc := fun a b c => stE (add_assoc a.1 b.1 c.1)
      zero_add := fun a => stE (zero_add a.1)
      add_zero := fun a => stE (add_zero a.1)
      add_comm := fun a b => stE (add_comm a.1 b.1)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => stE (S.char2 a.1) }
  fintype := inferInstance
  decEq := inferInstance
  char2 := fun x => stE (S.char2 x.1)
  Q := fun x => S.Q x.1
  Q_zero := S.Q_zero
  B_add_left := fun x y z => S.B_add_left x.1 y.1 z.1
  B_nondeg := fun x hx => by
    have hx1 : x.1 ≠ 0 := fun h => hx (stE h)
    obtain ⟨y, hy⟩ := S.B_nondeg x.1 hx1
    let y' : S.V := y + S.sm2 (S.B q y) p + S.sm2 (S.B p y) q
    have hpy' : S.B p y' = 0 := by
      simp only [y', Bar, Bsr, B_self, hBpq, mul_zero, mul_one, add_zero]; exact z2as (S.B p y)
    have hqy' : S.B q y' = 0 := by
      simp only [y', Bar, Bsr, B_self, S.Bsy q p, hBpq, mul_zero, mul_one, add_zero]; exact z2as (S.B q y)
    refine ⟨⟨y', hpy', hqy'⟩, ?_⟩; change S.B x.1 y' = 1; simp only [y', Bar, Bsr, S.Bsy x.1 p, S.Bsy x.1 q, x.2.1, x.2.2, mul_zero, add_zero]; exact hy
def linkEquiv (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : S.V ≃ ZMod 2 × ZMod 2 × (S.link p q hpQ hqQ hBpq).V where
  toFun x := (S.B q x, S.B p x, ⟨x + S.sm2 (S.B q x) p + S.sm2 (S.B p x) q, by
        simp only [Bar, Bsr, B_self, hBpq, mul_zero, mul_one, add_zero]
        exact z2as (S.B p x),
      by
        simp only [Bar, Bsr, B_self, S.Bsy q p, hBpq, mul_zero, mul_one, add_zero]
        exact z2as (S.B q x)⟩)
  invFun t := S.sm2 t.1 p + S.sm2 t.2.1 q + t.2.2.1
  left_inv x := by
    calc S.sm2 (S.B q x) p + S.sm2 (S.B p x) q + (x + S.sm2 (S.B q x) p + S.sm2 (S.B p x) q)
        = x + (S.sm2 (S.B q x) p + S.sm2 (S.B q x) p) + (S.sm2 (S.B p x) q + S.sm2 (S.B p x) q) := by abel
      _ = x := by rw [S.char2, S.char2, add_zero, add_zero]
  right_inv := by
    rintro ⟨a, b, w⟩; have h1 : S.B q (S.sm2 a p + S.sm2 b q + w.1) = a := by
      simp only [Bar, Bsr, S.Bsy q p, hBpq, B_self, w.2.2, mul_one, mul_zero, add_zero]
    have h2 : S.B p (S.sm2 a p + S.sm2 b q + w.1) = b := by
      simp only [Bar, Bsr, hBpq, B_self, w.2.1, mul_one, mul_zero, zero_add, add_zero]
    refine prE h1 (prE h2 (stE ?_)); dsimp only; rw [h1, h2]
    calc S.sm2 a p + S.sm2 b q + w.1 + S.sm2 a p + S.sm2 b q
        = w.1 + (S.sm2 a p + S.sm2 a p) + (S.sm2 b q + S.sm2 b q) := by abel
      _ = w.1 := by rw [S.char2, S.char2, add_zero, add_zero]
lemma Q_linkEquiv_symm (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (a b : ZMod 2) (w : (S.link p q hpQ hqQ hBpq).V) :
    S.Q ((S.linkEquiv p q hpQ hqQ hBpq).symm (a, b, w)) = a * b + S.Q w.1 := by
  change S.Q (S.sm2 a p + S.sm2 b q + w.1) = a * b + S.Q w.1; rw [Q_add, Q_add, Q_smul2, Q_smul2, hpQ, hqQ, mul_zero, mul_zero, zero_add, zero_add, Bsl, Bsr, hBpq, mul_one, B_add_left', Bsl, Bsl, w.2.1, w.2.2, mul_zero, mul_zero, add_zero, add_zero]
def zCnt (k : ℕ) (minus : Bool) : ℕ := if k = 0 then 1
  else if minus then 2 ^ (2 * k - 1) - 2 ^ (k - 1)
  else 2 ^ (2 * k - 1) + 2 ^ (k - 1)
def HTyp (S : QS) (k : ℕ) (minus : Bool) : Prop := Fintype.card S.V = 2 ^ (2 * k) ∧
  (Finset.univ.filter (fun x : S.V => S.Q x = 0)).card = zCnt k minus
lemma card_link (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : Fintype.card S.V = 4 * Fintype.card (S.link p q hpQ hqQ hBpq).V := by
  have h := Fintype.card_congr (S.linkEquiv p q hpQ hqQ hBpq); simp only [Fintype.card_prod, ZMod.card] at h; linarith
lemma zeros_link (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : (Finset.univ.filter (fun x : S.V => S.Q x = 0)).card = 2 * (Finset.univ.filter (fun w : (S.link p q hpQ hqQ hBpq).V => S.Q w.1 = 0)).card + Fintype.card (S.link p q hpQ hqQ hBpq).V := by
  set W := S.link p q hpQ hqQ hBpq; let e := S.linkEquiv p q hpQ hqQ hBpq; have hcard : (Finset.univ.filter (fun x : S.V => S.Q x = 0)).card = (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × W.V => t.1 * t.2.1 + S.Q t.2.2.1 = 0)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    . intro x hx; simp only [mF, mUv, true_and] at hx ⊢; have hQ := S.Q_linkEquiv_symm p q hpQ hqQ hBpq (e x).1 (e x).2.1 (e x).2.2; have he : e.symm ((e x).1, (e x).2.1, (e x).2.2) = x := e.symm_apply_apply x; rw [he] at hQ; rw [← hQ, hx]
    . intro x₁ _ x₂ _ h; exact e.injective h
    . intro t ht; simp only [mF, mUv, true_and] at ht; refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩; simp only [mF, mUv, true_and]; have hQ := S.Q_linkEquiv_symm p q hpQ hqQ hBpq t.1 t.2.1 t.2.2; exact hQ.trans ht
  rw [hcard]; let Z := (Finset.univ.filter (fun w : W.V => S.Q w.1 = 0)).card
  let O := (Finset.univ.filter (fun w : W.V => S.Q w.1 = 1)).card
  have hZO : Z + O = Fintype.card W.V := by
    have hdisj : Disjoint (Finset.univ.filter (fun w : W.V => S.Q w.1 = 0))
        (Finset.univ.filter (fun w : W.V => S.Q w.1 = 1)) := by
      rw [fDF]; intro w _ h0 h1; rw [h0] at h1; exact z01 h1
    rw [← cUD hdisj]; have hun : Finset.univ.filter (fun w : W.V => S.Q w.1 = 0) ∪ Finset.univ.filter (fun w : W.V => S.Q w.1 = 1) = Finset.univ := by
      ext w; simp only [mU, mF, mUv, true_and, iff_true]; exact z2c (S.Q w.1)
    rw [hun, cUv]
  have hsum : (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × W.V => t.1 * t.2.1 + S.Q t.2.2.1 = 0)).card = ∑ a : ZMod 2, ∑ b : ZMod 2, (Finset.univ.filter (fun w : W.V => a * b + S.Q w.1 = 0)).card := by
    simp only [fCFl, Fintype.sum_prod_type]
  rw [hsum]; have hfib : ∀ a b : ZMod 2, (Finset.univ.filter (fun w : W.V => a * b + S.Q w.1 = 0)).card = if a * b = 0 then Z else O := by
    intro a b; rcases z2c a with rfl | rfl <;> rcases z2c b with rfl | rfl
    . simp [Z]
    . simp [Z]
    . simp [Z]
    . simp only [mul_one, one_ne_zero, ↓reduceIte, O]; congr 1; ext w; simp only [mF, mUv, true_and]; rcases z2c (S.Q w.1) with h | h <;> rw [h] <;> decide
  simp_rw [hfib]; have huniv2 : (Finset.univ : FS (ZMod 2)) = {0, 1} := by decide
  have heval : ∑ a : ZMod 2, ∑ b : ZMod 2, (if a * b = 0 then Z else O) = 3 * Z + O := by
    simp only [huniv2, fSPr (show (0 : ZMod 2) ≠ 1 by decide)]
    simp only [mul_zero, mul_one, ↓reduceIte, one_ne_zero]; ring
  rw [heval]; change 3 * Z + O = 2 * Z + Fintype.card W.V; omega
lemma hasType_link {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hk : 1 ≤ k) (hm : minus = false \/ 2 ≤ k)
    (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) :
    (S.link p q hpQ hqQ hBpq).HTyp (k - 1) minus := by
  have hcardS := hT.1; have hcardL := S.card_link p q hpQ hqQ hBpq; have hcardW : Fintype.card (S.link p q hpQ hqQ hBpq).V = 2 ^ (2 * (k - 1)) := by
    have hpow : 2 ^ (2 * k) = 4 * 2 ^ (2 * (k - 1)) := by
      calc 2 ^ (2 * k) = 2 ^ (2 * (k - 1) + 2) := by congr 1; omega
        _ = 4 * 2 ^ (2 * (k - 1)) := by rw [pow_add]; ring
    omega
  refine ⟨hcardW, ?_⟩; have hz := S.zeros_link p q hpQ hqQ hBpq; rw [hT.2, hcardW] at hz; cases minus with
  | false =>
    by_cases hk1 : k = 1
    . subst hk1; simp only [zCnt, Nat.sub_self, one_ne_zero, ↓reduceIte, Bool.false_eq_true] at hz ⊢; norm_num at hz; change (Finset.univ.filter (fun w : (S.link p q hpQ hqQ hBpq).V => S.Q w.1 = 0)).card = 1
      omega
    . have hk2 : 2 ≤ k := by omega
      have hne0 : k ≠ 0 := by omega
      have hne1 : k - 1 ≠ 0 := by omega
      simp only [zCnt, hne0, hne1, ↓reduceIte, Bool.false_eq_true] at hz ⊢; have h1 : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * (k - 1) - 1) + 2 ^ (2 * (k - 1)) := by
        have ha : 2 ^ (2 * k - 1) = 4 * 2 ^ (2 * (k - 1) - 1) := by
          calc 2 ^ (2 * k - 1) = 2 ^ ((2 * (k - 1) - 1) + 2) := by congr 1; omega
            _ = 4 * 2 ^ (2 * (k - 1) - 1) := by rw [pow_add]; ring
        have hb : 2 ^ (2 * (k - 1)) = 2 * 2 ^ (2 * (k - 1) - 1) := by
          calc 2 ^ (2 * (k - 1)) = 2 ^ ((2 * (k - 1) - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (2 * (k - 1) - 1) := by rw [pow_succ]; ring
        omega
      have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 1 - 1) := by
        calc 2 ^ (k - 1) = 2 ^ ((k - 1 - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (k - 1 - 1) := by rw [pow_succ]; ring
      change (Finset.univ.filter (fun w : (S.link p q hpQ hqQ hBpq).V => S.Q w.1 = 0)).card = _
      omega
  | true =>
    have hk2 : 2 ≤ k := by rcases hm with h | h; exact absurd h (by decide); exact h
    have hne0 : k ≠ 0 := by omega
    have hne1 : k - 1 ≠ 0 := by omega
    simp only [zCnt, hne0, hne1, ↓reduceIte] at hz ⊢; have h1 : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * (k - 1) - 1) + 2 ^ (2 * (k - 1)) := by
      have ha : 2 ^ (2 * k - 1) = 4 * 2 ^ (2 * (k - 1) - 1) := by
        calc 2 ^ (2 * k - 1) = 2 ^ ((2 * (k - 1) - 1) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (2 * (k - 1) - 1) := by rw [pow_add]; ring
      have hb : 2 ^ (2 * (k - 1)) = 2 * 2 ^ (2 * (k - 1) - 1) := by
        calc 2 ^ (2 * (k - 1)) = 2 ^ ((2 * (k - 1) - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (2 * (k - 1) - 1) := by rw [pow_succ]; ring
      omega
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 1 - 1) := by
      calc 2 ^ (k - 1) = 2 ^ ((k - 1 - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (k - 1 - 1) := by rw [pow_succ]; ring
    have hle1 : 2 ^ (k - 1 - 1) ≤ 2 ^ (2 * (k - 1) - 1) := p2leR (by omega)
    change (Finset.univ.filter (fun w : (S.link p q hpQ hqQ hBpq).V => S.Q w.1 = 0)).card = _
    omega
lemma cSg2 {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hr : 1 ≤ if minus then k - 1 else k) :
    2 ≤ (Finset.univ.filter (fun x : S.V => x ≠ 0 /\ S.Q x = 0)).card := by
  have hz : 3 ≤ (Finset.univ.filter (fun x : S.V => S.Q x = 0)).card := by
    rw [hT.2]; cases minus with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr; have hk0 : k ≠ 0 := by omega
      simp only [zCnt, hk0, ↓reduceIte, Bool.false_eq_true]; have h1 : 2 ≤ 2 ^ (2 * k - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * k - 1) := p2leR (by omega)
      have h2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    | true =>
      simp only [↓reduceIte] at hr; have hk2 : 2 ≤ k := by omega
      have hk0 : k ≠ 0 := by omega
      simp only [zCnt, hk0, ↓reduceIte]; have h2 : 2 ≤ 2 ^ (k - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - 1) := p2leR (by omega)
      have h4 : 4 * 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := by
        calc 4 * 2 ^ (k - 1) = 2 ^ ((k - 1) + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (2 * k - 1) := p2leR (by omega)
      omega
  have hsplit : (Finset.univ.filter (fun x : S.V => S.Q x = 0)) = insert 0 (Finset.univ.filter (fun x : S.V => x ≠ 0 /\ S.Q x = 0)) := by
    ext x; simp only [mF, mUv, true_and, mIn]; by_cases hx : x = 0
    . subst hx; simp [S.Q_zero]
    . simp [hx]
  have h0not : (0 : S.V) ∉ Finset.univ.filter (fun x : S.V => x ≠ 0 /\ S.Q x = 0) := by simp
  rw [hsplit, cIn h0not] at hz; omega
lemma sing_eq_zero_of_witt_zero {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hr : (if minus then k - 1 else k) = 0) {x : S.V} (hx : S.Q x = 0) : x = 0 := by
  have hz1 : (Finset.univ.filter (fun y : S.V => S.Q y = 0)).card = 1 := by
    rw [hT.2]; cases minus with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr; simp [zCnt]
    | true =>
      simp only [↓reduceIte] at hr; by_cases hk0 : k = 0
      . subst hk0; simp [zCnt]
      . have hk1 : k = 1 := by omega
        subst hk1; simp [zCnt]
  have h0mem : (0 : S.V) ∈ Finset.univ.filter (fun y : S.V => S.Q y = 0) := by simp [S.Q_zero]
  have hxmem : x ∈ Finset.univ.filter (fun y : S.V => S.Q y = 0) := by simp [hx]
  exact Finset.card_le_one.mp (le_of_eq hz1) x hxmem 0 h0mem
end QS
def HasSp {P : Type*} [DecidableEq P] (F : List (FS P)) : Prop := ∃ j : ℕ, ∃ hj : j < F.length, 0 < j /\ rSet (F.take j) F[j] = F[j]
lemma hSp0 {P : Type*} [DecidableEq P] {F : List (FS P)}
    (hF : PSh 0 F) (hlen : 2 ≤ F.length) : HasSp F := by
  refine ⟨1, by omega, by omega, ?_⟩
  apply sAsy (fFS _ _); intro v hv; simp only [mF]; refine ⟨hv, F[0], ?_, ?_⟩
  . have h0 : 0 < (F.take 1).length := by simp [List.length_take]; omega
    have hmem := lGEM h0; simpa [lGT] using hmem
  . have hcard1 : F[1].card = 1 := hF.card_eq _ (lGEM (by omega))
    have her : (F[1].erase v).card = 0 := by rw [cEr hv, hcard1]
    rw [Finset.card_eq_zero.mp her]; exact eSb _
lemma mapS {P Q : Type*} [DecidableEq P] [DecidableEq Q] {r : ℕ}
    {F : List (FS P)} (hF : PSh r F) (f : P -> Q)
    (hinj : ∀ σ ∈ F, ∀ τ ∈ F, ∀ x ∈ σ, ∀ y ∈ τ, f x = f y -> x = y) :
    PSh r (F.map (Finset.image f)) ∧
    (HasSp F -> HasSp (F.map (Finset.image f))) := by
  have himg_inj_on : ∀ σ ∈ F, sIO f σ := fun σ hσ x hx y hy hxy =>
    hinj σ hσ σ hσ x hx y hy hxy
  have himg_eq : ∀ σ ∈ F, ∀ τ ∈ F, σ.image f = τ.image f -> σ = τ := by
    intro σ hσ τ hτ h; ext x; constructor
    . intro hx; have : f x ∈ τ.image f := h ▸ mIM f hx; obtain ⟨y, hy, hyx⟩ := mI.mp this; exact (hinj σ hσ τ hτ x hx y hy hyx.symm) ▸ hy
    . intro hx; have : f x ∈ σ.image f := h.symm ▸ mIM f hx; obtain ⟨y, hy, hyx⟩ := mI.mp this; exact (hinj τ hτ σ hσ x hx y hy hyx.symm) ▸ hy
  have hrestr_img : ∀ (j : ℕ) (hj : j < F.length), (rSet (F.take j) F[j]).image f ⊆ rSet ((F.map (Finset.image f)).take j) ((F.map (Finset.image f))[j]'(by simpa using hj)) := by
    intro j hj q hq; obtain ⟨v, hv, rfl⟩ := mI.mp hq; simp only [rSet, mF] at hv ⊢; obtain ⟨hvσ, τ, hτ, hsub⟩ := hv; have hτF : τ ∈ F := List.mem_of_mem_take hτ; refine ⟨by simp only [lGM]; exact mIM f hvσ, τ.image f, ?_, ?_⟩
    . rw [← List.map_take]; exact lMMO hτ
    . intro y hy; simp only [lGM, mE, mI] at hy; obtain ⟨hne, x, hx, rfl⟩ := hy; have hxv : x ≠ v := fun h => hne (cAg f h)
      exact mIM f (hsub (mE.mpr ⟨hxv, hx⟩))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  . simp [hF.nonempty]
  . exact lNMo (fun σ hσ τ hτ h => himg_eq σ hσ τ hτ h) hF.nodup
  . intro σ' hσ'; obtain ⟨σ, hσ, rfl⟩ := lMM.mp hσ'; rw [cIO (himg_inj_on σ hσ), hF.card_eq σ hσ]
  . intro j hj hjpos; have hjF : j < F.length := by simpa using hj
    obtain ⟨hne, hcov⟩ := hF.shell j hjF hjpos; refine ⟨(hne.image f).mono (hrestr_img j hjF), fun τ' hτ' => ?_⟩
    rw [← List.map_take] at hτ'; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hτ'; obtain ⟨v, hv, hvnot⟩ := hcov τ hτ; have hvσ : v ∈ F[j] := (mF.mp hv).1; refine ⟨f v, hrestr_img j hjF (mIM f hv), ?_⟩; intro hmem; obtain ⟨y, hy, hyv⟩ := mI.mp hmem; exact hvnot ((hinj τ (List.mem_of_mem_take hτ) F[j] (lGEM hjF) y hy v hvσ hyv) ▸ hy)
  . rintro ⟨j, hj, hjpos, hspan⟩; refine ⟨j, by simpa using hj, hjpos, ?_⟩
    have hsub := hrestr_img j hj; rw [hspan] at hsub; apply sAsy (fFS _ _); intro q hq; rw [lGM] at hq; exact hsub hq
lemma prodS {P : Type*} [DecidableEq P] {a b : ℕ}
    {F1 F₂ : List (FS P)} (hF1 : PSh a F1) (hF2 : PSh b F₂)
    (hdisj : ∀ σ₁ ∈ F1, ∀ σ₂ ∈ F₂, Disjoint σ₁ σ₂) :
    let F := F1.flatMap (fun σ₁ => F₂.map (fun σ₂ => σ₁ ∪ σ₂))
    PSh (a + b + 1) F ∧
    (∀ σ, σ ∈ F ↔ ∃ σ₁ ∈ F1, ∃ σ₂ ∈ F₂, σ = σ₁ ∪ σ₂) ∧
    (HasSp F1 -> HasSp F₂ -> HasSp F) := by
  intro F; let block : FS P -> List (FS P) := fun σ₁ => F₂.map (fun σ₂ => σ₁ ∪ σ₂)
  have hmem_iff : ∀ σ, σ ∈ F ↔ ∃ σ₁ ∈ F1, ∃ σ₂ ∈ F₂, σ = σ₁ ∪ σ₂ := by
    intro σ; simp only [F, lMFM, lMM]; constructor
    . rintro ⟨σ₁, h₁, σ₂, h₂, rfl⟩; exact ⟨σ₁, h₁, σ₂, h₂, rfl⟩
    . rintro ⟨σ₁, h₁, σ₂, h₂, rfl⟩; exact ⟨σ₁, h₁, σ₂, h₂, rfl⟩
  have hunion_inj : ∀ σ₁ ∈ F1, ∀ τ₁ ∈ F1, ∀ σ₂ ∈ F₂, ∀ τ₂ ∈ F₂, σ₁ ∪ σ₂ = τ₁ ∪ τ₂ -> σ₁ = τ₁ /\ σ₂ = τ₂ := by
    intro σ₁ hσ₁ τ₁ hτ₁ σ₂ hσ₂ τ₂ hτ₂ heq; constructor
    . ext x; constructor
      . intro hx; have h1 : x ∈ τ₁ ∪ τ₂ := heq ▸ mUL σ₂ hx; rcases mU.mp h1 with h | h
        . exact h
        . exact absurd h (dL.mp (hdisj σ₁ hσ₁ τ₂ hτ₂) hx)
      . intro hx; have h1 : x ∈ σ₁ ∪ σ₂ := heq.symm ▸ mUL τ₂ hx; rcases mU.mp h1 with h | h
        . exact h
        . exact absurd h (dL.mp (hdisj τ₁ hτ₁ σ₂ hσ₂) hx)
    . ext x; constructor
      . intro hx; have h1 : x ∈ τ₁ ∪ τ₂ := heq ▸ mUR σ₁ hx; rcases mU.mp h1 with h | h
        . exact absurd hx (dL.mp (hdisj τ₁ hτ₁ σ₂ hσ₂) h)
        . exact h
      . intro hx; have h1 : x ∈ σ₁ ∪ σ₂ := heq.symm ▸ mUR τ₁ hx; rcases mU.mp h1 with h | h
        . exact absurd hx (dL.mp (hdisj σ₁ hσ₁ τ₂ hτ₂) h)
        . exact h
  have hF_ne : F ≠ [] := by
    obtain ⟨σ₁, h₁⟩ := lEMn F1 hF1.nonempty; obtain ⟨σ₂, h₂⟩ := lEMn F₂ hF2.nonempty; exact lNNm ((hmem_iff _).mpr ⟨σ₁, h₁, σ₂, h₂, rfl⟩)
  have hFNd : F.Nodup := by
    refine lNFM.mpr ⟨fun σ₁ hσ₁ => ?_, ?_⟩
    . exact lNMo (fun σ₂ hσ₂ τ₂ hτ₂ h => (hunion_inj σ₁ hσ₁ σ₁ hσ₁ σ₂ hσ₂ τ₂ hτ₂ h).2) hF2.nodup
    . refine hF1.nodup.pairwise_of_forall_ne fun σ₁ hσ₁ τ₁ hτ₁ hne => ?_
      intro X hX1 hX₂; obtain ⟨σ₂, hσ₂, rfl⟩ := lMM.mp hX1; obtain ⟨τ₂, hτ₂, heq⟩ := lMM.mp hX₂; exact hne (hunion_inj σ₁ hσ₁ τ₁ hτ₁ σ₂ hσ₂ τ₂ hτ₂ heq.symm).1
  have hFCd : ∀ σ ∈ F, σ.card = a + b + 1 + 1 := by
    intro σ hσ; obtain ⟨σ₁, h₁, σ₂, h₂, rfl⟩ := (hmem_iff σ).mp hσ; rw [cUD (hdisj σ₁ h₁ σ₂ h₂), hF1.card_eq σ₁ h₁, hF2.card_eq σ₂ h₂]; omega
  have hrestr_left : ∀ (i : ℕ) (hi : i < F1.length) (k : ℕ) (hk : k < F₂.length)
      (tail : List (FS P)),
      rSet (F1.take i) F1[i] ⊆ rSet ((F1.take i).flatMap block ++ tail) (F1[i] ∪ F₂[k]) := by
    intro i hi k hk tail v hv; simp only [rSet, mF] at hv ⊢; obtain ⟨hv₁, τ₁, hτ₁, hsub⟩ := hv; have hdis := hdisj F1[i] (lGEM hi) F₂[k] (lGEM hk); have hv_not2 : v ∉ F₂[k] := dL.mp hdis hv₁; refine ⟨mUL _ hv₁, τ₁ ∪ F₂[k], lMAL tail ?_, ?_⟩
    . exact lMFM.mpr ⟨τ₁, hτ₁, lMMO (lGEM hk)⟩
    . intro x hx; rw [mE] at hx; rcases mU.mp hx.2 with hx1 | hx2
      . exact mUL _ (hsub (mE.mpr ⟨hx.1, hx1⟩))
      . exact mUR _ hx2
  have hrestr_right : ∀ (i : ℕ) (hi : i < F1.length) (k : ℕ) (hk : k < F₂.length)
      (pref : List (FS P)),
      rSet (F₂.take k) F₂[k] ⊆ rSet (pref ++ (block F1[i]).take k) (F1[i] ∪ F₂[k]) := by
    intro i hi k hk pref v hv; simp only [rSet, mF] at hv ⊢; obtain ⟨hv₂, τ₂, hτ₂, hsub⟩ := hv; have hdis := hdisj F1[i] (lGEM hi) F₂[k] (lGEM hk); have hv_not1 : v ∉ F1[i] := Finset.disjoint_right.mp hdis hv₂; refine ⟨mUR _ hv₂, F1[i] ∪ τ₂, lMAR pref ?_, ?_⟩
    . rw [show (block F1[i]).take k = (F₂.take k).map (fun σ₂ => F1[i] ∪ σ₂) by
        simp [block, List.map_take]]
      exact lMMO hτ₂
    . intro x hx; rw [mE] at hx; rcases mU.mp hx.2 with hx1 | hx2
      . exact mUL _ hx1
      . exact mUR _ (hsub (mE.mpr ⟨hx.1, hx2⟩))
  have hF_shell : ∀ (J : ℕ) (hJ : J < F.length), 0 < J →
      (rSet (F.take J) F[J]).Nonempty ∧
      ∀ τ ∈ F.take J, ∃ v ∈ rSet (F.take J) F[J], v ∉ τ := by
    intro J hJ hJpos; obtain ⟨i, hi, k, hk_blk, hget, htake⟩ := flatMap_decompose F1 block J hJ; have hk : k < F₂.length := by simpa [block] using hk_blk
    have hFJ : F[J] = F1[i] ∪ F₂[k] := by rw [hget]; simp only [block, lGM]
    rw [hFJ, htake]; have hpos_or : 0 < i \/ 0 < k := by
      by_contra h0; push Not at h0
      have hi0 : i = 0 := by omega
      have hk0 : k = 0 := by omega
      have hlen : (F.take J).length = J := List.length_take_of_le hJ.le; rw [htake] at hlen; subst hi0; subst hk0; simp at hlen; omega
    have hne_restr : (rSet ((F1.take i).flatMap block ++ (block F1[i]).take k) (F1[i] ∪ F₂[k])).Nonempty := by
      rcases hpos_or with hipos | hkpos
      . exact (hF1.shell i hi hipos).1.mono (hrestr_left i hi k hk _)
      . exact (hF2.shell k hk hkpos).1.mono (hrestr_right i hi k hk _)
    refine ⟨hne_restr, fun τ hτ => ?_⟩
    rcases lMA.mp hτ with hτ1 | hτ2
    . obtain ⟨τ₁, hτ₁, hτ_blk⟩ := lMFM.mp hτ1; obtain ⟨τ₂, hτ₂, rfl⟩ := lMM.mp hτ_blk; have hipos : 0 < i := by
        by_contra h0; have hi0 : i = 0 := by omega
        simp [hi0] at hτ₁
      obtain ⟨v, hv, hvnot⟩ := (hF1.shell i hi hipos).2 τ₁ hτ₁; have hv1 : v ∈ F1[i] := (mF.mp hv).1; have hv_not2 : v ∉ τ₂ := dL.mp (hdisj F1[i] (lGEM hi) τ₂ hτ₂) hv1; refine ⟨v, hrestr_left i hi k hk _ hv, ?_⟩; simp [Finset.mem_union, hvnot, hv_not2]
    . rw [show (block F1[i]).take k = (F₂.take k).map (fun σ₂ => F1[i] ∪ σ₂) by
        simp [block, List.map_take]] at hτ2
      obtain ⟨τ₂, hτ₂, rfl⟩ := lMM.mp hτ2; have hkpos : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        simp [hk0] at hτ₂
      obtain ⟨v, hv, hvnot⟩ := (hF2.shell k hk hkpos).2 τ₂ hτ₂; have hv2 : v ∈ F₂[k] := (mF.mp hv).1; have hv_not1 : v ∉ F1[i] := Finset.disjoint_right.mp (hdisj F1[i] (lGEM hi) F₂[k] (lGEM hk)) hv2; refine ⟨v, hrestr_right i hi k hk _ hv, ?_⟩; simp [Finset.mem_union, hv_not1, hvnot]
  refine ⟨⟨hF_ne, hFNd, hFCd, hF_shell⟩, hmem_iff, ?_⟩; rintro ⟨i, hi, hipos, hspan1⟩ ⟨k, hk, hkpos, hspan2⟩; set pref := (F1.take i).flatMap block; set suf := (F1.drop (i + 1)).flatMap block; have hF1_split : F1 = F1.take i ++ [F1[i]] ++ F1.drop (i + 1) := by
    have h1 := (List.take_append_drop i F1).symm; rw [List.drop_eq_getElem_cons hi] at h1; simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
  have hF_split : F = pref ++ block F1[i] ++ suf := by
    change F1.flatMap block = _
    conv_lhs => rw [hF1_split]
    simp only [pref, suf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hk_blk : k < (block F1[i]).length := by simpa [block] using hk
  set J := pref.length + k; have hJ : J < F.length := by rw [hF_split, lLA, lLA]; omega
  have hFJ : F[J] = F1[i] ∪ F₂[k] := by
    have h1 : F[J] = (pref ++ (block F1[i] ++ suf))[pref.length + k]'(by
        rw [← List.append_assoc, <- hF_split]; exact hJ) := by
      simp only [hF_split, List.append_assoc, J]
    rw [h1, lGAR (Nat.le_add_right _ _)]; have hsub : pref.length + k - pref.length = k := Nat.add_sub_cancel_left _ _; simp only [hsub]; rw [lGAL hk_blk]; simp only [block, lGM]
  have hFtake : F.take J = pref ++ (block F1[i]).take k := by
    rw [hF_split, List.append_assoc, lTA, List.take_of_length_le (Nat.le_add_right _ _)]; have hsub : pref.length + k - pref.length = k := Nat.add_sub_cancel_left _ _; rw [hsub, lTAL hk_blk.le]
  refine ⟨J, hJ, by omega, ?_⟩
  rw [hFJ, hFtake]; apply sAsy (fFS _ _); intro x hx; rcases mU.mp hx with hx1 | hx2
  . have hsub := hrestr_left i hi k hk ((block F1[i]).take k); rw [hspan1] at hsub; exact hsub hx1
  . have hsub := hrestr_right i hi k hk pref; rw [hspan2] at hsub; exact hsub hx2
lemma appB {P : Type*} [DecidableEq P] {r : ℕ} (hr : 1 ≤ r)
    {F_prev L : List (FS P)} (hprev : PSh r F_prev)
    (U : P) (hU_prev : ∀ τ ∈ F_prev, U ∉ τ)
    (hL : PSh (r - 1) L) (hU_L : ∀ σ ∈ L, U ∉ σ)
    (hL_cov : ∀ σ ∈ L, ∃ τ ∈ F_prev, σ ⊆ τ) :
    let F := F_prev ++ L.map (fun σ => insert U σ)
    PSh r F ∧
    (HasSp F_prev -> HasSp F) ∧
    (HasSp L -> HasSp F) := by
  intro F; let blk := L.map (fun σ => insert U σ)
  have hblk_nodup : blk.Nodup := by
    refine lNMo ?_ hL.nodup; intro σ₁ h₁ σ₂ h₂ h12; have he := cAg (fun s => s.erase U) h12
    simpa only [Finset.erase_insert (hU_L σ₁ h₁), Finset.erase_insert (hU_L σ₂ h₂)] using he
  have hF_ne : F ≠ [] := List.append_ne_nil_of_left_ne_nil hprev.nonempty _; have hFNd : F.Nodup := by
    refine List.nodup_append.mpr ⟨hprev.nodup, hblk_nodup, fun τ hτ X hX hEq => ?_⟩
    obtain ⟨σ, _, rfl⟩ := lMM.mp hX; exact hU_prev τ hτ (hEq ▸ mInS U σ)
  have hFCd : ∀ σ ∈ F, σ.card = r + 1 := by
    intro σ hσ; rcases lMA.mp hσ with h1 | h2
    . exact hprev.card_eq σ h1
    . obtain ⟨σ₀, hσ₀, rfl⟩ := lMM.mp h2; rw [cIn (hU_L σ₀ hσ₀), hL.card_eq σ₀ hσ₀]; omega
  have hU_restr : ∀ (σ₀ : FS P) (hσ₀ : σ₀ ∈ L) (tail : List (FS P)), U ∈ rSet (F_prev ++ tail) (insert U σ₀) := by
    intro σ₀ hσ₀ tail; simp only [rSet, mF]; obtain ⟨τ, hτ, hsub⟩ := hL_cov σ₀ hσ₀; refine ⟨mInS U σ₀, τ, lMAL tail hτ, ?_⟩; rw [Finset.erase_insert (hU_L σ₀ hσ₀)]; exact hsub
  have hrLf : ∀ (k : ℕ) (hk : k < L.length), rSet (L.take k) L[k] ⊆ rSet (F_prev ++ blk.take k) (insert U L[k]) := by
    intro k hk v hv; simp only [rSet, mF] at hv ⊢; obtain ⟨hvσ, τ₀, hτ₀, hsub⟩ := hv; refine ⟨mInO hvσ, insert U τ₀, lMAR F_prev ?_, ?_⟩
    . rw [show blk.take k = (L.take k).map (fun σ => insert U σ) by simp [blk, List.map_take]]
      exact lMMO hτ₀
    . intro x hx; rw [mE] at hx; rcases mIn.mp hx.2 with hxU | hx0
      . rw [hxU]; exact mInS U τ₀
      . exact mInO (hsub (mE.mpr ⟨hx.1, hx0⟩))
  have hF_shell : ∀ (J : ℕ) (hJ : J < F.length), 0 < J →
      (rSet (F.take J) F[J]).Nonempty ∧
      ∀ τ ∈ F.take J, ∃ v ∈ rSet (F.take J) F[J], v ∉ τ := by
    intro J hJ hJpos; by_cases hlt : J < F_prev.length
    . have hget : F[J] = F_prev[J] := lGAL hlt; have htake : F.take J = F_prev.take J := lTAL hlt.le; rw [hget, htake]; exact hprev.shell J hlt hJpos
    . have hle : F_prev.length ≤ J := Nat.le_of_not_lt hlt; set k := J - F_prev.length; have hk : k < L.length := by simp only [F, lLA, lLM] at hJ; omega
      have hget : F[J] = insert U L[k] := by
        rw [lGAR hle]; simp only [k, lGM]
      have htake : F.take J = F_prev ++ blk.take k := by
        rw [lTA, List.take_of_length_le hle]
      rw [hget, htake]; have hU_in := hU_restr L[k] (lGEM hk) (blk.take k); refine ⟨⟨U, hU_in⟩, fun τ hτ => ?_⟩
      rcases lMA.mp hτ with hτ1 | hτ2
      . exact ⟨U, hU_in, hU_prev τ hτ1⟩
      . rw [show blk.take k = (L.take k).map (fun σ => insert U σ) by simp [blk, List.map_take]] at hτ2
        obtain ⟨τ₀, hτ₀, rfl⟩ := lMM.mp hτ2; have hkpos : 0 < k := by
          by_contra h0; have hk0 : k = 0 := by omega
          simp [hk0] at hτ₀
        obtain ⟨v, hv, hvnot⟩ := (hL.shell k hk hkpos).2 τ₀ hτ₀; have hvσ : v ∈ L[k] := (mF.mp hv).1; have hv_ne : v ≠ U := fun h => hU_L L[k] (lGEM hk) (h ▸ hvσ)
        refine ⟨v, hrLf k hk hv, ?_⟩; simp [Finset.mem_insert, hv_ne, hvnot]
  refine ⟨⟨hF_ne, hFNd, hFCd, hF_shell⟩, ?_, ?_⟩
  . rintro ⟨j, hj, hjpos, hspan⟩; refine ⟨j, by simp only [F, lLA]; omega, hjpos, ?_⟩
    rw [lGAL hj, lTAL hj.le]; exact hspan
  . rintro ⟨k, hk, hkpos, hspan⟩; set J := F_prev.length + k; have hJ : J < F.length := by simp only [F, lLA, lLM]; omega
    have hget : F[J] = insert U L[k] := by
      rw [lGAR (Nat.le_add_right _ _)]; have hsub : F_prev.length + k - F_prev.length = k := Nat.add_sub_cancel_left _ _; simp only [hsub, lGM]
    have htake : F.take J = F_prev ++ blk.take k := by
      rw [lTA, List.take_of_length_le (Nat.le_add_right _ _)]; have hsub : F_prev.length + k - F_prev.length = k := Nat.add_sub_cancel_left _ _; rw [hsub]
    refine ⟨J, hJ, by omega, ?_⟩
    rw [hget, htake]; apply sAsy (fFS _ _); intro x hx; rcases mIn.mp hx with rfl | hx0
    . exact hU_restr L[k] (lGEM hk) (blk.take k)
    . have hsub := hrLf k hk; rw [hspan] at hsub; exact hsub hx0
lemma appBs {P : Type*} [DecidableEq P] {r : ℕ} (hr : 1 ≤ r)
    {F_prev : List (FS P)} (hprev : PSh r F_prev)
    (Us : List P) (hUs_nodup : Us.Nodup)
    (L : P -> List (FS P))
    (hU_prev : ∀ U ∈ Us, ∀ τ ∈ F_prev, U ∉ τ)
    (hL : ∀ U ∈ Us, PSh (r - 1) (L U))
    (hU_L : ∀ U ∈ Us, ∀ U' ∈ Us, ∀ σ ∈ L U', U ∉ σ)
    (hL_cov : ∀ U ∈ Us, ∀ σ ∈ L U, ∃ τ ∈ F_prev, σ ⊆ τ) :
    let F := F_prev ++ Us.flatMap (fun U => (L U).map (fun σ => insert U σ))
    PSh r F ∧
    (∀ σ, σ ∈ F ↔ σ ∈ F_prev \/ ∃ U ∈ Us, ∃ σ₀ ∈ L U, σ = insert U σ₀) ∧
    (HasSp F_prev -> HasSp F) ∧
    (∀ U ∈ Us, HasSp (L U) -> HasSp F) := by
  induction Us generalizing F_prev with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil, List.not_mem_nil, false_and, exists_false, or_false]; exact ⟨hprev, fun _ => trivial, id, fun _ h => False.elim h⟩
  | cons U Us' ih =>
    rw [List.nodup_cons] at hUs_nodup; obtain ⟨hU_not_Us', hUs'_nodup⟩ := hUs_nodup; have hstep := appB hr hprev U
      (hU_prev U lMCS)
      (hL U lMCS)
      (hU_L U lMCS U lMCS)
      (hL_cov U lMCS)
    set F1 := F_prev ++ (L U).map (fun σ => insert U σ)
    have hU'_F1 : ∀ U' ∈ Us', ∀ τ ∈ F1, U' ∉ τ := by
      intro U' hU' τ hτ; rcases lMA.mp hτ with h1 | h2
      . exact hU_prev U' (lMCO U hU') τ h1
      . obtain ⟨σ, hσ, rfl⟩ := lMM.mp h2; have hne : U' ≠ U := fun h => hU_not_Us' (h ▸ hU')
        simp [Finset.mem_insert, hne, hU_L U' (lMCO U hU') U lMCS σ hσ]
    have hrec := ih hstep.1 hUs'_nodup hU'_F1
      (fun U' hU' => hL U' (lMCO U hU'))
      (fun U1 h₁ U2 h₂ => hU_L U1 (lMCO U h₁) U2 (lMCO U h₂))
      (fun U' hU' σ hσ => by
        obtain ⟨τ, hτ, hsub⟩ := hL_cov U' (lMCO U hU') σ hσ; exact ⟨τ, lMAL _ hτ, hsub⟩)
    have heqF : F_prev ++ (U :: Us').flatMap (fun U => (L U).map (fun σ => insert U σ)) = F1 ++ Us'.flatMap (fun U => (L U).map (fun σ => insert U σ)) := by
      simp [F1, List.flatMap_cons, List.append_assoc]
    dsimp only; rw [heqF]; refine ⟨hrec.1, ?_, fun hs => hrec.2.2.1 (hstep.2.1 hs), fun U' hU' hs => ?_⟩
    . intro σ; rw [hrec.2.1]; simp only [F1, lMA, lMM, List.mem_cons]; constructor
      . rintro ((h | ⟨σ₀, hσ₀, rfl⟩) | ⟨U', hU', σ₀, hσ₀, rfl⟩)
        . exact Or.inl h
        . exact Or.inr ⟨U, Or.inl rfl, σ₀, hσ₀, rfl⟩
        . exact Or.inr ⟨U', Or.inr hU', σ₀, hσ₀, rfl⟩
      . rintro (h | ⟨U', rfl | hU', σ₀, hσ₀, rfl⟩)
        . exact Or.inl (Or.inl h)
        . exact Or.inl (Or.inr ⟨σ₀, hσ₀, rfl⟩)
        . exact Or.inr ⟨U', hU', σ₀, hσ₀, rfl⟩
    . rcases List.mem_cons.mp hU' with rfl | hU''
      . exact hrec.2.2.1 (hstep.2.2 hs)
      . exact hrec.2.2.2 U' hU'' hs
def ChF {α : Type*} (σ : FS (FS α)) : Prop := ∀ A ∈ σ, ∀ B ∈ σ, A ⊆ B \/ B ⊆ A
lemma exists_min_of_chain {α : Type*} [DecidableEq α] {σ : FS (FS α)}
    (hch : ChF σ) (hne : σ.Nonempty) :
    ∃ U ∈ σ, ∀ V ∈ σ, U ⊆ V := by
  induction σ using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert A s hA ih =>
    by_cases hs : s.Nonempty
    . obtain ⟨U, hUs, hUmin⟩ := ih (fun X hX Y hY => hch X (mInO hX) Y (mInO hY)) hs
      rcases hch A (mInS A s) U (mInO hUs) with hAU | hUA
      . refine ⟨A, mInS A s, fun V hV => ?_⟩
        rcases mIn.mp hV with rfl | hVs
        . exact sRfl
        . exact hAU.trans (hUmin V hVs)
      . refine ⟨U, mInO hUs, fun V hV => ?_⟩
        rcases mIn.mp hV with rfl | hVs
        . exact hUA
        . exact hUmin V hVs
    . rw [fNNE] at hs; subst hs; exact ⟨A, mSS A, fun V hV => by rw [mS.mp hV]⟩
lemma exists_max_of_chain {α : Type*} [DecidableEq α] {σ : FS (FS α)}
    (hch : ChF σ) (hne : σ.Nonempty) :
    ∃ U ∈ σ, ∀ V ∈ σ, V ⊆ U := by
  induction σ using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert A s hA ih =>
    by_cases hs : s.Nonempty
    . obtain ⟨U, hUs, hUmax⟩ := ih (fun X hX Y hY => hch X (mInO hX) Y (mInO hY)) hs
      rcases hch A (mInS A s) U (mInO hUs) with hAU | hUA
      . refine ⟨U, mInO hUs, fun V hV => ?_⟩
        rcases mIn.mp hV with rfl | hVs
        . exact hAU
        . exact hUmax V hVs
      . refine ⟨A, mInS A s, fun V hV => ?_⟩
        rcases mIn.mp hV with rfl | hVs
        . exact sRfl
        . exact (hUmax V hVs).trans hUA
    . rw [fNNE] at hs; subst hs; exact ⟨A, mSS A, fun V hV => by rw [mS.mp hV]⟩
namespace QS
def aS (S : QS) : FS S.V := Finset.univ.filter (fun x : S.V => x ≠ 0 /\ S.Q x = 0)
def SingS (S : QS) (U : FS S.V) : Prop := (0 : S.V) ∈ U /\ (∃ x ∈ U, x ≠ 0) /\ (∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) /\ (∀ x ∈ U, S.Q x = 0)
def sL (S : QS) (p : S.V) : FS S.V := {0, p}
def MaxL (S : QS) (r : ℕ) (σ : FS (FS S.V)) : Prop := (∀ U ∈ σ, S.SingS U) /\ ChF σ /\ σ.card = r
lemma Bs0 {S : QS} {U : FS S.V} (hU : S.SingS U)
    {x y : S.V} (hx : x ∈ U) (hy : y ∈ U) : S.B x y = 0 := by
  unfold B; rw [hU.2.2.2 (x + y) (hU.2.2.1 x hx y hy), hU.2.2.2 x hx, hU.2.2.2 y hy]; decide
lemma sLsng {S : QS} {p : S.V} (hp : p ∈ S.aS) : S.SingS (S.sL p) := by
  simp only [aS, mF, mUv, true_and] at hp; refine ⟨by simp [sL], ⟨p, by simp [sL], hp.1⟩, ?_, ?_⟩
  . intro x hx y hy; simp only [sL, mIn, mS] at hx hy ⊢; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    . left; simp
    . right; simp
    . right; simp
    . left; exact S.char2 _
  . intro x hx; simp only [sL, mIn, mS] at hx; rcases hx with rfl | rfl
    . exact S.Q_zero
    . exact hp.2
lemma cSL {S : QS} {p : S.V} (hp0 : p ≠ 0) : (S.sL p).card = 2 := by
  simp [sL, hp0.symm]
lemma singLine_inj {S : QS} {p1 p2 : S.V} (h₁ : p1 ≠ 0) (_h2 : p2 ≠ 0)
    (heq : S.sL p1 = S.sL p2) : p1 = p2 := by
  have hmem : p1 ∈ S.sL p2 := heq ▸ by simp [sL]
  simp only [sL, mIn, mS] at hmem; rcases hmem with h0 | h12
  . exact absurd h0 h₁
  . exact h12
lemma sLsub {S : QS} {U : FS S.V} (hU : S.SingS U) {p : S.V} : S.sL p ⊆ U ↔ p ∈ U := by
  constructor
  . intro h; exact h (by simp [sL])
  . intro hp x hx; simp only [sL, mIn, mS] at hx; rcases hx with rfl | rfl
    . exact hU.1
    . exact hp
lemma eqSL {S : QS} {U : FS S.V} (hU : S.SingS U) {p : S.V}
    (hsub : U ⊆ S.sL p) : U = S.sL p := by
  apply sAsy hsub; obtain ⟨x, hxU, hx0⟩ := hU.2.1; have hx := hsub hxU; simp only [sL, mIn, mS] at hx; rcases hx with rfl | rfl
  . exact absurd rfl hx0
  . exact (sLsub hU).mpr hxU
def projPt (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (x : S.V) (hpx : S.B p x = 0) : (S.link p q hpQ hqQ hBpq).V :=
  ⟨x + S.sm2 (S.B q x) p, by rw [Bar, hpx, Bsr, B_self, mul_zero, add_zero], by rw [Bar, Bsr, S.Bsy q p, hBpq, mul_one]; exact z2as _⟩
lemma Q_projPt (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (x : S.V) (hpx : S.B p x = 0) :
    (S.link p q hpQ hqQ hBpq).Q (S.projPt p q hpQ hqQ hBpq x hpx) = S.Q x := by
  change S.Q (x + S.sm2 (S.B q x) p) = S.Q x; rw [Q_add, Q_smul2, hpQ, mul_zero, add_zero, Bsr, S.Bsy x p, hpx, mul_zero, add_zero]
lemma B_projPt (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (x y : S.V) (hpx : S.B p x = 0) (hpy : S.B p y = 0) :
    (S.link p q hpQ hqQ hBpq).B (S.projPt p q hpQ hqQ hBpq x hpx) (S.projPt p q hpQ hqQ hBpq y hpy) = S.B x y := by
  change S.B (x + S.sm2 (S.B q x) p) (y + S.sm2 (S.B q y) p) = S.B x y; simp only [B_add_left', Bar, Bsl, Bsr, B_self, S.Bsy x p, hpx, hpy, mul_zero, add_zero]
lemma projPt_eq_zero_iff (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (x : S.V) (hpx : S.B p x = 0) :
    S.projPt p q hpQ hqQ hBpq x hpx = 0 ↔ x = 0 \/ x = p := by
  constructor
  . intro h; have h1 : x + S.sm2 (S.B q x) p = 0 := cAg Subtype.val h; rcases z2c (S.B q x) with h0 | h1'
    . rw [h0, smul2_zero, add_zero] at h1; exact Or.inl h1
    . rw [h1', smul2_one] at h1; right; have h2 := cAg (· + p) h1; rw [acR, zero_add] at h2; exact h2
  . intro hx; rcases hx with rfl | hx
    . apply stE; change 0 + S.sm2 (S.B q 0) p = 0; simp [Bzr, sm2]
    . subst hx; apply stE; change x + S.sm2 (S.B q x) x = 0; rw [S.Bsy, hBpq, smul2_one, S.char2]
def linkVal (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (w : (S.link p q hpQ hqQ hBpq).V) : S.V := w.1
lemma linkVal_inj (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : fInj (S.linkVal p q hpQ hqQ hBpq) := fun _ _ h => stE h
lemma linkVal_zero (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1) : S.linkVal p q hpQ hqQ hBpq 0 = 0 := rfl
lemma linkVal_add (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (w1 w2 : (S.link p q hpQ hqQ hBpq).V) :
    S.linkVal p q hpQ hqQ hBpq (w1 + w2) = S.linkVal p q hpQ hqQ hBpq w1 + S.linkVal p q hpQ hqQ hBpq w2 := rfl
def liftSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (U : FS (S.link p q hpQ hqQ hBpq).V) : FS S.V :=
  U.image (S.linkVal p q hpQ hqQ hBpq) ∪ U.image (fun w => S.linkVal p q hpQ hqQ hBpq w + p)
def projSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0) (hBpq : S.B p q = 1)
    (U : FS S.V) : FS (S.link p q hpQ hqQ hBpq).V :=
  Finset.univ.filter (fun w => S.linkVal p q hpQ hqQ hBpq w ∈ U)
lemma liftSub_disjoint (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (U : FS (S.link p q hpQ hqQ hBpq).V) :
    Disjoint (U.image (S.linkVal p q hpQ hqQ hBpq)) (U.image (fun w => S.linkVal p q hpQ hqQ hBpq w + p)) := by
  rw [dL]; intro x hx1 hx2; obtain ⟨w1, _, rfl⟩ := mI.mp hx1; obtain ⟨w2, _, heq⟩ := mI.mp hx2; have hB := cAg (S.B q) heq; change S.B q (w2.1 + p) = S.B q w1.1 at hB; rw [Bar, w1.2.2, w2.2.2, zero_add, S.Bsy q p, hBpq] at hB; exact one_ne_zero hB
lemma card_liftSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (U : FS (S.link p q hpQ hqQ hBpq).V) :
    (S.liftSub p q hpQ hqQ hBpq U).card = 2 * U.card := by
  unfold liftSub; rw [cUD (liftSub_disjoint S p q hpQ hqQ hBpq U), cII _ (linkVal_inj S p q hpQ hqQ hBpq), cII _ (fun a b h => linkVal_inj S p q hpQ hqQ hBpq (add_right_cancel h))]
  omega
lemma mem_liftSub_val_iff (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (U : FS (S.link p q hpQ hqQ hBpq).V)
    (w : (S.link p q hpQ hqQ hBpq).V) :
    S.linkVal p q hpQ hqQ hBpq w ∈ S.liftSub p q hpQ hqQ hBpq U ↔ w ∈ U := by
  unfold liftSub; rw [mU, mI, mI]; constructor
  . rintro (⟨w', hw', heq⟩ | ⟨w', _, heq⟩)
    . exact (linkVal_inj S p q hpQ hqQ hBpq heq) ▸ hw'
    . exfalso; have hB := cAg (S.B q) heq; change S.B q (w'.1 + p) = S.B q w.1 at hB; rw [Bar, w.2.2, w'.2.2, zero_add, S.Bsy q p, hBpq] at hB; exact one_ne_zero hB
  . intro hw; exact Or.inl ⟨w, hw, rfl⟩
lemma lsSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) (U1 U2 : FS (S.link p q hpQ hqQ hBpq).V) :
    S.liftSub p q hpQ hqQ hBpq U1 ⊆ S.liftSub p q hpQ hqQ hBpq U2 ↔ U1 ⊆ U2 := by
  constructor
  . intro h w hw; exact (mem_liftSub_val_iff S p q hpQ hqQ hBpq U2 w).mp
      (h ((mem_liftSub_val_iff S p q hpQ hqQ hBpq U1 w).mpr hw))
  . intro h x hx; unfold liftSub at hx ⊢; rcases mU.mp hx with h1 | h2
    . obtain ⟨w, hw, rfl⟩ := mI.mp h1; exact mUL _ (mIM _ (h hw))
    . obtain ⟨w, hw, rfl⟩ := mI.mp h2; exact mUR _ (mIM _ (h hw))
lemma liftSub_inj (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) : fInj (S.liftSub p q hpQ hqQ hBpq) := fun U1 U2 h =>
  sAsy ((lsSub S p q hpQ hqQ hBpq U1 U2).mp h.subset)
    ((lsSub S p q hpQ hqQ hBpq U2 U1).mp h.symm.subset)
lemma isSingSub_liftSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {U : FS (S.link p q hpQ hqQ hBpq).V}
    (hU : (S.link p q hpQ hqQ hBpq).SingS U) :
    S.SingS (S.liftSub p q hpQ hqQ hBpq U) := by
  have hp0 : p ≠ 0 := by intro h; rw [h, Bzl] at hBpq; exact z01 hBpq
  refine ⟨?_, ⟨p, ?_, hp0⟩, ?_, ?_⟩
  . exact mUL _ (mI.mpr ⟨0, hU.1, rfl⟩)
  . exact mUR _ (mI.mpr ⟨0, hU.1, by simp [linkVal_zero]⟩)
  . intro x hx y hy; rcases mU.mp hx with h1 | h1 <;> rcases mU.mp hy with h2 | h2
    . obtain ⟨w1, hw₁, rfl⟩ := mI.mp h1; obtain ⟨w2, hw2, rfl⟩ := mI.mp h2; exact mUL _ (mI.mpr ⟨w1 + w2, hU.2.2.1 w1 hw₁ w2 hw2, rfl⟩)
    . obtain ⟨w1, hw₁, rfl⟩ := mI.mp h1; obtain ⟨w2, hw2, rfl⟩ := mI.mp h2; refine mUR _ (mI.mpr ⟨w1 + w2, hU.2.2.1 w1 hw₁ w2 hw2, ?_⟩); rw [linkVal_add]; abel
    . obtain ⟨w1, hw₁, rfl⟩ := mI.mp h1; obtain ⟨w2, hw2, rfl⟩ := mI.mp h2; refine mUR _ (mI.mpr ⟨w1 + w2, hU.2.2.1 w1 hw₁ w2 hw2, ?_⟩); rw [linkVal_add]; abel
    . obtain ⟨w1, hw₁, rfl⟩ := mI.mp h1; obtain ⟨w2, hw2, rfl⟩ := mI.mp h2; refine mUL _ (mI.mpr ⟨w1 + w2, hU.2.2.1 w1 hw₁ w2 hw2, ?_⟩)
      calc S.linkVal p q hpQ hqQ hBpq (w1 + w2)
          = S.linkVal p q hpQ hqQ hBpq w1 + S.linkVal p q hpQ hqQ hBpq w2 := rfl
        _ = S.linkVal p q hpQ hqQ hBpq w1 + S.linkVal p q hpQ hqQ hBpq w2 + (p + p) := by
            rw [S.char2, add_zero]
        _ = (S.linkVal p q hpQ hqQ hBpq w1 + p) + (S.linkVal p q hpQ hqQ hBpq w2 + p) := by abel
  . intro x hx; rcases mU.mp hx with h1 | h1
    . obtain ⟨w, hw, rfl⟩ := mI.mp h1; exact hU.2.2.2 w hw
    . obtain ⟨w, hw, rfl⟩ := mI.mp h1; have hQw : S.Q w.1 = 0 := hU.2.2.2 w hw; change S.Q (w.1 + p) = 0; rw [Q_add, hQw, hpQ, S.Bsy w.1 p, w.2.1]; decide
lemma p_mem_liftSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {U : FS (S.link p q hpQ hqQ hBpq).V}
    (h0 : (0 : (S.link p q hpQ hqQ hBpq).V) ∈ U) :
    p ∈ S.liftSub p q hpQ hqQ hBpq U :=
  mUR _ (mI.mpr ⟨0, h0, by simp [linkVal_zero]⟩)
lemma liftSub_ne_singLine (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {U : FS (S.link p q hpQ hqQ hBpq).V}
    (hU : (S.link p q hpQ hqQ hBpq).SingS U) (p' : S.V) :
    S.liftSub p q hpQ hqQ hBpq U ≠ S.sL p' := by
  intro h; have hcardU : 2 ≤ U.card := by
    obtain ⟨w, hwU, hw0⟩ := hU.2.1; have hsub : ({0, w} : FS _) ⊆ U := by
      intro z hz; simp only [mIn, mS] at hz; rcases hz with rfl | rfl; exact hU.1; exact hwU
    have h2 : ({0, w} : FS (S.link p q hpQ hqQ hBpq).V).card = 2 := by simp [hw0.symm]
    exact h2 ▸ cLC hsub
  have hc1 := card_liftSub S p q hpQ hqQ hBpq U; have hc2 : (S.sL p').card ≤ 2 := Finset.card_le_two; rw [h] at hc1; omega
lemma lsPs (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {U : FS S.V} (hU : S.SingS U) (hpU : p ∈ U) :
    S.liftSub p q hpQ hqQ hBpq (S.projSub p q hpQ hqQ hBpq U) = U := by
  ext x; constructor
  . intro hx; rcases mU.mp hx with h1 | h1
    . obtain ⟨w, hw, rfl⟩ := mI.mp h1; exact (mF.mp hw).2
    . obtain ⟨w, hw, rfl⟩ := mI.mp h1; exact hU.2.2.1 w.1 (mF.mp hw).2 p hpU
  . intro hx; have hpx : S.B p x = 0 := Bs0 hU hpU hx; set w := S.projPt p q hpQ hqQ hBpq x hpx; have hwU : w.1 ∈ U := by
      change x + S.sm2 (S.B q x) p ∈ U; rcases z2c (S.B q x) with h0 | h1
      . rw [h0, smul2_zero, add_zero]; exact hx
      . rw [h1, smul2_one]; exact hU.2.2.1 x hx p hpU
    have hw_proj : w ∈ S.projSub p q hpQ hqQ hBpq U := mF.mpr ⟨mUv _, hwU⟩; rcases z2c (S.B q x) with h0 | h1
    . refine mUL _ (mI.mpr ⟨w, hw_proj, ?_⟩); change x + S.sm2 (S.B q x) p = x; rw [h0, smul2_zero, add_zero]
    . refine mUR _ (mI.mpr ⟨w, hw_proj, ?_⟩); change x + S.sm2 (S.B q x) p + p = x; rw [h1, smul2_one, acR]
lemma isSingSub_projSub (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {U : FS S.V} (hU : S.SingS U) (hpU : p ∈ U)
    (hne : U ≠ S.sL p) :
    (S.link p q hpQ hqQ hBpq).SingS (S.projSub p q hpQ hqQ hBpq U) := by
  refine ⟨by simp [projSub, linkVal_zero, hU.1], ?_, ?_, ?_⟩
  . have hex : ∃ x ∈ U, x ≠ 0 /\ x ≠ p := by
      by_contra hall; push Not at hall
      apply hne; apply eqSL hU; intro x hx; by_cases hx0 : x = 0
      . simp [sL, hx0]
      . simp [sL, hall x hx hx0]
    obtain ⟨x, hxU, hx0, hxp⟩ := hex; have hpx : S.B p x = 0 := Bs0 hU hpU hxU; set w := S.projPt p q hpQ hqQ hBpq x hpx; have hwU : w.1 ∈ U := by
      change x + S.sm2 (S.B q x) p ∈ U; rcases z2c (S.B q x) with h0 | h1
      . rw [h0, smul2_zero, add_zero]; exact hxU
      . rw [h1, smul2_one]; exact hU.2.2.1 x hxU p hpU
    have hw0 : w ≠ 0 := by
      intro h0; rcases (projPt_eq_zero_iff S p q hpQ hqQ hBpq x hpx).mp h0 with rfl | rfl
      . exact hx0 rfl
      . exact hxp rfl
    exact ⟨w, mF.mpr ⟨mUv _, hwU⟩, hw0⟩
  . intro x hx y hy; simp only [projSub, mF, mUv, true_and] at hx hy ⊢; exact hU.2.2.1 x.1 hx y.1 hy
  . intro x hx; simp only [projSub, mF, mUv, true_and] at hx; exact hU.2.2.2 x.1 hx
lemma singSub_eq_singLine_of_witt_one {S : QS} {k : ℕ} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = 1)
    {U : FS S.V} (hU : S.SingS U) {p : S.V} (hpU : p ∈ U) (hp0 : p ≠ 0) :
    U = S.sL p := by
  by_contra hne
  have hpQ : S.Q p = 0 := hU.2.2.2 p hpU; obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp0 hpQ; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
  have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
  have hTW := S.hasType_link hT hk1 hm p q hpQ hqQ hBpq; have hrW : (if minus then k - 1 - 1 else k - 1) = 0 := by cases minus <;> simp at hr ⊢ <;> omega
  have hproj := isSingSub_projSub S p q hpQ hqQ hBpq hU hpU hne; obtain ⟨w, hwU, hw0⟩ := hproj.2.1; exact hw0 (sing_eq_zero_of_witt_zero hTW hrW (hproj.2.2.2 w hwU))
lemma exML : ∀ (r : ℕ) (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> (if minus then k - 1 else k) = r -> 1 ≤ r →
    ∀ (p : S.V), p ∈ S.aS →
    ∀ (C : FS (FS S.V)), (∀ U ∈ C, S.SingS U /\ p ∈ U) -> ChF C →
    ∃ σ : FS (FS S.V), S.MaxL r σ /\ S.sL p ∈ σ /\ C ⊆ σ := by
  intro r; induction r with
  | zero => intro _ _ _ _ _ h1; omega
  | succ r' ih =>
    intro S k minus hT hr _ p hp C hC hch; have hp_spec : p ≠ 0 /\ S.Q p = 0 := by simpa [aS] using hp
    by_cases hr'0 : r' = 0
    . subst hr'0; refine ⟨{S.sL p}, ⟨?_, ?_, by simp⟩, by simp, ?_⟩
      . intro U hU; rw [mS.mp hU]; exact sLsng hp
      . intro A hA B hB; rw [mS.mp hA, mS.mp hB]; left; rfl
      . intro U hU; rw [mS]; exact singSub_eq_singLine_of_witt_one hT hr (hC U hU).1 (hC U hU).2 hp_spec.1
    . have hr'pos : 1 ≤ r' := Nat.pos_of_ne_zero hr'0; obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp_spec.1 hp_spec.2; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
      have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
      set W := S.link p q hp_spec.2 hqQ hBpq; have hTW : W.HTyp (k - 1) minus := S.hasType_link hT hk1 hm p q hp_spec.2 hqQ hBpq; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
        cases minus <;> simp at hr ⊢ <;> omega
      let C' := C.erase (S.sL p); let C_W := C'.image (S.projSub p q hp_spec.2 hqQ hBpq); have hCW_sub : ∀ U ∈ C_W, W.SingS U := by
        intro U hU; obtain ⟨U0, hU₀, rfl⟩ := mI.mp hU; have hU0C := mEr hU₀; exact isSingSub_projSub S p q hp_spec.2 hqQ hBpq (hC U0 hU0C).1 (hC U0 hU0C).2
          (nEr hU₀)
      have hCW_ch : ChF C_W := by
        intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hch A0 (mEr hA₀) B0 (mEr hB₀) with h | h
        . left; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
        . right; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
      have hex_w : ∃ w ∈ W.aS, ∀ U ∈ C_W, w ∈ U := by
        by_cases hne : C_W.Nonempty
        . obtain ⟨Umin, hUmin, hmin⟩ := exists_min_of_chain hCW_ch hne; obtain ⟨w, hwU, hw0⟩ := (hCW_sub Umin hUmin).2.1; have hwSing : w ∈ W.aS := by
            simp only [aS, mF, mUv, true_and]; exact ⟨hw0, (hCW_sub Umin hUmin).2.2.2 w hwU⟩
          exact ⟨w, hwSing, fun U hU => hmin U hU hwU⟩
        . rw [fNNE] at hne; have hcard : 2 ≤ W.aS.card := cSg2 hTW (by omega)
          obtain ⟨w, hw⟩ := fCP.mp (by omega : 0 < W.aS.card)
          exact ⟨w, hw, fun U hU => by simp [hne] at hU⟩
      obtain ⟨w, hwSing, hwAll⟩ := hex_w; obtain ⟨τ_W, hτ_max, _, hCW_sub_τ⟩ := ih W (k - 1) minus hTW hrW hr'pos w hwSing C_W
        (fun U hU => ⟨hCW_sub U hU, hwAll U hU⟩) hCW_ch
      let σ := insert (S.sL p) (τ_W.image (S.liftSub p q hp_spec.2 hqQ hBpq)); have hnotmem : S.sL p ∉ τ_W.image (S.liftSub p q hp_spec.2 hqQ hBpq) := by
        intro hmem; obtain ⟨U, hU, heq⟩ := mI.mp hmem; exact liftSub_ne_singLine S p q hp_spec.2 hqQ hBpq (hτ_max.1 U hU) p heq
      refine ⟨σ, ⟨?_, ?_, ?_⟩, mInS _ _, ?_⟩
      . intro U hU; rcases mIn.mp hU with rfl | hUimg
        . exact sLsng hp
        . obtain ⟨U', hU', rfl⟩ := mI.mp hUimg; exact isSingSub_liftSub S p q hp_spec.2 hqQ hBpq (hτ_max.1 U' hU')
      . intro A hA B hB; rcases mIn.mp hA with rfl | hAimg <;>
        rcases mIn.mp hB with rfl | hBimg
        . left; exact sRfl
        . left; obtain ⟨B', hB', rfl⟩ := mI.mp hBimg; exact (sLsub (isSingSub_liftSub S p q hp_spec.2 hqQ hBpq (hτ_max.1 B' hB'))).mpr
            (p_mem_liftSub S p q hp_spec.2 hqQ hBpq (hτ_max.1 B' hB').1)
        . right; obtain ⟨A', hA', rfl⟩ := mI.mp hAimg; exact (sLsub (isSingSub_liftSub S p q hp_spec.2 hqQ hBpq (hτ_max.1 A' hA'))).mpr
            (p_mem_liftSub S p q hp_spec.2 hqQ hBpq (hτ_max.1 A' hA').1)
        . obtain ⟨A', hA', rfl⟩ := mI.mp hAimg; obtain ⟨B', hB', rfl⟩ := mI.mp hBimg; rcases hτ_max.2.1 A' hA' B' hB' with h | h
          . left; exact (lsSub S p q hp_spec.2 hqQ hBpq A' B').mpr h
          . right; exact (lsSub S p q hp_spec.2 hqQ hBpq B' A').mpr h
      . simp only [σ, cIn hnotmem, cII _ (liftSub_inj S p q hp_spec.2 hqQ hBpq), hτ_max.2.2]
      . intro U hU; by_cases hEq : U = S.sL p
        . subst hEq; exact mInS _ _
        . refine mInO (mI.mpr ⟨S.projSub p q hp_spec.2 hqQ hBpq U, ?_, lsPs S p q hp_spec.2 hqQ hBpq (hC U hU).1 (hC U hU).2⟩); exact hCW_sub_τ (mIM _ (mE.mpr ⟨hEq, hU⟩))
lemma linChain_card_le_and_min : ∀ (r : ℕ) (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> (if minus then k - 1 else k) = r →
    ∀ (C : FS (FS S.V)), (∀ U ∈ C, S.SingS U) -> ChF C →
    C.card ≤ r /\ (C.card = r -> 1 ≤ r -> ∃ p ∈ S.aS, S.sL p ∈ C /\ ∀ U ∈ C, p ∈ U) := by
  intro r; induction r with
  | zero =>
    intro S k minus hT hr C hC _; have hCemp : C = ∅ := by
      by_contra hne
      obtain ⟨U, hU⟩ := Finset.nonempty_iff_ne_empty.mpr hne; obtain ⟨x, hxU, hx0⟩ := (hC U hU).2.1; exact hx0 (sing_eq_zero_of_witt_zero hT hr ((hC U hU).2.2.2 x hxU))
    subst hCemp; exact ⟨by simp, fun _ h1 => by omega⟩
  | succ r' ih =>
    intro S k minus hT hr C hC hch; by_cases hne : C.Nonempty
    . obtain ⟨Umin, hUmin, hmin⟩ := exists_min_of_chain hch hne; obtain ⟨p, hpU, hp0⟩ := (hC Umin hUmin).2.1; have hpQ : S.Q p = 0 := (hC Umin hUmin).2.2.2 p hpU; have hpSing : p ∈ S.aS := by simp [aS, hp0, hpQ]
      obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp0 hpQ; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
      have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
      set W := S.link p q hpQ hqQ hBpq; have hTW : W.HTyp (k - 1) minus := S.hasType_link hT hk1 hm p q hpQ hqQ hBpq; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
        cases minus <;> simp at hr ⊢ <;> omega
      let C' := C.erase (S.sL p); let C_W := C'.image (S.projSub p q hpQ hqQ hBpq); have hCW_sub : ∀ U ∈ C_W, W.SingS U := by
        intro U hU; obtain ⟨U0, hU₀, rfl⟩ := mI.mp hU; have hU0C := mEr hU₀; exact isSingSub_projSub S p q hpQ hqQ hBpq (hC U0 hU0C) (hmin U0 hU0C hpU)
          (nEr hU₀)
      have hCW_ch : ChF C_W := by
        intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hch A0 (mEr hA₀) B0 (mEr hB₀) with h | h
        . left; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
        . right; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
      have hCW_card : C_W.card = C'.card := by
        refine cIO fun A hA B hB hAB => ?_
        have h1 := lsPs S p q hpQ hqQ hBpq (hC A (mEr hA))
          (hmin A (mEr hA) hpU)
        have h2 := lsPs S p q hpQ hqQ hBpq (hC B (mEr hB))
          (hmin B (mEr hB) hpU)
        rw [← h1, <- h2, hAB]
      have hleW := (ih W (k - 1) minus hTW hrW C_W hCW_sub hCW_ch).1; rw [hCW_card] at hleW; have hcard_le : C.card ≤ r' + 1 := by
        by_cases hmem : S.sL p ∈ C
        . have hce := cEr hmem; have hle' : (C.erase (S.sL p)).card ≤ r' := hleW; omega
        . have hle' : (C.erase (S.sL p)).card ≤ r' := hleW; rw [Finset.erase_eq_of_notMem hmem] at hle'; omega
      refine ⟨hcard_le, fun hcardEq _ => ?_⟩
      have hmem : S.sL p ∈ C := by
        by_contra hnot
        have hle' : (C.erase (S.sL p)).card ≤ r' := hleW; rw [Finset.erase_eq_of_notMem hnot] at hle'; omega
      exact ⟨p, hpSing, hmem, fun U hU => hmin U hU hpU⟩
    . rw [fNNE] at hne; subst hne; exact ⟨by simp, fun h => by simp at h⟩
lemma singLine_unique_in_chain {S : QS} {σ : FS (FS S.V)} (hch : ChF σ)
    {p1 p2 : S.V} (h₁ : p1 ∈ S.aS) (h₂ : p2 ∈ S.aS)
    (hm₁ : S.sL p1 ∈ σ) (hm2 : S.sL p2 ∈ σ) : p1 = p2 := by
  have hp1 : p1 ≠ 0 := (mF.mp h₁).2.1; have hp2 : p2 ≠ 0 := (mF.mp h₂).2.1; rcases hch _ hm₁ _ hm2 with h | h
  . exact singLine_inj hp1 hp2 (eqSL (sLsng h₁) h)
  . exact (singLine_inj hp2 hp1 (eqSL (sLsng h₂) h)).symm
lemma lpPO {S : QS} {I : FS S.V} (hI_sub : I ⊆ S.aS)
    {pstar : S.V} (hpstarI : pstar ∈ I) (hpstarS : pstar ∈ S.aS)
    (hpstar_mode : I = S.aS \/ ∀ w ∈ I, S.B pstar w = 0) :
    ∃ (pts : List S.V) (m_pref : ℕ), m_pref ≤ pts.length ∧
      pts.Nodup ∧
      (∀ x, x ∈ pts.take m_pref ↔ x ∈ I) ∧
      (∀ x, x ∈ pts ↔ x ∈ S.aS) ∧
      (∀ h0 : 0 < pts.length, pts[0] = pstar) ∧
      (∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), i < j -> S.B pstar pts[j] = 0 -> S.B pstar pts[i] = 0) ∧
      (I = S.aS -> m_pref = pts.length) := by
  let S_orth : FS S.V := S.aS.filter (fun x => S.B pstar x = 0)
  let S_nonorth : FS S.V := S.aS.filter (fun x => S.B pstar x = 1)
  let pts_pref : List S.V := if I = S.aS then
      pstar :: (S_orth.erase pstar).toList ++ S_nonorth.toList
    else
      pstar :: (I.erase pstar).toList
  let pts_suf : List S.V := if I = S.aS then
      []
    else
      (S_orth \ I).toList ++ S_nonorth.toList
  let pts : List S.V := pts_pref ++ pts_suf; have hI_orth_of_ne : I ≠ S.aS -> I ⊆ S_orth := by
    intro hne x hx; rcases hpstar_mode with hfull | horth
    . exact absurd hfull hne
    . simp only [S_orth, mF]; exact ⟨hI_sub hx, horth x hx⟩
  have hpNd : pts.Nodup := by
    by_cases hfull : I = S.aS
    . simp only [pts, pts_pref, pts_suf, hfull, ↓reduceIte, List.append_nil, List.cons_append]; rw [List.nodup_cons]; refine ⟨?_, ?_⟩
      . simp only [lMA, mTL, mE, ne_eq, not_true_eq_false, false_and, false_or, S_nonorth, mF, B_self, z01, and_false, not_false_eq_true]
      . refine List.nodup_append.mpr ⟨nTL _, nTL _, fun a ha b hb hab => ?_⟩
        subst hab; rw [mTL] at ha hb; have h0 := (mF.mp (mEr ha)).2; have h1 := (mF.mp hb).2; rw [h0] at h1; exact z01 h1
    . simp only [pts, pts_pref, pts_suf, hfull, ↓reduceIte, List.cons_append]; have hIo := hI_orth_of_ne hfull; rw [List.nodup_cons]; refine ⟨?_, ?_⟩
      . simp only [lMA, mTL, mE, mSd, hpstarI, ne_eq, not_true_eq_false, false_and, and_false, or_self, S_nonorth, mF, B_self, z01, not_false_eq_true]
      . refine List.nodup_append.mpr ⟨nTL _, ?_, fun a ha b hb hab => ?_⟩
        . refine List.nodup_append.mpr ⟨nTL _, nTL _, fun a ha b hb hab => ?_⟩
          subst hab; rw [mTL] at ha hb; have h0 := (mF.mp (mSd.mp ha).1).2; have h1 := (mF.mp hb).2; rw [h0] at h1; exact z01 h1
        . subst hab; rw [mTL] at ha; have haI := mEr ha; rcases lMA.mp hb with hb1 | hb2
          . rw [mTL] at hb1; exact (mSd.mp hb1).2 haI
          . rw [mTL] at hb2; have h0 := (mF.mp (hIo haI)).2; have h1 := (mF.mp hb2).2; rw [h0] at h1; exact z01 h1
  have hpts_pref_mem : ∀ x, x ∈ pts_pref ↔ x ∈ I := by
    intro x; by_cases hfull : I = S.aS
    . simp only [pts_pref, hfull, ↓reduceIte, List.cons_append, List.mem_cons, lMA, mTL, mE, S_orth, S_nonorth, mF]; constructor
      . rintro (rfl | ⟨_, h, _⟩ | ⟨h, _⟩); exact hpstarS; exact h; exact h
      . intro hx; by_cases hxp : x = pstar
        . exact Or.inl hxp
        . rcases z2c (S.B pstar x) with h0 | h1
          . exact Or.inr (Or.inl ⟨hxp, hx, h0⟩)
          . exact Or.inr (Or.inr ⟨hx, h1⟩)
    . simp only [pts_pref, hfull, ↓reduceIte, List.mem_cons, mTL, mE]; constructor
      . rintro (rfl | ⟨_, h⟩); exact hpstarI; exact h
      . intro hx; by_cases hxp : x = pstar; exact Or.inl hxp; exact Or.inr ⟨hxp, hx⟩
  have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ S.aS := by
    intro x; by_cases hfull : I = S.aS
    . simp only [pts, pts_suf, hfull, ↓reduceIte, List.append_nil]; rw [hpts_pref_mem, hfull]
    . simp only [pts, lMA, hpts_pref_mem, pts_suf, hfull, ↓reduceIte, mTL, mSd, S_orth, S_nonorth, mF]; constructor
      . rintro (h | ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩); exact hI_sub h; exact h; exact h
      . intro hx; by_cases hxI : x ∈ I
        . exact Or.inl hxI
        . rcases z2c (S.B pstar x) with h0 | h1
          . exact Or.inr (Or.inl ⟨⟨hx, h0⟩, hxI⟩)
          . exact Or.inr (Or.inr ⟨hx, h1⟩)
  have hpts0 : ∀ (h0 : 0 < pts.length), pts[0] = pstar := by
    intro h0; by_cases hfull : I = S.aS <;> simp [pts, pts_pref, hfull]
  have hpts_orth_before : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), i < j -> S.B pstar pts[j] = 0 -> S.B pstar pts[i] = 0 := by
    intro i j hi hj hij hBj; by_contra hBi_ne; have hBi : S.B pstar pts[i] = 1 := (z2n0 _).mp hBi_ne; let l_orth : List S.V := if I = S.aS then pstar :: (S_orth.erase pstar).toList
      else pstar :: (I.erase pstar).toList ++ (S_orth \ I).toList
    have hpts_split : pts = l_orth ++ S_nonorth.toList := by
      by_cases hfull : I = S.aS <;> simp [pts, pts_pref, pts_suf, l_orth, hfull, List.append_assoc]
    have hl_orth_B0 : ∀ x ∈ l_orth, S.B pstar x = 0 := by
      intro x hx; by_cases hfull : I = S.aS
      . simp only [l_orth, hfull, ↓reduceIte, List.mem_cons, mTL, mE, S_orth, mF] at hx; rcases hx with rfl | ⟨_, _, h0⟩
        . exact B_self S _
        . exact h0
      . have hIo := hI_orth_of_ne hfull; simp only [l_orth, hfull, ↓reduceIte, List.cons_append, List.mem_cons, lMA, mTL, mE, mSd, S_orth, mF] at hx; rcases hx with rfl | ⟨_, hI'⟩ | ⟨⟨_, h0⟩, _⟩
        . exact B_self S _
        . exact (mF.mp (hIo hI')).2
        . exact h0
    have hi_ge : l_orth.length ≤ i := by
      by_contra hlt
      have hlt' : i < l_orth.length := Nat.lt_of_not_ge hlt; have hmem : pts[i] ∈ l_orth := by
        have h1 : pts[i] = (l_orth ++ S_nonorth.toList)[i]'(by rw [← hpts_split]; exact hi) := by
          simp only [hpts_split]
        rw [h1, lGAL hlt']; exact lGEM hlt'
      have h0 := hl_orth_B0 pts[i] hmem; rw [h0] at hBi; exact z01 hBi
    have hj_ge : l_orth.length ≤ j := le_trans hi_ge hij.le; have hmem_j : pts[j] ∈ S_nonorth.toList := by
      have h1 : pts[j] = (l_orth ++ S_nonorth.toList)[j]'(by rw [← hpts_split]; exact hj) := by
        simp only [hpts_split]
      rw [h1, lGAR hj_ge]; exact lGEM (by rw [hpts_split, lLA] at hj; omega)
    rw [mTL] at hmem_j; have h1 := (mF.mp hmem_j).2; rw [hBj] at h1; exact z01 h1
  refine ⟨pts, pts_pref.length, by simp [pts], hpNd, ?_, hpts_mem, hpts0, hpts_orth_before, ?_⟩
  . intro x; simp [pts, hpts_pref_mem]
  . intro hfull; simp [pts, pts_suf, hfull]
lemma shLPB (S : QS) (k : ℕ) (minus : Bool)
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = 1)
    (I : FS S.V) (hI_sub : I ⊆ S.aS) :
    ∃ (F1 F₂ : List (FS (FS S.V))), PSh 0 (F1 ++ F₂) ∧
      (∀ σ, σ ∈ F1 ++ F₂ ↔ S.MaxL 1 σ) ∧
      (∀ σ, σ ∈ F1 ↔ S.MaxL 1 σ /\ ∃ p ∈ I, S.sL p ∈ σ) ∧
      (I = S.aS -> F₂ = [] /\ HasSp F1) := by
  let L₁ : List (FS (FS S.V)) := I.toList.map (fun p => {S.sL p})
  let L₂ : List (FS (FS S.V)) := (S.aS \ I).toList.map (fun p => {S.sL p})
  have hpNd : (I.toList ++ (S.aS \ I).toList).Nodup := by
    refine List.nodup_append.mpr ⟨nTL I, nTL _, fun a ha b hb hab => ?_⟩
    subst hab; rw [mTL] at ha hb; exact (mSd.mp hb).2 ha
  have hpts_mem : ∀ p, p ∈ I.toList ++ (S.aS \ I).toList ↔ p ∈ S.aS := by
    intro p; simp only [lMA, mTL, mSd]; constructor
    . rintro (h | ⟨h, _⟩); exact hI_sub h; exact h
    . intro h; by_cases hp : p ∈ I; exact Or.inl hp; exact Or.inr ⟨h, hp⟩
  have hL_eq : L₁ ++ L₂ = (I.toList ++ (S.aS \ I).toList).map (fun p => {S.sL p}) := by
    simp [L₁, L₂, List.map_append]
  have hcard_ge2 : 2 ≤ S.aS.card := cSg2 hT (by omega)
  have hLsh : PSh 0 (L₁ ++ L₂) := by
    rw [hL_eq]; refine ⟨?_, ?_, ?_, ?_⟩
    . simp only [ne_eq, List.map_eq_nil_iff]; intro hnil; obtain ⟨p, hp⟩ := fCP.mp (by omega : 0 < S.aS.card)
      have := (hpts_mem p).mpr hp; rw [hnil] at this; simp at this
    . refine lNMo (fun p1 h₁ p2 h₂ heq => ?_) hpNd
      have hp1 : p1 ≠ 0 := (mF.mp ((hpts_mem p1).mp h₁)).2.1; have hp2 : p2 ≠ 0 := (mF.mp ((hpts_mem p2).mp h₂)).2.1; exact singLine_inj hp1 hp2 (Finset.singleton_injective heq)
    . intro σ hσ; obtain ⟨p, _, rfl⟩ := lMM.mp hσ; simp
    . intro j hj hjpos; set xs := I.toList ++ (S.aS \ I).toList; have hjx : j < xs.length := by simpa using hj
      have hget : (xs.map (fun p => ({S.sL p} : FS (FS S.V))))[j] = {S.sL xs[j]} := lGM _
      rw [hget]; have h0in : {S.sL xs[0]} ∈ (xs.map (fun p => ({S.sL p} : FS (FS S.V)))).take j := by
        rw [← List.map_take]; refine lMMO ?_; have h0lt : 0 < (xs.take j).length := by simp [List.length_take]; omega
        simpa [lGT] using lGEM h0lt
      have hmem_r : S.sL xs[j] ∈ rSet ((xs.map (fun p => ({S.sL p} : FS (FS S.V)))).take j)
          {S.sL xs[j]} := by
        simp only [rSet, mF, mS, true_and]; exact ⟨{S.sL xs[0]}, h0in, by simp⟩
      refine ⟨⟨S.sL xs[j], hmem_r⟩, fun τ hτ => ?_⟩
      rw [← List.map_take] at hτ; obtain ⟨q, hq_take, rfl⟩ := lMM.mp hτ; obtain ⟨i, hi_take, rfl⟩ := lMGE.mp hq_take; have hi_lt : i < j := ltLL hi_take (lTLl _ _); have hi_x : i < xs.length := lt_trans hi_lt hjx; have hget_i : (xs.take j)[i] = xs[i] := lGT; rw [hget_i]; have hne_iq : xs[j] ≠ xs[i] := fun h => by
        have := (lNI hpNd).mp h; omega
      have hpj : xs[j] ≠ 0 := (mF.mp ((hpts_mem _).mp (lGEM hjx))).2.1; have hpi : xs[i] ≠ 0 := (mF.mp ((hpts_mem _).mp (lGEM hi_x))).2.1; refine ⟨S.sL xs[j], hmem_r, ?_⟩; simp only [mS]; exact fun h => hne_iq (singLine_inj hpj hpi h)
  refine ⟨L₁, L₂, hLsh, ?_, ?_, ?_⟩
  . intro σ; rw [hL_eq, lMM]; constructor
    . rintro ⟨p, hp, rfl⟩; have hpS := (hpts_mem p).mp hp; exact ⟨fun U hU => (mS.mp hU) ▸ sLsng hpS, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; left; rfl, by simp⟩
    . intro hmax; obtain ⟨p, hpS, hmem, _⟩ := (linChain_card_le_and_min 1 S k minus hT hr σ hmax.1 hmax.2.1).2
        hmax.2.2 (by omega)
      have hEq : σ = {S.sL p} := fEqS.mpr ⟨hmem, fun U hU => by
        have h1 := hmax.2.2; exact Finset.card_le_one.mp (le_of_eq h1) U hU (S.sL p) hmem⟩
      exact ⟨p, (hpts_mem p).mpr hpS, hEq.symm⟩
  . intro σ; simp only [L₁, lMM, mTL]; constructor
    . rintro ⟨p, hpI, rfl⟩; have hpS := hI_sub hpI; exact ⟨⟨fun U hU => (mS.mp hU) ▸ sLsng hpS, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; left; rfl, by simp⟩, p, hpI, by simp⟩
    . rintro ⟨hmax, p, hpI, hmem⟩; have hEq : σ = {S.sL p} := fEqS.mpr ⟨hmem, fun U hU =>
        Finset.card_le_one.mp (le_of_eq hmax.2.2) U hU (S.sL p) hmem⟩
      exact ⟨p, hpI, hEq.symm⟩
  . intro hIfull; have hL2nil : L₂ = [] := by simp [L₂, hIfull]
    refine ⟨hL2nil, ?_⟩; rw [hL2nil, List.append_nil] at hLsh; refine hSp0 hLsh ?_; simp only [L₁, lLM, lTL, hIfull]; exact hcard_ge2
lemma lpLG {S : QS} {pts : List S.V}
    (hpNd : pts.Nodup) (hpts_mem : ∀ x, x ∈ pts ↔ x ∈ S.aS)
    {pstar : S.V} (hpstarS : pstar ∈ S.aS)
    (hpts0 : ∀ h0 : 0 < pts.length, pts[0] = pstar)
    (hpts_orth_before : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), i < j -> S.B pstar pts[j] = 0 -> S.B pstar pts[i] = 0)
    (hN : 0 < pts.length)
    (hptS : ∀ t : Fin pts.length, pts[t.1] ≠ 0 /\ S.Q pts[t.1] = 0)
    (q_of : Fin pts.length -> S.V)
    (hq_spec : ∀ t : Fin pts.length, q_of t ≠ 0 /\ S.Q (q_of t) = 0 /\ S.B pts[t.1] (q_of t) = 1)
    (t : Fin pts.length) :
    let W := S.link pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
    let prev := (pts.take t.1).toFinset
    let It : FS W.V := if t.1 = 0 then W.aS
      else W.aS.filter (fun w => w.1 ∈ prev \/ w.1 + pts[t.1] ∈ prev)
    (t.1 ≠ 0 -> S.B pstar pts[t.1] = 1 -> It = W.aS) ∧
    (It = W.aS \/ ∃ wstar ∈ It, It ⊆ W.aS /\ ∀ w ∈ It, W.B wstar w = 0) := by
  intro W prev It; let S_orth : FS S.V := S.aS.filter (fun x => S.B pstar x = 0)
  have hB1_full : t.1 ≠ 0 -> S.B pstar pts[t.1] = 1 -> It = W.aS := by
    intro ht0 hB1; simp only [It, ht0, ↓reduceIte]; apply sAsy (fFS _ _); intro w hw; simp only [mF]; refine ⟨hw, ?_⟩; have hw_spec : w.1 ≠ 0 /\ S.Q w.1 = 0 := by
      simp only [aS, mF, mUv, true_and] at hw; exact ⟨fun h => hw.1 (stE h), hw.2⟩
    have horth_in_prev : ∀ x ∈ S_orth, x ∈ prev := by
      intro x hx; have hx_pts : x ∈ pts := (hpts_mem x).mpr (mF.mp hx).1; obtain ⟨i, hi, rfl⟩ := lMGE.mp hx_pts; have hit : i < t.1 := by
        by_contra hge
        have hle : t.1 ≤ i := Nat.le_of_not_lt hge; rcases eq_or_lt_of_le hle with heq | hlt
        . have h0 := (mF.mp hx).2; have hpteq : pts[i] = pts[t.1] := by congr 1; omega
          rw [hpteq, hB1] at h0; exact one_ne_zero h0
        . have h0 := hpts_orth_before t.1 i t.2 hi hlt (mF.mp hx).2; rw [hB1] at h0; exact one_ne_zero h0
      simp only [prev, lMTF]; rw [lMGE]; exact ⟨i, by simp [List.length_take]; exact hit, by simp [List.getElem_take]⟩
    rcases z2c (S.B pstar w.1) with h0 | h1
    . left; exact horth_in_prev w.1 (mF.mpr ⟨by simp [aS, hw_spec], h0⟩)
    . right; have hne : w.1 + pts[t.1] ≠ 0 := by
        intro h0; have hweq : w.1 = pts[t.1] := by
          have h2 := cAg (· + pts[t.1]) h0; rw [acR, zero_add] at h2; exact h2
        have hq0 := w.2.2; rw [hweq, S.Bsy, (hq_spec t).2.2] at hq0; exact one_ne_zero hq0
      have hQ0 : S.Q (w.1 + pts[t.1]) = 0 := by
        rw [Q_add, hw_spec.2, (hptS t).2, S.Bsy w.1, w.2.1]; decide
      have hB0' : S.B pstar (w.1 + pts[t.1]) = 0 := by
        rw [Bar, h1, hB1]; decide
      exact horth_in_prev _ (mF.mpr ⟨by simp [aS, hne, hQ0], hB0'⟩)
  refine ⟨hB1_full, ?_⟩; by_cases ht0 : t.1 = 0
  . left; simp [It, ht0]
  . have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht0; have hpstar_prev : pstar ∈ prev := by
      simp only [prev, lMTF]; have h0lt : 0 < (pts.take t.1).length := by simp [List.length_take]; omega
      have hmem := lGEM h0lt; have hget : (pts.take t.1)[0] = pstar := by rw [lGT]; exact hpts0 hN
      exact hget ▸ hmem
    rcases z2c (S.B pstar pts[t.1]) with hB0 | hB1
    . right; have hpt_ne_pstar : pts[t.1] ≠ pstar := by
        intro heq; have heq0 : pts[t.1] = pts[0] := by rw [heq, hpts0 hN]
        have := (lNI hpNd).mp heq0; omega
      have hBp : S.B pts[t.1] pstar = 0 := by rw [Bsy]; exact hB0
      let wstar : W.V := S.projPt pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1
        (hq_spec t).2.2 pstar hBp
      have hwstar_sing : wstar ∈ W.aS := by
        simp only [aS, mF, mUv, true_and]; refine ⟨?_, ?_⟩
        . intro h0; rcases (projPt_eq_zero_iff S pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2 pstar hBp).mp h0 with h | h
          . exact (mF.mp hpstarS).2.1 h
          . exact hpt_ne_pstar h.symm
        . rw [Q_projPt]; exact (mF.mp hpstarS).2.2
      have hwstar_mem : wstar ∈ It := by
        simp only [It, ht0, ↓reduceIte, mF]; refine ⟨hwstar_sing, ?_⟩; change pstar + S.sm2 (S.B (q_of t) pstar) pts[t.1] ∈ prev ∨
          pstar + S.sm2 (S.B (q_of t) pstar) pts[t.1] + pts[t.1] ∈ prev
        rcases z2c (S.B (q_of t) pstar) with h0 | h1
        . left; rw [h0, smul2_zero, add_zero]; exact hpstar_prev
        . right; rw [h1, smul2_one, acR]; exact hpstar_prev
      refine ⟨wstar, hwstar_mem, by simp [It, ht0, Finset.filter_subset], fun w hw => ?_⟩
      simp only [It, ht0, ↓reduceIte, mF] at hw; have hBw : S.B pstar w.1 = 0 := by
        have hprev_B0 : ∀ x ∈ prev, S.B pstar x = 0 := by
          intro x hx; simp only [prev, lMTF] at hx; obtain ⟨i, hi, rfl⟩ := lMGE.mp hx; have hilt : i < t.1 := ltLL hi (lTLl _ _); have hiN : i < pts.length := lt_trans hilt t.2; rw [lGT]; exact hpts_orth_before i t.1 hiN t.2 hilt hB0
        rcases hw.2 with h1 | h2
        . exact hprev_B0 w.1 h1
        . have hsum := hprev_B0 (w.1 + pts[t.1]) h2; rw [Bar, hB0, add_zero] at hsum; exact hsum
      change S.B (pstar + S.sm2 (S.B (q_of t) pstar) pts[t.1]) w.1 = 0; rw [B_add_left', Bsl, hBw, w.2.1, mul_zero, add_zero]
    . left; exact hB1_full ht0 hB1
lemma lpEI {S : QS} {k r' : ℕ} {minus : Bool}
    (hT : S.HTyp k minus) (hk1 : 1 ≤ k) (hm : minus = false \/ 2 ≤ k)
    (hrW : (if minus then k - 1 - 1 else k - 1) = r') (hr'pos : 1 ≤ r')
    {pt qt pi : S.V} (hptQ : S.Q pt = 0) (hqtQ : S.Q qt = 0) (hBpq : S.B pt qt = 1)
    (hpi0 : pi ≠ 0) (hpiQ : S.Q pi = 0) (hne_pi : pi ≠ pt)
    {prev : FS S.V} (hi_prev : pi ∈ prev)
    {σ τ : FS (FS S.V)} (hne : (τ ∩ σ).Nonempty)
    (hsSb : ∀ U ∈ σ, S.SingS U /\ pt ∈ U /\ U ≠ S.sL pt)
    (hsCh : ChF σ)
    (hτ_sub : ∀ U ∈ τ, S.SingS U /\ pi ∈ U /\ U ≠ S.sL pi) :
    let W := S.link pt qt hptQ hqtQ hBpq
    let It := W.aS.filter (fun w => w.1 ∈ prev \/ w.1 + pt ∈ prev)
    ∃ τ'_W : FS (FS W.V), W.MaxL r' τ'_W /\ (∃ w ∈ It, W.sL w ∈ τ'_W) ∧
      τ ∩ σ ⊆ τ'_W.image (S.liftSub pt qt hptQ hqtQ hBpq) := by
  intro W It; obtain ⟨U0, hU₀⟩ := hne; have hU₀τ := (mIt.mp hU₀).1; have hU₀σ := (mIt.mp hU₀).2; have hBpi : S.B pt pi = 0 := Bs0 (hsSb U0 hU₀σ).1 (hsSb U0 hU₀σ).2.1 (hτ_sub U0 hU₀τ).2.1; let w' : W.V := S.projPt pt qt hptQ hqtQ hBpq pi hBpi; have hw'_sing : w' ∈ W.aS := by
    simp only [aS, mF, mUv, true_and]; refine ⟨?_, by rw [Q_projPt]; exact hpiQ⟩
    intro h0; rcases (projPt_eq_zero_iff S pt qt hptQ hqtQ hBpq pi hBpi).mp h0 with h | h
    . exact hpi0 h
    . exact hne_pi h
  have hw'_I : w' ∈ It := by
    simp only [It, mF]; refine ⟨hw'_sing, ?_⟩; change pi + S.sm2 (S.B qt pi) pt ∈ prev \/ pi + S.sm2 (S.B qt pi) pt + pt ∈ prev; rcases z2c (S.B qt pi) with h0 | h1
    . left; rw [h0, smul2_zero, add_zero]; exact hi_prev
    . right; rw [h1, smul2_one, acR]; exact hi_prev
  let C_W := (τ ∩ σ).image (S.projSub pt qt hptQ hqtQ hBpq); have hCW_sub : ∀ V ∈ C_W, W.SingS V /\ w' ∈ V := by
    intro V hV; obtain ⟨U, hU, rfl⟩ := mI.mp hV; have hUτ := (mIt.mp hU).1; have hUσ := (mIt.mp hU).2; refine ⟨isSingSub_projSub S pt qt hptQ hqtQ hBpq (hsSb U hUσ).1 (hsSb U hUσ).2.1 (hsSb U hUσ).2.2, ?_⟩; refine mF.mpr ⟨mUv _, ?_⟩; change pi + S.sm2 (S.B qt pi) pt ∈ U; rcases z2c (S.B qt pi) with h0 | h1
    . rw [h0, smul2_zero, add_zero]; exact (hτ_sub U hUτ).2.1
    . rw [h1, smul2_one]; exact (hsSb U hUσ).1.2.2.1 _ (hτ_sub U hUτ).2.1 _ (hsSb U hUσ).2.1
  have hCW_ch : ChF C_W := by
    intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 (mIt.mp hA₀).2 B0 (mIt.mp hB₀).2 with h | h
    . left; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
    . right; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
  have hTW : W.HTyp (k - 1) minus := S.hasType_link hT hk1 hm pt qt hptQ hqtQ hBpq; obtain ⟨τ'_W, hτ'_max, hτ'_w', hCW_sub_τ'⟩ := exML r' W (k - 1) minus hTW hrW hr'pos w' hw'_sing C_W hCW_sub hCW_ch; refine ⟨τ'_W, hτ'_max, ⟨w', hw'_I, hτ'_w'⟩, fun U hU => ?_⟩
  have hUσ := (mIt.mp hU).2; have hproj_in : S.projSub pt qt hptQ hqtQ hBpq U ∈ τ'_W := hCW_sub_τ' (mIM _ hU); exact mI.mpr ⟨_, hproj_in, lsPs S pt qt hptQ hqtQ hBpq (hsSb U hUσ).1 (hsSb U hUσ).2.1⟩
theorem shLP : ∀ (r : ℕ) (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> (if minus then k - 1 else k) = r -> 1 ≤ r →
    ∀ (I : FS S.V),
    (I = S.aS \/ ∃ pstar ∈ I, I ⊆ S.aS /\ ∀ w ∈ I, S.B pstar w = 0) →
    ∃ (F1 F₂ : List (FS (FS S.V))), PSh (r - 1) (F1 ++ F₂) ∧
      (∀ σ, σ ∈ F1 ++ F₂ ↔ S.MaxL r σ) ∧
      (∀ σ, σ ∈ F1 ↔ S.MaxL r σ /\ ∃ p ∈ I, S.sL p ∈ σ) ∧
      (I = S.aS -> F₂ = [] /\ HasSp F1) := by
  intro r; induction r with
  | zero => intro _ _ _ _ _ h1; omega
  | succ r' ih =>
    intro S k minus hT hr _ I hI; have hI_sub : I ⊆ S.aS := by
      rcases hI with rfl | ⟨_, _, hsub, _⟩
      . exact sRfl
      . exact hsub
    by_cases hr'0 : r' = 0
    . subst hr'0; exact shLPB S k minus hT hr I hI_sub
    ·
      have hr'pos : 1 ≤ r' := Nat.pos_of_ne_zero hr'0; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
      have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
      have hex_pstar : ∃ pstar ∈ I, pstar ∈ S.aS ∧
          (I = S.aS \/ ∀ w ∈ I, S.B pstar w = 0) := by
        rcases hI with hfull | ⟨pstar, hpI, hsub, horth⟩
        . have hcard : 2 ≤ S.aS.card := cSg2 hT (by omega)
          obtain ⟨p, hp⟩ := fCP.mp (by omega : 0 < S.aS.card)
          exact ⟨p, hfull ▸ hp, hp, Or.inl hfull⟩
        . exact ⟨pstar, hpI, hsub hpI, Or.inr horth⟩
      obtain ⟨pstar, hpstarI, hpstarS, hpstar_mode⟩ := hex_pstar; obtain ⟨pts, m_pref, hm_le, hpNd, hpts_pref_mem, hpts_mem, hpts0, hpts_orth_before, hm_full⟩ := lpPO hI_sub hpstarI hpstarS hpstar_mode; let S_orth : FS S.V := S.aS.filter (fun x => S.B pstar x = 0)
      set N := pts.length; have hN : 0 < N := List.length_pos_of_mem ((hpts_mem pstar).mpr hpstarS); have hpt_sing : ∀ t : Fin N, pts[t.1] ∈ S.aS := fun t =>
        (hpts_mem pts[t.1]).mp (lGEM t.2)
      have hptS : ∀ t : Fin N, pts[t.1] ≠ 0 /\ S.Q pts[t.1] = 0 := fun t => by
        simpa [aS] using hpt_sing t
      have hpartner : ∀ t : Fin N, ∃ q : S.V, q ≠ 0 /\ S.Q q = 0 /\ S.B pts[t.1] q = 1 := fun t =>
        S.exPt (hptS t).1 (hptS t).2
      let q_of : Fin N -> S.V := fun t => Classical.choose (hpartner t)
      have hq_spec : ∀ t : Fin N, q_of t ≠ 0 /\ S.Q (q_of t) = 0 /\ S.B pts[t.1] (q_of t) = 1 := fun t => Classical.choose_spec (hpartner t)
      let W_of : Fin N -> QS := fun t =>
        S.link pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
      let lift_of : (t : Fin N) -> FS (W_of t).V -> FS S.V := fun t =>
        S.liftSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
      let prev_pts : Fin N -> FS S.V := fun t => (pts.take t.1).toFinset
      let I_link : (t : Fin N) -> FS (W_of t).V := fun t =>
        if t.1 = 0 then (W_of t).aS
        else (W_of t).aS.filter (fun w => w.1 ∈ prev_pts t \/ w.1 + pts[t.1] ∈ prev_pts t)
      have hI_link_full_of_B1 : ∀ t : Fin N, t.1 ≠ 0 -> S.B pstar pts[t.1] = 1 →
          I_link t = (W_of t).aS := fun t =>
        (lpLG hpNd hpts_mem hpstarS hpts0 hpts_orth_before hN hptS q_of hq_spec t).1
      have hI_link_good : ∀ t : Fin N, I_link t = (W_of t).aS ∨
          ∃ wstar ∈ I_link t, I_link t ⊆ (W_of t).aS /\ ∀ w ∈ I_link t, (W_of t).B wstar w = 0 := fun t =>
        (lpLG hpNd hpts_mem hpstarS hpts0 hpts_orth_before hN hptS q_of hq_spec t).2
      have hIH_ex : ∀ t : Fin N, ∃ (G1 G2 : List (FS (FS (W_of t).V))), PSh (r' - 1) (G1 ++ G2) ∧
            (∀ σ, σ ∈ G1 ++ G2 ↔ (W_of t).MaxL r' σ) ∧
            (∀ σ, σ ∈ G1 ↔ (W_of t).MaxL r' σ /\ ∃ w ∈ I_link t, (W_of t).sL w ∈ σ) ∧
            (I_link t = (W_of t).aS -> G2 = [] /\ HasSp G1) := fun t => by
        have hTW : (W_of t).HTyp (k - 1) minus := S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
          cases minus <;> simp at hr ⊢ <;> omega
        exact ih (W_of t) (k - 1) minus hTW hrW hr'pos (I_link t) (hI_link_good t)
      let G1_of : (t : Fin N) -> List (FS (FS (W_of t).V)) := fun t => Classical.choose (hIH_ex t)
      let G2_of : (t : Fin N) -> List (FS (FS (W_of t).V)) := fun t => Classical.choose (Classical.choose_spec (hIH_ex t))
      have hGS : ∀ t : Fin N, PSh (r' - 1) (G1_of t ++ G2_of t) ∧
          (∀ σ, σ ∈ G1_of t ++ G2_of t ↔ (W_of t).MaxL r' σ) ∧
          (∀ σ, σ ∈ G1_of t ↔ (W_of t).MaxL r' σ /\ ∃ w ∈ I_link t, (W_of t).sL w ∈ σ) ∧
          (I_link t = (W_of t).aS -> G2_of t = [] /\ HasSp (G1_of t)) :=
        fun t => Classical.choose_spec (Classical.choose_spec (hIH_ex t))
      let L1 : Fin N -> List (FS (FS S.V)) := fun t => (G1_of t).map (Finset.image (lift_of t))
      let L2 : Fin N -> List (FS (FS S.V)) := fun t => (G2_of t).map (Finset.image (lift_of t))
      let b : Fin N -> FS S.V := fun t => S.sL pts[t.1]
      have hb_inj : fInj b := fun t1 t2 h => by
        have hpeq := singLine_inj (hptS t1).1 (hptS t2).1 h; exact Fin.ext ((lNI hpNd).mp hpeq)
      have hL_map : ∀ t : Fin N, L1 t ++ L2 t = (G1_of t ++ G2_of t).map (Finset.image (lift_of t)) := fun t => by simp [L1, L2, List.map_append]
      have hLsh : ∀ t : Fin N, PSh (r' - 1) (L1 t ++ L2 t) := fun t => by
        rw [hL_map t]; exact (mapS (hGS t).1 (lift_of t) (fun _ _ _ _ x _ y _ h => liftSub_inj S _ _ _ _ _ h)).1
      have hdisj : ∀ (t i : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t -> b i ∉ σ := by
        intro t i σ hσ hmem; rw [hL_map t] at hσ; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; obtain ⟨U, hU, heq⟩ := mI.mp hmem; have hmax := ((hGS t).2.1 τ).mp hτ; exact liftSub_ne_singLine S _ _ _ _ _ (hmax.1 U hU) pts[i.1] heq
      have hLm : ∀ (t : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t ↔ (∀ U ∈ σ, S.SingS U /\ pts[t.1] ∈ U /\ U ≠ S.sL pts[t.1]) ∧
            ChF σ /\ σ.card = r' := by
        intro t σ; rw [hL_map t, lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := ((hGS t).2.1 τ).mp hτ; refine ⟨?_, ?_, ?_⟩
          . intro U hU; obtain ⟨U', hU', rfl⟩ := mI.mp hU; exact ⟨isSingSub_liftSub S _ _ _ _ _ (hmax.1 U' hU'), p_mem_liftSub S _ _ _ _ _ (hmax.1 U' hU').1, liftSub_ne_singLine S _ _ _ _ _ (hmax.1 U' hU') pts[t.1]⟩
          . intro A hA B hB; obtain ⟨A', hA', rfl⟩ := mI.mp hA; obtain ⟨B', hB', rfl⟩ := mI.mp hB; rcases hmax.2.1 A' hA' B' hB' with h | h
            . left; exact (lsSub S _ _ _ _ _ A' B').mpr h
            . right; exact (lsSub S _ _ _ _ _ B' A').mpr h
          . rw [cII _ (liftSub_inj S _ _ _ _ _), hmax.2.2]
        . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (S.projSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2); have htIm : τ.image (lift_of t) = σ := by
            ext U; simp only [τ, mI]; constructor
            . rintro ⟨V, ⟨U0, hU₀, rfl⟩, rfl⟩; change S.liftSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
                (S.projSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2 U0) ∈ σ
              rw [lsPs S _ _ _ _ _ (hsSb U0 hU₀).1 (hsSb U0 hU₀).2.1]; exact hU₀
            . intro hU; exact ⟨S.projSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2 U, ⟨U, hU, rfl⟩, lsPs S _ _ _ _ _ (hsSb U hU).1 (hsSb U hU).2.1⟩
          refine ⟨τ, ((hGS t).2.1 τ).mpr ⟨?_, ?_, ?_⟩, htIm⟩
          . intro V hV; obtain ⟨U, hU, rfl⟩ := mI.mp hV; exact isSingSub_projSub S _ _ _ _ _ (hsSb U hU).1 (hsSb U hU).2.1 (hsSb U hU).2.2
          . intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
            . right; intro w hw; simp only [projSub, mF, mUv, true_and] at hw ⊢; exact h hw
          . have hc := cAg Finset.card htIm; rw [cII _ (liftSub_inj S _ _ _ _ _), hsCd] at hc; exact hc
      have hI_link_ne : ∀ t : Fin N, 0 < t.1 -> (I_link t).Nonempty := fun t htpos => by
        rcases hI_link_good t with hfull | ⟨wstar, hw, _, _⟩
        . rw [hfull]; have hTW : (W_of t).HTyp (k - 1) minus := S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
            cases minus <;> simp at hr ⊢ <;> omega
          have hc : 2 ≤ (W_of t).aS.card := cSg2 hTW (by omega)
          exact fCP.mp (by omega : 0 < (W_of t).aS.card)
        . exact ⟨wstar, hw⟩
      have hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [] := fun t htpos => by
        obtain ⟨w, hw⟩ := hI_link_ne t htpos; have hw_sing : w ∈ (W_of t).aS := by
          simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte, mF] at hw; exact hw.1
        have hTW : (W_of t).HTyp (k - 1) minus := S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
          cases minus <;> simp at hr ⊢ <;> omega
        obtain ⟨τ, hτ_max, hτ_w, _⟩ := exML r' (W_of t) (k - 1) minus hTW hrW
          hr'pos w hw_sing ∅ (by simp) (by simp [ChF])
        have hτ_G1 : τ ∈ G1_of t := ((hGS t).2.2.1 τ).mpr ⟨hτ_max, w, hw, hτ_w⟩; exact lNNm (lMMO hτ_G1)
      have hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i := by
        intro t htpos σ hσ; obtain ⟨τ, hτ_G1, rfl⟩ := lMM.mp hσ; obtain ⟨hτ_max, w, hw_I, hw_in_τ⟩ := ((hGS t).2.2.1 τ).mp hτ_G1; simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte, mF] at hw_I; have hex_x : ∃ x ∈ prev_pts t, x ∈ lift_of t ((W_of t).sL w) := by
          rcases hw_I.2 with h1 | h2
          . exact ⟨w.1, h1, mUL _ (mIM _ (by simp [sL]))⟩
          . exact ⟨w.1 + pts[t.1], h2, mUR _ (mIM _ (by simp [sL]))⟩
        obtain ⟨x, hx_prev, hx_lift⟩ := hex_x; simp only [prev_pts, lMTF] at hx_prev; obtain ⟨idx, hidx, hx_eq⟩ := lMGE.mp hx_prev; have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); have hidx_N : idx < N := lt_trans hidx_lt t.2; let i : Fin N := ⟨idx, hidx_N⟩; have hxi : pts[i.1] = x := by rw [← hx_eq, lGT]
        refine ⟨i, hidx_lt, (hLm i _).mpr ?_⟩; have hσ_t := (hLm t _).mp (lMAL _ (lMMO hτ_G1)); refine ⟨fun U hU => ?_, hσ_t.2.1, hσ_t.2.2⟩
        obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hw_sub_U' : (W_of t).sL w ⊆ U' := by
          rcases hτ_max.2.1 _ hw_in_τ _ hU' with h | h
          . exact h
          . rw [eqSL (hτ_max.1 U' hU') h]
        refine ⟨isSingSub_liftSub S _ _ _ _ _ (hτ_max.1 U' hU'), ?_, liftSub_ne_singLine S _ _ _ _ _ (hτ_max.1 U' hU') pts[i.1]⟩; rw [hxi]; exact ((lsSub S _ _ _ _ _ _ _).mpr hw_sub_U') hx_lift
      have hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 →
          ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ' := by
        intro t htpos σ hσ i hit τ hτ; by_cases hne : (τ ∩ σ).Nonempty
        . have hσ_t := (hLm t σ).mp (lMAR _ hσ); have hτ_i := (hLm i τ).mp hτ; have hne_pi : pts[i.1] ≠ pts[t.1] := fun h => by
            have := (lNI hpNd).mp h; omega
          have hi_prev : pts[i.1] ∈ prev_pts t := by
            simp only [prev_pts, lMTF, lMGE]; exact ⟨i.1, by simp [List.length_take]; exact ⟨hit, i.2⟩, by simp [List.getElem_take]⟩
          have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
            cases minus <;> simp at hr ⊢ <;> omega
          obtain ⟨τ'_W, hτ'_max, ⟨w', hw'_I, hτ'_w'⟩, hsub⟩ := lpEI hT hk1 hm hrW hr'pos (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
              (hptS i).1 (hptS i).2 hne_pi hi_prev hne hσ_t.1 hσ_t.2.1 hτ_i.1
          have hw'_It : w' ∈ I_link t := by simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact hw'_I
          have hτ'_G1 : τ'_W ∈ G1_of t := ((hGS t).2.2.1 τ'_W).mpr ⟨hτ'_max, w', hw'_It, hτ'_w'⟩; exact ⟨τ'_W.image (lift_of t), lMMO hτ'_G1, hsub⟩
        . rw [fNNE] at hne; obtain ⟨σ', hσ'⟩ := lEMn (L1 t) (hL1n t htpos); exact ⟨σ', hσ', by rw [hne]; exact eSb _⟩
      have hcc := coneS hN b hb_inj L1 L2 hLsh (by omega : 1 ≤ r')
        hdisj hL1n hL1p hL2c
      let block : Fin N -> List (FS (FS S.V)) := fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)
      let F_all := (List.finRange N).flatMap block; let F1 := ((List.finRange N).take m_pref).flatMap block; let F₂ := ((List.finRange N).drop m_pref).flatMap block; have hF_split : F1 ++ F₂ = F_all := by
        simp only [F1, F₂, F_all, <- List.flatMap_append, List.take_append_drop]
      have hFall_mem : ∀ σ, σ ∈ F_all ↔ S.MaxL (r' + 1) σ := by
        intro σ; simp only [F_all, lMFM, lMFR, true_and, block, lMM]; constructor
        . rintro ⟨t, σ₀, hσ₀, rfl⟩; have hσ₀' := (hLm t σ₀).mp hσ₀; have hb_not : b t ∉ σ₀ := hdisj t t σ₀ hσ₀; refine ⟨?_, ?_, ?_⟩
          . intro U hU; rcases mIn.mp hU with rfl | hU0
            . exact sLsng (hpt_sing t)
            . exact (hσ₀'.1 U hU0).1
          . intro A hA B hB; rcases mIn.mp hA with rfl | hA0 <;>
            rcases mIn.mp hB with rfl | hB0
            . left; exact sRfl
            . left; exact (sLsub (hσ₀'.1 B hB0).1).mpr (hσ₀'.1 B hB0).2.1
            . right; exact (sLsub (hσ₀'.1 A hA0).1).mpr (hσ₀'.1 A hA0).2.1
            . exact hσ₀'.2.1 A hA0 B hB0
          . rw [cIn hb_not, hσ₀'.2.2]
        . intro hmax; obtain ⟨p, hpS, hp_in, hp_all⟩ := (linChain_card_le_and_min (r' + 1) S k minus hT hr σ hmax.1 hmax.2.1).2 hmax.2.2 (by omega)
          obtain ⟨idx, hidx, hget_p⟩ := lMGE.mp ((hpts_mem p).mpr hpS); let t : Fin N := ⟨idx, hidx⟩; have hbt : b t = S.sL p := by simp [b, t, hget_p]
          refine ⟨t, σ.erase (b t), (hLm t _).mpr ?_, iEr (hbt ▸ hp_in)⟩; refine ⟨fun U hU => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), ?_⟩
          . have hUσ := mEr hU; have hUne := nEr hU; exact ⟨hmax.1 U hUσ, hget_p.symm ▸ hp_all U hUσ, hUne⟩
          . rw [cEr (hbt ▸ hp_in), hmax.2.2]; omega
      refine ⟨F1, F₂, hF_split ▸ hcc.1, fun σ => hF_split ▸ hFall_mem σ, ?_, ?_⟩
      . intro σ; simp only [F1, lMFM, block, lMM]; constructor
        . rintro ⟨t, ht_take, σ₀, hσ₀, rfl⟩; have hmax := (hFall_mem _).mp (lMFM.mpr ⟨t, lMFR t, lMMO hσ₀⟩); have ht_lt : t.1 < m_pref := by
            obtain ⟨idx, hidx, hget⟩ := lMGE.mp ht_take; have hidx_lt : idx < m_pref := ltLL hidx (lTLl _ _); have hidx_N : idx < N := ltLL hidx_lt hm_le; have ht_eq : t = ⟨idx, hidx_N⟩ := by rw [← hget]; simp [List.getElem_take, List.getElem_finRange]
            rw [ht_eq]; exact hidx_lt
          have hptI : pts[t.1] ∈ I := by
            rw [← hpts_pref_mem]; rw [lMGE]; exact ⟨t.1, by simp [List.length_take]; exact ⟨ht_lt, t.2⟩, by simp [List.getElem_take]⟩
          exact ⟨hmax, pts[t.1], hptI, mInS _ _⟩
        . rintro ⟨hmax, p, hpI, hp_in⟩; have hp_pref : p ∈ pts.take m_pref := (hpts_pref_mem p).mpr hpI; obtain ⟨idx, hidx_pref, hget_p⟩ := lMGE.mp hp_pref; have hidx_lt : idx < m_pref := ltLL hidx_pref (lTLl _ _); have hidx_N : idx < N := ltLL hidx_lt hm_le; let t : Fin N := ⟨idx, hidx_N⟩; have hpt_eq : pts[t.1] = p := by
            have h1 : (pts.take m_pref)[idx] = pts[idx] := lGT; exact h1.symm.trans hget_p
          have hbt : b t = S.sL p := by simp [b, hpt_eq]
          have hσ₀ : σ.erase (b t) ∈ L1 t ++ L2 t := by
            refine (hLm t _).mpr ⟨fun U hU => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr (hbt ▸ hp_in), hmax.2.2]; omega⟩
            have hUσ := mEr hU; have hUne := nEr hU; have hpU : p ∈ U := by
              rcases hmax.2.1 _ hp_in _ hUσ with h | h
              . exact (sLsub (hmax.1 U hUσ)).mp h
              . exact absurd (eqSL (hmax.1 U hUσ) h) (hbt ▸ hUne)
            exact ⟨hmax.1 U hUσ, hpt_eq.symm ▸ hpU, hUne⟩
          refine ⟨t, ?_, σ.erase (b t), hσ₀, iEr (hbt ▸ hp_in)⟩; rw [lMGE]; exact ⟨idx, by simp [List.length_take]; exact ⟨hidx_lt, hidx_N⟩, by simp [List.getElem_take, List.getElem_finRange, t]⟩
      . intro hfull; have hF2nil : F₂ = [] := by
          have hlen : m_pref = N := hm_full hfull; have hdrop : (List.finRange N).drop m_pref = [] := List.drop_eq_nil_of_le (by simp [hlen])
          simp [F₂, hdrop]
        refine ⟨hF2nil, ?_⟩; obtain ⟨qstar, hq0, hqQ, hBq⟩ := S.exPt (mF.mp hpstarS).2.1
          (mF.mp hpstarS).2.2
        have hqS : qstar ∈ S.aS := by simp [aS, hq0, hqQ]
        obtain ⟨idx, hidx, hget_q⟩ := lMGE.mp ((hpts_mem qstar).mpr hqS); let t : Fin N := ⟨idx, hidx⟩; have htpos : 0 < t.1 := by
          by_contra h0
          have hi0 : idx = 0 := by change ¬ 0 < idx at h0; omega
          have heq : qstar = pstar := by
            rw [← hget_q]; have h1 : pts[idx] = pts[0] := by congr 1
            exact h1.trans (hpts0 hN)
          rw [heq, B_self] at hBq; exact z01 hBq
        have hIt_full : I_link t = (W_of t).aS := hI_link_full_of_B1 t (Nat.ne_of_gt htpos) (by simp only [t, hget_q]; exact hBq)
        obtain ⟨hG2nil, hG1span⟩ := (hGS t).2.2.2 hIt_full; have hL2nil : L2 t = [] := by simp [L2, hG2nil]
        have hL1span : HasSp (L1 t) := (mapS (by simpa [hG2nil] using (hGS t).1) (lift_of t) (fun _ _ _ _ x _ y _ h => liftSub_inj S _ _ _ _ _ h)).2 hG1span
        have hspan_all : HasSp F_all := hcc.2 t htpos hL2nil hL1span; rwa [← hF_split, hF2nil, List.append_nil] at hspan_all
end QS
abbrev F2 (d : ℕ) := Fin d -> ZMod 2
lemma z2_cases (a : ZMod 2) : a = 0 \/ a = 1 := by
  fin_cases a
  . left; rfl
  . right; rfl
lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_cases a with rfl | rfl <;> decide
lemma f2_add_self {d : ℕ} (x : F2 d) : x + x = 0 := by
  funext i; exact z2_add_self (x i)
lemma f2_add_cancel_right {d : ℕ} (x y : F2 d) : x + y + y = x := by
  rw [add_assoc, f2_add_self, add_zero]
lemma f2_add_cancel_left {d : ℕ} (x y : F2 d) : x + (x + y) = y := by
  rw [← add_assoc, f2_add_self, zero_add]
def dot2 {d : ℕ} (a x : F2 d) : ZMod 2 := ∑ i : Fin d, a i * x i
lemma dot2_zero_left {d : ℕ} (x : F2 d) : dot2 0 x = 0 := by
  simp [dot2]
lemma dot2_zero_right {d : ℕ} (a : F2 d) : dot2 a 0 = 0 := by
  simp [dot2]
lemma dot2_add_left {d : ℕ} (a₁ a2 x : F2 d) : dot2 (a₁ + a2) x = dot2 a₁ x + dot2 a2 x := by
  simp only [dot2, Pi.add_apply, add_mul, fSAD]
lemma dot2_add_right {d : ℕ} (a x₁ x₂ : F2 d) : dot2 a (x₁ + x₂) = dot2 a x₁ + dot2 a x₂ := by
  simp only [dot2, Pi.add_apply, mul_add, fSAD]
lemma dot2_single_right {d : ℕ} (a : F2 d) (i : Fin d) : dot2 a (Pi.single i 1) = a i := by
  simp only [dot2]; rw [Finset.sum_eq_single i]
  . simp
  . intro j _ hji; simp [Pi.single_eq_of_ne hji]
  . intro h; exact absurd (mUv i) h
lemma dot2_single_left {d : ℕ} (i : Fin d) (x : F2 d) : dot2 (Pi.single i 1) x = x i := by
  simp only [dot2]; rw [Finset.sum_eq_single i]
  . simp
  . intro j _ hji; simp [Pi.single_eq_of_ne hji]
  . intro h; exact absurd (mUv i) h
def hypF2 {d : ℕ} (a : F2 d) (b : ZMod 2) : FS (F2 d) := Finset.univ.filter (fun x => dot2 a x = b)
def IsAffF2 {d : ℕ} (B : FS (F2 d)) : Prop := B.Nonempty /\ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z ∈ B
lemma exists_coord_one {d : ℕ} {a : F2 d} (ha : a ≠ 0) : ∃ i : Fin d, a i = 1 := by
  by_contra h; push Not at h
  apply ha; funext i; rcases z2_cases (a i) with h0 | h1
  . exact h0
  . exact absurd h1 (h i)
def hypLift {m : ℕ} (a : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1)) (y : F2 m) : F2 (m + 1) := Fin.insertNth i0 (b + ∑ j : Fin m, a (i0.succAbove j) * y j) y
def hypProj {m : ℕ} (i0 : Fin (m + 1)) (x : F2 (m + 1)) : F2 m := fun j => x (i0.succAbove j)
def qDir {m : ℕ} (a : F2 (m + 1)) (i0 : Fin (m + 1)) (a' : F2 (m + 1)) : F2 m := fun j => a' (i0.succAbove j) + a' i0 * a (i0.succAbove j)
lemma hypProj_hypLift {m : ℕ} (a : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1)) (y : F2 m) : hypProj i0 (hypLift a b i0 y) = y := by
  funext j; simp [hypProj, hypLift]
lemma dot2_hypLift {m : ℕ} {a : F2 (m + 1)} (b : ZMod 2) {i0 : Fin (m + 1)} (hi₀ : a i0 = 1)
    (y : F2 m) : dot2 a (hypLift a b i0 y) = b := by
  unfold dot2; rw [Fin.sum_univ_succAbove _ i0]; simp only [hypLift, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hi₀, one_mul]; rw [add_assoc, z2_add_self, add_zero]
lemma hLhP {m : ℕ} {a : F2 (m + 1)} {b : ZMod 2} {i0 : Fin (m + 1)} (hi₀ : a i0 = 1)
    {x : F2 (m + 1)} (hx : dot2 a x = b) : hypLift a b i0 (hypProj i0 x) = x := by
  funext k; refine Fin.succAboveCases i0 ?_ ?_ k
  . simp only [hypLift, hypProj, Fin.insertNth_apply_same]; have hsum := hx; unfold dot2 at hsum; rw [Fin.sum_univ_succAbove _ i0, hi₀, one_mul] at hsum; have h2 := cAg (· + ∑ j : Fin m, a (i0.succAbove j) * x (i0.succAbove j)) hsum; rw [add_assoc, z2_add_self, add_zero] at h2; exact h2.symm
  . intro j; simp [hypLift, hypProj]
lemma hypLift_inj {m : ℕ} (a : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1)) : fInj (hypLift a b i0) := Function.LeftInverse.injective (hypProj_hypLift a b i0)
lemma hypLift_mem_hypF2 {m : ℕ} {a : F2 (m + 1)} (b : ZMod 2) {i0 : Fin (m + 1)} (hi₀ : a i0 = 1)
    (y : F2 m) : hypLift a b i0 y ∈ hypF2 a b := by
  simp only [hypF2, mF, mUv, true_and]; exact dot2_hypLift b hi₀ y
lemma hypLift_image_univ {m : ℕ} {a : F2 (m + 1)} (b : ZMod 2) {i0 : Fin (m + 1)} (hi₀ : a i0 = 1) : Finset.univ.image (hypLift a b i0) = hypF2 a b := by
  ext x; simp only [mI, mUv, true_and, hypF2, mF]; constructor
  . rintro ⟨y, rfl⟩; exact dot2_hypLift b hi₀ y
  . intro hx; exact ⟨hypProj i0 x, hLhP hi₀ hx⟩
lemma card_hypF2 {m : ℕ} {a : F2 (m + 1)} (ha : a ≠ 0) (b : ZMod 2) : (hypF2 a b).card = 2 ^ m := by
  obtain ⟨i0, hi₀⟩ := exists_coord_one ha; rw [← hypLift_image_univ b hi₀, cII _ (hypLift_inj a b i0), cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
lemma hypLift_aff {m : ℕ} (a : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1)) (y1 y2 y₃ : F2 m) : hypLift a b i0 (y1 + y2 + y₃) = hypLift a b i0 y1 + hypLift a b i0 y2 + hypLift a b i0 y₃ := by
  funext k; refine Fin.succAboveCases i0 ?_ ?_ k
  . simp only [hypLift, Fin.insertNth_apply_same, Pi.add_apply, mul_add, fSAD]; have hb : b + b + b = b := by rw [z2_add_self, zero_add]
    calc b + (∑ x : Fin m, a (i0.succAbove x) * y1 x + ∑ x : Fin m, a (i0.succAbove x) * y2 x + ∑ x : Fin m, a (i0.succAbove x) * y₃ x)
        = (b + b + b) + (∑ x : Fin m, a (i0.succAbove x) * y1 x + ∑ x : Fin m, a (i0.succAbove x) * y2 x + ∑ x : Fin m, a (i0.succAbove x) * y₃ x) := by
          rw [hb]
      _ = _ := by ring
  . intro j; simp [hypLift]
lemma hypProj_aff {m : ℕ} (i0 : Fin (m + 1)) (x₁ x₂ x₃ : F2 (m + 1)) : hypProj i0 (x₁ + x₂ + x₃) = hypProj i0 x₁ + hypProj i0 x₂ + hypProj i0 x₃ := by
  funext j; simp [hypProj]
lemma dot2_hypLift_other {m : ℕ} (a a' : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1)) (y : F2 m) : dot2 a' (hypLift a b i0 y) = a' i0 * b + dot2 (qDir a i0 a') y := by
  unfold dot2 qDir; rw [Fin.sum_univ_succAbove _ i0]; simp only [hypLift, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; rw [mul_add, fMSm]; have hsum : ∑ j : Fin m, (a' (i0.succAbove j) + a' i0 * a (i0.succAbove j)) * y j = ∑ j : Fin m, a' (i0.succAbove j) * y j + ∑ j : Fin m, a' i0 * (a (i0.succAbove j) * y j) := by
    rw [← fSAD]; refine fSCg rfl fun j _ => by ring
  rw [hsum]; ring
lemma hypLift_image_hypF2 {m : ℕ} {a : F2 (m + 1)} (b : ZMod 2) {i0 : Fin (m + 1)} (hi₀ : a i0 = 1)
    (a' : F2 (m + 1)) (b' : ZMod 2) :
    (hypF2 (qDir a i0 a') (b' + a' i0 * b)).image (hypLift a b i0) = hypF2 a b ∩ hypF2 a' b' := by
  ext x; simp only [mI, hypF2, mF, mUv, true_and, mIt]; constructor
  . rintro ⟨y, hy, rfl⟩; refine ⟨dot2_hypLift b hi₀ y, ?_⟩; rw [dot2_hypLift_other, hy, add_comm b', <- add_assoc, z2_add_self, zero_add]
  . rintro ⟨hx1, hx2⟩; refine ⟨hypProj i0 x, ?_, hLhP hi₀ hx1⟩; have h := dot2_hypLift_other a a' b i0 (hypProj i0 x); rw [hLhP hi₀ hx1, hx2] at h; have h2 := cAg (· + a' i0 * b) h; rw [add_comm (a' i0 * b), add_assoc, z2_add_self, add_zero] at h2; exact h2.symm
lemma quotDir_zero {m : ℕ} (a : F2 (m + 1)) (i0 : Fin (m + 1)) : qDir a i0 0 = 0 := by
  funext j; simp [qDir]
lemma quotDir_add {m : ℕ} (a : F2 (m + 1)) (i0 : Fin (m + 1)) (x y : F2 (m + 1)) : qDir a i0 (x + y) = qDir a i0 x + qDir a i0 y := by
  funext j; simp only [qDir, Pi.add_apply]; ring
lemma quotDir_sum {m : ℕ} {ι : Type*} (a : F2 (m + 1)) (i0 : Fin (m + 1))
    (s : FS ι) (f : ι -> F2 (m + 1)) :
    qDir a i0 (∑ k ∈ s, f k) = ∑ k ∈ s, qDir a i0 (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quotDir_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quotDir_add, ih]
lemma qDz {m : ℕ} {a : F2 (m + 1)} {i0 : Fin (m + 1)} (hi₀ : a i0 = 1)
    (a' : F2 (m + 1)) : qDir a i0 a' = 0 ↔ a' = 0 \/ a' = a := by
  constructor
  . intro h; rcases z2_cases (a' i0) with h0 | h1
    . left; funext k; refine Fin.succAboveCases i0 ?_ ?_ k
      . exact h0
      . intro j; have hj := congrFun h j; simp only [qDir, h0, zero_mul, add_zero, Pi.zero_apply] at hj; exact hj
    . right; funext k; refine Fin.succAboveCases i0 ?_ ?_ k
      . rw [h1, hi₀]
      . intro j; have hj := congrFun h j; simp only [qDir, h1, one_mul, Pi.zero_apply] at hj; have h2 := cAg (· + a (i0.succAbove j)) hj; rw [add_assoc, z2_add_self, add_zero, zero_add] at h2; exact h2
  . rintro (rfl | rfl)
    . exact quotDir_zero a i0
    . funext j; simp only [qDir, hi₀, one_mul, Pi.zero_apply]; exact z2_add_self _
lemma quotDir_surj {m : ℕ} (a : F2 (m + 1)) (i0 : Fin (m + 1)) (y : F2 m) : qDir a i0 (Fin.insertNth i0 0 y) = y := by
  funext j; simp [qDir]
lemma hypF2_eq_iff {d : ℕ} {a₁ a2 : F2 d} (ha₁ : a₁ ≠ 0) (ha₂ : a2 ≠ 0) (b1 b2 : ZMod 2) : hypF2 a₁ b1 = hypF2 a2 b2 ↔ a₁ = a2 /\ b1 = b2 := by
  constructor
  . intro h; cases d with
    | zero => exact absurd (funext fun i => Fin.elim0 i) ha₁
    | succ m =>
      obtain ⟨i0, hi₀⟩ := exists_coord_one ha₁; have hmem0 : ∀ y : F2 m, hypLift a₁ b1 i0 y ∈ hypF2 a2 b2 := fun y =>
        h ▸ hypLift_mem_hypF2 b1 hi₀ y
      have h0 := hmem0 0; simp only [hypF2, mF, mUv, true_and, dot2_hypLift_other, dot2_zero_right, add_zero] at h0; have hq0 : qDir a₁ i0 a2 = 0 := by
        funext j; have hj := hmem0 (Pi.single j 1); simp only [hypF2, mF, mUv, true_and, dot2_hypLift_other, dot2_single_right] at hj; rw [h0] at hj; have h2 := cAg (· + b2) hj; rw [add_comm b2, add_assoc, z2_add_self, add_zero] at h2; exact h2
      rcases (qDz hi₀ a2).mp hq0 with hzero | heq
      . exact absurd hzero ha₂
      . subst heq; refine ⟨rfl, ?_⟩; rw [hi₀, one_mul] at h0; exact h0
  . rintro ⟨rfl, rfl⟩; rfl
def Indep2 {d : ℕ} (S : FS (F2 d)) : Prop := ∀ T ⊆ S, T.Nonempty -> ∑ a ∈ T, a ≠ 0
def span2 {d : ℕ} (S : FS (F2 d)) : FS (F2 d) := S.powerset.image (fun T => ∑ a ∈ T, a)
lemma zNmI {d : ℕ} {S : FS (F2 d)} (hS : Indep2 S) : (0 : F2 d) ∉ S := by
  intro h0; exact hS {0} (sSub.mpr h0) (Finset.singleton_nonempty 0) (by simp)
lemma indep2_subset {d : ℕ} {S1 S2 : FS (F2 d)} (hsub : S1 ⊆ S2) (hS2 : Indep2 S2) : Indep2 S1 := fun T hT => hS2 T (hT.trans hsub)
lemma sum_symmDiff_f2 {d : ℕ} (T1 T2 : FS (F2 d)) : ∑ a ∈ symmDiff T1 T2, a = ∑ a ∈ T1, a + ∑ a ∈ T2, a := by
  have h1 : T1 = (T1 \ T2) ∪ (T1 ∩ T2) := (Finset.sdiff_union_inter T1 T2).symm; have h2 : T2 = (T2 \ T1) ∪ (T1 ∩ T2) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T2 T1).symm
  have hd1 : Disjoint (T1 \ T2) (T1 ∩ T2) := Finset.disjoint_sdiff_inter T1 T2; have hd2 : Disjoint (T2 \ T1) (T1 ∩ T2) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T2 T1
  have hsd : symmDiff T1 T2 = (T1 \ T2) ∪ (T2 \ T1) := rfl; have hdsd : Disjoint (T1 \ T2) (T2 \ T1) := dL.mpr fun x h1 h2 => (mSd.mp h1).2 (mSd.mp h2).1
  have hsum1 : ∑ a ∈ T1, a = ∑ a ∈ T1 \ T2, a + ∑ a ∈ T1 ∩ T2, a := by
    conv_lhs => rw [h1]
    exact Finset.sum_union hd1
  have hsum2 : ∑ a ∈ T2, a = ∑ a ∈ T2 \ T1, a + ∑ a ∈ T1 ∩ T2, a := by
    conv_lhs => rw [h2]
    exact Finset.sum_union hd2
  rw [hsd, Finset.sum_union hdsd, hsum1, hsum2]; have hcancel : ∑ a ∈ T1 ∩ T2, a + ∑ a ∈ T1 ∩ T2, a = 0 := f2_add_self _
  calc ∑ a ∈ T1 \ T2, a + ∑ a ∈ T2 \ T1, a
      = ∑ a ∈ T1 \ T2, a + ∑ a ∈ T2 \ T1, a + (∑ a ∈ T1 ∩ T2, a + ∑ a ∈ T1 ∩ T2, a) := by
        rw [hcancel, add_zero]
    _ = (∑ a ∈ T1 \ T2, a + ∑ a ∈ T1 ∩ T2, a) + (∑ a ∈ T2 \ T1, a + ∑ a ∈ T1 ∩ T2, a) := by abel
lemma card_span2_of_indep2 {d : ℕ} {S : FS (F2 d)} (hS : Indep2 S) : (span2 S).card = 2 ^ S.card := by
  unfold span2; rw [cIO, Finset.card_powerset]; intro T1 hT1 T2 hT2 heq; rw [Finset.mem_coe, mPw] at hT1 hT2; have hsum0 : ∑ a ∈ symmDiff T1 T2, a = 0 := by
    dsimp only at heq; rw [sum_symmDiff_f2, heq, f2_add_self]
  have hsub : symmDiff T1 T2 ⊆ S := Finset.union_subset (Finset.sdiff_subset.trans hT1)
    (Finset.sdiff_subset.trans hT2)
  by_contra hne
  have hsd_ne : (symmDiff T1 T2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact hne (symmDiff_eq_bot.mp hemp)
  exact hS _ hsub hsd_ne hsum0
lemma card_le_of_indep2 {d : ℕ} {S : FS (F2 d)} (hS : Indep2 S) : S.card ≤ d := by
  have h1 : (span2 S).card ≤ Fintype.card (F2 d) := Finset.card_le_univ _; rw [card_span2_of_indep2 hS, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1; exact p2le.mp h1
lemma indep2_insert {d : ℕ} {S : FS (F2 d)} {a : F2 d} (hS : Indep2 S) (ha : a ∉ span2 S) : Indep2 (insert a S) := by
  intro T hT hTne hsum; by_cases haT : a ∈ T
  . have hsub : T.erase a ⊆ S := by
      intro x hx; rcases mIn.mp (hT (mEr hx)) with rfl | hxS
      . exact absurd rfl (nEr hx)
      . exact hxS
    have hadd := Finset.add_sum_erase T (fun x => x) haT
    rw [hsum] at hadd; have ha_eq : a = ∑ x ∈ T.erase a, x := by
      have h2 := cAg (· + ∑ x ∈ T.erase a, x) hadd; rw [add_assoc, f2_add_self, add_zero, zero_add] at h2; exact h2
    exact ha (mI.mpr ⟨T.erase a, mPw.mpr hsub, ha_eq.symm⟩)
  . have hsub : T ⊆ S := by
      intro x hx; rcases mIn.mp (hT hx) with rfl | hxS
      . exact absurd hx haT
      . exact hxS
    exact hS T hsub hTne hsum
lemma mem_span2_self {d : ℕ} {S : FS (F2 d)} {a : F2 d} (ha : a ∈ S) : a ∈ span2 S := mI.mpr ⟨{a}, mPw.mpr (sSub.mpr ha), by simp⟩
lemma span2_add_mem {d : ℕ} {S : FS (F2 d)} {x y : F2 d}
    (hx : x ∈ span2 S) (hy : y ∈ span2 S) : x + y ∈ span2 S := by
  obtain ⟨T1, hT1, rfl⟩ := mI.mp hx; obtain ⟨T2, hT2, rfl⟩ := mI.mp hy; rw [mPw] at hT1 hT2; refine mI.mpr ⟨symmDiff T1 T2, mPw.mpr ?_, sum_symmDiff_f2 T1 T2⟩; exact Finset.union_subset (Finset.sdiff_subset.trans hT1) (Finset.sdiff_subset.trans hT2)
lemma span2_zero_mem {d : ℕ} (S : FS (F2 d)) : (0 : F2 d) ∈ span2 S := mI.mpr ⟨∅, mPw.mpr (eSb S), by simp⟩
lemma span2_sum_mem {d : ℕ} {ι : Type*} {S : FS (F2 d)} {T : FS ι} {f : ι -> F2 d}
    (hT : ∀ x ∈ T, f x ∈ span2 S) : ∑ x ∈ T, f x ∈ span2 S := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using span2_zero_mem S
  | insert x T hx ih =>
    rw [Finset.sum_insert hx]; exact span2_add_mem (hT x (mInS x T))
      (ih fun y hy => hT y (mInO hy))
lemma exists_extend_basis2 {d : ℕ} {S : FS (F2 d)} (hS : Indep2 S) : ∃ B : FS (F2 d), S ⊆ B /\ Indep2 B /\ B.card = d := by
  suffices ∀ k : ℕ, ∀ S : FS (F2 d), Indep2 S -> d - S.card = k →
      ∃ B : FS (F2 d), S ⊆ B /\ Indep2 B /\ B.card = d from this (d - S.card) S hS rfl
  intro k; induction k with
  | zero =>
    intro S hS hk; have hle := card_le_of_indep2 hS; exact ⟨S, sRfl, hS, by omega⟩
  | succ k ih =>
    intro S hS hk; have hlt : S.card < d := by omega
    have hcard_lt : (span2 S).card < (Finset.univ : FS (F2 d)).card := by
      rw [card_span2_of_indep2 hS, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card]; exact p2ltR hlt
    have hex : ∃ a : F2 d, a ∉ span2 S := by
      by_contra hall; push Not at hall
      have huniv : Finset.univ ⊆ span2 S := fun x _ => hall x
      exact absurd (cLC huniv) (not_le.mpr hcard_lt)
    obtain ⟨a, ha⟩ := hex; have haS : a ∉ S := fun h => ha (mem_span2_self h)
    have hS' : Indep2 (insert a S) := indep2_insert hS ha; have hcard' : d - (insert a S).card = k := by rw [cIn haS]; omega
    obtain ⟨B, hsub, hB, hBc⟩ := ih (insert a S) hS' hcard'; exact ⟨B, (sIn a S).trans hsub, hB, hBc⟩
lemma span2_eq_univ_of_basis2 {d : ℕ} {B : FS (F2 d)} (hB : Indep2 B) (hc : B.card = d) : span2 B = Finset.univ := by
  apply Finset.eq_univ_of_card; rw [card_span2_of_indep2 hB, hc, Fintype.card_fun, Fintype.card_fin, ZMod.card]
lemma indep2_quotDir {m : ℕ} {a0 : F2 (m + 1)} {i0 : Fin (m + 1)} (hi₀ : a0 i0 = 1)
    {S : FS (F2 (m + 1))} (ha0_not : a0 ∉ S) (hS : Indep2 (insert a0 S)) :
    Indep2 (S.image (qDir a0 i0)) /\ sIO (qDir a0 i0) S := by
  have hinj : sIO (qDir a0 i0) S := by
    intro x hx y hy hxy; have h0 : qDir a0 i0 (x + y) = 0 := by
      rw [quotDir_add, hxy, f2_add_self]
    rcases (qDz hi₀ (x + y)).mp h0 with h1 | h2
    . have h3 := cAg (· + y) h1; rw [f2_add_cancel_right, zero_add] at h3; exact h3
    . exfalso; by_cases hxy' : x = y
      . subst hxy'; rw [f2_add_self] at h2; exact zNmI hS (h2 ▸ mInS a0 S)
      . have hsum0 : ∑ z ∈ ({a0, x, y} : FS (F2 (m + 1))), z = 0 := by
          have hx_ne : a0 ≠ x := fun h => ha0_not (h ▸ hx)
          have hy_ne : a0 ≠ y := fun h => ha0_not (h ▸ hy)
          rw [Finset.sum_insert (by simp [hx_ne, hy_ne]), Finset.sum_insert (by simp [hxy']), Finset.sum_singleton, <- h2, f2_add_self]
        exact hS {a0, x, y} (by
          intro z hz; simp only [mIn, mS] at hz; rcases hz with rfl | rfl | rfl
          . exact mInS _ _
          . exact mInO hx
          . exact mInO hy) (by simp) hsum0
  refine ⟨?_, hinj⟩; intro T hT hTne hsum; let T0 : FS (F2 (m + 1)) := S.filter (fun x => qDir a0 i0 x ∈ T)
  have himg : T0.image (qDir a0 i0) = T := by
    ext y; simp only [mI, T0, mF]; constructor
    . rintro ⟨x, ⟨_, hxT⟩, rfl⟩; exact hxT
    . intro hyT; obtain ⟨x, hxS, rfl⟩ := mI.mp (hT hyT); exact ⟨x, ⟨hxS, hyT⟩, rfl⟩
  have hT0ne : T0.Nonempty := by
    obtain ⟨y, hy⟩ := hTne; obtain ⟨x, hxS, rfl⟩ := mI.mp (hT hy); exact ⟨x, mF.mpr ⟨hxS, hy⟩⟩
  have hsum_eq : ∑ y ∈ T, y = qDir a0 i0 (∑ x ∈ T0, x) := by
    rw [← himg, Finset.sum_image (fun x hx y hy h => hinj (mF.mp hx).1 (mF.mp hy).1 h), quotDir_sum]
  rw [hsum_eq] at hsum; rcases (qDz hi₀ _).mp hsum with h0 | ha
  . exact hS T0 ((fFS _ S).trans (sIn a0 S)) hT0ne h0
  . have ha_not : a0 ∉ T0 := fun h => ha0_not (mF.mp h).1
    have hsum0 : ∑ x ∈ insert a0 T0, x = 0 := by
      rw [Finset.sum_insert ha_not, ha, f2_add_self]
    exact hS (insert a0 T0) (Finset.insert_subset_insert a0 (fFS _ S))
      (Finset.insert_nonempty _ _) hsum0
lemma exists_basis2_of_span2_univ {d : ℕ} {R : FS (F2 d)} (hR : span2 R = Finset.univ) : ∃ B ⊆ R, Indep2 B /\ B.card = d := by
  suffices ∀ k : ℕ, ∀ S ⊆ R, Indep2 S -> d - S.card = k →
      ∃ B ⊆ R, Indep2 B /\ B.card = d from this d ∅ (eSb R) (by
        intro T hT hne; exact absurd (Finset.subset_empty.mp hT) hne.ne_empty) (by simp)
  intro k; induction k with
  | zero =>
    intro S hSR hS hk; have hle := card_le_of_indep2 hS; exact ⟨S, hSR, hS, by omega⟩
  | succ k ih =>
    intro S hSR hS hk; have hlt : S.card < d := by omega
    have hex : ∃ a ∈ R, a ∉ span2 S := by
      by_contra hall; push Not at hall
      have hsub : span2 R ⊆ span2 S := by
        intro x hx; obtain ⟨T, hT, rfl⟩ := mI.mp hx; exact span2_sum_mem fun y hy => hall y (mPw.mp hT hy)
      rw [hR] at hsub; have hcard := cLC hsub; rw [card_span2_of_indep2 hS, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard; have := p2le.mp hcard; omega
    obtain ⟨a, haR, ha_not⟩ := hex; have haS : a ∉ S := fun h => ha_not (mem_span2_self h)
    have hS' : Indep2 (insert a S) := indep2_insert hS ha_not; have hcard' : d - (insert a S).card = k := by rw [cIn haS]; omega
    exact ih (insert a S) (Finset.insert_subset haR hSR) hS' hcard'
lemma exists_basis2_quotDir {m : ℕ} {a0 : F2 (m + 1)} {i0 : Fin (m + 1)} (hi₀ : a0 i0 = 1)
    {B : FS (F2 (m + 1))} (hB : Indep2 B) (hBc : B.card = m + 1) :
    ∃ B' ⊆ (B.filter (· ≠ a0)).image (qDir a0 i0), Indep2 B' /\ B'.card = m := by
  refine exists_basis2_of_span2_univ ?_; ext y; simp only [mUv, iff_true]; have hx : Fin.insertNth i0 (0 : ZMod 2) y ∈ span2 B := by
    rw [span2_eq_univ_of_basis2 hB hBc]; exact mUv _
  obtain ⟨T, hT, hTsum⟩ := mI.mp hx; rw [mPw] at hT; have hy_eq : y = ∑ a ∈ T.filter (· ≠ a0), qDir a0 i0 a := by
    have h1 := cAg (qDir a0 i0) hTsum; rw [quotDir_surj, quotDir_sum] at h1; rw [← h1]
    symm
    refine fSSb (fFS _ T) fun a ha hnot => ?_
    have haeq : a = a0 := by
      by_contra hne; exact hnot (mF.mpr ⟨ha, hne⟩)
    rw [haeq, (qDz hi₀ a0).mpr (Or.inr rfl)]
  rw [hy_eq]; refine span2_sum_mem fun a ha => ?_
  exact mem_span2_self (mIM _ (mF.mpr ⟨hT (mF.mp ha).1, (mF.mp ha).2⟩))
lemma std_basis2_indep (d : ℕ) : Indep2 (Finset.univ.image (fun i : Fin d => (Pi.single i (1 : ZMod 2) : F2 d))) ∧
    (Finset.univ.image (fun i : Fin d => (Pi.single i (1 : ZMod 2) : F2 d))).card = d := by
  have hinj : fInj (fun i : Fin d => (Pi.single i (1 : ZMod 2) : F2 d)) := by
    intro i j hij; have h := congrFun hij i; simp only [Pi.single_eq_same] at h; by_contra hne; rw [Pi.single_eq_of_ne hne] at h; exact one_ne_zero h
  refine ⟨?_, by rw [cII _ hinj, cUv, Fintype.card_fin]⟩
  intro T hT hTne hsum; obtain ⟨v, hvT⟩ := hTne; obtain ⟨i, _, rfl⟩ := mI.mp (hT hvT); have hi := congrFun hsum i; rw [Finset.sum_apply, Finset.sum_eq_single (Pi.single i (1 : ZMod 2) : F2 d)] at hi
  . simp at hi
  . intro x hxT hne; obtain ⟨j, _, rfl⟩ := mI.mp (hT hxT); have hji : i ≠ j := fun h => hne (by subst h; rfl)
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hji 1
  . intro h; exact absurd hvT h
lemma isAffF2_hypF2 {d : ℕ} {a : F2 d} (ha : a ≠ 0) (b : ZMod 2) : IsAffF2 (hypF2 a b) := by
  refine ⟨?_, fun x hx y hy z hz => ?_⟩
  . cases d with
    | zero => exact absurd (funext fun i => Fin.elim0 i) ha
    | succ m =>
      obtain ⟨i0, hi₀⟩ := exists_coord_one ha; exact ⟨hypLift a b i0 0, hypLift_mem_hypF2 b hi₀ 0⟩
  . simp only [hypF2, mF, mUv, true_and] at hx hy hz ⊢; rw [dot2_add_right, dot2_add_right, hx, hy, hz, z2_add_self, zero_add]
lemma isAffF2_image_hypLift {m : ℕ} (a : F2 (m + 1)) (b : ZMod 2) (i0 : Fin (m + 1))
    {B : FS (F2 m)} (hB : IsAffF2 B) : IsAffF2 (B.image (hypLift a b i0)) := by
  refine ⟨hB.1.image _, fun x hx y hy z hz => ?_⟩
  obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; obtain ⟨z', hz', rfl⟩ := mI.mp hz; rw [← hypLift_aff]; exact mIM _ (hB.2 x' hx' y' hy' z' hz')
lemma isAffF2_image_hypProj {m : ℕ} (i0 : Fin (m + 1))
    {B : FS (F2 (m + 1))} (hB : IsAffF2 B) : IsAffF2 (B.image (hypProj i0)) := by
  refine ⟨hB.1.image _, fun x hx y hy z hz => ?_⟩
  obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; obtain ⟨z', hz', rfl⟩ := mI.mp hz; rw [← hypProj_aff]; exact mIM _ (hB.2 x' hx' y' hy' z' hz')
lemma exIS {d : ℕ} {L : FS (F2 d)} (h0 : (0 : F2 d) ∈ L)
    (hadd : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) :
    ∃ S ⊆ L, Indep2 S /\ span2 S = L := by
  suffices ∀ n : ℕ, ∀ S ⊆ L, Indep2 S -> L.card - S.card ≤ n →
      ∃ S' ⊆ L, Indep2 S' /\ span2 S' = L from
    this L.card ∅ (eSb L)
      (fun T hT hne => absurd (Finset.subset_empty.mp hT) hne.ne_empty) (by simp)
  intro n; induction n with
  | zero =>
    intro S hSL hS hcard; have hsub : span2 S ⊆ L := by
      intro x hx; obtain ⟨T, hT, rfl⟩ := mI.mp hx; rw [mPw] at hT; have hT_mem : ∀ T' : FS (F2 d), T' ⊆ S -> ∑ a ∈ T', a ∈ L := by
        intro T'; induction T' using Finset.induction_on with
        | empty => intro _; simpa using h0
        | insert a T' ha ihT =>
          intro hT'; rw [Finset.sum_insert ha]; exact hadd a (hSL (hT' (mInS a T'))) _
            (ihT (fun b hb => hT' (mInO hb)))
      exact hT_mem T hT
    have hLS : L ⊆ S := eqSC hSL (by omega) ▸ sRfl
    refine ⟨S, hSL, hS, sAsy hsub (fun x hx => mem_span2_self (hLS hx))⟩
  | succ n ih =>
    intro S hSL hS hcard; have hsub : span2 S ⊆ L := by
      intro x hx; obtain ⟨T, hT, rfl⟩ := mI.mp hx; rw [mPw] at hT; have hT_mem : ∀ T' : FS (F2 d), T' ⊆ S -> ∑ a ∈ T', a ∈ L := by
        intro T'; induction T' using Finset.induction_on with
        | empty => intro _; simpa using h0
        | insert a T' ha ihT =>
          intro hT'; rw [Finset.sum_insert ha]; exact hadd a (hSL (hT' (mInS a T'))) _
            (ihT (fun b hb => hT' (mInO hb)))
      exact hT_mem T hT
    by_cases heq : span2 S = L
    . exact ⟨S, hSL, hS, heq⟩
    . have hex : ∃ a ∈ L, a ∉ span2 S := by
        by_contra hall; push Not at hall
        exact heq (sAsy hsub hall)
      obtain ⟨a, haL, ha_not⟩ := hex; have haS : a ∉ S := fun h => ha_not (mem_span2_self h)
      have hS' : Indep2 (insert a S) := indep2_insert hS ha_not; have hcard' : L.card - (insert a S).card ≤ n := by
        rw [cIn haS]; have hle : S.card < L.card := by
          have := cLtC (ssN.mpr ⟨hSL, fun h => haS (h ▸ haL)⟩)
          exact this
        omega
      exact ih (insert a S) (Finset.insert_subset haL hSL) hS' hcard'
lemma card_isAffF2 {d : ℕ} {B : FS (F2 d)} (hB : IsAffF2 B) : ∃ k ≤ d, B.card = 2 ^ k := by
  obtain ⟨p, hp⟩ := hB.1; let L := B.image (· + p); have h0L : (0 : F2 d) ∈ L := mI.mpr ⟨p, hp, f2_add_self p⟩; have haddL : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := by
    intro x hx y hy; obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; refine mI.mpr ⟨x' + y' + p, hB.2 x' hx' y' hy' p hp, ?_⟩
    calc (x' + y' + p) + p = x' + y' + (p + p) := by abel
      _ = x' + y' := by rw [f2_add_self, add_zero]
      _ = x' + y' + (p + p) := by rw [f2_add_self, add_zero]
      _ = (x' + p) + (y' + p) := by abel
  obtain ⟨S, _, hS, hspan⟩ := exIS h0L haddL; have hcardB : B.card = L.card := by
    symm
    refine cII B fun x y h => ?_
    have h2 := cAg (· + p) h; rwa [f2_add_cancel_right, f2_add_cancel_right] at h2
  refine ⟨S.card, card_le_of_indep2 hS, ?_⟩; rw [hcardB, <- hspan, card_span2_of_indep2 hS]
lemma exDv {d : ℕ} {S : FS (F2 d)} (hS : Indep2 S)
    (hlt : S.card < d) : ∃ a : F2 d, a ≠ 0 /\ ∀ x ∈ S, dot2 a x = 0 := by
  have hex_B : ∃ B_all : FS (F2 d), S ⊆ B_all /\ Indep2 B_all /\ B_all.card = d := by
    suffices ∀ k : ℕ, ∀ R : FS (F2 d), S ⊆ R -> Indep2 R -> d - R.card = k →
        ∃ B_all : FS (F2 d), S ⊆ B_all /\ Indep2 B_all /\ B_all.card = d from
      this (d - S.card) S sRfl hS rfl
    intro k; induction k with
    | zero =>
      intro R hSR hR hk; have hle := card_le_of_indep2 hR; exact ⟨R, hSR, hR, by omega⟩
    | succ k ih =>
      intro R hSR hR hk; have hRlt : R.card < d := by omega
      have hex : ∃ v : F2 d, v ∉ span2 R := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : FS (F2 d)) ⊆ span2 R := fun v _ => hall v
        have hcard := cLC hsub; rw [card_span2_of_indep2 hR, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard; have := p2le.mp hcard; omega
      obtain ⟨v, hv⟩ := hex; have hvR : v ∉ R := fun h => hv (mem_span2_self h)
      exact ih (insert v R) (hSR.trans (sIn v R)) (indep2_insert hR hv)
        (by rw [cIn hvR]; omega)
  obtain ⟨B_all, hSB, hB, hBc⟩ := hex_B; have hdiff_ne : (B_all \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; have hsub := Finset.sdiff_eq_empty_iff_subset.mp h; have := cLC hsub; omega
  obtain ⟨v0, hv₀⟩ := hdiff_ne; have hv0B : v0 ∈ B_all := (mSd.mp hv₀).1; have hv0S : v0 ∉ S := (mSd.mp hv₀).2; have hrep : ∀ x : F2 d, ∃ T ⊆ B_all, ∑ v ∈ T, v = x := fun x => by
    have hx : x ∈ span2 B_all := by rw [span2_eq_univ_of_basis2 hB hBc]; exact mUv x
    obtain ⟨T, hT, hsum⟩ := mI.mp hx; exact ⟨T, mPw.mp hT, hsum⟩
  let Tof : F2 d -> FS (F2 d) := fun x => Classical.choose (hrep x)
  have hTof_spec : ∀ x : F2 d, Tof x ⊆ B_all /\ ∑ v ∈ Tof x, v = x := fun x => Classical.choose_spec (hrep x)
  have hTof_uniq : ∀ (T1 T2 : FS (F2 d)), T1 ⊆ B_all -> T2 ⊆ B_all →
      ∑ v ∈ T1, v = ∑ v ∈ T2, v -> T1 = T2 := by
    intro T1 T2 h1 h2 heq; by_contra hne; have hsd_ne : (symmDiff T1 T2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (symmDiff_eq_bot.mp h)
    have hsum0 : ∑ v ∈ symmDiff T1 T2, v = 0 := by rw [sum_symmDiff_f2, heq, f2_add_self]
    exact hB _ (Finset.union_subset (Finset.sdiff_subset.trans h1) (Finset.sdiff_subset.trans h2)) hsd_ne hsum0
  have hTof_add : ∀ x y : F2 d, Tof (x + y) = symmDiff (Tof x) (Tof y) := fun x y =>
    hTof_uniq _ _ (hTof_spec (x + y)).1
      (Finset.union_subset (Finset.sdiff_subset.trans (hTof_spec x).1) (Finset.sdiff_subset.trans (hTof_spec y).1))
      (by rw [(hTof_spec (x + y)).2, sum_symmDiff_f2, (hTof_spec x).2, (hTof_spec y).2])
  let f : F2 d -> ZMod 2 := fun x => if v0 ∈ Tof x then 1 else 0
  have hf_add : ∀ x y : F2 d, f (x + y) = f x + f y := by
    intro x y; simp only [f, hTof_add, Finset.mem_symmDiff]; by_cases hx : v0 ∈ Tof x <;> by_cases hy : v0 ∈ Tof y <;> simp [hx, hy]; decide
  have hf_zero : f 0 = 0 := by
    have h := hf_add 0 0; rw [add_zero, z2_add_self] at h; exact h
  have hf_sum : ∀ (I : FS (Fin d)) (g : Fin d -> F2 d), f (∑ i ∈ I, g i) = ∑ i ∈ I, f (g i) := by
    intro I g; induction I using Finset.induction_on with
    | empty => simp [hf_zero]
    | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hf_add, ih]
  let a : F2 d := fun i => f (Pi.single i 1)
  have hf_eq_dot : ∀ x : F2 d, f x = dot2 a x := by
    intro x; have hx_eq : x = ∑ i : Fin d, if x i = 1 then (Pi.single i (1 : ZMod 2) : F2 d) else 0 := by
      funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      . rcases z2_cases (x k) with h0 | h1
        . simp [h0]
        . simp [h1]
      . intro j _ hjk; split_ifs <;> simp [Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hjk) 1]
      . intro h; exact absurd (mUv k) h
    conv_lhs => rw [hx_eq]
    rw [hf_sum]; unfold dot2; refine fSCg rfl fun i _ => ?_
    rcases z2_cases (x i) with h0 | h1
    . simp [h0, a, hf_zero]
    . simp [h1, a]
  have hTof_basis : ∀ v ∈ B_all, Tof v = {v} := fun v hv =>
    hTof_uniq _ _ (hTof_spec v).1 (sSub.mpr hv) (by simp [(hTof_spec v).2])
  refine ⟨a, ?_, fun x hx => ?_⟩
  . intro ha0; have h1 : f v0 = 1 := by simp [f, hTof_basis v0 hv0B]
    rw [hf_eq_dot, ha0, dot2_zero_left] at h1; exact z01 h1
  . rw [← hf_eq_dot]; simp only [f, hTof_basis x (hSB hx), mS]; have hne : v0 ≠ x := fun h => hv0S (h ▸ hx)
    simp [hne]
lemma isAffF2_proper_subset_hypF2 {d : ℕ} {B : FS (F2 d)} (hB : IsAffF2 B)
    (hne : B ≠ Finset.univ) : ∃ a : F2 d, a ≠ 0 /\ ∃ b : ZMod 2, B ⊆ hypF2 a b := by
  obtain ⟨p, hp⟩ := hB.1; let L := B.image (· + p); have h0L : (0 : F2 d) ∈ L := mI.mpr ⟨p, hp, f2_add_self p⟩; have haddL : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := by
    intro x hx y hy; obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; refine mI.mpr ⟨x' + y' + p, hB.2 x' hx' y' hy' p hp, ?_⟩
    calc (x' + y' + p) + p = x' + y' + (p + p) := by abel
      _ = x' + y' := by rw [f2_add_self, add_zero]
      _ = x' + y' + (p + p) := by rw [f2_add_self, add_zero]
      _ = (x' + p) + (y' + p) := by abel
  obtain ⟨S, _, hS, hspan⟩ := exIS h0L haddL; have hcardB : B.card = L.card := by
    symm
    refine cII B fun x y h => ?_
    have h2 := cAg (· + p) h; rwa [f2_add_cancel_right, f2_add_cancel_right] at h2
  have hSlt : S.card < d := by
    have hle := card_le_of_indep2 hS; by_contra hge; have heq : S.card = d := by omega
    have hBc : B.card = (Finset.univ : FS (F2 d)).card := by
      rw [hcardB, <- hspan, card_span2_of_indep2 hS, heq, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact hne (Finset.eq_univ_of_card B hBc)
  obtain ⟨a, ha, haS⟩ := exDv hS hSlt; refine ⟨a, ha, dot2 a p, fun x hx => ?_⟩
  simp only [hypF2, mF, mUv, true_and]; have hxp : x + p ∈ span2 S := by rw [hspan]; exact mIM _ hx
  obtain ⟨T, hT, hTsum⟩ := mI.mp hxp; rw [mPw] at hT; have hdot0 : dot2 a (x + p) = 0 := by
    rw [← hTsum]; have hsum0 : ∀ T' : FS (F2 d), T' ⊆ S -> dot2 a (∑ v ∈ T', v) = 0 := by
      intro T'; induction T' using Finset.induction_on with
      | empty => intro _; simp [dot2_zero_right]
      | insert v T' hv ih =>
        intro hT'; rw [Finset.sum_insert hv, dot2_add_right, haS v (hT' (mInS v T')), ih (fun u hu => hT' (mInO hu)), add_zero]
    exact hsum0 T hT
  rw [dot2_add_right] at hdot0; have h2 := cAg (· + dot2 a p) hdot0; rw [add_assoc, z2_add_self, add_zero, zero_add] at h2; exact h2
lemma isAffF2_eq_hypF2_of_card {m : ℕ} {B : FS (F2 (m + 1))} (hB : IsAffF2 B)
    (hcard : B.card = 2 ^ m) : ∃ a : F2 (m + 1), a ≠ 0 /\ ∃ b : ZMod 2, B = hypF2 a b := by
  have hne : B ≠ Finset.univ := by
    intro h; have hc := cAg Finset.card h; rw [hcard, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc; have hpow : 2 ^ m < 2 ^ (m + 1) := p2ltR (Nat.lt_succ_self m); omega
  obtain ⟨a, ha, b, hsub⟩ := isAffF2_proper_subset_hypF2 hB hne; refine ⟨a, ha, b, eqSC hsub ?_⟩; rw [card_hypF2 ha b, hcard]
lemma exAI {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (hchar : ∀ x : V, x + x = 0) {U : FS V} (haff : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ∈ U)
    {d : ℕ} (hcard : U.card = 2 ^ d) {p0 : V} (hp₀ : p0 ∈ U) :
    ∃ φ : F2 d -> V, fInj φ /\ φ 0 = p0 ∧
      Finset.univ.image φ = U ∧
      (∀ x y z : F2 d, φ (x + y + z) = φ x + φ y + φ z) := by
  have hcancel : ∀ x y : V, x + y + y = x := fun x y => by rw [add_assoc, hchar, add_zero]
  let L := U.image (· + p0); have h0L : (0 : V) ∈ L := mI.mpr ⟨p0, hp₀, hchar p0⟩; have haddL : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := by
    intro x hx y hy; obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; refine mI.mpr ⟨x' + y' + p0, haff x' hx' y' hy' p0 hp₀, ?_⟩
    calc (x' + y' + p0) + p0 = x' + y' + (p0 + p0) := by abel
      _ = x' + y' := by rw [hchar, add_zero]
      _ = x' + y' + (p0 + p0) := by rw [hchar, add_zero]
      _ = (x' + p0) + (y' + p0) := by abel
  have hcardL : L.card = 2 ^ d := by
    rw [← hcard]; refine cII U fun x y h => ?_
    have h2 := cAg (· + p0) h; rwa [hcancel, hcancel] at h2
  let IndepV : FS V -> Prop := fun S => ∀ T ⊆ S, T.Nonempty -> ∑ a ∈ T, a ≠ 0
  let spanV : FS V -> FS V := fun S => S.powerset.image (fun T => ∑ a ∈ T, a)
  have hsum_sd : ∀ T1 T2 : FS V, ∑ a ∈ symmDiff T1 T2, a = ∑ a ∈ T1, a + ∑ a ∈ T2, a := by
    intro T1 T2; have h1 : T1 = (T1 \ T2) ∪ (T1 ∩ T2) := (Finset.sdiff_union_inter T1 T2).symm; have h2 : T2 = (T2 \ T1) ∪ (T1 ∩ T2) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T2 T1).symm
    have hd1 : Disjoint (T1 \ T2) (T1 ∩ T2) := Finset.disjoint_sdiff_inter T1 T2; have hd2 : Disjoint (T2 \ T1) (T1 ∩ T2) := by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T2 T1
    have hsd : symmDiff T1 T2 = (T1 \ T2) ∪ (T2 \ T1) := rfl; have hdsd : Disjoint (T1 \ T2) (T2 \ T1) := dL.mpr fun x h1 h2 => (mSd.mp h1).2 (mSd.mp h2).1
    have hsum1 : ∑ a ∈ T1, a = ∑ a ∈ T1 \ T2, a + ∑ a ∈ T1 ∩ T2, a := by
      conv_lhs => rw [h1]; exact Finset.sum_union hd1
    have hsum2 : ∑ a ∈ T2, a = ∑ a ∈ T2 \ T1, a + ∑ a ∈ T1 ∩ T2, a := by
      conv_lhs => rw [h2]; exact Finset.sum_union hd2
    rw [hsd, Finset.sum_union hdsd, hsum1, hsum2]; have hc : ∑ a ∈ T1 ∩ T2, a + ∑ a ∈ T1 ∩ T2, a = 0 := hchar _
    calc ∑ a ∈ T1 \ T2, a + ∑ a ∈ T2 \ T1, a
        = ∑ a ∈ T1 \ T2, a + ∑ a ∈ T2 \ T1, a + (∑ a ∈ T1 ∩ T2, a + ∑ a ∈ T1 ∩ T2, a) := by
          rw [hc, add_zero]
      _ = (∑ a ∈ T1 \ T2, a + ∑ a ∈ T1 ∩ T2, a) + (∑ a ∈ T2 \ T1, a + ∑ a ∈ T1 ∩ T2, a) := by abel
  have hcard_spanV : ∀ S : FS V, IndepV S -> (spanV S).card = 2 ^ S.card := by
    intro S hS; unfold spanV; rw [cIO, Finset.card_powerset]; intro T1 hT1 T2 hT2 heq; rw [Finset.mem_coe, mPw] at hT1 hT2; by_contra hne; have hsd_ne : (symmDiff T1 T2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (symmDiff_eq_bot.mp h)
    have hsum0 : ∑ a ∈ symmDiff T1 T2, a = 0 := by dsimp only at heq; rw [hsum_sd, heq, hchar]
    exact hS _ (Finset.union_subset (Finset.sdiff_subset.trans hT1) (Finset.sdiff_subset.trans hT2)) hsd_ne hsum0
  have hindep_ins : ∀ {S : FS V} {a : V}, IndepV S -> a ∉ spanV S -> IndepV (insert a S) := by
    intro S a hS ha T hT hTne hsum; by_cases haT : a ∈ T
    . have hsum' : a = ∑ b ∈ T.erase a, b := by
        have h1 : a + ∑ b ∈ T.erase a, b = 0 := by
          rw [Finset.add_sum_erase T (fun x => x) haT]; exact hsum
        have h2 := cAg (· + ∑ b ∈ T.erase a, b) h1; rwa [hcancel, zero_add] at h2
      have hsub : T.erase a ⊆ S := fun b hb => by
        rcases mIn.mp (hT (mEr hb)) with rfl | hbS
        . exact absurd rfl (nEr hb)
        . exact hbS
      exact ha (mI.mpr ⟨T.erase a, mPw.mpr hsub, hsum'.symm⟩)
    . exact hS T (fun b hb => (mIn.mp (hT hb)).resolve_left fun h => haT (h ▸ hb)) hTne hsum
  have hex_S : ∃ S ⊆ L, IndepV S /\ spanV S = L := by
    suffices ∀ n : ℕ, ∀ S ⊆ L, IndepV S -> L.card - S.card ≤ n →
        ∃ S' ⊆ L, IndepV S' /\ spanV S' = L from
      this L.card ∅ (eSb L)
        (fun T hT hne => absurd (Finset.subset_empty.mp hT) hne.ne_empty) (by simp)
    intro n; induction n with
    | zero =>
      intro S hSL hS hcardn; have hsub : spanV S ⊆ L := by
        intro x hx; obtain ⟨T, hT, rfl⟩ := mI.mp hx; rw [mPw] at hT; have hT_mem : ∀ T' : FS V, T' ⊆ S -> ∑ a ∈ T', a ∈ L := by
          intro T'; induction T' using Finset.induction_on with
          | empty => intro _; simpa using h0L
          | insert a T' ha ihT =>
            intro hT'; rw [Finset.sum_insert ha]; exact haddL a (hSL (hT' (mInS a T'))) _
              (ihT (fun b hb => hT' (mInO hb)))
        exact hT_mem T hT
      have hLS : L ⊆ S := eqSC hSL (by omega) ▸ sRfl
      refine ⟨S, hSL, hS, sAsy hsub (fun x hx =>
        mI.mpr ⟨{x}, mPw.mpr (sSub.mpr (hLS hx)), by simp⟩)⟩
    | succ n ih =>
      intro S hSL hS hcardn; have hsub : spanV S ⊆ L := by
        intro x hx; obtain ⟨T, hT, rfl⟩ := mI.mp hx; rw [mPw] at hT; have hT_mem : ∀ T' : FS V, T' ⊆ S -> ∑ a ∈ T', a ∈ L := by
          intro T'; induction T' using Finset.induction_on with
          | empty => intro _; simpa using h0L
          | insert a T' ha ihT =>
            intro hT'; rw [Finset.sum_insert ha]; exact haddL a (hSL (hT' (mInS a T'))) _
              (ihT (fun b hb => hT' (mInO hb)))
        exact hT_mem T hT
      by_cases heq : spanV S = L
      . exact ⟨S, hSL, hS, heq⟩
      . have hex : ∃ a ∈ L, a ∉ spanV S := by
          by_contra hall; push Not at hall; exact heq (sAsy hsub hall)
        obtain ⟨a, haL, ha_not⟩ := hex; have haS : a ∉ S := fun h => ha_not (mI.mpr ⟨{a}, mPw.mpr (sSub.mpr h), by simp⟩)
        have hlt : S.card < L.card := cLtC (ssN.mpr ⟨hSL, fun h => haS (h ▸ haL)⟩)
        exact ih (insert a S) (Finset.insert_subset haL hSL) (hindep_ins hS ha_not)
          (by rw [cIn haS]; omega)
  obtain ⟨S, hSL, hS, hspanS⟩ := hex_S; have hScard : S.card = d := by
    have h2 : 2 ^ S.card = 2 ^ d := by rw [← hcard_spanV S hS, hspanS, hcardL]
    exact p2inj h2
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let ψ : F2 d -> V := fun x => ∑ i : Fin d, if x i = 1 then (e i).1 else 0
  let φ : F2 d -> V := fun x => p0 + ψ x
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_add : ∀ x y : F2 d, ψ (x + y) = ψ x + ψ y := by
    intro x y; simp only [ψ, <- fSAD]; refine fSCg rfl fun i _ => ?_
    simp only [Pi.add_apply]; rcases z2_cases (x i) with h | h <;> rcases z2_cases (y i) with h' | h' <;>
      simp [h, h', hchar]
  have hψ_inj : fInj ψ := by
    intro x y hxy; have h0 : ψ (x + y) = 0 := by rw [hψ_add, hxy, hchar]
    let T := (Finset.univ.filter (fun i : Fin d => (x + y) i = 1)).image (fun i => (e i).1)
    have hTsub : T ⊆ S := by
      intro v hv; obtain ⟨i, _, rfl⟩ := mI.mp hv; exact (e i).2
    have hTsum : ∑ v ∈ T, v = 0 := by
      have hinj : fInj (fun i : Fin d => (e i).1) := Subtype.val_injective.comp e.injective
      rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_filter]
      exact h0
    have hTe : T = ∅ := by
      by_contra hne
      exact hS T hTsub (Finset.nonempty_iff_ne_empty.mpr hne) hTsum
    funext i; have hi0 : (x + y) i = 0 := by
      rcases z2_cases ((x + y) i) with h0' | h1'
      . exact h0'
      . exfalso; have hmem : (e i).1 ∈ T := mI.mpr ⟨i, mF.mpr ⟨mUv i, h1'⟩, rfl⟩; rw [hTe] at hmem; simp at hmem
    simp only [Pi.add_apply] at hi0; have h2 := cAg (· + y i) hi0; rwa [add_assoc, z2_add_self, add_zero, zero_add] at h2
  have hφ_inj : fInj φ := fun x y h => hψ_inj (add_left_cancel h)
  have hφ_mem : ∀ x : F2 d, φ x ∈ U := by
    intro x; have hψL : ψ x ∈ L := by
      rw [← hspanS]; let T := (Finset.univ.filter (fun i : Fin d => x i = 1)).image (fun i => (e i).1)
      have hTsub : T ⊆ S := fun v hv => by
        obtain ⟨i, _, rfl⟩ := mI.mp hv; exact (e i).2
      refine mI.mpr ⟨T, mPw.mpr hTsub, ?_⟩; have hinj : fInj (fun i : Fin d => (e i).1) := Subtype.val_injective.comp e.injective
      rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_filter]
    obtain ⟨u, hu, hu_eq⟩ := mI.mp hψL; have heq : φ x = u := by
      dsimp only [φ]; rw [← hu_eq, add_comm p0, hcancel]
    exact heq ▸ hu
  refine ⟨φ, hφ_inj, by simp [φ, hψ_zero], ?_, fun x y z => ?_⟩
  . refine eqSC (fun v hv => by
      obtain ⟨x, _, rfl⟩ := mI.mp hv; exact hφ_mem x) ?_
    rw [cII _ hφ_inj, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcard]
  . simp only [φ, hψ_add]
    calc p0 + (ψ x + ψ y + ψ z)
        = (p0 + p0 + p0) + (ψ x + ψ y + ψ z) := by rw [hchar, zero_add]
      _ = (p0 + ψ x) + (p0 + ψ y) + (p0 + ψ z) := by abel
def IsProperAffF2 {d : ℕ} (B : FS (F2 d)) : Prop := IsAffF2 B /\ B ≠ Finset.univ
def MaxAF (d : ℕ) (σ : FS (FS (F2 d))) : Prop := (∀ B ∈ σ, IsProperAffF2 B) /\ ChF σ /\ σ.card = d
def IsPunctAffF2 {d : ℕ} (B : FS (F2 d)) : Prop := IsAffF2 B /\ (0 : F2 d) ∉ B
def IsMaxPunctAffF2Chain (d : ℕ) (σ : FS (FS (F2 d))) : Prop := (∀ B ∈ σ, IsPunctAffF2 B) /\ ChF σ /\ σ.card = d
lemma isProperAffF2_hypF2 {d : ℕ} {a : F2 d} (ha : a ≠ 0) (b : ZMod 2) : IsProperAffF2 (hypF2 a b) := by
  refine ⟨isAffF2_hypF2 ha b, ?_⟩; cases d with
  | zero => exact absurd (funext fun i => Fin.elim0 i) ha
  | succ m =>
    intro h; have hc := cAg Finset.card h; rw [card_hypF2 ha b, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc; have hlt : 2 ^ m < 2 ^ (m + 1) := p2ltR (Nat.lt_succ_self m); omega
lemma isPunctAffF2_proper {d : ℕ} {B : FS (F2 d)} (hB : IsPunctAffF2 B) : IsProperAffF2 B := ⟨hB.1, fun h => hB.2 (h ▸ mUv 0)⟩
lemma isPunctAffF2_hypF2_one {d : ℕ} {a : F2 d} (ha : a ≠ 0) : IsPunctAffF2 (hypF2 a 1) := by
  refine ⟨isAffF2_hypF2 ha 1, ?_⟩; simp only [hypF2, mF, mUv, true_and, dot2_zero_right]; exact z01
lemma aF2M {d : ℕ} (hd : 1 ≤ d) {C : FS (FS (F2 d))}
    (hC : ∀ B ∈ C, IsProperAffF2 B) (hch : ChF C) :
    C.card ≤ d ∧
    (C.card = d -> ∃ a : F2 d, a ≠ 0 /\ ∃ b : ZMod 2, hypF2 a b ∈ C /\ ∀ B ∈ C, B ⊆ hypF2 a b) := by
  have hcard_lt : ∀ B ∈ C, ∃ k < d, B.card = 2 ^ k := by
    intro B hB; obtain ⟨k, hkd, hk⟩ := card_isAffF2 (hC B hB).1; refine ⟨k, ?_, hk⟩; by_contra hge; have hkeq : k = d := by omega
    apply (hC B hB).2; refine Finset.eq_univ_of_card B ?_; rw [hk, hkeq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hsub_img : C.image Finset.card ⊆ (Finset.range d).image (fun k => 2 ^ k) := by
    intro n hn; obtain ⟨B, hBC, rfl⟩ := mI.mp hn; obtain ⟨k, hkd, hk⟩ := hcard_lt B hBC; exact mI.mpr ⟨k, mRg.mpr hkd, hk.symm⟩
  have hinj_card : sIO Finset.card (C : Set (FS (F2 d))) := by
    intro A hA B hB hAB; rcases hch A hA B hB with h | h
    . exact eqSC h (le_of_eq hAB.symm)
    . exact (eqSC h (le_of_eq hAB)).symm
  have hpow_inj : fInj (fun k : ℕ => 2 ^ k) := p2inj
  have hcard_rhs : ((Finset.range d).image (fun k => 2 ^ k)).card = d := by
    rw [cII _ hpow_inj, fCRg]
  have hle : C.card ≤ d := by
    have h1 : (C.image Finset.card).card ≤ ((Finset.range d).image (fun k => 2 ^ k)).card := cLC hsub_img
    rw [cIO hinj_card, hcard_rhs] at h1; exact h1
  refine ⟨hle, fun hEq => ?_⟩
  have himg_eq : C.image Finset.card = (Finset.range d).image (fun k => 2 ^ k) := eqSC hsub_img (by rw [cIO hinj_card, hEq, hcard_rhs])
  have hmem_top : 2 ^ (d - 1) ∈ C.image Finset.card := by
    rw [himg_eq]; exact mI.mpr ⟨d - 1, mRg.mpr (by omega), rfl⟩
  obtain ⟨H, hHC, hHcard⟩ := mI.mp hmem_top; cases d with
  | zero => omega
  | succ m =>
    have hHcard' : H.card = 2 ^ m := by simpa using hHcard
    obtain ⟨a, ha, b, rfl⟩ := isAffF2_eq_hypF2_of_card (hC H hHC).1 hHcard'; refine ⟨a, ha, b, hHC, fun B hBC => ?_⟩
    rcases hch B hBC (hypF2 a b) hHC with h | h
    . exact h
    . obtain ⟨k, hkm, hk⟩ := hcard_lt B hBC; have hB_le : B.card ≤ (hypF2 a b).card := by
        rw [hk, card_hypF2 ha b]; exact p2leR (by omega)
      exact (eqSC h hB_le).symm.subset
lemma pAF2M {d : ℕ} (hd : 1 ≤ d) {C : FS (FS (F2 d))}
    (hC : ∀ B ∈ C, IsPunctAffF2 B) (hch : ChF C) :
    C.card ≤ d ∧
    (C.card = d -> ∃ a : F2 d, a ≠ 0 /\ hypF2 a 1 ∈ C /\ ∀ B ∈ C, B ⊆ hypF2 a 1) := by
  have h := aF2M hd (fun B hB => isPunctAffF2_proper (hC B hB)) hch
  refine ⟨h.1, fun hEq => ?_⟩
  obtain ⟨a, ha, b, hHC, hall⟩ := h.2 hEq; have hb1 : b = 1 := by
    rcases z2_cases b with rfl | rfl
    . exfalso; apply (hC _ hHC).2; simp [hypF2, dot2_zero_right]
    . rfl
  subst hb1; exact ⟨a, ha, hHC, hall⟩
lemma exMAF : ∀ (d : ℕ), 1 ≤ d →
    ∀ (a : F2 d), a ≠ 0 -> ∀ (b : ZMod 2),
    ∀ (C : FS (FS (F2 d))), (∀ B ∈ C, IsProperAffF2 B /\ B ⊆ hypF2 a b) -> ChF C →
      ∃ σ : FS (FS (F2 d)), MaxAF d σ /\ hypF2 a b ∈ σ /\ C ⊆ σ := by
  intro d; induction d with
  | zero => intro h; omega
  | succ m ih =>
    intro _ a ha b C hC hch; by_cases hm0 : m = 0
    . subst hm0; have hHcard : (hypF2 a b).card = 1 := by rw [card_hypF2 ha b]; simp
      refine ⟨{hypF2 a b}, ⟨?_, ?_, by simp⟩, by simp, ?_⟩
      . intro B hB; rw [mS.mp hB]; exact isProperAffF2_hypF2 ha b
      . intro A hA B hB; rw [mS.mp hA, mS.mp hB]; left; rfl
      . intro B hBC; rw [mS]; have hBpos : 1 ≤ B.card := fCP.mpr (hC B hBC).1.1.1; exact eqSC (hC B hBC).2 (by omega)
    . have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0; obtain ⟨i0, hi₀⟩ := exists_coord_one ha; let C' := C.erase (hypF2 a b); let C_m := C'.image (Finset.image (hypProj i0)); have hlift_proj : ∀ B ∈ C', (B.image (hypProj i0)).image (hypLift a b i0) = B := by
        intro B hB; ext x; simp only [mI]; constructor
        . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; have hzH : dot2 a z = b := (mF.mp ((hC B (mEr hB)).2 hz)).2; rwa [hLhP hi₀ hzH]
        . intro hx; have hxH : dot2 a x = b := (mF.mp ((hC B (mEr hB)).2 hx)).2; exact ⟨hypProj i0 x, ⟨x, hx, rfl⟩, hLhP hi₀ hxH⟩
      have hCm_prop : ∀ U ∈ C_m, IsProperAffF2 U := by
        intro U hU; obtain ⟨B, hB, rfl⟩ := mI.mp hU; have hBC := mEr hB; have hBne := nEr hB; refine ⟨isAffF2_image_hypProj i0 (hC B hBC).1.1, ?_⟩; intro huniv; have hEq : B = hypF2 a b := by
          rw [← hlift_proj B hB, huniv, hypLift_image_univ b hi₀]
        exact hBne hEq
      have hCm_ch : ChF C_m := by
        intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hch A0 (mEr hA₀) B0 (mEr hB₀) with h | h
        . left; exact iSI h
        . right; exact iSI h
      have hex_top : ∃ a' : F2 m, a' ≠ 0 /\ ∃ b' : ZMod 2, ∀ U ∈ C_m, U ⊆ hypF2 a' b' := by
        by_cases hne : C_m.Nonempty
        . obtain ⟨Umax, hUmax, hmax⟩ := exists_max_of_chain hCm_ch hne; obtain ⟨a', ha', b', hsub⟩ := isAffF2_proper_subset_hypF2 (hCm_prop Umax hUmax).1 (hCm_prop Umax hUmax).2; exact ⟨a', ha', b', fun U hU => (hmax U hU).trans hsub⟩
        . rw [fNNE] at hne; let j0 : Fin m := ⟨0, hmpos⟩; refine ⟨Pi.single j0 (1 : ZMod 2), ?_, 0, fun U hU => by simp [hne] at hU⟩
          intro h0; have := congrFun h0 j0; simp at this
      obtain ⟨a', ha', b', hCm_sub⟩ := hex_top; obtain ⟨τ, hτ_max, _, hCm_sub_τ⟩ := ih hmpos a' ha' b' C_m (fun U hU => ⟨hCm_prop U hU, hCm_sub U hU⟩) hCm_ch
      let liftF : FS (F2 m) -> FS (F2 (m + 1)) := Finset.image (hypLift a b i0); have hliftF_inj : fInj liftF := fImI (hypLift_inj a b i0); have hH_notmem : hypF2 a b ∉ τ.image liftF := by
        intro hmem; obtain ⟨U, hU, heq⟩ := mI.mp hmem; have hUc : U.card = (Finset.univ : FS (F2 m)).card := by
          have hc := cAg Finset.card heq; rw [cII _ (hypLift_inj a b i0), card_hypF2 ha b] at hc; rw [hc, cUv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact (hτ_max.1 U hU).2 (Finset.eq_univ_of_card U hUc)
      refine ⟨insert (hypF2 a b) (τ.image liftF), ⟨?_, ?_, ?_⟩, mInS _ _, ?_⟩
      . intro B hB; rcases mIn.mp hB with rfl | hBimg
        . exact isProperAffF2_hypF2 ha b
        . obtain ⟨U, hU, rfl⟩ := mI.mp hBimg; refine ⟨isAffF2_image_hypLift a b i0 (hτ_max.1 U hU).1, ?_⟩; intro huniv; have hsub : liftF U ⊆ hypF2 a b := by
            intro x hx; obtain ⟨y, _, rfl⟩ := mI.mp hx; exact hypLift_mem_hypF2 b hi₀ y
          rw [huniv] at hsub; exact (isProperAffF2_hypF2 ha b).2 (sAsy (Finset.subset_univ _) hsub)
      . intro A hA B hB; rcases mIn.mp hA with rfl | hAimg <;>
        rcases mIn.mp hB with rfl | hBimg
        . left; exact sRfl
        . right; obtain ⟨U, _, rfl⟩ := mI.mp hBimg; intro x hx; obtain ⟨y, _, rfl⟩ := mI.mp hx; exact hypLift_mem_hypF2 b hi₀ y
        . left; obtain ⟨U, _, rfl⟩ := mI.mp hAimg; intro x hx; obtain ⟨y, _, rfl⟩ := mI.mp hx; exact hypLift_mem_hypF2 b hi₀ y
        . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hAimg; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hBimg; rcases hτ_max.2.1 A0 hA₀ B0 hB₀ with h | h
          . left; exact iSI h
          . right; exact iSI h
      . rw [cIn hH_notmem, cII _ hliftF_inj, hτ_max.2.2]
      . intro B hBC; by_cases hEq : B = hypF2 a b
        . subst hEq; exact mInS _ _
        . have hB' : B ∈ C' := mE.mpr ⟨hEq, hBC⟩; exact mInO (mI.mpr ⟨B.image (hypProj i0), hCm_sub_τ (mIM _ hB'), hlift_proj B hB'⟩)
def GHS {d : ℕ} (ℋ : FS (FS (F2 d))) : Prop := (∀ H ∈ ℋ, ∃ a : F2 d, a ≠ 0 /\ ∃ b : ZMod 2, H = hypF2 a b) ∧
  ((∃ S : FS (F2 d), Indep2 S /\ ∃ f : F2 d -> ZMod 2, ℋ = S.image (fun a => hypF2 a (f a))) ∨ (∃ B : FS (F2 d), Indep2 B /\ B.card = d /\ ∀ a ∈ B, ∃ b : ZMod 2, hypF2 a b ∈ ℋ))
lemma agHO {m : ℕ} {ℋ : FS (FS (F2 (m + 2)))} (hℋ : GHS ℋ) : ∃ (hyps : List (F2 (m + 2) × ZMod 2)) (m_pref : ℕ), m_pref ≤ hyps.length ∧
      m + 2 ≤ hyps.length ∧
      hyps.Nodup ∧
      (∀ p, p ∈ hyps ↔ p.1 ≠ 0) ∧
      (∀ p, p ∈ hyps.take m_pref ↔ p.1 ≠ 0 /\ hypF2 p.1 p.2 ∈ ℋ) ∧
      Indep2 ((hyps.take (m + 2)).map Prod.fst).toFinset ∧
      ((hyps.take (m + 2)).map Prod.fst).Nodup := by
  let allPairs : FS (F2 (m + 2) × ZMod 2) := (Finset.univ.erase (0 : F2 (m + 2))) ×ˢ Finset.univ; have hall_mem : ∀ p : F2 (m + 2) × ZMod 2, p ∈ allPairs ↔ p.1 ≠ 0 := by
    intro p; simp [allPairs]
  rcases hℋ.2 with ⟨S, hS, f, hℋ_eq⟩ | ⟨B, hB, hBc, hB_in⟩
  ·
    obtain ⟨B, hSB, hB, hBc⟩ := exists_extend_basis2 hS; let pref := S.toList.map (fun a => (a, f a))
    let mid := (B \ S).toList.map (fun a => (a, (0 : ZMod 2)))
    let head := pref ++ mid; let rest := (allPairs \ head.toFinset).toList; let hyps := head ++ rest; have hhead_sub : ∀ p ∈ head, p.1 ≠ 0 := by
      intro p hp; rcases lMA.mp hp with hp1 | hp2
      . obtain ⟨a, ha, rfl⟩ := lMM.mp hp1; exact fun h0 => zNmI hS (h0 ▸ mTL.mp ha)
      . obtain ⟨a, ha, rfl⟩ := lMM.mp hp2; exact fun h0 => zNmI hB (h0 ▸ (mSd.mp (mTL.mp ha)).1)
    have hhead_fst_nodup : (head.map Prod.fst).Nodup := by
      have heq : head.map Prod.fst = S.toList ++ (B \ S).toList := by
        simp [head, pref, mid, List.map_append, List.map_map, Function.comp_def]
      rw [heq]; refine List.nodup_append.mpr ⟨nTL S, nTL _, fun a ha b hb hab => ?_⟩
      subst hab; rw [mTL] at ha hb; exact (mSd.mp hb).2 ha
    have hhead_nodup : head.Nodup := List.Nodup.of_map Prod.fst hhead_fst_nodup; have hhead_len : head.length = m + 2 := by
      have hcard_disj : (B \ S).card + S.card = B.card := Finset.card_sdiff_add_card_eq_card hSB; simp [head, pref, mid, Finset.length_toList]; omega
    have hhNd : hyps.Nodup := by
      refine List.nodup_append.mpr ⟨hhead_nodup, nTL _, fun a ha b hb hab => ?_⟩
      subst hab; rw [mTL] at hb; exact (mSd.mp hb).2 (lMTF.mpr ha)
    have hhM : ∀ p, p ∈ hyps ↔ p.1 ≠ 0 := by
      intro p; simp only [hyps, lMA, rest, mTL, mSd, lMTF, hall_mem]; constructor
      . rintro (h | ⟨h, _⟩); exact hhead_sub p h; exact h
      . intro hp; by_cases hh : p ∈ head; exact Or.inl hh; exact Or.inr ⟨hp, hh⟩
    have hpref_take : hyps.take pref.length = pref := by
      simp [hyps, head, List.append_assoc]
    have hhead_take : hyps.take (m + 2) = head := by
      have h1 : hyps.take (m + 2) = hyps.take head.length := cAg (fun n => hyps.take n) hhead_len.symm
      rw [h1]; simp [hyps]
    have hhead_fst_finset : (head.map Prod.fst).toFinset = B := by
      have heq : head.map Prod.fst = S.toList ++ (B \ S).toList := by
        simp [head, pref, mid, List.map_append, List.map_map, Function.comp_def]
      rw [heq]; ext a; simp only [List.toFinset_append, mU, lMTF, mTL, mSd]; constructor
      . rintro (h | ⟨h, _⟩); exact hSB h; exact h
      . intro h; by_cases haS : a ∈ S; exact Or.inl haS; exact Or.inr ⟨h, haS⟩
    refine ⟨hyps, pref.length, by simp [hyps, head], by simp [hyps, hhead_len], hhNd, hhM, ?_, ?_, ?_⟩
    . intro p; rw [hpref_take]; simp only [pref, lMM, mTL, hℋ_eq, mI]; constructor
      . rintro ⟨a, haS, rfl⟩; exact ⟨fun h0 => zNmI hS (h0 ▸ haS), ⟨a, haS, rfl⟩⟩
      . rintro ⟨hp0, a, haS, heq⟩; have ha0 : a ≠ 0 := fun h0 => zNmI hS (h0 ▸ haS)
        obtain ⟨haeq, hfeq⟩ := (hypF2_eq_iff ha0 hp0 (f a) p.2).mp heq; exact ⟨a, haS, prE haeq hfeq⟩
    . rw [hhead_take, hhead_fst_finset]; exact hB
    . rw [hhead_take]; exact hhead_fst_nodup
  ·
    let f : F2 (m + 2) -> ZMod 2 := fun a => if h : a ∈ B then Classical.choose (hB_in a h) else 0
    have hf_in : ∀ a ∈ B, hypF2 a (f a) ∈ ℋ := fun a ha => by
      simp only [f, ha, ↓reduceDIte]; exact Classical.choose_spec (hB_in a ha)
    let l_B := B.toList.map (fun a => (a, f a))
    let l_Hrest := (allPairs.filter (fun p => hypF2 p.1 p.2 ∈ ℋ /\ p ∉ l_B.toFinset)).toList
    let l_rest := (allPairs.filter (fun p => hypF2 p.1 p.2 ∉ ℋ)).toList
    let pref := l_B ++ l_Hrest; let hyps := pref ++ l_rest; have hlB_fst_nodup : (l_B.map Prod.fst).Nodup := by
      have heq : l_B.map Prod.fst = B.toList := by simp [l_B, List.map_map, Function.comp_def]
      rw [heq]; exact nTL B
    have hlB_nodup : l_B.Nodup := List.Nodup.of_map Prod.fst hlB_fst_nodup; have hlB_len : l_B.length = m + 2 := by simp [l_B, Finset.length_toList, hBc]
    have hlB_in_H : ∀ p ∈ l_B, p.1 ≠ 0 /\ hypF2 p.1 p.2 ∈ ℋ := by
      intro p hp; obtain ⟨a, ha, rfl⟩ := lMM.mp hp; have haB := mTL.mp ha; exact ⟨fun h0 => zNmI hB (h0 ▸ haB), hf_in a haB⟩
    have hpref_nodup : pref.Nodup := by
      refine List.nodup_append.mpr ⟨hlB_nodup, nTL _, fun a ha b hb hab => ?_⟩
      subst hab; rw [mTL] at hb; exact (mF.mp hb).2.2 (lMTF.mpr ha)
    have hpref_mem : ∀ p, p ∈ pref ↔ p.1 ≠ 0 /\ hypF2 p.1 p.2 ∈ ℋ := by
      intro p; simp only [pref, lMA, l_Hrest, mTL, mF, hall_mem, lMTF]; constructor
      . rintro (h | ⟨h0, hH, _⟩); exact hlB_in_H p h; exact ⟨h0, hH⟩
      . rintro ⟨h0, hH⟩; by_cases hb : p ∈ l_B; exact Or.inl hb; exact Or.inr ⟨h0, hH, hb⟩
    have hhNd : hyps.Nodup := by
      refine List.nodup_append.mpr ⟨hpref_nodup, nTL _, fun a ha b hb hab => ?_⟩
      subst hab; rw [mTL] at hb; exact (mF.mp hb).2 ((hpref_mem a).mp ha).2
    have hhM : ∀ p, p ∈ hyps ↔ p.1 ≠ 0 := by
      intro p; simp only [hyps, lMA, hpref_mem, l_rest, mTL, mF, hall_mem]; constructor
      . rintro (⟨h0, _⟩ | ⟨h0, _⟩); exact h0; exact h0
      . intro h0; by_cases hH : hypF2 p.1 p.2 ∈ ℋ; exact Or.inl ⟨h0, hH⟩; exact Or.inr ⟨h0, hH⟩
    have hpref_take : hyps.take pref.length = pref := by simp [hyps]
    have hlB_take : hyps.take (m + 2) = l_B := by
      have h1 : hyps.take (m + 2) = hyps.take l_B.length := cAg (fun n => hyps.take n) hlB_len.symm
      rw [h1]; simp [hyps, pref, List.append_assoc]
    have hlB_fst_finset : (l_B.map Prod.fst).toFinset = B := by
      have heq : l_B.map Prod.fst = B.toList := by simp [l_B, List.map_map, Function.comp_def]
      rw [heq]; ext a; simp
    refine ⟨hyps, pref.length, by simp [hyps], by simp [hyps, pref, hlB_len], hhNd, hhM, ?_, ?_, ?_⟩
    . intro p; rw [hpref_take]; exact hpref_mem p
    . rw [hlB_take, hlB_fst_finset]; exact hB
    . rw [hlB_take]; exact hlB_fst_nodup
lemma shAGB (ℋ : FS (FS (F2 1))) (hℋ : GHS ℋ) : ∃ (F1 F₂ : List (FS (FS (F2 1)))), PSh 0 (F1 ++ F₂) ∧
      (∀ σ, σ ∈ F1 ++ F₂ ↔ MaxAF 1 σ) ∧
      (∀ σ, σ ∈ F1 ↔ MaxAF 1 σ /\ ∃ H ∈ ℋ, H ∈ σ) := by
  let a1 : F2 1 := fun _ => 1
  have ha1 : a1 ≠ 0 := fun h => by have := congrFun h 0; simp [a1] at this
  have hdir_eq : ∀ a : F2 1, a ≠ 0 -> a = a1 := fun a ha => by
    funext i; fin_cases i; rcases z2_cases (a 0) with h0 | h1
    . exfalso; apply ha; funext j; fin_cases j; exact h0
    . exact h1
  let allH : FS (FS (F2 1)) := {hypF2 a1 0, hypF2 a1 1}; have hℋ_sub : ℋ ⊆ allH := by
    intro H hH; obtain ⟨a, ha, b, rfl⟩ := hℋ.1 H hH; rw [hdir_eq a ha]; rcases z2_cases b with rfl | rfl <;> simp [allH]
  let xs := ℋ.toList ++ (allH \ ℋ).toList; have hxs_nodup : xs.Nodup := by
    refine List.nodup_append.mpr ⟨nTL ℋ, nTL _, fun a ha b hb hab => ?_⟩
    subst hab; rw [mTL] at ha hb; exact (mSd.mp hb).2 ha
  have hxs_mem : ∀ H, H ∈ xs ↔ H ∈ allH := by
    intro H; simp only [xs, lMA, mTL, mSd]; constructor
    . rintro (h | ⟨h, _⟩); exact hℋ_sub h; exact h
    . intro h; by_cases hH : H ∈ ℋ; exact Or.inl hH; exact Or.inr ⟨h, hH⟩
  have hallH_char : ∀ B : FS (F2 1), IsProperAffF2 B ↔ B ∈ allH := by
    intro B; constructor
    . intro hB; obtain ⟨a, ha, b, hsub⟩ := isAffF2_proper_subset_hypF2 hB.1 hB.2; have hcardH : (hypF2 a b).card = 1 := by rw [card_hypF2 ha b]; simp
      have hBpos : 1 ≤ B.card := fCP.mpr hB.1.1; have hEq : B = hypF2 a b := eqSC hsub (by omega)
      rw [hEq, hdir_eq a ha]; rcases z2_cases b with rfl | rfl <;> simp [allH]
    . intro hB; simp only [allH, mIn, mS] at hB; rcases hB with rfl | rfl <;> exact isProperAffF2_hypF2 ha1 _
  let F1 := ℋ.toList.map (fun H => ({H} : FS (FS (F2 1))))
  let F₂ := (allH \ ℋ).toList.map (fun H => ({H} : FS (FS (F2 1))))
  have hF_eq : F1 ++ F₂ = xs.map (fun H => ({H} : FS (FS (F2 1)))) := by
    simp [F1, F₂, xs, List.map_append]
  have hxs_len : 0 < xs.length := List.length_pos_of_mem ((hxs_mem (hypF2 a1 0)).mpr (by simp [allH]))
  have hshell : PSh 0 (F1 ++ F₂) := by
    rw [hF_eq]; refine ⟨by simp [List.ne_nil_iff_length_pos.mpr hxs_len], List.Nodup.map Finset.singleton_injective hxs_nodup, fun σ hσ => by obtain ⟨H, _, rfl⟩ := lMM.mp hσ; simp, fun j hj hjpos => ?_⟩
    have hjx : j < xs.length := by simpa using hj
    have hget : (xs.map (fun H => ({H} : FS (FS (F2 1)))))[j] = {xs[j]} := lGM _
    rw [hget]; have h0in : {xs[0]} ∈ (xs.map (fun H => ({H} : FS (FS (F2 1))))).take j := by
      rw [← List.map_take]; refine lMMO ?_; have h0lt : 0 < (xs.take j).length := by simp [List.length_take]; omega
      simpa [lGT] using lGEM h0lt
    have hmem_r : xs[j] ∈ rSet ((xs.map (fun H => ({H} : FS (FS (F2 1))))).take j) {xs[j]} := by
      simp only [rSet, mF, mS, true_and]; exact ⟨{xs[0]}, h0in, by simp⟩
    refine ⟨⟨xs[j], hmem_r⟩, fun τ hτ => ?_⟩
    rw [← List.map_take] at hτ; obtain ⟨H, hH_take, rfl⟩ := lMM.mp hτ; obtain ⟨i, hi_take, rfl⟩ := lMGE.mp hH_take; have hi_lt : i < j := ltLL hi_take (lTLl _ _); have hget_i : (xs.take j)[i] = xs[i] := lGT; rw [hget_i]; refine ⟨xs[j], hmem_r, ?_⟩; simp only [mS]; intro heq; have := (lNI hxs_nodup).mp heq; omega
  refine ⟨F1, F₂, hshell, ?_, ?_⟩
  . intro σ; rw [hF_eq, lMM]; constructor
    . rintro ⟨H, hH, rfl⟩; have hHp := (hallH_char H).mpr ((hxs_mem H).mp hH); exact ⟨fun B hB => (mS.mp hB) ▸ hHp, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; left; rfl, by simp⟩
    . intro hmax; obtain ⟨H, hH⟩ := fC1.mp hmax.2.2; rw [hH]; exact ⟨H, (hxs_mem H).mpr ((hallH_char H).mp (hmax.1 H (hH ▸ mSS H))), rfl⟩
  . intro σ; simp only [F1, lMM, mTL]; constructor
    . rintro ⟨H, hH, rfl⟩; have hHp := (hallH_char H).mpr (hℋ_sub hH); exact ⟨⟨fun B hB => (mS.mp hB) ▸ hHp, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; left; rfl, by simp⟩, H, hH, by simp⟩
    . rintro ⟨hmax, H, hH, hHin⟩; have hEq : σ = {H} := fEqS.mpr ⟨hHin, fun B hB =>
        Finset.card_le_one.mp (le_of_eq hmax.2.2) B hB H hHin⟩
      exact ⟨H, hH, hEq.symm⟩
lemma agLG {m : ℕ} {hyps : List (F2 (m + 2) × ZMod 2)}
    (hlen : m + 2 ≤ hyps.length)
    (hhead_indep : Indep2 ((hyps.take (m + 2)).map Prod.fst).toFinset)
    (hhead_nodup : ((hyps.take (m + 2)).map Prod.fst).Nodup)
    (hhyps_nz : ∀ p ∈ hyps, p.1 ≠ 0)
    (t : Fin hyps.length) (htpos : 0 < t.1)
    {i0 : Fin (m + 2)} (hi₀ : hyps[t.1].1 i0 = 1) :
    let a_t := hyps[t.1].1
    let b_t := hyps[t.1].2
    let prev := (hyps.take t.1).toFinset
    let ℋ_t : FS (FS (F2 (m + 1))) := (prev.filter (fun p => p.1 ≠ a_t)).image (fun p => hypF2 (qDir a_t i0 p.1) (p.2 + p.1 i0 * b_t))
    GHS ℋ_t /\ ℋ_t.Nonempty := by
  intro a_t b_t prev ℋ_t; have hmem_hyp : ∀ H ∈ ℋ_t, ∃ a : F2 (m + 1), a ≠ 0 /\ ∃ b : ZMod 2, H = hypF2 a b := by
    intro H hH; obtain ⟨p, hp, rfl⟩ := mI.mp hH; have hp_prev := (mF.mp hp).1; have hp_ne := (mF.mp hp).2; have hp_nz : p.1 ≠ 0 := hhyps_nz p (List.mem_of_mem_take (lMTF.mp hp_prev)); refine ⟨qDir a_t i0 p.1, ?_, p.2 + p.1 i0 * b_t, rfl⟩; intro h0; rcases (qDz hi₀ p.1).mp h0 with h1 | h2
    . exact hp_nz h1
    . exact hp_ne h2
  by_cases hlt : t.1 < m + 2
  . let S_prev : FS (F2 (m + 2)) := ((hyps.take t.1).map Prod.fst).toFinset; have htake_sub : hyps.take t.1 ⊆ hyps.take (m + 2) := fun p hp => by
      obtain ⟨k, hk, rfl⟩ := lMGE.mp hp; have hk_lt : k < t.1 := ltLL hk (lTLl _ _); rw [lGT, lMGE]; exact ⟨k, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
    have hS_sub_B : insert a_t S_prev ⊆ ((hyps.take (m + 2)).map Prod.fst).toFinset := by
      intro x hx; rcases mIn.mp hx with rfl | hxS
      . rw [lMTF, lMM]; refine ⟨hyps[t.1], ?_, rfl⟩; rw [lMGE]; exact ⟨t.1, by simp [List.length_take]; exact hlt, by simp [List.getElem_take]⟩
      . rw [lMTF, lMM] at hxS ⊢; obtain ⟨p, hp, rfl⟩ := hxS; exact ⟨p, htake_sub hp, rfl⟩
    have ha_t_not : a_t ∉ S_prev := by
      intro hmem; rw [lMTF, lMM] at hmem; obtain ⟨p, hp, hpeq⟩ := hmem; obtain ⟨k, hk, rfl⟩ := lMGE.mp hp; have hk_lt : k < t.1 := ltLL hk (lTLl _ _); have hk_m : k < ((hyps.take (m + 2)).map Prod.fst).length := by simp [List.length_take]; omega
      have ht_m : t.1 < ((hyps.take (m + 2)).map Prod.fst).length := by simp [List.length_take]; omega
      have heq : ((hyps.take (m + 2)).map Prod.fst)[k] = ((hyps.take (m + 2)).map Prod.fst)[t.1] := by
        simp only [lGM, lGT]; have h1 : (hyps.take t.1)[k] = hyps[k] := lGT; rw [← h1]; exact hpeq
      have := (lNI hhead_nodup).mp heq; omega
    have hq_ind := indep2_quotDir hi₀ ha_t_not (indep2_subset hS_sub_B hhead_indep); have hS_prev_inj_pair : ∀ p1 ∈ prev, ∀ p2 ∈ prev, p1.1 = p2.1 -> p1 = p2 := by
      intro p1 h1 p2 h2 heq; obtain ⟨k1, hk₁, rfl⟩ := lMGE.mp (lMTF.mp h1); obtain ⟨k2, hk₂, rfl⟩ := lMGE.mp (lMTF.mp h2); have hlt1 : k1 < t.1 := ltLL hk₁ (lTLl _ _); have hlt2 : k2 < t.1 := ltLL hk₂ (lTLl _ _); have hlen1 : k1 < ((hyps.take (m + 2)).map Prod.fst).length := by simp [List.length_take]; omega
      have hlen2 : k2 < ((hyps.take (m + 2)).map Prod.fst).length := by simp [List.length_take]; omega
      have heq' : ((hyps.take (m + 2)).map Prod.fst)[k1] = ((hyps.take (m + 2)).map Prod.fst)[k2] := by
        simp only [lGM, lGT]; simpa [lGT] using heq
      have hk12 : k1 = k2 := (lNI hhead_nodup).mp heq'; congr 1
    let S' := S_prev.image (qDir a_t i0); have hS'_ex : ∀ a' ∈ S', ∃ p ∈ prev, qDir a_t i0 p.1 = a' := fun a' ha' => by
      obtain ⟨a, haS, rfl⟩ := mI.mp ha'; rw [lMTF, lMM] at haS; obtain ⟨p, hp, rfl⟩ := haS; exact ⟨p, lMTF.mpr hp, rfl⟩
    let f' : F2 (m + 1) -> ZMod 2 := fun a' =>
      if h : a' ∈ S' then
        let p := Classical.choose (hS'_ex a' h)
        p.2 + p.1 i0 * b_t
      else 0
    have hℋ_eq : ℋ_t = S'.image (fun a' => hypF2 a' (f' a')) := by
      ext H; simp only [ℋ_t, mI, mF]; constructor
      . rintro ⟨p, ⟨hp_prev, _⟩, rfl⟩; have hpS : p.1 ∈ S_prev := lMTF.mpr (lMM.mpr ⟨p, lMTF.mp hp_prev, rfl⟩); have ha'S : qDir a_t i0 p.1 ∈ S' := mIM _ hpS; refine ⟨qDir a_t i0 p.1, ha'S, ?_⟩; simp only [f', ha'S, ↓reduceDIte]; set p' := Classical.choose (hS'_ex _ ha'S); have hp'_spec := Classical.choose_spec (hS'_ex _ ha'S); have hp'S : p'.1 ∈ S_prev := lMTF.mpr (lMM.mpr ⟨p', lMTF.mp hp'_spec.1, rfl⟩); have hdir_eq : p'.1 = p.1 := hq_ind.2 hp'S hpS hp'_spec.2; have hpeq : p' = p := hS_prev_inj_pair p' hp'_spec.1 p hp_prev hdir_eq; rw [hpeq]
      . rintro ⟨a', ha'S, rfl⟩; simp only [f', ha'S, ↓reduceDIte]; set p := Classical.choose (hS'_ex a' ha'S); have hp_spec := Classical.choose_spec (hS'_ex a' ha'S); have hp_ne : p.1 ≠ a_t := fun h => ha_t_not (h ▸ lMTF.mpr (lMM.mpr ⟨p, lMTF.mp hp_spec.1, rfl⟩))
        exact ⟨p, ⟨hp_spec.1, hp_ne⟩, by rw [hp_spec.2]⟩
    have hS'_ne : S'.Nonempty := by
      have h0lt : 0 < (hyps.take t.1).length := by simp [List.length_take]; omega
      have h0mem := lGEM h0lt; exact ⟨qDir a_t i0 (hyps.take t.1)[0].1, mIM _ (lMTF.mpr (lMMO h0mem))⟩
    refine ⟨⟨hmem_hyp, Or.inl ⟨S', hq_ind.1, f', hℋ_eq⟩⟩, ?_⟩; rw [hℋ_eq]; exact hS'_ne.image _
  . have hge : m + 2 ≤ t.1 := Nat.le_of_not_lt hlt; let B : FS (F2 (m + 2)) := ((hyps.take (m + 2)).map Prod.fst).toFinset; have hBc : B.card = m + 2 := by
      rw [List.toFinset_card_of_nodup hhead_nodup, lLM, lLT, Nat.min_eq_left hlen]
    obtain ⟨B', hB'sub, hB'ind, hB'c⟩ := exists_basis2_quotDir hi₀ hhead_indep hBc; have hB'_in : ∀ a' ∈ B', ∃ b' : ZMod 2, hypF2 a' b' ∈ ℋ_t := by
      intro a' ha'; obtain ⟨a, ha_filt, rfl⟩ := mI.mp (hB'sub ha'); have haB := (mF.mp ha_filt).1; have hane := (mF.mp ha_filt).2; rw [lMTF, lMM] at haB; obtain ⟨p, hp_head, rfl⟩ := haB; obtain ⟨k, hk, rfl⟩ := lMGE.mp hp_head; have hk_lt : k < m + 2 := ltLL hk (lTLl _ _); have hp_prev : (hyps.take (m + 2))[k] ∈ prev := by
        rw [lGT, lMTF, lMGE]; exact ⟨k, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
      refine ⟨(hyps.take (m + 2))[k].2 + (hyps.take (m + 2))[k].1 i0 * b_t, mI.mpr ⟨_, mF.mpr ⟨hp_prev, hane⟩, rfl⟩⟩
    have hB'_ne : B'.Nonempty := fCP.mp (by omega)
    obtain ⟨a', ha'⟩ := hB'_ne; obtain ⟨b', hb'⟩ := hB'_in a' ha'; exact ⟨⟨hmem_hyp, Or.inr ⟨B', hB'ind, hB'c, hB'_in⟩⟩, ⟨hypF2 a' b', hb'⟩⟩
lemma agEI {m : ℕ}
    {at_v ai_v : F2 (m + 2)} {bt bi : ZMod 2} {i0 : Fin (m + 2)}
    (hi₀ : at_v i0 = 1) (hai : ai_v ≠ 0) (hne_dir : ai_v ≠ at_v)
    {σ τ : FS (FS (F2 (m + 2)))}
    (hsSb : ∀ U ∈ σ, IsAffF2 U /\ U ⊆ hypF2 at_v bt /\ U ≠ hypF2 at_v bt)
    (hsCh : ChF σ)
    (hτ_sub : ∀ U ∈ τ, U ⊆ hypF2 ai_v bi) :
    let a' := qDir at_v i0 ai_v
    let b' := bi + ai_v i0 * bt
    ∃ τ' : FS (FS (F2 (m + 1))), MaxAF (m + 1) τ' /\ hypF2 a' b' ∈ τ' ∧
      τ ∩ σ ⊆ τ'.image (Finset.image (hypLift at_v bt i0)) := by
  intro a' b'; have ha'_nz : a' ≠ 0 := fun h0 => by
    rcases (qDz hi₀ ai_v).mp h0 with h1 | h2
    . exact hai h1
    . exact hne_dir h2
  let liftF : FS (F2 (m + 1)) -> FS (F2 (m + 2)) := Finset.image (hypLift at_v bt i0); let C_m := (τ ∩ σ).image (Finset.image (hypProj i0)); have hlift_proj : ∀ U ∈ τ ∩ σ, liftF (U.image (hypProj i0)) = U := by
    intro U hU; have hUσ := (mIt.mp hU).2; ext x; simp only [liftF, mI]; constructor
    . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; have hzH : dot2 at_v z = bt := (mF.mp ((hsSb U hUσ).2.1 hz)).2; rwa [hLhP hi₀ hzH]
    . intro hx; have hxH : dot2 at_v x = bt := (mF.mp ((hsSb U hUσ).2.1 hx)).2; exact ⟨hypProj i0 x, ⟨x, hx, rfl⟩, hLhP hi₀ hxH⟩
  have hCm_sub : ∀ V ∈ C_m, IsProperAffF2 V /\ V ⊆ hypF2 a' b' := by
    intro V hV; obtain ⟨U, hU, rfl⟩ := mI.mp hV; have hUτ := (mIt.mp hU).1; have hUσ := (mIt.mp hU).2; refine ⟨⟨isAffF2_image_hypProj _ (hsSb U hUσ).1, fun huniv => (hsSb U hUσ).2.2 ?_⟩, ?_⟩
    . rw [← hlift_proj U hU, huniv]; exact hypLift_image_univ _ hi₀
    . intro y hy; obtain ⟨x, hxU, rfl⟩ := mI.mp hy; have hxt : dot2 at_v x = bt := (mF.mp ((hsSb U hUσ).2.1 hxU)).2; have hxi : dot2 ai_v x = bi := (mF.mp ((hτ_sub U hUτ) hxU)).2; simp only [hypF2, mF, mUv, true_and, a', b']; have h := dot2_hypLift_other at_v ai_v bt i0 (hypProj i0 x); rw [hLhP hi₀ hxt, hxi] at h; have h2 := cAg (· + ai_v i0 * bt) h; rw [add_comm (ai_v i0 * bt), add_assoc, z2_add_self, add_zero] at h2; exact h2.symm
  have hCm_ch : ChF C_m := by
    intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 (mIt.mp hA₀).2 B0 (mIt.mp hB₀).2 with h | h
    . left; exact iSI h
    . right; exact iSI h
  obtain ⟨τ', hτ'_max, hH'_in, hCm_sub_τ'⟩ := exMAF (m + 1) (by omega) a' ha'_nz b' C_m hCm_sub hCm_ch
  refine ⟨τ', hτ'_max, hH'_in, fun U hU => ?_⟩
  exact mI.mpr ⟨U.image (hypProj i0), hCm_sub_τ' (mIM _ hU), hlift_proj U hU⟩
theorem shAGS : ∀ (d : ℕ), 1 ≤ d →
    ∀ (ℋ : FS (FS (F2 d))), GHS ℋ →
    ∃ (F1 F₂ : List (FS (FS (F2 d)))), PSh (d - 1) (F1 ++ F₂) ∧
      (∀ σ, σ ∈ F1 ++ F₂ ↔ MaxAF d σ) ∧
      (∀ σ, σ ∈ F1 ↔ MaxAF d σ /\ ∃ H ∈ ℋ, H ∈ σ) := by
  intro d; induction d with
  | zero => intro h; omega
  | succ m' ih =>
    intro _ ℋ hℋ; cases m' with
    | zero => exact shAGB ℋ hℋ
    | succ m =>
      obtain ⟨hyps, m_pref, hm_le, hlen_m2, hhNd, hhM, hhyps_pref_mem, hhead_indep, hhead_nodup⟩ := agHO hℋ; set N := hyps.length; have hN : 0 < N := by omega
      have hhyps_nz : ∀ p ∈ hyps, p.1 ≠ 0 := fun p hp => (hhM p).mp hp
      have ht_nz : ∀ t : Fin N, hyps[t.1].1 ≠ 0 := fun t => hhyps_nz hyps[t.1] (lGEM t.2)
      let i0_of : Fin N -> Fin (m + 2) := fun t => Classical.choose (exists_coord_one (ht_nz t))
      have hi0_spec : ∀ t : Fin N, hyps[t.1].1 (i0_of t) = 1 := fun t => Classical.choose_spec (exists_coord_one (ht_nz t))
      let liftF : Fin N -> FS (F2 (m + 1)) -> FS (F2 (m + 2)) := fun t => Finset.image (hypLift hyps[t.1].1 hyps[t.1].2 (i0_of t))
      have hliftF_inj : ∀ t : Fin N, fInj (liftF t) := fun t => fImI (hypLift_inj _ _ _)
      let prev_h : Fin N -> FS (F2 (m + 2) × ZMod 2) := fun t => (hyps.take t.1).toFinset
      let ℋ_link : Fin N -> FS (FS (F2 (m + 1))) := fun t =>
        if t.1 = 0 then ∅
        else ((prev_h t).filter (fun p => p.1 ≠ hyps[t.1].1)).image
          (fun p => hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2))
      have hℋ_link_good : ∀ t : Fin N, GHS (ℋ_link t) := by
        intro t; by_cases ht0 : t.1 = 0
        . simp only [ℋ_link, ht0, ↓reduceIte]; refine ⟨by simp, Or.inl ⟨∅, fun T hT hne => absurd (Finset.subset_empty.mp hT) hne.ne_empty, fun _ => 0, by simp⟩⟩
        . simp only [ℋ_link, ht0, ↓reduceIte]; exact (agLG hlen_m2 hhead_indep hhead_nodup hhyps_nz t (Nat.pos_of_ne_zero ht0) (hi0_spec t)).1
      have hIH_ex : ∀ t : Fin N, ∃ (G1 G2 : List (FS (FS (F2 (m + 1))))), PSh m (G1 ++ G2) ∧
            (∀ σ, σ ∈ G1 ++ G2 ↔ MaxAF (m + 1) σ) ∧
            (∀ σ, σ ∈ G1 ↔ MaxAF (m + 1) σ /\ ∃ H ∈ ℋ_link t, H ∈ σ) :=
        fun t => ih (by omega) (ℋ_link t) (hℋ_link_good t)
      let G1_of : Fin N -> List (FS (FS (F2 (m + 1)))) := fun t => Classical.choose (hIH_ex t)
      let G2_of : Fin N -> List (FS (FS (F2 (m + 1)))) := fun t => Classical.choose (Classical.choose_spec (hIH_ex t))
      have hGS : ∀ t : Fin N, PSh m (G1_of t ++ G2_of t) ∧
          (∀ σ, σ ∈ G1_of t ++ G2_of t ↔ MaxAF (m + 1) σ) ∧
          (∀ σ, σ ∈ G1_of t ↔ MaxAF (m + 1) σ /\ ∃ H ∈ ℋ_link t, H ∈ σ) :=
        fun t => Classical.choose_spec (Classical.choose_spec (hIH_ex t))
      let L1 : Fin N -> List (FS (FS (F2 (m + 2)))) := fun t => (G1_of t).map (Finset.image (liftF t))
      let L2 : Fin N -> List (FS (FS (F2 (m + 2)))) := fun t => (G2_of t).map (Finset.image (liftF t))
      let b : Fin N -> FS (F2 (m + 2)) := fun t => hypF2 hyps[t.1].1 hyps[t.1].2
      have hb_inj : fInj b := fun t1 t2 h => by
        obtain ⟨h1, h2⟩ := (hypF2_eq_iff (ht_nz t1) (ht_nz t2) _ _).mp h; have hpeq : hyps[t1.1] = hyps[t2.1] := prE h1 h2; exact Fin.ext ((lNI hhNd).mp hpeq)
      have hL_map : ∀ t : Fin N, L1 t ++ L2 t = (G1_of t ++ G2_of t).map (Finset.image (liftF t)) := fun t => by simp [L1, L2, List.map_append]
      have hLsh : ∀ t : Fin N, PSh m (L1 t ++ L2 t) := fun t => by
        rw [hL_map t]; exact (mapS (hGS t).1 (liftF t) (fun _ _ _ _ x _ y _ h => hliftF_inj t h)).1
      have hdisj : ∀ (t i : Fin N) (σ : FS (FS (F2 (m + 2)))), σ ∈ L1 t ++ L2 t -> b i ∉ σ := by
        intro t i σ hσ hmem; rw [hL_map t] at hσ; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; obtain ⟨U, hU, heq⟩ := mI.mp hmem; have hmax := ((hGS t).2.1 τ).mp hτ; have hc := cAg Finset.card heq; rw [cII _ (hypLift_inj _ _ _), card_hypF2 (ht_nz i)] at hc; have huniv : U = Finset.univ := Finset.eq_univ_of_card U (by
          rw [hc, Fintype.card_fun, Fintype.card_fin, ZMod.card])
        exact (hmax.1 U hU).2 huniv
      have hLm : ∀ (t : Fin N) (σ : FS (FS (F2 (m + 2)))), σ ∈ L1 t ++ L2 t ↔ (∀ U ∈ σ, IsProperAffF2 U /\ U ⊆ b t /\ U ≠ b t) /\ ChF σ /\ σ.card = m + 1 := by
        intro t σ; rw [hL_map t, lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := ((hGS t).2.1 τ).mp hτ; refine ⟨fun U hU => ?_, ?_, by rw [cII _ (hliftF_inj t), hmax.2.2]⟩
          . obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hsub : liftF t U' ⊆ b t := fun x hx => by
              obtain ⟨y, _, rfl⟩ := mI.mp hx; exact hypLift_mem_hypF2 _ (hi0_spec t) y
            have hne : liftF t U' ≠ b t := fun heq => by
              have hc := cAg Finset.card heq; rw [cII _ (hypLift_inj _ _ _), card_hypF2 (ht_nz t)] at hc; exact (hmax.1 U' hU').2 (Finset.eq_univ_of_card U' (by rw [hc, Fintype.card_fun, Fintype.card_fin, ZMod.card]))
            exact ⟨⟨isAffF2_image_hypLift _ _ _ (hmax.1 U' hU').1, fun huniv => (isProperAffF2_hypF2 (ht_nz t) _).2 (sAsy (Finset.subset_univ _) (huniv ▸ hsub))⟩, hsub, hne⟩
          . intro A hA B hB; obtain ⟨A', hA', rfl⟩ := mI.mp hA; obtain ⟨B', hB', rfl⟩ := mI.mp hB; rcases hmax.2.1 A' hA' B' hB' with h | h
            . left; exact iSI h
            . right; exact iSI h
        . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (Finset.image (hypProj (i0_of t))); have hlift_proj : ∀ U ∈ σ, liftF t (U.image (hypProj (i0_of t))) = U := by
            intro U hU; ext x; simp only [liftF, mI]; constructor
            . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; have hzH : dot2 hyps[t.1].1 z = hyps[t.1].2 := (mF.mp ((hsSb U hU).2.1 hz)).2; rwa [hLhP (hi0_spec t) hzH]
            . intro hx; have hxH : dot2 hyps[t.1].1 x = hyps[t.1].2 := (mF.mp ((hsSb U hU).2.1 hx)).2; exact ⟨hypProj (i0_of t) x, ⟨x, hx, rfl⟩, hLhP (hi0_spec t) hxH⟩
          have htIm : τ.image (liftF t) = σ := by
            ext U; simp only [τ, mI]; constructor
            . rintro ⟨V, ⟨U0, hU₀, rfl⟩, rfl⟩; rwa [hlift_proj U0 hU₀]
            . intro hU; exact ⟨U.image (hypProj (i0_of t)), ⟨U, hU, rfl⟩, hlift_proj U hU⟩
          refine ⟨τ, ((hGS t).2.1 τ).mpr ⟨?_, ?_, ?_⟩, htIm⟩
          . intro V hV; obtain ⟨U, hU, rfl⟩ := mI.mp hV; refine ⟨isAffF2_image_hypProj _ (hsSb U hU).1.1, fun huniv => (hsSb U hU).2.2 ?_⟩
            rw [← hlift_proj U hU, huniv]; exact hypLift_image_univ _ (hi0_spec t)
          . intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; exact iSI h
            . right; exact iSI h
          . have hc := cAg Finset.card htIm; rwa [cII _ (hliftF_inj t), hsCd] at hc
      have hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [] := by
        intro t htpos; have hne : (ℋ_link t).Nonempty := by
          simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact (agLG hlen_m2 hhead_indep hhead_nodup hhyps_nz t htpos (hi0_spec t)).2
        obtain ⟨H, hH⟩ := hne; obtain ⟨a', ha', b', rfl⟩ := (hℋ_link_good t).1 H hH; obtain ⟨τ, hτ_max, hH_in, _⟩ := exMAF (m + 1) (by omega) a' ha' b' ∅ (by simp) (by simp [ChF])
        have hτ_G1 : τ ∈ G1_of t := ((hGS t).2.2 τ).mpr ⟨hτ_max, hypF2 a' b', hH, hH_in⟩; exact lNNm (lMMO hτ_G1)
      have hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i := by
        intro t htpos σ hσ; obtain ⟨τ, hτ_G1, rfl⟩ := lMM.mp hσ; obtain ⟨hτ_max, H, hH_link, hH_in⟩ := ((hGS t).2.2 τ).mp hτ_G1; simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte, mI, mF] at hH_link; obtain ⟨p, ⟨hp_prev, hp_ne⟩, rfl⟩ := hH_link; obtain ⟨idx, hidx, hp_eq⟩ := lMGE.mp (lMTF.mp hp_prev); have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); have hidx_N : idx < N := lt_trans hidx_lt t.2; let i : Fin N := ⟨idx, hidx_N⟩; have hpi : hyps[i.1] = p := by rw [← hp_eq, lGT]
        have hσ_t := (hLm t _).mp (lMAL _ (lMMO hτ_G1)); refine ⟨i, hidx_lt, (hLm i _).mpr ⟨fun U hU => ?_, hσ_t.2.1, hσ_t.2.2⟩⟩
        obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hU'_sub : U' ⊆ hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2) := by
          obtain ⟨a', ha', b', _, htop_all⟩ := (aF2M (by omega) hτ_max.1 hτ_max.2.1).2 hτ_max.2.2
          have hH_nz : qDir hyps[t.1].1 (i0_of t) p.1 ≠ 0 := fun h0 => by
            rcases (qDz (hi0_spec t) p.1).mp h0 with h1 | h2
            . exact (ht_nz i) (hpi ▸ h1)
            . exact hp_ne h2
          have hEqH : hypF2 a' b' = hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2) := (eqSC (htop_all _ hH_in) (by rw [card_hypF2 ha', card_hypF2 hH_nz])).symm
          exact hEqH ▸ htop_all U' hU'
        have hlift_sub_bi : liftF t U' ⊆ b i := by
          have h1 : liftF t U' ⊆ liftF t (hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2)) := iSI hU'_sub; rw [show liftF t (hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2)) = b t ∩ b i by
              simp only [liftF, b, hpi]; exact hypLift_image_hypF2 hyps[t.1].2 (hi0_spec t) p.1 p.2] at h1
          exact h1.trans Finset.inter_subset_right
        exact ⟨(hσ_t.1 _ hU).1, hlift_sub_bi, fun heq => hdisj t i _ (lMAL _ (lMMO hτ_G1)) (heq ▸ hU)⟩
      have hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 →
          ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ' := by
        intro t htpos σ hσ i hit τ hτ; by_cases hne : (τ ∩ σ).Nonempty
        . have hσ_t := (hLm t σ).mp (lMAR _ hσ); have hτ_i := (hLm i τ).mp hτ; obtain ⟨U0, hU₀⟩ := hne; have hU₀τ := (mIt.mp hU₀).1; have hU₀σ := (mIt.mp hU₀).2; obtain ⟨x0, hx₀⟩ := (hσ_t.1 U0 hU₀σ).1.1.1; have hne_dir : hyps[i.1].1 ≠ hyps[t.1].1 := by
            intro hdir; have hbi : dot2 hyps[i.1].1 x0 = hyps[i.1].2 := (mF.mp ((hτ_i.1 U0 hU₀τ).2.1 hx₀)).2; have hbt : dot2 hyps[t.1].1 x0 = hyps[t.1].2 := (mF.mp ((hσ_t.1 U0 hU₀σ).2.1 hx₀)).2; have hbr : hyps[i.1].2 = hyps[t.1].2 := by rw [← hbi, hdir, hbt]
            have hpeq : hyps[i.1] = hyps[t.1] := prE hdir hbr; have := (lNI hhNd).mp hpeq; omega
          have hi_prev : hyps[i.1] ∈ prev_h t := by
            simp only [prev_h, lMTF, lMGE]; exact ⟨i.1, by simp [List.length_take]; exact ⟨hit, i.2⟩, by simp [List.getElem_take]⟩
          have hH'_link : hypF2 (qDir hyps[t.1].1 (i0_of t) hyps[i.1].1)
              (hyps[i.1].2 + hyps[i.1].1 (i0_of t) * hyps[t.1].2) ∈ ℋ_link t := by
            simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact mI.mpr ⟨hyps[i.1], mF.mpr ⟨hi_prev, hne_dir⟩, rfl⟩
          obtain ⟨τ', hτ'_max, hH'_in, hsub⟩ := agEI (hi0_spec t) (ht_nz i) hne_dir
              (fun U hU => ⟨(hσ_t.1 U hU).1.1, (hσ_t.1 U hU).2.1, (hσ_t.1 U hU).2.2⟩)
              hσ_t.2.1 (fun U hU => (hτ_i.1 U hU).2.1)
          have hτ'_G1 : τ' ∈ G1_of t := ((hGS t).2.2 τ').mpr ⟨hτ'_max, _, hH'_link, hH'_in⟩; exact ⟨τ'.image (liftF t), lMMO hτ'_G1, hsub⟩
        . rw [fNNE] at hne; obtain ⟨σ', hσ'⟩ := lEMn (L1 t) (hL1n t htpos); exact ⟨σ', hσ', by rw [hne]; exact eSb _⟩
      have hcc := coneS (r := m + 1) hN b hb_inj L1 L2 hLsh (by omega : 1 ≤ m + 1)
        hdisj hL1n hL1p hL2c
      let block : Fin N -> List (FS (FS (F2 (m + 2)))) := fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)
      let F_all := (List.finRange N).flatMap block; let F1 := ((List.finRange N).take m_pref).flatMap block; let F₂ := ((List.finRange N).drop m_pref).flatMap block; have hF_split : F1 ++ F₂ = F_all := by
        simp only [F1, F₂, F_all, <- List.flatMap_append, List.take_append_drop]
      have hFall_mem : ∀ σ, σ ∈ F_all ↔ MaxAF (m + 2) σ := by
        intro σ; simp only [F_all, lMFM, lMFR, true_and, block, lMM]; constructor
        . rintro ⟨t, σ₀, hσ₀, rfl⟩; have hσ₀' := (hLm t σ₀).mp hσ₀; have hb_not : b t ∉ σ₀ := hdisj t t σ₀ hσ₀; refine ⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cIn hb_not, hσ₀'.2.2]⟩
          . rcases mIn.mp hU with rfl | hU0
            . exact isProperAffF2_hypF2 (ht_nz t) _
            . exact (hσ₀'.1 U hU0).1
          . rcases mIn.mp hA with rfl | hA0 <;> rcases mIn.mp hB with rfl | hB0
            . left; exact sRfl
            . right; exact (hσ₀'.1 B hB0).2.1
            . left; exact (hσ₀'.1 A hA0).2.1
            . exact hσ₀'.2.1 A hA0 B hB0
        . intro hmax; obtain ⟨a, ha, r, hH_in, hH_all⟩ := (aF2M (by omega) hmax.1 hmax.2.1).2 hmax.2.2
          obtain ⟨idx, hidx, hget⟩ := lMGE.mp ((hhM (a, r)).mpr ha); let t : Fin N := ⟨idx, hidx⟩; have hbt : b t = hypF2 a r := by simp [b, t, hget]
          refine ⟨t, σ.erase (b t), (hLm t _).mpr ?_, iEr (hbt ▸ hH_in)⟩; refine ⟨fun U hU => ⟨hmax.1 U (mEr hU), hbt.symm ▸ hH_all U (mEr hU), nEr hU⟩, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr (hbt ▸ hH_in), hmax.2.2]; omega⟩
      refine ⟨F1, F₂, hF_split ▸ hcc.1, fun σ => hF_split ▸ hFall_mem σ, ?_⟩
      intro σ; simp only [F1, lMFM, block, lMM]; constructor
      . rintro ⟨t, ht_take, σ₀, hσ₀, rfl⟩; have hmax := (hFall_mem _).mp (lMFM.mpr ⟨t, lMFR t, lMMO hσ₀⟩); have ht_lt : t.1 < m_pref := by
          obtain ⟨idx, hidx, hget⟩ := lMGE.mp ht_take; have hidx_lt : idx < m_pref := ltLL hidx (lTLl _ _); have hidx_N : idx < N := ltLL hidx_lt hm_le; have ht_eq : t = ⟨idx, hidx_N⟩ := by rw [← hget]; simp [List.getElem_take, List.getElem_finRange]
          rw [ht_eq]; exact hidx_lt
        have hbt_H : b t ∈ ℋ := by
          have hp_take : hyps[t.1] ∈ hyps.take m_pref := by
            rw [lMGE]; exact ⟨t.1, by simp [List.length_take]; exact ⟨ht_lt, t.2⟩, by simp [List.getElem_take]⟩
          exact ((hhyps_pref_mem _).mp hp_take).2
        exact ⟨hmax, b t, hbt_H, mInS _ _⟩
      . rintro ⟨hmax, H, hH, hH_in⟩; obtain ⟨a, ha, r, rfl⟩ := hℋ.1 H hH; have hp_take : (a, r) ∈ hyps.take m_pref := (hhyps_pref_mem (a, r)).mpr ⟨ha, hH⟩; obtain ⟨idx, hidx_pref, hget⟩ := lMGE.mp hp_take; have hidx_lt : idx < m_pref := ltLL hidx_pref (lTLl _ _); have hidx_N : idx < N := ltLL hidx_lt hm_le; let t : Fin N := ⟨idx, hidx_N⟩; have hpt_eq : hyps[t.1] = (a, r) := by
          have h1 : (hyps.take m_pref)[idx] = hyps[idx] := lGT; exact h1.symm.trans hget
        have hbt : b t = hypF2 a r := by simp [b, hpt_eq]
        have hH_all : ∀ U ∈ σ, U ⊆ hypF2 a r := by
          obtain ⟨a', ha', r', _, htop_all⟩ := (aF2M (by omega) hmax.1 hmax.2.1).2 hmax.2.2
          have hEq : hypF2 a' r' = hypF2 a r := (eqSC (htop_all _ hH_in) (by rw [card_hypF2 ha', card_hypF2 ha])).symm
          exact hEq ▸ htop_all
        have hσ₀ : σ.erase (b t) ∈ L1 t ++ L2 t := (hLm t _).mpr ⟨fun U hU =>
          ⟨hmax.1 U (mEr hU), hbt.symm ▸ hH_all U (mEr hU), nEr hU⟩,
          fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB),
          by rw [cEr (hbt ▸ hH_in), hmax.2.2]; omega⟩
        refine ⟨t, ?_, σ.erase (b t), hσ₀, iEr (hbt ▸ hH_in)⟩; rw [lMGE]; exact ⟨idx, by simp [List.length_take]; exact ⟨hidx_lt, hidx_N⟩, by simp [List.getElem_take, List.getElem_finRange, t]⟩
lemma pAHO (m' : ℕ) : ∃ hyps : List (F2 (m' + 2) × ZMod 2), m' + 2 ≤ hyps.length ∧
      hyps.Nodup ∧
      (∀ p, p ∈ hyps ↔ p.1 ≠ 0 /\ p.2 = 1) ∧
      Indep2 ((hyps.take (m' + 2)).map Prod.fst).toFinset ∧
      ((hyps.take (m' + 2)).map Prod.fst).Nodup := by
  let B_std : FS (F2 (m' + 2)) := Finset.univ.image (fun i : Fin (m' + 2) => (Pi.single i (1 : ZMod 2) : F2 (m' + 2)))
  have hBstd := std_basis2_indep (m' + 2); let allNz : FS (F2 (m' + 2)) := Finset.univ.erase 0; let dirs : List (F2 (m' + 2)) := B_std.toList ++ (allNz \ B_std).toList; let hyps : List (F2 (m' + 2) × ZMod 2) := dirs.map (fun a => (a, (1 : ZMod 2)))
  have hdirs_nodup : dirs.Nodup := by
    refine List.nodup_append.mpr ⟨nTL _, nTL _, fun a ha b hb hab => ?_⟩
    subst hab; rw [mTL] at ha hb; exact (mSd.mp hb).2 ha
  have hdirs_mem : ∀ a, a ∈ dirs ↔ a ≠ 0 := by
    intro a; simp only [dirs, lMA, mTL, mSd, allNz, mE, mUv, and_true]; constructor
    . rintro (h | ⟨h, _⟩); exact fun h0 => zNmI hBstd.1 (h0 ▸ h); exact h
    . intro h; by_cases hB : a ∈ B_std; exact Or.inl hB; exact Or.inr ⟨h, hB⟩
  have hB_len : B_std.toList.length = m' + 2 := by rw [lTL, hBstd.2]
  have htake_fst : (hyps.take (m' + 2)).map Prod.fst = B_std.toList := by
    have h1 : hyps.take (m' + 2) = B_std.toList.map (fun a => (a, (1 : ZMod 2))) := by
      simp [hyps, dirs, List.map_append, hB_len]
    rw [h1, List.map_map]; simp [Function.comp_def]
  refine ⟨hyps, by simp [hyps, dirs, hB_len], List.Nodup.map (fun a b h => by simpa using h) hdirs_nodup, ?_, ?_, ?_⟩
  . intro p; simp only [hyps, lMM, hdirs_mem]; constructor
    . rintro ⟨a, ha, rfl⟩; exact ⟨ha, rfl⟩
    . rintro ⟨h1, h2⟩; exact ⟨p.1, h1, prE rfl h2.symm⟩
  . rw [htake_fst]; simpa using hBstd.1
  . rw [htake_fst]; exact nTL B_std
theorem shPAS (d : ℕ) (hd : 1 ≤ d) : ∃ F : List (FS (FS (F2 d))), PSh (d - 1) F /\ ∀ σ, σ ∈ F ↔ IsMaxPunctAffF2Chain d σ := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      let a1 : F2 1 := fun _ => 1
      have ha1 : a1 ≠ 0 := fun h => by have := congrFun h 0; simp [a1] at this
      have hdir_eq : ∀ a : F2 1, a ≠ 0 -> a = a1 := fun a ha => by
        funext i; fin_cases i; rcases z2_cases (a 0) with h0 | h1
        . exfalso; apply ha; funext j; fin_cases j; exact h0
        . exact h1
      refine ⟨[{hypF2 a1 1}], ⟨by simp, by simp, fun σ hσ => by simp at hσ; rw [hσ]; simp, fun j hj hjpos => by simp at hj; omega⟩, fun σ => ?_⟩
      simp only [List.mem_singleton]; constructor
      . rintro rfl; exact ⟨fun B hB => (mS.mp hB) ▸ isPunctAffF2_hypF2_one ha1, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; left; rfl, by simp⟩
      . intro hmax; obtain ⟨a, ha, hH_in, _⟩ := (pAF2M (by omega) hmax.1 hmax.2.1).2 hmax.2.2
        rw [hdir_eq a ha] at hH_in; exact fEqS.mpr ⟨hH_in, fun B hB =>
          Finset.card_le_one.mp (le_of_eq hmax.2.2) B hB _ hH_in⟩
    | succ m' =>
      obtain ⟨hyps, hlen_m2, hhNd, hhM, hhead_indep, hhead_nodup⟩ := pAHO m'; have hhyps_nz : ∀ p ∈ hyps, p.1 ≠ 0 := fun p hp => ((hhM p).mp hp).1
      set N := hyps.length; have hN : 0 < N := by omega
      have ht_nz : ∀ t : Fin N, hyps[t.1].1 ≠ 0 := fun t => hhyps_nz hyps[t.1] (lGEM t.2)
      have ht_rhs : ∀ t : Fin N, hyps[t.1].2 = 1 := fun t => ((hhM hyps[t.1]).mp (lGEM t.2)).2
      let i0_of : Fin N -> Fin (m' + 2) := fun t => Classical.choose (exists_coord_one (ht_nz t))
      have hi0_spec : ∀ t : Fin N, hyps[t.1].1 (i0_of t) = 1 := fun t => Classical.choose_spec (exists_coord_one (ht_nz t))
      let liftF : Fin N -> FS (F2 (m' + 1)) -> FS (F2 (m' + 2)) := fun t => Finset.image (hypLift hyps[t.1].1 hyps[t.1].2 (i0_of t))
      have hliftF_inj : ∀ t : Fin N, fInj (liftF t) := fun t => fImI (hypLift_inj _ _ _)
      let prev_h : Fin N -> FS (F2 (m' + 2) × ZMod 2) := fun t => (hyps.take t.1).toFinset
      let ℋ_link : Fin N -> FS (FS (F2 (m' + 1))) := fun t =>
        if t.1 = 0 then ∅
        else ((prev_h t).filter (fun p => p.1 ≠ hyps[t.1].1)).image
          (fun p => hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2))
      have hℋ_link_good : ∀ t : Fin N, GHS (ℋ_link t) := by
        intro t; by_cases ht0 : t.1 = 0
        . simp only [ℋ_link, ht0, ↓reduceIte]; exact ⟨by simp, Or.inl ⟨∅, fun T hT hne => absurd (Finset.subset_empty.mp hT) hne.ne_empty, fun _ => 0, by simp⟩⟩
        . simp only [ℋ_link, ht0, ↓reduceIte]; exact (agLG hlen_m2 hhead_indep hhead_nodup hhyps_nz t (Nat.pos_of_ne_zero ht0) (hi0_spec t)).1
      have hIH_ex : ∀ t : Fin N, ∃ (G1 G2 : List (FS (FS (F2 (m' + 1))))), PSh m' (G1 ++ G2) ∧
            (∀ σ, σ ∈ G1 ++ G2 ↔ MaxAF (m' + 1) σ) ∧
            (∀ σ, σ ∈ G1 ↔ MaxAF (m' + 1) σ /\ ∃ H ∈ ℋ_link t, H ∈ σ) :=
        fun t => shAGS (m' + 1) (by omega) (ℋ_link t) (hℋ_link_good t)
      let G1_of : Fin N -> List (FS (FS (F2 (m' + 1)))) := fun t => Classical.choose (hIH_ex t)
      let G2_of : Fin N -> List (FS (FS (F2 (m' + 1)))) := fun t => Classical.choose (Classical.choose_spec (hIH_ex t))
      have hGS : ∀ t : Fin N, PSh m' (G1_of t ++ G2_of t) ∧
          (∀ σ, σ ∈ G1_of t ++ G2_of t ↔ MaxAF (m' + 1) σ) ∧
          (∀ σ, σ ∈ G1_of t ↔ MaxAF (m' + 1) σ /\ ∃ H ∈ ℋ_link t, H ∈ σ) :=
        fun t => Classical.choose_spec (Classical.choose_spec (hIH_ex t))
      let L1 : Fin N -> List (FS (FS (F2 (m' + 2)))) := fun t => (G1_of t).map (Finset.image (liftF t))
      let L2 : Fin N -> List (FS (FS (F2 (m' + 2)))) := fun t => (G2_of t).map (Finset.image (liftF t))
      let b : Fin N -> FS (F2 (m' + 2)) := fun t => hypF2 hyps[t.1].1 hyps[t.1].2
      have hb_punct : ∀ t : Fin N, IsPunctAffF2 (b t) := fun t => by
        simp only [b, ht_rhs t]; exact isPunctAffF2_hypF2_one (ht_nz t)
      have hb_inj : fInj b := fun t1 t2 h => by
        obtain ⟨h1, h2⟩ := (hypF2_eq_iff (ht_nz t1) (ht_nz t2) _ _).mp h; exact Fin.ext ((lNI hhNd).mp (prE h1 h2))
      have hL_map : ∀ t : Fin N, L1 t ++ L2 t = (G1_of t ++ G2_of t).map (Finset.image (liftF t)) := fun t => by simp [L1, L2, List.map_append]
      have hLsh : ∀ t : Fin N, PSh m' (L1 t ++ L2 t) := fun t => by
        rw [hL_map t]; exact (mapS (hGS t).1 (liftF t) (fun _ _ _ _ x _ y _ h => hliftF_inj t h)).1
      have hdisj : ∀ (t i : Fin N) (σ : FS (FS (F2 (m' + 2)))), σ ∈ L1 t ++ L2 t -> b i ∉ σ := by
        intro t i σ hσ hmem; rw [hL_map t] at hσ; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; obtain ⟨U, hU, heq⟩ := mI.mp hmem; have hmax := ((hGS t).2.1 τ).mp hτ; have hc := cAg Finset.card heq; rw [cII _ (hypLift_inj _ _ _), card_hypF2 (ht_nz i)] at hc; exact (hmax.1 U hU).2 (Finset.eq_univ_of_card U (by rw [hc, Fintype.card_fun, Fintype.card_fin, ZMod.card]))
      have hLm : ∀ (t : Fin N) (σ : FS (FS (F2 (m' + 2)))), σ ∈ L1 t ++ L2 t ↔ (∀ U ∈ σ, IsPunctAffF2 U /\ U ⊆ b t /\ U ≠ b t) /\ ChF σ /\ σ.card = m' + 1 := by
        intro t σ; rw [hL_map t, lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := ((hGS t).2.1 τ).mp hτ; refine ⟨fun U hU => ?_, ?_, by rw [cII _ (hliftF_inj t), hmax.2.2]⟩
          . obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hsub : liftF t U' ⊆ b t := fun x hx => by
              obtain ⟨y, _, rfl⟩ := mI.mp hx; exact hypLift_mem_hypF2 _ (hi0_spec t) y
            have hne : liftF t U' ≠ b t := fun heq => by
              have hc := cAg Finset.card heq; rw [cII _ (hypLift_inj _ _ _), card_hypF2 (ht_nz t)] at hc; exact (hmax.1 U' hU').2 (Finset.eq_univ_of_card U' (by rw [hc, Fintype.card_fun, Fintype.card_fin, ZMod.card]))
            exact ⟨⟨isAffF2_image_hypLift _ _ _ (hmax.1 U' hU').1, fun h0 => (hb_punct t).2 (hsub h0)⟩, hsub, hne⟩
          . intro A hA B hB; obtain ⟨A', hA', rfl⟩ := mI.mp hA; obtain ⟨B', hB', rfl⟩ := mI.mp hB; rcases hmax.2.1 A' hA' B' hB' with h | h
            . left; exact iSI h
            . right; exact iSI h
        . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (Finset.image (hypProj (i0_of t))); have hlift_proj : ∀ U ∈ σ, liftF t (U.image (hypProj (i0_of t))) = U := by
            intro U hU; ext x; simp only [liftF, mI]; constructor
            . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; have hzH : dot2 hyps[t.1].1 z = hyps[t.1].2 := (mF.mp ((hsSb U hU).2.1 hz)).2; rwa [hLhP (hi0_spec t) hzH]
            . intro hx; have hxH : dot2 hyps[t.1].1 x = hyps[t.1].2 := (mF.mp ((hsSb U hU).2.1 hx)).2; exact ⟨hypProj (i0_of t) x, ⟨x, hx, rfl⟩, hLhP (hi0_spec t) hxH⟩
          have htIm : τ.image (liftF t) = σ := by
            ext U; simp only [τ, mI]; constructor
            . rintro ⟨V, ⟨U0, hU₀, rfl⟩, rfl⟩; rwa [hlift_proj U0 hU₀]
            . intro hU; exact ⟨U.image (hypProj (i0_of t)), ⟨U, hU, rfl⟩, hlift_proj U hU⟩
          refine ⟨τ, ((hGS t).2.1 τ).mpr ⟨?_, ?_, ?_⟩, htIm⟩
          . intro V hV; obtain ⟨U, hU, rfl⟩ := mI.mp hV; refine ⟨isAffF2_image_hypProj _ (hsSb U hU).1.1, fun huniv => (hsSb U hU).2.2 ?_⟩
            rw [← hlift_proj U hU, huniv]; exact hypLift_image_univ _ (hi0_spec t)
          . intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; exact iSI h
            . right; exact iSI h
          . have hc := cAg Finset.card htIm; rwa [cII _ (hliftF_inj t), hsCd] at hc
      have hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [] := by
        intro t htpos; have hne : (ℋ_link t).Nonempty := by
          simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact (agLG hlen_m2 hhead_indep hhead_nodup hhyps_nz t htpos (hi0_spec t)).2
        obtain ⟨H, hH⟩ := hne; obtain ⟨a', ha', b', rfl⟩ := (hℋ_link_good t).1 H hH; obtain ⟨τ, hτ_max, hH_in, _⟩ := exMAF (m' + 1) (by omega) a' ha' b' ∅ (by simp) (by simp [ChF])
        exact lNNm (lMMO (((hGS t).2.2 τ).mpr ⟨hτ_max, hypF2 a' b', hH, hH_in⟩))
      have hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i := by
        intro t htpos σ hσ; obtain ⟨τ, hτ_G1, rfl⟩ := lMM.mp hσ; obtain ⟨hτ_max, H, hH_link, hH_in⟩ := ((hGS t).2.2 τ).mp hτ_G1; simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte, mI, mF] at hH_link; obtain ⟨p, ⟨hp_prev, hp_ne⟩, rfl⟩ := hH_link; obtain ⟨idx, hidx, hp_eq⟩ := lMGE.mp (lMTF.mp hp_prev); have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); have hidx_N : idx < N := lt_trans hidx_lt t.2; let i : Fin N := ⟨idx, hidx_N⟩; have hpi : hyps[i.1] = p := by rw [← hp_eq, lGT]
        have hσ_t := (hLm t _).mp (lMAL _ (lMMO hτ_G1)); refine ⟨i, hidx_lt, (hLm i _).mpr ⟨fun U hU => ?_, hσ_t.2.1, hσ_t.2.2⟩⟩
        obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hU'_sub : U' ⊆ hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2) := by
          obtain ⟨a', ha', b', _, htop_all⟩ := (aF2M (by omega) hτ_max.1 hτ_max.2.1).2 hτ_max.2.2
          have hH_nz : qDir hyps[t.1].1 (i0_of t) p.1 ≠ 0 := fun h0 => by
            rcases (qDz (hi0_spec t) p.1).mp h0 with h1 | h2
            . exact (ht_nz i) (hpi ▸ h1)
            . exact hp_ne h2
          have hEqH : hypF2 a' b' = hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2) := (eqSC (htop_all _ hH_in) (by rw [card_hypF2 ha', card_hypF2 hH_nz])).symm
          exact hEqH ▸ htop_all U' hU'
        have hlift_sub_bi : liftF t U' ⊆ b i := by
          have h1 : liftF t U' ⊆ liftF t (hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2)) := iSI hU'_sub; rw [show liftF t (hypF2 (qDir hyps[t.1].1 (i0_of t) p.1) (p.2 + p.1 (i0_of t) * hyps[t.1].2)) = b t ∩ b i by
              simp only [liftF, b, hpi]; exact hypLift_image_hypF2 hyps[t.1].2 (hi0_spec t) p.1 p.2] at h1
          exact h1.trans Finset.inter_subset_right
        exact ⟨(hσ_t.1 _ hU).1, hlift_sub_bi, fun heq => hdisj t i _ (lMAL _ (lMMO hτ_G1)) (heq ▸ hU)⟩
      have hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 →
          ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ' := by
        intro t htpos σ hσ i hit τ hτ; by_cases hne : (τ ∩ σ).Nonempty
        . have hσ_t := (hLm t σ).mp (lMAR _ hσ); have hτ_i := (hLm i τ).mp hτ; have hne_dir : hyps[i.1].1 ≠ hyps[t.1].1 := by
            intro hdir; have hpeq : hyps[i.1] = hyps[t.1] := prE hdir (by rw [ht_rhs i, ht_rhs t])
            have := (lNI hhNd).mp hpeq; omega
          have hi_prev : hyps[i.1] ∈ prev_h t := by
            simp only [prev_h, lMTF, lMGE]; exact ⟨i.1, by simp [List.length_take]; exact ⟨hit, i.2⟩, by simp [List.getElem_take]⟩
          have hH'_link : hypF2 (qDir hyps[t.1].1 (i0_of t) hyps[i.1].1)
              (hyps[i.1].2 + hyps[i.1].1 (i0_of t) * hyps[t.1].2) ∈ ℋ_link t := by
            simp only [ℋ_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact mI.mpr ⟨hyps[i.1], mF.mpr ⟨hi_prev, hne_dir⟩, rfl⟩
          obtain ⟨τ', hτ'_max, hH'_in, hsub⟩ := agEI (hi0_spec t) (ht_nz i) hne_dir
              (fun U hU => ⟨(hσ_t.1 U hU).1.1, (hσ_t.1 U hU).2.1, (hσ_t.1 U hU).2.2⟩)
              hσ_t.2.1 (fun U hU => (hτ_i.1 U hU).2.1)
          have hτ'_G1 : τ' ∈ G1_of t := ((hGS t).2.2 τ').mpr ⟨hτ'_max, _, hH'_link, hH'_in⟩; exact ⟨τ'.image (liftF t), lMMO hτ'_G1, hsub⟩
        . rw [fNNE] at hne; obtain ⟨σ', hσ'⟩ := lEMn (L1 t) (hL1n t htpos); exact ⟨σ', hσ', by rw [hne]; exact eSb _⟩
      have hcc := coneS (r := m' + 1) hN b hb_inj L1 L2 hLsh (by omega : 1 ≤ m' + 1)
        hdisj hL1n hL1p hL2c
      refine ⟨(List.finRange N).flatMap (fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)), hcc.1, ?_⟩
      intro σ; simp only [lMFM, lMFR, true_and, lMM]; constructor
      . rintro ⟨t, σ₀, hσ₀, rfl⟩; have hσ₀' := (hLm t σ₀).mp hσ₀; have hb_not : b t ∉ σ₀ := hdisj t t σ₀ hσ₀; refine ⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cIn hb_not, hσ₀'.2.2]⟩
        . rcases mIn.mp hU with rfl | hU0
          . exact hb_punct t
          . exact (hσ₀'.1 U hU0).1
        . rcases mIn.mp hA with rfl | hA0 <;> rcases mIn.mp hB with rfl | hB0
          . left; exact sRfl
          . right; exact (hσ₀'.1 B hB0).2.1
          . left; exact (hσ₀'.1 A hA0).2.1
          . exact hσ₀'.2.1 A hA0 B hB0
      . intro hmax; obtain ⟨a, ha, hH_in, hH_all⟩ := (pAF2M (by omega) hmax.1 hmax.2.1).2 hmax.2.2
        have hp_mem : (a, (1 : ZMod 2)) ∈ hyps := (hhM (a, 1)).mpr ⟨ha, rfl⟩; obtain ⟨idx, hidx, hget⟩ := lMGE.mp hp_mem; let t : Fin N := ⟨idx, hidx⟩; have hbt : b t = hypF2 a 1 := by simp [b, t, hget]
        refine ⟨t, σ.erase (b t), (hLm t _).mpr ?_, iEr (hbt ▸ hH_in)⟩; refine ⟨fun U hU => ⟨hmax.1 U (mEr hU), hbt.symm ▸ hH_all U (mEr hU), nEr hU⟩, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr (hbt ▸ hH_in), hmax.2.2]; omega⟩
def ASubO {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (U B : FS V) : Prop :=
  B.Nonempty /\ B ⊆ U /\ B ≠ U /\ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z ∈ B
def MaxAS {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (U : FS V) (d : ℕ) (σ : FS (FS V)) : Prop :=
  (∀ B ∈ σ, ASubO U B) /\ ChF σ /\ σ.card = d
def PASub {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (U : FS V) (p0 : V) (B : FS V) : Prop :=
  B.Nonempty /\ B ⊆ U /\ p0 ∉ B /\ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z ∈ B
def MaxPA {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (U : FS V) (p0 : V) (d : ℕ) (σ : FS (FS V)) : Prop :=
  (∀ B ∈ σ, PASub U p0 B) /\ ChF σ /\ σ.card = d
theorem shAGO {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (hchar : ∀ x : V, x + x = 0) {U : FS V} (hUne : U.Nonempty)
    (haff : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ∈ U) {d : ℕ} (hd : 1 ≤ d) (hcard : U.card = 2 ^ d) :
    ∃ F : List (FS (FS V)), PSh (d - 1) F /\ ∀ σ, σ ∈ F ↔ MaxAS U d σ := by
  obtain ⟨p0, hp₀⟩ := hUne; obtain ⟨φ, hφ_inj, _, hφ_img, hφ_aff⟩ := exAI hchar haff hcard hp₀; have hℋ0 : GHS (∅ : FS (FS (F2 d))) := ⟨by simp, Or.inl ⟨∅, fun T hT hne => absurd (Finset.subset_empty.mp hT) hne.ne_empty, fun _ => 0, by simp⟩⟩
  obtain ⟨F1, F₂, hsh, hmem, _⟩ := shAGS d hd ∅ hℋ0; let f : FS (F2 d) -> FS V := Finset.image φ; have hf_inj : fInj f := fImI hφ_inj; refine ⟨(F1 ++ F₂).map (Finset.image f), (mapS hsh f (fun _ _ _ _ x _ y _ h => hf_inj h)).1, fun σ => ?_⟩
  rw [lMM]; constructor
  . rintro ⟨τ, hτ, rfl⟩; have hmax := (hmem τ).mp hτ; refine ⟨fun B hB => ?_, fun A hA B hB => ?_, by rw [cII _ hf_inj, hmax.2.2]⟩
    . obtain ⟨A, hA, rfl⟩ := mI.mp hB; refine ⟨(hmax.1 A hA).1.1.image φ, fun v hv => ?_, fun heq => (hmax.1 A hA).2 (hf_inj (heq.trans hφ_img.symm)), fun x hx y hy z hz => ?_⟩
      . obtain ⟨a, _, rfl⟩ := mI.mp hv; rw [← hφ_img]; exact mIM _ (mUv a)
      . obtain ⟨a, ha, rfl⟩ := mI.mp hx; obtain ⟨b, hb, rfl⟩ := mI.mp hy; obtain ⟨c, hc, rfl⟩ := mI.mp hz; rw [← hφ_aff]; exact mIM _ ((hmax.1 A hA).1.2 a ha b hb c hc)
    . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
      . left; exact iSI h
      . right; exact iSI h
  . intro hmax; let pre : FS V -> FS (F2 d) := fun B => Finset.univ.filter (fun x => φ x ∈ B)
    have hf_pre : ∀ B ⊆ U, f (pre B) = B := fun B hBU => by
      ext v; simp only [f, pre, mI, mF, mUv, true_and]; constructor
      . rintro ⟨x, hx, rfl⟩; exact hx
      . intro hv; have hvU : v ∈ Finset.univ.image φ := hφ_img.symm ▸ hBU hv; obtain ⟨x, _, rfl⟩ := mI.mp hvU; exact ⟨x, hv, rfl⟩
    let τ := σ.image pre; have htIm : τ.image f = σ := by
      ext B; simp only [τ, mI]; constructor
      . rintro ⟨A, ⟨B0, hB₀, rfl⟩, rfl⟩; rwa [hf_pre B0 (hmax.1 B0 hB₀).2.1]
      . intro hB; exact ⟨pre B, ⟨B, hB, rfl⟩, hf_pre B (hmax.1 B hB).2.1⟩
    refine ⟨τ, (hmem τ).mpr ⟨fun A hA => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
    . obtain ⟨B, hB, rfl⟩ := mI.mp hA; have hBsub := hmax.1 B hB; refine ⟨⟨?_, fun x hx y hy z hz => ?_⟩, fun huniv => hBsub.2.2.1 ?_⟩
      . obtain ⟨v, hv⟩ := hBsub.1; obtain ⟨x, _, rfl⟩ := mI.mp (hφ_img.symm ▸ hBsub.2.1 hv); exact ⟨x, mF.mpr ⟨mUv x, hv⟩⟩
      . simp only [pre, mF, mUv, true_and] at hx hy hz ⊢; rw [hφ_aff]; exact hBsub.2.2.2 _ hx _ hy _ hz
      . rw [← hf_pre B hBsub.2.1, huniv]; exact hφ_img
    . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
      . left; intro x hx; simp only [pre, mF, mUv, true_and] at hx ⊢; exact h hx
      . right; intro x hx; simp only [pre, mF, mUv, true_and] at hx ⊢; exact h hx
    . have hc := cAg Finset.card htIm; rwa [cII _ hf_inj, hmax.2.2] at hc
theorem shPAO {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (hchar : ∀ x : V, x + x = 0) {U : FS V} {p0 : V} (hp₀ : p0 ∈ U)
    (haff : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ∈ U) {d : ℕ} (hd : 1 ≤ d) (hcard : U.card = 2 ^ d) :
    ∃ F : List (FS (FS V)), PSh (d - 1) F /\ ∀ σ, σ ∈ F ↔ MaxPA U p0 d σ := by
  obtain ⟨φ, hφ_inj, hφ0, hφ_img, hφ_aff⟩ := exAI hchar haff hcard hp₀; obtain ⟨F0, hsh, hmem⟩ := shPAS d hd; let f : FS (F2 d) -> FS V := Finset.image φ; have hf_inj : fInj f := fImI hφ_inj; refine ⟨F0.map (Finset.image f), (mapS hsh f (fun _ _ _ _ x _ y _ h => hf_inj h)).1, fun σ => ?_⟩
  rw [lMM]; constructor
  . rintro ⟨τ, hτ, rfl⟩; have hmax := (hmem τ).mp hτ; refine ⟨fun B hB => ?_, fun A hA B hB => ?_, by rw [cII _ hf_inj, hmax.2.2]⟩
    . obtain ⟨A, hA, rfl⟩ := mI.mp hB; refine ⟨(hmax.1 A hA).1.1.image φ, fun v hv => ?_, fun hp_in => ?_, fun x hx y hy z hz => ?_⟩
      . obtain ⟨a, _, rfl⟩ := mI.mp hv; rw [← hφ_img]; exact mIM _ (mUv a)
      . obtain ⟨a, ha, ha_eq⟩ := mI.mp hp_in; exact (hmax.1 A hA).2 (hφ_inj (ha_eq.trans hφ0.symm) ▸ ha)
      . obtain ⟨a, ha, rfl⟩ := mI.mp hx; obtain ⟨b, hb, rfl⟩ := mI.mp hy; obtain ⟨c, hc, rfl⟩ := mI.mp hz; rw [← hφ_aff]; exact mIM _ ((hmax.1 A hA).1.2 a ha b hb c hc)
    . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
      . left; exact iSI h
      . right; exact iSI h
  . intro hmax; let pre : FS V -> FS (F2 d) := fun B => Finset.univ.filter (fun x => φ x ∈ B)
    have hf_pre : ∀ B ⊆ U, f (pre B) = B := fun B hBU => by
      ext v; simp only [f, pre, mI, mF, mUv, true_and]; constructor
      . rintro ⟨x, hx, rfl⟩; exact hx
      . intro hv; obtain ⟨x, _, rfl⟩ := mI.mp (hφ_img.symm ▸ hBU hv); exact ⟨x, hv, rfl⟩
    let τ := σ.image pre; have htIm : τ.image f = σ := by
      ext B; simp only [τ, mI]; constructor
      . rintro ⟨A, ⟨B0, hB₀, rfl⟩, rfl⟩; rwa [hf_pre B0 (hmax.1 B0 hB₀).2.1]
      . intro hB; exact ⟨pre B, ⟨B, hB, rfl⟩, hf_pre B (hmax.1 B hB).2.1⟩
    refine ⟨τ, (hmem τ).mpr ⟨fun A hA => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
    . obtain ⟨B, hB, rfl⟩ := mI.mp hA; have hBsub := hmax.1 B hB; refine ⟨⟨?_, fun x hx y hy z hz => ?_⟩, fun h0 => ?_⟩
      . obtain ⟨v, hv⟩ := hBsub.1; obtain ⟨x, _, rfl⟩ := mI.mp (hφ_img.symm ▸ hBsub.2.1 hv); exact ⟨x, mF.mpr ⟨mUv x, hv⟩⟩
      . simp only [pre, mF, mUv, true_and] at hx hy hz ⊢; rw [hφ_aff]; exact hBsub.2.2.2 _ hx _ hy _ hz
      . simp only [pre, mF, mUv, true_and, hφ0] at h0; exact hBsub.2.2.1 h0
    . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
      . left; intro x hx; simp only [pre, mF, mUv, true_and] at hx ⊢; exact h hx
      . right; intro x hx; simp only [pre, mF, mUv, true_and] at hx ⊢; exact h hx
    . have hc := cAg Finset.card htIm; rwa [cII _ hf_inj, hmax.2.2] at hc
namespace QS
def LinS (S : QS) (L : FS S.V) : Prop := (0 : S.V) ∈ L /\ (∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) /\ (∀ x ∈ L, S.Q x = 0)
def AffS (S : QS) (U : FS S.V) : Prop := U.Nonempty /\ (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ∈ U) /\ (∀ x ∈ U, ∀ y ∈ U, S.Q (x + y) = 0)
lemma toLin {S : QS} {M : FS S.V} (hM : S.SingS M) : S.LinS M := ⟨hM.1, hM.2.2.1, hM.2.2.2⟩
lemma sIffL {S : QS} {M : FS S.V} : S.SingS M ↔ S.LinS M /\ ∃ x ∈ M, x ≠ 0 := ⟨fun h => ⟨⟨h.1, h.2.2.1, h.2.2.2⟩, h.2.1⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2, h1.2.1, h1.2.2⟩⟩
lemma isLinSingSub_B_eq_zero {S : QS} {L : FS S.V} (hL : S.LinS L)
    {x y : S.V} (hx : x ∈ L) (hy : y ∈ L) : S.B x y = 0 := by
  have h := S.Q_add x y; rw [hL.2.2 x hx, hL.2.2 y hy, hL.2.2 (x + y) (hL.2.1 x hx y hy)] at h; simpa using h.symm
lemma isLinSingSub_singleton_zero (S : QS) : S.LinS ({0} : FS S.V) := by
  refine ⟨by simp, fun x hx y hy => ?_, fun x hx => ?_⟩
  . rw [mS.mp hx, mS.mp hy]; simp
  . rw [mS.mp hx]; exact S.Q_zero
lemma affSgl (S : QS) (v : S.V) : S.AffS ({v} : FS S.V) := by
  refine ⟨Finset.singleton_nonempty v, fun x hx y hy z hz => ?_, fun x hx y hy => ?_⟩
  . rw [mS.mp hx, mS.mp hy, mS.mp hz]; simp [S.char2]
  . rw [mS.mp hx, mS.mp hy, S.char2]; exact S.Q_zero
lemma shLin {S : QS} {U : FS S.V} (hU : S.AffS U)
    {v : S.V} (hv : v ∈ U) : S.LinS (U.image (· + v)) := by
  refine ⟨mI.mpr ⟨v, hv, S.char2 v⟩, fun x hx y hy => ?_, fun x hx => ?_⟩
  . obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; refine mI.mpr ⟨x' + y' + v, hU.2.1 x' hx' y' hy' v hv, ?_⟩
    calc (x' + y' + v) + v = x' + y' + (v + v) := by abel
      _ = x' + y' := by rw [S.char2, add_zero]
      _ = x' + y' + (v + v) := by rw [S.char2, add_zero]
      _ = (x' + v) + (y' + v) := by abel
  . obtain ⟨x', hx', rfl⟩ := mI.mp hx; exact hU.2.2 x' hx' v hv
lemma affTr {S : QS} {L : FS S.V} (hL : S.LinS L) (v : S.V) : S.AffS (L.image (· + v)) := by
  refine ⟨⟨0 + v, mIM _ hL.1⟩, fun x hx y hy z hz => ?_, fun x hx y hy => ?_⟩
  . obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; obtain ⟨z', hz', rfl⟩ := mI.mp hz; refine mI.mpr ⟨x' + y' + z', hL.2.1 _ (hL.2.1 x' hx' y' hy') z' hz', ?_⟩
    calc (x' + y' + z') + v = (x' + y' + z') + (v + (v + v)) := by rw [S.char2, add_zero]
      _ = (x' + v) + (y' + v) + (z' + v) := by abel
  . obtain ⟨x', hx', rfl⟩ := mI.mp hx; obtain ⟨y', hy', rfl⟩ := mI.mp hy; have heq : (x' + v) + (y' + v) = x' + y' := by
      calc (x' + v) + (y' + v) = x' + y' + (v + v) := by abel
        _ = x' + y' := by rw [S.char2, add_zero]
    rw [heq]; exact hL.2.2 _ (hL.2.1 x' hx' y' hy')
lemma trEq {S : QS} (U : FS S.V) (v : S.V) : (U.image (· + v)).image (· + v) = U := by
  ext x; simp only [mI]; constructor
  . rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [acR]
  . intro hx; exact ⟨x + v, ⟨x, hx, rfl⟩, acR S x v⟩
lemma cTr {S : QS} (U : FS S.V) (v : S.V) : (U.image (· + v)).card = U.card := cII U fun _ _ h => add_right_cancel h
lemma affQ1 {S : QS} {L : FS S.V} (hL : S.LinS L) (v : S.V) : (∀ x ∈ L.image (· + v), S.Q x = 1) ↔ S.Q v = 1 /\ ∀ y ∈ L, S.B v y = 0 := by
  constructor
  . intro hall; have hv1 : S.Q v = 1 := by
      have h := hall (0 + v) (mIM _ hL.1); rwa [zero_add] at h
    refine ⟨hv1, fun y hy => ?_⟩
    have h := hall (y + v) (mIM _ hy); rw [Q_add, hL.2.2 y hy, hv1, zero_add, S.Bsy y v] at h; rcases z2c (S.B v y) with h0 | h1
    . exact h0
    . rw [h1] at h; exact absurd h (by decide)
  . rintro ⟨hv1, horth⟩ x hx; obtain ⟨y, hy, rfl⟩ := mI.mp hx; rw [Q_add, hL.2.2 y hy, hv1, S.Bsy y v, horth y hy]; decide
lemma lsPsL (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {L : FS S.V} (hL : S.LinS L) (hpL : p ∈ L) :
    S.liftSub p q hpQ hqQ hBpq (S.projSub p q hpQ hqQ hBpq L) = L := by
  have hp0 : p ≠ 0 := fun h => by rw [h, Bzl] at hBpq; exact z01 hBpq
  exact lsPs S p q hpQ hqQ hBpq (sIffL.mpr ⟨hL, p, hpL, hp0⟩) hpL
lemma lPs (S : QS) (p q : S.V) (hpQ : S.Q p = 0) (hqQ : S.Q q = 0)
    (hBpq : S.B p q = 1) {L : FS S.V} (hL : S.LinS L) :
    (S.link p q hpQ hqQ hBpq).LinS (S.projSub p q hpQ hqQ hBpq L) := by
  refine ⟨by simp [projSub, linkVal_zero, hL.1], fun x hx y hy => ?_, fun x hx => ?_⟩
  . exact mF.mpr ⟨mUv _, hL.2.1 x.1 (mF.mp hx).2 y.1 (mF.mp hy).2⟩
  . exact hL.2.2 x.1 (mF.mp hx).2
lemma cLin : ∀ (r : ℕ) (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> (if minus then k - 1 else k) = r →
    ∀ {L : FS S.V}, S.LinS L -> ∃ d ≤ r, L.card = 2 ^ d := by
  intro r; induction r with
  | zero =>
    intro S k minus hT hr L hL; have hLeq : L = {0} := fEqS.mpr ⟨hL.1, fun x hx =>
      sing_eq_zero_of_witt_zero hT hr (hL.2.2 x hx)⟩
    exact ⟨0, le_rfl, by simp [hLeq]⟩
  | succ r' ih =>
    intro S k minus hT hr L hL; by_cases hex : ∃ p ∈ L, p ≠ 0
    . obtain ⟨p, hpL, hp0⟩ := hex; have hpQ : S.Q p = 0 := hL.2.2 p hpL; obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp0 hpQ; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
      have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
      set W := S.link p q hpQ hqQ hBpq; have hTW : W.HTyp (k - 1) minus := S.hasType_link hT hk1 hm p q hpQ hqQ hBpq; have hrW : (if minus then k - 1 - 1 else k - 1) = r' := by
        cases minus <;> simp at hr ⊢ <;> omega
      obtain ⟨d', hd'r, hd'c⟩ := ih W (k - 1) minus hTW hrW (lPs S p q hpQ hqQ hBpq hL); refine ⟨d' + 1, by omega, ?_⟩
      rw [← lsPsL S p q hpQ hqQ hBpq hL hpL, card_liftSub, hd'c]; ring
    . push Not at hex; have hLeq : L = {0} := fEqS.mpr ⟨hL.1, hex⟩; exact ⟨0, Nat.zero_le _, by simp [hLeq]⟩
lemma cAff {r k : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r)
    {U : FS S.V} (hU : S.AffS U) : ∃ d ≤ r, U.card = 2 ^ d := by
  obtain ⟨v, hv⟩ := hU.1; obtain ⟨d, hdr, hdc⟩ := cLin r S k minus hT hr (shLin hU hv); exact ⟨d, hdr, by rwa [cTr] at hdc⟩
lemma exQ1 {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hr : 1 ≤ if minus then k - 1 else k) : ∃ v : S.V, S.Q v = 1 := by
  have hc : 2 ≤ S.aS.card := cSg2 hT hr; obtain ⟨p, hp⟩ := fCP.mp (by omega : 0 < S.aS.card)
  have hp_spec : p ≠ 0 /\ S.Q p = 0 := by simpa [aS] using hp
  obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp_spec.1 hp_spec.2; exact ⟨p + q, by rw [Q_add, hp_spec.2, hqQ, hBpq]; decide⟩
lemma exSB1 {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hr : 1 ≤ if minus then k - 1 else k) {v0 : S.V} (hv₀ : S.Q v0 = 1) :
    ∃ p ∈ S.aS, S.B v0 p = 1 := by
  have hc : 2 ≤ S.aS.card := cSg2 hT hr; obtain ⟨p, hp⟩ := fCP.mp (by omega : 0 < S.aS.card)
  have hp_spec : p ≠ 0 /\ S.Q p = 0 := by simpa [aS] using hp
  obtain ⟨q, hq0, hqQ, hBpq⟩ := S.exPt hp_spec.1 hp_spec.2; rcases z2c (S.B v0 p) with hBp0 | hBp1
  . rcases z2c (S.B v0 q) with hBq0 | hBq1
    . set W := S.link p q hp_spec.2 hqQ hBpq; let v0' : W.V := ⟨v0, S.Bsy v0 p ▸ hBp0, S.Bsy v0 q ▸ hBq0⟩; have hv0'0 : v0' ≠ 0 := by
        intro h0; have hv0 : v0 = 0 := cAg Subtype.val h0; rw [hv0, S.Q_zero] at hv₀; exact z01 hv₀
      obtain ⟨u, hu⟩ := W.B_nondeg v0' hv0'0; have hBvu : S.B v0 u.1 = 1 := hu; rcases z2c (S.Q u.1) with hQu0 | hQu1
      . have hu0 : u.1 ≠ 0 := fun h => by rw [h, Bzr] at hBvu; exact z01 hBvu
        exact ⟨u.1, by simp [aS, hu0, hQu0], hBvu⟩
      . have hBsum : S.B v0 (p + q + u.1) = 1 := by
          rw [Bar, Bar, hBp0, hBq0, hBvu]; decide
        have hne : p + q + u.1 ≠ 0 := fun h => by rw [h, Bzr] at hBsum; exact z01 hBsum
        have hQsum : S.Q (p + q + u.1) = 0 := by
          rw [Q_add, Q_add, hp_spec.2, hqQ, hBpq, hQu1, B_add_left', u.2.1, u.2.2]; decide
        exact ⟨p + q + u.1, by simp [aS, hne, hQsum], hBsum⟩
    . exact ⟨q, by simp [aS, hq0, hqQ], hBq1⟩
  . exact ⟨p, hp, hBp1⟩
lemma cXg2 {S : QS} {k : ℕ} {minus : Bool} (hT : S.HTyp k minus)
    (hr : 1 ≤ if minus then k - 1 else k) {v0 : S.V} (hv₀ : S.Q v0 = 1) :
    2 ≤ (S.aS.filter (fun w => S.B v0 w = 1)).card := by
  obtain ⟨p, hpS, hBp⟩ := exSB1 hT hr hv₀; have hpQ : S.Q p = 0 := (mF.mp hpS).2.2; have hv00 : v0 ≠ 0 := fun h => by rw [h, S.Q_zero] at hv₀; exact z01 hv₀
  let p' := v0 + p; have hBp' : S.B v0 p' = 1 := by rw [Bar, B_self, hBp, zero_add]
  have hp'0 : p' ≠ 0 := fun h => by rw [h, Bzr] at hBp'; exact z01 hBp'
  have hp'Q : S.Q p' = 0 := by rw [Q_add, hv₀, hpQ, hBp]; decide
  have hne : p ≠ p' := fun h => hv00 (by
    have h2 := cAg (· + p) h; rw [S.char2, acR] at h2; exact h2.symm)
  have hsub : ({p, p'} : FS S.V) ⊆ S.aS.filter (fun w => S.B v0 w = 1) := by
    intro w hw; simp only [mIn, mS] at hw; rcases hw with rfl | rfl
    . exact mF.mpr ⟨hpS, hBp⟩
    . exact mF.mpr ⟨by simp [aS, hp'0, hp'Q], hBp'⟩
  have h2 : ({p, p'} : FS S.V).card = 2 := by simp [hne]
  exact le_trans (le_of_eq h2.symm) (cLC hsub)
lemma smul2_add (S : QS) (a b : ZMod 2) (x : S.V) : S.sm2 (a + b) x = S.sm2 a x + S.sm2 b x := by
  rcases z2c a with rfl | rfl <;> rcases z2c b with rfl | rfl
  . simp [sm2]
  . simp [sm2]
  . simp [sm2]
  . rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [sm2, S.char2]
structure QLD (S : QS) (L : FS S.V) (k d : ℕ) (minus : Bool) where
  W : QS
  hType : W.HTyp (k - d) minus
  emb : W.V -> S.V
  emb_zero : emb 0 = 0
  emb_add : ∀ x y, emb (x + y) = emb x + emb y
  emb_inj : fInj emb
  emb_Q : ∀ x, S.Q (emb x) = W.Q x
  emb_B : ∀ x y, S.B (emb x) (emb y) = W.B x y
  emb_orth : ∀ x, ∀ y ∈ L, S.B (emb x) y = 0
  emb_disj : ∀ x, emb x ∈ L -> x = 0
  proj : (x : S.V) -> (∀ y ∈ L, S.B x y = 0) -> W.V
  proj_add : ∀ x y hx hy, proj (x + y) (fun z hz => by rw [B_add_left', hx z hz, hy z hz, add_zero]) = proj x hx + proj y hy
  proj_Q : ∀ x hx, W.Q (proj x hx) = S.Q x
  proj_B : ∀ x y hx hy, W.B (proj x hx) (proj y hy) = S.B x y
  proj_emb : ∀ w, proj (emb w) (emb_orth w) = w
  proj_diff_mem : ∀ x hx, x + emb (proj x hx) ∈ L
  proj_zero_iff : ∀ x hx, proj x hx = 0 ↔ x ∈ L
lemma exQL : ∀ (d : ℕ) (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> d ≤ (if minus then k - 1 else k) →
    ∀ (L : FS S.V), S.LinS L -> L.card = 2 ^ d →
    Nonempty (QLD S L k d minus) := by
  intro d; induction d with
  | zero =>
    intro S k minus hT _ L hL hLc; have hLeq : L = {0} := fEqS.mpr ⟨hL.1, fun x hx =>
      Finset.card_le_one.mp (by rw [hLc]; norm_num) x hx 0 hL.1⟩
    refine ⟨{
      W := S
      hType := by simpa using hT
      emb := id
      emb_zero := rfl
      emb_add := fun _ _ => rfl
      emb_inj := Function.injective_id
      emb_Q := fun _ => rfl
      emb_B := fun _ _ => rfl
      emb_orth := fun x y hy => by rw [hLeq] at hy; rw [mS.mp hy, Bzr]
      emb_disj := fun x hx => by rw [hLeq] at hx; exact mS.mp hx
      proj := fun x _ => x
      proj_add := fun _ _ _ _ => rfl
      proj_Q := fun _ _ => rfl
      proj_B := fun _ _ _ _ => rfl
      proj_emb := fun _ => rfl
      proj_diff_mem := fun x _ => by rw [hLeq, id, S.char2]; simp
      proj_zero_iff := fun x _ => by rw [hLeq]; simp
    }⟩
  | succ d' ih =>
    intro S k minus hT hdr L hL hLc; have h2le : 2 ≤ L.card := by
      rw [hLc]; have : 1 ≤ 2 ^ d' := Nat.one_le_pow _ _ (by norm_num)
      calc 2 = 2 * 1 := by ring
        _ ≤ 2 * 2 ^ d' := by omega
        _ = 2 ^ (d' + 1) := by ring
    have hex_p : ∃ p ∈ L, p ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : L ⊆ {0} := fun x hx => mS.mpr (hall x hx)
      have := cLC hsub; simp at this; omega
    obtain ⟨p, hpL, hp0⟩ := hex_p; have hpQ : S.Q p = 0 := hL.2.2 p hpL; obtain ⟨q, _, hqQ, hBpq⟩ := S.exPt hp0 hpQ; have hk1 : 1 ≤ k := by cases minus <;> simp at hdr <;> omega
    have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hdr; omega)
    set S1 := S.link p q hpQ hqQ hBpq; have hTS1 : S1.HTyp (k - 1) minus := S.hasType_link hT hk1 hm p q hpQ hqQ hBpq; have hd'r : d' ≤ (if minus then k - 1 - 1 else k - 1) := by
      cases minus <;> simp at hdr ⊢ <;> omega
    let L₁ := S.projSub p q hpQ hqQ hBpq L; have hL1 : S1.LinS L₁ := lPs S p q hpQ hqQ hBpq hL; have hL_lift : S.liftSub p q hpQ hqQ hBpq L₁ = L := lsPsL S p q hpQ hqQ hBpq hL hpL; have hL1c : L₁.card = 2 ^ d' := by
      have hc := cAg Finset.card hL_lift; rw [card_liftSub, hLc, pow_succ'] at hc; omega
    obtain ⟨D₁⟩ := ih S1 (k - 1) minus hTS1 hd'r L₁ hL1 hL1c; have hproj1_orth : ∀ (x : S.V) (hx : ∀ y ∈ L, S.B x y = 0), ∀ u ∈ L₁, S1.B (S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL)) u = 0 := by
      intro x hx u hu; have huL : u.1 ∈ L := (mF.mp hu).2; change S.B (x + S.sm2 (S.B q x) p) u.1 = 0; rw [B_add_left', Bsl, hx u.1 huL, u.2.1, mul_zero, add_zero]
    have hD1_proj_eq : ∀ {a b : S1.V} (ha : ∀ u ∈ L₁, S1.B a u = 0) (hb : ∀ u ∈ L₁, S1.B b u = 0), a = b -> D₁.proj a ha = D₁.proj b hb := fun _ _ h => by subst h; rfl
    refine ⟨{
      W := D₁.W
      hType := by convert D₁.hType using 1; omega
      emb := fun w => (D₁.emb w).1
      emb_zero := by simp [D₁.emb_zero]; rfl
      emb_add := fun x y => by simp [D₁.emb_add]; rfl
      emb_inj := fun x y h => D₁.emb_inj (stE h)
      emb_Q := fun x => D₁.emb_Q x
      emb_B := fun x y => D₁.emb_B x y
      emb_orth := fun w y hy => by
        rw [← hL_lift] at hy; rcases mU.mp hy with h1 | h2
        . obtain ⟨u, hu, rfl⟩ := mI.mp h1; exact D₁.emb_orth w u hu
        . obtain ⟨u, hu, rfl⟩ := mI.mp h2; change S.B (D₁.emb w).1 (u.1 + p) = 0; rw [Bar, S.Bsy (D₁.emb w).1 p, (D₁.emb w).2.1, add_zero]; exact D₁.emb_orth w u hu
      emb_disj := fun w hw => D₁.emb_disj w (mF.mpr ⟨mUv _, hw⟩)
      proj := fun x hx => D₁.proj (S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL)) (hproj1_orth x hx)
      proj_add := fun x y hx hy => by
        have heq : S.projPt p q hpQ hqQ hBpq (x + y) (S.Bsy (x + y) p ▸ (by rw [B_add_left', hx p hpL, hy p hpL, add_zero])) = S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL) + S.projPt p q hpQ hqQ hBpq y (S.Bsy y p ▸ hy p hpL) := by
          apply stE; change (x + y) + S.sm2 (S.B q (x + y)) p = (x + S.sm2 (S.B q x) p) + (y + S.sm2 (S.B q y) p); rw [Bar, smul2_add]; abel
        rw [hD1_proj_eq _ (fun z hz => by rw [B_add_left', hproj1_orth x hx z hz, hproj1_orth y hy z hz, add_zero]) heq]
        exact D₁.proj_add _ _ (hproj1_orth x hx) (hproj1_orth y hy)
      proj_Q := fun x hx => by rw [D₁.proj_Q, Q_projPt]
      proj_B := fun x y hx hy => by rw [D₁.proj_B, B_projPt]
      proj_emb := fun w => by
        have h1 : S.projPt p q hpQ hqQ hBpq (D₁.emb w).1 (S.Bsy (D₁.emb w).1 p ▸ (by rw [S.Bsy]; exact (D₁.emb w).2.1)) = D₁.emb w := by
          apply stE; change (D₁.emb w).1 + S.sm2 (S.B q (D₁.emb w).1) p = (D₁.emb w).1; rw [(D₁.emb w).2.2, smul2_zero, add_zero]
        rw [hD1_proj_eq _ (D₁.emb_orth w) h1, D₁.proj_emb]
      proj_diff_mem := fun x hx => by
        set w := D₁.proj (S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL)) (hproj1_orth x hx); have h1 := D₁.proj_diff_mem (S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL)) (hproj1_orth x hx); have h1L : (x + S.sm2 (S.B q x) p) + (D₁.emb w).1 ∈ L := (mF.mp h1).2; rcases z2c (S.B q x) with h0 | h1'
        . rwa [h0, smul2_zero, add_zero] at h1L
        . rw [h1', smul2_one] at h1L; have h2 := hL.2.1 _ h1L p hpL; have heq : x + p + (D₁.emb w).1 + p = x + (D₁.emb w).1 := by
            calc x + p + (D₁.emb w).1 + p = x + (D₁.emb w).1 + (p + p) := by abel
              _ = x + (D₁.emb w).1 := by rw [S.char2, add_zero]
          rwa [heq] at h2
      proj_zero_iff := fun x hx => by
        rw [D₁.proj_zero_iff]; have hiff : S.projPt p q hpQ hqQ hBpq x (S.Bsy x p ▸ hx p hpL) ∈ L₁ ↔ x + S.sm2 (S.B q x) p ∈ L := by
          constructor
          . intro h; exact (mF.mp h).2
          . intro h; exact mF.mpr ⟨mUv _, h⟩
        rw [hiff]; rcases z2c (S.B q x) with h0 | h1'
        . rw [h0, smul2_zero, add_zero]
        . rw [h1', smul2_one]; exact ⟨fun h => by have := hL.2.1 _ h p hpL; rwa [acR] at this, fun h => hL.2.1 x h p hpL⟩
    }⟩
def QLD.liftLin {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (U : FS D.W.V) : FS S.V :=
  (L ×ˢ U).image (fun p => p.1 + D.emb p.2)
def QLD.projLin {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (M : FS S.V) : FS D.W.V :=
  Finset.univ.filter (fun w => D.emb w ∈ M)
lemma QLD.mLLE {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) (U : FS D.W.V) (w : D.W.V) :
    D.emb w ∈ D.liftLin U ↔ w ∈ U := by
  simp only [liftLin, mI, mPr]; constructor
  . rintro ⟨⟨y, u⟩, ⟨hyL, huU⟩, heq⟩; have hmem : D.emb (u + w) ∈ L := by
      rw [D.emb_add]; have h2 := cAg (· + D.emb u) heq; have h3 : y + D.emb u + D.emb u = y := S.acR y (D.emb u); rw [h3, add_comm] at h2; rwa [← h2]
    have h0 := D.emb_disj (u + w) hmem; have huw : u = w := by
      have h2 := cAg (· + w) h0; rwa [acR, zero_add] at h2
    exact huw ▸ huU
  . intro hw; exact ⟨⟨0, w⟩, ⟨hL.1, hw⟩, by simp⟩
lemma QLD.llSub {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) (U1 U2 : FS D.W.V) :
    D.liftLin U1 ⊆ D.liftLin U2 ↔ U1 ⊆ U2 := by
  constructor
  . intro h w hw; exact (D.mLLE hL U2 w).mp (h ((D.mLLE hL U1 w).mpr hw))
  . intro h x hx; obtain ⟨⟨y, u⟩, h1, rfl⟩ := mI.mp hx; rw [mPr] at h1; exact mI.mpr ⟨⟨y, u⟩, mPr.mpr ⟨h1.1, h h1.2⟩, rfl⟩
lemma QLD.llInj {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) : fInj D.liftLin :=
  fun U1 U2 h => sAsy ((D.llSub hL U1 U2).mp h.subset)
    ((D.llSub hL U2 U1).mp h.symm.subset)
lemma QLD.cLL {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) (U : FS D.W.V) :
    (D.liftLin U).card = L.card * U.card := by
  unfold liftLin; rw [cIO, Finset.card_product]; intro ⟨y1, u1⟩ h1 ⟨y2, u2⟩ h2 heq; rw [Finset.mem_coe, mPr] at h1 h2; dsimp only at heq; have hmem : D.emb (u1 + u2) ∈ L := by
    rw [D.emb_add]; have h3 : D.emb u1 + D.emb u2 = y1 + y2 := by
      have h4 := cAg (· + (y1 + D.emb u2)) heq
      calc D.emb u1 + D.emb u2 = (y1 + D.emb u1) + (y1 + D.emb u2) := by
              calc D.emb u1 + D.emb u2 = D.emb u1 + D.emb u2 + (y1 + y1) := by rw [S.char2, add_zero]
                _ = (y1 + D.emb u1) + (y1 + D.emb u2) := by abel
        _ = (y2 + D.emb u2) + (y1 + D.emb u2) := h4
        _ = y1 + y2 + (D.emb u2 + D.emb u2) := by abel
        _ = y1 + y2 := by rw [S.char2, add_zero]
    rw [h3]; exact hL.2.1 y1 h1.1 y2 h2.1
  have hu : u1 = u2 := by
    have h0 := D.emb_disj (u1 + u2) hmem; have h4 := cAg (· + u2) h0; rwa [acR, zero_add] at h4
  subst hu; exact prE (add_right_cancel heq) rfl
lemma QLD.isLinSingSub_liftLin {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) {U : FS D.W.V}
    (hU : D.W.LinS U) : S.LinS (D.liftLin U) := by
  refine ⟨mI.mpr ⟨⟨0, 0⟩, mPr.mpr ⟨hL.1, hU.1⟩, by simp [D.emb_zero]⟩, fun x hx y hy => ?_, fun x hx => ?_⟩
  . obtain ⟨⟨y1, u1⟩, h1, rfl⟩ := mI.mp hx; obtain ⟨⟨y2, u2⟩, h2, rfl⟩ := mI.mp hy; rw [mPr] at h1 h2; refine mI.mpr ⟨⟨y1 + y2, u1 + u2⟩, mPr.mpr ⟨hL.2.1 y1 h1.1 y2 h2.1, hU.2.1 u1 h1.2 u2 h2.2⟩, ?_⟩; dsimp only; rw [D.emb_add]; abel
  . obtain ⟨⟨y, u⟩, h1, rfl⟩ := mI.mp hx; rw [mPr] at h1; rw [Q_add, hL.2.2 y h1.1, D.emb_Q, hU.2.2 u h1.2, S.Bsy y, D.emb_orth u y h1.1]; decide
lemma QLD.sub_liftLin {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) {U : FS D.W.V} (h0 : (0 : D.W.V) ∈ U) :
    L ⊆ D.liftLin U := fun y hy =>
  mI.mpr ⟨⟨y, 0⟩, mPr.mpr ⟨hy, h0⟩, by simp [D.emb_zero]⟩
lemma QLD.sLL {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) {U : FS D.W.V}
    (hU : D.W.SingS U) : S.SingS (D.liftLin U) /\ L ⊆ D.liftLin U /\ D.liftLin U ≠ L := by
  obtain ⟨u, huU, hu0⟩ := hU.2.1; have hemb_ne : D.emb u ≠ 0 := fun h => hu0 (D.emb_inj (h.trans D.emb_zero.symm))
  have hemb_in : D.emb u ∈ D.liftLin U := (D.mLLE hL U u).mpr huU; refine ⟨sIffL.mpr ⟨D.isLinSingSub_liftLin hL (toLin hU), D.emb u, hemb_in, hemb_ne⟩, D.sub_liftLin hU.1, fun hEq => by rw [hEq] at hemb_in; exact hu0 (D.emb_disj u hemb_in)⟩
lemma QLD.llPrj {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) {M : FS S.V} (hM : S.LinS M) (hLM : L ⊆ M) :
    D.liftLin (D.projLin M) = M := by
  ext x; constructor
  . intro hx; obtain ⟨⟨y, u⟩, h1, rfl⟩ := mI.mp hx; rw [mPr] at h1; exact hM.2.1 y (hLM h1.1) (D.emb u) (mF.mp h1.2).2
  . intro hxM; have hx_orth : ∀ y ∈ L, S.B x y = 0 := fun y hy => isLinSingSub_B_eq_zero hM hxM (hLM hy)
    set w := D.proj x hx_orth; have hdiff : x + D.emb w ∈ L := D.proj_diff_mem x hx_orth; have hwM : D.emb w ∈ M := by
      have h1 := hM.2.1 x hxM (x + D.emb w) (hLM hdiff); rwa [acL] at h1
    refine mI.mpr ⟨⟨x + D.emb w, w⟩, mPr.mpr ⟨hdiff, mF.mpr ⟨mUv _, hwM⟩⟩, ?_⟩; exact acR S x (D.emb w)
lemma QLD.sPL {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (_hL : S.LinS L) {M : FS S.V}
    (hM : S.LinS M) (hLM : L ⊆ M) (hne : M ≠ L) :
    D.W.SingS (D.projLin M) := by
  refine ⟨mF.mpr ⟨mUv _, by rw [D.emb_zero]; exact hM.1⟩, ?_, fun u hu v hv => ?_, fun u hu => ?_⟩
  . have hex : ∃ x ∈ M, x ∉ L := by
      by_contra hall; push Not at hall
      exact hne (sAsy hall hLM)
    obtain ⟨x, hxM, hxnot⟩ := hex; have hx_orth : ∀ y ∈ L, S.B x y = 0 := fun y hy => isLinSingSub_B_eq_zero hM hxM (hLM hy)
    set w := D.proj x hx_orth; have hw0 : w ≠ 0 := fun h0 => hxnot ((D.proj_zero_iff x hx_orth).mp h0)
    have hdiff : x + D.emb w ∈ L := D.proj_diff_mem x hx_orth; have hwM : D.emb w ∈ M := by
      have h1 := hM.2.1 x hxM (x + D.emb w) (hLM hdiff); rwa [acL] at h1
    exact ⟨w, mF.mpr ⟨mUv _, hwM⟩, hw0⟩
  . simp only [projLin, mF, mUv, true_and] at hu hv ⊢; rw [D.emb_add]; exact hM.2.1 _ hu _ hv
  . simp only [projLin, mF, mUv, true_and] at hu; rw [← D.emb_Q]; exact hM.2.2 _ hu
lemma QLD.exB1L {S : QS} {L : FS S.V} {k d : ℕ} {minus : Bool}
    (D : QLD S L k d minus) (hL : S.LinS L) {v : S.V}
    (hv_orth : ∀ y ∈ L, S.B v y = 0) (U : FS D.W.V) :
    (∃ x ∈ D.liftLin U, S.B v x = 1) ↔ ∃ u ∈ U, D.W.B (D.proj v hv_orth) u = 1 := by
  constructor
  . rintro ⟨x, hx, hBx⟩; obtain ⟨⟨y, u⟩, h1, rfl⟩ := mI.mp hx; rw [mPr] at h1; refine ⟨u, h1.2, ?_⟩; rw [← D.proj_emb u, D.proj_B v (D.emb u) hv_orth (D.emb_orth u)]; rw [Bar, hv_orth y h1.1, zero_add] at hBx; exact hBx
  . rintro ⟨u, hu, hBu⟩; refine ⟨D.emb u, (D.mLLE hL U u).mpr hu, ?_⟩; rw [← D.proj_emb u, D.proj_B v (D.emb u) hv_orth (D.emb_orth u)] at hBu; exact hBu
def affChart (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (v : (W.link e f heQ hfQ hBef).V) : W.V :=
  f + W.sm2 ((W.link e f heQ hfQ hBef).Q v) e + v.1
lemma Q_affChart (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (v : (W.link e f heQ hfQ hBef).V) : W.Q (W.affChart e f heQ hfQ hBef v) = 0 := by
  unfold affChart; have hQ1 : W.Q (f + W.sm2 (W.Q v.1) e) = W.Q v.1 := by
    rw [Q_add, hfQ, Q_smul2, heQ, mul_zero, zero_add, Bsr, W.Bsy f e, hBef, mul_one, zero_add]
  have hB1 : W.B (f + W.sm2 (W.Q v.1) e) v.1 = 0 := by
    rw [B_add_left', Bsl, v.2.2, v.2.1, mul_zero, add_zero]
  change W.Q (f + W.sm2 (W.Q v.1) e + v.1) = 0; rw [Q_add, hQ1, hB1, add_zero]; exact z2as _
lemma B_e_affChart (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (v : (W.link e f heQ hfQ hBef).V) : W.B e (W.affChart e f heQ hfQ hBef v) = 1 := by
  unfold affChart; rw [Bar, Bar, hBef, Bsr, B_self, mul_zero, add_zero, v.2.1, add_zero]
lemma affChart_inj (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1) : fInj (W.affChart e f heQ hfQ hBef) := by
  intro v1 v2 h; unfold affChart at h; have hBf := cAg (W.B f) h; simp only [Bar, B_self, zero_add, Bsr, W.Bsy f e, hBef, mul_one, v1.2.2, v2.2.2, add_zero] at hBf; rw [hBf] at h; exact stE (add_left_cancel h)
lemma Q_affChart_add (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (v1 v2 : (W.link e f heQ hfQ hBef).V) :
    W.Q (W.affChart e f heQ hfQ hBef v1 + W.affChart e f heQ hfQ hBef v2) = (W.link e f heQ hfQ hBef).Q (v1 + v2) := by
  unfold affChart; set c := W.Q v1.1 + W.Q v2.1; have heq : (f + W.sm2 (W.Q v1.1) e + v1.1) + (f + W.sm2 (W.Q v2.1) e + v2.1) = W.sm2 c e + (v1.1 + v2.1) := by
    calc (f + W.sm2 (W.Q v1.1) e + v1.1) + (f + W.sm2 (W.Q v2.1) e + v2.1)
        = (f + f) + (W.sm2 (W.Q v1.1) e + W.sm2 (W.Q v2.1) e) + (v1.1 + v2.1) := by abel
      _ = W.sm2 c e + (v1.1 + v2.1) := by rw [W.char2, zero_add, smul2_add]
  change W.Q ((f + W.sm2 (W.Q v1.1) e + v1.1) + (f + W.sm2 (W.Q v2.1) e + v2.1)) = W.Q (v1.1 + v2.1); rw [heq, Q_add, Q_smul2, heQ, mul_zero, zero_add, Bsl, Bar, v1.2.1, v2.2.1]; simp
lemma affChart_add_triple (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    {v1 v2 v₃ : (W.link e f heQ hfQ hBef).V}
    (h12 : (W.link e f heQ hfQ hBef).Q (v1 + v2) = 0)
    (h13 : (W.link e f heQ hfQ hBef).Q (v1 + v₃) = 0)
    (h23 : (W.link e f heQ hfQ hBef).Q (v2 + v₃) = 0) :
    W.affChart e f heQ hfQ hBef (v1 + v2 + v₃) = W.affChart e f heQ hfQ hBef v1 + W.affChart e f heQ hfQ hBef v2 + W.affChart e f heQ hfQ hBef v₃ := by
  have hQ12 : W.B v1.1 v2.1 = W.Q v1.1 + W.Q v2.1 := by
    have h : W.Q v1.1 + W.Q v2.1 + W.B v1.1 v2.1 = 0 := by rw [← Q_add]; exact h12
    have h2 := cAg (· + (W.Q v1.1 + W.Q v2.1)) h; rw [zero_add, add_comm (W.Q v1.1 + W.Q v2.1), add_assoc, z2as, add_zero] at h2; exact h2
  have hQ13 : W.B v1.1 v₃.1 = W.Q v1.1 + W.Q v₃.1 := by
    have h : W.Q v1.1 + W.Q v₃.1 + W.B v1.1 v₃.1 = 0 := by rw [← Q_add]; exact h13
    have h2 := cAg (· + (W.Q v1.1 + W.Q v₃.1)) h; rw [zero_add, add_comm (W.Q v1.1 + W.Q v₃.1), add_assoc, z2as, add_zero] at h2; exact h2
  have hQ23 : W.B v2.1 v₃.1 = W.Q v2.1 + W.Q v₃.1 := by
    have h : W.Q v2.1 + W.Q v₃.1 + W.B v2.1 v₃.1 = 0 := by rw [← Q_add]; exact h23
    have h2 := cAg (· + (W.Q v2.1 + W.Q v₃.1)) h; rw [zero_add, add_comm (W.Q v2.1 + W.Q v₃.1), add_assoc, z2as, add_zero] at h2; exact h2
  have hQ123 : W.Q (v1.1 + v2.1 + v₃.1) = W.Q v1.1 + W.Q v2.1 + W.Q v₃.1 := by
    rw [Q_add, Q_add, B_add_left', hQ12, hQ13, hQ23]; rcases z2c (W.Q v1.1) with h1 | h1 <;> rcases z2c (W.Q v2.1) with h2 | h2 <;>
      rcases z2c (W.Q v₃.1) with h3 | h3 <;> simp [h1, h2, h3] <;> decide
  unfold affChart; change f + W.sm2 (W.Q (v1.1 + v2.1 + v₃.1)) e + (v1.1 + v2.1 + v₃.1) = (f + W.sm2 (W.Q v1.1) e + v1.1) + (f + W.sm2 (W.Q v2.1) e + v2.1) + (f + W.sm2 (W.Q v₃.1) e + v₃.1); rw [hQ123, smul2_add, smul2_add]
  calc f + (W.sm2 (W.Q v1.1) e + W.sm2 (W.Q v2.1) e + W.sm2 (W.Q v₃.1) e) + (v1.1 + v2.1 + v₃.1)
      = (f + (f + f)) + (W.sm2 (W.Q v1.1) e + W.sm2 (W.Q v2.1) e + W.sm2 (W.Q v₃.1) e) + (v1.1 + v2.1 + v₃.1) := by
          rw [W.char2, add_zero]
    _ = _ := by abel
def chS (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (A : FS (W.link e f heQ hfQ hBef).V) : FS W.V :=
  A.image (W.affChart e f heQ hfQ hBef) ∪ (A ×ˢ A).image (fun p => W.affChart e f heQ hfQ hBef p.1 + W.affChart e f heQ hfQ hBef p.2)
def ucS (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (U : FS W.V) : FS (W.link e f heQ hfQ hBef).V :=
  Finset.univ.filter (fun v => W.affChart e f heQ hfQ hBef v ∈ U)
lemma mem_chartSub_iff (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (A : FS (W.link e f heQ hfQ hBef).V) (v : (W.link e f heQ hfQ hBef).V) :
    W.affChart e f heQ hfQ hBef v ∈ W.chS e f heQ hfQ hBef A ↔ v ∈ A := by
  unfold chS; rw [mU, mI, mI]; constructor
  . rintro (⟨v', hv', heq⟩ | ⟨⟨v1, v2⟩, _, heq⟩)
    . exact (W.affChart_inj e f heQ hfQ hBef heq) ▸ hv'
    . exfalso; have hB := cAg (W.B e) heq; rw [Bar, B_e_affChart, B_e_affChart, B_e_affChart] at hB; exact absurd hB (by decide)
  . intro hv; exact Or.inl ⟨v, hv, rfl⟩
lemma cSub (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    (A1 A2 : FS (W.link e f heQ hfQ hBef).V) :
    W.chS e f heQ hfQ hBef A1 ⊆ W.chS e f heQ hfQ hBef A2 ↔ A1 ⊆ A2 := by
  constructor
  . intro h v hv; exact (W.mem_chartSub_iff e f heQ hfQ hBef A2 v).mp
      (h ((W.mem_chartSub_iff e f heQ hfQ hBef A1 v).mpr hv))
  . intro h x hx; unfold chS at hx ⊢; rcases mU.mp hx with h1 | h2
    . obtain ⟨v, hv, rfl⟩ := mI.mp h1; exact mUL _ (mIM _ (h hv))
    . obtain ⟨⟨v1, v2⟩, h12, rfl⟩ := mI.mp h2; rw [mPr] at h12; exact mUR _ (mIM _ (mPr.mpr ⟨h h12.1, h h12.2⟩))
lemma cInj (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1) : fInj (W.chS e f heQ hfQ hBef) := fun A1 A2 h => sAsy ((W.cSub e f heQ hfQ hBef A1 A2).mp h.subset)
    ((W.cSub e f heQ hfQ hBef A2 A1).mp h.symm.subset)
lemma sCh (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    {A : FS (W.link e f heQ hfQ hBef).V} (hA : (W.link e f heQ hfQ hBef).AffS A) :
    W.SingS (W.chS e f heQ hfQ hBef A) ∧
      ∃ u ∈ W.chS e f heQ hfQ hBef A, W.B e u = 1 := by
  obtain ⟨v0, hv₀⟩ := hA.1; have hv0_in : W.affChart e f heQ hfQ hBef v0 ∈ W.chS e f heQ hfQ hBef A := (W.mem_chartSub_iff e f heQ hfQ hBef A v0).mpr hv₀; have hv0_ne : W.affChart e f heQ hfQ hBef v0 ≠ 0 := fun h => by
    have hB := W.B_e_affChart e f heQ hfQ hBef v0; rw [h, Bzr] at hB; exact z01 hB
  refine ⟨⟨?_, ⟨_, hv0_in, hv0_ne⟩, ?_, ?_⟩, ⟨_, hv0_in, W.B_e_affChart e f heQ hfQ hBef v0⟩⟩
  . exact mUR _ (mI.mpr ⟨⟨v0, v0⟩, mPr.mpr ⟨hv₀, hv₀⟩, W.char2 _⟩)
  . intro x hx y hy; rcases mU.mp hx with h1 | h1 <;> rcases mU.mp hy with h2 | h2
    . obtain ⟨v1, hv₁, rfl⟩ := mI.mp h1; obtain ⟨v2, hv₂, rfl⟩ := mI.mp h2; exact mUR _ (mI.mpr ⟨⟨v1, v2⟩, mPr.mpr ⟨hv₁, hv₂⟩, rfl⟩)
    . obtain ⟨v1, hv₁, rfl⟩ := mI.mp h1; obtain ⟨⟨v2, v₃⟩, h23, rfl⟩ := mI.mp h2; rw [mPr] at h23; have h3 := W.affChart_add_triple e f heQ hfQ hBef (hA.2.2 v1 hv₁ v2 h23.1)
        (hA.2.2 v1 hv₁ v₃ h23.2) (hA.2.2 v2 h23.1 v₃ h23.2)
      refine mUL _ (mI.mpr ⟨v1 + v2 + v₃, hA.2.1 v1 hv₁ v2 h23.1 v₃ h23.2, ?_⟩); rw [h3]; abel
    . obtain ⟨⟨v1, v2⟩, h12, rfl⟩ := mI.mp h1; obtain ⟨v₃, hv₃, rfl⟩ := mI.mp h2; rw [mPr] at h12; have h3 := W.affChart_add_triple e f heQ hfQ hBef (hA.2.2 v1 h12.1 v2 h12.2)
        (hA.2.2 v1 h12.1 v₃ hv₃) (hA.2.2 v2 h12.2 v₃ hv₃)
      exact mUL _ (mI.mpr ⟨v1 + v2 + v₃, hA.2.1 v1 h12.1 v2 h12.2 v₃ hv₃, h3⟩)
    . obtain ⟨⟨v1, v2⟩, h12, rfl⟩ := mI.mp h1; obtain ⟨⟨v₃, v₄⟩, h34, rfl⟩ := mI.mp h2; rw [mPr] at h12 h34; have h3 := W.affChart_add_triple e f heQ hfQ hBef (hA.2.2 v1 h12.1 v2 h12.2)
        (hA.2.2 v1 h12.1 v₃ h34.1) (hA.2.2 v2 h12.2 v₃ h34.1)
      refine mUR _ (mI.mpr ⟨⟨v1 + v2 + v₃, v₄⟩, mPr.mpr ⟨hA.2.1 v1 h12.1 v2 h12.2 v₃ h34.1, h34.2⟩, ?_⟩); rw [h3]; abel
  . intro x hx; rcases mU.mp hx with h1 | h1
    . obtain ⟨v, _, rfl⟩ := mI.mp h1; exact W.Q_affChart e f heQ hfQ hBef v
    . obtain ⟨⟨v1, v2⟩, h12, rfl⟩ := mI.mp h1; rw [mPr] at h12; rw [Q_affChart_add]; exact hA.2.2 v1 h12.1 v2 h12.2
lemma cUc (W : QS) (e f : W.V) (heQ : W.Q e = 0) (hfQ : W.Q f = 0) (hBef : W.B e f = 1)
    {U : FS W.V} (hU : W.SingS U) (hBe : ∃ u ∈ U, W.B e u = 1) :
    (W.link e f heQ hfQ hBef).AffS (W.ucS e f heQ hfQ hBef U) ∧
      W.chS e f heQ hfQ hBef (W.ucS e f heQ hfQ hBef U) = U := by
  have hrep : ∀ u ∈ U, W.B e u = 1 -> ∃ v : (W.link e f heQ hfQ hBef).V, W.affChart e f heQ hfQ hBef v = u := by
    intro u hu hBu; have hBe_uf : W.B e (u + f) = 0 := by rw [Bar, hBu, hBef]; decide
    let v : (W.link e f heQ hfQ hBef).V := W.projPt e f heQ hfQ hBef (u + f) hBe_uf; have hQv : (W.link e f heQ hfQ hBef).Q v = W.B f u := by
      rw [Q_projPt, Q_add, hU.2.2.2 u hu, hfQ, W.Bsy u f]; simp
    refine ⟨v, ?_⟩; unfold affChart; rw [hQv]; change f + W.sm2 (W.B f u) e + (u + f + W.sm2 (W.B f (u + f)) e) = u; rw [Bar, B_self, add_zero]
    calc f + W.sm2 (W.B f u) e + (u + f + W.sm2 (W.B f u) e)
        = (f + f) + (W.sm2 (W.B f u) e + W.sm2 (W.B f u) e) + u := by abel
      _ = u := by rw [W.char2, W.char2, zero_add, zero_add]
  obtain ⟨u0, hu₀, hBu0⟩ := hBe; obtain ⟨v0, hv₀⟩ := hrep u0 hu₀ hBu0; have hAff : (W.link e f heQ hfQ hBef).AffS (W.ucS e f heQ hfQ hBef U) := by
    refine ⟨⟨v0, mF.mpr ⟨mUv _, hv₀ ▸ hu₀⟩⟩, ?_, ?_⟩
    . intro v1 hv₁ v2 hv₂ v₃ hv₃; simp only [ucS, mF, mUv, true_and] at hv₁ hv₂ hv₃ ⊢; have h12 : (W.link e f heQ hfQ hBef).Q (v1 + v2) = 0 := by
        rw [← Q_affChart_add]; exact hU.2.2.2 _ (hU.2.2.1 _ hv₁ _ hv₂)
      have h13 : (W.link e f heQ hfQ hBef).Q (v1 + v₃) = 0 := by
        rw [← Q_affChart_add]; exact hU.2.2.2 _ (hU.2.2.1 _ hv₁ _ hv₃)
      have h23 : (W.link e f heQ hfQ hBef).Q (v2 + v₃) = 0 := by
        rw [← Q_affChart_add]; exact hU.2.2.2 _ (hU.2.2.1 _ hv₂ _ hv₃)
      rw [W.affChart_add_triple e f heQ hfQ hBef h12 h13 h23]; exact hU.2.2.1 _ (hU.2.2.1 _ hv₁ _ hv₂) _ hv₃
    . intro v1 hv₁ v2 hv₂; simp only [ucS, mF, mUv, true_and] at hv₁ hv₂; rw [← Q_affChart_add]; exact hU.2.2.2 _ (hU.2.2.1 _ hv₁ _ hv₂)
  refine ⟨hAff, ?_⟩; ext x; constructor
  . intro hx; rcases mU.mp hx with h1 | h2
    . obtain ⟨v, hv, rfl⟩ := mI.mp h1; exact (mF.mp hv).2
    . obtain ⟨⟨v1, v2⟩, h12, rfl⟩ := mI.mp h2; rw [mPr] at h12; exact hU.2.2.1 _ (mF.mp h12.1).2 _ (mF.mp h12.2).2
  . intro hxU; rcases z2c (W.B e x) with h0 | h1
    . have hBux : W.B e (u0 + x) = 1 := by rw [Bar, hBu0, h0, add_zero]
      obtain ⟨v1, hv₁⟩ := hrep (u0 + x) (hU.2.2.1 u0 hu₀ x hxU) hBux; refine mUR _ (mI.mpr ⟨⟨v0, v1⟩, mPr.mpr ⟨mF.mpr ⟨mUv _, hv₀ ▸ hu₀⟩, mF.mpr ⟨mUv _, hv₁ ▸ hU.2.2.1 u0 hu₀ x hxU⟩⟩, ?_⟩); rw [hv₀, hv₁, acL]
    . obtain ⟨v, hv⟩ := hrep x hxU h1; exact mUL _ (mI.mpr ⟨v, mF.mpr ⟨mUv _, hv ▸ hxU⟩, hv⟩)
def lOA {S : QS} (B : FS S.V) : FS S.V := B ∪ (B ×ˢ B).image (fun p => p.1 + p.2)
def aSl (S : QS) (v0 : S.V) (M : FS S.V) : FS S.V := M.filter (fun x => S.B v0 x = 1)
lemma cAs {S : QS} {v0 : S.V} {M : FS S.V} (hM : S.LinS M)
    (hB : ∃ x ∈ M, S.B v0 x = 1) {d : ℕ} (hd : 1 ≤ d) (hMc : M.card = 2 ^ d) :
    (S.aSl v0 M).card = 2 ^ (d - 1) ∧
    (S.aSl v0 M).Nonempty ∧
    (∀ x ∈ S.aSl v0 M, ∀ y ∈ S.aSl v0 M, ∀ z ∈ S.aSl v0 M, x + y + z ∈ S.aSl v0 M) := by
  obtain ⟨x0, hx0M, hx0B⟩ := hB; let M0 := M.filter (fun x => S.B v0 x = 0)
  have hpart : M0 ∪ S.aSl v0 M = M := by
    ext x; simp only [M0, aSl, mU, mF]; constructor
    . rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    . intro hx; rcases z2c (S.B v0 x) with h0 | h1; exact Or.inl ⟨hx, h0⟩; exact Or.inr ⟨hx, h1⟩
  have hdisj : Disjoint M0 (S.aSl v0 M) := by
    rw [dL]; intro x h1 h2; have h0 := (mF.mp h1).2; have h1' := (mF.mp h2).2; rw [h0] at h1'; exact z01 h1'
  have hbij : M0.image (· + x0) = S.aSl v0 M := by
    ext x; simp only [M0, aSl, mI, mF]; constructor
    . rintro ⟨y, ⟨hyM, hyB⟩, rfl⟩; exact ⟨hM.2.1 y hyM x0 hx0M, by rw [Bar, hyB, hx0B, zero_add]⟩
    . rintro ⟨hxM, hxB⟩; exact ⟨x + x0, ⟨hM.2.1 x hxM x0 hx0M, by rw [Bar, hxB, hx0B]; decide⟩, acR S x x0⟩
  have hcard_eq : M0.card = (S.aSl v0 M).card := by
    rw [← hbij]; exact (cII M0 fun _ _ h => add_right_cancel h).symm
  have hsum : M0.card + (S.aSl v0 M).card = M.card := by
    rw [← cUD hdisj, hpart]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ d' => simp [pow_succ']
  refine ⟨by omega, ⟨x0, mF.mpr ⟨hx0M, hx0B⟩⟩, fun x hx y hy z hz => ?_⟩
  simp only [aSl, mF] at hx hy hz ⊢; exact ⟨hM.2.1 _ (hM.2.1 x hx.1 y hy.1) z hz.1, by rw [Bar, Bar, hx.2, hy.2, hz.2]; decide⟩
lemma asLo {S : QS} {v0 : S.V} {B : FS S.V}
    (hB : ∀ x ∈ B, S.B v0 x = 1) : S.aSl v0 (lOA B) = B := by
  ext x; simp only [aSl, lOA, mF, mU, mI, mPr]; constructor
  . rintro ⟨h1 | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hBx⟩
    . exact h1
    . rw [Bar, hB a ha, hB b hb] at hBx; exact absurd hBx (by decide)
  . intro hx; exact ⟨Or.inl hx, hB x hx⟩
lemma loAs {S : QS} {v0 : S.V} {M : FS S.V} (hM : S.LinS M)
    (hB : ∃ x ∈ M, S.B v0 x = 1) : lOA (S.aSl v0 M) = M := by
  obtain ⟨x0, hx0M, hx0B⟩ := hB; ext x; simp only [lOA, aSl, mU, mF, mI, mPr]; constructor
  . rintro (⟨hxM, _⟩ | ⟨⟨a, b⟩, ⟨⟨haM, _⟩, ⟨hbM, _⟩⟩, rfl⟩)
    . exact hxM
    . exact hM.2.1 a haM b hbM
  . intro hxM; rcases z2c (S.B v0 x) with h0 | h1
    . right; refine ⟨⟨x0, x0 + x⟩, ⟨⟨hx0M, hx0B⟩, ⟨hM.2.1 x0 hx0M x hxM, by rw [Bar, hx0B, h0, add_zero]⟩⟩, ?_⟩
      exact acL S x0 x
    . exact Or.inl ⟨hxM, h1⟩
lemma loSub {S : QS} {v0 : S.V} {B1 B2 : FS S.V}
    (h₁ : ∀ x ∈ B1, S.B v0 x = 1) (h₂ : ∀ x ∈ B2, S.B v0 x = 1) :
    lOA B1 ⊆ lOA B2 ↔ B1 ⊆ B2 := by
  constructor
  . intro h x hx; have h1 := h (mUL _ hx); have h2 : x ∈ S.aSl v0 (lOA B2) := mF.mpr ⟨h1, h₁ x hx⟩; rwa [asLo h₂] at h2
  . intro h x hx; rcases mU.mp hx with h1 | h2
    . exact mUL _ (h h1)
    . obtain ⟨⟨a, b⟩, hab, rfl⟩ := mI.mp h2; rw [mPr] at hab; exact mUR _ (mIM _ (mPr.mpr ⟨h hab.1, h hab.2⟩))
lemma sLo {S : QS} {v0 : S.V} {M B : FS S.V}
    (hM : S.LinS M) (hB : ASubO (S.aSl v0 M) B) :
    S.SingS (lOA B) /\ lOA B ⊆ M /\ lOA B ≠ M /\ ∃ x ∈ lOA B, S.B v0 x = 1 := by
  have hB1 : ∀ x ∈ B, S.B v0 x = 1 := fun x hx => (mF.mp (hB.2.1 hx)).2
  have hBM : ∀ x ∈ B, x ∈ M := fun x hx => (mF.mp (hB.2.1 hx)).1
  obtain ⟨x0, hx₀⟩ := hB.1; have hx00 : x0 ≠ 0 := fun h => by have := hB1 x0 hx₀; rw [h, Bzr] at this; exact z01 this
  have hsubM : lOA B ⊆ M := fun x hx => by
    rcases mU.mp hx with h1 | h2
    . exact hBM x h1
    . obtain ⟨⟨a, b⟩, hab, rfl⟩ := mI.mp h2; rw [mPr] at hab; exact hM.2.1 a (hBM a hab.1) b (hBM b hab.2)
  refine ⟨⟨mUR _ (mI.mpr ⟨⟨x0, x0⟩, mPr.mpr ⟨hx₀, hx₀⟩, S.char2 _⟩), ⟨x0, mUL _ hx₀, hx00⟩, ?_, fun x hx => hM.2.2 x (hsubM hx)⟩, hsubM, fun heq => hB.2.2.1 (by rw [← asLo hB1, heq]), ⟨x0, mUL _ hx₀, hB1 x0 hx₀⟩⟩
  intro x hx y hy; rcases mU.mp hx with h1 | h1 <;> rcases mU.mp hy with h2 | h2
  . exact mUR _ (mI.mpr ⟨⟨x, y⟩, mPr.mpr ⟨h1, h2⟩, rfl⟩)
  . obtain ⟨⟨a, b⟩, hab, rfl⟩ := mI.mp h2; rw [mPr] at hab; have hmem := hB.2.2.2 x h1 a hab.1 b hab.2; rw [add_assoc] at hmem; exact mUL _ hmem
  . obtain ⟨⟨a, b⟩, hab, rfl⟩ := mI.mp h1; rw [mPr] at hab; exact mUL _ (hB.2.2.2 a hab.1 b hab.2 y h2)
  . obtain ⟨⟨a, b⟩, hab, rfl⟩ := mI.mp h1; rw [mPr] at hab; obtain ⟨⟨c, d⟩, hcd, rfl⟩ := mI.mp h2; rw [mPr] at hcd; refine mUR _ (mI.mpr ⟨⟨a + b + c, d⟩, mPr.mpr ⟨hB.2.2.2 a hab.1 b hab.2 c hcd.1, hcd.2⟩, by dsimp only; abel⟩)
def DXEl (S : QS) (v0 : S.V) (M : FS S.V) : Prop := S.SingS M /\ ∃ x ∈ M, S.B v0 x = 1
def MaxDX (S : QS) (v0 : S.V) (r : ℕ) (σ : FS (FS S.V)) : Prop := (∀ M ∈ σ, S.DXEl v0 M) /\ ChF σ /\ σ.card = r
def MaxA (S : QS) (r : ℕ) (σ : FS (FS S.V)) : Prop := (∀ U ∈ σ, S.AffS U) /\ ChF σ /\ σ.card = r + 1
lemma afDm {r k : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r)
    {σ : FS (FS S.V)} (hσ : S.MaxA r σ) :
    ∀ d ≤ r, ∃ U ∈ σ, U.card = 2 ^ d /\ ∀ V ∈ σ, V.card = 2 ^ d -> V = U := by
  have hsub : σ.image Finset.card ⊆ (Finset.range (r + 1)).image (fun d => 2 ^ d) := by
    intro n hn; obtain ⟨U, hU, rfl⟩ := mI.mp hn; obtain ⟨d, hdr, hdc⟩ := cAff hT hr (hσ.1 U hU); exact mI.mpr ⟨d, mRg.mpr (by omega), hdc.symm⟩
  have hinj : sIO Finset.card (σ : Set (FS S.V)) := by
    intro A hA B hB hAB; rcases hσ.2.1 A hA B hB with h | h
    . exact eqSC h (le_of_eq hAB.symm)
    . exact (eqSC h (le_of_eq hAB)).symm
  have hpow_inj : fInj (fun d : ℕ => 2 ^ d) := p2inj
  have hcard_rhs : ((Finset.range (r + 1)).image (fun d => 2 ^ d)).card = r + 1 := by
    rw [cII _ hpow_inj, fCRg]
  have himg_eq : σ.image Finset.card = (Finset.range (r + 1)).image (fun d => 2 ^ d) := eqSC hsub (by rw [cIO hinj, hσ.2.2, hcard_rhs])
  intro d hdr; have hmem : 2 ^ d ∈ σ.image Finset.card := by
    rw [himg_eq]; exact mI.mpr ⟨d, mRg.mpr (by omega), rfl⟩
  obtain ⟨U, hU, hUc⟩ := mI.mp hmem; exact ⟨U, hU, hUc, fun V hV hVc => hinj hV hU (hVc.trans hUc.symm)⟩
lemma dxDm {r k : ℕ} {S : QS} {minus : Bool} {v0 : S.V}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r)
    {σ : FS (FS S.V)} (hσ : S.MaxDX v0 r σ) :
    ∀ d, 1 ≤ d -> d ≤ r -> ∃ M ∈ σ, M.card = 2 ^ d /\ ∀ N ∈ σ, N.card = 2 ^ d -> N = M := by
  have hsub : σ.image Finset.card ⊆ (Finset.Icc 1 r).image (fun d => 2 ^ d) := by
    intro n hn; obtain ⟨M, hM, rfl⟩ := mI.mp hn; obtain ⟨d, hdr, hdc⟩ := cLin r S k minus hT hr (toLin (hσ.1 M hM).1); have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      obtain ⟨x, hxM, hx0⟩ := (hσ.1 M hM).1.2.1; have h2 : 2 ≤ M.card := by
        have hsub2 : ({0, x} : FS S.V) ⊆ M := by
          intro z hz; simp only [mIn, mS] at hz; rcases hz with rfl | rfl; exact (hσ.1 M hM).1.1; exact hxM
        have hc2 : ({0, x} : FS S.V).card = 2 := by simp [hx0.symm]
        exact hc2 ▸ cLC hsub2
      rw [hdc, hd0] at h2; omega
    exact mI.mpr ⟨d, mIc.mpr ⟨hd1, hdr⟩, hdc.symm⟩
  have hinj : sIO Finset.card (σ : Set (FS S.V)) := by
    intro A hA B hB hAB; rcases hσ.2.1 A hA B hB with h | h
    . exact eqSC h (le_of_eq hAB.symm)
    . exact (eqSC h (le_of_eq hAB)).symm
  have hpow_inj : fInj (fun d : ℕ => 2 ^ d) := p2inj
  have hcard_rhs : ((Finset.Icc 1 r).image (fun d => 2 ^ d)).card = r := by
    rw [cII _ hpow_inj, Nat.card_Icc]; omega
  have himg_eq : σ.image Finset.card = (Finset.Icc 1 r).image (fun d => 2 ^ d) := eqSC hsub (by rw [cIO hinj, hσ.2.2, hcard_rhs])
  intro d hd1 hdr; have hmem : 2 ^ d ∈ σ.image Finset.card := by
    rw [himg_eq]; exact mI.mpr ⟨d, mIc.mpr ⟨hd1, hdr⟩, rfl⟩
  obtain ⟨M, hM, hMc⟩ := mI.mp hmem; exact ⟨M, hM, hMc, fun N hN hNc => hinj hN hM (hNc.trans hMc.symm)⟩
lemma shDF0 {r k : ℕ} {S : QS} {minus : Bool} {v0 p1 : S.V}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr2 : 2 ≤ r)
    (hp1S : p1 ∈ S.aS) (hp1B : S.B v0 p1 = 1) :
    let X1 := S.aS.filter (fun x => S.B v0 x = 1 /\ S.B p1 x = 0)
    ∃ F0 : List (FS (FS S.V)), PSh (r - 1) F0 ∧
      ∀ σ, σ ∈ F0 ↔ S.MaxDX v0 r σ /\ ∃ x ∈ X1, S.sL x ∈ σ := by
  intro X1; have hk1 : 1 ≤ k := by cases minus <;> simp at hr <;> omega
  have hm : minus = false \/ 2 ≤ k := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
  have hrW : (if minus then k - 1 - 1 else k - 1) = r - 1 := by
    cases minus <;> simp at hr ⊢ <;> omega
  have hp1X1 : p1 ∈ X1 := mF.mpr ⟨hp1S, hp1B, B_self S p1⟩; have hpts_ex : ∃ pts : List S.V, pts.Nodup /\ (∀ x, x ∈ pts ↔ x ∈ X1) ∧
      ∀ h0 : 0 < pts.length, pts[0] = p1 := by
    refine ⟨p1 :: (X1.erase p1).toList, List.nodup_cons.mpr ⟨by simp, nTL _⟩, fun x => ?_, fun _ => rfl⟩
    simp only [List.mem_cons, mTL, mE]; exact ⟨by rintro (rfl | ⟨_, h⟩); exact hp1X1; exact h, fun h => by by_cases hxp : x = p1; exact Or.inl hxp; exact Or.inr ⟨hxp, h⟩⟩
  obtain ⟨pts, hpNd, hpts_mem, hpts0⟩ := hpts_ex; set N := pts.length; have hN : 0 < N := List.length_pos_of_mem ((hpts_mem p1).mpr hp1X1); have hpt_X1 : ∀ t : Fin N, pts[t.1] ∈ X1 := fun t => (hpts_mem pts[t.1]).mp (lGEM t.2)
  have hpt_sing : ∀ t : Fin N, pts[t.1] ∈ S.aS := fun t => (mF.mp (hpt_X1 t)).1
  have hptS : ∀ t : Fin N, pts[t.1] ≠ 0 /\ S.Q pts[t.1] = 0 := fun t => by
    simpa [aS] using hpt_sing t
  have hpartner : ∀ t : Fin N, ∃ q : S.V, q ≠ 0 /\ S.Q q = 0 /\ S.B pts[t.1] q = 1 := fun t => S.exPt (hptS t).1 (hptS t).2
  let q_of : Fin N -> S.V := fun t => Classical.choose (hpartner t)
  have hq_spec : ∀ t : Fin N, q_of t ≠ 0 /\ S.Q (q_of t) = 0 /\ S.B pts[t.1] (q_of t) = 1 := fun t => Classical.choose_spec (hpartner t)
  let W_of : Fin N -> QS := fun t => S.link pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
  let lift_of : (t : Fin N) -> FS (W_of t).V -> FS S.V := fun t => S.liftSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
  let prev_pts : Fin N -> FS S.V := fun t => (pts.take t.1).toFinset
  let I_link : (t : Fin N) -> FS (W_of t).V := fun t =>
    if t.1 = 0 then (W_of t).aS
    else (W_of t).aS.filter (fun w => w.1 ∈ prev_pts t \/ w.1 + pts[t.1] ∈ prev_pts t)
  have hI_good : ∀ t : Fin N, I_link t = (W_of t).aS ∨
      ∃ wstar ∈ I_link t, I_link t ⊆ (W_of t).aS /\ ∀ w ∈ I_link t, (W_of t).B wstar w = 0 := by
    intro t; by_cases ht0 : t.1 = 0
    . left; simp [I_link, ht0]
    . right; have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht0; have hp1_prev : p1 ∈ prev_pts t := by
        simp only [prev_pts, lMTF, lMGE]; exact ⟨0, by simp [List.length_take]; omega, by rw [List.getElem_take]; exact hpts0 hN⟩
      have hne_p1 : pts[t.1] ≠ p1 := by
        intro heq; have heq0 : pts[t.1] = pts[0] := by rw [heq, hpts0 hN]
        have := (lNI hpNd).mp heq0; omega
      have hB_t_p1 : S.B pts[t.1] p1 = 0 := by rw [S.Bsy]; exact (mF.mp (hpt_X1 t)).2.2
      let wstar : (W_of t).V := S.projPt pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2 p1 hB_t_p1; have hwstar_sing : wstar ∈ (W_of t).aS := by
        simp only [aS, mF, mUv, true_and]; refine ⟨fun h0 => ?_, by rw [Q_projPt]; exact (mF.mp hp1S).2.2⟩
        rcases (projPt_eq_zero_iff S _ _ _ _ _ p1 hB_t_p1).mp h0 with h | h
        . exact (mF.mp hp1S).2.1 h
        . exact hne_p1 h.symm
      have hwstar_mem : wstar ∈ I_link t := by
        simp only [I_link, ht0, ↓reduceIte, mF]; refine ⟨hwstar_sing, ?_⟩; change p1 + S.sm2 (S.B (q_of t) p1) pts[t.1] ∈ prev_pts t ∨
          p1 + S.sm2 (S.B (q_of t) p1) pts[t.1] + pts[t.1] ∈ prev_pts t
        rcases z2c (S.B (q_of t) p1) with h0 | h1
        . left; rw [h0, smul2_zero, add_zero]; exact hp1_prev
        . right; rw [h1, smul2_one, acR]; exact hp1_prev
      refine ⟨wstar, hwstar_mem, by simp [I_link, ht0, Finset.filter_subset], fun w hw => ?_⟩
      simp only [I_link, ht0, ↓reduceIte, mF] at hw; have hBw : S.B p1 w.1 = 0 := by
        have hprev_B0 : ∀ x ∈ prev_pts t, S.B p1 x = 0 := fun x hx =>
          (mF.mp ((hpts_mem x).mp (List.mem_of_mem_take (lMTF.mp hx)))).2.2
        rcases hw.2 with h1 | h2
        . exact hprev_B0 w.1 h1
        . have hsum := hprev_B0 (w.1 + pts[t.1]) h2; rw [Bar, (mF.mp (hpt_X1 t)).2.2, add_zero] at hsum; exact hsum
      change S.B (p1 + S.sm2 (S.B (q_of t) p1) pts[t.1]) w.1 = 0; rw [B_add_left', Bsl, hBw, w.2.1, mul_zero, add_zero]
  have hIH_ex : ∀ t : Fin N, ∃ (G1 G2 : List (FS (FS (W_of t).V))), PSh (r - 1 - 1) (G1 ++ G2) ∧
        (∀ σ, σ ∈ G1 ++ G2 ↔ (W_of t).MaxL (r - 1) σ) ∧
        (∀ σ, σ ∈ G1 ↔ (W_of t).MaxL (r - 1) σ /\ ∃ w ∈ I_link t, (W_of t).sL w ∈ σ) := fun t => by
    obtain ⟨G1, G2, h1, h2, h3, _⟩ := shLP (r - 1) (W_of t) (k - 1) minus
        (S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2)
        hrW (by omega) (I_link t) (hI_good t)
    exact ⟨G1, G2, h1, h2, h3⟩
  let G1_of : (t : Fin N) -> List (FS (FS (W_of t).V)) := fun t => Classical.choose (hIH_ex t)
  let G2_of : (t : Fin N) -> List (FS (FS (W_of t).V)) := fun t => Classical.choose (Classical.choose_spec (hIH_ex t))
  have hGS : ∀ t : Fin N, PSh (r - 1 - 1) (G1_of t ++ G2_of t) ∧
      (∀ σ, σ ∈ G1_of t ++ G2_of t ↔ (W_of t).MaxL (r - 1) σ) ∧
      (∀ σ, σ ∈ G1_of t ↔ (W_of t).MaxL (r - 1) σ /\ ∃ w ∈ I_link t, (W_of t).sL w ∈ σ) :=
    fun t => Classical.choose_spec (Classical.choose_spec (hIH_ex t))
  let L1 : Fin N -> List (FS (FS S.V)) := fun t => (G1_of t).map (Finset.image (lift_of t))
  let L2 : Fin N -> List (FS (FS S.V)) := fun t => (G2_of t).map (Finset.image (lift_of t))
  let b : Fin N -> FS S.V := fun t => S.sL pts[t.1]
  have hb_inj : fInj b := fun t1 t2 h =>
    Fin.ext ((lNI hpNd).mp (singLine_inj (hptS t1).1 (hptS t2).1 h))
  have hL_map : ∀ t : Fin N, L1 t ++ L2 t = (G1_of t ++ G2_of t).map (Finset.image (lift_of t)) := fun t => by simp [L1, L2, List.map_append]
  have hLsh : ∀ t : Fin N, PSh (r - 1 - 1) (L1 t ++ L2 t) := fun t => by
    rw [hL_map t]; exact (mapS (hGS t).1 (lift_of t) (fun _ _ _ _ x _ y _ h => liftSub_inj S _ _ _ _ _ h)).1
  have hdisj : ∀ (t i : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t -> b i ∉ σ := by
    intro t i σ hσ hmem; rw [hL_map t] at hσ; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; obtain ⟨U, hU, heq⟩ := mI.mp hmem; exact liftSub_ne_singLine S _ _ _ _ _ ((((hGS t).2.1 τ).mp hτ).1 U hU) pts[i.1] heq
  have hLm : ∀ (t : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t ↔ (∀ U ∈ σ, S.SingS U /\ pts[t.1] ∈ U /\ U ≠ S.sL pts[t.1]) /\ ChF σ /\ σ.card = r - 1 := by
    intro t σ; rw [hL_map t, lMM]; constructor
    . rintro ⟨τ, hτ, rfl⟩; have hmax := ((hGS t).2.1 τ).mp hτ; refine ⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cII _ (liftSub_inj S _ _ _ _ _), hmax.2.2]⟩
      . obtain ⟨U', hU', rfl⟩ := mI.mp hU; exact ⟨isSingSub_liftSub S _ _ _ _ _ (hmax.1 U' hU'), p_mem_liftSub S _ _ _ _ _ (hmax.1 U' hU').1, liftSub_ne_singLine S _ _ _ _ _ (hmax.1 U' hU') pts[t.1]⟩
      . obtain ⟨A', hA', rfl⟩ := mI.mp hA; obtain ⟨B', hB', rfl⟩ := mI.mp hB; rcases hmax.2.1 A' hA' B' hB' with h | h
        . left; exact (lsSub S _ _ _ _ _ A' B').mpr h
        . right; exact (lsSub S _ _ _ _ _ B' A').mpr h
    . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (S.projSub pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2); have htIm : τ.image (lift_of t) = σ := by
        ext U; simp only [τ, mI]; constructor
        . rintro ⟨V, ⟨U0, hU₀, rfl⟩, rfl⟩; change S.liftSub _ _ _ _ _ (S.projSub _ _ _ _ _ U0) ∈ σ; rw [lsPs S _ _ _ _ _ (hsSb U0 hU₀).1 (hsSb U0 hU₀).2.1]; exact hU₀
        . intro hU; exact ⟨S.projSub _ _ _ _ _ U, ⟨U, hU, rfl⟩, lsPs S _ _ _ _ _ (hsSb U hU).1 (hsSb U hU).2.1⟩
      refine ⟨τ, ((hGS t).2.1 τ).mpr ⟨fun V hV => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
      . obtain ⟨U, hU, rfl⟩ := mI.mp hV; exact isSingSub_projSub S _ _ _ _ _ (hsSb U hU).1 (hsSb U hU).2.1 (hsSb U hU).2.2
      . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
        . left; intro w hw; exact mF.mpr ⟨mUv _, h (mF.mp hw).2⟩
        . right; intro w hw; exact mF.mpr ⟨mUv _, h (mF.mp hw).2⟩
      . have hc := cAg Finset.card htIm; rwa [cII _ (liftSub_inj S _ _ _ _ _), hsCd] at hc
  have hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [] := by
    intro t htpos; have hne : (I_link t).Nonempty := by
      rcases hI_good t with hfull | ⟨wstar, hw, _, _⟩
      . rw [hfull]; have hTW := S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2; have hc : 2 ≤ (W_of t).aS.card := cSg2 hTW (by omega)
        exact fCP.mp (by omega : 0 < (W_of t).aS.card)
      . exact ⟨wstar, hw⟩
    obtain ⟨w, hw⟩ := hne; have hw_sing : w ∈ (W_of t).aS := by
      simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte, mF] at hw; exact hw.1
    obtain ⟨τ, hτ_max, hτ_w, _⟩ := exML (r - 1) (W_of t) (k - 1) minus
      (S.hasType_link hT hk1 hm pts[t.1] (q_of t) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2)
      hrW (by omega) w hw_sing ∅ (by simp) (by simp [ChF])
    exact lNNm (lMMO (((hGS t).2.2 τ).mpr ⟨hτ_max, w, hw, hτ_w⟩))
  have hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i := by
    intro t htpos σ hσ; obtain ⟨τ, hτ_G1, rfl⟩ := lMM.mp hσ; obtain ⟨hτ_max, w, hw_I, hw_in_τ⟩ := ((hGS t).2.2 τ).mp hτ_G1; simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte, mF] at hw_I; have hex_x : ∃ x ∈ prev_pts t, x ∈ lift_of t ((W_of t).sL w) := by
      rcases hw_I.2 with h1 | h2
      . exact ⟨w.1, h1, mUL _ (mIM _ (by simp [sL]))⟩
      . exact ⟨w.1 + pts[t.1], h2, mUR _ (mIM _ (by simp [sL]))⟩
    obtain ⟨x, hx_prev, hx_lift⟩ := hex_x; obtain ⟨idx, hidx, hx_eq⟩ := lMGE.mp (lMTF.mp hx_prev); have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); let i : Fin N := ⟨idx, lt_trans hidx_lt t.2⟩; have hxi : pts[i.1] = x := by rw [← hx_eq, lGT]
    have hσ_t := (hLm t _).mp (lMAL _ (lMMO hτ_G1)); refine ⟨i, hidx_lt, (hLm i _).mpr ⟨fun U hU => ?_, hσ_t.2.1, hσ_t.2.2⟩⟩
    obtain ⟨U', hU', rfl⟩ := mI.mp hU; have hw_sub : (W_of t).sL w ⊆ U' := by
      rcases hτ_max.2.1 _ hw_in_τ _ hU' with h | h
      . exact h
      . rw [eqSL (hτ_max.1 U' hU') h]
    refine ⟨isSingSub_liftSub S _ _ _ _ _ (hτ_max.1 U' hU'), hxi.symm ▸ ((lsSub S _ _ _ _ _ _ _).mpr hw_sub) hx_lift, liftSub_ne_singLine S _ _ _ _ _ (hτ_max.1 U' hU') pts[i.1]⟩
  have hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 →
      ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ' := by
    intro t htpos σ hσ i hit τ hτ; by_cases hne : (τ ∩ σ).Nonempty
    . have hσ_t := (hLm t σ).mp (lMAR _ hσ); have hτ_i := (hLm i τ).mp hτ; have hne_pi : pts[i.1] ≠ pts[t.1] := fun h => by
        have := (lNI hpNd).mp h; omega
      have hi_prev : pts[i.1] ∈ prev_pts t := by
        simp only [prev_pts, lMTF, lMGE]; exact ⟨i.1, by simp [List.length_take]; exact ⟨hit, i.2⟩, by simp [List.getElem_take]⟩
      obtain ⟨τ'_W, hτ'_max, ⟨w', hw'_I, hτ'_w'⟩, hsub⟩ := lpEI hT hk1 hm hrW (by omega) (hptS t).2 (hq_spec t).2.1 (hq_spec t).2.2
          (hptS i).1 (hptS i).2 hne_pi hi_prev hne hσ_t.1 hσ_t.2.1 hτ_i.1
      have hw'_It : w' ∈ I_link t := by simp only [I_link, Nat.ne_of_gt htpos, ↓reduceIte]; exact hw'_I
      exact ⟨τ'_W.image (lift_of t), lMMO (((hGS t).2.2 τ'_W).mpr ⟨hτ'_max, w', hw'_It, hτ'_w'⟩), hsub⟩
    . rw [fNNE] at hne; obtain ⟨σ', hσ'⟩ := lEMn (L1 t) (hL1n t htpos); exact ⟨σ', hσ', by rw [hne]; exact eSb _⟩
  have hcc := coneS (r := r - 1) hN b hb_inj L1 L2 hLsh (by omega)
    hdisj hL1n hL1p hL2c
  refine ⟨(List.finRange N).flatMap (fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)), hcc.1, ?_⟩
  intro σ; simp only [lMFM, lMFR, true_and, lMM]; constructor
  . rintro ⟨t, σ₀, hσ₀, rfl⟩; have hσ₀' := (hLm t σ₀).mp hσ₀; have hb_not : b t ∉ σ₀ := hdisj t t σ₀ hσ₀; refine ⟨⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cIn hb_not, hσ₀'.2.2]; omega⟩, pts[t.1], hpt_X1 t, mInS _ _⟩
    . rcases mIn.mp hU with rfl | hU0
      . exact ⟨sLsng (hpt_sing t), pts[t.1], by simp [b, sL], (mF.mp (hpt_X1 t)).2.1⟩
      . exact ⟨(hσ₀'.1 U hU0).1, pts[t.1], (hσ₀'.1 U hU0).2.1, (mF.mp (hpt_X1 t)).2.1⟩
    . rcases mIn.mp hA with rfl | hA0 <;> rcases mIn.mp hB with rfl | hB0
      . left; exact sRfl
      . left; exact (sLsub (hσ₀'.1 B hB0).1).mpr (hσ₀'.1 B hB0).2.1
      . right; exact (sLsub (hσ₀'.1 A hA0).1).mpr (hσ₀'.1 A hA0).2.1
      . exact hσ₀'.2.1 A hA0 B hB0
  . rintro ⟨hmax, x, hxX1, hx_in⟩; obtain ⟨idx, hidx, hget⟩ := lMGE.mp ((hpts_mem x).mpr hxX1); let t : Fin N := ⟨idx, hidx⟩; have hbt : b t = S.sL x := by simp [b, t, hget]
    refine ⟨t, σ.erase (b t), (hLm t _).mpr ⟨fun U hU => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr (hbt ▸ hx_in), hmax.2.2]⟩, iEr (hbt ▸ hx_in)⟩
    have hUσ := mEr hU; have hUne := nEr hU; have hxU : x ∈ U := by
      rcases hmax.2.1 _ hx_in _ hUσ with h | h
      . exact (sLsub (hmax.1 U hUσ).1).mp h
      . exact absurd (eqSL (hmax.1 U hUσ).1 h) (hbt ▸ hUne)
    exact ⟨(hmax.1 U hUσ).1, hget.symm ▸ hxU, hUne⟩
lemma shAF0 {r k : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr1 : 1 ≤ r) :
    ∃ F0 : List (FS (FS S.V)), PSh r F0 ∧
      ∀ σ, σ ∈ F0 ↔ S.MaxA r σ /\ ∃ v : S.V, S.Q v = 0 /\ ({v} : FS S.V) ∈ σ := by
  let Z0 : FS S.V := Finset.univ.filter (fun v => S.Q v = 0)
  have h0Z : (0 : S.V) ∈ Z0 := mF.mpr ⟨mUv _, S.Q_zero⟩; have hpts_ex : ∃ pts : List S.V, pts.Nodup /\ (∀ v, v ∈ pts ↔ S.Q v = 0) ∧
      ∀ h0 : 0 < pts.length, pts[0] = 0 := by
    refine ⟨0 :: S.aS.toList, List.nodup_cons.mpr ⟨by simp [aS], nTL _⟩, fun v => ?_, fun _ => rfl⟩
    simp only [List.mem_cons, mTL, aS, mF, mUv, true_and]; exact ⟨by rintro (rfl | ⟨_, h⟩); exact S.Q_zero; exact h, fun h => by by_cases hv : v = 0; exact Or.inl hv; exact Or.inr ⟨hv, h⟩⟩
  obtain ⟨pts, hpNd, hpts_mem, hpts0⟩ := hpts_ex; set N := pts.length; have hN : 0 < N := List.length_pos_of_mem ((hpts_mem 0).mpr S.Q_zero); have hpt_Q : ∀ t : Fin N, S.Q pts[t.1] = 0 := fun t => (hpts_mem pts[t.1]).mp (lGEM t.2)
  let prev_pts : Fin N -> FS S.V := fun t => (pts.take t.1).toFinset
  let I_t : Fin N -> FS S.V := fun t =>
    if t.1 = 0 then S.aS
    else S.aS.filter (fun w => w + pts[t.1] ∈ prev_pts t)
  have hI_good : ∀ t : Fin N, I_t t = S.aS \/ ∃ pstar ∈ I_t t, I_t t ⊆ S.aS /\ ∀ w ∈ I_t t, S.B pstar w = 0 := by
    intro t; by_cases ht0 : t.1 = 0
    . left; simp [I_t, ht0]
    . right; have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht0; have h0_prev : (0 : S.V) ∈ prev_pts t := by
        simp only [prev_pts, lMTF, lMGE]; exact ⟨0, by simp [List.length_take]; omega, by rw [List.getElem_take]; exact hpts0 hN⟩
      have hpt_ne0 : pts[t.1] ≠ 0 := by
        intro h0; have heq0 : pts[t.1] = pts[0] := by rw [h0, hpts0 hN]
        have := (lNI hpNd).mp heq0; omega
      have hpt_sing : pts[t.1] ∈ S.aS := by simp [aS, hpt_ne0, hpt_Q t]
      have hpt_I : pts[t.1] ∈ I_t t := by
        simp only [I_t, ht0, ↓reduceIte, mF]; exact ⟨hpt_sing, by rw [S.char2]; exact h0_prev⟩
      refine ⟨pts[t.1], hpt_I, by simp [I_t, ht0, Finset.filter_subset], fun w hw => ?_⟩
      simp only [I_t, ht0, ↓reduceIte, mF] at hw; have hwQ : S.Q w = 0 := (mF.mp hw.1).2.2; have hsumQ : S.Q (w + pts[t.1]) = 0 := (hpts_mem _).mp (List.mem_of_mem_take (lMTF.mp hw.2)); have hQ := S.Q_add w pts[t.1]; rw [hsumQ, hwQ, hpt_Q t, S.Bsy w pts[t.1]] at hQ; simpa using hQ.symm
  have hIH_ex : ∀ t : Fin N, ∃ (G1 G2 : List (FS (FS S.V))), PSh (r - 1) (G1 ++ G2) ∧
        (∀ σ, σ ∈ G1 ++ G2 ↔ S.MaxL r σ) ∧
        (∀ σ, σ ∈ G1 ↔ S.MaxL r σ /\ ∃ p ∈ I_t t, S.sL p ∈ σ) := fun t => by
    obtain ⟨G1, G2, h1, h2, h3, _⟩ := shLP r S k minus hT hr hr1 (I_t t) (hI_good t); exact ⟨G1, G2, h1, h2, h3⟩
  let G1_of : Fin N -> List (FS (FS S.V)) := fun t => Classical.choose (hIH_ex t)
  let G2_of : Fin N -> List (FS (FS S.V)) := fun t => Classical.choose (Classical.choose_spec (hIH_ex t))
  have hGS : ∀ t : Fin N, PSh (r - 1) (G1_of t ++ G2_of t) ∧
      (∀ σ, σ ∈ G1_of t ++ G2_of t ↔ S.MaxL r σ) ∧
      (∀ σ, σ ∈ G1_of t ↔ S.MaxL r σ /\ ∃ p ∈ I_t t, S.sL p ∈ σ) :=
    fun t => Classical.choose_spec (Classical.choose_spec (hIH_ex t))
  let shift_of : Fin N -> FS S.V -> FS S.V := fun t M => M.image (· + pts[t.1])
  have hshJ : ∀ t : Fin N, fInj (shift_of t) := fun t => fImI (fun _ _ h => add_right_cancel h)
  let L1 : Fin N -> List (FS (FS S.V)) := fun t => (G1_of t).map (Finset.image (shift_of t))
  let L2 : Fin N -> List (FS (FS S.V)) := fun t => (G2_of t).map (Finset.image (shift_of t))
  let b : Fin N -> FS S.V := fun t => {pts[t.1]}
  have hb_inj : fInj b := fun t1 t2 h =>
    Fin.ext ((lNI hpNd).mp (Finset.singleton_injective h))
  have hL_map : ∀ t : Fin N, L1 t ++ L2 t = (G1_of t ++ G2_of t).map (Finset.image (shift_of t)) := fun t => by simp [L1, L2, List.map_append]
  have hLsh : ∀ t : Fin N, PSh (r - 1) (L1 t ++ L2 t) := fun t => by
    rw [hL_map t]; exact (mapS (hGS t).1 (shift_of t) (fun _ _ _ _ x _ y _ h => hshJ t h)).1
  have hdisj : ∀ (t i : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t -> b i ∉ σ := by
    intro t i σ hσ hmem; rw [hL_map t] at hσ; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; obtain ⟨M, hM, heq⟩ := mI.mp hmem; have hMsing := (((hGS t).2.1 τ).mp hτ).1 M hM; obtain ⟨x, hxM, hx0⟩ := hMsing.2.1; have h2 : 2 ≤ M.card := by
      have hsub : ({0, x} : FS S.V) ⊆ M := by
        intro z hz; simp only [mIn, mS] at hz; rcases hz with rfl | rfl; exact hMsing.1; exact hxM
      have hc2 : ({0, x} : FS S.V).card = 2 := by simp [hx0.symm]
      exact hc2 ▸ cLC hsub
    have hc := cAg Finset.card heq; rw [cTr, cSg] at hc; omega
  have hLm : ∀ (t : Fin N) (σ : FS (FS S.V)), σ ∈ L1 t ++ L2 t ↔ (∀ U ∈ σ, S.AffS U /\ pts[t.1] ∈ U /\ U ≠ {pts[t.1]}) /\ ChF σ /\ σ.card = r := by
    intro t σ; rw [hL_map t, lMM]; constructor
    . rintro ⟨τ, hτ, rfl⟩; have hmax := ((hGS t).2.1 τ).mp hτ; refine ⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cII _ (hshJ t), hmax.2.2]⟩
      . obtain ⟨M, hM, rfl⟩ := mI.mp hU; have hMs := hmax.1 M hM; refine ⟨affTr (toLin hMs) pts[t.1], mI.mpr ⟨0, hMs.1, zero_add _⟩, fun heq => ?_⟩
        obtain ⟨x, hxM, hx0⟩ := hMs.2.1; have hx_in : x + pts[t.1] ∈ ({pts[t.1]} : FS S.V) := heq ▸ mIM _ hxM; rw [mS] at hx_in; exact hx0 (by have h2 := cAg (· + pts[t.1]) hx_in; rwa [acR, S.char2] at h2)
      . obtain ⟨A', hA', rfl⟩ := mI.mp hA; obtain ⟨B', hB', rfl⟩ := mI.mp hB; rcases hmax.2.1 A' hA' B' hB' with h | h
        . left; exact iSI h
        . right; exact iSI h
    . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (shift_of t); have htIm : τ.image (shift_of t) = σ := by
        ext U; simp only [τ, mI]; constructor
        . rintro ⟨_, ⟨U0, hU₀, rfl⟩, rfl⟩; change (U0.image (· + pts[t.1])).image (· + pts[t.1]) ∈ σ; rwa [trEq]
        . intro hU; exact ⟨shift_of t U, ⟨U, hU, rfl⟩, trEq U _⟩
      refine ⟨τ, ((hGS t).2.1 τ).mpr ⟨fun M hM => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
      . obtain ⟨U, hU, rfl⟩ := mI.mp hM; have hlin := shLin (hsSb U hU).1 (hsSb U hU).2.1; have hex : ∃ y ∈ U, y ≠ pts[t.1] := by
          by_contra hall; push Not at hall
          exact (hsSb U hU).2.2 (fEqS.mpr ⟨(hsSb U hU).2.1, hall⟩)
        obtain ⟨y, hyU, hyne⟩ := hex; refine sIffL.mpr ⟨hlin, y + pts[t.1], mIM _ hyU, fun h0 => hyne ?_⟩
        have h2 := cAg (· + pts[t.1]) h0; rwa [acR, zero_add] at h2
      . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
        . left; exact iSI h
        . right; exact iSI h
      . have hc := cAg Finset.card htIm; rwa [cII _ (hshJ t), hsCd] at hc
  have hL1n : ∀ t : Fin N, 0 < t.1 -> L1 t ≠ [] := by
    intro t htpos; have hpt_ne0 : pts[t.1] ≠ 0 := by
      intro h0; have heq0 : pts[t.1] = pts[0] := by rw [h0, hpts0 hN]
      have := (lNI hpNd).mp heq0; omega
    have hpt_sing : pts[t.1] ∈ S.aS := by simp [aS, hpt_ne0, hpt_Q t]
    have h0_prev : (0 : S.V) ∈ prev_pts t := by
      simp only [prev_pts, lMTF, lMGE]; exact ⟨0, by simp [List.length_take]; omega, by rw [List.getElem_take]; exact hpts0 hN⟩
    have hpt_I : pts[t.1] ∈ I_t t := by
      simp only [I_t, Nat.ne_of_gt htpos, ↓reduceIte, mF]; exact ⟨hpt_sing, by rw [S.char2]; exact h0_prev⟩
    obtain ⟨τ, hτ_max, hτ_p, _⟩ := exML r S k minus hT hr hr1 pts[t.1] hpt_sing ∅ (by simp) (by simp [ChF])
    exact lNNm (lMMO (((hGS t).2.2 τ).mpr ⟨hτ_max, pts[t.1], hpt_I, hτ_p⟩))
  have hL1p : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L1 t, ∃ i : Fin N, i.1 < t.1 /\ σ ∈ L1 i ++ L2 i := by
    intro t htpos σ hσ; obtain ⟨τ, hτ_G1, rfl⟩ := lMM.mp hσ; obtain ⟨hτ_max, p, hp_I, hp_in⟩ := ((hGS t).2.2 τ).mp hτ_G1; simp only [I_t, Nat.ne_of_gt htpos, ↓reduceIte, mF] at hp_I; obtain ⟨idx, hidx, hx_eq⟩ := lMGE.mp (lMTF.mp hp_I.2); have hidx_lt : idx < t.1 := ltLL hidx (lTLl _ _); let i : Fin N := ⟨idx, lt_trans hidx_lt t.2⟩; have hxi : pts[i.1] = p + pts[t.1] := by rw [← hx_eq, lGT]
    have hσ_t := (hLm t _).mp (lMAL _ (lMMO hτ_G1)); refine ⟨i, hidx_lt, (hLm i _).mpr ⟨fun U hU => ?_, hσ_t.2.1, hσ_t.2.2⟩⟩
    obtain ⟨M, hM, rfl⟩ := mI.mp hU; have hpM : p ∈ M := by
      rcases hτ_max.2.1 _ hp_in _ hM with h | h
      . exact (sLsub (hτ_max.1 M hM)).mp h
      . rw [eqSL (hτ_max.1 M hM) h]; simp [sL]
    exact ⟨(hσ_t.1 _ hU).1, hxi.symm ▸ mIM _ hpM, fun heq => hdisj t i _ (lMAL _ (lMMO hτ_G1)) (by
        change ({pts[i.1]} : FS S.V) ∈ _; rw [← heq]; exact hU)⟩
  have hL2c : ∀ (t : Fin N), 0 < t.1 -> ∀ σ ∈ L2 t, ∀ (i : Fin N), i.1 < t.1 →
      ∀ τ ∈ L1 i ++ L2 i, ∃ σ' ∈ L1 t, τ ∩ σ ⊆ σ' := by
    intro t htpos σ hσ i hit τ hτ; by_cases hne : (τ ∩ σ).Nonempty
    . have hσ_t := (hLm t σ).mp (lMAR _ hσ); have hτ_i := (hLm i τ).mp hτ; obtain ⟨U0, hU₀⟩ := hne; have hU₀τ := (mIt.mp hU₀).1; have hU₀σ := (mIt.mp hU₀).2; let w' := pts[i.1] + pts[t.1]; have hw'_ne0 : w' ≠ 0 := by
        intro h0; have heq : pts[i.1] = pts[t.1] := by
          have h2 := cAg (· + pts[t.1]) h0; rwa [acR, zero_add] at h2
        have := (lNI hpNd).mp heq; omega
      have hw'_Q : S.Q w' = 0 := (hσ_t.1 U0 hU₀σ).1.2.2 _ (hτ_i.1 U0 hU₀τ).2.1 _ (hσ_t.1 U0 hU₀σ).2.1; have hw'_sing : w' ∈ S.aS := by simp [aS, hw'_ne0, hw'_Q]
      have hi_prev : pts[i.1] ∈ prev_pts t := by
        simp only [prev_pts, lMTF, lMGE]; exact ⟨i.1, by simp [List.length_take]; exact ⟨hit, i.2⟩, by simp [List.getElem_take]⟩
      have hw'_I : w' ∈ I_t t := by
        simp only [I_t, Nat.ne_of_gt htpos, ↓reduceIte, mF]; exact ⟨hw'_sing, by dsimp only [w']; rw [acR]; exact hi_prev⟩
      let C_lin := (τ ∩ σ).image (shift_of t); have hC_sub : ∀ M ∈ C_lin, S.SingS M /\ w' ∈ M := by
        intro M hM; obtain ⟨U, hU, rfl⟩ := mI.mp hM; have hUτ := (mIt.mp hU).1; have hUσ := (mIt.mp hU).2; have hw'_in : w' ∈ shift_of t U := mIM _ (hτ_i.1 U hUτ).2.1; exact ⟨sIffL.mpr ⟨shLin (hσ_t.1 U hUσ).1 (hσ_t.1 U hUσ).2.1, w', hw'_in, hw'_ne0⟩, hw'_in⟩
      have hC_ch : ChF C_lin := by
        intro A hA B hB; obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hσ_t.2.1 A0 (mIt.mp hA₀).2 B0 (mIt.mp hB₀).2 with h | h
        . left; exact iSI h
        . right; exact iSI h
      obtain ⟨τ', hτ'_max, hτ'_w', hC_sub_τ'⟩ := exML r S k minus hT hr hr1 w' hw'_sing C_lin hC_sub hC_ch; refine ⟨τ'.image (shift_of t), lMMO (((hGS t).2.2 τ').mpr ⟨hτ'_max, w', hw'_I, hτ'_w'⟩), fun U hU => ?_⟩
      exact mI.mpr ⟨shift_of t U, hC_sub_τ' (mIM _ hU), trEq U _⟩
    . rw [fNNE] at hne; obtain ⟨σ', hσ'⟩ := lEMn (L1 t) (hL1n t htpos); exact ⟨σ', hσ', by rw [hne]; exact eSb _⟩
  have hcc := coneS (r := r) hN b hb_inj L1 L2 hLsh hr1 hdisj hL1n hL1p hL2c; refine ⟨(List.finRange N).flatMap (fun t => (L1 t ++ L2 t).map (fun σ => insert (b t) σ)), hcc.1, ?_⟩
  intro σ; simp only [lMFM, lMFR, true_and, lMM]; constructor
  . rintro ⟨t, σ₀, hσ₀, rfl⟩; have hσ₀' := (hLm t σ₀).mp hσ₀; have hb_not : b t ∉ σ₀ := hdisj t t σ₀ hσ₀; refine ⟨⟨fun U hU => ?_, fun A hA B hB => ?_, by rw [cIn hb_not, hσ₀'.2.2]⟩, pts[t.1], hpt_Q t, mInS _ _⟩
    . rcases mIn.mp hU with rfl | hU0
      . exact affSgl S pts[t.1]
      . exact (hσ₀'.1 U hU0).1
    . rcases mIn.mp hA with rfl | hA0 <;> rcases mIn.mp hB with rfl | hB0
      . left; exact sRfl
      . left; exact sSub.mpr (hσ₀'.1 B hB0).2.1
      . right; exact sSub.mpr (hσ₀'.1 A hA0).2.1
      . exact hσ₀'.2.1 A hA0 B hB0
  . rintro ⟨hmax, v, hvQ, hv_in⟩; obtain ⟨idx, hidx, hget⟩ := lMGE.mp ((hpts_mem v).mpr hvQ); let t : Fin N := ⟨idx, hidx⟩; have hbt : b t = {v} := by simp [b, t, hget]
    refine ⟨t, σ.erase (b t), (hLm t _).mpr ⟨fun U hU => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr (hbt ▸ hv_in), hmax.2.2]; omega⟩, iEr (hbt ▸ hv_in)⟩
    have hUσ := mEr hU; have hUne := nEr hU; have hvU : v ∈ U := by
      rcases hmax.2.1 _ hv_in _ hUσ with h | h
      . exact sSub.mp h
      . obtain ⟨w, hw⟩ := (hmax.1 U hUσ).1; have hwv : w = v := mS.mp (h hw); have hEq : U = {v} := fEqS.mpr
          ⟨hwv ▸ hw, fun x hx => mS.mp (h hx)⟩
        exact absurd hEq (hbt ▸ hUne)
    exact ⟨hmax.1 U hUσ, hget.symm ▸ hvU, hUne⟩
lemma sAdj {S : QS} {M N : FS S.V} (hM : S.SingS M) (hN : S.SingS N)
    (hMN : M ⊆ N) {y : S.V} (hyN : y ∈ N) (hy_not : y ∉ M) :
    let M' := M ∪ M.image (· + y)
    S.SingS M' /\ M ⊆ M' /\ M' ⊆ N /\ y ∈ M' /\ M'.card = 2 * M.card := by
  intro M'; have hdisj : Disjoint M (M.image (· + y)) := by
    rw [dL]; intro x hxM hximg; obtain ⟨z, hzM, rfl⟩ := mI.mp hximg; have hyM : y ∈ M := by
      have h1 := hM.2.2.1 z hzM (z + y) hxM; rwa [acL] at h1
    exact hy_not hyM
  have hsubN : M' ⊆ N := by
    intro x hx; rcases mU.mp hx with h1 | h2
    . exact hMN h1
    . obtain ⟨z, hzM, rfl⟩ := mI.mp h2; exact hN.2.2.1 z (hMN hzM) y hyN
  have hM'_sing : S.SingS M' := by
    refine ⟨mUL _ hM.1, ⟨(hM.2.1.choose), mUL _ hM.2.1.choose_spec.1, hM.2.1.choose_spec.2⟩, fun a ha b hb => ?_, fun a ha => hN.2.2.2 a (hsubN ha)⟩
    rcases mU.mp ha with ha1 | ha2 <;> rcases mU.mp hb with hb1 | hb2
    . exact mUL _ (hM.2.2.1 a ha1 b hb1)
    . obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; exact mUR _ (mI.mpr ⟨a + b', hM.2.2.1 a ha1 b' hb'M, by abel⟩)
    . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; exact mUR _ (mI.mpr ⟨a' + b, hM.2.2.1 a' ha'M b hb1, by abel⟩)
    . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; refine mUL _ ?_; have heq : (a' + y) + (b' + y) = a' + b' := by
        calc (a' + y) + (b' + y) = a' + b' + (y + y) := by abel
          _ = a' + b' := by rw [S.char2, add_zero]
      rw [heq]; exact hM.2.2.1 a' ha'M b' hb'M
  refine ⟨hM'_sing, Finset.subset_union_left, hsubN, mUR _ (mI.mpr ⟨0, hM.1, zero_add y⟩), ?_⟩; rw [cUD hdisj, cTr]; omega
lemma memOR {r k : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r)
    {M : FS S.V} (hM : S.LinS M) (hMc : M.card = 2 ^ r)
    {p : S.V} (hpQ : S.Q p = 0) (horth : ∀ x ∈ M, S.B p x = 0) : p ∈ M := by
  by_contra hnot
  let M' := M ∪ M.image (· + p); have hdisj : Disjoint M (M.image (· + p)) := by
    rw [dL]; intro x hxM hximg; obtain ⟨z, hzM, rfl⟩ := mI.mp hximg; have hpM : p ∈ M := by have := hM.2.1 z hzM (z + p) hxM; rwa [acL] at this
    exact hnot hpM
  have hM' : S.LinS M' := by
    refine ⟨mUL _ hM.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    . rcases mU.mp ha with ha1 | ha2 <;> rcases mU.mp hb with hb1 | hb2
      . exact mUL _ (hM.2.1 a ha1 b hb1)
      . obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; exact mUR _ (mI.mpr ⟨a + b', hM.2.1 a ha1 b' hb'M, by abel⟩)
      . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; exact mUR _ (mI.mpr ⟨a' + b, hM.2.1 a' ha'M b hb1, by abel⟩)
      . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; refine mUL _ ?_; have heq : (a' + p) + (b' + p) = a' + b' := by
          calc (a' + p) + (b' + p) = a' + b' + (p + p) := by abel
            _ = a' + b' := by rw [S.char2, add_zero]
        rw [heq]; exact hM.2.1 a' ha'M b' hb'M
    . rcases mU.mp ha with ha1 | ha2
      . exact hM.2.2 a ha1
      . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; rw [Q_add, hM.2.2 a' ha'M, hpQ, S.Bsy a' p, horth a' ha'M]; decide
  obtain ⟨d, hdr, hdc⟩ := cLin r S k minus hT hr hM'; have hc : M'.card = 2 ^ (r + 1) := by
    rw [cUD hdisj, cTr, hMc, pow_succ']; ring
  rw [hc] at hdc; have heq := p2inj hdc; omega
lemma shD0 {r k d : ℕ} {S : QS} {minus : Bool} {v0 p1 : S.V}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr2 : 2 ≤ r)
    (hv0Q : S.Q v0 = 1) (hp1S : p1 ∈ S.aS) (hp1B : S.B v0 p1 = 1)
    (hd1 : 1 ≤ d) (hdr : d ≤ r - 1)
    (ih_aff : ∀ (W : QS) (k' : ℕ) (minus' : Bool) (r' : ℕ), r' < r -> W.HTyp k' minus' -> (if minus' then k' - 1 else k') = r' → ∃ F : List (FS (FS W.V)), PSh r' F /\ ∀ σ, σ ∈ F ↔ W.MaxA r' σ)
    {F_prev : List (FS (FS S.V))}
    (hF_sh : PSh (r - 1) F_prev)
    (hF_mem : ∀ σ, σ ∈ F_prev ↔ S.MaxDX v0 r σ /\ (∀ M ∈ σ, v0 + p1 ∉ M) ∧ ∀ M ∈ σ, (∀ x ∈ M, S.B (v0 + p1) x = 0) -> M.card < 2 ^ d) :
    ∃ F_next : List (FS (FS S.V)), PSh (r - 1) F_next ∧
      ∀ σ, σ ∈ F_next ↔ S.MaxDX v0 r σ /\ (∀ M ∈ σ, v0 + p1 ∉ M) ∧
        ∀ M ∈ σ, (∀ x ∈ M, S.B (v0 + p1) x = 0) -> M.card < 2 ^ (d + 1) := by
  classical
  let p1' := v0 + p1; have hp1'Q : S.Q p1' = 0 := by
    rw [Q_add, hv0Q, (mF.mp hp1S).2.2, hp1B]; decide
  have hp1'B : S.B v0 p1' = 1 := by rw [Bar, B_self, hp1B, zero_add]
  let D0 : FS (FS S.V) := Finset.univ.filter (fun M =>
    S.DXEl v0 M /\ M.card = 2 ^ d /\ p1' ∉ M /\ ∀ x ∈ M, S.B p1' x = 0)
  let apices : List (FS S.V) := D0.toList; have haNd : apices.Nodup := nTL D0; have hap_spec : ∀ M ∈ apices, S.DXEl v0 M /\ M.card = 2 ^ d /\ p1' ∉ M /\ ∀ x ∈ M, S.B p1' x = 0 := fun M hM => (mF.mp (mTL.mp hM)).2
  have hLkE : ∀ M : FS S.V, M ∈ D0 →
      ∃ L : List (FS (FS S.V)), PSh (r - 2) L ∧
        ∀ σ, σ ∈ L ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ≠ M /\ (N ⊆ M \/ (M ⊆ N /\ ∃ x ∈ N, S.B p1' x = 1))) ∧
          ChF σ /\ σ.card = r - 1 := by
    intro M hMD; have hM := (mF.mp hMD).2; have hMlin : S.LinS M := toLin hM.1.1; obtain ⟨D⟩ := exQL d S k minus hT (by omega) M hMlin hM.2.1
    have hp1'_orth : ∀ y ∈ M, S.B p1' y = 0 := hM.2.2.2; let ebar : D.W.V := D.proj p1' hp1'_orth; have he0 : ebar ≠ 0 := fun h0 => hM.2.2.1 ((D.proj_zero_iff p1' hp1'_orth).mp h0)
    have hebar_Q : D.W.Q ebar = 0 := by rw [D.proj_Q]; exact hp1'Q
    obtain ⟨fbar, _, hfbar_Q, hBef⟩ := D.W.exPt he0 hebar_Q; have hkd1 : 1 ≤ k - d := by cases minus <;> simp at hr <;> omega
    have hmd : minus = false \/ 2 ≤ k - d := by cases minus with | false => exact Or.inl rfl | true => exact Or.inr (by simp at hr; omega)
    set W' := D.W.link ebar fbar hebar_Q hfbar_Q hBef; have hTW' : W'.HTyp (k - d - 1) minus := D.W.hasType_link D.hType hkd1 hmd ebar fbar hebar_Q hfbar_Q hBef; have hrW' : (if minus then k - d - 1 - 1 else k - d - 1) = r - d - 1 := by
      cases minus <;> simp at hr ⊢ <;> omega
    obtain ⟨F_hi0, hFhS, hFhM⟩ := ih_aff W' (k - d - 1) minus (r - d - 1) (by omega) hTW' hrW'
    let mapHi : FS W'.V -> FS S.V := fun A => D.liftLin (D.W.chS ebar fbar hebar_Q hfbar_Q hBef A)
    have hmHj : fInj mapHi := (D.llInj hMlin).comp (D.W.cInj ebar fbar hebar_Q hfbar_Q hBef); let L_hi := F_hi0.map (Finset.image mapHi); have hLhS : PSh (r - d - 1) L_hi := (mapS hFhS mapHi (fun _ _ _ _ x _ y _ h => hmHj h)).1
    have hLhM : ∀ σ, σ ∈ L_hi ↔ (∀ N ∈ σ, S.DXEl v0 N /\ M ⊆ N /\ N ≠ M /\ ∃ x ∈ N, S.B p1' x = 1) ∧
        ChF σ /\ σ.card = r - d := by
      intro σ; rw [lMM]; constructor
      . rintro ⟨τ, hτ, rfl⟩; have hmax := (hFhM τ).mp hτ; refine ⟨fun N hN => ?_, fun A hA B hB => ?_, by rw [cII _ hmHj, hmax.2.2]; omega⟩
        . obtain ⟨A, hA, rfl⟩ := mI.mp hN; have hch := D.W.sCh ebar fbar hebar_Q hfbar_Q hBef (hmax.1 A hA); have hl := D.sLL hMlin hch.1; have hB1 : ∃ x ∈ mapHi A, S.B p1' x = 1 := (D.exB1L hMlin hp1'_orth _).mpr hch.2; obtain ⟨xM, hxM, hxMB⟩ := hM.1.2; exact ⟨⟨hl.1, xM, hl.2.1 hxM, hxMB⟩, hl.2.1, hl.2.2, hB1⟩
        . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
          . left; exact (D.llSub hMlin _ _).mpr ((D.W.cSub ebar fbar hebar_Q hfbar_Q hBef _ _).mpr h)
          . right; exact (D.llSub hMlin _ _).mpr ((D.W.cSub ebar fbar hebar_Q hfbar_Q hBef _ _).mpr h)
      . rintro ⟨hsSb, hsCh, hsCd⟩; let unmap : FS S.V -> FS W'.V := fun N => D.W.ucS ebar fbar hebar_Q hfbar_Q hBef (D.projLin N)
        have hround : ∀ N ∈ σ, mapHi (unmap N) = N := fun N hN => by
          have hNs := hsSb N hN; have hproj_s := D.sPL hMlin (toLin hNs.1.1) hNs.2.1 hNs.2.2.1; have hBe : ∃ u ∈ D.projLin N, D.W.B ebar u = 1 := (D.exB1L hMlin hp1'_orth (D.projLin N)).mp
              (by rw [D.llPrj (toLin hNs.1.1) hNs.2.1]; exact hNs.2.2.2)
          have hcu := D.W.cUc ebar fbar hebar_Q hfbar_Q hBef hproj_s hBe; dsimp only [mapHi, unmap]; rw [hcu.2, D.llPrj (toLin hNs.1.1) hNs.2.1]
        let τ := σ.image unmap; have htIm : τ.image mapHi = σ := by
          ext N; simp only [τ, mI]; constructor
          . rintro ⟨A, ⟨N0, hN0, rfl⟩, rfl⟩; rwa [hround N0 hN0]
          . intro hN; exact ⟨unmap N, ⟨N, hN, rfl⟩, hround N hN⟩
        refine ⟨τ, (hFhM τ).mpr ⟨fun A hA => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
        . obtain ⟨N, hN, rfl⟩ := mI.mp hA; have hNs := hsSb N hN; have hproj_s := D.sPL hMlin (toLin hNs.1.1) hNs.2.1 hNs.2.2.1; have hBe : ∃ u ∈ D.projLin N, D.W.B ebar u = 1 := (D.exB1L hMlin hp1'_orth (D.projLin N)).mp
              (by rw [D.llPrj (toLin hNs.1.1) hNs.2.1]; exact hNs.2.2.2)
          exact (D.W.cUc ebar fbar hebar_Q hfbar_Q hBef hproj_s hBe).1
        . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
          . left; exact (D.W.cSub ebar fbar hebar_Q hfbar_Q hBef _ _).mp
              ((D.llSub hMlin _ _).mp (by change mapHi (unmap A0) ⊆ mapHi (unmap B0); rw [hround A0 hA₀, hround B0 hB₀]; exact h))
          . right; exact (D.W.cSub ebar fbar hebar_Q hfbar_Q hBef _ _).mp
              ((D.llSub hMlin _ _).mp (by change mapHi (unmap B0) ⊆ mapHi (unmap A0); rw [hround B0 hB₀, hround A0 hA₀]; exact h))
        . have hc := cAg Finset.card htIm; rw [cII _ hmHj, hsCd] at hc; omega
    by_cases hd_eq1 : d = 1
    . refine ⟨L_hi, by convert hLhS using 1; omega, fun σ => ?_⟩
      rw [hLhM]; constructor
      . rintro ⟨hsub, hch, hc⟩; exact ⟨fun N hN => ⟨(hsub N hN).1, (hsub N hN).2.2.1, Or.inr ⟨(hsub N hN).2.1, (hsub N hN).2.2.2⟩⟩, hch, by omega⟩
      . rintro ⟨hsub, hch, hc⟩; refine ⟨fun N hN => ?_, hch, by omega⟩
        obtain ⟨hNd, hNne, hNM | ⟨hMN, hB1⟩⟩ := hsub N hN
        . exfalso; have h2 : 2 ≤ N.card := by
            obtain ⟨x, hxN, hx0⟩ := hNd.1.2.1; have hsub2 : ({0, x} : FS S.V) ⊆ N := fun z hz => by
              simp only [mIn, mS] at hz; rcases hz with rfl | rfl; exact hNd.1.1; exact hxN
            exact (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸ cLC hsub2
          exact hNne (eqSC hNM (by rw [hM.2.1, hd_eq1]; omega))
        . exact ⟨hNd, hMN, hNne, hB1⟩
    . have hd2 : 2 ≤ d := by omega
      have hslice := cAs hMlin hM.1.2 hd1 hM.2.1; obtain ⟨F_lo0, hFlS, hFlM⟩ := shAGO S.char2 hslice.2.1 hslice.2.2 (by omega : 1 ≤ d - 1) hslice.1
      let L_lo := F_lo0.map (Finset.image lOA); have hLlS : PSh (d - 2) L_lo := by
        have hsh := (mapS hFlS lOA (fun σ₁ h1 σ₂ h2 B1 hB1 B2 hB2 heq => ?_)).1
        . convert hsh using 1; omega
        . have h1' : ∀ x ∈ B1, S.B v0 x = 1 := fun x hx => (mF.mp ((((hFlM σ₁).mp h1).1 B1 hB1).2.1 hx)).2
          have h2' : ∀ x ∈ B2, S.B v0 x = 1 := fun x hx => (mF.mp ((((hFlM σ₂).mp h2).1 B2 hB2).2.1 hx)).2
          rw [← asLo h1', <- asLo h2', heq]
      have hLlM : ∀ σ, σ ∈ L_lo ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ⊆ M /\ N ≠ M) /\ ChF σ /\ σ.card = d - 1 := by
        intro σ; rw [lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := (hFlM τ).mp hτ; have hinj : sIO lOA (τ : Set (FS S.V)) := fun B1 h1 B2 h2 heq => by
            have h1' : ∀ x ∈ B1, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B1 h1).2.1 hx)).2
            have h2' : ∀ x ∈ B2, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B2 h2).2.1 hx)).2
            rw [← asLo h1', <- asLo h2', heq]
          refine ⟨fun N hN => ?_, fun A hA B hB => ?_, by rw [cIO hinj, hmax.2.2]⟩
          . obtain ⟨B, hB, rfl⟩ := mI.mp hN; have hl := sLo hMlin (hmax.1 B hB); exact ⟨⟨hl.1, hl.2.2.2⟩, hl.2.1, hl.2.2.1⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; have hA1 : ∀ x ∈ A0, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 A0 hA₀).2.1 hx)).2
            have hB1 : ∀ x ∈ B0, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B0 hB₀).2.1 hx)).2
            rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
            . left; exact (loSub hA1 hB1).mpr h
            . right; exact (loSub hB1 hA1).mpr h
        . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (S.aSl v0); have htIm : τ.image lOA = σ := by
            ext N; simp only [τ, mI]; constructor
            . rintro ⟨B, ⟨N0, hN0, rfl⟩, rfl⟩; rwa [loAs (toLin (hsSb N0 hN0).1.1) (hsSb N0 hN0).1.2]
            . intro hN; exact ⟨S.aSl v0 N, ⟨N, hN, rfl⟩, loAs (toLin (hsSb N hN).1.1) (hsSb N hN).1.2⟩
          have hinj : sIO lOA (τ : Set (FS S.V)) := fun B1 h1 B2 h2 heq => by
            obtain ⟨N1, _, rfl⟩ := mI.mp h1; obtain ⟨N2, _, rfl⟩ := mI.mp h2; have h1' : ∀ x ∈ S.aSl v0 N1, S.B v0 x = 1 := fun x hx => (mF.mp hx).2
            have h2' : ∀ x ∈ S.aSl v0 N2, S.B v0 x = 1 := fun x hx => (mF.mp hx).2
            rw [← asLo h1', <- asLo h2', heq]
          refine ⟨τ, (hFlM τ).mpr ⟨fun B hB => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
          . obtain ⟨N, hN, rfl⟩ := mI.mp hB; have hNs := hsSb N hN; obtain ⟨x0, hx0N, hx0B⟩ := hNs.1.2; refine ⟨⟨x0, mF.mpr ⟨hx0N, hx0B⟩⟩, fun x hx => mF.mpr ⟨hNs.2.1 (mF.mp hx).1, (mF.mp hx).2⟩, fun heq => hNs.2.2 (by rw [← loAs (toLin hNs.1.1) hNs.1.2, heq, loAs hMlin hM.1.2]), fun x hx y hy z hz => mF.mpr ⟨hNs.1.1.2.2.1 _ (hNs.1.1.2.2.1 x (mF.mp hx).1 y (mF.mp hy).1) z (mF.mp hz).1, by rw [Bar, Bar, (mF.mp hx).2, (mF.mp hy).2, (mF.mp hz).2]; decide⟩⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; exact fSF _ h
            . right; exact fSF _ h
          . have hc := cAg Finset.card htIm; rwa [cIO hinj, hsCd] at hc
      have hdPr : ∀ σ₁ ∈ L_lo, ∀ σ₂ ∈ L_hi, Disjoint σ₁ σ₂ := by
        intro σ₁ h1 σ₂ h2; rw [dL]; intro N hN1 hN2; have hlo := ((hLlM σ₁).mp h1).1 N hN1; have hhi := ((hLhM σ₂).mp h2).1 N hN2; exact hlo.2.2 (sAsy hlo.2.1 hhi.2.1)
      have hprod := prodS hLlS hLhS hdPr; refine ⟨L_lo.flatMap (fun σ₁ => L_hi.map (fun σ₂ => σ₁ ∪ σ₂)), by convert hprod.1 using 1; omega, fun σ => ?_⟩
      simp only [lMFM, lMM]; constructor
      . rintro ⟨σ₁, h1, σ₂, h2, rfl⟩; have hlo := (hLlM σ₁).mp h1; have hhi := (hLhM σ₂).mp h2; refine ⟨fun N hN => ?_, fun A hA B hB => ?_, ?_⟩
        . rcases mU.mp hN with hN1 | hN2
          . exact ⟨(hlo.1 N hN1).1, (hlo.1 N hN1).2.2, Or.inl (hlo.1 N hN1).2.1⟩
          . exact ⟨(hhi.1 N hN2).1, (hhi.1 N hN2).2.2.1, Or.inr ⟨(hhi.1 N hN2).2.1, (hhi.1 N hN2).2.2.2⟩⟩
        . rcases mU.mp hA with hA1 | hA2 <;> rcases mU.mp hB with hB1 | hB2
          . exact hlo.2.1 A hA1 B hB1
          . left; exact (hlo.1 A hA1).2.1.trans (hhi.1 B hB2).2.1
          . right; exact (hlo.1 B hB1).2.1.trans (hhi.1 A hA2).2.1
          . exact hhi.2.1 A hA2 B hB2
        . rw [cUD (hdPr σ₁ h1 σ₂ h2), hlo.2.2, hhi.2.2]; omega
      . rintro ⟨hsSb, hsCh, hsCd⟩; let σ₁ := σ.filter (fun N => N ⊆ M)
        let σ₂ := σ.filter (fun N => M ⊆ N)
        have hdisj12 : Disjoint σ₁ σ₂ := by
          rw [dL]; intro N h1 h2; exact (hsSb N (mF.mp h1).1).2.1
            (sAsy (mF.mp h1).2 (mF.mp h2).2)
        have hunion : σ₁ ∪ σ₂ = σ := by
          ext N; simp only [σ₁, σ₂, mU, mF]; constructor
          . rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
          . intro hN; rcases (hsSb N hN).2.2 with h | ⟨h, _⟩; exact Or.inl ⟨hN, h⟩; exact Or.inr ⟨hN, h⟩
        have hMnot : M ∉ σ := fun h => (hsSb M h).2.1 rfl
        have hfCh : S.MaxDX v0 r (insert M σ) := by
          refine ⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact hM.1; exact (hsSb N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hsCd]; omega⟩
          rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . rcases (hsSb B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
          . rcases (hsSb A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
          . exact hsCh A hA' B hB'
        have hσ₁_card : σ₁.card = d - 1 := by
          have hsub : σ₁.image Finset.card ⊆ (Finset.Icc 1 (d - 1)).image (fun j => 2 ^ j) := by
            intro n hn; obtain ⟨N, hN, rfl⟩ := mI.mp hn; have hNσ := (mF.mp hN).1; have hNM := (mF.mp hN).2; obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin (hsSb N hNσ).1.1); have hj1 : 1 ≤ j := by
              obtain ⟨x, hxN, hx0⟩ := (hsSb N hNσ).1.1.2.1; have h2 : 2 ≤ N.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
                cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hsSb N hNσ).1.1.1; exact hxN)
              by_contra h0; have : j = 0 := by omega
              rw [hjc, this] at h2; omega
            have hjlt : j < d := by
              have hlt : N.card < M.card := cLtC (ssN.mpr ⟨hNM, (hsSb N hNσ).2.1⟩); rw [hjc, hM.2.1] at hlt; exact p2lt.mp hlt
            exact mI.mpr ⟨j, mIc.mpr ⟨hj1, by omega⟩, hjc.symm⟩
          have hsup : (Finset.Icc 1 (d - 1)).image (fun j => 2 ^ j) ⊆ σ₁.image Finset.card := by
            intro n hn; obtain ⟨j, hj, rfl⟩ := mI.mp hn; obtain ⟨hj1, hjd⟩ := mIc.mp hj; obtain ⟨N, hN_ins, hNc, _⟩ := dxDm hT hr hfCh j hj1 (by omega)
            have hNne : N ≠ M := fun h => by
              rw [h, hM.2.1] at hNc; have := p2inj hNc; omega
            have hNσ : N ∈ σ := (mIn.mp hN_ins).resolve_left hNne; have hNM : N ⊆ M := by
              rcases (hsSb N hNσ).2.2 with h | ⟨h, _⟩
              . exact h
              . exfalso; have hle := cLC h; rw [hM.2.1, hNc] at hle; have := p2le.mp hle; omega
            exact mI.mpr ⟨N, mF.mpr ⟨hNσ, hNM⟩, hNc⟩
          have hinj : sIO Finset.card (σ₁ : Set (FS S.V)) := fun A hA B hB hAB => by
            rcases hsCh A (mF.mp hA).1 B (mF.mp hB).1 with h | h
            . exact eqSC h (le_of_eq hAB.symm)
            . exact (eqSC h (le_of_eq hAB)).symm
          rw [← cIO hinj, sAsy hsub hsup, cII _ p2inj, Nat.card_Icc]; omega
        have hσ₂_card : σ₂.card = r - d := by
          have hc := cAg Finset.card hunion; rw [cUD hdisj12, hσ₁_card, hsCd] at hc; omega
        refine ⟨σ₁, (hLlM σ₁).mpr ⟨fun N hN => ⟨(hsSb N (mF.mp hN).1).1, (mF.mp hN).2, (hsSb N (mF.mp hN).1).2.1⟩, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₁_card⟩, σ₂, (hLhM σ₂).mpr ⟨fun N hN => ?_, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₂_card⟩, hunion⟩
        have hNσ := (mF.mp hN).1; have hMN := (mF.mp hN).2; rcases (hsSb N hNσ).2.2 with hNM | ⟨_, hB1⟩
        . exact absurd (sAsy hNM hMN) (hsSb N hNσ).2.1
        . exact ⟨(hsSb N hNσ).1, hMN, (hsSb N hNσ).2.1, hB1⟩
  let L_of : FS S.V -> List (FS (FS S.V)) := fun M =>
    if h : M ∈ D0 then Classical.choose (hLkE M h) else []
  have hL_spec : ∀ M ∈ apices, PSh (r - 2) (L_of M) ∧
      ∀ σ, σ ∈ L_of M ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ≠ M /\ (N ⊆ M \/ (M ⊆ N /\ ∃ x ∈ N, S.B p1' x = 1))) ∧
        ChF σ /\ σ.card = r - 1 := fun M hM => by
    have hMD : M ∈ D0 := mTL.mp hM; simp only [L_of, hMD, ↓reduceDIte]; exact Classical.choose_spec (hLkE M hMD)
  have hab := appBs (r := r - 1) (by omega : 1 ≤ r - 1) hF_sh apices haNd L_of
    (fun M hM σ hσ hMin => ((hF_mem σ).mp hσ).2.2 M hMin (hap_spec M hM).2.2.2 |>.ne (hap_spec M hM).2.1)
    (fun M hM => by convert (hL_spec M hM).1 using 1; omega)
    (fun M' hM' M hM σ hσ hMin => by
      have hσs := ((hL_spec M hM).2 σ).mp hσ; have hM's := hap_spec M' hM'; have hMs := hap_spec M hM; have h1 := hσs.1 M' hMin; rcases h1.2.2 with hsub | ⟨hsub, x, hxM', hxB⟩
      . exact h1.2.1 (eqSC hsub (by rw [hMs.2.1, hM's.2.1]))
      . have h0 := hM's.2.2.2 x hxM'; rw [h0] at hxB; exact z01 hxB)
    (fun M hM σ hσ => by
      have hMs := hap_spec M hM; have hσs := ((hL_spec M hM).2 σ).mp hσ; have hMnot : M ∉ σ := fun h => (hσs.1 M h).2.1 rfl
      have hfCh : S.MaxDX v0 r (insert M σ) := by
        refine ⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact hMs.1; exact (hσs.1 N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hσs.2.2]; omega⟩
        rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
        . left; exact sRfl
        . rcases (hσs.1 B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
        . rcases (hσs.1 A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        . exact hσs.2.1 A hA' B hB'
      obtain ⟨N_hi, hNhi_ins, hNhc, _⟩ := dxDm hT hr hfCh (d + 1) (by omega) (by omega)
      have hNhi_neM : N_hi ≠ M := fun h => by
        rw [h, hMs.2.1] at hNhc; have := p2inj hNhc; omega
      have hNhi_σ : N_hi ∈ σ := (mIn.mp hNhi_ins).resolve_left hNhi_neM; have hMsN : M ⊆ N_hi /\ ∃ y ∈ N_hi, S.B p1' y = 1 := by
        rcases (hσs.1 N_hi hNhi_σ).2.2 with h | h
        . exfalso; have hle := cLC h; rw [hNhc, hMs.2.1] at hle; have := p2le.mp hle; omega
        . exact h
      obtain ⟨y, hyNhi, hyB1⟩ := hMsN.2; have hy_notM : y ∉ M := fun hyM => by have h0 := hMs.2.2.2 y hyM; rw [h0] at hyB1; exact z01 hyB1
      by_cases hd_eq1 : d = 1
      ·
        obtain ⟨x0, hx0M, hx0B⟩ := hMs.1.2; let z : S.V := if S.B v0 y = 1 then y else x0 + y; have hzNhi : z ∈ N_hi := by
          dsimp only [z]; split_ifs
          . exact hyNhi
          . exact (hσs.1 N_hi hNhi_σ).1.1.2.2.1 x0 (hMsN.1 hx0M) y hyNhi
        have hzB_v0 : S.B v0 z = 1 := by
          dsimp only [z]; split_ifs with h
          . exact h
          . rw [Bar, hx0B, (z2n1 _).mp h, add_zero]
        have hzB_p1' : S.B p1' z = 1 := by
          dsimp only [z]; split_ifs
          . exact hyB1
          . rw [Bar, hMs.2.2.2 x0 hx0M, hyB1, zero_add]
        have hz0 : z ≠ 0 := fun h => by rw [h, Bzr] at hzB_v0; exact z01 hzB_v0
        have hzQ : S.Q z = 0 := (hσs.1 N_hi hNhi_σ).1.1.2.2.2 z hzNhi; have hMpa : ∀ N ∈ σ, S.sL z ⊆ N := fun N hN => by
          have hNhs : N_hi ⊆ N := by
            rcases hσs.2.1 N_hi hNhi_σ N hN with h | h
            . exact h
            . obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hle := cLC h; rw [hjc, hNhc] at hle; have hjle : j ≤ d + 1 := p2le.mp hle; have hjgt : d < j := by
                rcases (hσs.1 N hN).2.2 with hNM | ⟨hMN, _⟩
                . have hlt := cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN).2.1⟩); rw [hjc, hMs.2.1, hd_eq1] at hlt; obtain ⟨x, hxN, hx0⟩ := (hσs.1 N hN).1.1.2.1; have h2 : 2 ≤ N.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
                    cLC (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact (hσs.1 N hN).1.1.1; exact hxN)
                  rw [hjc] at h2; omega
                . have hlt := cLtC (ssN.mpr ⟨hMN, (hσs.1 N hN).2.1.symm⟩); rw [hMs.2.1, hjc] at hlt; exact p2lt.mp hlt
              have hEq : N = N_hi := eqSC h (by rw [hjc, hNhc, (by omega : j = d + 1)])
              exact hEq.symm.subset
          exact (sLsub (hσs.1 N hN).1.1).mpr (hNhs hzNhi)
        have hM'_not : S.sL z ∉ σ := fun hmem => by
          have h2 := hMpa N_hi hNhi_σ; have hEq : S.sL z = M := by
            rcases (hσs.1 _ hmem).2.2 with hsub | ⟨hsub, _⟩
            . exact eqSC hsub (by rw [hMs.2.1, hd_eq1, cSL hz0]; norm_num)
            . exact (eqSC hsub (by rw [hMs.2.1, hd_eq1, cSL hz0]; norm_num)).symm
          have hzM : z ∈ M := hEq ▸ (by simp [sL])
          have h0 := hMs.2.2.2 z hzM; rw [h0] at hzB_p1'; exact z01 hzB_p1'
        refine ⟨insert (S.sL z) σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, sIn _ _⟩
        . intro N hN; rcases mIn.mp hN with rfl | hN'
          . exact ⟨sLsng (by simp [aS, hz0, hzQ]), z, by simp [sL], hzB_v0⟩
          . exact (hσs.1 N hN').1
        . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . left; exact hMpa B hB'
          . right; exact hMpa A hA'
          . exact hσs.2.1 A hA' B hB'
        . rw [cIn hM'_not, hσs.2.2]; omega
        . intro N hN hp_in; have hzN : z ∈ N := by
            rcases mIn.mp hN with rfl | hN'
            . simp [sL]
            . exact hMpa N hN' (by simp [sL])
          have hNs : S.SingS N := by
            rcases mIn.mp hN with rfl | hN'
            . exact sLsng (by simp [aS, hz0, hzQ])
            . exact (hσs.1 N hN').1.1
          have h0 := Bs0 hNs hp_in hzN; rw [h0] at hzB_p1'; exact z01 hzB_p1'
        . intro N hN horth; have hzN : z ∈ N := by
            rcases mIn.mp hN with rfl | hN'
            . simp [sL]
            . exact hMpa N hN' (by simp [sL])
          have h0 := horth z hzN; rw [h0] at hzB_p1'; exact absurd hzB_p1' z01
      ·
        obtain ⟨M_lo, hMlo_ins, hMlc, _⟩ := dxDm hT hr hfCh (d - 1) (by omega) (by omega)
        have hMlo_neM : M_lo ≠ M := fun h => by
          rw [h, hMs.2.1] at hMlc; have := p2inj hMlc; omega
        have hMlo_σ : M_lo ∈ σ := (mIn.mp hMlo_ins).resolve_left hMlo_neM; have hMlM : M_lo ⊆ M := by
          rcases (hσs.1 M_lo hMlo_σ).2.2 with h | ⟨h, _⟩
          . exact h
          . exfalso; have hle := cLC h; rw [hMs.2.1, hMlc] at hle; have := p2le.mp hle; omega
        let M' := M_lo ∪ M_lo.image (· + y); have hM' := sAdj (hσs.1 M_lo hMlo_σ).1.1 (hσs.1 N_hi hNhi_σ).1.1
          (hMlM.trans hMsN.1) hyNhi (fun h => hy_notM (hMlM h))
        have hM'_card : M'.card = 2 ^ d := by
          rw [hM'.2.2.2.2, hMlc]; cases d with | zero => omega | succ d' => simp [pow_succ']
        have hM'_not : M' ∉ σ := fun hmem => by
          rcases (hσs.1 M' hmem).2.2 with hsub | ⟨hsub, _⟩
          . exact hy_notM (hsub hM'.2.2.2.1)
          . exact hy_notM (by
              have hEq : M = M' := eqSC hsub (by rw [hMs.2.1, hM'_card])
              exact hEq ▸ hM'.2.2.2.1)
        have hMpc : ∀ N ∈ σ, N ⊆ M' \/ M' ⊆ N := fun N hN => by
          rcases (hσs.1 N hN).2.2 with hNM | ⟨hMN, _⟩
          . left; have hNsM : N ⊆ M_lo := by
              rcases hσs.2.1 N hN M_lo hMlo_σ with h | h
              . exact h
              . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hlt := cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN).2.1⟩); have hle := cLC h; rw [hjc, hMs.2.1] at hlt; rw [hMlc, hjc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : M_lo = N := eqSC h (by rw [hjc, hMlc, (by omega : j = d - 1)])
                exact hEq.symm.subset
            exact hNsM.trans hM'.2.1
          . right; have hNhs : N_hi ⊆ N := by
              rcases hσs.2.1 N_hi hNhi_σ N hN with h | h
              . exact h
              . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hlt := cLtC (ssN.mpr ⟨hMN, (hσs.1 N hN).2.1.symm⟩); have hle := cLC h; rw [hMs.2.1, hjc] at hlt; rw [hjc, hNhc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : N = N_hi := eqSC h (by rw [hjc, hNhc, (by omega : j = d + 1)])
                exact hEq.symm.subset
            exact hM'.2.2.1.trans hNhs
        refine ⟨insert M' σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, sIn _ _⟩
        . intro N hN; rcases mIn.mp hN with rfl | hN'
          . obtain ⟨x, hx, hxB⟩ := (hσs.1 M_lo hMlo_σ).1.2; exact ⟨hM'.1, x, hM'.2.1 hx, hxB⟩
          . exact (hσs.1 N hN').1
        . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . exact (hMpc B hB').symm
          . exact hMpc A hA'
          . exact hσs.2.1 A hA' B hB'
        . rw [cIn hM'_not, hσs.2.2]; omega
        . intro N hN hp_in; rcases mIn.mp hN with rfl | hN'
          . have h0 := Bs0 hM'.1 hp_in hM'.2.2.2.1; rw [h0] at hyB1; exact z01 hyB1
          . rcases (hσs.1 N hN').2.2 with hNM | ⟨_, x, hxN, hxB⟩
            . exact hMs.2.2.1 (hNM hp_in)
            . have h0 := Bs0 (hσs.1 N hN').1.1 hp_in hxN; rw [h0] at hxB; exact z01 hxB
        . intro N hN horth; rcases mIn.mp hN with rfl | hN'
          . have h0 := horth y hM'.2.2.2.1; rw [h0] at hyB1; exact absurd hyB1 z01
          . rcases (hσs.1 N hN').2.2 with hNM | ⟨_, x, hxN, hxB⟩
            . exact cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN').2.1⟩) |>.trans_eq hMs.2.1
            . have h0 := horth x hxN; rw [h0] at hxB; exact absurd hxB z01)
  refine ⟨F_prev ++ apices.flatMap (fun M => (L_of M).map (fun σ => insert M σ)), hab.1, fun σ => ?_⟩
  simp only [lMA, lMFM, lMM]; constructor
  . rintro (hprev | ⟨M, hM, σ₀, hσ₀, rfl⟩)
    . have hp := (hF_mem σ).mp hprev; exact ⟨hp.1, hp.2.1, fun N hN horth => lt_trans (hp.2.2 N hN horth) (p2ltR (Nat.lt_succ_self d))⟩
    . have hMs := hap_spec M hM; have hσs := ((hL_spec M hM).2 σ₀).mp hσ₀; have hMnot : M ∉ σ₀ := fun h => (hσs.1 M h).2.1 rfl
      refine ⟨⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact hMs.1; exact (hσs.1 N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hσs.2.2]; omega⟩, fun N hN hp_in => ?_, fun N hN horth => ?_⟩
      . rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
        . left; exact sRfl
        . rcases (hσs.1 B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
        . rcases (hσs.1 A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        . exact hσs.2.1 A hA' B hB'
      . rcases mIn.mp hN with rfl | hN'
        . exact hMs.2.2.1 hp_in
        . rcases (hσs.1 N hN').2.2 with hNM | ⟨_, x, hxN, hxB⟩
          . exact hMs.2.2.1 (hNM hp_in)
          . have h0 := Bs0 (hσs.1 N hN').1.1 hp_in hxN; rw [h0] at hxB; exact z01 hxB
      . rcases mIn.mp hN with rfl | hN'
        . rw [hMs.2.1]; exact p2ltR (Nat.lt_succ_self d)
        . rcases (hσs.1 N hN').2.2 with hNM | ⟨_, x, hxN, hxB⟩
          . exact lt_of_le_of_lt (cLC hNM |>.trans_eq hMs.2.1)
              (p2ltR (Nat.lt_succ_self d))
          . have h0 := horth x hxN; rw [h0] at hxB; exact absurd hxB z01
  . rintro ⟨hmax, hnot_p, horth_lt⟩; by_cases hprev : ∀ N ∈ σ, (∀ x ∈ N, S.B p1' x = 0) -> N.card < 2 ^ d
    . exact Or.inl ((hF_mem σ).mpr ⟨hmax, hnot_p, hprev⟩)
    . right; push Not at hprev; obtain ⟨M, hMσ, hMorth, hMge⟩ := hprev; have hMlt := horth_lt M hMσ hMorth; obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hmax.1 M hMσ).1); have hj_eq : j = d := by
        rw [hjc] at hMge hMlt; have h1 := p2le.mp hMge; have h2 := p2lt.mp hMlt; omega
      have hMc : M.card = 2 ^ d := by rw [hjc, hj_eq]
      have hMD : M ∈ D0 := mF.mpr ⟨mUv _, hmax.1 M hMσ, hMc, hnot_p M hMσ, hMorth⟩; have hMap : M ∈ apices := mTL.mpr hMD; refine ⟨M, hMap, σ.erase M, ((hL_spec M hMap).2 _).mpr ⟨fun N hN => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr hMσ, hmax.2.2]⟩, iEr hMσ⟩
      have hNσ := mEr hN; have hNne := nEr hN; refine ⟨hmax.1 N hNσ, hNne, ?_⟩; rcases hmax.2.1 N hNσ M hMσ with hNM | hMN
      . exact Or.inl hNM
      . right; refine ⟨hMN, ?_⟩; by_contra hall; push Not at hall; have hall0 : ∀ x ∈ N, S.B p1' x = 0 := fun x hx => (z2n1 _).mp (hall x hx)
        have hNlt := horth_lt N hNσ hall0; obtain ⟨j', _, hj'c⟩ := cLin r S k minus hT hr (toLin (hmax.1 N hNσ).1); have hgt := cLtC (ssN.mpr ⟨hMN, hNne.symm⟩); rw [hMc, hj'c] at hgt; rw [hj'c] at hNlt; have h1 := p2lt.mp hgt; have h2 := p2lt.mp hNlt; omega
lemma shD1 {r k d : ℕ} {S : QS} {minus : Bool} {v0 p1' : S.V}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr2 : 2 ≤ r)
    (hp1'S : p1' ∈ S.aS) (hp1'B : S.B v0 p1' = 1)
    (hd1 : 1 ≤ d) (hdr : d ≤ r)
    {F_prev : List (FS (FS S.V))}
    (hF_sh : PSh (r - 1) F_prev)
    (hF_mem : ∀ σ, σ ∈ F_prev ↔ S.MaxDX v0 r σ /\ ∀ M ∈ σ, p1' ∈ M -> 2 ^ d < M.card) :
    ∃ F_next : List (FS (FS S.V)), PSh (r - 1) F_next ∧
      (∀ σ, σ ∈ F_next ↔ S.MaxDX v0 r σ /\ ∀ M ∈ σ, p1' ∈ M -> 2 ^ (d - 1) < M.card) ∧
      (d = 1 -> HasSp F_next) := by
  classical
  have hp1'0 : p1' ≠ 0 := (mF.mp hp1'S).2.1; have hp1'Q : S.Q p1' = 0 := (mF.mp hp1'S).2.2; let D1 : FS (FS S.V) := Finset.univ.filter (fun M =>
    S.SingS M /\ M.card = 2 ^ d /\ p1' ∈ M)
  let apices : List (FS S.V) := D1.toList; have haNd : apices.Nodup := nTL D1; have hap_spec : ∀ M ∈ apices, S.SingS M /\ M.card = 2 ^ d /\ p1' ∈ M := fun M hM => (mF.mp (mTL.mp hM)).2
  have hLkE : ∀ M : FS S.V, M ∈ D1 →
      ∃ L : List (FS (FS S.V)), PSh (r - 2) L ∧
        (∀ σ, σ ∈ L ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ≠ M /\ ((N ⊆ M /\ p1' ∉ N) \/ M ⊆ N)) ∧ ChF σ /\ σ.card = r - 1) ∧
        (d = 1 -> HasSp L) := by
    intro M hMD; have hM := (mF.mp hMD).2; have hMlin : S.LinS M := toLin hM.1; have hMB : ∃ x ∈ M, S.B v0 x = 1 := ⟨p1', hM.2.2, hp1'B⟩; by_cases hd_eq1 : d = 1
    ·
      obtain ⟨D⟩ := exQL 1 S k minus hT (by omega) M hMlin (by rw [hM.2.1, hd_eq1])
      have hrW : (if minus then k - 1 - 1 else k - 1) = r - 1 := by
        cases minus <;> simp at hr ⊢ <;> omega
      obtain ⟨G1, G2, hGsh, hGmem, _, hGfull⟩ := shLP (r - 1) D.W (k - 1) minus D.hType hrW (by omega) D.W.aS (Or.inl rfl)
      obtain ⟨hG2nil, hG1span⟩ := hGfull rfl; rw [hG2nil, List.append_nil] at hGsh hGmem; have hmap := mapS hGsh D.liftLin (fun _ _ _ _ x _ y _ h => D.llInj hMlin h)
      refine ⟨G1.map (Finset.image D.liftLin), by convert hmap.1 using 1; omega, fun σ => ?_, fun _ => hmap.2 hG1span⟩
      rw [lMM]; constructor
      . rintro ⟨τ, hτ, rfl⟩; have hmax := (hGmem τ).mp hτ; refine ⟨fun N hN => ?_, fun A hA B hB => ?_, by rw [cII _ (D.llInj hMlin), hmax.2.2]⟩
        . obtain ⟨U, hU, rfl⟩ := mI.mp hN; have hl := D.sLL hMlin (hmax.1 U hU); exact ⟨⟨hl.1, p1', hl.2.1 hM.2.2, hp1'B⟩, hl.2.2, Or.inr hl.2.1⟩
        . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
          . left; exact (D.llSub hMlin _ _).mpr h
          . right; exact (D.llSub hMlin _ _).mpr h
      . rintro ⟨hsSb, hsCh, hsCd⟩; have hM_sub : ∀ N ∈ σ, M ⊆ N := fun N hN => by
          rcases (hsSb N hN).2.2 with ⟨hNM, _⟩ | hMN
          . exfalso; obtain ⟨x, hxN, hx0⟩ := (hsSb N hN).1.1.2.1; have h2 : 2 ≤ N.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
              cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hsSb N hN).1.1.1; exact hxN)
            exact (hsSb N hN).2.1 (eqSC hNM (by rw [hM.2.1, hd_eq1]; omega))
          . exact hMN
        let τ := σ.image D.projLin; have htIm : τ.image D.liftLin = σ := by
          ext N; simp only [τ, mI]; constructor
          . rintro ⟨U, ⟨N0, hN0, rfl⟩, rfl⟩; rwa [D.llPrj (toLin (hsSb N0 hN0).1.1) (hM_sub N0 hN0)]
          . intro hN; exact ⟨D.projLin N, ⟨N, hN, rfl⟩, D.llPrj (toLin (hsSb N hN).1.1) (hM_sub N hN)⟩
        refine ⟨τ, (hGmem τ).mpr ⟨fun U hU => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
        . obtain ⟨N, hN, rfl⟩ := mI.mp hU; exact D.sPL hMlin (toLin (hsSb N hN).1.1) (hM_sub N hN) (hsSb N hN).2.1
        . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
          . left; exact (D.llSub hMlin _ _).mp
              (by rw [D.llPrj (toLin (hsSb A0 hA₀).1.1) (hM_sub A0 hA₀), D.llPrj (toLin (hsSb B0 hB₀).1.1) (hM_sub B0 hB₀)]; exact h)
          . right; exact (D.llSub hMlin _ _).mp
              (by rw [D.llPrj (toLin (hsSb B0 hB₀).1.1) (hM_sub B0 hB₀), D.llPrj (toLin (hsSb A0 hA₀).1.1) (hM_sub A0 hA₀)]; exact h)
        . have hc := cAg Finset.card htIm; rwa [cII _ (D.llInj hMlin), hsCd] at hc
    ·
      have hd2 : 2 ≤ d := by omega
      have hslice := cAs hMlin hMB hd1 hM.2.1; have hp1'_sl : p1' ∈ S.aSl v0 M := mF.mpr ⟨hM.2.2, hp1'B⟩; obtain ⟨F_lo0, hFlS, hFlM⟩ := shPAO S.char2 hp1'_sl hslice.2.2 (by omega : 1 ≤ d - 1) hslice.1
      let L_lo := F_lo0.map (Finset.image lOA); have hLlS : PSh (d - 2) L_lo := by
        have hsh := (mapS hFlS lOA (fun σ₁ h1 σ₂ h2 B1 hB1 B2 hB2 heq => ?_)).1
        . convert hsh using 1; omega
        . have h1' : ∀ x ∈ B1, S.B v0 x = 1 := fun x hx => (mF.mp ((((hFlM σ₁).mp h1).1 B1 hB1).2.1 hx)).2
          have h2' : ∀ x ∈ B2, S.B v0 x = 1 := fun x hx => (mF.mp ((((hFlM σ₂).mp h2).1 B2 hB2).2.1 hx)).2
          rw [← asLo h1', <- asLo h2', heq]
      have hLlM : ∀ σ, σ ∈ L_lo ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ⊆ M /\ N ≠ M /\ p1' ∉ N) /\ ChF σ /\ σ.card = d - 1 := by
        intro σ; rw [lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := (hFlM τ).mp hτ; have hinj : sIO lOA (τ : Set (FS S.V)) := fun B1 h1 B2 h2 heq => by
            have h1' : ∀ x ∈ B1, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B1 h1).2.1 hx)).2
            have h2' : ∀ x ∈ B2, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B2 h2).2.1 hx)).2
            rw [← asLo h1', <- asLo h2', heq]
          refine ⟨fun N hN => ?_, fun A hA B hB => ?_, by rw [cIO hinj, hmax.2.2]⟩
          . obtain ⟨B, hB, rfl⟩ := mI.mp hN; have hBp := hmax.1 B hB; have hBne : B ≠ S.aSl v0 M := fun heq => hBp.2.2.1 (heq ▸ hp1'_sl)
            have hl := sLo hMlin ⟨hBp.1, hBp.2.1, hBne, hBp.2.2.2⟩; have hB1 : ∀ x ∈ B, S.B v0 x = 1 := fun x hx => (mF.mp (hBp.2.1 hx)).2
            have hp_not : p1' ∉ lOA B := fun hmem =>
              hBp.2.2.1 (by rw [← asLo hB1]; exact mF.mpr ⟨hmem, hp1'B⟩)
            exact ⟨⟨hl.1, hl.2.2.2⟩, hl.2.1, hl.2.2.1, hp_not⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; have hA1 : ∀ x ∈ A0, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 A0 hA₀).2.1 hx)).2
            have hB1 : ∀ x ∈ B0, S.B v0 x = 1 := fun x hx => (mF.mp ((hmax.1 B0 hB₀).2.1 hx)).2
            rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
            . left; exact (loSub hA1 hB1).mpr h
            . right; exact (loSub hB1 hA1).mpr h
        . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image (S.aSl v0); have htIm : τ.image lOA = σ := by
            ext N; simp only [τ, mI]; constructor
            . rintro ⟨B, ⟨N0, hN0, rfl⟩, rfl⟩; rwa [loAs (toLin (hsSb N0 hN0).1.1) (hsSb N0 hN0).1.2]
            . intro hN; exact ⟨S.aSl v0 N, ⟨N, hN, rfl⟩, loAs (toLin (hsSb N hN).1.1) (hsSb N hN).1.2⟩
          have hinj : sIO lOA (τ : Set (FS S.V)) := fun B1 h1 B2 h2 heq => by
            obtain ⟨N1, _, rfl⟩ := mI.mp h1; obtain ⟨N2, _, rfl⟩ := mI.mp h2; have h1' : ∀ x ∈ S.aSl v0 N1, S.B v0 x = 1 := fun x hx => (mF.mp hx).2
            have h2' : ∀ x ∈ S.aSl v0 N2, S.B v0 x = 1 := fun x hx => (mF.mp hx).2
            rw [← asLo h1', <- asLo h2', heq]
          refine ⟨τ, (hFlM τ).mpr ⟨fun B hB => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
          . obtain ⟨N, hN, rfl⟩ := mI.mp hB; have hNs := hsSb N hN; obtain ⟨x0, hx0N, hx0B⟩ := hNs.1.2; refine ⟨⟨x0, mF.mpr ⟨hx0N, hx0B⟩⟩, fun x hx => mF.mpr ⟨hNs.2.1 (mF.mp hx).1, (mF.mp hx).2⟩, fun hmem => hNs.2.2.2 (mF.mp hmem).1, fun x hx y hy z hz => mF.mpr ⟨hNs.1.1.2.2.1 _ (hNs.1.1.2.2.1 x (mF.mp hx).1 y (mF.mp hy).1) z (mF.mp hz).1, by rw [Bar, Bar, (mF.mp hx).2, (mF.mp hy).2, (mF.mp hz).2]; decide⟩⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; exact fSF _ h
            . right; exact fSF _ h
          . have hc := cAg Finset.card htIm; rwa [cIO hinj, hsCd] at hc
      by_cases hd_eqr : d = r
      ·
        refine ⟨L_lo, by convert hLlS using 1; omega, fun σ => ?_, fun h => by omega⟩
        rw [hLlM]; constructor
        . rintro ⟨hsub, hch, hc⟩; exact ⟨fun N hN => ⟨(hsub N hN).1, (hsub N hN).2.2.1, Or.inl ⟨(hsub N hN).2.1, (hsub N hN).2.2.2⟩⟩, hch, by omega⟩
        . rintro ⟨hsub, hch, hc⟩; refine ⟨fun N hN => ?_, hch, by omega⟩
          obtain ⟨hNd, hNne, ⟨hNM, hp_not⟩ | hMN⟩ := hsub N hN
          . exact ⟨hNd, hNM, hNne, hp_not⟩
          . exfalso; obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin hNd.1); exact hNne (eqSC hMN (by rw [hjc, hM.2.1, hd_eqr]; exact p2leR hjr)).symm
      ·
        have hd_lt_r : d < r := by omega
        obtain ⟨D⟩ := exQL d S k minus hT (by omega) M hMlin hM.2.1
        have hrW : (if minus then k - d - 1 else k - d) = r - d := by
          cases minus <;> simp at hr ⊢ <;> omega
        obtain ⟨G1, G2, hGsh, hGmem, _, hGfull⟩ := shLP (r - d) D.W (k - d) minus D.hType hrW (by omega) D.W.aS (Or.inl rfl)
        obtain ⟨hG2nil, _⟩ := hGfull rfl; rw [hG2nil, List.append_nil] at hGsh hGmem; let L_hi := G1.map (Finset.image D.liftLin); have hLhS : PSh (r - d - 1) L_hi := (mapS hGsh D.liftLin (fun _ _ _ _ x _ y _ h => D.llInj hMlin h)).1
        have hLhM : ∀ σ, σ ∈ L_hi ↔ (∀ N ∈ σ, S.DXEl v0 N /\ M ⊆ N /\ N ≠ M) /\ ChF σ /\ σ.card = r - d := by
          intro σ; rw [lMM]; constructor
          . rintro ⟨τ, hτ, rfl⟩; have hmax := (hGmem τ).mp hτ; refine ⟨fun N hN => ?_, fun A hA B hB => ?_, by rw [cII _ (D.llInj hMlin), hmax.2.2]⟩
            . obtain ⟨U, hU, rfl⟩ := mI.mp hN; have hl := D.sLL hMlin (hmax.1 U hU); exact ⟨⟨hl.1, p1', hl.2.1 hM.2.2, hp1'B⟩, hl.2.1, hl.2.2⟩
            . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
              . left; exact (D.llSub hMlin _ _).mpr h
              . right; exact (D.llSub hMlin _ _).mpr h
          . rintro ⟨hsSb, hsCh, hsCd⟩; let τ := σ.image D.projLin; have htIm : τ.image D.liftLin = σ := by
              ext N; simp only [τ, mI]; constructor
              . rintro ⟨U, ⟨N0, hN0, rfl⟩, rfl⟩; rwa [D.llPrj (toLin (hsSb N0 hN0).1.1) (hsSb N0 hN0).2.1]
              . intro hN; exact ⟨D.projLin N, ⟨N, hN, rfl⟩, D.llPrj (toLin (hsSb N hN).1.1) (hsSb N hN).2.1⟩
            refine ⟨τ, (hGmem τ).mpr ⟨fun U hU => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
            . obtain ⟨N, hN, rfl⟩ := mI.mp hU; exact D.sPL hMlin (toLin (hsSb N hN).1.1) (hsSb N hN).2.1 (hsSb N hN).2.2
            . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
              . left; exact (D.llSub hMlin _ _).mp
                  (by rw [D.llPrj (toLin (hsSb A0 hA₀).1.1) (hsSb A0 hA₀).2.1, D.llPrj (toLin (hsSb B0 hB₀).1.1) (hsSb B0 hB₀).2.1]; exact h)
              . right; exact (D.llSub hMlin _ _).mp
                  (by rw [D.llPrj (toLin (hsSb B0 hB₀).1.1) (hsSb B0 hB₀).2.1, D.llPrj (toLin (hsSb A0 hA₀).1.1) (hsSb A0 hA₀).2.1]; exact h)
            . have hc := cAg Finset.card htIm; rwa [cII _ (D.llInj hMlin), hsCd] at hc
        have hdPr : ∀ σ₁ ∈ L_lo, ∀ σ₂ ∈ L_hi, Disjoint σ₁ σ₂ := by
          intro σ₁ h1 σ₂ h2; rw [dL]; intro N hN1 hN2; exact ((hLlM σ₁).mp h1).1 N hN1 |>.2.2.1
            (sAsy (((hLlM σ₁).mp h1).1 N hN1).2.1 (((hLhM σ₂).mp h2).1 N hN2).2.1)
        have hprod := prodS hLlS hLhS hdPr; refine ⟨L_lo.flatMap (fun σ₁ => L_hi.map (fun σ₂ => σ₁ ∪ σ₂)), by convert hprod.1 using 1; omega, fun σ => ?_, fun h => by omega⟩
        simp only [lMFM, lMM]; constructor
        . rintro ⟨σ₁, h1, σ₂, h2, rfl⟩; have hlo := (hLlM σ₁).mp h1; have hhi := (hLhM σ₂).mp h2; refine ⟨fun N hN => ?_, fun A hA B hB => ?_, ?_⟩
          . rcases mU.mp hN with hN1 | hN2
            . exact ⟨(hlo.1 N hN1).1, (hlo.1 N hN1).2.2.1, Or.inl ⟨(hlo.1 N hN1).2.1, (hlo.1 N hN1).2.2.2⟩⟩
            . exact ⟨(hhi.1 N hN2).1, (hhi.1 N hN2).2.2, Or.inr (hhi.1 N hN2).2.1⟩
          . rcases mU.mp hA with hA1 | hA2 <;> rcases mU.mp hB with hB1 | hB2
            . exact hlo.2.1 A hA1 B hB1
            . left; exact (hlo.1 A hA1).2.1.trans (hhi.1 B hB2).2.1
            . right; exact (hlo.1 B hB1).2.1.trans (hhi.1 A hA2).2.1
            . exact hhi.2.1 A hA2 B hB2
          . rw [cUD (hdPr σ₁ h1 σ₂ h2), hlo.2.2, hhi.2.2]; omega
        . rintro ⟨hsSb, hsCh, hsCd⟩; let σ₁ := σ.filter (fun N => N ⊆ M)
          let σ₂ := σ.filter (fun N => M ⊆ N)
          have hdisj12 : Disjoint σ₁ σ₂ := by
            rw [dL]; intro N h1 h2; exact (hsSb N (mF.mp h1).1).2.1
              (sAsy (mF.mp h1).2 (mF.mp h2).2)
          have hunion : σ₁ ∪ σ₂ = σ := by
            ext N; simp only [σ₁, σ₂, mU, mF]; exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h, fun hN => by rcases (hsSb N hN).2.2 with ⟨h, _⟩ | h; exact Or.inl ⟨hN, h⟩; exact Or.inr ⟨hN, h⟩⟩
          have hMnot : M ∉ σ := fun h => (hsSb M h).2.1 rfl
          have hfCh : S.MaxDX v0 r (insert M σ) := by
            refine ⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact ⟨hM.1, hMB⟩; exact (hsSb N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hsCd]; omega⟩
            rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
            . left; exact sRfl
            . rcases (hsSb B hB').2.2 with ⟨h, _⟩ | h; exact Or.inr h; exact Or.inl h
            . rcases (hsSb A hA').2.2 with ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr h
            . exact hsCh A hA' B hB'
          have hσ₁_card : σ₁.card = d - 1 := by
            have hsub : σ₁.image Finset.card ⊆ (Finset.Icc 1 (d - 1)).image (fun j => 2 ^ j) := by
              intro n hn; obtain ⟨N, hN, rfl⟩ := mI.mp hn; have hNσ := (mF.mp hN).1; have hNM := (mF.mp hN).2; obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hsSb N hNσ).1.1); have hj1 : 1 ≤ j := by
                obtain ⟨x, hxN, hx0⟩ := (hsSb N hNσ).1.1.2.1; have h2 : 2 ≤ N.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
                  cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hsSb N hNσ).1.1.1; exact hxN)
                by_contra h0; have : j = 0 := by omega
                rw [hjc, this] at h2; omega
              have hjlt : j < d := by
                have hlt := cLtC (ssN.mpr ⟨hNM, (hsSb N hNσ).2.1⟩); rw [hjc, hM.2.1] at hlt; exact p2lt.mp hlt
              exact mI.mpr ⟨j, mIc.mpr ⟨hj1, by omega⟩, hjc.symm⟩
            have hsup : (Finset.Icc 1 (d - 1)).image (fun j => 2 ^ j) ⊆ σ₁.image Finset.card := by
              intro n hn; obtain ⟨j, hj, rfl⟩ := mI.mp hn; obtain ⟨hj1, hjd⟩ := mIc.mp hj; obtain ⟨N, hN_ins, hNc, _⟩ := dxDm hT hr hfCh j hj1 (by omega)
              have hNne : N ≠ M := fun h => by
                rw [h, hM.2.1] at hNc; have := p2inj hNc; omega
              have hNσ : N ∈ σ := (mIn.mp hN_ins).resolve_left hNne; have hNM : N ⊆ M := by
                rcases (hsSb N hNσ).2.2 with ⟨h, _⟩ | h
                . exact h
                . exfalso; have hle := cLC h; rw [hM.2.1, hNc] at hle; have := p2le.mp hle; omega
              exact mI.mpr ⟨N, mF.mpr ⟨hNσ, hNM⟩, hNc⟩
            have hinj : sIO Finset.card (σ₁ : Set (FS S.V)) := fun A hA B hB hAB => by
              rcases hsCh A (mF.mp hA).1 B (mF.mp hB).1 with h | h
              . exact eqSC h (le_of_eq hAB.symm)
              . exact (eqSC h (le_of_eq hAB)).symm
            rw [← cIO hinj, sAsy hsub hsup, cII _ p2inj, Nat.card_Icc]; omega
          have hσ₂_card : σ₂.card = r - d := by
            have hc := cAg Finset.card hunion; rw [cUD hdisj12, hσ₁_card, hsCd] at hc; omega
          refine ⟨σ₁, (hLlM σ₁).mpr ⟨fun N hN => ?_, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₁_card⟩, σ₂, (hLhM σ₂).mpr ⟨fun N hN => ⟨(hsSb N (mF.mp hN).1).1, (mF.mp hN).2, (hsSb N (mF.mp hN).1).2.1⟩, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₂_card⟩, hunion⟩
          have hNσ := (mF.mp hN).1; have hNM := (mF.mp hN).2; rcases (hsSb N hNσ).2.2 with ⟨_, hp_not⟩ | hMN
          . exact ⟨(hsSb N hNσ).1, hNM, (hsSb N hNσ).2.1, hp_not⟩
          . exact absurd (sAsy hNM hMN) (hsSb N hNσ).2.1
  let L_of : FS S.V -> List (FS (FS S.V)) := fun M =>
    if h : M ∈ D1 then Classical.choose (hLkE M h) else []
  have hL_spec : ∀ M ∈ apices, PSh (r - 2) (L_of M) ∧
      (∀ σ, σ ∈ L_of M ↔ (∀ N ∈ σ, S.DXEl v0 N /\ N ≠ M /\ ((N ⊆ M /\ p1' ∉ N) \/ M ⊆ N)) ∧ ChF σ /\ σ.card = r - 1) ∧
      (d = 1 -> HasSp (L_of M)) := fun M hM => by
    have hMD : M ∈ D1 := mTL.mp hM; simp only [L_of, hMD, ↓reduceDIte]; exact Classical.choose_spec (hLkE M hMD)
  have hab := appBs (r := r - 1) (by omega : 1 ≤ r - 1) hF_sh apices haNd L_of
    (fun M hM σ hσ hMin => by
      have hlt := ((hF_mem σ).mp hσ).2 M hMin (hap_spec M hM).2.2; rw [(hap_spec M hM).2.1] at hlt; omega)
    (fun M hM => by convert (hL_spec M hM).1 using 1; omega)
    (fun M' hM' M hM σ hσ hMin => by
      have hσs := ((hL_spec M hM).2.1 σ).mp hσ; have hM's := hap_spec M' hM'; have hMs := hap_spec M hM; have h1 := hσs.1 M' hMin; rcases h1.2.2 with ⟨_, hp_not⟩ | hsub
      . exact hp_not hM's.2.2
      . exact h1.2.1 (eqSC hsub (by rw [hMs.2.1, hM's.2.1])).symm)
    (fun M hM σ hσ => by
      have hMs := hap_spec M hM; have hσs := ((hL_spec M hM).2.1 σ).mp hσ; have hMnot : M ∉ σ := fun h => (hσs.1 M h).2.1 rfl
      have hfCh : S.MaxDX v0 r (insert M σ) := by
        refine ⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact ⟨hMs.1, p1', hMs.2.2, hp1'B⟩; exact (hσs.1 N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hσs.2.2]; omega⟩
        rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
        . left; exact sRfl
        . rcases (hσs.1 B hB').2.2 with ⟨h, _⟩ | h; exact Or.inr h; exact Or.inl h
        . rcases (hσs.1 A hA').2.2 with ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr h
        . exact hσs.2.1 A hA' B hB'
      by_cases hd_eq1 : d = 1
      ·
        obtain ⟨N_2, hN2_ins, hN2_c, _⟩ := dxDm hT hr hfCh 2 (by omega) hr2
        have hN2_neM : N_2 ≠ M := fun h => by
          rw [h, hMs.2.1, hd_eq1] at hN2_c; omega
        have hN2_σ : N_2 ∈ σ := (mIn.mp hN2_ins).resolve_left hN2_neM; have hM_sub_N2 : M ⊆ N_2 := by
          rcases (hσs.1 N_2 hN2_σ).2.2 with ⟨h, _⟩ | h
          . exfalso; have hle := cLC h; rw [hN2_c, hMs.2.1, hd_eq1] at hle; omega
          . exact h
        have hex_y : ∃ y ∈ N_2, y ∉ M := by
          by_contra hall; push Not at hall
          have hle := cLC hall; rw [hN2_c, hMs.2.1, hd_eq1] at hle; omega
        obtain ⟨y, hyN2, hy_notM⟩ := hex_y; have hMeq : M = S.sL p1' := eqSC ((sLsub hMs.1).mpr hMs.2.2)
            (by rw [hMs.2.1, hd_eq1, cSL hp1'0]; norm_num) |>.symm
        let x : S.V := if S.B v0 y = 1 then y else p1' + y; have hxN2 : x ∈ N_2 := by
          dsimp only [x]; split_ifs
          . exact hyN2
          . exact (hσs.1 N_2 hN2_σ).1.1.2.2.1 p1' (hM_sub_N2 hMs.2.2) y hyN2
        have hxB : S.B v0 x = 1 := by
          dsimp only [x]; split_ifs with h
          . exact h
          . rw [Bar, hp1'B, (z2n1 _).mp h, add_zero]
        have hx0 : x ≠ 0 := fun h => by rw [h, Bzr] at hxB; exact z01 hxB
        have hxQ : S.Q x = 0 := (hσs.1 N_2 hN2_σ).1.1.2.2.2 x hxN2; have hx_nep : x ≠ p1' := by
          dsimp only [x]; split_ifs
          . intro h; exact hy_notM (h ▸ hMs.2.2)
          . intro h; have hy0 : y = 0 := by have h2 := cAg (· + p1') h; rw [add_comm p1' y, acR, S.char2] at h2; exact h2
            exact hy_notM (hy0 ▸ hMs.1.1)
        have hN2a : ∀ N ∈ σ, N_2 ⊆ N := fun N hN => by
          rcases hσs.2.1 N_2 hN2_σ N hN with h | h
          . exact h
          . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hle := cLC h; rw [hjc, hN2_c] at hle; have h1 := p2le.mp hle; have h2 : 1 < j := by
              rcases (hσs.1 N hN).2.2 with ⟨hNM, _⟩ | hMN
              . exfalso; obtain ⟨w, hwN, hw0⟩ := (hσs.1 N hN).1.1.2.1; have h2c : 2 ≤ N.card := (by simp [hw0.symm] : ({0, w} : FS S.V).card = 2) ▸
                  cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hσs.1 N hN).1.1.1; exact hwN)
                have hlt := cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN).2.1⟩); rw [hMs.2.1, hd_eq1] at hlt; omega
              . have hlt := cLtC (ssN.mpr ⟨hMN, (hσs.1 N hN).2.1.symm⟩); rw [hMs.2.1, hd_eq1, hjc] at hlt; exact p2lt.mp hlt
            have hEq : N = N_2 := eqSC h (by rw [hjc, hN2_c, (by omega : j = 2)])
            exact hEq.symm.subset
        have hM'_not : S.sL x ∉ σ := fun hmem => by
          have hle := cLC (hN2a _ hmem); rw [hN2_c, cSL hx0] at hle; omega
        refine ⟨insert (S.sL x) σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
        . intro N hN; rcases mIn.mp hN with rfl | hN'
          . exact ⟨sLsng (by simp [aS, hx0, hxQ]), x, by simp [sL], hxB⟩
          . exact (hσs.1 N hN').1
        . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . left; exact (sLsub (hσs.1 B hB').1.1).mpr (hN2a B hB' hxN2)
          . right; exact (sLsub (hσs.1 A hA').1.1).mpr (hN2a A hA' hxN2)
          . exact hσs.2.1 A hA' B hB'
        . rw [cIn hM'_not, hσs.2.2]; omega
        . intro N hN hp_in; rcases mIn.mp hN with rfl | hN'
          . exfalso; simp only [sL, mIn, mS] at hp_in; rcases hp_in with h | h; exact hp1'0 h; exact hx_nep h.symm
          . have hle := cLC (hN2a N hN'); rw [hN2_c] at hle; rw [hd_eq1]; omega
      ·
        obtain ⟨M_lo, hMlo_ins, hMlc, _⟩ := dxDm hT hr hfCh (d - 1) (by omega) (by omega)
        have hMlo_neM : M_lo ≠ M := fun h => by
          rw [h, hMs.2.1] at hMlc; have := p2inj hMlc; omega
        have hMlo_σ : M_lo ∈ σ := (mIn.mp hMlo_ins).resolve_left hMlo_neM; have hMlS : M_lo ⊆ M /\ p1' ∉ M_lo := by
          rcases (hσs.1 M_lo hMlo_σ).2.2 with h | h
          . exact h
          . exfalso; have hle := cLC h; rw [hMs.2.1, hMlc] at hle; have := p2le.mp hle; omega
        by_cases hd_eqr : d = r
        ·
          have hMlo_lin := toLin (hσs.1 M_lo hMlo_σ).1.1; obtain ⟨D⟩ := exQL (r - 1) S k minus hT (by omega) M_lo hMlo_lin (by rw [hMlc, hd_eqr])
          have hp1'_orth : ∀ y ∈ M_lo, S.B p1' y = 0 := fun y hy =>
            Bs0 hMs.1 hMs.2.2 (hMlS.1 hy)
          let ebar : D.W.V := D.proj p1' hp1'_orth; have he0 : ebar ≠ 0 := fun h0 => hMlS.2 ((D.proj_zero_iff p1' hp1'_orth).mp h0)
          have hebar_Q : D.W.Q ebar = 0 := by rw [D.proj_Q]; exact hp1'Q
          obtain ⟨fbar, hfbar0, hfbarQ, hBef⟩ := D.W.exPt he0 hebar_Q; let M' := D.liftLin (D.W.sL fbar); have hfbarS : fbar ∈ D.W.aS := by simp [aS, hfbar0, hfbarQ]
          have hM'l := D.sLL hMlo_lin (sLsng hfbarS); have hM'c : M'.card = 2 ^ r := by
            rw [D.cLL hMlo_lin, cSL hfbar0, hMlc, hd_eqr]; cases r with | zero => omega | succ r' => simp [pow_succ', mul_comm]
          have hp1'_notM' : p1' ∉ M' := by
            intro hp_in
            have hBf1 : S.B p1' (D.emb fbar) = 1 :=
              calc S.B p1' (D.emb fbar)
                  = D.W.B ebar (D.proj (D.emb fbar) (D.emb_orth fbar)) := (D.proj_B _ _ hp1'_orth (D.emb_orth fbar)).symm
                _ = D.W.B ebar fbar := by rw [D.proj_emb fbar]
                _ = 1 := hBef
            have hfM' : D.emb fbar ∈ M' := (D.mLLE hMlo_lin _ fbar).mpr (by simp [sL])
            have h0 := Bs0 hM'l.1 hp_in hfM'; rw [h0] at hBf1; exact z01 hBf1
          have hM'_not : M' ∉ σ := fun hmem => by
            rcases (hσs.1 M' hmem).2.2 with ⟨hsub, _⟩ | hsub
            . exact (hσs.1 M' hmem).2.1 (eqSC hsub (by rw [hMs.2.1, hM'c, hd_eqr]))
            . exact hp1'_notM' (hsub hMs.2.2)
          have hMpt : ∀ N ∈ σ, N ⊆ M' := fun N hN => by
            have hNM : N ⊆ M := by
              rcases (hσs.1 N hN).2.2 with ⟨h, _⟩ | h
              . exact h
              . exfalso; obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); exact (hσs.1 N hN).2.1 (eqSC h (by rw [hjc, hMs.2.1, hd_eqr]; exact p2leR hjr)).symm
            have hNsM : N ⊆ M_lo := by
              rcases hσs.2.1 N hN M_lo hMlo_σ with h | h
              . exact h
              . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hlt := cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN).2.1⟩); have hle := cLC h; rw [hjc, hMs.2.1] at hlt; rw [hMlc, hjc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : M_lo = N := eqSC h (by rw [hjc, hMlc, (by omega : j = d - 1)])
                exact hEq.symm.subset
            exact hNsM.trans hM'l.2.1
          refine ⟨insert M' σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
          . intro N hN; rcases mIn.mp hN with rfl | hN'
            . obtain ⟨x, hx, hxB⟩ := (hσs.1 M_lo hMlo_σ).1.2; exact ⟨hM'l.1, x, hM'l.2.1 hx, hxB⟩
            . exact (hσs.1 N hN').1
          . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
            . left; exact sRfl
            . right; exact hMpt B hB'
            . left; exact hMpt A hA'
            . exact hσs.2.1 A hA' B hB'
          . rw [cIn hM'_not, hσs.2.2]; omega
          . intro N hN hp_in; rcases mIn.mp hN with rfl | hN'
            . exact absurd hp_in hp1'_notM'
            . exact absurd (hMpt N hN' hp_in) hp1'_notM'
        ·
          obtain ⟨N_hi, hNhi_ins, hNhc, _⟩ := dxDm hT hr hfCh (d + 1) (by omega) (by omega)
          have hNhi_neM : N_hi ≠ M := fun h => by
            rw [h, hMs.2.1] at hNhc; have := p2inj hNhc; omega
          have hNhi_σ : N_hi ∈ σ := (mIn.mp hNhi_ins).resolve_left hNhi_neM; have hMsN : M ⊆ N_hi := by
            rcases (hσs.1 N_hi hNhi_σ).2.2 with ⟨h, _⟩ | h
            . exfalso; have hle := cLC h; rw [hNhc, hMs.2.1] at hle; have := p2le.mp hle; omega
            . exact h
          have hex_z : ∃ z ∈ N_hi, z ∉ M := by
            by_contra hall; push Not at hall
            have hle := cLC hall; rw [hNhc, hMs.2.1] at hle; have := p2le.mp hle; omega
          obtain ⟨z, hzNhi, hz_notM⟩ := hex_z; let M' := M_lo ∪ M_lo.image (· + z); have hM' := sAdj (hσs.1 M_lo hMlo_σ).1.1 (hσs.1 N_hi hNhi_σ).1.1
            (hMlS.1.trans hMsN) hzNhi (fun h => hz_notM (hMlS.1 h))
          have hM'_card : M'.card = 2 ^ d := by
            rw [hM'.2.2.2.2, hMlc]; cases d with | zero => omega | succ d' => simp [pow_succ']
          have hp1'_notM' : p1' ∉ M' := by
            intro hmem; rcases mU.mp hmem with h1 | h2
            . exact hMlS.2 h1
            . obtain ⟨a, haMlo, heq⟩ := mI.mp h2; have hzM : z ∈ M := by
                have h1 := hMs.1.2.2.1 a (hMlS.1 haMlo) p1' hMs.2.2; rw [← heq, acL] at h1; exact h1
              exact hz_notM hzM
          have hM'_not : M' ∉ σ := fun hmem => by
            rcases (hσs.1 M' hmem).2.2 with ⟨hsub, _⟩ | hsub
            . exact hz_notM (hsub hM'.2.2.2.1)
            . exact hp1'_notM' (hsub hMs.2.2)
          have hMpc : ∀ N ∈ σ, N ⊆ M' \/ M' ⊆ N := fun N hN => by
            rcases (hσs.1 N hN).2.2 with ⟨hNM, _⟩ | hMN
            . left; have hNsM : N ⊆ M_lo := by
                rcases hσs.2.1 N hN M_lo hMlo_σ with h | h
                . exact h
                . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hlt := cLtC (ssN.mpr ⟨hNM, (hσs.1 N hN).2.1⟩); have hle := cLC h; rw [hjc, hMs.2.1] at hlt; rw [hMlc, hjc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : M_lo = N := eqSC h (by rw [hjc, hMlc, (by omega : j = d - 1)])
                  exact hEq.symm.subset
              exact hNsM.trans hM'.2.1
            . right; have hNhs : N_hi ⊆ N := by
                rcases hσs.2.1 N_hi hNhi_σ N hN with h | h
                . exact h
                . obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hσs.1 N hN).1.1); have hlt := cLtC (ssN.mpr ⟨hMN, (hσs.1 N hN).2.1.symm⟩); have hle := cLC h; rw [hMs.2.1, hjc] at hlt; rw [hjc, hNhc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : N = N_hi := eqSC h (by rw [hjc, hNhc, (by omega : j = d + 1)])
                  exact hEq.symm.subset
              exact hM'.2.2.1.trans hNhs
          refine ⟨insert M' σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
          . intro N hN; rcases mIn.mp hN with rfl | hN'
            . obtain ⟨x, hx, hxB⟩ := (hσs.1 M_lo hMlo_σ).1.2; exact ⟨hM'.1, x, hM'.2.1 hx, hxB⟩
            . exact (hσs.1 N hN').1
          . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
            . left; exact sRfl
            . exact (hMpc B hB').symm
            . exact hMpc A hA'
            . exact hσs.2.1 A hA' B hB'
          . rw [cIn hM'_not, hσs.2.2]; omega
          . intro N hN hp_in; rcases mIn.mp hN with rfl | hN'
            . exact absurd hp_in hp1'_notM'
            . rcases (hσs.1 N hN').2.2 with ⟨_, hp_not⟩ | hMN
              . exact absurd hp_in hp_not
              . have hlt := cLtC (ssN.mpr ⟨hMN, (hσs.1 N hN').2.1.symm⟩); rwa [hMs.2.1] at hlt)
  refine ⟨F_prev ++ apices.flatMap (fun M => (L_of M).map (fun σ => insert M σ)), hab.1, fun σ => ?_, ?_⟩
  . simp only [lMA, lMFM, lMM]; constructor
    . rintro (hprev | ⟨M, hM, σ₀, hσ₀, rfl⟩)
      . have hp := (hF_mem σ).mp hprev; exact ⟨hp.1, fun N hN hp_in => lt_of_le_of_lt (p2leR (by omega)) (hp.2 N hN hp_in)⟩
      . have hMs := hap_spec M hM; have hσs := ((hL_spec M hM).2.1 σ₀).mp hσ₀; have hMnot : M ∉ σ₀ := fun h => (hσs.1 M h).2.1 rfl
        refine ⟨⟨fun N hN => by rcases mIn.mp hN with rfl | hN'; exact ⟨hMs.1, p1', hMs.2.2, hp1'B⟩; exact (hσs.1 N hN').1, fun A hA B hB => ?_, by rw [cIn hMnot, hσs.2.2]; omega⟩, fun N hN hp_in => ?_⟩
        . rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . rcases (hσs.1 B hB').2.2 with ⟨h, _⟩ | h; exact Or.inr h; exact Or.inl h
          . rcases (hσs.1 A hA').2.2 with ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr h
          . exact hσs.2.1 A hA' B hB'
        . rcases mIn.mp hN with rfl | hN'
          . rw [hMs.2.1]; exact p2ltR (by omega)
          . rcases (hσs.1 N hN').2.2 with ⟨_, hp_not⟩ | hMN
            . exact absurd hp_in hp_not
            . exact ltLL (p2ltR (by omega))
                (hMs.2.1 ▸ cLC hMN)
    . rintro ⟨hmax, hgt⟩; by_cases hprev : ∀ N ∈ σ, p1' ∈ N -> 2 ^ d < N.card
      . exact Or.inl ((hF_mem σ).mpr ⟨hmax, hprev⟩)
      . right; push Not at hprev; obtain ⟨M, hMσ, hpM, hMle⟩ := hprev; have hMgt := hgt M hMσ hpM; obtain ⟨j, _, hjc⟩ := cLin r S k minus hT hr (toLin (hmax.1 M hMσ).1); have hj_eq : j = d := by
          rw [hjc] at hMle hMgt; have h1 := p2le.mp hMle; have h2 := p2lt.mp hMgt; omega
        have hMc : M.card = 2 ^ d := by rw [hjc, hj_eq]
        have hMD : M ∈ D1 := mF.mpr ⟨mUv _, (hmax.1 M hMσ).1, hMc, hpM⟩; have hMap : M ∈ apices := mTL.mpr hMD; refine ⟨M, hMap, σ.erase M, ((hL_spec M hMap).2.1 _).mpr ⟨fun N hN => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr hMσ, hmax.2.2]⟩, iEr hMσ⟩
        have hNσ := mEr hN; have hNne := nEr hN; refine ⟨hmax.1 N hNσ, hNne, ?_⟩; rcases hmax.2.1 N hNσ M hMσ with hNM | hMN
        . left; refine ⟨hNM, fun hpN => ?_⟩
          have hNgt := hgt N hNσ hpN; have hNlt := cLtC (ssN.mpr ⟨hNM, hNne⟩); obtain ⟨j', _, hj'c⟩ := cLin r S k minus hT hr (toLin (hmax.1 N hNσ).1); rw [hj'c, hMc] at hNlt; rw [hj'c] at hNgt; have h1 := p2lt.mp hNlt; have h2 := p2lt.mp hNgt; omega
        . exact Or.inr hMN
  . intro hd_eq1; have hM_ap : S.sL p1' ∈ apices := mTL.mpr
      (mF.mpr ⟨mUv _, sLsng hp1'S, by rw [cSL hp1'0, hd_eq1]; norm_num, by simp [sL]⟩)
    exact hab.2.2.2 (S.sL p1') hM_ap ((hL_spec _ hM_ap).2.2 hd_eq1)
lemma lAdj {S : QS} {M N : FS S.V} (hM : S.LinS M) (hN : S.LinS N)
    (hMN : M ⊆ N) {y : S.V} (hyN : y ∈ N) (hy_not : y ∉ M) :
    let M' := M ∪ M.image (· + y)
    S.LinS M' /\ M ⊆ M' /\ M' ⊆ N /\ y ∈ M' /\ M'.card = 2 * M.card := by
  intro M'; have hdisj : Disjoint M (M.image (· + y)) := by
    rw [dL]; intro x hxM hximg; obtain ⟨z, hzM, rfl⟩ := mI.mp hximg; have hyM : y ∈ M := by have := hM.2.1 z hzM (z + y) hxM; rwa [acL] at this
    exact hy_not hyM
  have hsubN : M' ⊆ N := by
    intro x hx; rcases mU.mp hx with h1 | h2
    . exact hMN h1
    . obtain ⟨z, hzM, rfl⟩ := mI.mp h2; exact hN.2.1 z (hMN hzM) y hyN
  have hM'_lin : S.LinS M' := by
    refine ⟨mUL _ hM.1, fun a ha b hb => ?_, fun a ha => hN.2.2 a (hsubN ha)⟩
    rcases mU.mp ha with ha1 | ha2 <;> rcases mU.mp hb with hb1 | hb2
    . exact mUL _ (hM.2.1 a ha1 b hb1)
    . obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; exact mUR _ (mI.mpr ⟨a + b', hM.2.1 a ha1 b' hb'M, by abel⟩)
    . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; exact mUR _ (mI.mpr ⟨a' + b, hM.2.1 a' ha'M b hb1, by abel⟩)
    . obtain ⟨a', ha'M, rfl⟩ := mI.mp ha2; obtain ⟨b', hb'M, rfl⟩ := mI.mp hb2; refine mUL _ ?_; have heq : (a' + y) + (b' + y) = a' + b' := by
        calc (a' + y) + (b' + y) = a' + b' + (y + y) := by abel
          _ = a' + b' := by rw [S.char2, add_zero]
      rw [heq]; exact hM.2.1 a' ha'M b' hb'M
  refine ⟨hM'_lin, Finset.subset_union_left, hsubN, mUR _ (mI.mpr ⟨0, hM.1, zero_add y⟩), ?_⟩; rw [cUD hdisj, cTr]; omega
lemma shABL {r k d : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr1 : 1 ≤ r) (hdr : d ≤ r)
    (ih_dx : ∀ (W : QS) (k' : ℕ) (minus' : Bool) (r' : ℕ) (v0' : W.V), 1 ≤ r' -> r' ≤ r -> W.HTyp k' minus' -> (if minus' then k' - 1 else k') = r' -> W.Q v0' = 1 → ∃ F : List (FS (FS W.V)), PSh (r' - 1) F ∧ (∀ σ, σ ∈ F ↔ W.MaxDX v0' r' σ) /\ HasSp F)
    {U : FS S.V} (hU_aff : S.AffS U) (hU_card : U.card = 2 ^ d) (hU_Q1 : ∀ x ∈ U, S.Q x = 1) :
    ∃ L : List (FS (FS S.V)), PSh (r - 1) L ∧
      (∀ σ, σ ∈ L ↔ (∀ A ∈ σ, S.AffS A /\ A ≠ U /\ (A ⊆ U \/ (U ⊆ A /\ ∃ x ∈ A, S.Q x = 0))) ∧ ChF σ /\ σ.card = r) ∧
      (d = 0 -> HasSp L) := by
  classical
  obtain ⟨v, hvU⟩ := hU_aff.1; let L_U := U.image (· + v); have hLU_lin : S.LinS L_U := shLin hU_aff hvU; have hLU_card : L_U.card = 2 ^ d := by rw [cTr, hU_card]
  have hU_eq : L_U.image (· + v) = U := trEq U v; have hv_spec : S.Q v = 1 /\ ∀ y ∈ L_U, S.B v y = 0 := (affQ1 hLU_lin v).mp (by rw [hU_eq]; exact hU_Q1)
  have hvQ1 : S.Q v = 1 := hv_spec.1; have hv_orth : ∀ y ∈ L_U, S.B v y = 0 := hv_spec.2; have hshJ : fInj (fun M : FS S.V => M.image (· + v)) := fImI (fun _ _ h => add_right_cancel h)
  by_cases hd0 : d = 0
  ·
    have hU_sing : U = {v} := fEqS.mpr ⟨hvU, fun x hx => by
      by_contra hne
      have h2 : 2 ≤ U.card := (by simp [hne] : ({x, v} : FS S.V).card = 2) ▸
        cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hx; exact hvU)
      rw [hU_card, hd0] at h2; omega⟩
    obtain ⟨G, hGsh, hGmem, hGspan⟩ := ih_dx S k minus r v hr1 le_rfl hT hr hvQ1; let map0 : FS S.V -> FS S.V := fun M => M.image (· + v)
    have hmap := mapS hGsh map0 (fun _ _ _ _ x _ y _ h => hshJ h)
    refine ⟨G.map (Finset.image map0), hmap.1, fun σ => ?_, fun _ => hmap.2 hGspan⟩
    rw [lMM]; constructor
    . rintro ⟨τ, hτ, rfl⟩; have hmax := (hGmem τ).mp hτ; refine ⟨fun A hA => ?_, fun A hA B hB => ?_, by rw [cII _ hshJ, hmax.2.2]⟩
      . obtain ⟨M, hM, rfl⟩ := mI.mp hA; have hMd := hmax.1 M hM; have hMlin := toLin hMd.1; have hAff : S.AffS (map0 M) := affTr hMlin v; have hUsub : U ⊆ map0 M := by
          rw [hU_sing]; exact sSub.mpr (mI.mpr ⟨0, hMd.1.1, zero_add v⟩)
        obtain ⟨w, hwM, hwB⟩ := hMd.2; have hwvQ : S.Q (w + v) = 0 := by
          rw [Q_add, hMd.1.2.2.2 w hwM, hvQ1, S.Bsy w v, hwB]; decide
        have hAne : map0 M ≠ U := fun heq => by
          have h1 := hU_Q1 (w + v) (heq ▸ mIM _ hwM); rw [hwvQ] at h1; exact z01 h1
        exact ⟨hAff, hAne, Or.inr ⟨hUsub, w + v, mIM _ hwM, hwvQ⟩⟩
      . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
        . left; exact iSI h
        . right; exact iSI h
    . rintro ⟨hsSb, hsCh, hsCd⟩; have hU_sub : ∀ A ∈ σ, U ⊆ A /\ ∃ x ∈ A, S.Q x = 0 := fun A hA => by
        rcases (hsSb A hA).2.2 with hAU | hUA
        . exfalso; obtain ⟨w, hwA⟩ := (hsSb A hA).1.1; have hwv : w = v := mS.mp (hU_sing ▸ hAU hwA); exact (hsSb A hA).2.1 (eqSC hAU (by rw [hU_card, hd0]; exact fCP.mpr ⟨w, hwA⟩))
        . exact hUA
      let τ := σ.image map0; have htIm : τ.image map0 = σ := by
        ext A; simp only [τ, mI]; exact ⟨by rintro ⟨M, ⟨A0, hA₀, rfl⟩, rfl⟩; dsimp only [map0]; rwa [trEq], fun hA => ⟨map0 A, ⟨A, hA, rfl⟩, trEq A v⟩⟩
      refine ⟨τ, (hGmem τ).mpr ⟨fun M hM => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
      . obtain ⟨A, hA, rfl⟩ := mI.mp hM; have hvA : v ∈ A := (hU_sub A hA).1 hvU; have hMlin := shLin (hsSb A hA).1 hvA; obtain ⟨x, hxA, hxQ⟩ := (hU_sub A hA).2; have hxvM : x + v ∈ map0 A := mIM _ hxA; have hB1 : S.B v (x + v) = 1 := by
          have h1 := Q_add S x v; rw [hMlin.2.2 (x + v) hxvM, hxQ, hvQ1, S.Bsy x v] at h1; have hBvx : S.B v x = 1 := by
            rcases z2c (S.B v x) with h0 | h1'
            . rw [h0] at h1; exact absurd h1 (by decide)
            . exact h1'
          rw [Bar, hBvx, B_self, add_zero]
        have hxv0 : x + v ≠ 0 := fun h0 => by rw [h0, Bzr] at hB1; exact z01 hB1
        exact ⟨sIffL.mpr ⟨hMlin, x + v, hxvM, hxv0⟩, x + v, hxvM, hB1⟩
      . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
        . left; exact iSI h
        . right; exact iSI h
      . have hc := cAg Finset.card htIm; rwa [cII _ hshJ, hsCd] at hc
  ·
    have hd1 : 1 ≤ d := by omega
    obtain ⟨L_lo, hLlS, hLlM⟩ := shAGO S.char2 hU_aff.1 hU_aff.2.1 hd1 hU_card; by_cases hd_eqr : d = r
    ·
      refine ⟨L_lo, by convert hLlS using 1; omega, fun σ => ?_, fun h => by omega⟩
      rw [hLlM]; constructor
      . rintro ⟨hsub, hch, hc⟩; refine ⟨fun A hA => ?_, hch, by omega⟩
        have hAs := hsub A hA; exact ⟨⟨hAs.1, hAs.2.2.2, fun x hx y hy => hU_aff.2.2 x (hAs.2.1 hx) y (hAs.2.1 hy)⟩, hAs.2.2.1, Or.inl hAs.2.1⟩
      . rintro ⟨hsub, hch, hc⟩; refine ⟨fun A hA => ?_, hch, by omega⟩
        obtain ⟨hAff, hAne, hAU | ⟨hUA, _⟩⟩ := hsub A hA
        . exact ⟨hAff.1, hAU, hAne, hAff.2.1⟩
        . exfalso; obtain ⟨j, hjr, hjc⟩ := cAff hT hr hAff; exact hAne (eqSC hUA (by rw [hjc, hU_card, hd_eqr]; exact p2leR hjr)).symm
    ·
      have hd_lt_r : d < r := by omega
      obtain ⟨D⟩ := exQL d S k minus hT (by omega) L_U hLU_lin hLU_card
      let w : D.W.V := D.proj v hv_orth; have hwQ : D.W.Q w = 1 := by rw [D.proj_Q]; exact hvQ1
      have hrW : (if minus then k - d - 1 else k - d) = r - d := by
        cases minus <;> simp at hr ⊢ <;> omega
      obtain ⟨F_hi0, hFhS, hFhM, _⟩ := ih_dx D.W (k - d) minus (r - d) w (by omega) (by omega) D.hType hrW hwQ
      let mapHi : FS D.W.V -> FS S.V := fun M => (D.liftLin M).image (· + v)
      have hmHj : fInj mapHi := hshJ.comp (D.llInj hLU_lin); let L_hi := F_hi0.map (Finset.image mapHi); have hLhS : PSh (r - d - 1) L_hi := (mapS hFhS mapHi (fun _ _ _ _ x _ y _ h => hmHj h)).1
      have hLhM : ∀ σ, σ ∈ L_hi ↔ (∀ A ∈ σ, S.AffS A /\ U ⊆ A /\ A ≠ U /\ ∃ x ∈ A, S.Q x = 0) ∧
          ChF σ /\ σ.card = r - d := by
        intro σ; rw [lMM]; constructor
        . rintro ⟨τ, hτ, rfl⟩; have hmax := (hFhM τ).mp hτ; refine ⟨fun A hA => ?_, fun A hA B hB => ?_, by rw [cII _ hmHj, hmax.2.2]⟩
          . obtain ⟨M, hM, rfl⟩ := mI.mp hA; have hMd := hmax.1 M hM; have hl := D.sLL hLU_lin hMd.1; have hAff : S.AffS (mapHi M) := affTr (toLin hl.1) v; have hUsub : U ⊆ mapHi M := by rw [← hU_eq]; exact iSI hl.2.1
            have hAne : mapHi M ≠ U := fun heq => hl.2.2 (hshJ (heq.trans hU_eq.symm))
            obtain ⟨y, hyL, hyB⟩ := (D.exB1L hLU_lin hv_orth M).mpr hMd.2; have hyvQ : S.Q (y + v) = 0 := by
              rw [Q_add, hl.1.2.2.2 y hyL, hvQ1, S.Bsy y v, hyB]; decide
            exact ⟨hAff, hUsub, hAne, y + v, mIM _ hyL, hyvQ⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hmax.2.1 A0 hA₀ B0 hB₀ with h | h
            . left; exact iSI ((D.llSub hLU_lin _ _).mpr h)
            . right; exact iSI ((D.llSub hLU_lin _ _).mpr h)
        . rintro ⟨hsSb, hsCh, hsCd⟩; let unmap : FS S.V -> FS D.W.V := fun A => D.projLin (A.image (· + v))
          have hround : ∀ A ∈ σ, mapHi (unmap A) = A := fun A hA => by
            have hAs := hsSb A hA; have hAlin := shLin hAs.1 (hAs.2.1 hvU); have hLU_sub : L_U ⊆ A.image (· + v) := iSI hAs.2.1; dsimp only [mapHi, unmap]; rw [D.llPrj hAlin hLU_sub, trEq]
          let τ := σ.image unmap; have htIm : τ.image mapHi = σ := by
            ext A; simp only [τ, mI]; exact ⟨by rintro ⟨M, ⟨A0, hA₀, rfl⟩, rfl⟩; rwa [hround A0 hA₀], fun hA => ⟨unmap A, ⟨A, hA, rfl⟩, hround A hA⟩⟩
          refine ⟨τ, (hFhM τ).mpr ⟨fun M hM => ?_, fun A hA B hB => ?_, ?_⟩, htIm⟩
          . obtain ⟨A, hA, rfl⟩ := mI.mp hM; have hAs := hsSb A hA; have hAlin := shLin hAs.1 (hAs.2.1 hvU); have hLU_sub : L_U ⊆ A.image (· + v) := iSI hAs.2.1; have hAneL : A.image (· + v) ≠ L_U := fun heq => hAs.2.2.1 (hshJ heq)
            have hproj_s := D.sPL hLU_lin hAlin hLU_sub hAneL; obtain ⟨x, hxA, hxQ⟩ := hAs.2.2.2; have hxv_in : x + v ∈ A.image (· + v) := mIM _ hxA; have hB1 : S.B v (x + v) = 1 := by
              have h1 := Q_add S x v; rw [hAlin.2.2 (x + v) hxv_in, hxQ, hvQ1, S.Bsy x v] at h1; have hBvx : S.B v x = 1 := by
                rcases z2c (S.B v x) with h0 | h1'
                . rw [h0] at h1; exact absurd h1 (by decide)
                . exact h1'
              rw [Bar, hBvx, B_self, add_zero]
            have hBw : ∃ u ∈ unmap A, D.W.B w u = 1 := (D.exB1L hLU_lin hv_orth (unmap A)).mp
                (by rw [D.llPrj hAlin hLU_sub]; exact ⟨x + v, hxv_in, hB1⟩)
            exact ⟨hproj_s, hBw⟩
          . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hsCh A0 hA₀ B0 hB₀ with h | h
            . left; exact (D.llSub hLU_lin _ _).mp (by
                have h1 := hround A0 hA₀; have h2 := hround B0 hB₀; dsimp only [mapHi] at h1 h2; rw [← trEq (D.liftLin (unmap A0)) v, <- trEq (D.liftLin (unmap B0)) v, h1, h2]; exact iSI h)
            . right; exact (D.llSub hLU_lin _ _).mp (by
                have h1 := hround A0 hA₀; have h2 := hround B0 hB₀; dsimp only [mapHi] at h1 h2; rw [← trEq (D.liftLin (unmap A0)) v, <- trEq (D.liftLin (unmap B0)) v, h1, h2]; exact iSI h)
          . have hc := cAg Finset.card htIm; rwa [cII _ hmHj, hsCd] at hc
      have hdPr : ∀ σ₁ ∈ L_lo, ∀ σ₂ ∈ L_hi, Disjoint σ₁ σ₂ := by
        intro σ₁ h1 σ₂ h2; rw [dL]; intro A hA1 hA2; exact ((hLlM σ₁).mp h1).1 A hA1 |>.2.2.1
          (sAsy (((hLlM σ₁).mp h1).1 A hA1).2.1 (((hLhM σ₂).mp h2).1 A hA2).2.1)
      have hprod := prodS hLlS hLhS hdPr; refine ⟨L_lo.flatMap (fun σ₁ => L_hi.map (fun σ₂ => σ₁ ∪ σ₂)), by convert hprod.1 using 1; omega, fun σ => ?_, fun h => by omega⟩
      simp only [lMFM, lMM]; constructor
      . rintro ⟨σ₁, h1, σ₂, h2, rfl⟩; have hlo := (hLlM σ₁).mp h1; have hhi := (hLhM σ₂).mp h2; refine ⟨fun A hA => ?_, fun A hA B hB => ?_, ?_⟩
        . rcases mU.mp hA with hA1 | hA2
          . have hAs := hlo.1 A hA1; exact ⟨⟨hAs.1, hAs.2.2.2, fun x hx y hy => hU_aff.2.2 x (hAs.2.1 hx) y (hAs.2.1 hy)⟩, hAs.2.2.1, Or.inl hAs.2.1⟩
          . have hAs := hhi.1 A hA2; exact ⟨hAs.1, hAs.2.2.1, Or.inr ⟨hAs.2.1, hAs.2.2.2⟩⟩
        . rcases mU.mp hA with hA1 | hA2 <;> rcases mU.mp hB with hB1 | hB2
          . exact hlo.2.1 A hA1 B hB1
          . left; exact (hlo.1 A hA1).2.1.trans (hhi.1 B hB2).2.1
          . right; exact (hlo.1 B hB1).2.1.trans (hhi.1 A hA2).2.1
          . exact hhi.2.1 A hA2 B hB2
        . rw [cUD (hdPr σ₁ h1 σ₂ h2), hlo.2.2, hhi.2.2]; omega
      . rintro ⟨hsSb, hsCh, hsCd⟩; let σ₁ := σ.filter (fun A => A ⊆ U)
        let σ₂ := σ.filter (fun A => U ⊆ A)
        have hdisj12 : Disjoint σ₁ σ₂ := by
          rw [dL]; intro A h1 h2; exact (hsSb A (mF.mp h1).1).2.1
            (sAsy (mF.mp h1).2 (mF.mp h2).2)
        have hunion : σ₁ ∪ σ₂ = σ := by
          ext A; simp only [σ₁, σ₂, mU, mF]; exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h, fun hA => by rcases (hsSb A hA).2.2 with h | ⟨h, _⟩; exact Or.inl ⟨hA, h⟩; exact Or.inr ⟨hA, h⟩⟩
        have hUnot : U ∉ σ := fun h => (hsSb U h).2.1 rfl
        have hfCh : S.MaxA r (insert U σ) := by
          refine ⟨fun A hA => by rcases mIn.mp hA with rfl | hA'; exact hU_aff; exact (hsSb A hA').1, fun A hA B hB => ?_, by rw [cIn hUnot, hsCd]⟩
          rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . rcases (hsSb B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
          . rcases (hsSb A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
          . exact hsCh A hA' B hB'
        have hσ₁_card : σ₁.card = d := by
          have hsub : σ₁.image Finset.card ⊆ (Finset.range d).image (fun j => 2 ^ j) := by
            intro n hn; obtain ⟨A, hA, rfl⟩ := mI.mp hn; have hAσ := (mF.mp hA).1; have hAU := (mF.mp hA).2; obtain ⟨j, _, hjc⟩ := cAff hT hr (hsSb A hAσ).1; have hlt := cLtC (ssN.mpr ⟨hAU, (hsSb A hAσ).2.1⟩); rw [hjc, hU_card] at hlt; have hjlt := p2lt.mp hlt; exact mI.mpr ⟨j, mRg.mpr hjlt, hjc.symm⟩
          have hsup : (Finset.range d).image (fun j => 2 ^ j) ⊆ σ₁.image Finset.card := by
            intro n hn; obtain ⟨j, hj, rfl⟩ := mI.mp hn; have hjlt := mRg.mp hj; obtain ⟨A, hA_ins, hAc, _⟩ := afDm hT hr hfCh j (by omega)
            have hAne : A ≠ U := fun h => by
              rw [h, hU_card] at hAc; have := p2inj hAc; omega
            have hAσ : A ∈ σ := (mIn.mp hA_ins).resolve_left hAne; have hAU : A ⊆ U := by
              rcases (hsSb A hAσ).2.2 with h | ⟨h, _⟩
              . exact h
              . exfalso; have hle := cLC h; rw [hU_card, hAc] at hle; have := p2le.mp hle; omega
            exact mI.mpr ⟨A, mF.mpr ⟨hAσ, hAU⟩, hAc⟩
          have hinj : sIO Finset.card (σ₁ : Set (FS S.V)) := fun A hA B hB hAB => by
            rcases hsCh A (mF.mp hA).1 B (mF.mp hB).1 with h | h
            . exact eqSC h (le_of_eq hAB.symm)
            . exact (eqSC h (le_of_eq hAB)).symm
          rw [← cIO hinj, sAsy hsub hsup, cII _ p2inj, fCRg]
        have hσ₂_card : σ₂.card = r - d := by
          have hc := cAg Finset.card hunion; rw [cUD hdisj12, hσ₁_card, hsCd] at hc; omega
        refine ⟨σ₁, (hLlM σ₁).mpr ⟨fun A hA => ⟨(hsSb A (mF.mp hA).1).1.1, (mF.mp hA).2, (hsSb A (mF.mp hA).1).2.1, (hsSb A (mF.mp hA).1).1.2.1⟩, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₁_card⟩, σ₂, (hLhM σ₂).mpr ⟨fun A hA => ?_, fun A hA B hB => hsCh A (mF.mp hA).1 B (mF.mp hB).1, hσ₂_card⟩, hunion⟩
        have hAσ := (mF.mp hA).1; have hUA := (mF.mp hA).2; rcases (hsSb A hAσ).2.2 with hAU | ⟨_, hQ0⟩
        . exact absurd (sAsy hAU hUA) (hsSb A hAσ).2.1
        . exact ⟨(hsSb A hAσ).1, hUA, (hsSb A hAσ).2.1, hQ0⟩
lemma shABS {r k d : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr1 : 1 ≤ r) (hdr : d ≤ r)
    (ih_dx : ∀ (W : QS) (k' : ℕ) (minus' : Bool) (r' : ℕ) (v0' : W.V), 1 ≤ r' -> r' ≤ r -> W.HTyp k' minus' -> (if minus' then k' - 1 else k') = r' -> W.Q v0' = 1 → ∃ F : List (FS (FS W.V)), PSh (r' - 1) F ∧ (∀ σ, σ ∈ F ↔ W.MaxDX v0' r' σ) /\ HasSp F)
    {F_prev : List (FS (FS S.V))}
    (hF_sh : PSh r F_prev)
    (hF_mem : ∀ σ, σ ∈ F_prev ↔ S.MaxA r σ /\ ∀ U ∈ σ, (∀ x ∈ U, S.Q x = 1) -> U.card < 2 ^ d)
    (hF_span : 1 ≤ d -> HasSp F_prev) :
    ∃ F_next : List (FS (FS S.V)), PSh r F_next ∧
      (∀ σ, σ ∈ F_next ↔ S.MaxA r σ /\ ∀ U ∈ σ, (∀ x ∈ U, S.Q x = 1) -> U.card < 2 ^ (d + 1)) ∧
      HasSp F_next := by
  classical
  let Bd : FS (FS S.V) := Finset.univ.filter (fun U => S.AffS U /\ U.card = 2 ^ d /\ ∀ x ∈ U, S.Q x = 1)
  let apices : List (FS S.V) := Bd.toList; have haNd : apices.Nodup := nTL Bd; have hap_spec : ∀ U ∈ apices, S.AffS U /\ U.card = 2 ^ d /\ ∀ x ∈ U, S.Q x = 1 := fun U hU => (mF.mp (mTL.mp hU)).2
  let L_of : FS S.V -> List (FS (FS S.V)) := fun U =>
    if h : U ∈ Bd then
      Classical.choose (shABL hT hr hr1 hdr ih_dx (mF.mp h).2.1 (mF.mp h).2.2.1 (mF.mp h).2.2.2)
    else []
  have hL_spec : ∀ U ∈ apices, PSh (r - 1) (L_of U) ∧
      (∀ σ, σ ∈ L_of U ↔ (∀ A ∈ σ, S.AffS A /\ A ≠ U /\ (A ⊆ U \/ (U ⊆ A /\ ∃ x ∈ A, S.Q x = 0))) ∧ ChF σ /\ σ.card = r) ∧
      (d = 0 -> HasSp (L_of U)) := fun U hU => by
    have hUB : U ∈ Bd := mTL.mp hU; simp only [L_of, hUB, ↓reduceDIte]; exact Classical.choose_spec (shABL hT hr hr1 hdr ih_dx (mF.mp hUB).2.1 (mF.mp hUB).2.2.1 (mF.mp hUB).2.2.2)
  have hab := appBs hr1 hF_sh apices haNd L_of
    (fun U hU τ hτ hUin => ((hF_mem τ).mp hτ).2 U hUin (hap_spec U hU).2.2 |>.ne (hap_spec U hU).2.1)
    (fun U hU => (hL_spec U hU).1)
    (fun U' hU' U hU σ hσ hU'in => by
      have hσs := ((hL_spec U hU).2.1 σ).mp hσ; have hU's := hap_spec U' hU'; have hUs := hap_spec U hU; have h1 := hσs.1 U' hU'in; rcases h1.2.2 with hsub | ⟨_, x, hxU', hxQ⟩
      . exact h1.2.1 (eqSC hsub (by rw [hUs.2.1, hU's.2.1]))
      . have h1' := hU's.2.2 x hxU'; rw [hxQ] at h1'; exact z01 h1')
    (fun U hU σ hσ => by
      have hUs := hap_spec U hU; have hσs := ((hL_spec U hU).2.1 σ).mp hσ; have hUnot : U ∉ σ := fun h => (hσs.1 U h).2.1 rfl
      have hfCh : S.MaxA r (insert U σ) := by
        refine ⟨fun A hA => by rcases mIn.mp hA with rfl | hA'; exact hUs.1; exact (hσs.1 A hA').1, fun A hA B hB => ?_, by rw [cIn hUnot, hσs.2.2]⟩
        rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
        . left; exact sRfl
        . rcases (hσs.1 B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
        . rcases (hσs.1 A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        . exact hσs.2.1 A hA' B hB'
      by_cases hd0 : d = 0
      ·
        obtain ⟨A_1, hA1_ins, hA1_c, _⟩ := afDm hT hr hfCh 1 hr1; have hA1_neU : A_1 ≠ U := fun h => by rw [h, hUs.2.1, hd0] at hA1_c; omega
        have hA1_σ : A_1 ∈ σ := (mIn.mp hA1_ins).resolve_left hA1_neU; have hU_sub_A1 : U ⊆ A_1 /\ ∃ y ∈ A_1, S.Q y = 0 := by
          rcases (hσs.1 A_1 hA1_σ).2.2 with h | h
          . exfalso; have hle := cLC h; rw [hA1_c, hUs.2.1, hd0] at hle; omega
          . exact h
        obtain ⟨y, hyA1, hyQ0⟩ := hU_sub_A1.2; have hA1a : ∀ A ∈ σ, A_1 ⊆ A := fun A hA => by
          rcases hσs.2.1 A_1 hA1_σ A hA with h | h
          . exact h
          . obtain ⟨j, _, hjc⟩ := cAff hT hr (hσs.1 A hA).1; have hle := cLC h; rw [hjc, hA1_c] at hle; have h1 := p2le.mp hle; have h2 : 0 < j := by
              rcases (hσs.1 A hA).2.2 with hAU | ⟨hUA, _⟩
              . exfalso; exact (hσs.1 A hA).2.1 (eqSC hAU (by rw [hUs.2.1, hd0]; exact fCP.mpr (hσs.1 A hA).1.1))
              . have hlt := cLtC (ssN.mpr ⟨hUA, (hσs.1 A hA).2.1.symm⟩); rw [hUs.2.1, hd0, hjc] at hlt; exact p2lt.mp hlt
            have hEq : A = A_1 := eqSC h (by rw [hjc, hA1_c, (by omega : j = 1)])
            exact hEq.symm.subset
        have hy_not : ({y} : FS S.V) ∉ σ := fun hmem => by
          have hle := cLC (hA1a _ hmem); rw [hA1_c, cSg] at hle; omega
        refine ⟨insert {y} σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
        . intro A hA; rcases mIn.mp hA with rfl | hA'
          . exact affSgl S y
          . exact (hσs.1 A hA').1
        . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . left; exact sSub.mpr (hA1a B hB' hyA1)
          . right; exact sSub.mpr (hA1a A hA' hyA1)
          . exact hσs.2.1 A hA' B hB'
        . rw [cIn hy_not, hσs.2.2]
        . intro A hA hall; have hyA : y ∈ A := by
            rcases mIn.mp hA with rfl | hA'
            . exact mSS y
            . exact hA1a A hA' hyA1
          have h1 := hall y hyA; rw [hyQ0] at h1; exact absurd h1 z01
      ·
        obtain ⟨H, hH_ins, hH_c, _⟩ := afDm hT hr hfCh (d - 1) (by omega)
        have hH_neU : H ≠ U := fun h => by
          rw [h, hUs.2.1] at hH_c; have := p2inj hH_c; omega
        have hH_σ : H ∈ σ := (mIn.mp hH_ins).resolve_left hH_neU; have hHsU : H ⊆ U := by
          rcases (hσs.1 H hH_σ).2.2 with h | ⟨h, _⟩
          . exact h
          . exfalso; have hle := cLC h; rw [hUs.2.1, hH_c] at hle; have := p2le.mp hle; omega
        obtain ⟨v0, hv0H⟩ := (hσs.1 H hH_σ).1.1; have hLH_lin : S.LinS (H.image (· + v0)) := shLin (hσs.1 H hH_σ).1 hv0H; have hLH_card : (H.image (· + v0)).card = 2 ^ (d - 1) := by rw [cTr, hH_c]
        by_cases hd_eqr : d = r
        ·
          have hv0U : v0 ∈ U := hHsU hv0H; have hv0_spec : S.Q v0 = 1 /\ ∀ z ∈ U.image (· + v0), S.B v0 z = 0 := (affQ1 (shLin hUs.1 hv0U) v0).mp
              (by rw [trEq]; exact hUs.2.2)
          have hv0_orth : ∀ z ∈ H.image (· + v0), S.B v0 z = 0 := fun z hz => hv0_spec.2 z (iSI hHsU hz)
          obtain ⟨D⟩ := exQL (r - 1) S k minus hT (by omega) (H.image (· + v0)) hLH_lin (by rw [hLH_card, hd_eqr])
          have hrW : (if minus then k - (r - 1) - 1 else k - (r - 1)) = 1 := by
            cases minus <;> simp at hr ⊢ <;> omega
          let w : D.W.V := D.proj v0 hv0_orth; have hwQ : D.W.Q w = 1 := by rw [D.proj_Q]; exact hv0_spec.1
          obtain ⟨p, hpS, hBwp⟩ := exSB1 D.hType (by omega) hwQ
          have hp0 : p ≠ 0 := (mF.mp hpS).2.1; let L' := D.liftLin (D.W.sL p); let U' := L'.image (· + v0); have hL's := D.sLL hLH_lin (sLsng hpS); have hL'c : L'.card = 2 ^ r := by
            rw [D.cLL hLH_lin, cSL hp0, hLH_card, hd_eqr]; cases r with | zero => omega | succ r' => simp [pow_succ', mul_comm]
          have hU'aff : S.AffS U' := affTr (toLin hL's.1) v0; have hU'c : U'.card = 2 ^ r := by rw [cTr, hL'c]
          have hHsU' : H ⊆ U' := by
            rw [← trEq H v0]; exact iSI hL's.2.1
          have hU'_Q0 : ∃ y ∈ U', S.Q y = 0 := by
            obtain ⟨z, hzL', hzB⟩ := (D.exB1L hLH_lin hv0_orth (D.W.sL p)).mpr
              ⟨p, by simp [sL], hBwp⟩
            exact ⟨z + v0, mIM _ hzL', by rw [Q_add, hL's.1.2.2.2 z hzL', hv0_spec.1, S.Bsy z v0, hzB]; decide⟩
          have hU'_not : U' ∉ σ := fun hmem => by
            rcases (hσs.1 U' hmem).2.2 with hsub | ⟨hsub, _⟩
            . exact (hσs.1 U' hmem).2.1 (eqSC hsub (by rw [hUs.2.1, hU'c, hd_eqr]))
            . obtain ⟨y, hyU', hyQ0⟩ := hU'_Q0; have hEq : U = U' := eqSC hsub (by rw [hUs.2.1, hU'c, hd_eqr])
              have h1 := hUs.2.2 y (hEq ▸ hyU'); rw [hyQ0] at h1; exact z01 h1
          have hUpt : ∀ A ∈ σ, A ⊆ U' := fun A hA => by
            have hAU : A ⊆ U := by
              rcases (hσs.1 A hA).2.2 with h | ⟨h, _⟩
              . exact h
              . exfalso; obtain ⟨j, hjr, hjc⟩ := cAff hT hr (hσs.1 A hA).1; exact (hσs.1 A hA).2.1 (eqSC h (by rw [hjc, hUs.2.1, hd_eqr]; exact p2leR hjr)).symm
            have hAsH : A ⊆ H := by
              rcases hσs.2.1 A hA H hH_σ with h | h
              . exact h
              . obtain ⟨j, _, hjc⟩ := cAff hT hr (hσs.1 A hA).1; have hlt := cLtC (ssN.mpr ⟨hAU, (hσs.1 A hA).2.1⟩); have hle := cLC h; rw [hjc, hUs.2.1] at hlt; rw [hH_c, hjc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : H = A := eqSC h (by rw [hjc, hH_c, (by omega : j = d - 1)])
                exact hEq.symm.subset
            exact hAsH.trans hHsU'
          refine ⟨insert U' σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
          . intro A hA; rcases mIn.mp hA with rfl | hA'; exact hU'aff; exact (hσs.1 A hA').1
          . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
            . left; exact sRfl
            . right; exact hUpt B hB'
            . left; exact hUpt A hA'
            . exact hσs.2.1 A hA' B hB'
          . rw [cIn hU'_not, hσs.2.2]
          . intro A hA hall; rcases mIn.mp hA with rfl | hA'
            . obtain ⟨y, hyU', hyQ0⟩ := hU'_Q0; have h1 := hall y hyU'; rw [hyQ0] at h1; exact absurd h1 z01
            . rcases (hσs.1 A hA').2.2 with hAU | ⟨_, x, hxA, hxQ0⟩
              . exact cLtC (ssN.mpr ⟨hAU, (hσs.1 A hA').2.1⟩) |>.trans_eq hUs.2.1
              . have h1 := hall x hxA; rw [hxQ0] at h1; exact absurd h1 z01
        ·
          obtain ⟨A_hi, hAhi_ins, hAhc, _⟩ := afDm hT hr hfCh (d + 1) (by omega)
          have hAhi_neU : A_hi ≠ U := fun h => by
            rw [h, hUs.2.1] at hAhc; have := p2inj hAhc; omega
          have hAhi_σ : A_hi ∈ σ := (mIn.mp hAhi_ins).resolve_left hAhi_neU; have hUsA : U ⊆ A_hi /\ ∃ y ∈ A_hi, S.Q y = 0 := by
            rcases (hσs.1 A_hi hAhi_σ).2.2 with h | h
            . exfalso; have hle := cLC h; rw [hAhc, hUs.2.1] at hle; have := p2le.mp hle; omega
            . exact h
          obtain ⟨y, hyAhi, hyQ0⟩ := hUsA.2; have hy_notU : y ∉ U := fun hyU => by have h1 := hUs.2.2 y hyU; rw [hyQ0] at h1; exact z01 h1
          have hLhi_lin : S.LinS (A_hi.image (· + v0)) := shLin (hσs.1 A_hi hAhi_σ).1 (hUsA.1 (hHsU hv0H)); have hyv_not : y + v0 ∉ H.image (· + v0) := fun hmem => by
            obtain ⟨z, hzH, hz_eq⟩ := mI.mp hmem; exact hy_notU (hHsU ((add_right_cancel hz_eq) ▸ hzH))
          let L' := (H.image (· + v0)) ∪ (H.image (· + v0)).image (· + (y + v0)); have hL' := lAdj hLH_lin hLhi_lin
            (iSI (hHsU.trans hUsA.1))
            (mIM _ hyAhi) hyv_not
          let U' := L'.image (· + v0); have hU'aff : S.AffS U' := affTr hL'.1 v0; have hU'c : U'.card = 2 ^ d := by
            rw [cTr, hL'.2.2.2.2, hLH_card]; cases d with | zero => omega | succ d' => simp [pow_succ']
          have hHsU' : H ⊆ U' := by rw [← trEq H v0]; exact iSI hL'.2.1
          have hU'_sub_Ahi : U' ⊆ A_hi := by rw [← trEq A_hi v0]; exact iSI hL'.2.2.1
          have hyU' : y ∈ U' := by
            have := mIM (· + v0) hL'.2.2.2.1; rwa [acR] at this
          have hU'_not : U' ∉ σ := fun hmem => by
            rcases (hσs.1 U' hmem).2.2 with hsub | ⟨hsub, _⟩
            . exact hy_notU (hsub hyU')
            . exact hy_notU (by
                have hEq : U = U' := eqSC hsub (by rw [hUs.2.1, hU'c])
                exact hEq ▸ hyU')
          have hUpc : ∀ A ∈ σ, A ⊆ U' \/ U' ⊆ A := fun A hA => by
            rcases (hσs.1 A hA).2.2 with hAU | ⟨hUA, _⟩
            . left; have hAsH : A ⊆ H := by
                rcases hσs.2.1 A hA H hH_σ with h | h
                . exact h
                . obtain ⟨j, _, hjc⟩ := cAff hT hr (hσs.1 A hA).1; have hlt := cLtC (ssN.mpr ⟨hAU, (hσs.1 A hA).2.1⟩); have hle := cLC h; rw [hjc, hUs.2.1] at hlt; rw [hH_c, hjc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : H = A := eqSC h (by rw [hjc, hH_c, (by omega : j = d - 1)])
                  exact hEq.symm.subset
              exact hAsH.trans hHsU'
            . right; have hAhs : A_hi ⊆ A := by
                rcases hσs.2.1 A_hi hAhi_σ A hA with h | h
                . exact h
                . obtain ⟨j, _, hjc⟩ := cAff hT hr (hσs.1 A hA).1; have hlt := cLtC (ssN.mpr ⟨hUA, (hσs.1 A hA).2.1.symm⟩); have hle := cLC h; rw [hUs.2.1, hjc] at hlt; rw [hjc, hAhc] at hle; have h1 := p2lt.mp hlt; have h2 := p2le.mp hle; have hEq : A = A_hi := eqSC h (by rw [hjc, hAhc, (by omega : j = d + 1)])
                  exact hEq.symm.subset
              exact hU'_sub_Ahi.trans hAhs
          refine ⟨insert U' σ, (hF_mem _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, sIn _ _⟩
          . intro A hA; rcases mIn.mp hA with rfl | hA'; exact hU'aff; exact (hσs.1 A hA').1
          . intro A hA B hB; rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
            . left; exact sRfl
            . exact (hUpc B hB').symm
            . exact hUpc A hA'
            . exact hσs.2.1 A hA' B hB'
          . rw [cIn hU'_not, hσs.2.2]
          . intro A hA hall; rcases mIn.mp hA with rfl | hA'
            . have h1 := hall y hyU'; rw [hyQ0] at h1; exact absurd h1 z01
            . rcases (hσs.1 A hA').2.2 with hAU | ⟨_, x, hxA, hxQ0⟩
              . exact cLtC (ssN.mpr ⟨hAU, (hσs.1 A hA').2.1⟩) |>.trans_eq hUs.2.1
              . have h1 := hall x hxA; rw [hxQ0] at h1; exact absurd h1 z01)
  refine ⟨F_prev ++ apices.flatMap (fun U => (L_of U).map (fun σ => insert U σ)), hab.1, fun σ => ?_, ?_⟩
  . simp only [lMA, lMFM, lMM]; constructor
    . rintro (hprev | ⟨U, hU, σ₀, hσ₀, rfl⟩)
      . have hp := (hF_mem σ).mp hprev; exact ⟨hp.1, fun A hA hall => lt_trans (hp.2 A hA hall) (p2ltR (Nat.lt_succ_self d))⟩
      . have hUs := hap_spec U hU; have hσs := ((hL_spec U hU).2.1 σ₀).mp hσ₀; have hUnot : U ∉ σ₀ := fun h => (hσs.1 U h).2.1 rfl
        refine ⟨⟨fun A hA => by rcases mIn.mp hA with rfl | hA'; exact hUs.1; exact (hσs.1 A hA').1, fun A hA B hB => ?_, by rw [cIn hUnot, hσs.2.2]⟩, fun A hA hall => ?_⟩
        . rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
          . left; exact sRfl
          . rcases (hσs.1 B hB').2.2 with h | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
          . rcases (hσs.1 A hA').2.2 with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
          . exact hσs.2.1 A hA' B hB'
        . rcases mIn.mp hA with rfl | hA'
          . rw [hUs.2.1]; exact p2ltR (Nat.lt_succ_self d)
          . rcases (hσs.1 A hA').2.2 with hAU | ⟨_, x, hxA, hxQ0⟩
            . exact lt_of_le_of_lt (cLC hAU |>.trans_eq hUs.2.1)
                (p2ltR (Nat.lt_succ_self d))
            . have h1 := hall x hxA; rw [hxQ0] at h1; exact absurd h1 z01
    . rintro ⟨hmax, hlt⟩; by_cases hprev : ∀ A ∈ σ, (∀ x ∈ A, S.Q x = 1) -> A.card < 2 ^ d
      . exact Or.inl ((hF_mem σ).mpr ⟨hmax, hprev⟩)
      . right; push Not at hprev; obtain ⟨U, hUσ, hUQ1, hUge⟩ := hprev; have hUlt := hlt U hUσ hUQ1; obtain ⟨j, _, hjc⟩ := cAff hT hr (hmax.1 U hUσ); have hj_eq : j = d := by
          rw [hjc] at hUge hUlt; have h1 := p2le.mp hUge; have h2 := p2lt.mp hUlt; omega
        have hUc : U.card = 2 ^ d := by rw [hjc, hj_eq]
        have hUB : U ∈ Bd := mF.mpr ⟨mUv _, hmax.1 U hUσ, hUc, hUQ1⟩; have hUap : U ∈ apices := mTL.mpr hUB; refine ⟨U, hUap, σ.erase U, ((hL_spec U hUap).2.1 _).mpr ⟨fun A hA => ?_, fun A hA B hB => hmax.2.1 A (mEr hA) B (mEr hB), by rw [cEr hUσ, hmax.2.2]; omega⟩, iEr hUσ⟩
        have hAσ := mEr hA; have hAne := nEr hA; refine ⟨hmax.1 A hAσ, hAne, ?_⟩; rcases hmax.2.1 A hAσ U hUσ with hAU | hUA
        . exact Or.inl hAU
        . right; refine ⟨hUA, ?_⟩; by_contra hall; push Not at hall; have hAQ1 : ∀ x ∈ A, S.Q x = 1 := fun x hx => (z2n0 _).mp (hall x hx)
          have hAlt := hlt A hAσ hAQ1; have hAgt := cLtC (ssN.mpr ⟨hUA, hAne.symm⟩); obtain ⟨j', _, hj'c⟩ := cAff hT hr (hmax.1 A hAσ); rw [hj'c, hUc] at hAgt; rw [hj'c] at hAlt; have h1 := p2lt.mp hAgt; have h2 := p2lt.mp hAlt; omega
  . by_cases hd0 : d = 0
    . obtain ⟨v, hvQ1⟩ := exQ1 hT (by omega)
      have hU_ap : ({v} : FS S.V) ∈ apices := mTL.mpr (mF.mpr ⟨mUv _, affSgl S v, by simp [hd0], fun x hx => by rw [mS.mp hx]; exact hvQ1⟩)
      exact hab.2.2.2 {v} hU_ap ((hL_spec {v} hU_ap).2.2 hd0)
    . exact hab.2.2.1 (hF_span (by omega))
theorem shDA : ∀ (r : ℕ), (∀ (S : QS) (k : ℕ) (minus : Bool) (v0 : S.V), 1 ≤ r -> S.HTyp k minus -> (if minus then k - 1 else k) = r -> S.Q v0 = 1 → ∃ F : List (FS (FS S.V)), PSh (r - 1) F ∧ (∀ σ, σ ∈ F ↔ S.MaxDX v0 r σ) /\ HasSp F) ∧
    (∀ (S : QS) (k : ℕ) (minus : Bool), S.HTyp k minus -> (if minus then k - 1 else k) = r → ∃ F : List (FS (FS S.V)), PSh r F ∧ (∀ σ, σ ∈ F ↔ S.MaxA r σ) /\ (1 ≤ r -> HasSp F)) := by
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
    have h_dx_r : ∀ (S : QS) (k : ℕ) (minus : Bool) (v0 : S.V), 1 ≤ r -> S.HTyp k minus -> (if minus then k - 1 else k) = r -> S.Q v0 = 1 →
        ∃ F : List (FS (FS S.V)), PSh (r - 1) F ∧
          (∀ σ, σ ∈ F ↔ S.MaxDX v0 r σ) /\ HasSp F := by
      classical
      intro S k minus v0 hr1 hT hr hv0Q; by_cases hr_eq1 : r = 1
      ·
        subst hr_eq1; let X := S.aS.filter (fun w => S.B v0 w = 1)
        have hX2 : 2 ≤ X.card := cXg2 hT (by omega) hv0Q
        let F : List (FS (FS S.V)) := X.toList.map (fun w => {S.sL w})
        have hFNd : F.Nodup := by
          refine lNMo ?_ (nTL X); intro w1 hw₁ w2 hw2 heq; have h1 : S.sL w1 = S.sL w2 := Finset.singleton_injective heq; have hw10 : w1 ≠ 0 := (mF.mp (mF.mp (mTL.mp hw₁)).1).2.1; have hmem : w1 ∈ S.sL w2 := h1 ▸ (by simp [sL])
          simp only [sL, mIn, mS] at hmem; exact hmem.resolve_left hw10
        have hF_len : 2 ≤ F.length := by simp [F, Finset.length_toList]; exact hX2
        have hF_sh : PSh 0 F :=
          { nonempty := fun h => by rw [h] at hF_len; simp at hF_len
            nodup := hFNd
            card_eq := fun σ hσ => by obtain ⟨w, _, rfl⟩ := lMM.mp hσ; simp
            shell := fun j hj hjpos => by
              obtain ⟨w, _, hget⟩ := lMM.mp (lGEM hj); have hτ0 : F[0]'(by omega) ∈ F.take j := by
                rw [lMGE]; exact ⟨0, by simp; omega, by simp⟩
              have hres : rSet (F.take j) F[j] = F[j] := by
                apply sAsy (fFS _ _); intro x hx; simp only [mF]; refine ⟨hx, F[0]'(by omega), hτ0, ?_⟩
                rw [← hget] at hx ⊢; rw [mS.mp hx, Finset.erase_singleton]; exact eSb _
              refine ⟨by rw [hres, <- hget]; simp, fun τ hτ => ?_⟩
              obtain ⟨i, hi, hti⟩ := lMGE.mp hτ; have hi_lt : i < j := by simp at hi; omega
              rw [hres, <- hget]; refine ⟨S.sL w, mSS _, fun hmem => ?_⟩
              have hne : F[i]'(by omega) ≠ F[j] := fun heq => by
                have := (lNI hFNd).mp heq; omega
              obtain ⟨w', _, hget'⟩ := lMM.mp (lGEM (by omega : i < F.length))
              rw [← hti, lGT, <- hget'] at hmem; have heq := mS.mp hmem; exact hne (by rw [← hget', <- hget, heq]) }
        refine ⟨F, hF_sh, fun σ => ?_, hSp0 hF_sh hF_len⟩
        simp only [F, lMM, mTL, X, mF]; constructor
        . rintro ⟨w, ⟨hwS, hwB⟩, rfl⟩; exact ⟨fun M hM => by rw [mS.mp hM]; exact ⟨sLsng hwS, w, by simp [sL], hwB⟩, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; exact Or.inl sRfl, by simp⟩
        . rintro ⟨hsub, _, hc⟩; obtain ⟨M, rfl⟩ := fC1.mp hc; have hMd := hsub M (mSS M); obtain ⟨w, hwM, hwB⟩ := hMd.2; have hw0 : w ≠ 0 := fun h0 => by rw [h0, Bzr] at hwB; exact z01 hwB
          have hwQ : S.Q w = 0 := hMd.1.2.2.2 w hwM; have hwS : w ∈ S.aS := by simp [aS, hw0, hwQ]
          obtain ⟨d, hd1, hdc⟩ := cLin 1 S k minus hT hr (toLin hMd.1); have h2 : 2 ≤ M.card := (cSL hw0) ▸ cLC ((sLsub hMd.1).mpr hwM); have hd_eq : d = 1 := by
            by_contra hne; have : d = 0 := by omega
            rw [hdc, this] at h2; omega
          have hMeq : M = S.sL w := (eqSC ((sLsub hMd.1).mpr hwM) (by rw [hdc, hd_eq, cSL hw0]; norm_num)).symm
          exact ⟨w, ⟨hwS, hwB⟩, by rw [hMeq]⟩
      ·
        have hr2 : 2 ≤ r := by omega
        obtain ⟨p1, hp1S, hp1B⟩ := exSB1 hT (by omega) hv0Q
        let p1' := v0 + p1; have hp1Q : S.Q p1 = 0 := (mF.mp hp1S).2.2; have hp1'Q : S.Q p1' = 0 := by dsimp only [p1']; rw [Q_add, hv0Q, hp1Q, hp1B]; decide
        have hp1'B : S.B v0 p1' = 1 := by dsimp only [p1']; rw [Bar, B_self, zero_add]; exact hp1B
        have hp1'0 : p1' ≠ 0 := fun h => by rw [h, Bzr] at hp1'B; exact z01 hp1'B
        have hp1'S : p1' ∈ S.aS := by simp [aS, hp1'0, hp1'Q]
        obtain ⟨F0, hF0_sh, hF0_mem⟩ := shDF0 hT hr hr2 hp1S hp1B; have hD0_loop : ∀ t : ℕ, t ≤ r - 1 →
            ∃ F : List (FS (FS S.V)), PSh (r - 1) F ∧
              ∀ σ, σ ∈ F ↔ S.MaxDX v0 r σ /\ (∀ M ∈ σ, p1' ∉ M) ∧
                ∀ M ∈ σ, (∀ x ∈ M, S.B p1' x = 0) -> M.card < 2 ^ (t + 1) := by
          intro t; induction t with
          | zero =>
            intro _; refine ⟨F0, hF0_sh, fun σ => ?_⟩
            rw [hF0_mem]; constructor
            . rintro ⟨hmax, x, hxX1, hx_in⟩; have hx_spec := (mF.mp hxX1).2; have hxB' : S.B p1' x = 1 := by
                dsimp only [p1']; rw [B_add_left', hx_spec.1, hx_spec.2, add_zero]
              have hx_in_all : ∀ M ∈ σ, x ∈ M := fun M hM => by
                rcases hmax.2.1 (S.sL x) hx_in M hM with h | h
                . exact h (by simp [sL])
                . rw [eqSL (hmax.1 M hM).1 h]; simp [sL]
              refine ⟨hmax, fun M hM hp_in => ?_, fun M hM horth => ?_⟩
              . have h0 := Bs0 (hmax.1 M hM).1 hp_in (hx_in_all M hM); rw [h0] at hxB'; exact z01 hxB'
              . have h0 := horth x (hx_in_all M hM); rw [h0] at hxB'; exact absurd hxB' z01
            . rintro ⟨hmax, _, horth_lt⟩; obtain ⟨M1, hM1_in, hM1_c, _⟩ := dxDm hT hr hmax 1 (by omega) (by omega)
              have hex : ∃ x ∈ M1, S.B p1' x = 1 := by
                by_contra hno; push Not at hno
                have horth : ∀ x ∈ M1, S.B p1' x = 0 := fun x hx => (z2n1 _).mp (hno x hx)
                have hlt := horth_lt M1 hM1_in horth; rw [hM1_c] at hlt; omega
              obtain ⟨x, hxM1, hxB'⟩ := hex; have hx0 : x ≠ 0 := fun h0 => by rw [h0, Bzr] at hxB'; exact z01 hxB'
              have hxQ : S.Q x = 0 := (hmax.1 M1 hM1_in).1.2.2.2 x hxM1; have hM1_eq : M1 = S.sL x := (eqSC ((sLsub (hmax.1 M1 hM1_in).1).mpr hxM1) (by rw [hM1_c, cSL hx0]; norm_num)).symm
              have hxBv0 : S.B v0 x = 1 := by
                obtain ⟨y, hyM1, hyB⟩ := (hmax.1 M1 hM1_in).2; rw [hM1_eq] at hyM1; simp only [sL, mIn, mS] at hyM1; rcases hyM1 with rfl | rfl
                . rw [Bzr] at hyB; exact absurd hyB z01
                . exact hyB
              have hxBp1 : S.B p1 x = 0 := by
                dsimp only [p1'] at hxB'; rw [B_add_left', hxBv0] at hxB'; rcases z2c (S.B p1 x) with h0 | h1
                . exact h0
                . rw [h1] at hxB'; exact absurd hxB' (by decide)
              exact ⟨hmax, x, mF.mpr ⟨by simp [aS, hx0, hxQ], hxBv0, hxBp1⟩, hM1_eq ▸ hM1_in⟩
          | succ t' iht =>
            intro ht; obtain ⟨F_prev, hFp_sh, hFp_mem⟩ := iht (by omega)
            exact shD0 hT hr hr2 hv0Q hp1S hp1B (by omega : 1 ≤ t' + 1) (by omega : t' + 1 ≤ r - 1)
              (fun W k' minus' r' hr' hTW hrW =>
                let ⟨G, hGsh, hGmem, _⟩ := (ih r' hr').2 W k' minus' hTW hrW
                ⟨G, hGsh, hGmem⟩)
              hFp_sh hFp_mem
        obtain ⟨F_mid, hFmid_sh, hFmid_mem⟩ := hD0_loop (r - 1) le_rfl; have hFmid_clean : ∀ σ, σ ∈ F_mid ↔ S.MaxDX v0 r σ /\ ∀ M ∈ σ, p1' ∈ M -> 2 ^ r < M.card := by
          intro σ; rw [hFmid_mem]; constructor
          . rintro ⟨hmax, hnot, _⟩; exact ⟨hmax, fun M hM hpM => absurd hpM (hnot M hM)⟩
          . rintro ⟨hmax, hgt⟩; have hnot : ∀ M ∈ σ, p1' ∉ M := fun M hM hpM => by
              have h1 := hgt M hM hpM; obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin (hmax.1 M hM).1); rw [hjc] at h1; have := p2lt.mp h1; omega
            refine ⟨hmax, hnot, fun M hM horth => ?_⟩
            obtain ⟨j, hjr, hjc⟩ := cLin r S k minus hT hr (toLin (hmax.1 M hM).1); have hj_lt : j < r := by
              by_contra hge
              have hjr_eq : j = r := by omega
              have hMc : M.card = 2 ^ r := by rw [hjc, hjr_eq]
              exact hnot M hM (memOR hT hr (toLin (hmax.1 M hM).1) hMc hp1'Q horth)
            rw [hjc, show r - 1 + 1 = r by omega]
            exact p2ltR hj_lt
        have hD1_loop : ∀ t : ℕ, t ≤ r →
            ∃ F : List (FS (FS S.V)), PSh (r - 1) F ∧
              (∀ σ, σ ∈ F ↔ S.MaxDX v0 r σ /\ ∀ M ∈ σ, p1' ∈ M -> 2 ^ (r - t) < M.card) ∧
              (t = r -> HasSp F) := by
          intro t; induction t with
          | zero => intro _; exact ⟨F_mid, hFmid_sh, hFmid_clean, fun h => by omega⟩
          | succ t' iht =>
            intro ht; obtain ⟨F_prev, hFp_sh, hFp_mem, _⟩ := iht (by omega)
            obtain ⟨F_next, hFn_sh, hFn_mem, hFn_span⟩ := shD1 hT hr hr2 hp1'S hp1'B (by omega : 1 ≤ r - t') (by omega : r - t' ≤ r) hFp_sh hFp_mem
            refine ⟨F_next, hFn_sh, fun σ => ?_, fun htr => hFn_span (by omega)⟩
            rw [hFn_mem, show r - t' - 1 = r - (t' + 1) by omega]
        obtain ⟨F_final, hFf_sh, hFf_mem, hFf_span⟩ := hD1_loop r le_rfl; refine ⟨F_final, hFf_sh, fun σ => ?_, hFf_span rfl⟩
        rw [hFf_mem, Nat.sub_self]; constructor
        . exact fun h => h.1
        . intro hmax; refine ⟨hmax, fun M hM _ => ?_⟩
          obtain ⟨x, hxM, hx0⟩ := (hmax.1 M hM).1.2.1; have h2 : 2 ≤ M.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
            cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hmax.1 M hM).1.1; exact hxM)
          omega
    refine ⟨h_dx_r, fun S k minus hT hr => ?_⟩
    classical
    by_cases hr0 : r = 0
    ·
      subst hr0; let F : List (FS (FS S.V)) := (Finset.univ : FS S.V).toList.map (fun v => {{v}})
      have hFNd : F.Nodup := lNMo (fun _ _ _ _ h => Finset.singleton_injective (Finset.singleton_injective h))
          (nTL _)
      have hF_ne : F ≠ [] := by
        intro hnil; have h0 : ({{(0 : S.V)}} : FS (FS S.V)) ∈ F := lMM.mpr ⟨0, mTL.mpr (mUv _), rfl⟩; rw [hnil] at h0; simp at h0
      have hF_sh : PSh 0 F :=
        { nonempty := hF_ne
          nodup := hFNd
          card_eq := fun σ hσ => by obtain ⟨v, _, rfl⟩ := lMM.mp hσ; simp
          shell := fun j hj hjpos => by
            obtain ⟨v, _, hget⟩ := lMM.mp (lGEM hj); have hτ0 : F[0]'(by omega) ∈ F.take j := by
              rw [lMGE]; exact ⟨0, by simp; omega, by simp⟩
            have hres : rSet (F.take j) F[j] = F[j] := by
              apply sAsy (fFS _ _); intro x hx; simp only [mF]; refine ⟨hx, F[0]'(by omega), hτ0, ?_⟩
              rw [← hget] at hx ⊢; rw [mS.mp hx, Finset.erase_singleton]; exact eSb _
            refine ⟨by rw [hres, <- hget]; simp, fun τ hτ => ?_⟩
            obtain ⟨i, hi, hti⟩ := lMGE.mp hτ; have hi_lt : i < j := by simp at hi; omega
            rw [hres, <- hget]; refine ⟨{v}, mSS _, fun hmem => ?_⟩
            have hne : F[i]'(by omega) ≠ F[j] := fun heq => by
              have := (lNI hFNd).mp heq; omega
            obtain ⟨v', _, hget'⟩ := lMM.mp (lGEM (by omega : i < F.length))
            rw [← hti, lGT, <- hget'] at hmem; exact hne (by rw [← hget', <- hget, mS.mp hmem]) }
      refine ⟨F, hF_sh, fun σ => ?_, fun h => by omega⟩
      simp only [F, lMM, mTL, mUv, true_and]; constructor
      . rintro ⟨v, rfl⟩; exact ⟨fun U hU => by rw [mS.mp hU]; exact affSgl S v, fun A hA B hB => by rw [mS.mp hA, mS.mp hB]; exact Or.inl sRfl, by simp⟩
      . rintro ⟨hsub, _, hc⟩; obtain ⟨U, rfl⟩ := fC1.mp hc; obtain ⟨d, hd0, hdc⟩ := cAff hT hr (hsub U (mSS U)); have hd_eq : d = 0 := by omega
        obtain ⟨v, hv⟩ := fC1.mp (by rw [hdc, hd_eq]; norm_num)
        exact ⟨v, by rw [hv]⟩
    ·
      have hr1 : 1 ≤ r := by omega
      have h_dx_le : ∀ (W : QS) (k' : ℕ) (minus' : Bool) (r' : ℕ) (v0' : W.V), 1 ≤ r' -> r' ≤ r -> W.HTyp k' minus' -> (if minus' then k' - 1 else k') = r' -> W.Q v0' = 1 →
          ∃ F : List (FS (FS W.V)), PSh (r' - 1) F ∧
            (∀ σ, σ ∈ F ↔ W.MaxDX v0' r' σ) /\ HasSp F := by
        intro W k' minus' r' v0' hr'1 hr'le hTW hrW hv₀'; rcases lt_or_eq_of_le hr'le with hlt | rfl
        . exact (ih r' hlt).1 W k' minus' v0' hr'1 hTW hrW hv₀'
        . exact h_dx_r W k' minus' v0' hr'1 hTW hrW hv₀'
      obtain ⟨F0, hF0_sh, hF0_mem⟩ := shAF0 hT hr hr1; have hB_loop : ∀ t : ℕ, t ≤ r + 1 →
          ∃ F : List (FS (FS S.V)), PSh r F ∧
            (∀ σ, σ ∈ F ↔ S.MaxA r σ /\ ∀ U ∈ σ, (∀ x ∈ U, S.Q x = 1) -> U.card < 2 ^ t) ∧
            (1 ≤ t -> HasSp F) := by
        intro t; induction t with
        | zero =>
          intro _; refine ⟨F0, hF0_sh, fun σ => ?_, fun h => by omega⟩
          rw [hF0_mem]; constructor
          . rintro ⟨hmax, v, hvQ0, hv_in⟩; refine ⟨hmax, fun U hU hall => ?_⟩
            have hvU : v ∈ U := by
              rcases hmax.2.1 {v} hv_in U hU with h | h
              . exact sSub.mp h
              . obtain ⟨w, hwU⟩ := (hmax.1 U hU).1; exact (mS.mp (h hwU)) ▸ hwU
            have h1 := hall v hvU; rw [hvQ0] at h1; exact absurd h1 z01
          . rintro ⟨hmax, hlt⟩; obtain ⟨U0, hU0_in, hU0_c, _⟩ := afDm hT hr hmax 0 (Nat.zero_le r); obtain ⟨v, hv⟩ := fC1.mp (by simpa using hU0_c)
            have hvQ0 : S.Q v = 0 := by
              by_contra hne
              have hvQ1 : S.Q v = 1 := (z2n0 _).mp hne; have h1 := hlt U0 hU0_in (fun x hx => by rw [hv] at hx; rw [mS.mp hx]; exact hvQ1)
              rw [hU0_c] at h1; omega
            exact ⟨hmax, v, hvQ0, hv ▸ hU0_in⟩
        | succ t' iht =>
          intro ht; obtain ⟨F_prev, hFp_sh, hFp_mem, hFp_span⟩ := iht (by omega)
          obtain ⟨F_next, hFn_sh, hFn_mem, hFn_span⟩ := shABS hT hr hr1 (by omega : t' ≤ r) h_dx_le hFp_sh hFp_mem hFp_span
          exact ⟨F_next, hFn_sh, hFn_mem, fun _ => hFn_span⟩
      obtain ⟨F_final, hFf_sh, hFf_mem, hFf_span⟩ := hB_loop (r + 1) le_rfl; refine ⟨F_final, hFf_sh, fun σ => ?_, fun _ => hFf_span (by omega)⟩
      rw [hFf_mem]; constructor
      . exact fun h => h.1
      . intro hmax; refine ⟨hmax, fun U hU _ => ?_⟩
        obtain ⟨j, hjr, hjc⟩ := cAff hT hr (hmax.1 U hU); rw [hjc]; exact p2ltR (by omega)
end QS
section StandardSpace
lemma z2as (a : ZMod 2) : a + a = 0 := by revert a; decide
lemma quad_coord_B (c : Bool) (u v : ZMod 2 × ZMod 2) :
    let q : ZMod 2 × ZMod 2 -> ZMod 2 := fun a => a.1 * a.2 + if c then a.1 + a.2 else 0
    q (u + v) + q u + q v = u.1 * v.2 + u.2 * v.1 := by revert c u v; decide
lemma quad_coord_nondeg (u : ZMod 2 × ZMod 2) (hu : u ≠ 0) : ∃ a : ZMod 2 × ZMod 2, u.1 * a.2 + u.2 * a.1 = 1 := by
  revert u hu; decide
noncomputable def stdQSpace (n : ℕ) (minus : Bool) : QS where
  V := V n
  char2 := fun x => by funext i; exact prE (z2as (x i).1) (z2as (x i).2)
  Q := quadratic n minus
  Q_zero := by simp [quadratic]
  B_add_left := fun x y z => by
    have hB : ∀ a b : V n, quadratic n minus (a + b) + quadratic n minus a + quadratic n minus b = ∑ i : Fin n, ((a i).1 * (b i).2 + (a i).2 * (b i).1) := fun a b => by
      simp only [quadratic, <- fSAD]; refine fSCg rfl fun i _ => ?_
      have h := quad_coord_B (decide (minus = true /\ i.val + 1 = n)) (a i) (b i); simpa [Pi.add_apply] using h
    rw [hB (x + y) z, hB x z, hB y z, <- fSAD]; refine fSCg rfl fun i _ => ?_
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
  B_nondeg := fun x hx => by
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hex; obtain ⟨a, ha⟩ := quad_coord_nondeg (x i) hi; let y : V n := Pi.single i a; refine ⟨y, ?_⟩; have hB : quadratic n minus (x + y) + quadratic n minus x + quadratic n minus y = ∑ j : Fin n, ((x j).1 * (y j).2 + (x j).2 * (y j).1) := by
      simp only [quadratic, <- fSAD]; refine fSCg rfl fun j _ => ?_
      have h := quad_coord_B (decide (minus = true /\ j.val + 1 = n)) (x j) (y j); simpa [Pi.add_apply] using h
    rw [hB, Finset.sum_eq_single i]
    . simpa [y, Pi.single_eq_same] using ha
    . intro j _ hji; simp [y, Pi.single_eq_of_ne hji]
    . intro h; exact absurd (mUv i) h
lemma quadratic_succ (n : ℕ) (minus : Bool) (h : minus = false \/ 1 ≤ n) (x : V (n + 1)) : quadratic (n + 1) minus x = (x 0).1 * (x 0).2 + quadratic n minus (fun i => x i.succ) := by
  unfold quadratic; rw [Fin.sum_univ_succ]; congr 1
  . have hne : ¬(minus = true /\ n = 0) := by
      rintro ⟨hm, rfl⟩; rcases h with h | h <;> simp_all
    simp [hne]
  . refine fSCg rfl fun i _ => ?_
    simp [Fin.val_succ]
lemma card_V (n : ℕ) : Fintype.card (V n) = 2 ^ (2 * n) := by
  simp only [V, Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const, cUv, Fintype.card_fin]; rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num, <- pow_mul]
lemma zeroCount_succ (n : ℕ) (minus : Bool) (h : minus = false \/ 1 ≤ n) : 2 * QS.zCnt n minus + 2 ^ (2 * n) = QS.zCnt (n + 1) minus := by
  unfold QS.zCnt; rcases n with _ | m
  . have hm : minus = false := h.resolve_right (by omega)
    simp [hm]
  . cases minus
    . simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true]; have h1 : 2 * 2 ^ (2 * (m + 1) - 1) = 2 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega, pow_succ']; simp
      have h2 : 2 * 2 ^ (m + 1 - 1) = 2 ^ (m + 1) := by
        rw [show m + 1 = (m + 1 - 1) + 1 by omega, pow_succ']; simp
      have h3 : 2 ^ (2 * (m + 1 + 1) - 1) = 2 ^ (2 * (m + 1)) + 2 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega, pow_succ']; ring
      have h4 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h4, h3]; linarith
    . simp only [Nat.succ_ne_zero, ↓reduceIte]; have hle : 2 ^ (m + 1 - 1) ≤ 2 ^ (2 * (m + 1) - 1) := p2leR (by omega)
      have h1 : 2 * 2 ^ (2 * (m + 1) - 1) = 2 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega, pow_succ']; simp
      have h2 : 2 * 2 ^ (m + 1 - 1) = 2 ^ (m + 1) := by
        rw [show m + 1 = (m + 1 - 1) + 1 by omega, pow_succ']; simp
      have h3 : 2 ^ (2 * (m + 1 + 1) - 1) = 2 ^ (2 * (m + 1)) + 2 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega, pow_succ']; ring
      have h4 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h4, h3]; omega
lemma zeros_V1_true : (Finset.univ.filter (fun x : V 1 => quadratic 1 true x = 0)).card = 1 := by decide
lemma hasType_stdQSpace (n : ℕ) (minus : Bool) (h : minus = false \/ 1 ≤ n) : (stdQSpace n minus).HTyp n minus := by
  classical
  refine ⟨card_V n, ?_⟩; change (Finset.univ.filter (fun x : V n => quadratic n minus x = 0)).card = QS.zCnt n minus
  induction n with
  | zero =>
    have hm : minus = false := h.resolve_right (by omega)
    subst hm; have h1 : Finset.univ.filter (fun x : V 0 => quadratic 0 false x = 0) = Finset.univ := by
      ext x; simp [quadratic]
    rw [h1, cUv, card_V 0]; simp [QS.zCnt]
  | succ m ih =>
    by_cases hbase : m = 0 /\ minus = true
    . obtain ⟨rfl, rfl⟩ := hbase; rw [zeros_V1_true]; simp [QS.zCnt]
    . have hm' : minus = false \/ 1 ≤ m := by
        cases minus
        . exact Or.inl rfl
        . right; by_contra h0; exact hbase ⟨by omega, rfl⟩
      have ih_eq := ih hm'; let e : V (m + 1) ≃ (ZMod 2 × ZMod 2) × V m :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
          right_inv := fun p => prE (by simp) (by funext j; simp) }
      have hcard : (Finset.univ.filter (fun x : V (m + 1) => quadratic (m + 1) minus x = 0)).card = (Finset.univ.filter (fun p : (ZMod 2 × ZMod 2) × V m => p.1.1 * p.1.2 + quadratic m minus p.2 = 0)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        . intro x hx; simp only [mF, mUv, true_and] at hx ⊢; rwa [quadratic_succ m minus hm' x] at hx
        . intro x1 _ x2 _ heq; exact e.injective heq
        . intro p hp; simp only [mF, mUv, true_and] at hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩; simp only [mF, mUv, true_and]; rw [quadratic_succ m minus hm' (e.symm p)]; simpa [e] using hp
      rw [hcard]; let Z := (Finset.univ.filter (fun y : V m => quadratic m minus y = 0)).card
      let O := (Finset.univ.filter (fun y : V m => quadratic m minus y = 1)).card
      have hZO : Z + O = 2 ^ (2 * m) := by
        have hdisj : Disjoint (Finset.univ.filter (fun y : V m => quadratic m minus y = 0))
            (Finset.univ.filter (fun y : V m => quadratic m minus y = 1)) := by
          rw [fDF]; intro y _ h0 h1; rw [h0] at h1; exact z01 h1
        rw [← cUD hdisj]; have hun : Finset.univ.filter (fun y : V m => quadratic m minus y = 0) ∪ Finset.univ.filter (fun y : V m => quadratic m minus y = 1) = Finset.univ := by
          ext y; simp only [mU, mF, mUv, true_and, iff_true]; exact QS.z2c (quadratic m minus y)
        rw [hun, cUv, card_V m]
      have hsum : (Finset.univ.filter (fun p : (ZMod 2 × ZMod 2) × V m => p.1.1 * p.1.2 + quadratic m minus p.2 = 0)).card = ∑ a : ZMod 2, ∑ b : ZMod 2, (Finset.univ.filter (fun y : V m => a * b + quadratic m minus y = 0)).card := by
        simp only [fCFl, Fintype.sum_prod_type]
      rw [hsum]; have h00 : (Finset.univ.filter (fun y : V m => (0 : ZMod 2) * 0 + quadratic m minus y = 0)).card = Z := by simp [Z]
      have h01 : (Finset.univ.filter (fun y : V m => (0 : ZMod 2) * 1 + quadratic m minus y = 0)).card = Z := by simp [Z]
      have h10 : (Finset.univ.filter (fun y : V m => (1 : ZMod 2) * 0 + quadratic m minus y = 0)).card = Z := by simp [Z]
      have h11 : (Finset.univ.filter (fun y : V m => (1 : ZMod 2) * 1 + quadratic m minus y = 0)).card = O := by
        congr 1; ext y; simp only [mF, mUv, true_and, one_mul]; rcases QS.z2c (quadratic m minus y) with h0 | h1
        . rw [h0]; decide
        . rw [h1]; decide
      have hZ2 : ∀ f : ZMod 2 -> ℕ, (∑ a : ZMod 2, f a) = f 0 + f 1 := fun f => by
        rw [show (Finset.univ : FS (ZMod 2)) = {0, 1} by decide, fSPr (by decide : (0 : ZMod 2) ≠ 1)]
      simp only [hZ2, h00, h01, h10, h11]; rw [← zeroCount_succ m minus hm', <- ih_eq]; omega
lemma exMA {r k : ℕ} {S : QS} {minus : Bool}
    (hT : S.HTyp k minus) (hr : (if minus then k - 1 else k) = r) (hr1 : 1 ≤ r)
    (C : FS (FS S.V)) (hC_aff : ∀ U ∈ C, S.AffS U) (hC_ch : ChF C) :
    ∃ σ : FS (FS S.V), S.MaxA r σ /\ C ⊆ σ := by
  classical
  by_cases hCne : C.Nonempty
  . obtain ⟨U_min, hUmin_C, hUmin_le⟩ := C.exists_min_image Finset.card hCne; have hUmin_sub : ∀ U ∈ C, U_min ⊆ U := fun U hU => by
      rcases hC_ch U_min hUmin_C U hU with h | h
      . exact h
      . exact (eqSC h (hUmin_le U hU)).symm.subset
    obtain ⟨v0, hv₀⟩ := (hC_aff U_min hUmin_C).1; have hv0_all : ∀ U ∈ C, v0 ∈ U := fun U hU => hUmin_sub U hU hv₀
    let shift : FS S.V -> FS S.V := fun U => U.image (· + v0)
    have hshJ : fInj shift := fImI (fun _ _ h => add_right_cancel h)
    let C' := (C.erase {v0}).image shift; have hC'_sing : ∀ M ∈ C', S.SingS M := fun M hM => by
      obtain ⟨U, hU, rfl⟩ := mI.mp hM; have hUC := mEr hU; have hUne := nEr hU; have hlin := QS.shLin (hC_aff U hUC) (hv0_all U hUC); have hex : ∃ y ∈ U, y ≠ v0 := by
        by_contra hall; push Not at hall
        exact hUne (fEqS.mpr ⟨hv0_all U hUC, hall⟩)
      obtain ⟨y, hyU, hyne⟩ := hex; refine QS.sIffL.mpr ⟨hlin, y + v0, mIM _ hyU, fun h0 => hyne ?_⟩
      have h2 := cAg (· + v0) h0; rwa [QS.acR, zero_add] at h2
    have hC'_ch : ChF C' := fun A hA B hB => by
      obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB; rcases hC_ch A0 (mEr hA₀) B0 (mEr hB₀) with h | h
      . left; exact iSI h
      . right; exact iSI h
    have hex_τ : ∃ τ : FS (FS S.V), S.MaxL r τ /\ C' ⊆ τ := by
      by_cases hC'ne : C'.Nonempty
      . obtain ⟨M_min, hMmin_C', hMmin_le⟩ := C'.exists_min_image Finset.card hC'ne; have hMmin_sub : ∀ M ∈ C', M_min ⊆ M := fun M hM => by
          rcases hC'_ch M_min hMmin_C' M hM with h | h
          . exact h
          . exact (eqSC h (hMmin_le M hM)).symm.subset
        obtain ⟨p, hpM, hp0⟩ := (hC'_sing M_min hMmin_C').2.1; have hpS : p ∈ S.aS := by simp [QS.aS, hp0, (hC'_sing M_min hMmin_C').2.2.2 p hpM]
        obtain ⟨τ, hτ_max, _, hsub⟩ := QS.exML r S k minus hT hr hr1 p hpS C'
          (fun M hM => ⟨hC'_sing M hM, hMmin_sub M hM hpM⟩) hC'_ch
        exact ⟨τ, hτ_max, hsub⟩
      . rw [fNNE] at hC'ne; have hc2 := QS.cSg2 hT (by omega)
        obtain ⟨p, hpS⟩ := fCP.mp (ltLL (by norm_num) hc2)
        obtain ⟨τ, hτ_max, _, _⟩ := QS.exML r S k minus hT hr hr1 p hpS ∅
          (by simp) (by simp [ChF])
        exact ⟨τ, hτ_max, by rw [hC'ne]; exact eSb _⟩
    obtain ⟨τ, hτ_max, hC'_sub⟩ := hex_τ; have hv0_not : ({v0} : FS S.V) ∉ τ.image shift := fun hmem => by
      obtain ⟨M, hM, heq⟩ := mI.mp hmem; obtain ⟨x, hxM, hx0⟩ := (hτ_max.1 M hM).2.1; have h2 : 2 ≤ M.card := (by simp [hx0.symm] : ({0, x} : FS S.V).card = 2) ▸
        cLC (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (hτ_max.1 M hM).1; exact hxM)
      have hc := cAg Finset.card heq; dsimp only [shift] at hc; rw [QS.cTr, cSg] at hc; omega
    refine ⟨insert {v0} (τ.image shift), ⟨fun U hU => ?_, fun A hA B hB => ?_, ?_⟩, fun U hU => ?_⟩
    . rcases mIn.mp hU with rfl | hU'
      . exact QS.affSgl S v0
      . obtain ⟨M, hM, rfl⟩ := mI.mp hU'; exact QS.affTr (QS.toLin (hτ_max.1 M hM)) v0
    . rcases mIn.mp hA with rfl | hA' <;> rcases mIn.mp hB with rfl | hB'
      . left; exact sRfl
      . left; obtain ⟨M, hM, rfl⟩ := mI.mp hB'; exact sSub.mpr (mI.mpr ⟨0, (hτ_max.1 M hM).1, zero_add v0⟩)
      . right; obtain ⟨M, hM, rfl⟩ := mI.mp hA'; exact sSub.mpr (mI.mpr ⟨0, (hτ_max.1 M hM).1, zero_add v0⟩)
      . obtain ⟨A0, hA₀, rfl⟩ := mI.mp hA'; obtain ⟨B0, hB₀, rfl⟩ := mI.mp hB'; rcases hτ_max.2.1 A0 hA₀ B0 hB₀ with h | h
        . left; exact iSI h
        . right; exact iSI h
    . rw [cIn hv0_not, cII _ hshJ, hτ_max.2.2]
    . by_cases hUv0 : U = {v0}
      . rw [hUv0]; exact mInS _ _
      . refine mInO (mI.mpr ⟨shift U, hC'_sub ?_, QS.trEq U v0⟩); exact mIM shift (mE.mpr ⟨hUv0, hU⟩)
  . rw [fNNE] at hCne; obtain ⟨F, hF_sh, hF_mem, _⟩ := (QS.shDA r).2 S k minus hT hr; obtain ⟨σ, hσ⟩ := lEMn F hF_sh.nonempty; exact ⟨σ, (hF_mem σ).mp hσ, by rw [hCne]; exact eSb _⟩
theorem orWdg (n : ℕ) (hn : 2 ≤ n) (minus : Bool) : ∃ m : ℕ, 0 < m ∧
      Nonempty (ContinuousMap.HomotopyEquiv (OrderRealization n minus) (Wedge m (wittIndex n minus))) := by
  classical
  let S := stdQSpace n minus; let r := wittIndex n minus; have hr : (if minus then n - 1 else n) = r := rfl; have hr1 : 1 ≤ r := by cases minus <;> simp [r, wittIndex] <;> omega
  have hT : S.HTyp n minus := hasType_stdQSpace n minus (Or.inr (by omega))
  obtain ⟨F, hF_sh, hF_mem, hF_span⟩ := (QS.shDA r).2 S n minus hT hr; let toPos : FS (V n) -> AffinePoset n minus := fun s =>
    if h : IsSingularAffine n minus s then ⟨s, h⟩ else ⟨{0}, QS.affSgl S 0⟩
  have htoPos_val : ∀ s, S.AffS s -> (toPos s).val = s := fun s hs => by
    have h' : IsSingularAffine n minus s := hs; dsimp only [toPos]; rw [dif_pos h']
  have htoPos_inj : ∀ σ1 ∈ F, ∀ σ2 ∈ F, ∀ x ∈ σ1, ∀ y ∈ σ2, toPos x = toPos y -> x = y := by
    intro σ1 h1 σ2 h2 x hx y hy heq; have h1x := ((hF_mem σ1).mp h1).1 x hx; have h2y := ((hF_mem σ2).mp h2).1 y hy; have hv := cAg Subtype.val heq; rwa [htoPos_val x h1x, htoPos_val y h2y] at hv
  have hmap := mapS hF_sh toPos htoPos_inj; let F_pos : List (FS (AffinePoset n minus)) := F.map (Finset.image toPos); have hiff : ∀ f : AffinePoset n minus -> ℝ, (∀ s t, f s ≠ 0 -> f t ≠ 0 -> s.val ⊆ t.val \/ t.val ⊆ s.val) ↔ (∃ σ ∈ F_pos, ∀ s, f s ≠ 0 -> s ∈ σ) := by
    intro f; constructor
    . intro hch; let supp := Finset.univ.filter (fun s : AffinePoset n minus => f s ≠ 0)
      let C := supp.image Subtype.val; have hC_aff : ∀ U ∈ C, S.AffS U := fun U hU => by
        obtain ⟨s, _, rfl⟩ := mI.mp hU; exact s.2
      have hC_ch : ChF C := fun A hA B hB => by
        obtain ⟨s, hs, rfl⟩ := mI.mp hA; obtain ⟨t, ht, rfl⟩ := mI.mp hB; exact hch s t (mF.mp hs).2 (mF.mp ht).2
      obtain ⟨τ, hτ_max, hC_sub⟩ := exMA hT hr hr1 C hC_aff hC_ch; refine ⟨τ.image toPos, lMMO ((hF_mem τ).mpr hτ_max), fun s hs => ?_⟩
      have hsC : s.val ∈ C := mI.mpr ⟨s, mF.mpr ⟨mUv s, hs⟩, rfl⟩; refine mI.mpr ⟨s.val, hC_sub hsC, ?_⟩; exact stE (htoPos_val s.val s.2)
    . rintro ⟨σ, hσ, hsupp⟩ s t hs ht; obtain ⟨τ, hτ, rfl⟩ := lMM.mp hσ; have hmax := (hF_mem τ).mp hτ; obtain ⟨u, huτ, hus⟩ := mI.mp (hsupp s hs); obtain ⟨v, hvτ, hvt⟩ := mI.mp (hsupp t ht); have hus' : u = s.val := by rw [← cAg Subtype.val hus, htoPos_val u (hmax.1 u huτ)]
      have hvt' : v = t.val := by rw [← cAg Subtype.val hvt, htoPos_val v (hmax.1 v hvτ)]
      rw [← hus', <- hvt']; exact hmax.2.1 u huτ v hvτ
  let hHomeo : OrderRealization n minus ≃ₜ SR F_pos :=
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, (hiff x.1).mp x.2.2.2⟩
      invFun := fun y => ⟨y.1, y.2.1, y.2.2.1, (hiff y.1).mpr y.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := csv.subtype_mk _
      continuous_invFun := csv.subtype_mk _ }
  obtain ⟨m, hm, ⟨hWedge⟩⟩ := heWdg hmap.1 (hmap.2 (hF_span hr1)); exact ⟨m, hm, ⟨hHomeo.toHomotopyEquiv.trans hWedge⟩⟩
end StandardSpace
end OMAMo475014
theorem OMA.solution : type_of% @OMA.S_mo_475014.main := fun n hn minus => OMAMo475014.orWdg n hn minus
