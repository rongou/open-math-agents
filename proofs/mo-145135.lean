import OMAStatements.S_mo_145135
import Mathlib
-- Credit: @pankajarm

open Set
open OMA.S_mo_145135

namespace OMA.P145135

section W
universe u
variable {W : Type u} [LinearOrder W] [WellFoundedLT W]
  (hcnt : ∀ γ : W, (Iio γ).Countable)

open Classical in
noncomputable def enum (γ : W) : ℕ → W :=
  if h : (Iio γ).Nonempty then Classical.choose ((hcnt γ).exists_eq_range h) else fun _ => γ

theorem enum_spec {γ β : W} (h : β < γ) :
    (∀ n, enum hcnt γ n < γ) ∧ ∃ n, enum hcnt γ n = β := by
  have hne : (Iio γ).Nonempty := ⟨β, h⟩
  have hs := Classical.choose_spec ((hcnt γ).exists_eq_range hne)
  have he : enum hcnt γ = Classical.choose ((hcnt γ).exists_eq_range hne) := by
    simp [enum, hne]
  generalize Classical.choose ((hcnt γ).exists_eq_range hne) = E at hs he
  rw [he]
  refine ⟨fun n => ?_, ?_⟩
  · have : E n ∈ Iio γ := by
      rw [hs]; exact ⟨n, rfl⟩
    exact this
  · have : β ∈ Iio γ := h
    rw [hs] at this
    exact this

theorem exists_n {γ β : W} (h : β < γ) : ∃ n, β ≤ enum hcnt γ n := by
  obtain ⟨n, hn⟩ := (enum_spec hcnt h).2
  exact ⟨n, hn.ge⟩

open Classical in
noncomputable def nOf (γ β : W) : ℕ :=
  if h : β < γ then Nat.find (exists_n hcnt h) else 0

theorem nOf_spec {γ β : W} (h : β < γ) : β ≤ enum hcnt γ (nOf hcnt γ β) := by
  have : nOf hcnt γ β = Nat.find (exists_n hcnt h) := by simp [nOf, h]
  rw [this]; exact Nat.find_spec (exists_n hcnt h)

theorem nOf_min {γ β : W} (h : β < γ) (n : ℕ) (hn : β ≤ enum hcnt γ n) : nOf hcnt γ β ≤ n := by
  have : nOf hcnt γ β = Nat.find (exists_n hcnt h) := by simp [nOf, h]
  rw [this]; exact Nat.find_min' _ hn

noncomputable def F : W → W → ℕ :=
  (wellFounded_lt (α := W)).fix (fun γ rec β =>
    if h : β < γ then
      max (rec (enum hcnt γ (nOf hcnt γ β)) ((enum_spec hcnt h).1 _) β) (nOf hcnt γ β)
    else 0)

theorem F_eq (γ β : W) : F hcnt γ β =
    if β < γ then max (F hcnt (enum hcnt γ (nOf hcnt γ β)) β) (nOf hcnt γ β) else 0 := by
  rw [F, WellFounded.fix_eq]
  split_ifs <;> rfl

theorem F_lt {γ β : W} (h : β < γ) :
    F hcnt γ β = max (F hcnt (enum hcnt γ (nOf hcnt γ β)) β) (nOf hcnt γ β) := by
  rw [F_eq]; simp [h]

def FTO (γ : W) : Prop := ∀ v : ℕ, {β | β ≤ γ ∧ F hcnt γ β = v}.Finite

def COH (γ δ : W) : Prop := {β | β ≤ γ ∧ β ≤ δ ∧ F hcnt γ β ≠ F hcnt δ β}.Finite

theorem coh_symm {γ δ : W} (h : COH hcnt γ δ) : COH hcnt δ γ := by
  apply h.subset
  rintro β ⟨h1, h2, h3⟩
  exact ⟨h2, h1, Ne.symm h3⟩

theorem fto_le (γ : W) (hf : FTO hcnt γ) (v : ℕ) :
    {β | β ≤ γ ∧ F hcnt γ β ≤ v}.Finite := by
  have : {β | β ≤ γ ∧ F hcnt γ β ≤ v} ⊆ ⋃ w ∈ Finset.range (v + 1), {β | β ≤ γ ∧ F hcnt γ β = w} := by
    rintro β ⟨h1, h2⟩
    simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
    exact ⟨F hcnt γ β, by omega, h1, rfl⟩
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) (fun w _ => hf w)) this

theorem invariant : ∀ γ : W, FTO hcnt γ ∧ ∀ δ < γ, COH hcnt γ δ := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
  have coh2 : ∀ δ1 < γ, ∀ δ2 < γ, COH hcnt δ1 δ2 := by
    intro δ1 h1 δ2 h2
    rcases lt_trichotomy δ1 δ2 with h | h | h
    · exact coh_symm hcnt ((ih δ2 h2).2 δ1 h)
    · subst h
      apply Set.finite_empty.subset
      rintro β ⟨_, _, h3⟩; exact h3 rfl
    · exact (ih δ1 h1).2 δ2 h
  refine ⟨?_, ?_⟩
  · intro v
    have hsub : {β | β ≤ γ ∧ F hcnt γ β = v} ⊆ {γ} ∪ ⋃ n ∈ Finset.range (v + 1),
        {β | β ≤ enum hcnt γ n ∧ F hcnt (enum hcnt γ n) β ≤ v} := by
      rintro β ⟨h1, h2⟩
      rcases h1.lt_or_eq with h | h
      · right
        rw [F_lt hcnt h] at h2
        simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
        refine ⟨nOf hcnt γ β, by omega, nOf_spec hcnt h, by omega⟩
      · left; exact h
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton γ) ?_) hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) (fun n _ => ?_)
    by_cases hne : (Iio γ).Nonempty
    · obtain ⟨β0, hβ0⟩ := hne
      have hlt := (enum_spec hcnt hβ0).1 n
      exact fto_le hcnt _ (ih _ hlt).1 v
    · apply Set.Finite.subset (Set.finite_singleton γ)
      intro β hβ
      have : enum hcnt γ = fun _ => γ := by simp [enum, hne]
      have h1 := hβ.1
      rw [this] at h1
      by_contra hc
      exact hne ⟨β, lt_of_le_of_ne h1 hc⟩
  · intro δ hδ
    obtain ⟨N, hN⟩ := exists_n hcnt hδ
    have hsub : {β | β ≤ γ ∧ β ≤ δ ∧ F hcnt γ β ≠ F hcnt δ β} ⊆ ⋃ n ∈ Finset.range (N + 1),
        ({β | β ≤ enum hcnt γ n ∧ β ≤ δ ∧ F hcnt (enum hcnt γ n) β ≠ F hcnt δ β} ∪
          {β | β ≤ enum hcnt γ n ∧ F hcnt (enum hcnt γ n) β ≤ n}) := by
      rintro β ⟨_, h2, h3⟩
      have hβ : β < γ := lt_of_le_of_lt h2 hδ
      have hn := nOf_min hcnt hβ N (le_trans h2 hN)
      rw [F_lt hcnt hβ] at h3
      simp only [mem_iUnion, Finset.mem_range, mem_union, mem_setOf_eq]
      refine ⟨nOf hcnt γ β, by omega, ?_⟩
      by_cases hc : F hcnt (enum hcnt γ (nOf hcnt γ β)) β ≤ nOf hcnt γ β
      · exact Or.inr ⟨nOf_spec hcnt hβ, hc⟩
      · left
        refine ⟨nOf_spec hcnt hβ, h2, ?_⟩
        intro he; apply h3; rw [← he]; omega
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) (fun n _ => ?_)) hsub
    have hlt := (enum_spec hcnt hδ).1 n
    exact Set.Finite.union (coh2 _ hlt δ hδ) (fto_le hcnt _ (ih _ hlt).1 n)

theorem fto (γ : W) : FTO hcnt γ := (invariant hcnt γ).1

theorem coh (γ δ : W) : COH hcnt γ δ := by
  rcases lt_trichotomy γ δ with h | h | h
  · exact coh_symm hcnt ((invariant hcnt δ).2 γ h)
  · subst h
    apply Set.finite_empty.subset
    rintro β ⟨_, _, h3⟩; exact h3 rfl
  · exact (invariant hcnt γ).2 δ h


variable [Uncountable W]

include hcnt in
theorem bounded (S : Set W) (hS : S.Countable) : ∃ γ, ∀ β ∈ S, β < γ := by
  have hc : (⋃ β ∈ S, Iic β).Countable := by
    refine hS.biUnion (fun β _ => ?_)
    rw [← Iio_union_right]
    exact (hcnt β).union (Set.countable_singleton β)
  have : (⋃ β ∈ S, Iic β) ≠ univ := by
    intro h
    rw [h] at hc
    exact not_countable (α := W) (Set.countable_univ_iff.1 hc)
  obtain ⟨γ, hγ⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  refine ⟨γ, fun β hβ => ?_⟩
  by_contra hc'
  push Not at hc'
  exact hγ (mem_biUnion hβ hc')

include hcnt in
theorem inf_bdd (S : Set W) (hS : S.Infinite) : ∃ γ, (S ∩ Iio γ).Infinite := by
  let f := hS.natEmbedding
  let R := range (fun n => (f n : W))
  have hR : R.Countable := Set.countable_range _
  obtain ⟨γ, hγ⟩ := bounded hcnt R hR
  refine ⟨γ, ?_⟩
  have hRi : R.Infinite := by
    apply Set.infinite_range_of_injective
    intro a b hab
    exact f.injective (Subtype.ext hab)
  apply hRi.mono
  rintro _ ⟨n, rfl⟩
  exact ⟨(f n).2, hγ _ ⟨n, rfl⟩⟩

def C (a : Lex (W × ℕ)) : Set (Lex (W × ℕ)) :=
  {p | p < a ∧ F hcnt (ofLex a).1 (ofLex p).1 = (ofLex p).2}

theorem lt_fst {p a : Lex (W × ℕ)} (h : p < a) : (ofLex p).1 ≤ (ofLex a).1 := by
  rcases Prod.Lex.lt_iff.1 h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem core (γ δ : W) : {p : Lex (W × ℕ) | (ofLex p).1 ≤ γ ∧ (ofLex p).1 ≤ δ ∧
    ¬(F hcnt γ (ofLex p).1 = (ofLex p).2 ↔ F hcnt δ (ofLex p).1 = (ofLex p).2)}.Finite := by
  have hS := coh hcnt γ δ
  apply ((hS.image (fun β => toLex (β, F hcnt γ β))).union
    (hS.image (fun β => toLex (β, F hcnt δ β)))).subset
  intro p hp
  have hpe : p = toLex ((ofLex p).1, (ofLex p).2) := rfl
  generalize (ofLex p).1 = β at hp hpe
  generalize (ofLex p).2 = n at hp hpe
  subst hpe
  simp only [mem_setOf_eq, ofLex_toLex] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hne : F hcnt γ β ≠ F hcnt δ β := by
    intro he; apply h3; rw [he]
  by_cases hn : F hcnt γ β = n
  · left; exact ⟨β, ⟨h1, h2, hne⟩, by simp [hn]⟩
  · right
    have : F hcnt δ β = n := by tauto
    exact ⟨β, ⟨h1, h2, hne⟩, by simp [this]⟩

theorem CD (a b : Lex (W × ℕ)) :
    {p | p < a ∧ p < b ∧ ¬(p ∈ C hcnt a ↔ p ∈ C hcnt b)}.Finite := by
  apply (core hcnt (ofLex a).1 (ofLex b).1).subset
  rintro p ⟨h1, h2, h3⟩
  refine ⟨lt_fst h1, lt_fst h2, ?_⟩
  intro h; apply h3
  simp only [C, mem_setOf_eq]
  tauto

theorem diff_tri (s t u : Set (Lex (W × ℕ))) : Diff s u ⊆ Diff s t ∪ Diff t u := by
  intro p
  simp only [Diff, mem_union, mem_diff]
  tauto

theorem diff_comm (s t : Set (Lex (W × ℕ))) : Diff s t = Diff t s := by
  simp only [Diff]; exact union_comm _ _

def T : Set (Node (Lex (W × ℕ))) :=
  {m | m.2 ⊆ Iio m.1 ∧ (Diff m.2 (C hcnt m.1)).Finite}

theorem C_sub (a : Lex (W × ℕ)) : C hcnt a ⊆ Iio a := fun _ hp => hp.1

theorem T_binary : OMA.S_mo_145135.BinaryTree (T hcnt) := by
  refine ⟨fun n hn => hn.1, fun a => ⟨C hcnt a, C_sub hcnt a, by simp [Diff]⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, s⟩ ⟨hs1, hs2⟩ ⟨y, t⟩ ⟨hle, ht⟩
    simp only at hs1 hs2 hle ht
    subst ht
    refine ⟨inter_subset_right, ?_⟩
    apply (hs2.union (CD hcnt x y)).subset
    intro p hp
    simp only [Diff, mem_union, mem_diff, mem_inter_iff, mem_Iio, mem_setOf_eq] at hp ⊢
    have hC : p ∈ C hcnt y → p < y := fun h => C_sub hcnt y h
    rcases hp with ⟨⟨hps, hpy⟩, hpc⟩ | ⟨hpc, hpn⟩
    · have hpx : p < x := lt_of_lt_of_le hpy hle
      tauto
    · have hpy := hC hpc
      have hpx : p < x := lt_of_lt_of_le hpy hle
      tauto
  · rintro ⟨x, s⟩ ⟨hs1, hs2⟩ ⟨y, t⟩ ⟨ht1, ht2⟩
    apply ((hs2.union ht2).union (CD hcnt x y)).subset
    intro p hp
    simp only [Diff, mem_union, mem_diff, mem_inter_iff, mem_Iio, mem_setOf_eq] at hp ⊢
    tauto
  · intro a s t ⟨hs1, hs2⟩ ht hst
    refine ⟨ht, ?_⟩
    apply ((diff_comm s t ▸ hst).union hs2).subset
    exact diff_tri t s _

theorem no_branch : ¬ ∃ b : Set (Lex (W × ℕ)), ∀ γ : W,
    (Diff (b ∩ Iio (toLex (γ, 0))) (C hcnt (toLex (γ, 0)))).Finite := by
  rintro ⟨b, hb⟩
  let col : W → Set ℕ := fun β => {n | toLex (β, n) ∈ b}
  have hbad : ∀ γ, {β | β < γ ∧ col β ≠ {F hcnt γ β}}.Finite := by
    intro γ
    apply ((hb γ).image (fun p => (ofLex p).1)).subset
    rintro β ⟨hβ, hne⟩
    obtain ⟨n, hn⟩ : ∃ n, ¬ (n ∈ col β ↔ n ∈ ({F hcnt γ β} : Set ℕ)) := by
      by_contra hc; push Not at hc; exact hne (Set.ext hc)
    refine ⟨toLex (β, n), ?_, rfl⟩
    have hlt : toLex (β, n) < toLex (γ, 0) := Prod.Lex.lt_iff.2 (Or.inl (by simpa using hβ))
    simp only [Diff, mem_union, mem_diff, mem_inter_iff, mem_Iio, C, mem_setOf_eq, ofLex_toLex,
      col, mem_singleton_iff] at hn ⊢
    by_cases h1 : toLex (β, n) ∈ b
    · by_cases h2 : F hcnt γ β = n
      · exfalso; apply hn; simp [h1, h2]
      · left; exact ⟨⟨h1, hlt⟩, fun h => h2 h.2⟩
    · by_cases h2 : F hcnt γ β = n
      · right; exact ⟨⟨hlt, h2⟩, fun h => h1 h.1⟩
      · exfalso; apply hn; simp only [h1, false_iff]; exact fun h => h2 h.symm
  by_cases h : ∃ n, {β | col β = {n}}.Infinite
  · obtain ⟨n, hn⟩ := h
    obtain ⟨γ, hγ⟩ := inf_bdd hcnt _ hn
    apply hγ
    apply ((hbad γ).union (fto hcnt γ n)).subset
    rintro β ⟨hβ1, hβ2⟩
    by_cases hc : col β = {F hcnt γ β}
    · right
      rw [hβ1] at hc
      exact ⟨le_of_lt hβ2, (Set.singleton_eq_singleton_iff.1 hc).symm⟩
    · left; exact ⟨hβ2, hc⟩
  · push Not at h
    have hG : (⋃ n, {β | col β = {n}}).Countable :=
      Set.countable_iUnion (fun n => (h n).countable)
    obtain ⟨γ0, hγ0⟩ := bounded hcnt _ hG
    have hI : (Ioi γ0).Infinite := by
      intro hf
      have : (univ : Set W) ⊆ Iic γ0 ∪ Ioi γ0 := by
        intro z _
        rcases le_or_gt z γ0 with h1 | h1
        · left; exact h1
        · right; exact h1
      have hc : (univ : Set W).Countable := by
        apply Set.Countable.mono this
        refine Set.Countable.union ?_ hf.countable
        rw [← Iio_union_right]
        exact (hcnt γ0).union (Set.countable_singleton γ0)
      exact not_countable (α := W) (Set.countable_univ_iff.1 hc)
    obtain ⟨γ, hγ⟩ := inf_bdd hcnt _ hI
    apply hγ
    apply (hbad γ).subset
    rintro β ⟨hβ1, hβ2⟩
    refine ⟨hβ2, fun hc => ?_⟩
    have := hγ0 β (mem_iUnion.2 ⟨_, hc⟩)
    exact lt_irrefl _ (lt_trans hβ1 this)


include hcnt in
theorem Iio_countable (a : Lex (W × ℕ)) : (Iio a).Countable := by
  have h : ((Iic (ofLex a).1) ×ˢ (univ : Set ℕ)).Countable := by
    refine Set.Countable.prod ?_ (Set.countable_univ)
    rw [← Iio_union_right]
    exact (hcnt _).union (Set.countable_singleton _)
  apply (h.image toLex).mono
  intro p hp
  exact ⟨ofLex p, ⟨lt_fst hp, trivial⟩, rfl⟩

include hcnt in
theorem omega_one : OmegaOneOrder (Lex (W × ℕ)) := by
  refine ⟨?_, Iio_countable hcnt⟩
  refine ⟨fun hc => ?_⟩
  have : Countable W := by
    apply Function.Injective.countable (f := fun γ : W => (toLex (γ, (0 : ℕ)) : Lex (W × ℕ)))
    intro a b h
    simpa using h
  exact not_countable this

def node (γ : W) : Node (Lex (W × ℕ)) :=
  (toLex (γ, 2), C hcnt (toLex (γ, 2)) ∪ {toLex (γ, 0), toLex (γ, 1)})

theorem antichain : ¬ (range (node hcnt)).Countable ∧ range (node hcnt) ⊆ T hcnt ∧
    ∀ m ∈ range (node hcnt), ∀ n ∈ range (node hcnt), m ≠ n → ¬ Extends m n := by
  have hlt : ∀ γ : W, ∀ k : ℕ, k < 2 → toLex (γ, k) < toLex (γ, 2) := by
    intro γ k hk
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by simpa using hk⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have : Countable W := by
      have := hc.to_subtype
      apply Function.Injective.countable (f := fun γ : W => (⟨node hcnt γ, γ, rfl⟩ : range (node hcnt)))
      intro a b h
      have := congrArg (fun z : range (node hcnt) => (ofLex (z.1.1)).1) h
      simpa [node] using this
    exact not_countable this
  · rintro _ ⟨γ, rfl⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases hp with hp | hp
      · exact hp.1
      · rcases hp with rfl | rfl
        · exact hlt γ 0 (by norm_num)
        · exact hlt γ 1 (by norm_num)
    · apply (Set.toFinite ({toLex (γ, 0), toLex (γ, 1)} : Set (Lex (W × ℕ)))).subset
      intro p hp
      simp only [node, Diff, mem_union, mem_diff] at hp
      rcases hp with ⟨h | h, h'⟩ | ⟨h, h'⟩
      · exact absurd h h'
      · exact h
      · exact absurd (Or.inl h) h'
  · rintro _ ⟨γ, rfl⟩ _ ⟨γ', rfl⟩ hne ⟨hle, heq⟩
    simp only [node] at hle heq
    have hγ : γ' ≤ γ := by
      rcases Prod.Lex.le_iff.1 hle with h | ⟨h, _⟩
      · exact (by simpa using h.le)
      · exact (by simpa using h.le)
    have hγ' : γ' ≠ γ := by
      rintro rfl; exact hne rfl
    have h0 : toLex (γ', 0) ∈ C hcnt (toLex (γ', 2)) ∪ {toLex (γ', 0), toLex (γ', 1)} := by simp
    have h1 : toLex (γ', 1) ∈ C hcnt (toLex (γ', 2)) ∪ {toLex (γ', 0), toLex (γ', 1)} := by simp
    rw [heq] at h0 h1
    have hC : ∀ k : ℕ, toLex (γ', k) ∈ C hcnt (toLex (γ, 2)) ∪ {toLex (γ, 0), toLex (γ, 1)} →
        F hcnt γ γ' = k := by
      intro k hk
      rcases hk with hk | hk
      · exact hk.2
      · exfalso
        rcases hk with hk | hk <;> exact hγ' (by simpa using congrArg (fun z => (ofLex z).1) hk)
    have e0 := hC 0 h0.1
    have e1 := hC 1 h1.1
    omega

theorem wf_lex : WellFoundedLT (Lex (W × ℕ)) := inferInstance

theorem branch_bad (b : Set (Lex (W × ℕ))) (hb : ∀ a, (a, b ∩ Iio a) ∈ T hcnt) : False :=
  no_branch hcnt ⟨b, fun γ => (hb (toLex (γ, 0))).2⟩

theorem suslin_false (hcnt' : ∀ γ : W, (Iio γ).Countable) : ¬ SuslinClaim.{u} := by
  intro H
  rcases H (Lex (W × ℕ)) (omega_one hcnt') (T hcnt') (T_binary hcnt') with h | ⟨b, hb⟩
  · obtain ⟨_, hA⟩ := h
    obtain ⟨h1, h2, h3⟩ := antichain hcnt'
    exact h1 (hA _ h2 h3)
  · exact branch_bad hcnt' b hb

theorem branch_false (hcnt' : ∀ γ : W, (Iio γ).Countable) : ¬ BranchClaim.{u} := by
  intro H
  obtain ⟨b, hb⟩ := H (Lex (W × ℕ)) (omega_one hcnt') (T hcnt') (T_binary hcnt')
  exact branch_bad hcnt' b hb


noncomputable def bnd (a : Set (Lex (W × ℕ))) (ha : a.Countable) : W :=
  Classical.choose (bounded hcnt ((fun p => (ofLex p).1) '' a) (ha.image _))

theorem bnd_spec (a : Set (Lex (W × ℕ))) (ha : a.Countable) (p : Lex (W × ℕ)) (hp : p ∈ a) :
    (ofLex p).1 < bnd hcnt a ha :=
  Classical.choose_spec (bounded hcnt ((fun p => (ofLex p).1) '' a) (ha.image _)) _ ⟨p, hp, rfl⟩

theorem handbook_false (hcnt' : ∀ γ : W, (Iio γ).Countable) : ¬ HandbookClaim.{u} := by
  intro H
  let J : Set (Set (Lex (W × ℕ))) := {a | a.Countable}
  have hPI : PIdeal J := by
    refine ⟨fun a ha => ha, fun a ha => ha.countable, fun a b hab hb => Set.Countable.mono hab hb,
      fun a ha b hb => Set.Countable.union ha hb, fun s hs => ⟨⋃ n, s n, Set.countable_iUnion hs,
        fun n => ?_⟩⟩
    rw [diff_eq_empty.2 (subset_iUnion s n)]; exact Set.finite_empty
  let f : ∀ a : J, {x // x ∈ (a : Set (Lex (W × ℕ)))} → ℕ := fun a x =>
    if F hcnt' (bnd hcnt' a.1 a.2) (ofLex x.1).1 = (ofLex x.1).2 then 1 else 0
  have hcoh : Coherent f := by
    intro a b
    apply (core hcnt' (bnd hcnt' a.1 a.2) (bnd hcnt' b.1 b.2)).subset
    rintro x ⟨ha, hb, hne⟩
    refine ⟨le_of_lt (bnd_spec hcnt' _ _ x ha), le_of_lt (bnd_spec hcnt' _ _ x hb), fun hiff => hne ?_⟩
    by_cases h1 : F hcnt' (bnd hcnt' a.1 a.2) (ofLex x).1 = (ofLex x).2
    · have h2 := hiff.1 h1
      simp only [f, h1, h2, if_true]
    · have h2 : ¬ F hcnt' (bnd hcnt' b.1 b.2) (ofLex x).1 = (ofLex x).2 := fun h => h1 (hiff.2 h)
      simp only [f, h1, h2, if_false]
  have hf01 : ∀ a x, f a x = 0 ∨ f a x = 1 := by
    intro a x
    simp only [f]; split_ifs <;> simp
  rcases H _ J hPI f hcoh with ⟨D, hD, hfin⟩ | ⟨g, hg⟩
  · have hDi : D.Infinite := fun h => hD h.countable
    let e := hDi.natEmbedding
    let a := range (fun n => (e n : Lex (W × ℕ)))
    have ha : a.Countable := Set.countable_range _
    have hai : a.Infinite := by
      apply Set.infinite_range_of_injective
      intro m n h; exact e.injective (Subtype.ext h)
    apply hai
    apply ((hfin ⟨a, ha⟩ 0).union (hfin ⟨a, ha⟩ 1)).subset
    intro x hx
    have hxD : x ∈ D := by obtain ⟨n, rfl⟩ := hx; exact (e n).2
    rcases hf01 ⟨a, ha⟩ ⟨x, hx⟩ with h | h
    · left; exact ⟨hxD, hx, h⟩
    · right; exact ⟨hxD, hx, h⟩
  · apply no_branch hcnt'
    refine ⟨{x | g x = 1}, fun γ => ?_⟩
    let a0 : Lex (W × ℕ) := toLex (γ, 0)
    have ha : (Iio a0).Countable := Iio_countable hcnt' a0
    let a' : J := ⟨Iio a0, ha⟩
    apply ((hg a').union (core hcnt' (bnd hcnt' (Iio a0) ha) γ)).subset
    intro x hx
    have hxa : x < a0 := by
      rcases hx with ⟨⟨_, h⟩, _⟩ | ⟨h, _⟩
      · exact h
      · exact h.1
    by_cases hgx : g x = f a' ⟨x, hxa⟩
    · right
      refine ⟨le_of_lt (bnd_spec hcnt' _ ha x hxa), lt_fst hxa, fun hiff => ?_⟩
      have hb : x ∈ {x | g x = 1} ↔ F hcnt' (bnd hcnt' (Iio a0) ha) (ofLex x).1 = (ofLex x).2 := by
        simp only [mem_setOf_eq, hgx, f, a']
        split_ifs with h <;> simp [h]
      have hc : x ∈ C hcnt' a0 ↔ F hcnt' γ (ofLex x).1 = (ofLex x).2 := by
        simp only [C, mem_setOf_eq, a0, ofLex_toLex]
        exact ⟨fun h => h.2, fun h => ⟨hxa, h⟩⟩
      rcases hx with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hc.2 (hiff.1 (hb.1 h1)))
      · exact h2 ⟨hb.2 (hiff.2 (hc.1 h1)), hxa⟩
    · left; exact ⟨hxa, hgx⟩

end W

abbrev W1 : Type u := (Cardinal.aleph.{u} 1).ord.ToType

theorem W1_mk : Cardinal.mk W1.{u} = Cardinal.aleph.{u} 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

theorem W1_unc : Uncountable W1.{u} := by
  apply Cardinal.aleph0_lt_mk_iff.1
  rw [W1_mk]
  exact Cardinal.aleph0_lt_aleph_one

theorem W1_cnt : ∀ γ : W1.{u}, (Iio γ).Countable := by
  intro γ
  have h := Cardinal.mk_Iio_lt (α := W1.{u}) γ (by rw [W1_mk, Ordinal.type_toType])
  rw [W1_mk] at h
  exact (Cardinal.countable_iff_lt_aleph_one _).2 h

theorem final : (PID.{u} → ¬ HandbookClaim.{u}) ∧
    (PID.{u} → ¬ BranchClaim.{u}) ∧ ¬ SuslinClaim.{u} := by
  haveI := W1_unc.{u}
  exact ⟨fun _ => handbook_false W1_cnt, fun _ => branch_false W1_cnt,
    suslin_false W1_cnt⟩

end OMA.P145135

theorem OMA.solution : type_of% @OMA.S_mo_145135.main := OMA.P145135.final
