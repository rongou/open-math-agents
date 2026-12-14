import OMAStatements.S_mo_336535
import Mathlib


open Finset

namespace W284

variable {σ α β : Type} [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def NN (a : σ → α) (b : σ → β) (S : Finset σ) (i : α) (j : β) : ℕ :=
  Finset.card (S.filter (fun s => a s = i ∧ b s = j))

lemma sumA (a : σ → α) (b : σ → β) (S : Finset σ) (i : α) :
    ∑ j, NN a b S i j = Finset.card (S.filter (fun s => a s = i)) := by
  rw [card_eq_sum_card_fiberwise (f := b) (t := univ) (fun x _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun j _ => ?_
  unfold NN; rw [filter_filter]

lemma sumB (a : σ → α) (b : σ → β) (S : Finset σ) (j : β) :
    ∑ i, NN a b S i j = Finset.card (S.filter (fun s => b s = j)) := by
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (fun x _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  unfold NN; rw [filter_filter]; congr 1; ext s; simp [and_comm]

def WW (a : σ → α) (b : σ → β) (S : Finset σ) (d : ℕ) : α ⊕ β → β ⊕ α → ℕ
  | Sum.inl i, Sum.inl j => NN a b S i j
  | Sum.inl i, Sum.inr i' => if i = i' then d - Finset.card (S.filter (fun s => a s = i)) else 0
  | Sum.inr j', Sum.inl j => if j' = j then d - Finset.card (S.filter (fun s => b s = j)) else 0
  | Sum.inr j', Sum.inr i' => NN a b S i' j'

lemma rowsum (a : σ → α) (b : σ → β) (S : Finset σ) (d : ℕ)
    (hA : ∀ i, Finset.card (S.filter (fun s => a s = i)) ≤ d) (hB : ∀ j, Finset.card (S.filter (fun s => b s = j)) ≤ d)
    (v : α ⊕ β) : ∑ w, WW a b S d v w = d := by
  rcases v with i | j
  · rw [Fintype.sum_sum_type]; simp only [WW]
    rw [sumA, Finset.sum_ite_eq]; simp only [mem_univ, if_true]; have := hA i; omega
  · rw [Fintype.sum_sum_type]; simp only [WW]
    rw [sumB, Finset.sum_ite_eq]; simp only [mem_univ, if_true]; have := hB j; omega

lemma colsum (a : σ → α) (b : σ → β) (S : Finset σ) (d : ℕ)
    (hA : ∀ i, Finset.card (S.filter (fun s => a s = i)) ≤ d) (hB : ∀ j, Finset.card (S.filter (fun s => b s = j)) ≤ d)
    (w : β ⊕ α) : ∑ v, WW a b S d v w = d := by
  rcases w with j | i
  · rw [Fintype.sum_sum_type]; simp only [WW]
    rw [sumB, Finset.sum_ite_eq']; simp only [mem_univ, if_true]; have := hB j; omega
  · rw [Fintype.sum_sum_type]; simp only [WW]
    rw [sumA, Finset.sum_ite_eq']; simp only [mem_univ, if_true]; have := hA i; omega

lemma hall_perm (a : σ → α) (b : σ → β) (S : Finset σ) (d : ℕ) (hd : 0 < d)
    (hA : ∀ i, Finset.card (S.filter (fun s => a s = i)) ≤ d) (hB : ∀ j, Finset.card (S.filter (fun s => b s = j)) ≤ d) :
    ∃ f : α ⊕ β → β ⊕ α, Function.Injective f ∧ ∀ v, 0 < WW a b S d v (f v) := by
  have := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun v => univ.filter (fun w => 0 < WW a b S d v w))).1 ?_
  · obtain ⟨f, hf, h⟩ := this
    exact ⟨f, hf, fun v => (mem_filter.1 (h v)).2⟩
  intro X
  set Y := X.biUnion (fun v => univ.filter (fun w => 0 < WW a b S d v w))
  have h1 : d * X.card = ∑ v ∈ X, ∑ w ∈ Y, WW a b S d v w := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_subset (subset_univ Y), rowsum a b S d hA hB v]
    intro w _ hw
    by_contra hne
    exact hw (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩⟩)
  have h2 : ∑ v ∈ X, ∑ w ∈ Y, WW a b S d v w ≤ d * Y.card := by
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w _ => ?_
    exact (sum_le_sum_of_subset (subset_univ _)).trans (colsum a b S d hA hB w).le
  exact Nat.le_of_mul_le_mul_left (h1 ▸ h2) hd


lemma step (a : σ → α) (b : σ → β) (S : Finset σ) (d : ℕ) (hd : 0 < d)
    (hA : ∀ i, Finset.card (S.filter (fun s => a s = i)) ≤ d) (hB : ∀ j, Finset.card (S.filter (fun s => b s = j)) ≤ d) :
    ∃ M ⊆ S, Set.InjOn a M ∧ Set.InjOn b M ∧
      (∀ i, Finset.card (S.filter (fun s => a s = i)) = d → ∃ s ∈ M, a s = i) ∧
      (∀ j, Finset.card (S.filter (fun s => b s = j)) = d → ∃ s ∈ M, b s = j) := by
  obtain ⟨f, hf, hW⟩ := hall_perm a b S d hd hA hB
  have hex : ∀ i j, f (Sum.inl i) = Sum.inl j → ∃ s ∈ S, a s = i ∧ b s = j := by
    intro i j h
    have := hW (Sum.inl i); rw [h] at this; simp only [WW, NN] at this
    obtain ⟨s, hs⟩ := card_pos.1 this
    simp only [mem_filter] at hs
    exact ⟨s, hs.1, hs.2.1, hs.2.2⟩
  choose g hgS hga hgb using hex
  let M : Finset σ := ((univ : Finset (α × β)).filter (fun p => f (Sum.inl p.1) = Sum.inl p.2)).attach.image
    (fun p => g p.1.1 p.1.2 (by have hp := p.2; simp only [mem_filter] at hp; exact hp.2))
  have hM : ∀ s ∈ M, ∃ i j h, s = g i j h := by
    intro s hs
    obtain ⟨p, _, rfl⟩ := mem_image.1 hs
    exact ⟨_, _, _, rfl⟩
  have hM' : ∀ i j h, g i j h ∈ M := by
    intro i j h
    exact mem_image.2 ⟨⟨(i, j), mem_filter.2 ⟨mem_univ _, h⟩⟩, mem_attach _ _, rfl⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [Fintype.card_sum, add_comm]⟩
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, j, h, rfl⟩ := hM s hs
    exact hgS i j h
  · intro s hs s' hs' he
    obtain ⟨i, j, h, rfl⟩ := hM s hs
    obtain ⟨i', j', h', rfl⟩ := hM s' hs'
    rw [hga, hga] at he
    subst he
    have : j = j' := Sum.inl_injective (h.symm.trans h')
    subst this
    rfl
  · intro s hs s' hs' he
    obtain ⟨i, j, h, rfl⟩ := hM s hs
    obtain ⟨i', j', h', rfl⟩ := hM s' hs'
    rw [hgb, hgb] at he
    subst he
    have : i = i' := Sum.inl_injective (hf (h.trans h'.symm))
    subst this
    rfl
  · intro i hi
    have hw := hW (Sum.inl i)
    rcases hfi : f (Sum.inl i) with j | i'
    · exact ⟨g i j hfi, hM' i j hfi, hga i j hfi⟩
    · rw [hfi] at hw
      simp only [WW] at hw
      split_ifs at hw <;> omega
  · intro j hj
    obtain ⟨v, hv⟩ := hbij.2 (Sum.inl j)
    rcases v with i | j'
    · exact ⟨g i j hv, hM' i j hv, hgb i j hv⟩
    · have hw := hW (Sum.inr j')
      rw [hv] at hw
      simp only [WW] at hw
      split_ifs at hw with h1 <;> omega


lemma fib_le {γ : Type} [DecidableEq γ] (k : σ → γ) (S M : Finset σ) (d : ℕ) (x : γ)
    (h1 : Finset.card (S.filter (fun s => k s = x)) ≤ d + 1)
    (h2 : Finset.card (S.filter (fun s => k s = x)) = d + 1 → ∃ s ∈ M, k s = x) (hMS : M ⊆ S) :
    Finset.card ((S \ M).filter (fun s => k s = x)) ≤ d := by
  by_cases h : Finset.card (S.filter (fun s => k s = x)) = d + 1
  · obtain ⟨s, hs, hk⟩ := h2 h
    have : (S \ M).filter (fun s => k s = x) ⊆ (S.filter (fun s => k s = x)).erase s := by
      intro t ht
      simp only [mem_filter, mem_sdiff] at ht
      refine mem_erase.2 ⟨?_, mem_filter.2 ⟨ht.1.1, ht.2⟩⟩
      rintro rfl; exact ht.1.2 hs
    have := card_le_card this
    rw [card_erase_of_mem (mem_filter.2 ⟨hMS hs, hk⟩)] at this
    omega
  · have : (S \ M).filter (fun s => k s = x) ⊆ S.filter (fun s => k s = x) :=
      filter_subset_filter _ sdiff_subset
    have := card_le_card this
    omega

lemma colour (a : σ → α) (b : σ → β) : ∀ (d : ℕ) (S : Finset σ),
    (∀ i, Finset.card (S.filter (fun s => a s = i)) ≤ d) → (∀ j, Finset.card (S.filter (fun s => b s = j)) ≤ d) →
    ∃ c : σ → ℕ, (∀ s ∈ S, c s < d) ∧ Set.InjOn (fun s => (a s, c s)) S ∧
      Set.InjOn (fun s => (b s, c s)) S := by
  intro d
  induction d with
  | zero =>
    intro S hA _
    have hS : S = ∅ := by
      by_contra hne
      obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 hne
      have := hA (a s)
      have h2 : 0 < Finset.card (S.filter (fun t => a t = a s)) := card_pos.2 ⟨s, mem_filter.2 ⟨hs, rfl⟩⟩
      omega
    subst hS
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ d ih =>
    intro S hA hB
    obtain ⟨M, hMS, hMa, hMb, hcA, hcB⟩ := step a b S (d + 1) (Nat.succ_pos d) hA hB
    obtain ⟨c, hc, hca, hcb⟩ := ih (S \ M) (fun i => fib_le a S M d i (hA i) (hcA i) hMS)
      (fun j => fib_le b S M d j (hB j) (hcB j) hMS)
    refine ⟨fun s => if s ∈ M then d else c s, ?_, ?_, ?_⟩
    · intro s hs
      by_cases h : s ∈ M
      · simp [h]
      · have := hc s (mem_sdiff.2 ⟨hs, h⟩); simp [h]; omega
    · intro s hs s' hs' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      by_cases h : s ∈ M <;> by_cases h' : s' ∈ M
      · exact hMa h h' h1
      · have := hc s' (mem_sdiff.2 ⟨hs', h'⟩); simp [h, h'] at h2; omega
      · have := hc s (mem_sdiff.2 ⟨hs, h⟩); simp [h, h'] at h2; omega
      · simp only [h, h', if_false] at h2
        exact hca (mem_sdiff.2 ⟨hs, h⟩) (mem_sdiff.2 ⟨hs', h'⟩) (Prod.ext h1 h2)
    · intro s hs s' hs' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      by_cases h : s ∈ M <;> by_cases h' : s' ∈ M
      · exact hMb h h' h1
      · have := hc s' (mem_sdiff.2 ⟨hs', h'⟩); simp [h, h'] at h2; omega
      · have := hc s (mem_sdiff.2 ⟨hs, h⟩); simp [h, h'] at h2; omega
      · simp only [h, h', if_false] at h2
        exact hcb (mem_sdiff.2 ⟨hs, h⟩) (mem_sdiff.2 ⟨hs', h'⟩) (Prod.ext h1 h2)

end W284

open OMA.S_mo_336535 in
lemma W284.pt_iff {E ι : Type} [DecidableEq E] (F : ι → Finset E) (S : Finset E) :
    IsPartialTransversal F S ↔ ∃ φ : S → ι, Function.Injective φ ∧ ∀ s : S, s.1 ∈ F (φ s) := by
  classical
  constructor
  · rintro ⟨I, f, hf, hmem, himg⟩
    have hex : ∀ s : S, ∃ i : I, f i = s.1 := by
      intro s
      have h0 : s.1 ∈ I.attach.image f := by rw [himg]; exact s.2
      obtain ⟨i, _, hi⟩ := mem_image.1 h0
      exact ⟨i, hi⟩
    choose g hg using hex
    refine ⟨fun s => (g s).1, ?_, ?_⟩
    · intro s t h
      have : g s = g t := Subtype.ext h
      apply Subtype.ext
      rw [← hg s, ← hg t, this]
    · intro s
      rw [← hg s]; exact hmem (g s)
  · rintro ⟨φ, hφ, hmem⟩
    have hex : ∀ i : (univ.image φ : Finset ι), ∃ s : S, φ s = i.1 := by
      intro i
      obtain ⟨s, _, hs⟩ := mem_image.1 i.2
      exact ⟨s, hs⟩
    choose g hg using hex
    refine ⟨univ.image φ, fun i => (g i).1, ?_, ?_, ?_⟩
    · intro i j h
      apply Subtype.ext
      rw [← hg i, ← hg j, Subtype.ext h]
    · intro i
      rw [← hg i]; exact hmem (g i)
    · ext x
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := mem_image.1 hx
        exact (g i).2
      · intro hx
        refine mem_image.2 ⟨⟨φ ⟨x, hx⟩, mem_image.2 ⟨_, mem_univ _, rfl⟩⟩, mem_attach _ _, ?_⟩
        have := hg ⟨φ ⟨x, hx⟩, mem_image.2 ⟨_, mem_univ _, rfl⟩⟩
        have := hφ this
        exact congrArg Subtype.val this

open OMA.S_mo_336535 in
theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
  intro E _ d m n A B S
  unfold IsUnionOfCommonPartialTransversals IsCommonPartialTransversal
  simp only [W284.pt_iff]
  constructor
  · rintro ⟨X, hX, hU⟩
    choose φ hφ hφm using fun k => (hX k).1
    choose ψ hψ hψm using fun k => (hX k).2
    have hex : ∀ s : S, ∃ k, s.1 ∈ X k := by
      intro s
      have h0 : s.1 ∈ univ.biUnion X := by rw [hU]; exact s.2
      obtain ⟨k, _, hk⟩ := mem_biUnion.1 h0
      exact ⟨k, hk⟩
    choose kk hk using hex
    refine ⟨⟨fun s => (φ (kk s) ⟨s.1, hk s⟩, kk s), ?_, fun s => hφm (kk s) ⟨s.1, hk s⟩⟩,
      ⟨fun s => (ψ (kk s) ⟨s.1, hk s⟩, kk s), ?_, fun s => hψm (kk s) ⟨s.1, hk s⟩⟩⟩
    · intro s t h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have key : ∀ k k' (e : k = k') (x y : E) (hx : x ∈ X k) (hy : y ∈ X k'),
          φ k ⟨x, hx⟩ = φ k' ⟨y, hy⟩ → x = y := by
        intro k k' e x y hx hy h
        subst e
        exact congrArg Subtype.val (hφ k h)
      exact Subtype.ext (key _ _ h2 _ _ _ _ h1)
    · intro s t h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have key : ∀ k k' (e : k = k') (x y : E) (hx : x ∈ X k) (hy : y ∈ X k'),
          ψ k ⟨x, hx⟩ = ψ k' ⟨y, hy⟩ → x = y := by
        intro k k' e x y hx hy h
        subst e
        exact congrArg Subtype.val (hψ k h)
      exact Subtype.ext (key _ _ h2 _ _ _ _ h1)
  · rintro ⟨⟨φ, hφ, hφm⟩, ⟨ψ, hψ, hψm⟩⟩
    have hfA : ∀ i, Finset.card ((univ : Finset S).filter (fun s => (φ s).1 = i)) ≤ d := by
      intro i
      have := card_le_card_of_injOn (fun s => (φ s).2) (s := (univ : Finset S).filter (fun s => (φ s).1 = i)) (t := (univ : Finset (Fin d)))
        (fun _ _ => mem_coe.2 (mem_univ _)) (by
          intro s hs t ht h
          replace hs := (mem_filter.1 (mem_coe.1 hs)).2
          replace ht := (mem_filter.1 (mem_coe.1 ht)).2
          exact hφ (Prod.ext (hs.trans ht.symm) h))
      simpa using this
    have hfB : ∀ j, Finset.card ((univ : Finset S).filter (fun s => (ψ s).1 = j)) ≤ d := by
      intro j
      have := card_le_card_of_injOn (fun s => (ψ s).2) (s := (univ : Finset S).filter (fun s => (ψ s).1 = j)) (t := (univ : Finset (Fin d)))
        (fun _ _ => mem_coe.2 (mem_univ _)) (by
          intro s hs t ht h
          replace hs := (mem_filter.1 (mem_coe.1 hs)).2
          replace ht := (mem_filter.1 (mem_coe.1 ht)).2
          exact hψ (Prod.ext (hs.trans ht.symm) h))
      simpa using this
    obtain ⟨c, hc, hca, hcb⟩ := W284.colour (fun s => (φ s).1) (fun s => (ψ s).1) d univ hfA hfB
    let X : Fin d → Finset E := fun k => ((univ : Finset S).filter (fun s => c s = k.1)).image Subtype.val
    have hXmem : ∀ k (x : E), x ∈ X k → ∃ h : x ∈ S, c ⟨x, h⟩ = k.1 := by
      intro k x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      exact ⟨s.2, (mem_filter.1 hs).2⟩
    refine ⟨X, fun k => ⟨⟨fun x => (φ ⟨x.1, (hXmem k x.1 x.2).1⟩).1, ?_, ?_⟩,
      ⟨fun x => (ψ ⟨x.1, (hXmem k x.1 x.2).1⟩).1, ?_, ?_⟩⟩, ?_⟩
    · intro x y h
      have := hca (mem_coe.2 (mem_univ _)) (mem_coe.2 (mem_univ _))
        (Prod.ext h (((hXmem k x.1 x.2).2).trans ((hXmem k y.1 y.2).2).symm))
      have h' := congrArg Subtype.val this
      exact Subtype.ext h'
    · intro x
      exact hφm _
    · intro x y h
      have := hcb (mem_coe.2 (mem_univ _)) (mem_coe.2 (mem_univ _))
        (Prod.ext h (((hXmem k x.1 x.2).2).trans ((hXmem k y.1 y.2).2).symm))
      have h' := congrArg Subtype.val this
      exact Subtype.ext h'
    · intro x
      exact hψm _
    · ext x
      constructor
      · intro hx
        obtain ⟨k, _, hk⟩ := mem_biUnion.1 hx
        exact (hXmem k x hk).1
      · intro hx
        refine mem_biUnion.2 ⟨⟨c ⟨x, hx⟩, hc _ (mem_univ _)⟩, mem_univ _, ?_⟩
        exact mem_image.2 ⟨⟨x, hx⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

