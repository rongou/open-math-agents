import OMAStatements.S_mo_283744
import Mathlib

namespace OMA.Aux283744
open Finset
open Classical

variable {S C : Type*}

noncomputable def nb (E : S → C → Prop) (c : Finset C) (X : Finset S) : Finset C :=
  c.filter (fun j => ∃ T ∈ X, E T j)

def Feas (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ) : Prop :=
  ∃ x : S → C → ℝ, (∀ T j, 0 ≤ x T j) ∧ (∀ T j, x T j ≠ 0 → T ∈ s ∧ j ∈ c ∧ E T j) ∧
    (∀ T ∈ s, ∑ j ∈ c, x T j = a T) ∧ (∀ j ∈ c, ∑ T ∈ s, x T j = b j)

def Good (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ) : Prop :=
  (∀ T ∈ s, 0 ≤ a T) ∧ (∀ j ∈ c, 0 ≤ b j) ∧ ∑ T ∈ s, a T = ∑ j ∈ c, b j ∧
    ∀ X ⊆ s, ∑ T ∈ X, a T ≤ ∑ j ∈ nb E c X, b j

lemma nb_mono_left (E : S → C → Prop) (c : Finset C) {X Y : Finset S} (h : X ⊆ Y) :
    nb E c X ⊆ nb E c Y := by
  intro j hj
  simp only [nb, mem_filter] at hj ⊢
  obtain ⟨hc, T, hT, hE⟩ := hj
  exact ⟨hc, T, h hT, hE⟩

lemma nb_subset (E : S → C → Prop) (c : Finset C) (X : Finset S) : nb E c X ⊆ c :=
  filter_subset _ _

lemma remove_src (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (T0 : S) (hT0 : T0 ∈ s) (ha : a T0 = 0) (hG : Good E s c a b) :
    Good E (s.erase T0) c a b ∧ (Feas E (s.erase T0) c a b → Feas E s c a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨⟨fun T hT => h1 T (mem_of_mem_erase hT), h2, ?_, fun X hX => h4 X (hX.trans (erase_subset _ _))⟩, ?_⟩
  · rw [← h3, ← add_sum_erase s a hT0, ha, zero_add]
  · rintro ⟨x, hx0, hxs, hrow, hcol⟩
    refine ⟨x, hx0, fun T j h => ?_, fun T hT => ?_, fun j hj => ?_⟩
    · obtain ⟨h5, h6, h7⟩ := hxs T j h
      exact ⟨mem_of_mem_erase h5, h6, h7⟩
    · by_cases hTT : T = T0
      · subst hTT
        rw [ha]
        apply sum_eq_zero
        intro j _
        by_contra hne
        exact (notMem_erase T (s)) (hxs T j hne).1
      · exact hrow T (mem_erase.2 ⟨hTT, hT⟩)
    · rw [← add_sum_erase s _ hT0, hcol j hj]
      have : x T0 j = 0 := by
        by_contra hne
        exact (notMem_erase T0 s) (hxs T0 j hne).1
      rw [this, zero_add]

lemma remove_col (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (j0 : C) (hj0 : j0 ∈ c) (hb : b j0 = 0) (hG : Good E s c a b) :
    Good E s (c.erase j0) a b ∧ (Feas E s (c.erase j0) a b → Feas E s c a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  have key : ∀ X : Finset S, ∑ j ∈ nb E (c.erase j0) X, b j = ∑ j ∈ nb E c X, b j := by
    intro X
    have : nb E (c.erase j0) X = (nb E c X).erase j0 := by
      ext j; simp only [nb, mem_filter, mem_erase]; tauto
    rw [this]
    by_cases hm : j0 ∈ nb E c X
    · rw [← add_sum_erase _ _ hm, hb, zero_add]
    · rw [erase_eq_of_notMem hm]
  refine ⟨⟨h1, fun j hj => h2 j (mem_of_mem_erase hj), ?_, fun X hX => (key X).symm ▸ h4 X hX⟩, ?_⟩
  · rw [h3, ← add_sum_erase c b hj0, hb, zero_add]
  · rintro ⟨x, hx0, hxs, hrow, hcol⟩
    refine ⟨x, hx0, fun T j h => ?_, fun T hT => ?_, fun j hj => ?_⟩
    · obtain ⟨h5, h6, h7⟩ := hxs T j h
      exact ⟨h5, mem_of_mem_erase h6, h7⟩
    · rw [← add_sum_erase _ _ hj0, hrow T hT]
      have : x T j0 = 0 := by
        by_contra hne
        exact (notMem_erase j0 c) (hxs T j0 hne).2.1
      rw [this, zero_add]
    · by_cases hjj : j = j0
      · subst hjj
        rw [hb]
        apply sum_eq_zero
        intro T _
        by_contra hne
        exact (notMem_erase j c) (hxs T j hne).2.1
      · exact hcol j (mem_erase.2 ⟨hjj, hj⟩)


lemma nb_nb (E : S → C → Prop) (c : Finset C) {X Y : Finset S} (h : Y ⊆ X) :
    nb E (nb E c X) Y = nb E c Y := by
  ext j
  simp only [nb, mem_filter]
  constructor
  · rintro ⟨⟨hc, _⟩, h2⟩; exact ⟨hc, h2⟩
  · rintro ⟨hc, T, hT, hE⟩; exact ⟨⟨hc, T, h hT, hE⟩, T, hT, hE⟩

lemma nb_union (E : S → C → Prop) (c : Finset C) (X Y : Finset S) :
    nb E c (X ∪ Y) = nb E c X ∪ nb E (c \ nb E c X) Y := by
  ext j
  simp only [nb, mem_filter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hc, T, hT, hE⟩
    by_cases h : ∃ T ∈ X, E T j
    · exact Or.inl ⟨hc, h⟩
    · rcases hT with hT | hT
      · exact absurd ⟨T, hT, hE⟩ h
      · exact Or.inr ⟨⟨hc, fun h' => h h'.2⟩, T, hT, hE⟩
  · rintro (⟨hc, T, hT, hE⟩ | ⟨⟨hc, _⟩, T, hT, hE⟩)
    · exact ⟨hc, T, Or.inl hT, hE⟩
    · exact ⟨hc, T, Or.inr hT, hE⟩

lemma split (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (X : Finset S) (hX : X ⊆ s) (ht : ∑ T ∈ X, a T = ∑ j ∈ nb E c X, b j) (hG : Good E s c a b) :
    Good E X (nb E c X) a b ∧ Good E (s \ X) (c \ nb E c X) a b ∧
    (Feas E X (nb E c X) a b → Feas E (s \ X) (c \ nb E c X) a b → Feas E s c a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨⟨fun T hT => h1 T (hX hT), fun j hj => h2 j (nb_subset E c X hj), ht, fun Y hY => ?_⟩,
    ⟨fun T hT => h1 T (sdiff_subset hT), fun j hj => h2 j (sdiff_subset hj), ?_, fun Y hY => ?_⟩, ?_⟩
  · rw [nb_nb E c hY]; exact h4 Y (hY.trans hX)
  · rw [sum_sdiff_eq_sub hX, sum_sdiff_eq_sub (nb_subset E c X), h3, ht]
  · have hd : Disjoint X Y := by
      rw [disjoint_iff_ne]; rintro u hu v hv rfl; exact (mem_sdiff.1 (hY hv)).2 hu
    have hd2 : Disjoint (nb E c X) (nb E (c \ nb E c X) Y) := by
      rw [disjoint_iff_ne]; rintro u hu v hv rfl
      exact (mem_sdiff.1 (nb_subset _ _ _ hv)).2 hu
    have := h4 (X ∪ Y) (union_subset hX (hY.trans sdiff_subset))
    rw [sum_union hd, nb_union, sum_union hd2, ht] at this
    linarith
  · rintro ⟨x, hx0, hxs, hrow, hcol⟩ ⟨y, hy0, hys, hyrow, hycol⟩
    have hx_out : ∀ T j, (T ∉ X ∨ j ∉ nb E c X) → x T j = 0 := by
      intro T j h; by_contra hne; have := hxs T j hne; tauto
    have hy_out : ∀ T j, (T ∉ s \ X ∨ j ∉ c \ nb E c X) → y T j = 0 := by
      intro T j h; by_contra hne; have := hys T j hne; tauto
    refine ⟨fun T j => x T j + y T j, fun T j => add_nonneg (hx0 T j) (hy0 T j), ?_, ?_, ?_⟩
    · intro T j h
      by_cases hx : x T j = 0
      · have h' : y T j ≠ 0 := by simpa [hx] using h
        obtain ⟨h5, h6, h7⟩ := hys T j h'
        exact ⟨sdiff_subset h5, sdiff_subset h6, h7⟩
      · obtain ⟨h5, h6, h7⟩ := hxs T j hx
        exact ⟨hX h5, nb_subset E c X h6, h7⟩
    · intro T hT
      rw [sum_add_distrib]
      by_cases hTX : T ∈ X
      · rw [← sum_subset (nb_subset E c X) (fun j _ hj => hx_out T j (Or.inr hj)), hrow T hTX,
          sum_eq_zero (fun j _ => hy_out T j (Or.inl (fun h => (mem_sdiff.1 h).2 hTX))), add_zero]
      · have hT' : T ∈ s \ X := mem_sdiff.2 ⟨hT, hTX⟩
        rw [← sum_subset (sdiff_subset (s := c) (t := nb E c X)) (fun j _ hj => hy_out T j (Or.inr hj)),
          hyrow T hT', sum_eq_zero (fun j _ => hx_out T j (Or.inl hTX)), zero_add]
    · intro j hj
      rw [sum_add_distrib]
      by_cases hjX : j ∈ nb E c X
      · rw [← sum_subset hX (fun T _ hT => hx_out T j (Or.inl hT)), hcol j hjX,
          sum_eq_zero (fun T _ => hy_out T j (Or.inr (fun h => (mem_sdiff.1 h).2 hjX))), add_zero]
      · have hj' : j ∈ c \ nb E c X := mem_sdiff.2 ⟨hj, hjX⟩
        rw [← sum_subset (sdiff_subset (s := s) (t := X)) (fun T _ hT => hy_out T j (Or.inl hT)),
          hycol j hj', sum_eq_zero (fun T _ => hx_out T j (Or.inr hjX)), zero_add]


lemma sum_sub_ite {ι : Type*} (X : Finset ι) (f : ι → ℝ) (i0 : ι) (t : ℝ) :
    ∑ i ∈ X, (f i - if i = i0 then t else 0) = ∑ i ∈ X, f i - if i0 ∈ X then t else 0 := by
  rw [sum_sub_distrib, sum_ite_eq']

lemma push (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (T0 : S) (j0 : C) (hT0 : T0 ∈ s) (hj0 : j0 ∈ c) (hE : E T0 j0) (hG : Good E s c a b)
    (t : ℝ) (ht0 : 0 ≤ t) (hta : t ≤ a T0) (htb : t ≤ b j0)
    (hts : ∀ X ⊆ s, T0 ∉ X → j0 ∈ nb E c X → t ≤ ∑ j ∈ nb E c X, b j - ∑ T ∈ X, a T) :
    Good E s c (fun T => a T - if T = T0 then t else 0) (fun j => b j - if j = j0 then t else 0) ∧
    (Feas E s c (fun T => a T - if T = T0 then t else 0) (fun j => b j - if j = j0 then t else 0) →
      ∃ x : S → C → ℝ, (∀ T j, 0 ≤ x T j) ∧ (∀ T j, x T j ≠ 0 → T ∈ s ∧ j ∈ c ∧ E T j) ∧
        (∀ T ∈ s, ∑ j ∈ c, x T j = a T) ∧ (∀ j ∈ c, ∑ T ∈ s, x T j = b j) ∧ t ≤ x T0 j0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨⟨fun T hT => ?_, fun j hj => ?_, ?_, fun X hX => ?_⟩, ?_⟩
  · dsimp only; split_ifs with h
    · subst h; linarith
    · linarith [h1 T hT]
  · dsimp only; split_ifs with h
    · subst h; linarith
    · linarith [h2 j hj]
  · rw [sum_sub_ite, sum_sub_ite, if_pos hT0, if_pos hj0, h3]
  · rw [sum_sub_ite, sum_sub_ite]
    have := h4 X hX
    by_cases hX0 : T0 ∈ X
    · have hj : j0 ∈ nb E c X := by
        simp only [nb, mem_filter]; exact ⟨hj0, T0, hX0, hE⟩
      rw [if_pos hX0, if_pos hj]; linarith
    · rw [if_neg hX0]
      by_cases hj : j0 ∈ nb E c X
      · rw [if_pos hj]; linarith [hts X hX hX0 hj]
      · rw [if_neg hj]; linarith
  · rintro ⟨x, hx0, hxs, hrow, hcol⟩
    refine ⟨fun T j => x T j + if T = T0 then (if j = j0 then t else 0) else 0,
      fun T j => add_nonneg (hx0 T j) (by split_ifs <;> linarith), ?_, ?_, ?_, ?_⟩
    · intro T j h
      by_cases hx : x T j = 0
      · have h' : (if T = T0 then (if j = j0 then t else 0) else 0) ≠ 0 := by simpa [hx] using h
        split_ifs at h' with e1 e2
        · subst e1; subst e2; exact ⟨hT0, hj0, hE⟩
        · exact absurd rfl h'
        · exact absurd rfl h'
      · exact hxs T j hx
    · intro T hT
      rw [sum_add_distrib, hrow T hT]
      by_cases e : T = T0
      · subst e; simp [sum_ite_eq', hj0]
      · simp [e]
    · intro j hj
      rw [sum_add_distrib, hcol j hj]
      by_cases e : j = j0
      · subst e; simp [sum_ite_eq', hT0]
      · simp [e]
    · simp only [if_true]
      linarith [hx0 T0 j0]


def Reducible (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ) : Prop :=
  (∃ T ∈ s, a T = 0) ∨ (∃ j ∈ c, b j = 0) ∨
    ∃ X ⊆ s, X.Nonempty ∧ X ≠ s ∧ ∑ T ∈ X, a T = ∑ j ∈ nb E c X, b j

lemma step (E : S → C → Prop) (N : ℕ)
    (IH : ∀ m < N, ∀ (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ),
      s.card + c.card = m → Good E s c a b → Feas E s c a b)
    (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ) (hN : s.card + c.card = N)
    (hG : Good E s c a b) (hR : Reducible E s c a b) : Feas E s c a b := by
  rcases hR with ⟨T0, hT0, ha⟩ | ⟨j0, hj0, hb⟩ | ⟨X, hX, hXne, hXs, ht⟩
  · obtain ⟨g, f⟩ := remove_src E s c a b T0 hT0 ha hG
    apply f
    refine IH _ ?_ _ _ _ _ rfl g
    have := card_erase_lt_of_mem hT0
    omega
  · obtain ⟨g, f⟩ := remove_col E s c a b j0 hj0 hb hG
    apply f
    refine IH _ ?_ _ _ _ _ rfl g
    have := card_erase_lt_of_mem hj0
    omega
  · obtain ⟨g1, g2, f⟩ := split E s c a b X hX ht hG
    apply f
    · refine IH _ ?_ _ _ _ _ rfl g1
      have h1 : X.card < s.card := card_lt_card (lt_of_le_of_ne hX hXs)
      have h2 := card_le_card (nb_subset E c X)
      omega
    · refine IH _ ?_ _ _ _ _ rfl g2
      have h1 : (s \ X).card < s.card := card_lt_card (sdiff_ssubset hX hXne)
      have h2 := card_le_card (sdiff_subset (s := c) (t := nb E c X))
      omega

theorem gale (E : S → C → Prop) : ∀ (N : ℕ) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ),
    s.card + c.card = N → Good E s c a b → Feas E s c a b := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro s c a b hN hG
  by_cases hs : s = ∅
  · subst hs
    obtain ⟨h1, h2, h3, h4⟩ := hG
    have hb : ∀ j ∈ c, b j = 0 := by
      rw [sum_empty, eq_comm, sum_eq_zero_iff_of_nonneg h2] at h3; exact h3
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun T j h => absurd rfl h, fun T hT => absurd hT (notMem_empty T),
      fun j hj => ?_⟩
    simp [hb j hj]
  by_cases hR : Reducible E s c a b
  · exact step E N IH s c a b hN hG hR
  simp only [Reducible, not_or, not_exists, not_and] at hR
  obtain ⟨hRa, hRb, hRX⟩ := hR
  obtain ⟨h1, h2, h3, h4⟩ := hG
  have hpa : ∀ T ∈ s, 0 < a T := fun T hT => lt_of_le_of_ne (h1 T hT) (Ne.symm (hRa T hT))
  have hpb : ∀ j ∈ c, 0 < b j := fun j hj => lt_of_le_of_ne (h2 j hj) (Ne.symm (hRb j hj))
  obtain ⟨T0, hT0⟩ := nonempty_iff_ne_empty.2 hs
  have hne : (nb E c {T0}).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have := h4 {T0} (singleton_subset_iff.2 hT0)
    rw [hn, sum_singleton, sum_empty] at this
    linarith [hpa T0 hT0]
  obtain ⟨j0, hj0'⟩ := hne
  have hj0 : j0 ∈ c := nb_subset E c _ hj0'
  have hE : E T0 j0 := by
    simp only [nb, mem_filter, mem_singleton] at hj0'
    obtain ⟨_, T, rfl, h⟩ := hj0'; exact h
  set F := s.powerset.filter (fun X => T0 ∉ X ∧ j0 ∈ nb E c X) with hF
  let sl : Finset S → ℝ := fun X => ∑ j ∈ nb E c X, b j - ∑ T ∈ X, a T
  have hFprop : ∀ X ∈ F, X ⊆ s ∧ X.Nonempty ∧ X ≠ s ∧ T0 ∉ X ∧ j0 ∈ nb E c X := by
    intro X hX
    simp only [hF, mem_filter, mem_powerset] at hX
    obtain ⟨hXs, hT, hj⟩ := hX
    refine ⟨hXs, ?_, fun h => hT (h ▸ hT0), hT, hj⟩
    simp only [nb, mem_filter] at hj
    obtain ⟨_, T, hTX, _⟩ := hj
    exact ⟨T, hTX⟩
  have hslpos : ∀ X ∈ F, 0 < sl X := by
    intro X hX
    obtain ⟨hXs, hXne, hXns, _, _⟩ := hFprop X hX
    have := h4 X hXs
    have := hRX X hXs hXne hXns
    simp only [sl]
    exact sub_pos.2 (lt_of_le_of_ne (h4 X hXs) this)
  set vals := insert (a T0) (insert (b j0) (F.image sl)) with hvals
  have hvne : vals.Nonempty := ⟨_, mem_insert_self _ _⟩
  set t := vals.min' hvne with htdef
  have htmem : t ∈ vals := min'_mem _ _
  have htle : ∀ v ∈ vals, t ≤ v := fun v hv => min'_le _ _ hv
  have htpos : 0 < t := by
    rw [htdef, lt_min'_iff]
    intro v hv
    simp only [hvals, mem_insert, mem_image] at hv
    rcases hv with rfl | rfl | ⟨X, hX, rfl⟩
    · exact hpa T0 hT0
    · exact hpb j0 hj0
    · exact hslpos X hX
  have hta : t ≤ a T0 := htle _ (mem_insert_self _ _)
  have htb : t ≤ b j0 := htle _ (mem_insert_of_mem (mem_insert_self _ _))
  have hts : ∀ X ⊆ s, T0 ∉ X → j0 ∈ nb E c X → t ≤ ∑ j ∈ nb E c X, b j - ∑ T ∈ X, a T := by
    intro X hXs hT hj
    have hXF : X ∈ F := by simp only [hF, mem_filter, mem_powerset]; exact ⟨hXs, hT, hj⟩
    exact htle _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem sl hXF)))
  obtain ⟨g, f⟩ := push E s c a b T0 j0 hT0 hj0 hE ⟨h1, h2, h3, h4⟩ t htpos.le hta htb hts
  obtain ⟨x, hx0, hxs, hrow, hcol, _⟩ := f (step E N IH s c _ _ hN g (by
    simp only [hvals, mem_insert, mem_image] at htmem
    rcases htmem with e | e | ⟨X, hX, e⟩
    · left; exact ⟨T0, hT0, by simp [← e]⟩
    · right; left; exact ⟨j0, hj0, by simp [← e]⟩
    · right; right
      obtain ⟨hXs, hXne, hXns, hT, hj⟩ := hFprop X hX
      refine ⟨X, hXs, hXne, hXns, ?_⟩
      rw [sum_sub_ite, sum_sub_ite, if_neg hT, if_pos hj]
      simp only [sl] at e
      linarith))
  exact ⟨x, hx0, hxs, hrow, hcol⟩


lemma edge_pos (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (ha : ∀ T ∈ s, 0 < a T) (hb : ∀ j ∈ c, 0 < b j) (htot : ∑ T ∈ s, a T = ∑ j ∈ c, b j)
    (hH : ∀ X ⊆ s, ∑ T ∈ X, a T ≤ ∑ j ∈ nb E c X, b j)
    (hS : ∀ X ⊆ s, ∀ T0 ∈ s, T0 ∉ X → ∀ j0 ∈ nb E c X, E T0 j0 →
      ∑ T ∈ X, a T < ∑ j ∈ nb E c X, b j)
    (T0 : S) (j0 : C) (hT0 : T0 ∈ s) (hj0 : j0 ∈ c) (hE : E T0 j0) :
    ∃ x : S → C → ℝ, (∀ T j, 0 ≤ x T j) ∧ (∀ T j, x T j ≠ 0 → T ∈ s ∧ j ∈ c ∧ E T j) ∧
      (∀ T ∈ s, ∑ j ∈ c, x T j = a T) ∧ (∀ j ∈ c, ∑ T ∈ s, x T j = b j) ∧ 0 < x T0 j0 := by
  set F := s.powerset.filter (fun X => T0 ∉ X ∧ j0 ∈ nb E c X) with hF
  let sl : Finset S → ℝ := fun X => ∑ j ∈ nb E c X, b j - ∑ T ∈ X, a T
  have hslpos : ∀ X ∈ F, 0 < sl X := by
    intro X hX
    simp only [hF, mem_filter, mem_powerset] at hX
    obtain ⟨hXs, hT, hj⟩ := hX
    simp only [sl]
    exact sub_pos.2 (hS X hXs T0 hT0 hT j0 hj hE)
  set vals := insert (a T0) (insert (b j0) (F.image sl)) with hvals
  have hvne : vals.Nonempty := ⟨_, mem_insert_self _ _⟩
  set t := vals.min' hvne with htdef
  have htle : ∀ v ∈ vals, t ≤ v := fun v hv => min'_le _ _ hv
  have htpos : 0 < t := by
    rw [htdef, lt_min'_iff]
    intro v hv
    simp only [hvals, mem_insert, mem_image] at hv
    rcases hv with rfl | rfl | ⟨X, hX, rfl⟩
    · exact ha T0 hT0
    · exact hb j0 hj0
    · exact hslpos X hX
  have hta : t ≤ a T0 := htle _ (mem_insert_self _ _)
  have htb : t ≤ b j0 := htle _ (mem_insert_of_mem (mem_insert_self _ _))
  have hts : ∀ X ⊆ s, T0 ∉ X → j0 ∈ nb E c X → t ≤ ∑ j ∈ nb E c X, b j - ∑ T ∈ X, a T := by
    intro X hXs hT hj
    have hXF : X ∈ F := by simp only [hF, mem_filter, mem_powerset]; exact ⟨hXs, hT, hj⟩
    exact htle _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem sl hXF)))
  obtain ⟨g, f⟩ := push E s c a b T0 j0 hT0 hj0 hE
    ⟨fun T hT => (ha T hT).le, fun j hj => (hb j hj).le, htot, hH⟩ t htpos.le hta htb hts
  obtain ⟨x, hx0, hxs, hrow, hcol, hx⟩ := f (gale E _ s c _ _ rfl g)
  exact ⟨x, hx0, hxs, hrow, hcol, lt_of_lt_of_le htpos hx⟩

theorem brualdi (E : S → C → Prop) (s : Finset S) (c : Finset C) (a : S → ℝ) (b : C → ℝ)
    (ha : ∀ T ∈ s, 0 < a T) (hb : ∀ j ∈ c, 0 < b j) (htot : ∑ T ∈ s, a T = ∑ j ∈ c, b j)
    (hH : ∀ X ⊆ s, ∑ T ∈ X, a T ≤ ∑ j ∈ nb E c X, b j)
    (hS : ∀ X ⊆ s, ∀ T0 ∈ s, T0 ∉ X → ∀ j0 ∈ nb E c X, E T0 j0 →
      ∑ T ∈ X, a T < ∑ j ∈ nb E c X, b j) :
    ∃ x : S → C → ℝ, (∀ T j, 0 ≤ x T j) ∧ (∀ T ∈ s, ∀ j ∈ c, (0 < x T j ↔ E T j)) ∧
      (∀ T ∈ s, ∑ j ∈ c, x T j = a T) ∧ (∀ j ∈ c, ∑ T ∈ s, x T j = b j) := by
  obtain ⟨x0, hx0, hxs0, hrow0, hcol0⟩ :=
    gale E _ s c a b rfl ⟨fun T hT => (ha T hT).le, fun j hj => (hb j hj).le, htot, hH⟩
  set P := (s ×ˢ c).filter (fun p => E p.1 p.2) with hP
  have hex : ∀ p ∈ P, ∃ x : S → C → ℝ, (∀ T j, 0 ≤ x T j) ∧
      (∀ T j, x T j ≠ 0 → T ∈ s ∧ j ∈ c ∧ E T j) ∧
      (∀ T ∈ s, ∑ j ∈ c, x T j = a T) ∧ (∀ j ∈ c, ∑ T ∈ s, x T j = b j) ∧ 0 < x p.1 p.2 := by
    intro p hp
    simp only [hP, mem_filter, mem_product] at hp
    exact edge_pos E s c a b ha hb htot hH hS p.1 p.2 hp.1.1 hp.1.2 hp.2
  choose! y hy0 hys hyrow hycol hypos using hex
  have hk : (0 : ℝ) < P.card + 1 := by positivity
  refine ⟨fun T j => (x0 T j + ∑ p ∈ P, y p T j) / (P.card + 1), fun T j => ?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hk.le
    exact add_nonneg (hx0 T j) (sum_nonneg (fun p hp => hy0 p hp T j))
  · intro T hT j hj
    constructor
    · intro h
      by_contra hn
      have h0 : x0 T j = 0 := by by_contra h'; exact hn (hxs0 T j h').2.2
      have h1 : ∀ p ∈ P, y p T j = 0 := by
        intro p hp; by_contra h'; exact hn (hys p hp T j h').2.2
      simp [h0, sum_eq_zero h1] at h
    · intro hE
      apply div_pos _ hk
      have hp : (T, j) ∈ P := by simp only [hP, mem_filter, mem_product]; exact ⟨⟨hT, hj⟩, hE⟩
      have := single_le_sum (f := fun p => y p T j) (fun p hp => hy0 p hp T j) hp
      have := hypos _ hp
      simp only at this
      linarith [hx0 T j]
  · intro T hT
    rw [← sum_div, sum_add_distrib, sum_comm, hrow0 T hT]
    rw [sum_congr rfl (fun p hp => hyrow p hp T hT), sum_const, nsmul_eq_mul]
    field_simp
    ring
  · intro j hj
    rw [← sum_div, sum_add_distrib, sum_comm, hcol0 j hj]
    rw [sum_congr rfl (fun p hp => hycol p hp j hj), sum_const, nsmul_eq_mul]
    field_simp
    ring

end OMA.Aux283744

namespace OMA.Aux283744b
open Finset

lemma nec (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop) (A : Matrix ℕ (Fin n) ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAW : ∀ i j, 0 < A i j ↔ W i j) (hrow : ∀ i, ∑ j, A i j = r i)
    (hcol : ∀ j, HasSum (fun i => A i j) (s j)) : OMA.S_mo_283744.supportCondition r s W := by
  intro K L hKL
  have hz : ∀ i j, A i j = 0 ↔ ¬ W i j := by
    intro i j
    rw [← hAW]
    constructor
    · intro h; rw [h]; exact lt_irrefl 0
    · intro h; exact le_antisymm (not_lt.1 h) (hA0 i j)
  have hrK : ∀ i ∈ K, r i = ∑ j ∈ L, A i j := by
    intro i hi
    rw [← hrow]
    exact (sum_subset (subset_univ L) (fun j _ hj => (hz i j).2 (hKL i hi j hj))).symm
  have hsK : ∀ j, Summable (fun i : K => A i j) := fun j => (hcol j).summable.subtype _
  have hsC : ∀ j, Summable (fun i : (Kᶜ : Set ℕ) => A i j) := fun j => (hcol j).summable.subtype _
  have hmass : OMA.S_mo_283744.rowMass r K = ∑ j ∈ L, ∑' i : K, A i j := by
    unfold OMA.S_mo_283744.rowMass
    rw [← Summable.tsum_finsetSum (fun j _ => hsK j)]
    exact tsum_congr (fun i => hrK i i.2)
  have hsplit : ∀ j, ∑' i : K, A i j + ∑' i : (Kᶜ : Set ℕ), A i j = s j := by
    intro j
    have := Summable.tsum_add_tsum_compl (f := fun i => A i j) (s := K) (hsK j) (hsC j)
    rw [(hcol j).tsum_eq] at this
    exact this
  have hC0 : ∀ j, 0 ≤ ∑' i : (Kᶜ : Set ℕ), A i j := fun j => tsum_nonneg (fun i => hA0 _ _)
  have hsL : ∑ j ∈ L, s j = ∑ j ∈ L, ∑' i : K, A i j + ∑ j ∈ L, ∑' i : (Kᶜ : Set ℕ), A i j := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => (hsplit j).symm)
  rw [hmass, hsL]
  refine ⟨le_add_of_nonneg_right (sum_nonneg (fun j _ => hC0 j)), ?_⟩
  rw [left_eq_add, sum_eq_zero_iff_of_nonneg (fun j _ => hC0 j)]
  have key : ∀ j, ∑' i : (Kᶜ : Set ℕ), A i j = 0 ↔ ∀ i ∉ K, ¬ W i j := by
    intro j
    rw [← (hsC j).hasSum_iff, hasSum_zero_iff_of_nonneg (fun i => hA0 _ _)]
    constructor
    · intro h i hi
      have := congrFun h ⟨i, hi⟩
      exact (hz i j).1 this
    · intro h
      funext ⟨i, hi⟩
      exact (hz i j).2 (h i hi)
  constructor
  · intro h i hi j hj; exact (key j).1 (h j hj) i hi
  · intro h j hj; exact (key j).2 (fun i hi => h i hi j hj)

end OMA.Aux283744b

namespace OMA.Aux283744
open Finset

lemma suff (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hsum : HasSum r 1) (hss : ∑ j, s j = 1)
    (hc : OMA.S_mo_283744.supportCondition r s W) :
    ∃ A : Matrix ℕ (Fin n) ℝ, (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 < A i j ↔ W i j) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, HasSum (fun i => A i j) (s j)) := by
  classical
  let τ : ℕ → Finset (Fin n) := fun i => univ.filter (fun j => W i j)
  have hτ : ∀ i j, j ∈ τ i ↔ W i j := fun i j => by simp [τ]
  let g : Finset (Fin n) → ℕ → ℝ := fun T i => if τ i = T then r i else 0
  have hg0 : ∀ T i, 0 ≤ g T i := fun T i => by
    simp only [g]; split_ifs
    · exact (hr i).le
    · exact le_rfl
  have hgs : ∀ T, Summable (g T) := fun T =>
    Summable.of_nonneg_of_le (hg0 T) (fun i => by
      simp only [g]; split_ifs
      · exact le_rfl
      · exact (hr i).le) hsum.summable
  let m : Finset (Fin n) → ℝ := fun T => ∑' i, g T i
  have hg : ∀ T, HasSum (g T) (m T) := fun T => (hgs T).hasSum
  have hmX : ∀ X : Finset (Finset (Fin n)),
      HasSum (fun i => if τ i ∈ X then r i else 0) (∑ T ∈ X, m T) := by
    intro X
    have := hasSum_sum (s := X) (fun T _ => hg T)
    convert this using 1
    funext i
    simp only [g]
    rw [sum_ite_eq]
  have hrm : ∀ X : Finset (Finset (Fin n)),
      OMA.S_mo_283744.rowMass r {i | τ i ∈ X} = ∑ T ∈ X, m T := by
    intro X
    unfold OMA.S_mo_283744.rowMass
    rw [_root_.tsum_subtype]
    rw [← (hmX X).tsum_eq]
    apply tsum_congr
    intro i
    simp [Set.indicator_apply]
  have hmτ : ∀ i, 0 < m (τ i) := by
    intro i
    have := (hgs (τ i)).le_tsum i (fun j _ => hg0 _ j)
    simp only [g, if_true] at this
    exact lt_of_lt_of_le (hr i) this
  have hmex : ∀ T, 0 < m T → ∃ i, τ i = T := by
    intro T hT
    by_contra h
    push Not at h
    have : g T = 0 := by funext i; simp [g, h i]
    simp only [m, this, Pi.zero_apply, tsum_zero] at hT
    exact lt_irrefl 0 hT
  set ss := univ.filter (fun T : Finset (Fin n) => 0 < m T) with hss_def
  have hτss : ∀ i, τ i ∈ ss := fun i => by simp [hss_def, hmτ i]
  have htot : ∑ T ∈ ss, m T = ∑ j ∈ (univ : Finset (Fin n)), s j := by
    rw [hss]
    have := hmX ss
    simp only [hτss, if_true] at this
    exact this.unique hsum
  let E : Finset (Fin n) → Fin n → Prop := fun T j => j ∈ T
  have hK : ∀ X : Finset (Finset (Fin n)), ∀ i ∈ ({i | τ i ∈ X} : Set ℕ),
      ∀ j ∉ nb E univ X, ¬ W i j := by
    intro X i hi j hj hW
    apply hj
    simp only [nb, mem_filter, mem_univ, true_and]
    exact ⟨τ i, hi, (hτ i j).2 hW⟩
  have hH : ∀ X ⊆ ss, ∑ T ∈ X, m T ≤ ∑ j ∈ nb E univ X, s j := by
    intro X _
    rw [← hrm X]
    exact (hc _ _ (hK X)).1
  have hS : ∀ X ⊆ ss, ∀ T0 ∈ ss, T0 ∉ X → ∀ j0 ∈ nb E univ X, E T0 j0 →
      ∑ T ∈ X, m T < ∑ j ∈ nb E univ X, s j := by
    intro X _ T0 hT0 hT0X j0 hj0 hE
    rw [← hrm X]
    obtain ⟨h1, h2⟩ := hc _ _ (hK X)
    refine lt_of_le_of_ne h1 (fun heq => ?_)
    have hm0 : 0 < m T0 := by simpa [hss_def] using hT0
    obtain ⟨i, hi⟩ := hmex T0 hm0
    refine h2.1 heq i ?_ j0 hj0 ((hτ i j0).1 (hi ▸ hE))
    simp only [Set.mem_setOf_eq, hi]; exact hT0X
  obtain ⟨x, hx0, hxE, hrow, hcol⟩ := brualdi E ss univ m s
    (fun T hT => by simpa [hss_def] using hT) (fun j _ => hs j) htot hH hS
  refine ⟨fun i j => (r i / m (τ i)) * x (τ i) j, fun i j => ?_, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · exact mul_nonneg (div_pos (hr i) (hmτ i)).le (hx0 _ _)
  · rw [mul_pos_iff_of_pos_left (div_pos (hr i) (hmτ i)), hxE (τ i) (hτss i) j (mem_univ j)]
    exact hτ i j
  · rw [← mul_sum, hrow (τ i) (hτss i)]
    field_simp [(hmτ i).ne']
  · have := hasSum_sum (s := ss) (fun T _ => (hg T).mul_right (x T j / m T))
    have e1 : (fun i => (r i / m (τ i)) * x (τ i) j) = fun i => ∑ T ∈ ss, g T i * (x T j / m T) := by
      funext i
      simp only [g, ite_mul, zero_mul]
      rw [sum_ite_eq, if_pos (hτss i)]
      ring
    have e2 : ∑ T ∈ ss, m T * (x T j / m T) = s j := by
      rw [← hcol j (mem_univ j)]
      apply sum_congr rfl
      intro T hT
      have : 0 < m T := by simpa [hss_def] using hT
      field_simp [this.ne']
    rw [e1, ← e2]
    exact this

end OMA.Aux283744

theorem OMA.solution : type_of% @OMA.S_mo_283744.main := by
  intro n r s W hr hs hsum hss
  constructor
  · rintro ⟨A, h0, hW, hrow, hcol⟩
    exact OMA.Aux283744b.nec n r s W A h0 hW hrow hcol
  · intro hc
    exact OMA.Aux283744.suff n r s W hr hs hsum hss hc
