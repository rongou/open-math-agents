import OMAStatements.S_arxiv_2112_15308
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
A connected upset with disconnected complement can be enlarged by adjoining
either side of a separation of its complement. Both enlargements are connected
upsets. They cover the poset and intersect in the original upset, so induction
gives divisibility of every connected upset sum by the index. The principal
upsets then give divisibility of each individual label.
-/

open scoped BigOperators


open SimpleGraph OMA.S_arxiv_2112_15308

theorem q1 {V : Type} (G : SimpleGraph V) (s : Set V)
    (hs : s.Nonempty) (hn : ¬ (G.induce s).Connected) :
    ∃ b c : Set V, b.Nonempty ∧ c.Nonempty ∧ b ∪ c = s ∧ Disjoint b c ∧
      (∀ x ∈ b, ∀ y ∈ c, ¬ G.Adj x y) := by
  classical
  obtain ⟨v, hv⟩ := hs
  have hnot : ¬ ∀ u : s, (G.induce s).Reachable ⟨v, hv⟩ u :=
    fun h ↦ hn ((connected_iff_exists_forall_reachable _).mpr ⟨⟨v, hv⟩, h⟩)
  obtain ⟨⟨w, hw⟩, hnr⟩ := not_forall.mp hnot
  let b : Set V := {x | ∃ hx : x ∈ s, (G.induce s).Reachable ⟨v, hv⟩ ⟨x, hx⟩}
  have hb : b ⊆ s := fun _ hx ↦ hx.choose
  refine ⟨b, s \ b, ⟨v, hv, .rfl⟩, ⟨w, hw, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, h⟩
    exact hnr h
  · ext x
    change (x ∈ b ∨ (x ∈ s ∧ x ∉ b)) ↔ x ∈ s
    exact ⟨fun h ↦ h.elim (fun hx ↦ hb hx) And.left,
      fun hsx ↦ (em (x ∈ b)).elim Or.inl (fun h ↦ Or.inr ⟨hsx, h⟩)⟩
  · exact Set.disjoint_sdiff_right
  · rintro x ⟨hx, hreach⟩ y ⟨hy, hyb⟩ hxy
    exact hyb ⟨hy, hreach.trans (Adj.reachable
      (show (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩

theorem q2 {V : Type} {G : SimpleGraph V} {a t : Set V}
    (ha : (G.induce a).Connected) (hat : a ⊆ t)
    (hclosed : ∀ x ∈ t, x ∉ a → ∀ y, G.Adj x y → y ∈ t)
    {v w : V} (p : G.Walk v w) :
    ∀ (hv : v ∈ t) (hw : w ∈ a), (G.induce t).Reachable ⟨v, hv⟩ ⟨w, hat hw⟩ := by
  induction p with
  | nil =>
    intro _ _
    exact .rfl
  | @cons v u w hvu _ ih =>
    intro hv hw
    by_cases hva : v ∈ a
    · exact (ha.preconnected ⟨v, hva⟩ ⟨w, hw⟩).map (G.induceHomOfLE hat).toHom
    · have hu := hclosed v hv hva u hvu
      have edge : (G.induce t).Adj ⟨v, hv⟩ ⟨u, hu⟩ := hvu
      exact edge.reachable.trans (ih hu hw)

theorem q3 {V : Type} {G : SimpleGraph V} {a t : Set V}
    (hg : G.Connected) (ha : (G.induce a).Connected) (hat : a ⊆ t)
    (hclosed : ∀ x ∈ t, x ∉ a → ∀ y, G.Adj x y → y ∈ t) :
    (G.induce t).Connected := by
  obtain ⟨⟨w, hw⟩⟩ := ha.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w, hat hw⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨p⟩ := hg.preconnected v w
  exact (q2 ha hat hclosed p hv hw).symm

theorem q4 {V : Type} {G : SimpleGraph V} {a b c : Set V}
    (hbc : b ∪ c = aᶜ) (hsep : ∀ x ∈ b, ∀ y ∈ c, ¬ G.Adj x y) :
    ∀ x ∈ a ∪ b, x ∉ a → ∀ y, G.Adj x y → y ∈ a ∪ b := by
  classical
  intro x hx hxa y hxy
  by_contra hy
  have hym : y ∈ aᶜ := fun h ↦ hy (Or.inl h)
  have hyc : y ∈ c := (show y ∈ b ∪ c from hbc.symm ▸ hym).elim
    (fun h ↦ (hy (Or.inr h)).elim) id
  exact hsep x (hx.resolve_left hxa) y hyc hxy

theorem q5 {P : Type} [PartialOrder P] {a t : Set P}
    (hu : IsUpperSet a) (hat : a ⊆ t)
    (hclosed : ∀ x ∈ t, x ∉ a → ∀ y, (comparability P).Adj x y → y ∈ t) :
    IsUpperSet t := by
  intro x y hxy hx
  by_cases hxa : x ∈ a
  · exact hat (hu hxy hxa)
  · rcases hxy.eq_or_lt with eq | lt
    · exact eq ▸ hx
    · exact hclosed x hx hxa y (Or.inl lt)

theorem q6 {P : Type} [Fintype P] [PartialOrder P]
    (hg : (comparability P).Connected) {r : ℤ} {φ : P → ℤ} (hf : Labeling r φ) :
    ∀ a : Set P, IsUpperSet a → ((comparability P).induce a).Connected →
      r ∣ sumOn φ a := by
  classical
  let G := comparability P
  let cardCompl : Set P → ℕ := fun a ↦ aᶜ.toFinite.toFinset.card
  intro a
  induction a using (measure cardCompl).wf.induction with
  | h a ih =>
    intro hu ha
    by_cases hn : (G.induce aᶜ).Connected
    · rw [hf.2 a hu ha hn]
    · by_cases hm : (aᶜ : Set P).Nonempty
      swap
      · have haU : a = Set.univ := by
          simpa using (Set.not_nonempty_iff_eq_empty.mp hm)
        simp [haU, sumOn, hf.1]
      obtain ⟨b, c, hb, hc, hbc, hd, hsep⟩ := q1 G aᶜ hm hn
      have closed_b := q4 hbc hsep
      have closed_c := q4 (Set.union_comm c b ▸ hbc)
        (fun x hx y hy hxy ↦ hsep y hy x hx hxy.symm)
      have smaller (d : Set P) (hdn : d.Nonempty) (hds : d ⊆ aᶜ) :
          cardCompl (a ∪ d) < cardCompl a := by
        apply Finset.card_lt_card
        apply Set.Finite.toFinset_ssubset_toFinset.mpr
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr Set.subset_union_left, ?_⟩
        obtain ⟨x, hx⟩ := hdn
        intro heq
        exact (heq.symm ▸ hds hx : x ∈ (a ∪ d)ᶜ) (Or.inr hx)
      have hbdiv := ih (a ∪ b) (smaller b hb (fun _ hx ↦ hbc ▸ (Or.inl hx : _ ∈ b ∪ c)))
        (q5 hu Set.subset_union_left closed_b)
        (q3 hg ha Set.subset_union_left closed_b)
      have hcdiv := ih (a ∪ c) (smaller c hc (fun _ hx ↦ hbc ▸ (Or.inr hx : _ ∈ b ∪ c)))
        (q5 hu Set.subset_union_left closed_c)
        (q3 hg ha Set.subset_union_left closed_c)
      have hunion : (a ∪ b) ∪ (a ∪ c) = Set.univ := by
        rw [← Set.union_union_distrib_left, hbc, Set.union_compl_self]
      have hinter : (a ∪ b) ∩ (a ∪ c) = a := by
        rw [← Set.union_inter_distrib_left, Set.disjoint_iff_inter_eq_empty.mp hd, Set.union_empty]
      let ab := (a ∪ b).toFinite.toFinset
      let ac := (a ∪ c).toFinite.toFinset
      have hfull : ab ∪ ac = Finset.univ := by
        ext x
        simp only [ab, ac, Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_univ]
        change x ∈ (a ∪ b) ∪ (a ∪ c) ↔ True
        rw [hunion]
        simp
      have hcommon : ab ∩ ac = a.toFinite.toFinset := by
        ext x
        simp only [ab, ac, Finset.mem_inter, Set.Finite.mem_toFinset]
        change x ∈ (a ∪ b) ∩ (a ∪ c) ↔ x ∈ a
        rw [hinter]
      have heq := Finset.sum_union_inter (f := φ) (s₁ := ab) (s₂ := ac)
      rw [hfull, hcommon, hf.1, zero_add] at heq
      change r ∣ ∑ x ∈ a.toFinite.toFinset, φ x
      rw [heq]
      exact dvd_add hbdiv hcdiv

theorem q7 {P : Type} [PartialOrder P] (x : P) :
    ((comparability P).induce (Set.Ici x)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, le_rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  rcases (show x ≤ y from hy).eq_or_lt with eq | lt
  · subst y
    exact .rfl
  · have h : ((comparability P).induce (Set.Ici x)).Adj ⟨x, le_rfl⟩ ⟨y, hy⟩ := Or.inl lt
    exact h.reachable

theorem q8 {P : Type} [Fintype P] [PartialOrder P]
    (hg : (comparability P).Connected) {r : ℤ} {φ : P → ℤ} (hf : Labeling r φ) :
    ∀ x, r ∣ φ x := by
  classical
  intro x
  refine (Finite.wellFounded_of_trans_of_irrefl (fun a b : P ↦ b < a)).induction (C := fun x ↦ r ∣ φ x) x ?_
  intro x ih
  let s := (Set.Ici x).toFinite.toFinset
  have hx : x ∈ s := by simp [s]
  have hs : r ∣ ∑ y ∈ s, φ y :=
    q6 hg hf _ (isUpperSet_Ici x) (q7 x)
  have hrest : r ∣ ∑ y ∈ s.erase x, φ y := by
    refine Finset.dvd_sum fun y hy ↦ ih y ?_
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    exact lt_of_le_of_ne (by simpa [s] using hys) (Ne.symm hyx)
  have hsum := Finset.sum_erase_add s φ hx
  rw [← hsum] at hs
  have h := dvd_sub hs hrest
  simpa using h

theorem q9 {P : Type} [Fintype P] [PartialOrder P]
    (hg : (comparability P).Connected) {r : ℤ} (hr : 0 < r)
    {φ : P → ℤ} (hf : Labeling r φ) : ∃ ψ : P → ℤ, Labeling 1 ψ := by
  classical
  obtain ⟨ψ, hψ⟩ := Classical.skolem.mp (q8 hg hf)
  have scale (s : Finset P) : ∑ x ∈ s, φ x = r * ∑ x ∈ s, ψ x := by
    simp_rw [hψ, Finset.mul_sum]
  refine ⟨ψ, ?_, ?_⟩
  · have h := (scale Finset.univ).symm.trans hf.1
    exact (mul_eq_zero.mp h).resolve_left hr.ne'
  · intro s hu hs hsc
    have h := (scale s.toFinite.toFinset).symm.trans (hf.2 s hu hs hsc)
    exact mul_left_cancel₀ hr.ne' (h.trans (mul_one r).symm)


theorem OMA.solution : type_of% @OMA.S_arxiv_2112_15308.main := by
  intro P _ _ hg
  constructor
  · rintro ⟨φ, hf⟩
    exact ⟨1, Int.one_pos, φ, hf⟩
  · rintro ⟨r, hr, φ, hf⟩
    exact q9 hg hr hf
