import OMAStatements.S_mo_14321

open OMA.S_mo_14321

namespace OMA.P_mo_14321

instance sqCompact : CompactSpace Square :=
  (WithLp.homeomorphProd 2 unitInterval unitInterval).symm.compactSpace

lemma key (S : ℕ → Set Square) (hS : ∀ n, S (n + 1) ⊆ S n) (hc : ∀ n, IsClosed (S n))
    (p : Square → unitInterval) (hp : Continuous p) :
    UniqueFibers (⋂ n, S n) p ↔ StageCriterion S p := by
  constructor
  · intro hU
    refine ⟨fun n t => ?_, fun ε hε => ?_⟩
    · obtain ⟨x, ⟨hx, hxt⟩, -⟩ := hU t
      exact ⟨x, Set.mem_iInter.1 hx n, hxt⟩
    · by_contra h
      push_neg at h
      let T : ℕ → Set (Square × Square) := fun n =>
        (S n ×ˢ S n) ∩ {q | p q.1 = p q.2 ∧ ε ≤ dist q.1 q.2}
      have hTcl : ∀ n, IsClosed (T n) := fun n =>
        ((hc n).prod (hc n)).inter
          ((isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)).inter
            (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))
      obtain ⟨⟨x, y⟩, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
        (fun n q hq => ⟨⟨hS n hq.1.1, hS n hq.1.2⟩, hq.2⟩)
        (fun n => by
          obtain ⟨x, hx, y, hy, hxy, hd⟩ := h n
          exact ⟨(x, y), ⟨hx, hy⟩, hxy, hd⟩)
        (hTcl 0).isCompact hTcl
      rw [Set.mem_iInter] at hq
      have hx : x ∈ ⋂ n, S n := Set.mem_iInter.2 fun n => (hq n).1.1
      have hy : y ∈ ⋂ n, S n := Set.mem_iInter.2 fun n => (hq n).1.2
      obtain ⟨z, -, hz⟩ := hU (p x)
      have h1 := hz x ⟨hx, rfl⟩
      have h2 := hz y ⟨hy, (hq 0).2.1.symm⟩
      have h3 := (hq 0).2.2
      simp only at h3
      rw [h1, h2, dist_self] at h3
      linarith
  · rintro ⟨hcov, hsep⟩ t
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => S n ∩ p ⁻¹' {t}) (fun n x hx => ⟨hS n hx.1, hx.2⟩)
      (fun n => by
        obtain ⟨x, hx, hxt⟩ := hcov n t
        exact ⟨x, hx, hxt⟩)
      (((hc 0).inter (isClosed_singleton.preimage hp)).isCompact)
      (fun n => (hc n).inter (isClosed_singleton.preimage hp))
    rw [Set.mem_iInter] at hx
    have hxt : p x = t := (hx 0).2
    refine ⟨x, ⟨Set.mem_iInter.2 fun n => (hx n).1, hxt⟩, ?_⟩
    rintro y ⟨hy, hyt⟩
    by_contra hne
    have hpos : 0 < dist y x := dist_pos.2 hne
    obtain ⟨n, hn⟩ := hsep _ hpos
    have := hn y (Set.mem_iInter.1 hy n) x (hx n).1 (hyt.trans hxt.symm)
    exact lt_irrefl _ this

end OMA.P_mo_14321

theorem OMA.solution : type_of% @OMA.S_mo_14321.main := by
  intro d₀ d₁ k₀ k₁ h₀ h₁
  have hcpt : ∀ n, IsCompact (stage d₀ d₁ n) := by
    intro n
    induction n with
    | zero => exact isCompact_univ
    | succ n ih =>
      exact (ih.image h₀.2.continuous).union (ih.image h₁.2.continuous)
  have hS : ∀ n, stage d₀ d₁ (n + 1) ⊆ stage d₀ d₁ n := by
    intro n
    induction n with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      exact Set.union_subset_union (Set.image_mono ih) (Set.image_mono ih)
  have hc : ∀ n, IsClosed (stage d₀ d₁ n) := fun n => (hcpt n).isClosed
  exact and_congr (OMA.P_mo_14321.key _ hS hc _ (WithLp.continuous_fst 2 unitInterval unitInterval))
    (OMA.P_mo_14321.key _ hS hc _ (WithLp.continuous_snd 2 unitInterval unitInterval))
