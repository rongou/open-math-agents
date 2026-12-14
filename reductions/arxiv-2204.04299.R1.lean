import OMAStatements.S_arxiv_2204_04299

/-!
Credit: @bigdegenenergy

The constant degree-two case comes from alternating the edges of an even cycle.
For any degree sequence, deleting the supplied factors proves necessity. Thus the
remaining claim is only sufficiency for nonconstant-two sequences and positive `k`.
-/

namespace OMA.R_arxiv_2204_04299_R1

open OMA.S_arxiv_2204_04299

private theorem union_factor_degree {n k : ℕ} (M : Fin k → SimpleGraph (Fin n))
    (hM : ∀ i v, ∃! w, (M i).Adj v w)
    (hdis : Pairwise fun i j => Disjoint (M i) (M j)) (v : Fin n) :
    ((⨆ i, M i).neighborSet v).ncard = k := by
  have hone (i : Fin k) : ((M i).neighborSet v).ncard = 1 := by
    obtain ⟨w, hw, hu⟩ := hM i v
    have hs : (M i).neighborSet v = {w} := by
      ext x
      rw [Set.mem_singleton_iff]
      change (M i).Adj v x ↔ x = w
      exact ⟨hu x, fun hx => hx.symm ▸ hw⟩
    simp [hs]
  rw [SimpleGraph.neighborSet_iSup, Set.ncard_iUnion_of_finite]
  · simp [hone, finsum_eq_sum_of_fintype]
  · exact fun _ => Set.toFinite _
  · intro i j hij
    exact SimpleGraph.disjoint_neighborSet.mpr (hdis hij) v

/-- Removing the union of the factors subtracts exactly `k` at each vertex. -/
private theorem delete_factors {n k : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsRealization G d) (h : HasDisjointOneFactors G k) :
    (∀ v, k ≤ d v) ∧ IsGraphic (fun v => d v - k) := by
  obtain ⟨M, hM, hdis⟩ := h
  let U : SimpleGraph (Fin n) := ⨆ i, M i
  have hle : U ≤ G := iSup_le fun i => (hM i).1
  have hcard (v : Fin n) : (U.neighborSet v).ncard = k :=
    union_factor_degree M (fun i => (hM i).2) hdis v
  have hcount (v : Fin n) : ((G \ U).neighborSet v).ncard + k = d v := by
    rw [SimpleGraph.neighborSet_sdiff, ← hcard v, ← hG v]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ hw => hle hw)
  refine ⟨fun v => by have := hcount v; omega, ⟨G \ U, ?_⟩⟩
  intro v
  change ((G \ U).neighborSet v).ncard = d v - k
  have := hcount v
  omega

/-- A family can be restricted to its first `k` matchings. -/
private theorem restrict_factors {n k l : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasDisjointOneFactors G l) (hkl : k ≤ l) : HasDisjointOneFactors G k := by
  obtain ⟨M, hM, hdis⟩ := h
  refine ⟨fun i => M (Fin.castLE hkl i), fun i => hM _, ?_⟩
  intro i j hij
  exact hdis (fun e => hij (Fin.ext (congrArg (fun x : Fin l => x.val) e)))

/-- Label each directed cycle edge by the parity of its initial vertex. -/
private theorem alternating_cycle {n : ℕ} (he : Even n) (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsRealization G (fun _ => 2) ∧ HasDisjointOneFactors G 2 := by
  obtain ⟨m, hm⟩ := he
  let R (i : Fin 2) (v w : Fin n) : Prop :=
    v.val % 2 = i.val ∧ (v.val + 1 = w.val ∨ (v.val + 1 = n ∧ w.val = 0))
  let M (i : Fin 2) : SimpleGraph (Fin n) :=
    { Adj := fun v w => R i v w ∨ R i w v
      symm := ⟨by
        intro v w h
        exact h.elim Or.inr Or.inl⟩
      loopless := ⟨by
        intro v h
        have hv := v.isLt
        rcases h with h | h <;> exact (show ¬ R i v v by dsimp [R]; omega) h⟩ }
  have hM (i : Fin 2) (v : Fin n) : ∃! w, (M i).Adj v w := by
    have hv := v.isLt
    have hi := i.isLt
    by_cases hp : v.val % 2 = i.val
    · let w : Fin n := ⟨if v.val + 1 = n then 0 else v.val + 1, by split <;> omega⟩
      refine ⟨w, Or.inl ?_, ?_⟩
      · dsimp [R, w]
        split <;> omega
      · intro x hx
        change R i v x ∨ R i x v at hx
        have hxlt := x.isLt
        apply Fin.ext
        dsimp [R] at hx
        dsimp [w]
        split <;> omega
    · let w : Fin n := ⟨if v.val = 0 then n - 1 else v.val - 1, by split <;> omega⟩
      refine ⟨w, Or.inr ?_, ?_⟩
      · dsimp [R, w]
        split <;> omega
      · intro x hx
        change R i v x ∨ R i x v at hx
        have hxlt := x.isLt
        apply Fin.ext
        dsimp [R] at hx
        dsimp [w]
        split <;> omega
  have hdis : Pairwise fun i j => Disjoint (M i) (M j) := by
    intro i j hij
    rw [← SimpleGraph.disjoint_neighborSet]
    intro v
    rw [Set.disjoint_left]
    intro w hi hj
    change R i v w ∨ R i w v at hi
    change R j v w ∨ R j w v at hj
    have hv := v.isLt
    have hw := w.isLt
    apply hij
    apply Fin.ext
    dsimp [R] at hi hj
    omega
  exact ⟨⨆ i, M i, union_factor_degree M hM hdis,
    ⟨M, fun i => ⟨le_iSup M i, hM i⟩, hdis⟩⟩

/-- The equivalence for graphic sequences of constant degree two. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → IsGraphic (fun _ : Fin n => 2) → ∀ k : ℕ,
    ((∃ G : SimpleGraph (Fin n), IsRealization G (fun _ => 2) ∧ HasDisjointOneFactors G k) ↔
      ((∀ _ : Fin n, k ≤ 2) ∧ IsGraphic (fun _ : Fin n => 2 - k)))

/-- The special case is proved here; the remaining sufficiency claim is not used. -/
theorem constant_two_case : H1 := by
  intro n he hg k
  constructor
  · rintro ⟨G, hG, hfac⟩
    exact delete_factors hG hfac
  · rintro ⟨hk, _⟩
    by_cases hn : n = 0
    · subst n
      refine ⟨⊥, fun v => Fin.elim0 v, ⟨fun _ => ⊥, ?_, fun _ _ _ => disjoint_bot_left⟩⟩
      exact fun _ => ⟨le_rfl, fun v => Fin.elim0 v⟩
    · let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hkn : k ≤ 2 := hk v
      obtain ⟨G, hG⟩ := hg
      have hne : G.neighborSet v ≠ Set.univ := by
        intro h
        have hm : v ∈ G.neighborSet v := h.symm ▸ Set.mem_univ v
        exact G.irrefl hm
      have hlt : 2 < n := by simpa [hG v] using Set.ncard_lt_card hne
      have hfour : 4 ≤ n := by obtain ⟨m, hm⟩ := he; omega
      obtain ⟨C, hC, hfac⟩ := alternating_cycle he hfour
      exact ⟨C, hC, restrict_factors hfac hkn⟩

/-- The open sufficiency direction outside the constant degree-two and zero-factor cases. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → (∃ v, d v ≠ 2) →
    ∀ k : ℕ, 0 < k → (∀ v, k ≤ d v) → IsGraphic (fun v => d v - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

/-- On constant-two sequences use the cycle case. Otherwise delete the factors in
one direction and use the remaining sufficiency hypothesis in the other. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_04299.main := by
  intro h1 h2 n he d hg k
  by_cases hd : ∀ v, d v = 2
  · have hdc : d = fun _ => 2 := funext hd
    subst d
    exact h1 n he hg k
  · constructor
    · rintro ⟨G, hG, hfac⟩
      exact delete_factors hG hfac
    · rintro ⟨hk, hr⟩
      by_cases hz : k = 0
      · subst k
        obtain ⟨G, hG⟩ := hg
        exact ⟨G, hG, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i⟩⟩
      · exact h2 n he d hg (not_forall.mp hd) k (Nat.pos_of_ne_zero hz) hk hr

end OMA.R_arxiv_2204_04299_R1
