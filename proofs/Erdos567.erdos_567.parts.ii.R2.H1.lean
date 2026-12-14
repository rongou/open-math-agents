import OMAReductions.R_Erdos567_erdos_567_parts_ii_R2

/-!
For a target graph with at most six vertices, a finite Ramsey bound gives
either a six-vertex clique or enough mutually nonadjacent vertices to embed
the target in the complement.
-/

namespace RamseySix

private theorem extend {V : Type*} [DecidableEq V] {s A : Finset V} {v : V}
    {r : V → V → Prop} (hsym : ∀ ⦃u w : V⦄, r u w → r w u)
    (hv : v ∈ s) (hA : A ⊆ s.erase v)
    (hp : (A : Set V).Pairwise r) (hn : ∀ w ∈ A, r v w) :
    insert v A ⊆ s ∧ (insert v A).card = A.card + 1 ∧
      ((insert v A : Finset V) : Set V).Pairwise r := by
  have hnot : v ∉ A := fun h => Finset.notMem_erase v s (hA h)
  refine ⟨Finset.insert_subset hv (hA.trans (Finset.erase_subset _ _)),
    Finset.card_insert_of_notMem hnot, ?_⟩
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hp, fun w hw _ => ⟨hn w hw, hsym (hn w hw)⟩⟩

private theorem ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ a b : ℕ, ∀ s : Finset V, 2 ^ (a + b) ≤ s.card →
      (∃ A ⊆ s, A.card = a ∧ (A : Set V).Pairwise G.Adj) ∨
      (∃ B ⊆ s, B.card = b ∧ (B : Set V).Pairwise (fun u v => ¬ G.Adj u v)) := by
  intro a
  induction a with
  | zero =>
    intro b s hs
    exact Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ a ihA =>
    intro b
    induction b with
    | zero =>
      intro s hs
      exact Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ b ihB =>
      intro s hs
      have hpos : 0 < s.card := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hs
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      let rest := s.erase v
      let nearby := rest.filter (G.Adj v)
      let far := rest.filter (fun w => ¬ G.Adj v w)
      let half := (2 : ℕ) ^ (a + b + 1)
      have hsum : nearby.card + far.card = s.card - 1 := by
        calc
          _ = rest.card := Finset.card_filter_add_card_filter_not (G.Adj v)
          _ = _ := Finset.card_erase_of_mem hv
      have hpow : (2 : ℕ) ^ (a + 1 + (b + 1)) = 2 * half := by
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, pow_succ']
      have hcard : 2 * half ≤ s.card := by simpa only [hpow] using hs
      have hNear : nearby ⊆ rest := Finset.filter_subset _ _
      have hFar : far ⊆ rest := Finset.filter_subset _ _
      have hRest : rest ⊆ s := Finset.erase_subset _ _
      by_cases h : half ≤ nearby.card
      · have hb : 2 ^ (a + (b + 1)) ≤ nearby.card := by simpa only [half, Nat.add_assoc] using h
        rcases ihA (b + 1) nearby hb with ⟨A, hA, hAc, hAp⟩ | ⟨B, hB, hBc, hBp⟩
        · have hsym : ∀ ⦃u w : V⦄, G.Adj u w → G.Adj w u := by
            intro u w huw
            exact huw.symm
          obtain ⟨hsub, hsize, hpair⟩ := extend hsym hv (hA.trans hNear) hAp
            (fun w hw => (Finset.mem_filter.mp (hA hw)).2)
          exact Or.inl ⟨insert v A, hsub, hsize.trans (congrArg (· + 1) hAc), hpair⟩
        · exact Or.inr ⟨B, hB.trans (hNear.trans hRest), hBc, hBp⟩
      · have h' : half ≤ far.card := by omega
        have hb : 2 ^ (a + 1 + b) ≤ far.card := by
          simpa only [half, show a + 1 + b = a + b + 1 by omega] using h'
        rcases ihB far hb with ⟨A, hA, hAc, hAp⟩ | ⟨B, hB, hBc, hBp⟩
        · exact Or.inl ⟨A, hA.trans (hFar.trans hRest), hAc, hAp⟩
        · have hsym : ∀ ⦃u w : V⦄, ¬ G.Adj u w → ¬ G.Adj w u := by
            intro u w huw hwu
            exact huw hwu.symm
          obtain ⟨hsub, hsize, hpair⟩ := extend hsym hv (hB.trans hFar) hBp
            (fun w hw => (Finset.mem_filter.mp (hB hw)).2)
          exact Or.inr ⟨insert v B, hsub, hsize.trans (congrArg (· + 1) hBc), hpair⟩

private theorem result : OMA.R_Erdos567_erdos_567_parts_ii_R2.H1 := by
  classical
  refine ⟨2 ^ 12, by decide, ?_⟩
  intro n hn H hH C
  by_cases hn0 : n = 0
  · subst n
    exact Or.inr ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  obtain ⟨w, hw⟩ := hH v
  have he : 0 < H.edgeSet.ncard := (Set.ncard_pos (s := H.edgeSet)).mpr ⟨_, H.mem_edgeSet.mpr hw⟩
  have hC : 2 ^ (6 + 6) ≤ (Finset.univ : Finset (Fin (2 ^ 12 * H.edgeSet.ncard))).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_one] using
      Nat.mul_le_mul_left (2 ^ 12) he
  rcases ramsey C 6 6 Finset.univ hC with ⟨A, _, hA, hclique⟩ | ⟨B, _, hB, hanti⟩
  · let f := A.orderEmbOfFin hA
    let a : Fin 3 → Fin (2 ^ 12 * H.edgeSet.ncard) := f ∘ Fin.castAdd 3
    let b : Fin 3 → Fin (2 ^ 12 * H.edgeSet.ncard) := f ∘ Fin.natAdd 3
    have hinjB : Function.Injective (@Fin.natAdd 3 3) := by
      intro i j heq
      apply Fin.ext
      have hval := congrArg Fin.val heq
      change 3 + (i : ℕ) = 3 + (j : ℕ) at hval
      omega
    have hsep (i j : Fin 3) : a i ≠ b j := by
      intro heq
      have hval := congrArg Fin.val (f.injective heq)
      change (i : ℕ) = 3 + (j : ℕ) at hval
      omega
    refine Or.inl ⟨a, b, f.injective.comp (Fin.castAdd_injective 3 3), f.injective.comp hinjB, hsep, ?_⟩
    intro i j
    exact hclique (A.orderEmbOfFin_mem hA _) (A.orderEmbOfFin_mem hA _) (hsep i j)
  · let g : Fin n → Fin (2 ^ 12 * H.edgeSet.ncard) := B.orderEmbOfFin hB ∘ Fin.castLE hn
    have hg : Function.Injective g := (B.orderEmbOfFin hB).injective.comp (Fin.castLE_injective hn)
    refine Or.inr ⟨g, hg, ?_⟩
    intro u v huv
    exact hanti (B.orderEmbOfFin_mem hB _) (B.orderEmbOfFin_mem hB _) (fun heq => huv.ne (hg heq))

end RamseySix

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R2.H1 := RamseySix.result
