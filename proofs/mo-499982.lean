import OMAStatements.S_mo_499982

open OMA.S_mo_499982

namespace OMA.P_mo_499982

/-- Path graph whose first two vertices are twins attached to vertex 2. -/
def tg (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j := max i.val 1 + 1 = max j.val 1 ∨ max j.val 1 + 1 = max i.val 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

lemma tg_adj {N : ℕ} (i j : Fin N) :
    (tg N).Adj i j ↔ (max i.val 1 + 1 = max j.val 1 ∨ max j.val 1 + 1 = max i.val 1) :=
  Iff.rfl

lemma dist_map_le {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (φ : G →g G) (u v : V) :
    G.dist (φ u) (φ v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  calc G.dist (φ u) (φ v) ≤ (p.map φ).length := SimpleGraph.dist_le _
    _ = G.dist u v := by rw [SimpleGraph.Walk.length_map, hp]

lemma mem_set {N : ℕ} (hN : 3 ≤ N) (G : SimpleGraph (Fin N)) (hc : G.Connected) :
    (N - 1) ∈ {k : ℕ | ∀ W : Finset (Fin N), k ≤ W.card → ∀ x : Fin N,
      suspects G x W = {x}} := by
  intro W hW x
  ext w
  simp only [suspects, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hwx
    by_cases hx : x ∈ W
    · have := h x hx
      rw [SimpleGraph.dist_self] at this
      have h2 := (hc.preconnected w x).dist_eq_zero_iff.mp this
      exact hwx h2
    by_cases hw : w ∈ W
    · have := h w hw
      rw [SimpleGraph.dist_self] at this
      have h2 := (hc.preconnected x w).dist_eq_zero_iff.mp this.symm
      exact hwx h2.symm
    have hsub : W ⊆ (Finset.univ.erase x).erase w := by
      intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hw (h ▸ hv), fun h => hx (h ▸ hv)⟩
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [hwx]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin] at hc1
    omega
  · rintro rfl v _
    rfl

end OMA.P_mo_499982

open OMA.P_mo_499982 in
theorem OMA.solution : type_of% @OMA.S_mo_499982.main := by
  intro N K hN hK
  constructor
  · -- the twin graph attains N - 1
    set a0 : Fin N := ⟨0, by omega⟩
    set a1 : Fin N := ⟨1, by omega⟩
    set a2 : Fin N := ⟨2, by omega⟩
    have hreach : ∀ n (h : n < N), 1 ≤ n → (tg N).Reachable a1 ⟨n, h⟩ := by
      intro n
      induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro h _
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; rfl
        · refine (ih (by omega) hn).trans (SimpleGraph.Adj.reachable ?_)
          rw [tg_adj]
          simp only
          omega
    have hreach' : ∀ i : Fin N, (tg N).Reachable a1 i := by
      intro i
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · have : i = a0 := Fin.ext hi
        subst this
        refine (hreach 2 (by omega) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [tg_adj]
        simp [a0]
      · exact hreach i.val i.isLt hi
    have hc : (tg N).Connected := by
      rw [SimpleGraph.connected_iff]
      exact ⟨fun u v => (hreach' u).symm.trans (hreach' v), ⟨a0⟩⟩
    have hf : ∀ i : Fin N, max (Equiv.swap a0 a1 i).val 1 = max i.val 1 := by
      intro i
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; simp [a0, a1]
      · subst h2; simp [a0, a1]
      · rfl
    let φ : tg N →g tg N :=
      { toFun := Equiv.swap a0 a1
        map_rel' := by
          intro i j h
          rw [tg_adj] at h ⊢
          rw [hf, hf]
          exact h }
    have hφ0 : φ a0 = a1 := Equiv.swap_apply_left a0 a1
    have hφ1 : φ a1 = a0 := Equiv.swap_apply_right a0 a1
    have hne : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    refine ⟨tg N, hc, ?_, ?_⟩
    · intro v
      let S : Finset ℕ :=
        if v.val ≤ 1 then {2} else if v.val = 2 then {0, 1, 3} else {v.val - 1, v.val + 1}
      have hS : S.card ≤ 3 := by
        simp only [S]
        split_ifs
        · simp
        · exact (Finset.card_insert_le _ _).trans
            (by have := Finset.card_insert_le 1 ({3} : Finset ℕ); simp at this ⊢)
        · exact (Finset.card_insert_le _ _).trans (by simp)
      have := Set.ncard_le_ncard_of_injOn (s := (tg N).neighborSet v) (t := (S : Set ℕ))
        Fin.val ?_ (fun a _ b _ h => Fin.ext h)
      · rw [Set.ncard_coe_finset] at this
        omega
      · intro w hw
        simp only [SimpleGraph.mem_neighborSet, tg_adj] at hw
        simp only [S, Finset.mem_coe]
        split_ifs with h1 h2
        · simp <;> omega
        · simp <;> omega
        · simp <;> omega
    · apply le_antisymm
      · exact Nat.sInf_le (mem_set hN _ hc)
      · have hmem := Nat.sInf_mem (⟨N - 1, mem_set hN _ hc⟩ :
          Set.Nonempty {k : ℕ | ∀ W : Finset (Fin N), k ≤ W.card → ∀ x : Fin N,
            suspects (tg N) x W = {x}})
        by_contra hlt
        push_neg at hlt
        set W : Finset (Fin N) := (Finset.univ.erase a0).erase a1
        have hWc : W.card = N - 2 := by
          simp only [W]
          rw [Finset.card_erase_of_mem (by simp [hne.symm]), Finset.card_erase_of_mem (by simp),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hk := hmem W (by unfold capturedKiller at hlt; omega) a0
        have h1 : a1 ∈ suspects (tg N) a0 W := by
          intro v hv
          simp only [W, Finset.mem_erase, Finset.mem_univ, and_true] at hv
          have hφv : φ v = v := Equiv.swap_apply_of_ne_of_ne hv.2 hv.1
          apply le_antisymm
          · have := dist_map_le hc φ a0 v
            rwa [hφ0, hφv] at this
          · have := dist_map_le hc φ a1 v
            rwa [hφ1, hφv] at this
        rw [hk] at h1
        exact hne h1.symm
  · -- every graph in the set has CapturedKiller number at most N - 1
    rintro c ⟨G, hc, _, rfl⟩
    exact Nat.sInf_le (mem_set hN G hc)
