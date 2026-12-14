import OMAStatements.S_mo_221551

open OMA.S_mo_221551

namespace OMA.P_mo_221551

lemma exists_adj {W : Type} {K : SimpleGraph W} {x y : W} (hxy : x ≠ y) (p : K.Walk x y) :
    ∃ z, K.Adj x z := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, h⟩

lemma dist_le_one (a b : V) : Γ.dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · have hadj : Γ.Adj a b := by simpa using h
    exact (SimpleGraph.dist_le hadj.toWalk).trans (by simp)

end OMA.P_mo_221551

open OMA.P_mo_221551 in
theorem OMA.solution : type_of% @OMA.S_mo_221551.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rfl
  · intro g h v; rfl
  · intro g u v; simp [act]
  · exact SimpleGraph.connected_top
  · intro a b u n _
    exact (Set.toFinite {p : Γ.Walk u u | p.length = n}).subset (fun p hp => hp.2.1)
  · refine ⟨1, fun a b c d => ?_⟩
    have h1 := dist_le_one a c
    have h2 := dist_le_one b d
    exact le_trans (by omega : Γ.dist a c + Γ.dist b d ≤ 2 * 1) (Nat.le_add_left _ _)
  · refine ⟨⟨Finset.univ, fun v => ⟨v, Finset.mem_univ _, 1, rfl⟩⟩,
      ⟨Finset.univ.filter (fun e : V × V => e.1 ≠ e.2), ?_, ?_⟩⟩
    · intro e he; simpa using he
    · intro u v huv
      exact ⟨(u, v), by simpa using huv, 1, rfl, rfl⟩
  · intro h
    have hc : (SimpleGraph.Walk.cons (show Γ.Adj 0 1 by simp)
        (SimpleGraph.Walk.cons (show Γ.Adj 1 2 by simp)
          (SimpleGraph.Walk.cons (show Γ.Adj 2 0 by simp) SimpleGraph.Walk.nil))).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      first
        | decide
        | (simp [SimpleGraph.Walk.isPath_def]; done)
        | (simp [SimpleGraph.Walk.isPath_def]; decide)
    exact h.isAcyclic _ hc
  · refine ⟨0, 1, by simp, ?_⟩
    have hsub : Set.range (fun n : Multiplicative ℤ => ((n, 1) : G)) ⊆
        {g : G | act g 0 = 0 ∧ act g 1 = 1} := by
      rintro _ ⟨n, rfl⟩; exact ⟨rfl, rfl⟩
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective (Prod.mk_left_injective _))
  · intro H hH hv he
    have hverts : ∀ v, v ∈ H.verts := by
      obtain ⟨a, ha⟩ := hH.nonempty
      intro v
      have := hv ((1 : Multiplicative ℤ), Equiv.swap a v) a ha
      simpa [act] using this
    obtain ⟨p⟩ := hH.coe.preconnected ⟨0, hverts 0⟩ ⟨1, hverts 1⟩
    obtain ⟨w, hw⟩ := exists_adj (fun h => (by decide : (0 : V) ≠ 1) (congrArg Subtype.val h)) p
    have hab : H.Adj 0 w.1 := hw
    have hne : (0 : V) ≠ w.1 := hab.ne
    refine le_antisymm le_top ⟨fun v _ => hverts v, fun u v huv => ?_⟩
    have huv' : u ≠ v := by simpa using huv
    set b := w.1 with hbdef
    set τ := Equiv.swap (0 : V) u with hτ
    set ρ := Equiv.swap (τ b) v with hρ
    have key : H.Adj ((ρ * τ) 0) ((ρ * τ) b) := he ((1 : Multiplicative ℤ), ρ * τ) 0 b hab
    have h1 : τ 0 = u := Equiv.swap_apply_left _ _
    have h2 : τ b ≠ u := by rw [← h1]; exact τ.injective.ne hne.symm
    have h3 : ρ u = u := Equiv.swap_apply_of_ne_of_ne h2.symm huv'
    have h4 : ρ (τ b) = v := Equiv.swap_apply_left _ _
    have e1 : (ρ * τ) 0 = u := by rw [Equiv.Perm.mul_apply, h1, h3]
    have e2 : (ρ * τ) b = v := by rw [Equiv.Perm.mul_apply, h4]
    rw [e1, e2] at key
    exact key
  · refine ⟨2, fun u v p h1 h2 => ?_⟩
    have := dist_le_one u v
    omega
