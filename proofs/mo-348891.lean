import OMAStatements.S_mo_348891

open SimpleGraph OMA.S_mo_348891 in
theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  classical
  refine ⟨fun n G H queried _ _ hcard hagree => ?_, fun n queried hn hcard => ?_⟩
  · ext u v
    by_cases hu : u ∈ queried
    · rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, hagree u hu v]
    by_cases hv : v ∈ queried
    · rw [G.adj_comm, H.adj_comm, ← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, hagree v hv u]
    have hc : (Finset.univ \ queried).card ≤ 1 := by
      rw [Finset.card_univ_diff, Fintype.card_fin]; omega
    have huv : u = v := Finset.card_le_one.mp hc u (by simp [hu]) v (by simp [hv])
    subst huv
    simp
  · have hc : 1 < (Finset.univ \ queried).card := by
      rw [Finset.card_univ_diff, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_sdiff] at ha hb
    let H : SimpleGraph (Fin n) :=
      SimpleGraph.fromRel fun x y => ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
    have hadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
      intro x y
      simp only [H, SimpleGraph.fromRel_adj]
      tauto
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      have : 0 < (Finset.univ \ {a, b} : Finset (Fin n)).card := by
        rw [Finset.card_univ_diff, Fintype.card_fin, Finset.card_pair hab]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hc
      exact ⟨c, hc.1, hc.2⟩
    haveI : Nonempty (Fin n) := ⟨a⟩
    refine ⟨H, SimpleGraph.Connected.mk (fun x y => ?_), ?_, ?_⟩
    · by_cases hxy : x = y
      · rw [hxy]
      by_cases h : H.Adj x y
      · exact h.reachable
      · rw [hadj] at h
        have hcases : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by tauto
        have hxc : H.Adj x c := by
          rw [hadj]
          refine ⟨fun h' => ?_, fun h' => hcb h'.2, fun h' => hca h'.2⟩
          rcases hcases with ⟨hx, -⟩ | ⟨hx, -⟩
          · exact hca (h'.symm.trans hx)
          · exact hcb (h'.symm.trans hx)
        have hcy : H.Adj c y := by
          rw [hadj]
          refine ⟨fun h' => ?_, fun h' => hca h'.1, fun h' => hcb h'.1⟩
          rcases hcases with ⟨-, hy⟩ | ⟨-, hy⟩
          · exact hcb (h'.trans hy)
          · exact hca (h'.trans hy)
        exact hxc.reachable.trans hcy.reachable
    · intro htop
      have : H.Adj a b := by rw [htop]; exact hab
      exact ((hadj a b).mp this).2.1 ⟨rfl, rfl⟩
    · intro u hu v
      by_cases huv : u = v
      · subst huv; simp
      · rw [dist_top_of_ne huv, eq_comm, dist_eq_one_iff_adj, hadj]
        refine ⟨huv, ?_, ?_⟩
        · rintro ⟨rfl, -⟩; exact ha.2 hu
        · rintro ⟨rfl, -⟩; exact hb.2 hu
