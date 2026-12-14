import OMAStatements.S_mo_72411
import Mathlib

open Finset

theorem OMA.ramsey {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ i j : ℕ, ∀ S : Finset V, (i + j).choose i ≤ S.card →
      (∃ s ⊆ S, G.IsNClique (i + 1) s) ∨ (∃ t ⊆ S, Gᶜ.IsNClique (j + 1) t) := by
  have base : ∀ S : Finset V, 1 ≤ S.card → ∀ H : SimpleGraph V, ∃ s ⊆ S, H.IsNClique 1 s := by
    intro S hS H
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hS
    refine ⟨{v}, by simpa using hv, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    simp
  intro i
  induction i with
  | zero =>
    intro j S hS
    left
    exact base S (by simpa using hS) G
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro S hS
      right
      exact base S (by simpa using hS) Gᶜ
    | succ j ihj =>
      intro S hS
      have hch : (i + 1 + (j + 1)).choose (i + 1)
          = (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
        have : i + 1 + (j + 1) = (i + (j + 1)) + 1 := by ring
        rw [this, Nat.choose_succ_succ]
        congr 2
        ring
      have hpos : 0 < (i + (j + 1)).choose i := Nat.choose_pos (by omega)
      have hpos2 : 0 < (i + 1 + j).choose (i + 1) := Nat.choose_pos (by omega)
      have hSpos : 0 < S.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hSpos
      have hsplit : ((S.erase v).filter (fun w => G.Adj v w)).card
          + ((S.erase v).filter (fun w => ¬ G.Adj v w)).card = S.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      by_cases hN : (i + (j + 1)).choose i ≤ ((S.erase v).filter (fun w => G.Adj v w)).card
      · rcases ihi (j + 1) _ hN with ⟨s, hs, hc⟩ | ⟨t, ht, hc⟩
        · left
          refine ⟨insert v s, ?_, hc.insert ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hs hx))
          · intro b hb
            exact (Finset.mem_filter.mp (hs hb)).2
        · right
          refine ⟨t, ?_, hc⟩
          intro x hx
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx))
      · have hM : (i + 1 + j).choose (i + 1)
            ≤ ((S.erase v).filter (fun w => ¬ G.Adj v w)).card := by omega
        rcases ihj _ hM with ⟨s, hs, hc⟩ | ⟨t, ht, hc⟩
        · left
          refine ⟨s, ?_, hc⟩
          intro x hx
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hs hx))
        · right
          refine ⟨insert v t, ?_, hc.insert ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx))
          · intro b hb
            have h1 := Finset.mem_filter.mp (ht hb)
            rw [SimpleGraph.compl_adj]
            exact ⟨(Finset.ne_of_mem_erase h1.1).symm, h1.2⟩

theorem OMA.countZero (i j n : ℕ) (hn : (i + j).choose i ≤ n) :
    OMA.S_mo_72411.count i j n = 0 := by
  classical
  unfold OMA.S_mo_72411.count
  rw [Set.ncard_eq_zero]
  ext G
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h2, -, h4⟩
  rcases OMA.ramsey G i j Finset.univ (by simpa using hn) with ⟨s, -, hc⟩ | ⟨t, -, hc⟩
  · exact h2 s hc
  · exact h4 t hc

theorem OMA.countLe (i j n : ℕ) : OMA.S_mo_72411.count i j n ≤ 2 ^ n.choose 2 := by
  classical
  unfold OMA.S_mo_72411.count
  refine (Set.ncard_le_card _).trans ?_
  rw [Nat.card_eq_fintype_card]
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
    (t := ((⊤ : SimpleGraph (Fin n)).edgeFinset).powerset) (fun G => G.edgeFinset)
    (by
      intro G _
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact SimpleGraph.edgeFinset_mono le_top)
    (by
      intro G _ H _ h
      exact SimpleGraph.edgeFinset_inj.mp h)
  rw [Finset.card_powerset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  refine ⟨fun n hn => OMA.countZero i j n hn, ?_⟩
  rw [tsum_eq_sum (s := Finset.range ((i + j).choose i - 1))]
  · exact Finset.sum_le_sum fun n _ => OMA.countLe i j (n + 1)
  · intro n hn
    apply OMA.countZero
    simp only [Finset.mem_range, not_lt] at hn
    omega
