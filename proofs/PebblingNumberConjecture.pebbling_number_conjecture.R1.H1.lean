import OMAReductions.R_PebblingNumberConjecture_pebbling_number_conjecture_R1
import Mathlib

open PebblingNumberConjecture

theorem OMA_pp_prepend {α : Type} {r : α → α → Prop} {b c : α} (p : PebblePath r b c) :
    ∀ a, r a b → Nonempty (PebblePath r a c) := by
  induction p with
  | refl => intro a h; exact ⟨.step (.refl _) h⟩
  | step p h' ih => intro a h; obtain ⟨q⟩ := ih a h; exact ⟨.step q h'⟩

theorem OMA_reach_prepend {U : Type} [DecidableEq U] {G : SimpleGraph U} {a b c : U → ℕ}
    (h : IsPebblingMove G a b) (hp : IsReachable G b c) : IsReachable G a c := by
  unfold IsReachable ExistsPebblePath at hp ⊢
  obtain ⟨p⟩ := hp
  exact OMA_pp_prepend p a h

theorem OMA.solution : OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.H1 := by
  intro U _ _ G D T F
  suffices key : ∀ n (D : U → ℕ) (F : Multiset (U × U)), Multiset.card F = n →
      (∀ e ∈ F, G.Adj e.1 e.2) →
      (∀ v, T v + 2 * (F.map Prod.fst).count v ≤ D v + (F.map Prod.snd).count v) →
      ∃ B, IsReachable G D B ∧ ∀ v, T v ≤ B v by
    intro hadj hbal
    exact key _ D F rfl hadj hbal
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih D F hcard hadj hbal
  by_cases hex : ∃ e ∈ F, 2 ≤ D e.1
  · obtain ⟨e, he, h2⟩ := hex
    have hne : e.1 ≠ e.2 := (hadj e he).ne
    have hmove : IsPebblingMove G D
        (fun u => if u = e.2 then D u + 1 else if u = e.1 then D u - 2 else D u) :=
      ⟨e.1, e.2, h2, hadj e he, rfl⟩
    have hlt : Multiset.card (F.erase e) < n :=
      lt_of_lt_of_eq (Multiset.card_erase_lt_of_mem he) hcard
    have hadj' : ∀ x ∈ F.erase e, G.Adj x.1 x.2 :=
      fun x hx => hadj x (Multiset.mem_of_mem_erase hx)
    have hbal' : ∀ v, T v + 2 * ((F.erase e).map Prod.fst).count v ≤
        (fun u => if u = e.2 then D u + 1 else if u = e.1 then D u - 2 else D u) v
          + ((F.erase e).map Prod.snd).count v := by
      intro v
      have h := hbal v
      rw [← Multiset.cons_erase he, Multiset.map_cons, Multiset.map_cons,
        Multiset.count_cons, Multiset.count_cons] at h
      show T v + _ ≤ (if v = e.2 then D v + 1 else if v = e.1 then D v - 2 else D v) + _
      by_cases hv2 : v = e.2
      · have hv1 : ¬ v = e.1 := fun h' => hne (h'.symm.trans hv2)
        rw [if_pos hv2]
        rw [if_neg hv1, if_pos hv2] at h
        omega
      · by_cases hv1 : v = e.1
        · rw [if_neg hv2, if_pos hv1]
          rw [if_pos hv1, if_neg hv2] at h
          have h2' : 2 ≤ D v := by rw [hv1]; exact h2
          omega
        · rw [if_neg hv2, if_neg hv1]
          rw [if_neg hv1, if_neg hv2] at h
          omega
    obtain ⟨B, hp, hB⟩ := ih _ hlt _ (F.erase e) rfl hadj' hbal'
    exact ⟨B, OMA_reach_prepend hmove hp, hB⟩
  · push_neg at hex
    refine ⟨D, IsReachable.refl G D, ?_⟩
    have hle : ∀ v ∈ (Finset.univ : Finset U),
        (F.map Prod.fst).count v ≤ (F.map Prod.snd).count v := by
      intro v _
      by_cases ho : (F.map Prod.fst).count v = 0
      · omega
      · have hm : v ∈ F.map Prod.fst := Multiset.count_ne_zero.mp ho
        obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hm
        have h1 := hex e he
        have h3 := hbal e.1
        omega
    have hsum : ∑ v, (F.map Prod.fst).count v = ∑ v, (F.map Prod.snd).count v := by
      rw [Multiset.sum_count_eq_card (s := Finset.univ) (m := F.map Prod.fst)
          (fun a _ => Finset.mem_univ a),
        Multiset.sum_count_eq_card (s := Finset.univ) (m := F.map Prod.snd)
          (fun a _ => Finset.mem_univ a),
        Multiset.card_map, Multiset.card_map]
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    intro v
    have h1 := heq v (Finset.mem_univ v)
    have h3 := hbal v
    omega
