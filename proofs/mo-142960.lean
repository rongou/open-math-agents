import OMAStatements.S_mo_142960
import Mathlib
open Finset

open OMA.S_mo_142960

namespace OMA.P_mo_142960

/-- A clique in a graph without `N + 1`-cliques has at most `N` vertices. -/
theorem clique_card_le {V : Type} [DecidableEq V] {G : SimpleGraph V} {N : ℕ}
    (hf : G.CliqueFree (N + 1)) {S : Finset V} (hS : G.IsClique (S : Set V)) : S.card ≤ N := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show N + 1 ≤ S.card by omega)
  exact hf T ⟨hS.subset (by exact_mod_cast hT), hc⟩

/-- Hajnal's lemma: for a nonempty family of `N`-cliques in a graph without `N + 1`-cliques,
the union and the intersection together have at least `2 N` vertices. -/
theorem hajnal {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {N : ℕ}
    (hf : G.CliqueFree (N + 1)) (F : Finset (Finset V)) (hne : F.Nonempty)
    (hF : ∀ H ∈ F, G.IsNClique N H) :
    2 * N ≤ (univ.filter (fun x => ∀ H ∈ F, x ∈ H)).card +
      (univ.filter (fun x => ∃ H ∈ F, x ∈ H)).card := by
  induction hne using Nonempty.cons_induction with
  | singleton C =>
    have h1 : univ.filter (fun x => ∀ H ∈ ({C} : Finset (Finset V)), x ∈ H) = C := by
      ext x; simp
    have h2 : univ.filter (fun x => ∃ H ∈ ({C} : Finset (Finset V)), x ∈ H) = C := by
      ext x; simp
    rw [h1, h2, (hF C (by simp)).card_eq]; omega
  | cons C F hC hne ih =>
    have hF' : ∀ H ∈ F, G.IsNClique N H := fun H hH => hF H (by simp [hH])
    have hCc : G.IsNClique N C := hF C (by simp)
    have ih' := ih hF'
    set A := univ.filter (fun x => ∀ H ∈ F, x ∈ H) with hA
    set B := univ.filter (fun x => ∃ H ∈ F, x ∈ H) with hB
    have h1 : univ.filter (fun x => ∀ H ∈ cons C F hC, x ∈ H) = C ∩ A := by
      ext x; simp [hA]
    have h2 : univ.filter (fun x => ∃ H ∈ cons C F hC, x ∈ H) = C ∪ B := by
      ext x; simp [hB]
    rw [h1, h2]
    obtain ⟨H0, hH0⟩ := hne
    have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      simp only [hA, hB, mem_filter, mem_univ, true_and] at hx hy
      obtain ⟨H, hH, hyH⟩ := hy
      exact (hF' H hH).isClique (hx H hH) hyH hxy
    have hAA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      simp only [hA, mem_filter, mem_univ, true_and] at hx hy
      exact (hF' H0 hH0).isClique (hx H0 hH0) (hy H0 hH0) hxy
    have hS : G.IsClique ((A \ C ∪ C ∩ B : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [coe_union, coe_sdiff, coe_inter, Set.mem_union,
        Set.mem_sdiff, Set.mem_inter_iff, mem_coe] at hx hy
      rcases hx with ⟨hxA, _⟩ | ⟨hxC, hxB⟩ <;> rcases hy with ⟨hyA, _⟩ | ⟨hyC, hyB⟩
      · exact hAA x hxA y hyA hxy
      · exact hAB x hxA y hyB hxy
      · exact (hAB y hyA x hxB (Ne.symm hxy)).symm
      · exact hCc.isClique hxC hyC hxy
    have hcard := clique_card_le hf hS
    have hdisj : Disjoint (A \ C) (C ∩ B) := by
      rw [disjoint_left]
      intro x hx hx'
      exact (mem_sdiff.1 hx).2 (mem_inter.1 hx').1
    rw [card_union_of_disjoint hdisj] at hcard
    have e1 := card_union_add_card_inter C B
    have e2 := card_inter_add_card_sdiff A C
    have e3 : (C ∩ A).card = (A ∩ C).card := by rw [inter_comm]
    have e4 := hCc.card_eq
    omega

/-- The vertex map `Fin 2 × Fin N ≃ Fin (2 * N)`. -/
def e (N : ℕ) : Fin 2 × Fin N ≃ Fin (2 * N) := finProdFinEquiv

/-- `H i`: the bottom row except column `i`, plus the top vertex of column `i`. -/
def Hc (N : ℕ) (i : Fin N) : Finset (Fin (2 * N)) :=
  univ.image (fun k : Fin N => e N (if k = i then 1 else 0, k))

theorem mem_Hc {N : ℕ} (i : Fin N) (b : Fin 2) (k : Fin N) :
    e N (b, k) ∈ Hc N i ↔ b = (if k = i then 1 else 0) := by
  simp only [Hc, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k', hk'⟩
    have := (e N).injective hk'
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    subst h2; exact h1.symm
  · intro h; exact ⟨k, by rw [h]⟩

theorem card_Hc {N : ℕ} (i : Fin N) : (Hc N i).card = N := by
  unfold Hc
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro k k' h
  have := (e N).injective h
  simp only [Prod.mk.injEq] at this
  exact this.2

def Gc (N : ℕ) : SimpleGraph (Fin (2 * N)) :=
  SimpleGraph.fromRel (fun u v => ∃ i, u ∈ Hc N i ∧ v ∈ Hc N i)

def Fc (N : ℕ) : Finset (Finset (Fin (2 * N))) := univ.image (Hc N)

theorem other {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : ∃ j : Fin N, j ≠ k := by
  by_cases h : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩

theorem third {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
  have : (({i, j}ᶜ) : Finset (Fin N)).Nonempty := by
    rw [← card_pos, card_compl, Fintype.card_fin]
    have := card_le_two (a := i) (b := j)
    omega
  obtain ⟨k, hk⟩ := this
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hk
  exact ⟨k, hk⟩

theorem config {N : ℕ} (hN : 3 ≤ N) : Config N (2 * N) (Gc N) (Fc N) := by
  have hadj : ∀ i : Fin N, ∀ u ∈ Hc N i, ∀ v ∈ Hc N i, u ≠ v → (Gc N).Adj u v := by
    intro i u hu v hv huv
    simp only [Gc, SimpleGraph.fromRel_adj]
    exact ⟨huv, Or.inl ⟨i, hu, hv⟩⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨Hc N ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  · intro H hH
    simp only [Fc, mem_image, mem_univ, true_and] at hH
    obtain ⟨i, rfl⟩ := hH
    exact ⟨fun u hu v hv huv => hadj i u hu v hv huv, card_Hc i⟩
  · intro v
    obtain ⟨⟨b, k⟩, rfl⟩ := (e N).surjective v
    by_cases hb : b = 1
    · refine ⟨Hc N k, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [mem_Hc]; simp [hb]
    · obtain ⟨j, hj⟩ := other (by omega) k
      refine ⟨Hc N j, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [mem_Hc, if_neg (Ne.symm hj)]
      omega
  · intro u v h
    simp only [Gc, SimpleGraph.fromRel_adj] at h
    obtain ⟨_, ⟨i, hu, hv⟩ | ⟨i, hv, hu⟩⟩ := h
    · exact ⟨Hc N i, mem_image_of_mem _ (mem_univ _), hu, hv⟩
    · exact ⟨Hc N i, mem_image_of_mem _ (mem_univ _), hu, hv⟩
  · intro S hS
    have hcol : ∀ x ∈ S, ((e N).symm x).2 ∈ (univ : Finset (Fin N)) :=
      fun _ _ => mem_univ _
    have hlt : (univ : Finset (Fin N)).card < S.card := by
      rw [hS.card_eq, card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hcol
    have hA := hS.isClique hx hy hxy
    simp only [Gc, SimpleGraph.fromRel_adj] at hA
    apply hxy
    obtain ⟨⟨bx, kx⟩, rfl⟩ := (e N).surjective x
    obtain ⟨⟨by', ky⟩, rfl⟩ := (e N).surjective y
    simp only [Equiv.symm_apply_apply] at hc
    subst hc
    obtain ⟨_, ⟨i, hu, hv⟩ | ⟨i, hv, hu⟩⟩ := hA
    · rw [mem_Hc] at hu hv; rw [hu, hv]
    · rw [mem_Hc] at hu hv; rw [hu, hv]
  · intro H hH H' hH' hne
    simp only [Fc, mem_image, mem_univ, true_and] at hH hH'
    obtain ⟨i, rfl⟩ := hH
    obtain ⟨j, rfl⟩ := hH'
    obtain ⟨k, hki, hkj⟩ := third hN i j
    refine ⟨e N (0, k), mem_inter.2 ⟨?_, ?_⟩⟩
    · rw [mem_Hc, if_neg hki]
    · rw [mem_Hc, if_neg hkj]
  · rintro ⟨v, hv⟩
    obtain ⟨⟨b, k⟩, rfl⟩ := (e N).surjective v
    by_cases hb : b = 1
    · obtain ⟨j, hj⟩ := other (by omega) k
      have := hv (Hc N j) (mem_image_of_mem _ (mem_univ _))
      rw [mem_Hc, if_neg (Ne.symm hj)] at this
      rw [hb] at this; exact absurd this (by decide)
    · have := hv (Hc N k) (mem_image_of_mem _ (mem_univ _))
      rw [mem_Hc, if_pos rfl] at this
      exact hb this

end OMA.P_mo_142960

theorem OMA.solution : type_of% @OMA.S_mo_142960.main := by
  intro N hN
  refine ⟨⟨OMA.P_mo_142960.Gc N, OMA.P_mo_142960.Fc N, OMA.P_mo_142960.config hN⟩, ?_⟩
  rintro n ⟨G, F, hne, hF, ⟨hv, _⟩, hf, _, hnc⟩
  have h := OMA.P_mo_142960.hajnal hf F hne hF
  have h1 : univ.filter (fun x => ∀ H ∈ F, x ∈ H) = ∅ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    exact fun hx => hnc ⟨x, hx⟩
  have h2 := card_le_univ (univ.filter (fun x => ∃ H ∈ F, x ∈ H))
  rw [h1, card_empty] at h
  rw [Fintype.card_fin] at h2
  omega

