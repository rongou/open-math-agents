import OMAReductions.R_mo_257045_R2

/-!
# Step H1 of reduction mo-257045.R2: cages of girth 3 or 4 are Hamiltonian

Credit: @bigdegenenergy (proof of this step). Problem source: MathOverflow 257045
(statement credit @jarrettbranch).

For `g = 3` the cage has `ν + 1` vertices (complete graph `K_{ν+1}` witnesses minimality) and is
therefore complete. For `g = 4` the cage has `2ν` vertices (a parity graph `K_{ν,ν}` witnesses
minimality) and is complete bipartite between the neighbourhoods of two adjacent vertices.
In both cases we embed the cycle graph on all vertices.
-/

namespace OMA.P_mo_257045_R2_H1

open SimpleGraph

theorem ham_of_copy {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (hf : Function.Injective f) (hadj : ∀ a b, (cycleGraph n).Adj a b → G.Adj (f a) (f b)) :
    G.IsHamiltonian := by
  intro _
  have hc : cycleGraph n ⊑ G := ⟨⟨⟨f, fun h => hadj _ _ h⟩, hf⟩⟩
  obtain ⟨v, p, hp, hl⟩ := (cycleGraph_isContained_iff (by omega)).mp hc
  exact ⟨v, p, (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr
    ⟨hp, by simp [hl]⟩⟩

theorem girth_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.girth ≤ 3 := by
  have h1 := G.ne_of_adj hab
  have h2 := G.ne_of_adj hbc
  have h3 := G.ne_of_adj hca
  have hc : cycleGraph 3 ⊑ G := by
    refine ⟨⟨⟨![a, b, c], ?_⟩, ?_⟩⟩
    · intro i j h
      have hij : i ≠ j := (cycleGraph 3).ne_of_adj h
      fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hbc.symm, hca.symm]
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h1, Ne.symm h2, Ne.symm h3]
  obtain ⟨v, p, hp, hl⟩ := (cycleGraph_isContained_iff (by norm_num)).mp hc
  have := girth_le_length hp
  omega

def par (m : ℕ) : SimpleGraph (Fin m) where
  Adj a b := a.val % 2 ≠ b.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (m : ℕ) : DecidableRel (par m).Adj :=
  fun a b => decidable_of_iff (a.val % 2 ≠ b.val % 2) Iff.rfl

theorem par_reg (ν : ℕ) : (par (2 * ν)).IsRegularOfDegree ν := by
  intro a
  rw [← card_neighborFinset_eq_degree]
  have : (par (2 * ν)).neighborFinset a = (Finset.univ : Finset (Fin ν)).image
      (fun j => (⟨2 * j.val + (1 - a.val % 2), by have := j.isLt; omega⟩ : Fin (2 * ν))) := by
    ext b
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h' : a.val % 2 ≠ b.val % 2 := h
      refine ⟨⟨b.val / 2, by have := b.isLt; omega⟩, ?_⟩
      apply Fin.ext
      show 2 * (b.val / 2) + (1 - a.val % 2) = b.val
      omega
    · rintro ⟨j, rfl⟩
      show a.val % 2 ≠ (2 * j.val + (1 - a.val % 2)) % 2
      omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have := congrArg Fin.val h
    simp only at this
    apply Fin.ext
    omega

theorem par_walk {m : ℕ} {u v : Fin m} (p : (par m).Walk u v) :
    (p.length + u.val + v.val) % 2 = 0 := by
  induction p with
  | nil => simp; omega
  | cons h p ih =>
    have h' := h
    change _ % 2 ≠ _ % 2 at h'
    simp only [Walk.length_cons]
    omega

theorem par_girth (ν : ℕ) (hν : 2 ≤ ν) : (par (2 * ν)).girth = 4 := by
  have key : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → i.val % 2 ≠ j.val % 2 := by decide
  have hc : cycleGraph 4 ⊑ par (2 * ν) := by
    refine ⟨⟨⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, ?_⟩, ?_⟩⟩
    · intro i j h
      exact key i j h
    · intro i j h
      have := congrArg Fin.val h
      exact Fin.ext this
  obtain ⟨v, p, hp, hl⟩ := (cycleGraph_isContained_iff (by norm_num)).mp hc
  have hle := girth_le_length hp
  have hna : ¬ (par (2 * ν)).IsAcyclic := fun h => h p hp
  have h3 := three_le_girth hna
  obtain ⟨a, w, _, hw⟩ := exists_girth_eq_length.mpr hna
  have := par_walk w
  omega

theorem cyc_par {m : ℕ} (hm : m % 2 = 0) (a b : Fin m) (h : (cycleGraph m).Adj a b) :
    a.val % 2 ≠ b.val % 2 := by
  rw [cycleGraph_adj'] at h
  have ha := a.isLt
  have hb := b.isLt
  rcases h with h | h
  · rcases le_or_gt b a with hle | hlt
    · rw [Fin.coe_sub_iff_le.mpr hle] at h; omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      have : a.val < b.val := hlt
      omega
  · rcases le_or_gt a b with hle | hlt
    · rw [Fin.coe_sub_iff_le.mpr hle] at h; omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      have : b.val < a.val := hlt
      omega

end OMA.P_mo_257045_R2_H1

open SimpleGraph OMA.P_mo_257045_R2_H1 in
theorem OMA.solution : OMA.R_mo_257045_R2.H1 := by
  intro ν g n hν hg3 hg4 G hG
  obtain ⟨⟨inst, hreg, hgirth⟩, hmin⟩ := hG
  have hnot : ¬ G.IsAcyclic := fun h => by rw [girth_eq_zero.mpr h] at hgirth; omega
  obtain ⟨u, -, -, -⟩ := exists_girth_eq_length.mpr hnot
  have hdeg : ∀ x, G.degree x = ν := fun x => hreg.degree_eq x
  have hcardN : ∀ x, (G.neighborFinset x).card = ν := fun x => by
    rw [card_neighborFinset_eq_degree]; exact hdeg x
  rcases (show g = 3 ∨ g = 4 by omega) with rfl | rfl
  · -- girth 3: complete graph
    have hn1 : ν + 1 ≤ n := by
      have := G.degree_lt_card_verts u
      rw [hdeg u, Fintype.card_fin] at this
      omega
    have hn2 : n ≤ ν + 1 := by
      by_contra hcon
      apply hmin (ν + 1) (by omega) ⊤
      refine ⟨inferInstance, ?_, ?_⟩
      · have := IsRegularOfDegree.top (V := Fin (ν + 1))
        simp only [Fintype.card_fin, Nat.add_sub_cancel] at this
        convert this
      · apply girth_top
        rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        exact_mod_cast (show 3 ≤ ν + 1 by omega)
    have hall : ∀ a b : Fin n, a ≠ b → G.Adj a b := by
      intro a b hab
      have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := by
        intro x hx
        rw [mem_neighborFinset] at hx
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hx).symm, Finset.mem_univ _⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          hcardN a]
        omega)
      have : b ∈ G.neighborFinset a := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
      exact (mem_neighborFinset _ _ _).mp this
    exact ham_of_copy (by omega) G id Function.injective_id
      (fun a b h => hall a b ((cycleGraph n).ne_of_adj h))
  · -- girth 4: complete bipartite graph
    have htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → G.Adj c a → False := by
      intro a b c h1 h2 h3
      have := girth_le_three G a b c h1 h2 h3
      omega
    obtain ⟨v, huv⟩ := (degree_pos_iff_exists_adj (G := G) (v := u)).mp (by rw [hdeg u]; omega)
    set A := G.neighborFinset v with hAdef
    set B := G.neighborFinset u with hBdef
    have hA : A.card = ν := hcardN v
    have hB : B.card = ν := hcardN u
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [hAdef, mem_neighborFinset] at hxA
      rw [hBdef, mem_neighborFinset] at hxB
      exact htri u v x huv hxA hxB.symm
    have hcardU : (A ∪ B).card = 2 * ν := by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hn1 : 2 * ν ≤ n := by
      have := Finset.card_le_univ (A ∪ B)
      rw [Fintype.card_fin] at this
      omega
    have hn2 : n ≤ 2 * ν := by
      by_contra hcon
      exact hmin (2 * ν) (by omega) (par (2 * ν))
        ⟨inferInstance, par_reg ν, par_girth ν (by omega)⟩
    have hU : A ∪ B = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hmemAB : ∀ x, x ∉ A → x ∈ B := by
      intro x hx
      have : x ∈ A ∪ B := by rw [hU]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hx
      · exact h
    have hbip : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
      intro a ha b hb
      have hsub : G.neighborFinset a ⊆ B := by
        intro x hx
        apply hmemAB
        intro hxA
        rw [mem_neighborFinset] at hx
        rw [hAdef, mem_neighborFinset] at hxA ha
        exact htri v a x ha hx hxA.symm
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hB, hcardN a])
      rw [← heq] at hb
      exact (mem_neighborFinset _ _ _).mp hb
    let f : Fin n → Fin n := fun i =>
      if i.val % 2 = 0 then A.orderEmbOfFin hA ⟨i.val / 2, by have := i.isLt; omega⟩
      else B.orderEmbOfFin hB ⟨i.val / 2, by have := i.isLt; omega⟩
    have hfA : ∀ i : Fin n, i.val % 2 = 0 → f i ∈ A := by
      intro i hi
      simp only [f, if_pos hi]
      exact Finset.orderEmbOfFin_mem _ _ _
    have hfB : ∀ i : Fin n, i.val % 2 ≠ 0 → f i ∈ B := by
      intro i hi
      simp only [f, if_neg hi]
      exact Finset.orderEmbOfFin_mem _ _ _
    have hinj : Function.Injective f := by
      intro i j h
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · simp only [f, if_pos hi, if_pos hj] at h
        have := congrArg Fin.val ((A.orderEmbOfFin hA).injective h)
        simp only at this
        apply Fin.ext; omega
      · exact absurd (h ▸ hfA i hi) (Finset.disjoint_left.mp hdisj |> fun d hx => d hx (hfB j hj))
      · exact absurd (h ▸ hfB i hi) (fun hx => Finset.disjoint_left.mp hdisj (hfA j hj) hx)
      · simp only [f, if_neg hi, if_neg hj] at h
        have := congrArg Fin.val ((B.orderEmbOfFin hB).injective h)
        simp only at this
        apply Fin.ext; omega
    refine ham_of_copy (by omega) G f hinj ?_
    intro a b h
    have hp := cyc_par (by omega) a b h
    by_cases ha : a.val % 2 = 0
    · exact hbip _ (hfA a ha) _ (hfB b (by omega))
    · exact (hbip _ (hfA b (by omega)) _ (hfB a ha)).symm
