import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1

/-!
# Chromatic symmetric invariants, infinite tree families, and complete `3 ≤ |V| ≤ 7` resolution

Reduction `opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H1.R1` of step `H1`
(`3 ≤ |V| ≤ 29`) of Stanley's tree conjecture.

Proves unconditionally:
1. **Independence-polynomial invariance**: evaluating `chromSymCoeff` at
   `k • e₀ + ∑_{i < n - k} e_{i + 1}` yields `(n - k)! * indepCount T k`, establishing
   `indepCount T k = indepCount T' k` for every `k`.
2. **Bipartition-size invariance**: uniqueness of 2-colorings on connected bipartite trees
   implies equal bipartition cardinalities `{|A|, |B|} = {|A'|, |B'|}`.
3. **2-path / degree-square sum invariance**: exact 3-subset double counting on triangle-free
   trees yields `indepCount T 3 + (n - 1) * (n - 2) = C(n, 3) + ∑ v, C(deg v, 2)`, establishing
   `∑ v, C(deg v, 2) = ∑ w, C(deg w, 2)`.
4. **Infinite tree families (all `n ≥ 3`)**:
   - All **stars** `K_{1, n-1}` (`min |A| |B| = 1`).
   - All **paths** `P_n` (`∑ C(deg v, 2) = n - 2 ↔ ∀ v, deg v ≤ 2`).
   - All **double stars** `S(a, b)` (all diameter-3 trees, characterized as the unique equality
     case of the bipartite convexity bound `∑ C(deg v, 2) ≤ C(|A|, 2) + C(|B|, 2)`).
5. **Complete `3 ≤ |V| ≤ 7` classification**: all 23 non-isomorphic trees on `3 ≤ |V| ≤ 7`
   vertices are resolved directly via `(bipartition, ∑ C(deg, 2), indepCount 4)`.

Splits the remaining non-star, non-path, non-double-star trees (`8 ≤ |V| ≤ 29`) into:
* `H1`: `8 ≤ |V| ≤ 15` (with proved invariants attached).
* `H2`: `16 ≤ |V| ≤ 29` (with proved invariants attached).
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
open scoped Classical

/-! ## Section 1: Chromatic symmetric invariants -/

private lemma indep_count_formula {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    let n := Fintype.card V
    let d : ℕ →₀ ℕ := Finsupp.single 0 k +
      Finset.sum (Finset.range (n - k)) (fun i => Finsupp.single (i + 1) 1)
    chromSymCoeff G d =
      Nat.factorial (n - k) *
        (Finset.univ.filter fun I : Finset V =>
          I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v).card := by
  classical
  intro n d
  have hd_zero : d 0 = k := by
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    have h0 : ∑ x ∈ Finset.range (n - k), (if x + 1 = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp
    omega
  have hd_succ : ∀ m : ℕ, d (m + 1) = if m < n - k then 1 else 0 := by
    intro m
    simp only [d, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, show (0 : ℕ) ≠ m + 1 by omega, ↓reduceIte, zero_add]
    by_cases hm : m < n - k
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnm; exact absurd (Finset.mem_range.mpr hm) hnm
    · rw [if_neg hm, Finset.sum_eq_zero]
      intro b hb
      have hbn : b < n - k := Finset.mem_range.mp hb
      simp [show b ≠ m by omega]
  have hd_gt : ∀ j : ℕ, n - k < j → d j = 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ m =>
      rw [hd_succ, if_neg (by omega)]
  let S : Set (V → ℕ) :=
    {f : V → ℕ | (∀ u v, G.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}
  have hS_fin : S.Finite := by
    have hbox : (Set.pi Set.univ fun _ : V => Set.Iio (n - k + 1)).Finite :=
      Set.Finite.pi fun _ => Set.finite_lt_nat _
    refine hbox.subset ?_
    rintro f ⟨_, hf⟩ v _
    change f v < n - k + 1
    by_contra hge
    have hdj : d (f v) = 0 := hd_gt (f v) (by omega)
    have hc := hf (f v)
    rw [hdj, Finset.card_eq_zero] at hc
    have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty v hmem
  let Inds : Finset (Finset V) :=
    Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  let e : ↥S ≃ Σ I : ↥Inds, (↥(I.1ᶜ) ≃ Fin (n - k)) :=
    { toFun := fun ⟨f, hf_prop, hf_cnt⟩ =>
        let I : Finset V := Finset.univ.filter fun v => f v = 0
        have hI_card : I.card = k := (hf_cnt 0).trans hd_zero
        have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := fun u hu v hv hadj =>
          hf_prop u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        have hI_mem : I ∈ Inds := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI_card, hI_ind⟩
        have hlt : ∀ v : ↥(Iᶜ), f v.1 - 1 < n - k := by
          intro ⟨v, hv⟩
          have hv0 : f v ≠ 0 := by simpa [I] using Finset.mem_compl.mp hv
          by_contra hge
          dsimp only at hge
          have hdj : d (f v) = 0 := hd_gt (f v) (by omega)
          have hc := hf_cnt (f v)
          rw [hdj, Finset.card_eq_zero] at hc
          have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
          rw [hc] at hmem
          exact Finset.notMem_empty v hmem
        have hinj : Function.Injective (fun v : ↥(Iᶜ) => (⟨f v.1 - 1, hlt v⟩ : Fin (n - k))) := by
          intro ⟨u, hu⟩ ⟨v, hv⟩ hEq
          have hu0 : f u ≠ 0 := by simpa [I] using Finset.mem_compl.mp hu
          have hv0 : f v ≠ 0 := by simpa [I] using Finset.mem_compl.mp hv
          have hfuv : f u = f v := by
            have := congrArg Fin.val hEq
            dsimp at this; omega
          have hcard1 : (Finset.univ.filter fun x => f x = f u).card = 1 := by
            rw [hf_cnt (f u)]
            cases hfu : f u with
            | zero => exact absurd hfu hu0
            | succ m =>
              rw [hd_succ, if_pos]
              have := hlt ⟨u, hu⟩
              dsimp at this; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hum : u ∈ ({w} : Finset V) := hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
          have hvm : v ∈ ({w} : Finset V) := hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfuv.symm⟩
          exact Subtype.ext ((Finset.mem_singleton.mp hum).trans (Finset.mem_singleton.mp hvm).symm)
        have hcard_eq : Fintype.card ↥(Iᶜ) = Fintype.card (Fin (n - k)) := by
          rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI_card]
        ⟨⟨I, hI_mem⟩, Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩)⟩
      invFun := fun ⟨⟨I, hI_mem⟩, σ⟩ =>
        have hI_prop := (Finset.mem_filter.mp hI_mem).2
        ⟨fun v => if hv : v ∈ I then 0 else (σ ⟨v, Finset.mem_compl.mpr hv⟩).1 + 1, by
          constructor
          · intro u v huv
            by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
            · exact absurd huv (hI_prop.2 u hu v hv)
            · simp [hu, hv]
            · simp [hu, hv]
            · simp only [hu, hv, ↓reduceDIte, ne_eq, Nat.add_right_cancel_iff]
              intro hEq
              have hsub : (⟨u, Finset.mem_compl.mpr hu⟩ : ↥(Iᶜ)) = ⟨v, Finset.mem_compl.mpr hv⟩ :=
                σ.injective (Fin.ext hEq)
              exact G.ne_of_adj huv (congrArg Subtype.val hsub)
          · intro i
            cases i with
            | zero =>
              rw [hd_zero]
              have hfilt : (Finset.univ.filter fun v : V =>
                  (if hv : v ∈ I then 0 else (σ ⟨v, Finset.mem_compl.mpr hv⟩).1 + 1) = 0) = I := by
                ext v; by_cases hv : v ∈ I <;> simp [hv]
              rw [hfilt, hI_prop.1]
            | succ m =>
              rw [hd_succ]
              by_cases hm : m < n - k
              · rw [if_pos hm]
                let v₀ : ↥(Iᶜ) := σ.symm ⟨m, hm⟩
                have hfilt : (Finset.univ.filter fun v : V =>
                    (if hv : v ∈ I then 0 else (σ ⟨v, Finset.mem_compl.mpr hv⟩).1 + 1) = m + 1) = {v₀.1} := by
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  by_cases hv : v ∈ I
                  · simp only [hv, ↓reduceDIte, (Nat.succ_ne_zero m).symm, false_iff]
                    intro heq; exact Finset.mem_compl.mp v₀.2 (heq ▸ hv)
                  · simp only [hv, ↓reduceDIte, Nat.add_right_cancel_iff]
                    constructor
                    · intro hEq
                      have h1 : σ ⟨v, Finset.mem_compl.mpr hv⟩ = ⟨m, hm⟩ := Fin.ext hEq
                      have h2 : (⟨v, Finset.mem_compl.mpr hv⟩ : ↥(Iᶜ)) = v₀ := by
                        dsimp [v₀]; rw [← h1, σ.symm_apply_apply]
                      exact congrArg Subtype.val h2
                    · intro hEq
                      have h1 : (⟨v, Finset.mem_compl.mpr hv⟩ : ↥(Iᶜ)) = v₀ := Subtype.ext hEq
                      rw [h1]; simp [v₀]
                rw [hfilt, Finset.card_singleton]
              · rw [if_neg hm, Finset.card_eq_zero]
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                by_cases hv : v ∈ I
                · simp [hv]
                · simp only [hv, ↓reduceDIte, Nat.add_right_cancel_iff]
                  intro hEq
                  exact hm (hEq ▸ (σ ⟨v, Finset.mem_compl.mpr hv⟩).isLt)⟩
      left_inv := fun ⟨f, hf_prop, hf_cnt⟩ => by
        apply Subtype.ext; funext v
        by_cases hv : f v = 0
        · simp [hv]
        · have hvmem : v ∉ Finset.univ.filter (fun x : V => f x = 0) := by simp [hv]
          simp only [hvmem, ↓reduceDIte, Equiv.ofBijective_apply]
          omega
      right_inv := fun ⟨⟨I, hI_mem⟩, σ⟩ => by
        have hfilt : (Finset.univ.filter fun v : V =>
            (if hv : v ∈ I then 0 else (σ ⟨v, Finset.mem_compl.mpr hv⟩).1 + 1) = 0) = I := by
          ext v; by_cases hv : v ∈ I <;> simp [hv]
        have hsig : ∀ {J : ↥Inds} (hJI : J = ⟨I, hI_mem⟩) (τ : ↥(J.1ᶜ) ≃ Fin (n - k)),
            (∀ (v : V) (hvJ : v ∈ J.1ᶜ) (hvI : v ∈ Iᶜ), τ ⟨v, hvJ⟩ = σ ⟨v, hvI⟩) →
            (⟨J, τ⟩ : Σ K : ↥Inds, (↥(K.1ᶜ) ≃ Fin (n - k))) = ⟨⟨I, hI_mem⟩, σ⟩ := by
          intro J hJI τ hτ
          subst hJI
          refine congrArg (Sigma.mk _) ?_
          ext ⟨v, hv⟩
          exact congrArg Fin.val (hτ v hv hv)
        refine hsig (Subtype.ext hfilt) _ fun v hvJ hvI => ?_
        have hv : v ∉ I := Finset.mem_compl.mp hvI
        apply Fin.ext
        simp [hv] }
  change S.ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  have hsum : ∑ I : ↥Inds, Nat.card (↥(I.1ᶜ) ≃ Fin (n - k)) =
      ∑ _I : ↥Inds, Nat.factorial (n - k) := by
    refine Finset.sum_congr rfl fun ⟨I, hI_mem⟩ _ => ?_
    have hI_card : I.card = k := (Finset.mem_filter.mp hI_mem).2.1
    have hc : Fintype.card ↥(Iᶜ) = n - k := by
      rw [Fintype.card_coe, Finset.card_compl, hI_card]
    let eqv : ↥(Iᶜ) ≃ Fin (n - k) := Fintype.equivFinOfCardEq hc
    have hbij : (↥(Iᶜ) ≃ Fin (n - k)) ≃ Equiv.Perm (Fin (n - k)) :=
      { toFun := fun τ => eqv.symm.trans τ
        invFun := fun π => eqv.trans π
        left_inv := fun τ => by ext x; simp
        right_inv := fun π => by ext x; simp }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma indep_count_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) (k : ℕ) :
    (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card := by
  by_cases hk : k ≤ Fintype.card V
  · have hT := indep_count_formula T k hk
    have hT' := indep_count_formula T' k (hcard ▸ hk)
    rw [← hcard] at hT'
    have hEq := hcoeff (Finsupp.single 0 k +
      Finset.sum (Finset.range (Fintype.card V - k)) (fun i => Finsupp.single (i + 1) 1))
    rw [hT, hT'] at hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hEq
  · have h1 : (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v) = ∅ := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hIk, _⟩; have := I.card_le_univ; omega
    have h2 : (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v) = ∅ := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hIk, _⟩; have := I.card_le_univ; omega
    rw [h1, h2]; simp

private lemma two_coloring_unique_of_connected {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring (Fin 2)) (f : V → ℕ)
    (hf : ∀ u v, G.Adj u v → f u ≠ f v) (h01 : ∀ v, f v = 0 ∨ f v = 1) :
    (∀ v, f v = (c v).1) ∨ (∀ v, f v = 1 - (c v).1) := by
  obtain ⟨r⟩ := hconn.nonempty
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      (f u = (c u).1 → f v = (c v).1) ∧ (f u = 1 - (c u).1 → f v = 1 - (c v).1) := by
    intro u v p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b _ hadj _ ih =>
      have hc : (c a).1 ≠ (c b).1 := fun h => c.valid hadj (Fin.ext h)
      have ha : (c a).1 < 2 := (c a).isLt
      have hb : (c b).1 < 2 := (c b).isLt
      have hfab : f a ≠ f b := hf a b hadj
      have hfa := h01 a
      have hfb := h01 b
      constructor
      · intro h; exact ih.1 (by omega)
      · intro h; exact ih.2 (by omega)
  have hcr : (c r).1 < 2 := (c r).isLt
  rcases h01 r with hr | hr
  · by_cases h0 : (c r).1 = 0
    · left; intro v; obtain ⟨p⟩ := hconn r v; exact (hwalk p).1 (by omega)
    · right; intro v; obtain ⟨p⟩ := hconn r v; exact (hwalk p).2 (by omega)
  · by_cases h1 : (c r).1 = 1
    · left; intro v; obtain ⟨p⟩ := hconn r v; exact (hwalk p).1 (by omega)
    · right; intro v; obtain ⟨p⟩ := hconn r v; exact (hwalk p).2 (by omega)

private lemma bipartition_exists_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) :
    ∃ (A B : Finset V) (A' B' : Finset W),
      Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v) ∧
      Disjoint A' B' ∧ A' ∪ B' = Finset.univ ∧
      (∀ u ∈ A', ∀ v ∈ A', ¬ T'.Adj u v) ∧ (∀ u ∈ B', ∀ v ∈ B', ¬ T'.Adj u v) ∧
      A.card = A'.card ∧ B.card = B'.card ∧ A.card ≤ B.card := by
  classical
  obtain ⟨cT⟩ := hT.isBipartite
  obtain ⟨cT'⟩ := hT'.isBipartite
  let A₀ : Finset V := Finset.univ.filter fun v => (cT v).1 = 0
  let B₀ : Finset V := Finset.univ.filter fun v => (cT v).1 = 1
  let A₀' : Finset W := Finset.univ.filter fun w => (cT' w).1 = 0
  let B₀' : Finset W := Finset.univ.filter fun w => (cT' w).1 = 1
  have hAB_disj : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hAB_univ : A₀ ∪ B₀ = Finset.univ := by
    ext v; simp only [A₀, B₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := (cT v).isLt; omega
  have hAB'_disj : Disjoint A₀' B₀' := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hAB'_univ : A₀' ∪ B₀' = Finset.univ := by
    ext w; simp only [A₀', B₀', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := (cT' w).isLt; omega
  have hA₀_ind : ∀ u ∈ A₀, ∀ v ∈ A₀, ¬ T.Adj u v := fun u hu v hv hadj =>
    cT.valid hadj (Fin.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  have hB₀_ind : ∀ u ∈ B₀, ∀ v ∈ B₀, ¬ T.Adj u v := fun u hu v hv hadj =>
    cT.valid hadj (Fin.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  have hA₀'_ind : ∀ u ∈ A₀', ∀ v ∈ A₀', ¬ T'.Adj u v := fun u hu v hv hadj =>
    cT'.valid hadj (Fin.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  have hB₀'_ind : ∀ u ∈ B₀', ∀ v ∈ B₀', ¬ T'.Adj u v := fun u hu v hv hadj =>
    cT'.valid hadj (Fin.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  -- Evaluate chromSymCoeff at d = A₀.card • e₀ + B₀.card • e₁
  let d : ℕ →₀ ℕ := Finsupp.single 0 A₀.card + Finsupp.single 1 B₀.card
  have hd0 : d 0 = A₀.card := by simp [d]
  have hd1 : d 1 = B₀.card := by simp [d]
  have hd_ge2 : ∀ i : ℕ, 2 ≤ i → d i = 0 := by
    intro i hi; simp [d, show (0 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ i by omega]
  have hfin : ({f : V → ℕ | (∀ u v, T.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}).Finite := by
    refine (Set.Finite.pi fun _ : V => Set.finite_lt_nat 2).subset ?_
    rintro f ⟨_, hf⟩ v _
    change f v < 2
    by_contra hge
    have hc := hf (f v)
    rw [hd_ge2 (f v) (by omega), Finset.card_eq_zero] at hc
    have hm : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc] at hm; exact Finset.notMem_empty v hm
  have hpos : 0 < chromSymCoeff T d := by
    rw [chromSymCoeff, Set.ncard_pos hfin]
    refine ⟨fun v => (cT v).1, fun u v huv hEq => cT.valid huv (Fin.ext hEq), fun i => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [hd0]
    · by_cases hi1 : i = 1
      · subst hi1; rw [hd1]
      · rw [hd_ge2 i (by omega), Finset.card_eq_zero]
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := (cT v).isLt; omega
  rw [hcoeff d, chromSymCoeff] at hpos
  obtain ⟨f', hf'_prop, hf'_cnt⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hf'_01 : ∀ w : W, f' w = 0 ∨ f' w = 1 := by
    intro w
    by_contra h
    have hge : 2 ≤ f' w := by omega
    have hc := hf'_cnt (f' w)
    rw [hd_ge2 (f' w) hge, Finset.card_eq_zero] at hc
    have hm : w ∈ Finset.univ.filter (fun x => f' x = f' w) := by simp
    rw [hc] at hm; exact Finset.notMem_empty w hm
  have hcards : (A₀.card = A₀'.card ∧ B₀.card = B₀'.card) ∨
      (A₀.card = B₀'.card ∧ B₀.card = A₀'.card) := by
    rcases two_coloring_unique_of_connected hT'.connected cT' f' hf'_prop hf'_01 with hsame | hflip
    · left
      have h0 := hf'_cnt 0; rw [hd0] at h0
      have h1 := hf'_cnt 1; rw [hd1] at h1
      have hf0 : (Finset.univ.filter fun w => f' w = 0) = A₀' := by ext w; simp [A₀', hsame w]
      have hf1 : (Finset.univ.filter fun w => f' w = 1) = B₀' := by ext w; simp [B₀', hsame w]
      rw [hf0] at h0; rw [hf1] at h1; exact ⟨h0.symm, h1.symm⟩
    · right
      have h0 := hf'_cnt 0; rw [hd0] at h0
      have h1 := hf'_cnt 1; rw [hd1] at h1
      have hf0 : (Finset.univ.filter fun w => f' w = 0) = B₀' := by
        ext w; simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and, hflip w]
        have := (cT' w).isLt; omega
      have hf1 : (Finset.univ.filter fun w => f' w = 1) = A₀' := by
        ext w; simp only [A₀', Finset.mem_filter, Finset.mem_univ, true_and, hflip w]
        have := (cT' w).isLt; omega
      rw [hf0] at h0; rw [hf1] at h1; exact ⟨h0.symm, h1.symm⟩
  rcases le_total A₀.card B₀.card with hle | hge
  · rcases hcards with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨A₀, B₀, A₀', B₀', hAB_disj, hAB_univ, hA₀_ind, hB₀_ind,
        hAB'_disj, hAB'_univ, hA₀'_ind, hB₀'_ind, ha, hb, hle⟩
    · exact ⟨A₀, B₀, B₀', A₀', hAB_disj, hAB_univ, hA₀_ind, hB₀_ind,
        hAB'_disj.symm, Finset.union_comm A₀' B₀' ▸ hAB'_univ, hB₀'_ind, hA₀'_ind, ha, hb, hle⟩
  · rcases hcards with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨B₀, A₀, B₀', A₀', hAB_disj.symm, Finset.union_comm A₀ B₀ ▸ hAB_univ, hB₀_ind, hA₀_ind,
        hAB'_disj.symm, Finset.union_comm A₀' B₀' ▸ hAB'_univ, hB₀'_ind, hA₀'_ind, hb, ha, hge⟩
    · exact ⟨B₀, A₀, A₀', B₀', hAB_disj.symm, Finset.union_comm A₀ B₀ ▸ hAB_univ, hB₀_ind, hA₀_ind,
        hAB'_disj, hAB'_univ, hA₀'_ind, hB₀'_ind, hb, ha, hge⟩

private lemma tree_triangle_free {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hvw : T.Adj v w) : ¬ T.Adj u w := by
  intro huw
  have h1 : u ≠ v := T.ne_of_adj huv
  have h2 : v ≠ w := T.ne_of_adj hvw
  have h3 : u ≠ w := T.ne_of_adj huw
  let p : T.Walk u u := SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons huw.symm SimpleGraph.Walk.nil))
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [p], by simp [p, h2, h3.symm, h1.symm]⟩
    rw [SimpleGraph.Walk.isTrail_def]
    simp [p, h1, h2, h3, h1.symm, h3.symm]
  exact hT.isAcyclic p hcyc

private lemma tree_indep3_identity {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    let n := Fintype.card V
    (Finset.univ.filter fun I : Finset V => I.card = 3 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card +
      (n - 1) * (n - 2) =
      Nat.choose n 3 + ∑ v : V, Nat.choose (T.degree v) 2 := by
  classical
  intro n
  have hedge_card : T.edgeFinset.card = n - 1 := by
    have := hT.card_edgeFinset; omega
  let Tri : Finset (Finset V) := Finset.powersetCard 3 Finset.univ
  have hTri_card : Tri.card = Nat.choose n 3 := by
    simp [Tri, Finset.card_powersetCard, n]
  let edgeCnt : Finset V → ℕ := fun S =>
    (T.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S).card
  have hcnt_le2 : ∀ S ∈ Tri, edgeCnt S ≤ 2 := by
    intro S hS
    have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
    have hsub : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ⊆
        {s(a, b), s(a, c), s(b, c)} := by
      intro e he
      obtain ⟨heT, heS⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : T.Adj x y := (SimpleGraph.mem_edgeFinset.mp heT)
        have hne : x ≠ y := T.ne_of_adj hxy
        have hx : x = a ∨ x = b ∨ x = c := by simpa using heS x (by simp)
        have hy : y = a ∨ y = b ∨ y = c := by simpa using heS y (by simp)
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp [Sym2.eq_swap, hne] at hne ⊢
    by_contra hgt
    dsimp only [edgeCnt] at hgt
    have hcard3 : (T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V))).card = 3 := by
      have hle := Finset.card_le_card hsub
      have h3 : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    have hpair_card : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab, hac, hbc.symm]
      · simp [hab, hac, hbc, hab.symm]
    have heq : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) =
        {s(a, b), s(a, c), s(b, c)} := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hab_m : s(a, b) ∈ T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) := by rw [heq]; simp
    have hac_m : s(a, c) ∈ T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) := by rw [heq]; simp
    have hbc_m : s(b, c) ∈ T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) := by rw [heq]; simp
    have hab_adj : T.Adj a b := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hab_m).1
    have hac_adj : T.Adj a c := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hac_m).1
    have hbc_adj : T.Adj b c := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hbc_m).1
    exact tree_triangle_free hT hab_adj hbc_adj hac_adj
  let S0 := Tri.filter fun S => edgeCnt S = 0
  let S1 := Tri.filter fun S => edgeCnt S = 1
  let S2 := Tri.filter fun S => edgeCnt S = 2
  have hS0_eq : S0 = Finset.univ.filter fun I : Finset V =>
      I.card = 3 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v := by
    ext S
    simp only [S0, Tri, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_univ, edgeCnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨hSc, h0⟩
      refine ⟨hSc, fun u hu v hv hadj => ?_⟩
      have he : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      refine h0 he ?_
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rintro ⟨hSc, hind⟩
      refine ⟨hSc, ?_⟩
      intro e he hall
      induction e using Sym2.ind with
      | _ u v => exact hind u (hall u (by simp)) v (hall v (by simp)) (SimpleGraph.mem_edgeFinset.mp he)
  have hpart : Tri.card = S0.card + S1.card + S2.card := by
    have hu : Tri = S0 ∪ S1 ∪ S2 := by
      ext S; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hS
        have hle := hcnt_le2 S hS
        rcases (show edgeCnt S = 0 ∨ edgeCnt S = 1 ∨ edgeCnt S = 2 by omega) with h | h | h
        · exact Or.inl (Or.inl ⟨hS, h⟩)
        · exact Or.inl (Or.inr ⟨hS, h⟩)
        · exact Or.inr ⟨hS, h⟩
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have d01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have d02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
      Finset.card_union_of_disjoint d01]
  have hsum_edgeCnt : ∑ S ∈ Tri, edgeCnt S = S1.card + 2 * S2.card := by
    have hu : Tri = S0 ∪ S1 ∪ S2 := by
      ext S; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hS
        have hle := hcnt_le2 S hS
        rcases (show edgeCnt S = 0 ∨ edgeCnt S = 1 ∨ edgeCnt S = 2 by omega) with h | h | h
        · exact Or.inl (Or.inl ⟨hS, h⟩)
        · exact Or.inl (Or.inr ⟨hS, h⟩)
        · exact Or.inr ⟨hS, h⟩
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have d01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have d02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
      Finset.sum_union d01]
    have s0 : ∑ S ∈ S0, edgeCnt S = 0 := Finset.sum_eq_zero fun S hS => (Finset.mem_filter.mp hS).2
    have s1 : ∑ S ∈ S1, edgeCnt S = S1.card := by
      rw [Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2, Finset.sum_const, smul_eq_mul, mul_one]
    have s2 : ∑ S ∈ S2, edgeCnt S = 2 * S2.card := by
      rw [Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [s0, s1, s2, zero_add]
  have hdouble : ∑ S ∈ Tri, edgeCnt S = (n - 1) * (n - 2) := by
    have hswap : ∑ S ∈ Tri, edgeCnt S =
        ∑ e ∈ T.edgeFinset, (Tri.filter fun S => ∀ x ∈ e, x ∈ S).card := by
      simp only [edgeCnt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have heach : ∀ e ∈ T.edgeFinset, (Tri.filter fun S => ∀ x ∈ e, x ∈ S).card = n - 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have hcard_c : (Finset.univ \ ({u, v} : Finset V)).card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair huv]
        rw [← hcard_c]
        refine (Finset.card_bij (fun (w : V) _ => ({u, v, w} : Finset V)) ?_ ?_ ?_).symm
        · intro w hw
          have hwuv : w ≠ u ∧ w ≠ v := by simpa using Finset.mem_sdiff.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hwuv.2.symm]
            · simp [huv, hwuv.1.symm]
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hw1 : w₁ ≠ u ∧ w₁ ≠ v := by simpa using Finset.mem_sdiff.mp hw₁
          have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd rfl hw1.1
          · exact absurd rfl hw1.2
          · rfl
        · intro S hS
          obtain ⟨hSTri, hSuv⟩ := Finset.mem_filter.mp hS
          have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hSTri).2
          have huS : u ∈ S := hSuv u (by simp)
          have hvS : v ∈ S := hSuv v (by simp)
          have hsub : ({u, v} : Finset V) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hdiff : (S \ ({u, v} : Finset V)).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hScard, Finset.card_pair huv]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
          have hwS : w ∈ S \ ({u, v} : Finset V) := hw ▸ Finset.mem_singleton_self w
          obtain ⟨hwInS, hwNot⟩ := Finset.mem_sdiff.mp hwS
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNot⟩, ?_⟩
          ext x
          by_cases hxuv : x ∈ ({u, v} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢
            rcases hxuv with rfl | rfl <;> simp [huS, hvS]
          · have hiff : x ∈ S ↔ x = w := by
              have := Finset.mem_sdiff (s := S) (t := {u, v}) (a := x)
              rw [hw, Finset.mem_singleton] at this
              exact ⟨fun hxS => this.mpr ⟨hxS, hxuv⟩, fun hxw => hxw ▸ hwInS⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢
            push Not at hxuv
            simp [hxuv.1, hxuv.2, hiff]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hedge_card]
  have hS2_eq : S2.card = ∑ v : V, Nat.choose (T.degree v) 2 := by
    have hrhs : ∑ v : V, Nat.choose (T.degree v) 2 =
        (Finset.univ.sigma fun v : V => Finset.powersetCard 2 (T.neighborFinset v)).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hrhs]
    refine (Finset.card_bij (fun (p : Σ _ : V, Finset V) _ => insert p.1 p.2) ?_ ?_ ?_).symm
    · intro ⟨v, P⟩ hp
      have hP := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP.2
      have hvx : T.Adj v x := (SimpleGraph.mem_neighborFinset _ _ _).mp (hP.1 (by simp))
      have hvy : T.Adj v y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hP.1 (by simp))
      have hv_nx : v ≠ x := T.ne_of_adj hvx
      have hv_ny : v ≠ y := T.ne_of_adj hvy
      have hxy_nadj : ¬ T.Adj x y := fun hadj => tree_triangle_free hT hvx hadj hvy
      have hcard3 : (insert v ({x, y} : Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp [hv_nx, hv_ny]
      have hedge_set : T.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ insert v ({x, y} : Finset V)) =
          {s(v, x), s(v, y)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨hab, hall⟩
            have ha : a = v ∨ a = x ∨ a = y := by simpa using hall a (by simp)
            have hb : b = v ∨ b = x ∨ b = y := by simpa using hall b (by simp)
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd hab (T.loopless.irrefl _)
            · left; left; exact ⟨rfl, rfl⟩
            · right; left; exact ⟨rfl, rfl⟩
            · left; right; exact ⟨rfl, rfl⟩
            · exact absurd hab (T.loopless.irrefl _)
            · exact absurd hab hxy_nadj
            · right; right; exact ⟨rfl, rfl⟩
            · exact absurd hab.symm hxy_nadj
            · exact absurd hab (T.loopless.irrefl _)
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
            · refine ⟨hvx, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
            · refine ⟨hvx.symm, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
            · refine ⟨hvy, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
            · refine ⟨hvy.symm, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, ?_⟩
      change (T.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ insert v ({x, y} : Finset V))).card = 2
      rw [hedge_set, Finset.card_pair]
      simp [hxy, hv_ny]
    · intro ⟨v₁, P₁⟩ hp₁ ⟨v₂, P₂⟩ hp₂ hEq
      have hP1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2
      have hP2 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2
      have hv1_not : v₁ ∉ P₁ := fun hm => T.loopless.irrefl v₁ ((SimpleGraph.mem_neighborFinset _ _ _).mp (hP1.1 hm))
      have hv2_not : v₂ ∉ P₂ := fun hm => T.loopless.irrefl v₂ ((SimpleGraph.mem_neighborFinset _ _ _).mp (hP2.1 hm))
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hv2_P1 : v₂ ∈ P₁ := by
          have hm : v₂ ∈ insert v₁ P₁ := hEq ▸ Finset.mem_insert_self v₂ P₂
          exact (Finset.mem_insert.mp hm).resolve_left (Ne.symm hne)
        have hv12 : T.Adj v₁ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hP1.1 hv2_P1)
        obtain ⟨z, hzP1, hzv2⟩ : ∃ z ∈ P₁, z ≠ v₂ := by
          obtain ⟨a, b, hab, hP1ab⟩ := Finset.card_eq_two.mp hP1.2
          dsimp only at hP1ab
          rw [hP1ab] at hv2_P1 ⊢
          rcases Finset.mem_insert.mp hv2_P1 with rfl | hmem
          · exact ⟨b, by simp, hab.symm⟩
          · rw [Finset.mem_singleton] at hmem; subst hmem; exact ⟨a, by simp, hab⟩
        have hz_P2 : z ∈ P₂ := by
          have hm : z ∈ insert v₂ P₂ := hEq ▸ Finset.mem_insert_of_mem hzP1
          exact (Finset.mem_insert.mp hm).resolve_left hzv2
        have hv1z : T.Adj v₁ z := (SimpleGraph.mem_neighborFinset _ _ _).mp (hP1.1 hzP1)
        have hv2z : T.Adj v₂ z := (SimpleGraph.mem_neighborFinset _ _ _).mp (hP2.1 hz_P2)
        exact tree_triangle_free hT hv12 hv2z hv1z
      subst hv_eq
      have hP_eq : P₁ = P₂ := by
        have h1 := congrArg (fun s : Finset V => s.erase v₁) hEq
        rwa [Finset.erase_insert hv1_not, Finset.erase_insert hv2_not] at h1
      subst hP_eq; rfl
    · intro S hS
      obtain ⟨hSTri, hScnt⟩ := Finset.mem_filter.mp hS
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hSTri).2
      have hmem_e : ∀ u v : V, u ∈ ({a, b, c} : Finset V) → v ∈ ({a, b, c} : Finset V) →
          ((s(u, v) ∈ T.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ↔ T.Adj u v) := by
        intro u v hu hv
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩⟩
      have hsub : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ⊆
          {s(a, b), s(a, c), s(b, c)} := by
        intro e he
        obtain ⟨heT, heS⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          have hne : x ≠ y := T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heT)
          have hx : x = a ∨ x = b ∨ x = c := by simpa using heS x (by simp)
          have hy : y = a ∨ y = b ∨ y = c := by simpa using heS y (by simp)
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            simp [Sym2.eq_swap, hne] at hne ⊢
      have hcases : (T.Adj a b ∧ T.Adj a c) ∨ (T.Adj b a ∧ T.Adj b c) ∨ (T.Adj c a ∧ T.Adj c b) := by
        by_contra hnone
        push Not at hnone
        have hle1 : (T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V))).card ≤ 1 := by
          by_cases h1 : T.Adj a b
          · have h2 : ¬ T.Adj a c := hnone.1 h1
            have h3 : ¬ T.Adj b c := hnone.2.1 h1.symm
            have hs : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ⊆ {s(a, b)} := by
              intro e he
              have hm := hsub he
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · rfl
              · exact absurd ((hmem_e a c (by simp) (by simp)).mp he) h2
              · exact absurd ((hmem_e b c (by simp) (by simp)).mp he) h3
            exact (Finset.card_le_card hs).trans (by simp)
          · by_cases h2 : T.Adj a c
            · have h3 : ¬ T.Adj b c := fun hbc' => hnone.2.2 h2.symm hbc'.symm
              have hs : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ⊆ {s(a, c)} := by
                intro e he
                have hm := hsub he
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl
                · exact absurd ((hmem_e a b (by simp) (by simp)).mp he) h1
                · rfl
                · exact absurd ((hmem_e b c (by simp) (by simp)).mp he) h3
              exact (Finset.card_le_card hs).trans (by simp)
            · have hs : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) ⊆ {s(b, c)} := by
                intro e he
                have hm := hsub he
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl
                · exact absurd ((hmem_e a b (by simp) (by simp)).mp he) h1
                · exact absurd ((hmem_e a c (by simp) (by simp)).mp he) h2
                · rfl
              exact (Finset.card_le_card hs).trans (by simp)
        change (T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ ({a, b, c} : Finset V))).card = 2 at hScnt
        omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨a, {b, c}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hbc⟩⟩, rfl⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
      · refine ⟨⟨b, {a, c}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hac⟩⟩, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
        · ext z; simp; tauto
      · refine ⟨⟨c, {a, b}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ c, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩⟩, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
        · ext z; simp; tauto
  rw [← hS0_eq]
  omega

private lemma sum_choose_deg_two_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) :
    ∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2 := by
  have h1 := tree_indep3_identity T hT
  have h2 := tree_indep3_identity T' hT'
  have hi3 := indep_count_eq T T' hcard hcoeff 3
  dsimp at h1 h2
  rw [← hcard] at h2
  omega

/-! ## Section 2: Bipartite degree bounds and infinite tree families (Stars, Paths, Double Stars) -/

private lemma tree_deg_pos {V : Type} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  have hex : ∃ u : V, u ≠ v := by
    by_contra h; push Not at h
    have hsub : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
  obtain ⟨u, huv⟩ := hex
  obtain ⟨p⟩ := hT.connected v u
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ =>
    rename_i w _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩

private lemma bipartition_neighbor_subset {V : Type} [Fintype V] {T : SimpleGraph V}
    {A B : Finset V} (hAB_univ : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v)
    (x : V) (hx : x ∈ A) : T.neighborFinset x ⊆ B := by
  intro y hy
  have hxy : T.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
  have hy_mem : y ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ y
  exact (Finset.mem_union.mp hy_mem).resolve_left fun hyA => hA_ind x hx y hyA hxy

private lemma bipartition_sum_deg {V : Type} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v) :
    ∑ x ∈ A, T.degree x = Fintype.card V - 1 ∧ ∑ y ∈ B, T.degree y = Fintype.card V - 1 := by
  have heq : ∑ x ∈ A, T.degree x = ∑ y ∈ B, T.degree y := by
    have hA : ∑ x ∈ A, T.degree x = ∑ x ∈ A, (B.filter fun y => T.Adj x y).card := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hxy => ⟨bipartition_neighbor_subset huniv hA_ind x hx ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy), hxy⟩,
        fun h => h.2⟩
    have hB : ∑ y ∈ B, T.degree y = ∑ y ∈ B, (A.filter fun x => T.Adj y x).card := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hyx => ⟨bipartition_neighbor_subset (Finset.union_comm A B ▸ huniv) hB_ind y hy ((SimpleGraph.mem_neighborFinset _ _ _).mpr hyx), hyx⟩,
        fun h => h.2⟩
    rw [hA, hB]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      simp [T.adj_comm]
  have htot : ∑ x ∈ A, T.degree x + ∑ y ∈ B, T.degree y = 2 * (Fintype.card V - 1) := by
    rw [← Finset.sum_union hdisj, huniv, SimpleGraph.sum_degrees_eq_twice_card_edges]
    have := hT.card_edgeFinset; omega
  omega

private lemma sum_choose_two_le_and_eq_iff {α : Type} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (hpos : ∀ x ∈ S, 1 ≤ f x) :
    let k := ∑ x ∈ S, (f x - 1)
    ∑ x ∈ S, Nat.choose (f x) 2 ≤ Nat.choose (k + 1) 2 ∧
    (∑ x ∈ S, Nat.choose (f x) 2 = Nat.choose (k + 1) 2 ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x - 1) * (f y - 1) = 0) := by
  intro k
  have h2c : ∀ d : ℕ, 2 * Nat.choose (d + 1) 2 = d * d + d := by
    intro d
    rw [Nat.choose_two_right]
    have hev : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
    have hmul := Nat.mul_div_cancel' hev
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hsub]
    linarith
  have hlhs : 2 * ∑ x ∈ S, Nat.choose (f x) 2 = (∑ x ∈ S, (f x - 1) * (f x - 1)) + k := by
    rw [Finset.mul_sum]
    have hterm : ∀ x ∈ S, 2 * Nat.choose (f x) 2 = (f x - 1) * (f x - 1) + (f x - 1) := by
      intro x hx
      have hfx : f x = (f x - 1) + 1 := by have := hpos x hx; omega
      conv_lhs => rw [hfx]
      exact h2c (f x - 1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hrhs : 2 * Nat.choose (k + 1) 2 = k * k + k := h2c k
  have hsq : k * k = (∑ x ∈ S, (f x - 1) * (f x - 1)) +
      ∑ x ∈ S, ∑ y ∈ S.erase x, (f x - 1) * (f y - 1) := by
    have h1 : k * k = ∑ x ∈ S, ∑ y ∈ S, (f x - 1) * (f y - 1) := by
      dsimp only [k]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.add_sum_erase S (fun y => (f x - 1) * (f y - 1)) hx]
  constructor
  · omega
  · constructor
    · intro heq x hx y hy hxy
      have hzero : ∑ a ∈ S, ∑ b ∈ S.erase a, (f a - 1) * (f b - 1) = 0 := by omega
      have h1 := (Finset.sum_eq_zero_iff.mp hzero) x hx
      exact (Finset.sum_eq_zero_iff.mp h1) y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
    · intro hpair
      have hzero : ∑ a ∈ S, ∑ b ∈ S.erase a, (f a - 1) * (f b - 1) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
          hpair a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
      omega

private lemma sum_choose_deg_two_ge_path {V : Type} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V - 2 ≤ ∑ v : V, Nat.choose (T.degree v) 2 ∧
    (∑ v : V, Nat.choose (T.degree v) 2 = Fintype.card V - 2 ↔ ∀ v : V, T.degree v ≤ 2) := by
  have hsum_deg : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; have := hT.card_edgeFinset; omega
  have hsum_sub : ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 := by
    have h1 : ∑ v : V, (T.degree v - 1) + Fintype.card V = ∑ v : V, T.degree v := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := tree_deg_pos hT hn v; omega
    omega
  have hle_each : ∀ v : V, T.degree v - 1 ≤ Nat.choose (T.degree v) 2 := by
    intro v
    have hpos := tree_deg_pos hT hn v
    rcases (show T.degree v = 1 ∨ T.degree v = 2 ∨ 3 ≤ T.degree v by omega) with h | h | h
    · simp [h]
    · simp [h]
    · rw [Nat.choose_two_right]
      have : 2 * (T.degree v - 1) ≤ T.degree v * (T.degree v - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  constructor
  · rw [← hsum_sub]; exact Finset.sum_le_sum fun v _ => hle_each v
  · rw [← hsum_sub]
    constructor
    · intro heq v
      have hall := (Finset.sum_eq_sum_iff_of_le (fun u _ => hle_each u)).mp heq.symm v (Finset.mem_univ v)
      by_contra hgt
      have h3 : 3 ≤ T.degree v := by omega
      rw [Nat.choose_two_right] at hall
      have hmul : 3 * (T.degree v - 1) ≤ T.degree v * (T.degree v - 1) :=
        Nat.mul_le_mul_right _ h3
      omega
    · intro hle2
      refine Finset.sum_congr rfl fun v _ => ?_
      have hpos := tree_deg_pos hT hn v
      have h2 := hle2 v
      rcases (show T.degree v = 1 ∨ T.degree v = 2 by omega) with h | h <;> simp [h]

private lemma iso_of_edges_subset {V W : Type} [Fintype V] [Fintype W] {n : ℕ}
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (eV : Fin n ≃ V) (eW : Fin n ≃ W)
    (E : Finset (Fin n × Fin n))
    (hE_lt : ∀ p ∈ E, p.1 < p.2)
    (hE_card : E.card = n - 1)
    (hE_T : ∀ p ∈ E, T.Adj (eV p.1) (eV p.2))
    (hE_T' : ∀ p ∈ E, T'.Adj (eW p.1) (eW p.2)) :
    Nonempty (T ≃g T') := by
  let EV : Finset (Sym2 V) := E.image fun p => s(eV p.1, eV p.2)
  let EW : Finset (Sym2 W) := E.image fun p => s(eW p.1, eW p.2)
  have hEV_sub : EV ⊆ T.edgeFinset := by
    intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hE_T p hp)
  have hEW_sub : EW ⊆ T'.edgeFinset := by
    intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hE_T' p hp)
  have hEV_card : EV.card = n - 1 := by
    rw [← hE_card]
    refine Finset.card_image_of_injOn fun p hp q hq hEq => ?_
    have hp_lt := hE_lt p hp; have hq_lt := hE_lt q hq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (eV.injective h1) (eV.injective h2)
    · exfalso; have h1' := eV.injective h1; have h2' := eV.injective h2
      rw [h1', h2'] at hp_lt; exact lt_asymm hp_lt hq_lt
  have hEW_card : EW.card = n - 1 := by
    rw [← hE_card]
    refine Finset.card_image_of_injOn fun p hp q hq hEq => ?_
    have hp_lt := hE_lt p hp; have hq_lt := hE_lt q hq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (eW.injective h1) (eW.injective h2)
    · exfalso; have h1' := eW.injective h1; have h2' := eW.injective h2
      rw [h1', h2'] at hp_lt; exact lt_asymm hp_lt hq_lt
  have hTE : T.edgeFinset = EV := by
    have hc := hT.card_edgeFinset
    exact (Finset.eq_of_subset_of_card_le hEV_sub (by omega)).symm
  have hT'E : T'.edgeFinset = EW := by
    have hc := hT'.card_edgeFinset
    exact (Finset.eq_of_subset_of_card_le hEW_sub (by omega)).symm
  refine ⟨{ toEquiv := eV.symm.trans eW, map_rel_iff' := ?_ }⟩
  intro a b
  have hiffV : T.Adj a b ↔ s(a, b) ∈ EV := by rw [← hTE, SimpleGraph.mem_edgeFinset]; rfl
  have hiffW : T'.Adj (eW (eV.symm a)) (eW (eV.symm b)) ↔ s(eW (eV.symm a), eW (eV.symm b)) ∈ EW := by
    rw [← hT'E, SimpleGraph.mem_edgeFinset]; rfl
  simp only [Equiv.trans_apply, hiffV, hiffW, EV, EW, Finset.mem_image, Sym2.eq_iff]
  constructor
  · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨p, hp, Or.inl ⟨?_, ?_⟩⟩
      · exact (eV.symm_apply_eq.mp (eW.injective h1).symm).symm
      · exact (eV.symm_apply_eq.mp (eW.injective h2).symm).symm
    · refine ⟨p, hp, Or.inr ⟨?_, ?_⟩⟩
      · exact (eV.symm_apply_eq.mp (eW.injective h1).symm).symm
      · exact (eV.symm_apply_eq.mp (eW.injective h2).symm).symm
  · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨p, hp, Or.inl ⟨?_, ?_⟩⟩
      · rw [← h1, eV.symm_apply_apply]
      · rw [← h2, eV.symm_apply_apply]
    · refine ⟨p, hp, Or.inr ⟨?_, ?_⟩⟩
      · rw [← h1, eV.symm_apply_apply]
      · rw [← h2, eV.symm_apply_apply]

private lemma iso_of_star {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree) (hn : 2 ≤ Fintype.card V)
    {A B : Finset V} {A' B' : Finset W}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v)
    (hdisj' : Disjoint A' B') (huniv' : A' ∪ B' = Finset.univ)
    (hA'_ind : ∀ u ∈ A', ∀ v ∈ A', ¬ T'.Adj u v) (hB'_ind : ∀ u ∈ B', ∀ v ∈ B', ¬ T'.Adj u v)
    (hA1 : A.card = 1) (hA'1 : A'.card = 1) (hBeq : B.card = B'.card) :
    Nonempty (T ≃g T') := by
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hA1
  obtain ⟨u', rfl⟩ := Finset.card_eq_one.mp hA'1
  have huB : u ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self u)
  have hu'B' : u' ∉ B' := Finset.disjoint_left.mp hdisj' (Finset.mem_singleton_self u')
  have hn' : 2 ≤ Fintype.card W := by
    have h1 : Fintype.card V = 1 + B.card := by
      rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    have h2 : Fintype.card W = 1 + B'.card := by
      rw [← Finset.card_univ, ← huniv', Finset.card_union_of_disjoint hdisj', Finset.card_singleton]
    omega
  have hadj_B : ∀ b ∈ B, T.Adj u b := by
    intro b hb
    have hpos := tree_deg_pos hT hn b
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hxA : x ∈ ({u} : Finset V) :=
      bipartition_neighbor_subset (Finset.union_comm ({u} : Finset V) B ▸ huniv) hB_ind b hb hx
    rw [Finset.mem_singleton.mp hxA] at hx
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm
  have hadj_B' : ∀ b ∈ B', T'.Adj u' b := by
    intro b hb
    have hpos := tree_deg_pos hT' hn' b
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hxA : x ∈ ({u'} : Finset W) :=
      bipartition_neighbor_subset (Finset.union_comm ({u'} : Finset W) B' ▸ huniv') hB'_ind b hb hx
    rw [Finset.mem_singleton.mp hxA] at hx
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm
  let eB : ↥B ≃ ↥B' := Fintype.equivOfCardEq (by simp [hBeq])
  let e : V ≃ W :=
    { toFun := fun x => if hx : x ∈ B then (eB ⟨x, hx⟩).1 else u'
      invFun := fun y => if hy : y ∈ B' then (eB.symm ⟨y, hy⟩).1 else u
      left_inv := fun x => by
        by_cases hx : x ∈ B
        · simp [hx]
        · have hxu : x = u := by
            have hm : x ∈ ({u} : Finset V) ∪ B := huniv ▸ Finset.mem_univ x
            exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hx)
          dsimp only; rw [dif_neg hx, dif_neg hu'B', hxu]
      right_inv := fun y => by
        by_cases hy : y ∈ B'
        · simp [hy]
        · have hyu : y = u' := by
            have hm : y ∈ ({u'} : Finset W) ∪ B' := huniv' ▸ Finset.mem_univ y
            exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hy)
          dsimp only; rw [dif_neg hy, dif_neg huB, hyu] }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · have h1 : ¬ T.Adj x y := hB_ind x hx y hy
    have h2 : ¬ T'.Adj (e x) (e y) := by
      simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
      exact hB'_ind _ (eB ⟨x, hx⟩).2 _ (eB ⟨y, hy⟩).2
    exact iff_of_false h2 h1
  · have hyu : y = u := by
      have hm : y ∈ ({u} : Finset V) ∪ B := huniv ▸ Finset.mem_univ y
      exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hy)
    have h1 : T.Adj x y := hyu ▸ (hadj_B x hx).symm
    have h2 : T'.Adj (e x) (e y) := by
      simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
      exact (hadj_B' _ (eB ⟨x, hx⟩).2).symm
    exact iff_of_true h2 h1
  · have hxu : x = u := by
      have hm : x ∈ ({u} : Finset V) ∪ B := huniv ▸ Finset.mem_univ x
      exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hx)
    have h1 : T.Adj x y := hxu ▸ hadj_B y hy
    have h2 : T'.Adj (e x) (e y) := by
      simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
      exact hadj_B' _ (eB ⟨y, hy⟩).2
    exact iff_of_true h2 h1
  · have hxu : x = u := by
      have hm : x ∈ ({u} : Finset V) ∪ B := huniv ▸ Finset.mem_univ x
      exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hx)
    have hyu : y = u := by
      have hm : y ∈ ({u} : Finset V) ∪ B := huniv ▸ Finset.mem_univ y
      exact Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_right hy)
    have h1 : ¬ T.Adj x y := hA_ind x (hxu ▸ Finset.mem_singleton_self u) y (hyu ▸ Finset.mem_singleton_self u)
    have h2 : ¬ T'.Adj (e x) (e y) := by
      simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]; exact T'.loopless.irrefl u'
    exact iff_of_false h2 h1

private lemma iso_of_double_star {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    {A B : Finset V} {A' B' : Finset W}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v)
    (hdisj' : Disjoint A' B') (huniv' : A' ∪ B' = Finset.univ)
    (hA'_ind : ∀ u ∈ A', ∀ v ∈ A', ¬ T'.Adj u v) (hB'_ind : ∀ u ∈ B', ∀ v ∈ B', ¬ T'.Adj u v)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hAeq : A.card = A'.card) (hBeq : B.card = B'.card)
    (hsumT : ∑ v : V, Nat.choose (T.degree v) 2 = Nat.choose A.card 2 + Nat.choose B.card 2)
    (hsumT' : ∑ w : W, Nat.choose (T'.degree w) 2 = Nat.choose A'.card 2 + Nat.choose B'.card 2) :
    Nonempty (T ≃g T') := by
  have extract : ∀ {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
      (X Y : Finset U), Disjoint X Y → X ∪ Y = Finset.univ →
      (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
      2 ≤ X.card → 2 ≤ Y.card →
      ∑ v : U, Nat.choose (G.degree v) 2 = Nat.choose X.card 2 + Nat.choose Y.card 2 →
      ∃ u ∈ X, ∃ v ∈ Y,
        (∀ y ∈ Y, G.Adj u y) ∧ (∀ x ∈ X, G.Adj v x) ∧
        (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ↔ x = u ∨ y = v) := by
    intro U _ G hG X Y hd hu hXi hYi hX2 hY2 hsum
    have hcardU : Fintype.card U = X.card + Y.card := by
      rw [← Finset.card_univ, ← hu, Finset.card_union_of_disjoint hd]
    have hn2 : 2 ≤ Fintype.card U := by omega
    have hsd := bipartition_sum_deg hG hd hu hXi hYi
    have hkX : ∑ x ∈ X, (G.degree x - 1) = Y.card - 1 := by
      have h1 : ∑ x ∈ X, (G.degree x - 1) + X.card = ∑ x ∈ X, G.degree x := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have := tree_deg_pos hG hn2 x; omega
      omega
    have hkY : ∑ y ∈ Y, (G.degree y - 1) = X.card - 1 := by
      have h1 : ∑ y ∈ Y, (G.degree y - 1) + Y.card = ∑ y ∈ Y, G.degree y := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have := tree_deg_pos hG hn2 y; omega
      omega
    have hbX := sum_choose_two_le_and_eq_iff X (fun v => G.degree v) (fun x _ => tree_deg_pos hG hn2 x)
    have hbY := sum_choose_two_le_and_eq_iff Y (fun v => G.degree v) (fun y _ => tree_deg_pos hG hn2 y)
    dsimp only at hbX hbY
    rw [hkX, Nat.sub_add_cancel (by omega)] at hbX
    rw [hkY, Nat.sub_add_cancel (by omega)] at hbY
    have hsplit : ∑ v : U, Nat.choose (G.degree v) 2 =
        ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
      rw [← Finset.sum_union hd, hu]
    have heqX : ∑ x ∈ X, Nat.choose (G.degree x) 2 = Nat.choose Y.card 2 := by omega
    have heqY : ∑ y ∈ Y, Nat.choose (G.degree y) 2 = Nat.choose X.card 2 := by omega
    have hpX := hbX.2.mp heqX
    have hpY := hbY.2.mp heqY
    have hexX : ∃ u ∈ X, 0 < G.degree u - 1 := by
      by_contra h; push Not at h
      have h0 : ∑ x ∈ X, (G.degree x - 1) = 0 := Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (h x hx)
      omega
    have hexY : ∃ v ∈ Y, 0 < G.degree v - 1 := by
      by_contra h; push Not at h
      have h0 : ∑ y ∈ Y, (G.degree y - 1) = 0 := Finset.sum_eq_zero fun y hy => Nat.eq_zero_of_le_zero (h y hy)
      omega
    obtain ⟨u, huX, hdu_pos⟩ := hexX
    obtain ⟨v, hvY, hdv_pos⟩ := hexY
    have hotherX : ∀ x ∈ X, x ≠ u → G.degree x = 1 := by
      intro x hx hxu
      have h0 := hpX u huX x hx hxu.symm
      have hdp := tree_deg_pos hG hn2 x
      have : G.degree x - 1 = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
      omega
    have hotherY : ∀ y ∈ Y, y ≠ v → G.degree y = 1 := by
      intro y hy hyv
      have h0 := hpY v hvY y hy hyv.symm
      have hdp := tree_deg_pos hG hn2 y
      have : G.degree y - 1 = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
      omega
    have hdu : G.degree u = Y.card := by
      have hs : ∑ x ∈ X, (G.degree x - 1) = G.degree u - 1 := by
        rw [Finset.sum_eq_single u]
        · intro x hx hxu; rw [hotherX x hx hxu]; simp
        · intro hnu; exact absurd huX hnu
      omega
    have hdv : G.degree v = X.card := by
      have hs : ∑ y ∈ Y, (G.degree y - 1) = G.degree v - 1 := by
        rw [Finset.sum_eq_single v]
        · intro y hy hyv; rw [hotherY y hy hyv]; simp
        · intro hnv; exact absurd hvY hnv
      omega
    have hu_all : ∀ y ∈ Y, G.Adj u y := by
      have hsub := bipartition_neighbor_subset hu hXi u huX
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdu])
      intro y hy; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq.symm ▸ hy)
    have hv_all : ∀ x ∈ X, G.Adj v x := by
      have hsub := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi v hvY
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdv])
      intro x hx; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq.symm ▸ hx)
    refine ⟨u, huX, v, hvY, hu_all, hv_all, fun x hx y hy => ?_⟩
    constructor
    · intro hxy
      by_contra hnot
      push Not at hnot
      have hdx1 : G.degree x = 1 := hotherX x hx hnot.1
      have h1 : (G.neighborFinset x).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdx1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hv_in : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv_all x hx).symm
      have hy_in : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
      rw [hw, Finset.mem_singleton] at hv_in hy_in
      exact hnot.2 (hy_in.trans hv_in.symm)
    · rintro (rfl | rfl)
      · exact hu_all y hy
      · exact (hv_all x hx).symm
  obtain ⟨u, huA, v, hvB, hu_all, hv_all, hiff⟩ :=
    extract T hT A B hdisj huniv hA_ind hB_ind hA2 hB2 hsumT
  obtain ⟨u', hu'A', v', hv'B', hu'_all, hv'_all, hiff'⟩ :=
    extract T' hT' A' B' hdisj' huniv' hA'_ind hB'_ind (hAeq ▸ hA2) (hBeq ▸ hB2) hsumT'
  let eA : ↥(A.erase u) ≃ ↥(A'.erase u') := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_erase_of_mem huA, Finset.card_erase_of_mem hu'A', hAeq])
  let eB : ↥(B.erase v) ≃ ↥(B'.erase v') := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_erase_of_mem hvB, Finset.card_erase_of_mem hv'B', hBeq])
  let f : V → W := fun x =>
    if x = u then u'
    else if x = v then v'
    else if hx : x ∈ A.erase u then (eA ⟨x, hx⟩).1
    else if hx : x ∈ B.erase v then (eB ⟨x, hx⟩).1
    else u'
  let g : W → V := fun y =>
    if y = u' then u
    else if y = v' then v
    else if hy : y ∈ A'.erase u' then (eA.symm ⟨y, hy⟩).1
    else if hy : y ∈ B'.erase v' then (eB.symm ⟨y, hy⟩).1
    else u
  have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hdisj huA (h ▸ hvB)
  have hu'v'_ne : u' ≠ v' := fun h => Finset.disjoint_left.mp hdisj' hu'A' (h ▸ hv'B')
  have hfg : ∀ x : V, g (f x) = x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [f, g]
    · by_cases hxv : x = v
      · subst hxv; simp [f, g, huv_ne.symm, hu'v'_ne.symm]
      · by_cases hxA : x ∈ A
        · have hxAe : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hxA⟩
          have hfx_mem : (eA ⟨x, hxAe⟩).1 ∈ A'.erase u' := (eA ⟨x, hxAe⟩).2
          have hfx_u' : (eA ⟨x, hxAe⟩).1 ≠ u' := (Finset.mem_erase.mp hfx_mem).1
          have hfx_v' : (eA ⟨x, hxAe⟩).1 ≠ v' := fun h =>
            Finset.disjoint_left.mp hdisj' (Finset.mem_of_mem_erase hfx_mem) (h ▸ hv'B')
          simp only [f, g, hxu, hxv, hxAe, hfx_u', hfx_v', hfx_mem, ↓reduceIte, ↓reduceDIte,
            Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hxB : x ∈ B := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ x)).resolve_left hxA
          have hxAe : x ∉ A.erase u := fun h => hxA (Finset.mem_of_mem_erase h)
          have hxBe : x ∈ B.erase v := Finset.mem_erase.mpr ⟨hxv, hxB⟩
          have hfx_mem : (eB ⟨x, hxBe⟩).1 ∈ B'.erase v' := (eB ⟨x, hxBe⟩).2
          have hfx_v' : (eB ⟨x, hxBe⟩).1 ≠ v' := (Finset.mem_erase.mp hfx_mem).1
          have hfx_u' : (eB ⟨x, hxBe⟩).1 ≠ u' := fun h =>
            Finset.disjoint_right.mp hdisj' (Finset.mem_of_mem_erase hfx_mem) (h ▸ hu'A')
          have hfx_notA' : (eB ⟨x, hxBe⟩).1 ∉ A'.erase u' := fun h =>
            Finset.disjoint_left.mp hdisj' (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hfx_mem)
          simp only [f, g, hxu, hxv, hxAe, hxBe, hfx_u', hfx_v', hfx_notA', hfx_mem, ↓reduceIte, ↓reduceDIte,
            Subtype.coe_eta, Equiv.symm_apply_apply]
  have hgf : ∀ y : W, f (g y) = y := by
    intro y
    by_cases hyu : y = u'
    · subst hyu; simp [f, g]
    · by_cases hyv : y = v'
      · subst hyv; simp [f, g, huv_ne.symm, hu'v'_ne.symm]
      · by_cases hyA : y ∈ A'
        · have hyAe : y ∈ A'.erase u' := Finset.mem_erase.mpr ⟨hyu, hyA⟩
          have hgy_mem : (eA.symm ⟨y, hyAe⟩).1 ∈ A.erase u := (eA.symm ⟨y, hyAe⟩).2
          have hgy_u : (eA.symm ⟨y, hyAe⟩).1 ≠ u := (Finset.mem_erase.mp hgy_mem).1
          have hgy_v : (eA.symm ⟨y, hyAe⟩).1 ≠ v := fun h =>
            Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hgy_mem) (h ▸ hvB)
          simp only [f, g, hyu, hyv, hyAe, hgy_u, hgy_v, hgy_mem, ↓reduceIte, ↓reduceDIte,
            Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hyB : y ∈ B' := (Finset.mem_union.mp (huniv' ▸ Finset.mem_univ y)).resolve_left hyA
          have hyAe : y ∉ A'.erase u' := fun h => hyA (Finset.mem_of_mem_erase h)
          have hyBe : y ∈ B'.erase v' := Finset.mem_erase.mpr ⟨hyv, hyB⟩
          have hgy_mem : (eB.symm ⟨y, hyBe⟩).1 ∈ B.erase v := (eB.symm ⟨y, hyBe⟩).2
          have hgy_v : (eB.symm ⟨y, hyBe⟩).1 ≠ v := (Finset.mem_erase.mp hgy_mem).1
          have hgy_u : (eB.symm ⟨y, hyBe⟩).1 ≠ u := fun h =>
            Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hgy_mem) (h ▸ huA)
          have hgy_notA : (eB.symm ⟨y, hyBe⟩).1 ∉ A.erase u := fun h =>
            Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hgy_mem)
          simp only [f, g, hyu, hyv, hyAe, hyBe, hgy_u, hgy_v, hgy_notA, hgy_mem, ↓reduceIte, ↓reduceDIte,
            Subtype.coe_eta, Equiv.apply_symm_apply]
  have hfA : ∀ x ∈ A, f x ∈ A' ∧ (f x = u' ↔ x = u) := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu; simp [f, hu'A']
    · have hxv : x ≠ v := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hvB)
      have hxAe : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
      have hm := (eA ⟨x, hxAe⟩).2
      simp only [f, hxu, hxv, hxAe, ↓reduceIte, ↓reduceDIte]
      exact ⟨Finset.mem_of_mem_erase hm, by simp [(Finset.mem_erase.mp hm).1]⟩
  have hfB : ∀ y ∈ B, f y ∈ B' ∧ (f y = v' ↔ y = v) := by
    intro y hy
    by_cases hyv : y = v
    · subst hyv; simp [f, huv_ne.symm, hv'B']
    · have hyu : y ≠ u := fun h => Finset.disjoint_right.mp hdisj hy (h ▸ huA)
      have hyAe : y ∉ A.erase u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hy
      have hyBe : y ∈ B.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
      have hm := (eB ⟨y, hyBe⟩).2
      simp only [f, hyu, hyv, hyAe, hyBe, ↓reduceIte, ↓reduceDIte]
      exact ⟨Finset.mem_of_mem_erase hm, by simp [(Finset.mem_erase.mp hm).1]⟩
  refine ⟨{ toEquiv := ⟨f, g, hfg, hgf⟩, map_rel_iff' := ?_ }⟩
  intro x y
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with hxA | hxB <;>
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ y) with hyA | hyB
  · exact iff_of_false (hA'_ind _ (hfA x hxA).1 _ (hfA y hyA).1) (hA_ind x hxA y hyA)
  · dsimp only [Equiv.coe_fn_mk]
    rw [hiff x hxA y hyB, hiff' (f x) (hfA x hxA).1 (f y) (hfB y hyB).1,
      (hfA x hxA).2, (hfB y hyB).2]
  · dsimp only [Equiv.coe_fn_mk]
    rw [T.adj_comm, T'.adj_comm, hiff y hyA x hxB, hiff' (f y) (hfA y hyA).1 (f x) (hfB x hxB).1,
      (hfA y hyA).2, (hfB x hxB).2]
  · exact iff_of_false (hB'_ind _ (hfB x hxB).1 _ (hfB y hyB).1) (hB_ind x hxB y hyB)

private lemma path_tree_equiv_fin {V : Type} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (hle2 : ∀ v : V, T.degree v ≤ 2) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V), (h : i.1 + 1 < Fintype.card V) →
        T.Adj (e i) (e ⟨i.1 + 1, h⟩) := by
  classical
  -- Step 1: find a leaf v₀ (degree = 1)
  have hleaf : ∃ v₀ : V, T.degree v₀ = 1 := by
    by_contra h; push Not at h
    have hge2 : ∀ v : V, 2 ≤ T.degree v := fun v => by
      have hp := tree_deg_pos hT hn v; have hne := h v; omega
    have hsum : 2 * Fintype.card V ≤ ∑ v : V, T.degree v := by
      calc
        2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum fun v _ => hge2 v
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
    have := hT.card_edgeFinset; omega
  obtain ⟨v₀, hv₀⟩ := hleaf
  -- Step 2: length of unique path from v₀ to v
  let pathOf : ∀ v : V, {p : T.Walk v₀ v // p.IsPath} := fun v =>
    ⟨(hT.existsUnique_path v₀ v).choose, (hT.existsUnique_path v₀ v).choose_spec.1⟩
  let len : V → ℕ := fun v => (pathOf v).1.length
  have hlen_lt : ∀ v : V, len v < Fintype.card V := by
    intro v
    have hnd : (pathOf v).1.support.Nodup := (pathOf v).2.support_nodup
    have hle : (pathOf v).1.support.length ≤ Fintype.card V := hnd.length_le_card
    have hlen_s : (pathOf v).1.support.length = (pathOf v).1.length + 1 := SimpleGraph.Walk.length_support _
    dsimp [len]; omega
  -- Helper: adjacent vertices differ in path length by 1
  have hadj_len : ∀ {u v : V}, T.Adj u v → len v = len u + 1 ∨ len u = len v + 1 := by
    intro u v huv
    let pu := (pathOf u).1
    let pv := (pathOf v).1
    have hpu := (pathOf u).2
    have hpv := (pathOf v).2
    by_cases hv_in : v ∈ pu.support
    · -- v is on pu, so pu = pv.append (something); since v adj u, pu.takeUntil v = pv and remaining is length 1!
      have htake_path : (pu.takeUntil v hv_in).IsPath := hpu.takeUntil hv_in
      have htake_eq : pu.takeUntil v hv_in = pv :=
        (hT.existsUnique_path v₀ v).choose_spec.2 _ htake_path
      have hdrop_path : (pu.dropUntil v hv_in).IsPath := hpu.dropUntil hv_in
      have h1 : (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil : T.Walk v u).IsPath := by
        simp [SimpleGraph.Walk.isPath_def, T.ne_of_adj huv.symm]
      have hdrop_eq : pu.dropUntil v hv_in = SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil :=
        (hT.existsUnique_path v u).unique hdrop_path h1
      have hlen_eq : pu.length = (pu.takeUntil v hv_in).length + (pu.dropUntil v hv_in).length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      rw [htake_eq, hdrop_eq] at hlen_eq
      right; simpa [len, pu, pv] using hlen_eq
    · -- v ∉ pu.support, so pu.concat huv is a path from v₀ to v, hence equals pv!
      have hcat_path : (pu.concat huv).IsPath := hpu.concat hv_in huv
      have hcat_eq : pu.concat huv = pv :=
        (hT.existsUnique_path v₀ v).choose_spec.2 _ hcat_path
      left
      change pv.length = pu.length + 1
      rw [← hcat_eq, SimpleGraph.Walk.length_concat]
  -- Helper: every v ≠ v₀ has a unique parent w with T.Adj w v ∧ len w + 1 = len v
  have hparent : ∀ v : V, v ≠ v₀ → ∃ w : V, T.Adj w v ∧ len w + 1 = len v := by
    intro v hv
    let pv := (pathOf v).1
    have hpv := (pathOf v).2
    have hne_nil : ¬ pv.Nil := fun h => hv (SimpleGraph.Walk.Nil.eq h).symm
    let w := pv.penultimate
    have hlast_adj : T.Adj w v := pv.adj_penultimate hne_nil
    have hw_in : w ∈ pv.support := SimpleGraph.Walk.getVert_mem_support pv (pv.length - 1)
    have htake_eq : pv.takeUntil w hw_in = (pathOf w).1 :=
      (hT.existsUnique_path v₀ w).choose_spec.2 _ (hpv.takeUntil hw_in)
    have hdrop_eq : pv.dropUntil w hw_in = SimpleGraph.Walk.cons hlast_adj SimpleGraph.Walk.nil :=
      (hT.existsUnique_path w v).unique (hpv.dropUntil hw_in)
        (by simp [SimpleGraph.Walk.isPath_def, T.ne_of_adj hlast_adj])
    have hlen_eq : pv.length = (pv.takeUntil w hw_in).length + (pv.dropUntil w hw_in).length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    rw [htake_eq, hdrop_eq] at hlen_eq
    exact ⟨w, hlast_adj, by simpa [len, pv] using hlen_eq.symm⟩
  -- Step 3: prove by induction on d that there is AT MOST ONE vertex of length d!
  have hlen_inj : Function.Injective len := by
    have huniq : ∀ d : ℕ, ∀ u v : V, len u = d → len v = d → u = v := by
      intro d
      induction d with
      | zero =>
        intro u v hu hv
        have hu0 : u = v₀ := by
          have := (pathOf u).1; cases hp : (pathOf u).1 with
          | nil => rfl
          | cons _ _ => simp [len, hp] at hu
        have hv0 : v = v₀ := by
          cases hp : (pathOf v).1 with
          | nil => rfl
          | cons _ _ => simp [len, hp] at hv
        rw [hu0, hv0]
      | succ d ih =>
        intro u v hu hv
        have hu_ne : u ≠ v₀ := fun h => by
          subst h
          have : (pathOf u).1 = SimpleGraph.Walk.nil :=
            (hT.existsUnique_path u u).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil |>.symm
          simp [len, this] at hu
        have hv_ne : v ≠ v₀ := fun h => by
          subst h
          have : (pathOf v).1 = SimpleGraph.Walk.nil :=
            (hT.existsUnique_path v v).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil |>.symm
          simp [len, this] at hv
        obtain ⟨pu, hpu_adj, hpu_len⟩ := hparent u hu_ne
        obtain ⟨pv, hpv_adj, hpv_len⟩ := hparent v hv_ne
        have hp_eq : pu = pv := ih pu pv (by omega) (by omega)
        subst hp_eq
        by_contra huv
        by_cases hd0 : d = 0
        · have hpu0 : pu = v₀ := by
            have h0 : len pu = 0 := by omega
            cases hp : (pathOf pu).1 with
            | nil => rfl
            | cons _ _ => simp [len, hp] at h0
          subst hpu0
          have h2 : ({u, v} : Finset V) ⊆ T.neighborFinset pu := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
          have hc := Finset.card_le_card h2
          rw [Finset.card_pair huv, SimpleGraph.card_neighborFinset_eq_degree, hv₀] at hc
          omega
        · have hpu_ne : pu ≠ v₀ := fun h => by
            subst h
            have : (pathOf pu).1 = SimpleGraph.Walk.nil :=
              (hT.existsUnique_path pu pu).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil |>.symm
            have h0 : len pu = 0 := by simp [len, this]
            omega
          obtain ⟨gp, hgp_adj, hgp_len⟩ := hparent pu hpu_ne
          have hgpu : gp ≠ u := fun h => by rw [h] at hgp_len; omega
          have hgpv : gp ≠ v := fun h => by rw [h] at hgp_len; omega
          have h3 : ({gp, u, v} : Finset V) ⊆ T.neighborFinset pu := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hgp_adj.symm
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hpu_adj
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hpv_adj
          have hc := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [hgpu, hgpv]), Finset.card_pair huv,
            SimpleGraph.card_neighborFinset_eq_degree] at hc
          have := hle2 pu; omega
    intro u v hEq
    exact huniq (len u) u v rfl hEq.symm
  let fFin : V → Fin (Fintype.card V) := fun v => ⟨len v, hlen_lt v⟩
  have hfFin_inj : Function.Injective fFin := fun u v h => hlen_inj (congrArg Fin.val h)
  let e : Fin (Fintype.card V) ≃ V :=
    (Equiv.ofBijective fFin ((Fintype.bijective_iff_injective_and_card fFin).mpr ⟨hfFin_inj, by simp⟩)).symm
  refine ⟨e, fun i hi => ?_⟩
  have he_len : ∀ k : Fin (Fintype.card V), len (e k) = k.1 := by
    intro k
    have h1 : fFin (e k) = k :=
      (Equiv.ofBijective fFin ((Fintype.bijective_iff_injective_and_card fFin).mpr ⟨hfFin_inj, by simp⟩)).apply_symm_apply k
    exact congrArg Fin.val h1
  have hne : e ⟨i.1 + 1, hi⟩ ≠ v₀ := by
    intro h
    have h0 : len (e ⟨i.1 + 1, hi⟩) = 0 := by
      rw [h]
      have : (pathOf v₀).1 = SimpleGraph.Walk.nil :=
        (hT.existsUnique_path v₀ v₀).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil |>.symm
      simp [len, this]
    rw [he_len] at h0; simp at h0
  obtain ⟨w, hw_adj, hw_len⟩ := hparent (e ⟨i.1 + 1, hi⟩) hne
  rw [he_len] at hw_len
  have hw_eq : w = e i := hlen_inj (by rw [he_len]; dsimp at hw_len; omega)
  exact hw_eq ▸ hw_adj

private lemma iso_of_path {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (hn : 2 ≤ Fintype.card V)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hT_le2 : ∀ v : V, T.degree v ≤ 2) (hT'_le2 : ∀ w : W, T'.degree w ≤ 2) :
    Nonempty (T ≃g T') := by
  set n := Fintype.card V
  obtain ⟨eV, heV⟩ := path_tree_equiv_fin T hT hn hT_le2
  obtain ⟨eW', heW'⟩ := path_tree_equiv_fin T' hT' (hcard ▸ hn) hT'_le2
  let eW : Fin n ≃ W := (finCongr hcard).trans eW'
  let E : Finset (Fin n × Fin n) :=
    (Finset.range (n - 1)).attach.image fun ⟨k, hk⟩ =>
      (⟨k, by have := Finset.mem_range.mp hk; omega⟩,
       ⟨k + 1, by have := Finset.mem_range.mp hk; omega⟩)
  refine iso_of_edges_subset T T' hT hT' rfl hcard.symm eV eW E ?_ ?_ ?_ ?_
  · intro p hp; obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  · rw [Finset.card_image_of_injective _ (fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by
      have := congrArg (fun p : Fin n × Fin n => p.1.1) h; simpa using this)),
      Finset.card_attach, Finset.card_range]
  · intro p hp; obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact heV ⟨k, by have := Finset.mem_range.mp hk; omega⟩ (by dsimp only; have := Finset.mem_range.mp hk; omega)
  · intro p hp; obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hp
    have h1 := heW' ⟨k, by have := Finset.mem_range.mp hk; omega⟩ (by dsimp only; have := Finset.mem_range.mp hk; omega)
    simpa [eW] using h1

/-! ## Section 3: Complete classification for `3 ≤ |V| ≤ 7` -/

private lemma indep_count_iso_eq {V W : Type} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T') (k : ℕ) :
    (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card := by
  refine Finset.card_bij (fun I _ => I.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro I hI
    obtain ⟨hIc, hIind⟩ := (Finset.mem_filter.mp hI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_map, hIc], ?_⟩
    intro x hx y hy hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hIind u hu v hv (e.map_rel_iff.mp hadj)
  · intro I₁ _ I₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro J hJ
    obtain ⟨hJc, hJind⟩ := (Finset.mem_filter.mp hJ).2
    refine ⟨J.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_map, hJc], ?_⟩
      intro u hu v hv hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hJind x hx y hy (e.symm.map_rel_iff.mp hadj)
    · ext w
      simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
      · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, by simp⟩

private lemma inj_vec_2_4 {U : Type} {X Y : Finset U} (hd : Disjoint X Y)
    {a0 a1 b0 b1 b2 b3 : U}
    (ha0 : a0 ∈ X) (ha1 : a1 ∈ X)
    (hb0 : b0 ∈ Y) (hb1 : b1 ∈ Y) (hb2 : b2 ∈ Y) (hb3 : b3 ∈ Y)
    (ha01 : a0 ≠ a1)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    Function.Injective ![a0, a1, b0, b1, b2, b3] := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnd : ([a0, a1, b0, b1, b2, b3] : List U).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha01, hxy _ ha0 _ hb0, hxy _ ha0 _ hb1, hxy _ ha0 _ hb2, hxy _ ha0 _ hb3⟩,
      ⟨hxy _ ha1 _ hb0, hxy _ ha1 _ hb1, hxy _ ha1 _ hb2, hxy _ ha1 _ hb3⟩,
      ⟨hb01, hb02, hb03⟩, ⟨hb12, hb13⟩, hb23⟩
  have hof : List.ofFn ![a0, a1, b0, b1, b2, b3] = [a0, a1, b0, b1, b2, b3] := rfl
  have hnd2 : (List.ofFn ![a0, a1, b0, b1, b2, b3]).Nodup := hof.symm ▸ hnd
  intro i j hEq
  have hget : (List.ofFn ![a0, a1, b0, b1, b2, b3])[i.1]'(by simp) =
      (List.ofFn ![a0, a1, b0, b1, b2, b3])[j.1]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact hEq
  exact Fin.ext ((hnd2.getElem_inj_iff).mp hget)

private lemma inj_vec_3_3 {U : Type} {P Q : Finset U} (hd : Disjoint P Q)
    {a0 b0 b1 b2 c1 c2 : U}
    (ha0 : a0 ∈ P) (hc1 : c1 ∈ P) (hc2 : c2 ∈ P)
    (hb0 : b0 ∈ Q) (hb1 : b1 ∈ Q) (hb2 : b2 ∈ Q)
    (hac1 : a0 ≠ c1) (hac2 : a0 ≠ c2) (hc12 : c1 ≠ c2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    Function.Injective ![a0, b0, b1, b2, c1, c2] := by
  have hpq : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnd : ([a0, b0, b1, b2, c1, c2] : List U).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hpq _ ha0 _ hb0, hpq _ ha0 _ hb1, hpq _ ha0 _ hb2, hac1, hac2⟩,
      ⟨hb01, hb02, (hpq _ hc1 _ hb0).symm, (hpq _ hc2 _ hb0).symm⟩,
      ⟨hb12, (hpq _ hc1 _ hb1).symm, (hpq _ hc2 _ hb1).symm⟩,
      ⟨(hpq _ hc1 _ hb2).symm, (hpq _ hc2 _ hb2).symm⟩, hc12⟩
  have hof : List.ofFn ![a0, b0, b1, b2, c1, c2] = [a0, b0, b1, b2, c1, c2] := rfl
  have hnd2 : (List.ofFn ![a0, b0, b1, b2, c1, c2]).Nodup := hof.symm ▸ hnd
  intro i j hEq
  have hget : (List.ofFn ![a0, b0, b1, b2, c1, c2])[i.1]'(by simp) =
      (List.ofFn ![a0, b0, b1, b2, c1, c2])[j.1]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact hEq
  exact Fin.ext ((hnd2.getElem_inj_iff).mp hget)

private lemma inj_vec_2_5 {U : Type} {X Y : Finset U} (hd : Disjoint X Y)
    {a0 a1 b0 b1 b2 b3 b4 : U}
    (ha0 : a0 ∈ X) (ha1 : a1 ∈ X)
    (hb0 : b0 ∈ Y) (hb1 : b1 ∈ Y) (hb2 : b2 ∈ Y) (hb3 : b3 ∈ Y) (hb4 : b4 ∈ Y)
    (ha01 : a0 ≠ a1)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3) (hb04 : b0 ≠ b4)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb14 : b1 ≠ b4)
    (hb23 : b2 ≠ b3) (hb24 : b2 ≠ b4) (hb34 : b3 ≠ b4) :
    Function.Injective ![a0, a1, b0, b1, b2, b3, b4] := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnd : ([a0, a1, b0, b1, b2, b3, b4] : List U).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha01, hxy _ ha0 _ hb0, hxy _ ha0 _ hb1, hxy _ ha0 _ hb2, hxy _ ha0 _ hb3, hxy _ ha0 _ hb4⟩,
      ⟨hxy _ ha1 _ hb0, hxy _ ha1 _ hb1, hxy _ ha1 _ hb2, hxy _ ha1 _ hb3, hxy _ ha1 _ hb4⟩,
      ⟨hb01, hb02, hb03, hb04⟩, ⟨hb12, hb13, hb14⟩, ⟨hb23, hb24⟩, hb34⟩
  have hof : List.ofFn ![a0, a1, b0, b1, b2, b3, b4] = [a0, a1, b0, b1, b2, b3, b4] := rfl
  have hnd2 : (List.ofFn ![a0, a1, b0, b1, b2, b3, b4]).Nodup := hof.symm ▸ hnd
  intro i j hEq
  have hget : (List.ofFn ![a0, a1, b0, b1, b2, b3, b4])[i.1]'(by simp) =
      (List.ofFn ![a0, a1, b0, b1, b2, b3, b4])[j.1]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact hEq
  exact Fin.ext ((hnd2.getElem_inj_iff).mp hget)

private lemma inj_vec_3_4 {U : Type} {X Y : Finset U} (hd : Disjoint X Y)
    {a0 a1 a2 b0 b1 b2 b3 : U}
    (ha0 : a0 ∈ X) (ha1 : a1 ∈ X) (ha2 : a2 ∈ X)
    (hb0 : b0 ∈ Y) (hb1 : b1 ∈ Y) (hb2 : b2 ∈ Y) (hb3 : b3 ∈ Y)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    Function.Injective ![a0, a1, a2, b0, b1, b2, b3] := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnd : ([a0, a1, a2, b0, b1, b2, b3] : List U).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha01, ha02, hxy _ ha0 _ hb0, hxy _ ha0 _ hb1, hxy _ ha0 _ hb2, hxy _ ha0 _ hb3⟩,
      ⟨ha12, hxy _ ha1 _ hb0, hxy _ ha1 _ hb1, hxy _ ha1 _ hb2, hxy _ ha1 _ hb3⟩,
      ⟨hxy _ ha2 _ hb0, hxy _ ha2 _ hb1, hxy _ ha2 _ hb2, hxy _ ha2 _ hb3⟩,
      ⟨hb01, hb02, hb03⟩, ⟨hb12, hb13⟩, hb23⟩
  have hof : List.ofFn ![a0, a1, a2, b0, b1, b2, b3] = [a0, a1, a2, b0, b1, b2, b3] := rfl
  have hnd2 : (List.ofFn ![a0, a1, a2, b0, b1, b2, b3]).Nodup := hof.symm ▸ hnd
  intro i j hEq
  have hget : (List.ofFn ![a0, a1, a2, b0, b1, b2, b3])[i.1]'(by simp) =
      (List.ofFn ![a0, a1, a2, b0, b1, b2, b3])[j.1]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact hEq
  exact Fin.ext ((hnd2.getElem_inj_iff).mp hget)

private lemma iso_of_card_six_non_basic {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV6 : Fintype.card V = 6) (hW6 : Fintype.card W = 6)
    {A B : Finset V} {A' B' : Finset W}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v)
    (hdisj' : Disjoint A' B') (huniv' : A' ∪ B' = Finset.univ)
    (hA'_ind : ∀ u ∈ A', ∀ v ∈ A', ¬ T'.Adj u v) (hB'_ind : ∀ u ∈ B', ∀ v ∈ B', ¬ T'.Adj u v)
    (hA2 : 2 ≤ A.card) (hAleB : A.card ≤ B.card)
    (hAeq : A.card = A'.card) (hBeq : B.card = B'.card)
    (hgt_path : 4 < ∑ v : V, Nat.choose (T.degree v) 2)
    (hlt_dstar : ∑ v : V, Nat.choose (T.degree v) 2 < Nat.choose A.card 2 + Nat.choose B.card 2)
    (hsum_eq : ∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2) :
    Nonempty (T ≃g T') := by
  have hAB6 : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, hV6]
  have hcases : (A.card = 2 ∧ B.card = 4) ∨ (A.card = 3 ∧ B.card = 3) := by omega
  rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- (2, 4): unique spider (2, 2, 1)! Extract Fin 6 ≃ V for any such tree!
    have hex24 : ∀ {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
        (hU6 : Fintype.card U = 6) (X Y : Finset U),
        Disjoint X Y → X ∪ Y = Finset.univ →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        X.card = 2 → Y.card = 4 →
        4 < ∑ v : U, Nat.choose (G.degree v) 2 →
        ∑ v : U, Nat.choose (G.degree v) 2 < 7 →
        ∃ e : Fin 6 ≃ U,
          G.Adj (e 0) (e 2) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 0) (e 3) ∧
          G.Adj (e 0) (e 4) ∧ G.Adj (e 1) (e 5) := by
      intro U _ G hG hU6 X Y hd hu hXi hYi hXc hYc hgt hlt
      have hsd := bipartition_sum_deg hG hd hu hXi hYi
      have hpos : ∀ v : U, 1 ≤ G.degree v := tree_deg_pos hG (by omega)
      obtain ⟨x1, x2, hx12, hXeq⟩ := Finset.card_eq_two.mp hXc
      have hxsum : G.degree x1 + G.degree x2 = 5 := by
        have := hsd.1; rw [hXeq, Finset.sum_pair hx12, hU6] at this; exact this
      have hpx1 := hpos x1; have hpx2 := hpos x2
      -- Y has 4 elements with sum of degrees = 5, so exactly one of degree 2 and three of degree 1
      have hex_y2 : ∃ y2 ∈ Y, G.degree y2 = 2 := by
        by_contra h; push Not at h
        have hY1 : ∀ y ∈ Y, G.degree y = 1 ∨ 3 ≤ G.degree y := fun y hy => by
          have := hpos y; have := h y hy; omega
        by_cases hall1 : ∀ y ∈ Y, G.degree y = 1
        · have hs : ∑ y ∈ Y, G.degree y = 4 := by
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, hYc]; simp
          omega
        · push Not at hall1; obtain ⟨y0, hy0, hne1⟩ := hall1
          have hge3 : 3 ≤ G.degree y0 := (hY1 y0 hy0).resolve_left hne1
          have hrest : 3 ≤ ∑ y ∈ Y.erase y0, G.degree y := by
            calc
              3 = ∑ _y ∈ Y.erase y0, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy0, hYc]; simp
              _ ≤ ∑ y ∈ Y.erase y0, G.degree y := Finset.sum_le_sum fun y _ => hpos y
          have htot := Finset.add_sum_erase Y (fun v => G.degree v) hy0
          omega
      obtain ⟨y2, hy2Y, hdy2⟩ := hex_y2
      have hy_other1 : ∀ y ∈ Y.erase y2, G.degree y = 1 := by
        intro y hy
        by_contra hne
        have hge2 : 2 ≤ G.degree y := by have := hpos y; omega
        have hrest : 2 ≤ ∑ z ∈ (Y.erase y2).erase y, G.degree z := by
          calc
            2 = ∑ _z ∈ (Y.erase y2).erase y, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hy2Y, hYc]; simp
            _ ≤ _ := Finset.sum_le_sum fun z _ => hpos z
        have h1 := Finset.add_sum_erase (Y.erase y2) (fun v => G.degree v) hy
        have h2 := Finset.add_sum_erase Y (fun v => G.degree v) hy2Y
        omega
      have hYsumC2 : ∑ y ∈ Y, Nat.choose (G.degree y) 2 = 1 := by
        rw [← Finset.add_sum_erase Y (fun y => Nat.choose (G.degree y) 2) hy2Y, hdy2]
        have h0 : ∑ y ∈ Y.erase y2, Nat.choose (G.degree y) 2 = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [hy_other1 y hy]; simp
        rw [h0]; rfl
      have hXsumC2 : Nat.choose (G.degree x1) 2 + Nat.choose (G.degree x2) 2 = 4 := by
        have htot : ∑ v : U, Nat.choose (G.degree v) 2 =
            ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
          rw [← Finset.sum_union hd, hu]
        rw [hXeq, Finset.sum_pair hx12, hYsumC2] at htot
        have : (G.degree x1 = 1 ∧ G.degree x2 = 4) ∨ (G.degree x1 = 4 ∧ G.degree x2 = 1) ∨
            (G.degree x1 = 2 ∧ G.degree x2 = 3) ∨ (G.degree x1 = 3 ∧ G.degree x2 = 2) := by omega
        rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b] at htot
          have hc4 : Nat.choose 4 2 = 6 := by decide
          have hc1 : Nat.choose 1 2 = 0 := by decide
          omega
        · rw [a, b] at htot
          have hc4 : Nat.choose 4 2 = 6 := by decide
          have hc1 : Nat.choose 1 2 = 0 := by decide
          omega
        · rw [a, b]; rfl
        · rw [a, b]; rfl
      have hdeg32 : (G.degree x1 = 3 ∧ G.degree x2 = 2) ∨ (G.degree x1 = 2 ∧ G.degree x2 = 3) := by
        have : (G.degree x1 = 1 ∧ G.degree x2 = 4) ∨ (G.degree x1 = 4 ∧ G.degree x2 = 1) ∨
            (G.degree x1 = 2 ∧ G.degree x2 = 3) ∨ (G.degree x1 = 3 ∧ G.degree x2 = 2) := by omega
        rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b] at hXsumC2; norm_num [Nat.choose_two_right] at hXsumC2
        · rw [a, b] at hXsumC2; norm_num [Nat.choose_two_right] at hXsumC2
        · exact Or.inr ⟨a, b⟩
        · exact Or.inl ⟨a, b⟩
      obtain ⟨a0, a1, ha01, hXab, hda0, hda1⟩ :
          ∃ a0 a1 : U, a0 ≠ a1 ∧ X = {a0, a1} ∧ G.degree a0 = 3 ∧ G.degree a1 = 2 := by
        rcases hdeg32 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨x1, x2, hx12, hXeq, h1, h2⟩
        · exact ⟨x2, x1, hx12.symm, by rw [hXeq, Finset.pair_comm], h2, h1⟩
      -- y2 has degree 2 and neighbors ⊆ X = {a0, a1}, so y2 is adj to BOTH a0 and a1!
      have hy2_nbr : G.neighborFinset y2 = {a0, a1} := by
        have hsub := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi y2 hy2Y
        rw [hXab] at hsub
        exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy2, Finset.card_pair ha01])
      have ha0_y2 : G.Adj a0 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
      have ha1_y2 : G.Adj a1 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
      -- a0 has 2 neighbors in Y.erase y2, a1 has 1 neighbor in Y.erase y2, disjoint (since deg = 1 in Y.erase y2)!
      have hN0_sub : (G.neighborFinset a0).erase y2 ⊆ Y.erase y2 :=
        Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi a0 (hXab ▸ by simp))
      have hN0_card : ((G.neighborFinset a0).erase y2).card = 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_y2),
          SimpleGraph.card_neighborFinset_eq_degree, hda0]
      obtain ⟨b0, b1, hb01, hN0_eq⟩ := Finset.card_eq_two.mp hN0_card
      have hN1_card : ((G.neighborFinset a1).erase y2).card = 1 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_y2),
          SimpleGraph.card_neighborFinset_eq_degree, hda1]
      obtain ⟨b2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_card
      have hb0_mem : b0 ∈ (G.neighborFinset a0).erase y2 := hN0_eq ▸ by simp
      have hb1_mem : b1 ∈ (G.neighborFinset a0).erase y2 := hN0_eq ▸ by simp
      have hb2_mem : b2 ∈ (G.neighborFinset a1).erase y2 := hN1_eq ▸ by simp
      have hb0_Y : b0 ∈ Y.erase y2 := hN0_sub hb0_mem
      have hb1_Y : b1 ∈ Y.erase y2 := hN0_sub hb1_mem
      have hb2_Y : b2 ∈ Y.erase y2 :=
        Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi a1 (hXab ▸ by simp)) hb2_mem
      have ha0_b0 : G.Adj a0 b0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb0_mem)
      have ha0_b1 : G.Adj a0 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1_mem)
      have ha1_b2 : G.Adj a1 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2_mem)
      have hb2_ne0 : b2 ≠ b0 := by
        intro heq; subst heq
        have hd1 := hy_other1 b2 hb2_Y
        have h2 : ({a0, a1} : Finset U) ⊆ G.neighborFinset b2 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b0.symm
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_b2.symm
        have hc := Finset.card_le_card h2
        rw [Finset.card_pair ha01, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
      have hb2_ne1 : b2 ≠ b1 := by
        intro heq; subst heq
        have hd1 := hy_other1 b2 hb2_Y
        have h2 : ({a0, a1} : Finset U) ⊆ G.neighborFinset b2 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b1.symm
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_b2.symm
        have hc := Finset.card_le_card h2
        rw [Finset.card_pair ha01, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
      have hdisj_xy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
      have hX0 : a0 ∈ X := hXab ▸ by simp
      have hX1 : a1 ∈ X := hXab ▸ by simp
      have hb0_inY : b0 ∈ Y := Finset.mem_of_mem_erase hb0_Y
      have hb1_inY : b1 ∈ Y := Finset.mem_of_mem_erase hb1_Y
      have hb2_inY : b2 ∈ Y := Finset.mem_of_mem_erase hb2_Y
      have hinj : Function.Injective ![a0, a1, y2, b0, b1, b2] :=
        inj_vec_2_4 hd hX0 hX1 hy2Y hb0_inY hb1_inY hb2_inY ha01
          (Finset.ne_of_mem_erase hb0_Y).symm (Finset.ne_of_mem_erase hb1_Y).symm
          (Finset.ne_of_mem_erase hb2_Y).symm hb01 hb2_ne0.symm hb2_ne1.symm
      exact ⟨Equiv.ofBijective ![a0, a1, y2, b0, b1, b2] ((Fintype.bijective_iff_injective_and_card ![a0, a1, y2, b0, b1, b2]).mpr ⟨hinj, by simp [hU6]⟩),
        ha0_y2, ha1_y2, ha0_b0, ha0_b1, ha1_b2⟩
    have hlt7 : ∑ v : V, Nat.choose (T.degree v) 2 < 7 := by
      rw [hA, hB] at hlt_dstar; exact hlt_dstar
    obtain ⟨eV, hV1, hV2, hV3, hV4, hV5⟩ :=
      hex24 T hT hV6 A B hdisj huniv hA_ind hB_ind hA hB hgt_path hlt7
    obtain ⟨eW, hW1, hW2, hW3, hW4, hW5⟩ :=
      hex24 T' hT' hW6 A' B' hdisj' huniv' hA'_ind hB'_ind (hAeq ▸ hA) (hBeq ▸ hB)
        (hsum_eq ▸ hgt_path) (hsum_eq ▸ hlt7)
    let E : Finset (Fin 6 × Fin 6) := {(0, 2), (1, 2), (0, 3), (0, 4), (1, 5)}
    refine iso_of_edges_subset T T' hT hT' hV6 hW6 eV eW E (by decide) (by decide) ?_ ?_
    · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- (3, 3): unique tree (spider (3, 1, 1))! One side has (3, 1, 1), the other has (2, 2, 1)!
    have hex33 : ∀ {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
        (hU6 : Fintype.card U = 6) (X Y : Finset U),
        Disjoint X Y → X ∪ Y = Finset.univ →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        X.card = 3 → Y.card = 3 →
        ∑ v : U, Nat.choose (G.degree v) 2 = 5 →
        ∃ e : Fin 6 ≃ U,
          G.Adj (e 0) (e 1) ∧ G.Adj (e 0) (e 2) ∧ G.Adj (e 0) (e 3) ∧
          G.Adj (e 1) (e 4) ∧ G.Adj (e 2) (e 5) := by
      intro U _ G hG hU6 X Y hd hu hXi hYi hXc hYc hsum5
      have hsd := bipartition_sum_deg hG hd hu hXi hYi
      have hpos : ∀ v : U, 1 ≤ G.degree v := tree_deg_pos hG (by omega)
      -- Helper: any 3-set with deg sum 5 has either (3,1,1) [sumC2=3] or (2,2,1) [sumC2=2]
      have h3class : ∀ Z : Finset U, Z.card = 3 → ∑ z ∈ Z, G.degree z = 5 →
          (∑ z ∈ Z, Nat.choose (G.degree z) 2 = 3 ∧
            ∃ z0 z1 z2, z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧ Z = {z0, z1, z2} ∧
              G.degree z0 = 3 ∧ G.degree z1 = 1 ∧ G.degree z2 = 1) ∨
          (∑ z ∈ Z, Nat.choose (G.degree z) 2 = 2 ∧
            ∃ z0 z1 z2, z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧ Z = {z0, z1, z2} ∧
              G.degree z0 = 2 ∧ G.degree z1 = 2 ∧ G.degree z2 = 1) := by
        intro Z hZc hZs
        obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hZc
        rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw] at hZs
        have hpu := hpos u; have hpv := hpos v; have hpw := hpos w
        have hsum_c : ∑ z ∈ ({u, v, w} : Finset U), Nat.choose (G.degree z) 2 =
            Nat.choose (G.degree u) 2 + Nat.choose (G.degree v) 2 + Nat.choose (G.degree w) 2 := by
          rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]; ring
        have hc : (G.degree u = 3 ∧ G.degree v = 1 ∧ G.degree w = 1) ∨
            (G.degree u = 1 ∧ G.degree v = 3 ∧ G.degree w = 1) ∨
            (G.degree u = 1 ∧ G.degree v = 1 ∧ G.degree w = 3) ∨
            (G.degree u = 2 ∧ G.degree v = 2 ∧ G.degree w = 1) ∨
            (G.degree u = 2 ∧ G.degree v = 1 ∧ G.degree w = 2) ∨
            (G.degree u = 1 ∧ G.degree v = 2 ∧ G.degree w = 2) := by omega
        rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · left; exact ⟨by rw [hsum_c, a, b, c]; rfl, u, v, w, huv, huw, hvw, rfl, a, b, c⟩
        · left; exact ⟨by rw [hsum_c, a, b, c]; rfl, v, u, w, huv.symm, hvw, huw, by ext z; simp; tauto, b, a, c⟩
        · left; exact ⟨by rw [hsum_c, a, b, c]; rfl, w, u, v, huw.symm, hvw.symm, huv, by ext z; simp; tauto, c, a, b⟩
        · right; exact ⟨by rw [hsum_c, a, b, c]; rfl, u, v, w, huv, huw, hvw, rfl, a, b, c⟩
        · right; exact ⟨by rw [hsum_c, a, b, c]; rfl, u, w, v, huw, huv, hvw.symm, by ext z; simp; tauto, a, c, b⟩
        · right; exact ⟨by rw [hsum_c, a, b, c]; rfl, v, w, u, hvw, huv.symm, huw.symm, by ext z; simp; tauto, b, c, a⟩
      have hbuild : ∀ (P Q : Finset U), Disjoint P Q → P ∪ Q = Finset.univ →
          (∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) → (∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b) →
          (∃ a0 a1 a2, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ P = {a0, a1, a2} ∧
            G.degree a0 = 3 ∧ G.degree a1 = 1 ∧ G.degree a2 = 1) →
          (∃ b0 b1 b2, b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ Q = {b0, b1, b2} ∧
            G.degree b0 = 2 ∧ G.degree b1 = 2 ∧ G.degree b2 = 1) →
          ∃ e : Fin 6 ≃ U,
            G.Adj (e 0) (e 1) ∧ G.Adj (e 0) (e 2) ∧ G.Adj (e 0) (e 3) ∧
            G.Adj (e 1) (e 4) ∧ G.Adj (e 2) (e 5) := by
        rintro P Q hPQ hPQu hPi hQi ⟨a0, a1, a2, ha01, ha02, ha12, hPeq, hda0, hda1, hda2⟩
          ⟨b0, b1, b2, hb01, hb02, hb12, hQeq, hdb0, hdb1, hdb2⟩
        have hQa0 : G.neighborFinset a0 = Q := by
          have hsub := bipartition_neighbor_subset hPQu hPi a0 (hPeq ▸ by simp)
          exact Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hda0, hQeq,
              Finset.card_insert_of_notMem (by simp [hb01, hb02]), Finset.card_pair hb12])
        have ha0_b0 : G.Adj a0 b0 := by rw [← SimpleGraph.mem_neighborFinset, hQa0, hQeq]; simp
        have ha0_b1 : G.Adj a0 b1 := by rw [← SimpleGraph.mem_neighborFinset, hQa0, hQeq]; simp
        have ha0_b2 : G.Adj a0 b2 := by rw [← SimpleGraph.mem_neighborFinset, hQa0, hQeq]; simp
        have hb0_card : ((G.neighborFinset b0).erase a0).card = 1 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b0.symm),
            SimpleGraph.card_neighborFinset_eq_degree, hdb0]
        obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hb0_card
        have hb1_card : ((G.neighborFinset b1).erase a0).card = 1 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b1.symm),
            SimpleGraph.card_neighborFinset_eq_degree, hdb1]
        obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp hb1_card
        have hc1_mem : c1 ∈ (G.neighborFinset b0).erase a0 := hc1_eq ▸ by simp
        have hc2_mem : c2 ∈ (G.neighborFinset b1).erase a0 := hc2_eq ▸ by simp
        have hb0_c1 : G.Adj b0 c1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hc1_mem)
        have hb1_c2 : G.Adj b1 c2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hc2_mem)
        have hc1_P : c1 ∈ P.erase a0 :=
          Finset.erase_subset_erase a0 (bipartition_neighbor_subset (Finset.union_comm P Q ▸ hPQu) hQi b0 (hQeq ▸ by simp)) hc1_mem
        have hc2_P : c2 ∈ P.erase a0 :=
          Finset.erase_subset_erase a0 (bipartition_neighbor_subset (Finset.union_comm P Q ▸ hPQu) hQi b1 (hQeq ▸ by simp)) hc2_mem
        have hc1_deg1 : G.degree c1 = 1 := by
          have hm := Finset.mem_of_mem_erase hc1_P; have hne := Finset.ne_of_mem_erase hc1_P
          rw [hPeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact hda1
          · exact hda2
        have hc12 : c1 ≠ c2 := by
          intro heq; subst heq
          have h2 : ({b0, b1} : Finset U) ⊆ G.neighborFinset c1 := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb0_c1.symm
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb1_c2.symm
          have hc := Finset.card_le_card h2
          rw [Finset.card_pair hb01, SimpleGraph.card_neighborFinset_eq_degree, hc1_deg1] at hc; omega
        have hdisj_pq : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hPQ hx (h ▸ hy)
        have ha0P : a0 ∈ P := hPeq ▸ by simp
        have hc1P : c1 ∈ P := Finset.mem_of_mem_erase hc1_P
        have hc2P : c2 ∈ P := Finset.mem_of_mem_erase hc2_P
        have hb0Q : b0 ∈ Q := hQeq ▸ by simp
        have hb1Q : b1 ∈ Q := hQeq ▸ by simp
        have hb2Q : b2 ∈ Q := hQeq ▸ by simp
        have hinj : Function.Injective ![a0, b0, b1, b2, c1, c2] :=
          inj_vec_3_3 hPQ ha0P hc1P hc2P hb0Q hb1Q hb2Q
            (Finset.ne_of_mem_erase hc1_P).symm (Finset.ne_of_mem_erase hc2_P).symm hc12
            hb01 hb02 hb12
        exact ⟨Equiv.ofBijective ![a0, b0, b1, b2, c1, c2] ((Fintype.bijective_iff_injective_and_card ![a0, b0, b1, b2, c1, c2]).mpr ⟨hinj, by simp [hU6]⟩),
          ha0_b0, ha0_b1, ha0_b2, hb0_c1, hb1_c2⟩
      have htot : ∑ v : U, Nat.choose (G.degree v) 2 =
          ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
        rw [← Finset.sum_union hd, hu]
      rcases h3class X hXc (by omega) with ⟨hX3, hXp⟩ | ⟨hX2, hXp⟩ <;>
        rcases h3class Y hYc (by omega) with ⟨hY3, hYp⟩ | ⟨hY2, hYp⟩
      · omega
      · exact hbuild X Y hd hu hXi hYi hXp hYp
      · exact hbuild Y X hd.symm (Finset.union_comm X Y ▸ hu) hYi hXi hYp hXp
      · omega
    have hsum5 : ∑ v : V, Nat.choose (T.degree v) 2 = 5 := by
      rw [hA, hB] at hlt_dstar; norm_num at hlt_dstar; omega
    obtain ⟨eV, hV1, hV2, hV3, hV4, hV5⟩ := hex33 T hT hV6 A B hdisj huniv hA_ind hB_ind hA hB hsum5
    obtain ⟨eW, hW1, hW2, hW3, hW4, hW5⟩ :=
      hex33 T' hT' hW6 A' B' hdisj' huniv' hA'_ind hB'_ind (hAeq ▸ hA) (hBeq ▸ hB) (hsum_eq ▸ hsum5)
    let E : Finset (Fin 6 × Fin 6) := {(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)}
    refine iso_of_edges_subset T T' hT hT' hV6 hW6 eV eW E (by decide) (by decide) ?_ ?_
    · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma extract_card7_25 {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (X Y : Finset U)
    (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (hXi : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hXc : X.card = 2) (hYc : Y.card = 5)
    (hgt : 5 < ∑ v : U, Nat.choose (G.degree v) 2)
    (hlt : ∑ v : U, Nat.choose (G.degree v) 2 < 11) :
    (∑ v : U, Nat.choose (G.degree v) 2 = 8 ∧
      ∃ e : Fin 7 ≃ U, G.Adj (e 0) (e 2) ∧ G.Adj (e 1) (e 2) ∧
        G.Adj (e 0) (e 3) ∧ G.Adj (e 0) (e 4) ∧ G.Adj (e 0) (e 5) ∧ G.Adj (e 1) (e 6)) ∨
    (∑ v : U, Nat.choose (G.degree v) 2 = 7 ∧
      ∃ e : Fin 7 ≃ U, G.Adj (e 0) (e 2) ∧ G.Adj (e 1) (e 2) ∧
        G.Adj (e 0) (e 3) ∧ G.Adj (e 0) (e 4) ∧ G.Adj (e 1) (e 5) ∧ G.Adj (e 1) (e 6)) := by
      have hsd := bipartition_sum_deg hG hd hu hXi hYi
      have hpos : ∀ v : U, 1 ≤ G.degree v := tree_deg_pos hG (by omega)
      -- Y has 5 elements with deg sum 6, so one deg 2 and four deg 1
      have hex_y2 : ∃ y2 ∈ Y, G.degree y2 = 2 := by
        by_contra h; push Not at h
        by_cases hall1 : ∀ y ∈ Y, G.degree y = 1
        · have hs : ∑ y ∈ Y, G.degree y = 5 := by
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, hYc]; simp
          omega
        · push Not at hall1; obtain ⟨y0, hy0, hne1⟩ := hall1
          have hge3 : 3 ≤ G.degree y0 := by have := hpos y0; have := h y0 hy0; omega
          have hrest : 4 ≤ ∑ y ∈ Y.erase y0, G.degree y := by
            calc
              4 = ∑ _y ∈ Y.erase y0, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy0, hYc]; simp
              _ ≤ _ := Finset.sum_le_sum fun y _ => hpos y
          have htot := Finset.add_sum_erase Y (fun v => G.degree v) hy0
          omega
      obtain ⟨y2, hy2Y, hdy2⟩ := hex_y2
      have hy_other1 : ∀ y ∈ Y.erase y2, G.degree y = 1 := by
        intro y hy; by_contra hne
        have hge2 : 2 ≤ G.degree y := by have := hpos y; omega
        have hrest : 3 ≤ ∑ z ∈ (Y.erase y2).erase y, G.degree z := by
          calc
            3 = ∑ _z ∈ (Y.erase y2).erase y, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hy2Y, hYc]; simp
            _ ≤ _ := Finset.sum_le_sum fun z _ => hpos z
        have h1 := Finset.add_sum_erase (Y.erase y2) (fun v => G.degree v) hy
        have h2 := Finset.add_sum_erase Y (fun v => G.degree v) hy2Y
        omega
      have hYsumC2 : ∑ y ∈ Y, Nat.choose (G.degree y) 2 = 1 := by
        rw [← Finset.add_sum_erase Y (fun y => Nat.choose (G.degree y) 2) hy2Y, hdy2]
        have h0 : ∑ y ∈ Y.erase y2, Nat.choose (G.degree y) 2 = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [hy_other1 y hy]; simp
        rw [h0]; rfl
      obtain ⟨x1, x2, hx12, hXeq⟩ := Finset.card_eq_two.mp hXc
      have hxsum : G.degree x1 + G.degree x2 = 6 := by
        have := hsd.1; rw [hXeq, Finset.sum_pair hx12, hU7] at this; exact this
      have hpx1 := hpos x1; have hpx2 := hpos x2
      have htot : ∑ v : U, Nat.choose (G.degree v) 2 =
          Nat.choose (G.degree x1) 2 + Nat.choose (G.degree x2) 2 + 1 := by
        have hsp : ∑ v : U, Nat.choose (G.degree v) 2 =
            ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
          rw [← Finset.sum_union hd, hu]
        rw [hsp, hXeq, Finset.sum_pair hx12, hYsumC2]
      have hdeg_cases : (G.degree x1 = 4 ∧ G.degree x2 = 2) ∨
          (G.degree x1 = 2 ∧ G.degree x2 = 4) ∨ (G.degree x1 = 3 ∧ G.degree x2 = 3) := by
        have h5 : (G.degree x1 = 1 ∧ G.degree x2 = 5) ∨ (G.degree x1 = 5 ∧ G.degree x2 = 1) ∨
            (G.degree x1 = 4 ∧ G.degree x2 = 2) ∨ (G.degree x1 = 2 ∧ G.degree x2 = 4) ∨
            (G.degree x1 = 3 ∧ G.degree x2 = 3) := by omega
        rcases h5 with ⟨a, b⟩ | ⟨a, b⟩ | h | h | h
        · rw [a, b] at htot
          have hc5 : Nat.choose 5 2 = 10 := by decide
          have hc1 : Nat.choose 1 2 = 0 := by decide
          omega
        · rw [a, b] at htot
          have hc5 : Nat.choose 5 2 = 10 := by decide
          have hc1 : Nat.choose 1 2 = 0 := by decide
          omega
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hdisj_xy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
      rcases hdeg_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- (4, 2): a0 = x1 (deg 4), a1 = x2 (deg 2)
        left
        refine ⟨by rw [htot, h1, h2]; rfl, ?_⟩
        have hy2_nbr : G.neighborFinset y2 = {x1, x2} := by
          have hsub := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi y2 hy2Y
          rw [hXeq] at hsub
          exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy2, Finset.card_pair hx12])
        have hx1_y2 : G.Adj x1 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hx2_y2 : G.Adj x2 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hN1_card : ((G.neighborFinset x1).erase y2).card = 3 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx1_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h1]
        obtain ⟨b0, b1, b2, hb01, hb02, hb12, hN1_eq⟩ := Finset.card_eq_three.mp hN1_card
        have hN2_card : ((G.neighborFinset x2).erase y2).card = 1 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx2_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h2]
        obtain ⟨b3, hN2_eq⟩ := Finset.card_eq_one.mp hN2_card
        have hsub1 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x1 (hXeq ▸ by simp))
        have hsub2 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x2 (hXeq ▸ by simp))
        have hb0m : b0 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hb1m : b1 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hb2m : b2 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hb3m : b3 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hx1_b0 : G.Adj x1 b0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb0m)
        have hx1_b1 : G.Adj x1 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1m)
        have hx1_b2 : G.Adj x1 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2m)
        have hx2_b3 : G.Adj x2 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb3m)
        have hne_b3 : ∀ z ∈ (G.neighborFinset x1).erase y2, b3 ≠ z := by
          intro z hz heq; subst heq
          have hd1 := hy_other1 b3 (hsub2 hb3m)
          have hsub : ({x1, x2} : Finset U) ⊆ G.neighborFinset b3 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz)).symm
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hx2_b3.symm
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hx12, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
        have hb30 : b3 ≠ b0 := hne_b3 b0 hb0m
        have hb31 : b3 ≠ b1 := hne_b3 b1 hb1m
        have hb32 : b3 ≠ b2 := hne_b3 b2 hb2m
        have hX1 : x1 ∈ X := hXeq ▸ by simp
        have hX2 : x2 ∈ X := hXeq ▸ by simp
        have hb0Y : b0 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb0m)
        have hb1Y : b1 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb1m)
        have hb2Y : b2 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb2m)
        have hb3Y : b3 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb3m)
        have hinj : Function.Injective ![x1, x2, y2, b0, b1, b2, b3] :=
          inj_vec_2_5 hd hX1 hX2 hy2Y hb0Y hb1Y hb2Y hb3Y hx12
            (Finset.ne_of_mem_erase hb0m).symm (Finset.ne_of_mem_erase hb1m).symm
            (Finset.ne_of_mem_erase hb2m).symm (Finset.ne_of_mem_erase hb3m).symm
            hb01 hb02 hb30.symm hb12 hb31.symm hb32.symm
        exact ⟨Equiv.ofBijective ![x1, x2, y2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![x1, x2, y2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩),
          hx1_y2, hx2_y2, hx1_b0, hx1_b1, hx1_b2, hx2_b3⟩
      · -- (2, 4): symmetric, a0 = x2 (deg 4), a1 = x1 (deg 2)
        left
        refine ⟨by rw [htot, h1, h2]; rfl, ?_⟩
        have hy2_nbr : G.neighborFinset y2 = {x2, x1} := by
          have hsub := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi y2 hy2Y
          rw [hXeq, Finset.pair_comm] at hsub
          exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy2, Finset.card_pair hx12.symm])
        have hx2_y2 : G.Adj x2 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hx1_y2 : G.Adj x1 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hN2_card : ((G.neighborFinset x2).erase y2).card = 3 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx2_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h2]
        obtain ⟨b0, b1, b2, hb01, hb02, hb12, hN2_eq⟩ := Finset.card_eq_three.mp hN2_card
        have hN1_card : ((G.neighborFinset x1).erase y2).card = 1 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx1_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h1]
        obtain ⟨b3, hN1_eq⟩ := Finset.card_eq_one.mp hN1_card
        have hsub2 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x2 (hXeq ▸ by simp))
        have hsub1 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x1 (hXeq ▸ by simp))
        have hb0m : b0 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hb1m : b1 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hb2m : b2 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hb3m : b3 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hx2_b0 : G.Adj x2 b0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb0m)
        have hx2_b1 : G.Adj x2 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1m)
        have hx2_b2 : G.Adj x2 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2m)
        have hx1_b3 : G.Adj x1 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb3m)
        have hne_b3 : ∀ z ∈ (G.neighborFinset x2).erase y2, b3 ≠ z := by
          intro z hz heq; subst heq
          have hd1 := hy_other1 b3 (hsub1 hb3m)
          have hsub : ({x1, x2} : Finset U) ⊆ G.neighborFinset b3 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1_b3.symm
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz)).symm
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hx12, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
        have hb30 : b3 ≠ b0 := hne_b3 b0 hb0m
        have hb31 : b3 ≠ b1 := hne_b3 b1 hb1m
        have hb32 : b3 ≠ b2 := hne_b3 b2 hb2m
        have hX1 : x1 ∈ X := hXeq ▸ by simp
        have hX2 : x2 ∈ X := hXeq ▸ by simp
        have hb0Y : b0 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb0m)
        have hb1Y : b1 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb1m)
        have hb2Y : b2 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb2m)
        have hb3Y : b3 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb3m)
        have hinj : Function.Injective ![x2, x1, y2, b0, b1, b2, b3] :=
          inj_vec_2_5 hd hX2 hX1 hy2Y hb0Y hb1Y hb2Y hb3Y hx12.symm
            (Finset.ne_of_mem_erase hb0m).symm (Finset.ne_of_mem_erase hb1m).symm
            (Finset.ne_of_mem_erase hb2m).symm (Finset.ne_of_mem_erase hb3m).symm
            hb01 hb02 hb30.symm hb12 hb31.symm hb32.symm
        exact ⟨Equiv.ofBijective ![x2, x1, y2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![x2, x1, y2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩),
          hx2_y2, hx1_y2, hx2_b0, hx2_b1, hx2_b2, hx1_b3⟩
      · -- (3, 3): x1 (deg 3), x2 (deg 3)
        right
        refine ⟨by rw [htot, h1, h2]; rfl, ?_⟩
        have hy2_nbr : G.neighborFinset y2 = {x1, x2} := by
          have hsub := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi y2 hy2Y
          rw [hXeq] at hsub
          exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy2, Finset.card_pair hx12])
        have hx1_y2 : G.Adj x1 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hx2_y2 : G.Adj x2 y2 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hy2_nbr]; simp
        have hN1_card : ((G.neighborFinset x1).erase y2).card = 2 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx1_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h1]
        obtain ⟨b0, b1, hb01, hN1_eq⟩ := Finset.card_eq_two.mp hN1_card
        have hN2_card : ((G.neighborFinset x2).erase y2).card = 2 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx2_y2),
            SimpleGraph.card_neighborFinset_eq_degree, h2]
        obtain ⟨b2, b3, hb23, hN2_eq⟩ := Finset.card_eq_two.mp hN2_card
        have hsub1 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x1 (hXeq ▸ by simp))
        have hsub2 := Finset.erase_subset_erase y2 (bipartition_neighbor_subset hu hXi x2 (hXeq ▸ by simp))
        have hb0m : b0 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hb1m : b1 ∈ (G.neighborFinset x1).erase y2 := hN1_eq ▸ by simp
        have hb2m : b2 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hb3m : b3 ∈ (G.neighborFinset x2).erase y2 := hN2_eq ▸ by simp
        have hx1_b0 : G.Adj x1 b0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb0m)
        have hx1_b1 : G.Adj x1 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1m)
        have hx2_b2 : G.Adj x2 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2m)
        have hx2_b3 : G.Adj x2 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb3m)
        have hdisj_b : ∀ z1 ∈ (G.neighborFinset x1).erase y2, ∀ z2 ∈ (G.neighborFinset x2).erase y2, z1 ≠ z2 := by
          intro z1 hz1 z2 hz2 heq; subst heq
          have hd1 := hy_other1 z1 (hsub1 hz1)
          have hsub : ({x1, x2} : Finset U) ⊆ G.neighborFinset z1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz1)).symm
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz2)).symm
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hx12, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
        have hb02 : b0 ≠ b2 := hdisj_b b0 hb0m b2 hb2m
        have hb03 : b0 ≠ b3 := hdisj_b b0 hb0m b3 hb3m
        have hb12 : b1 ≠ b2 := hdisj_b b1 hb1m b2 hb2m
        have hb13 : b1 ≠ b3 := hdisj_b b1 hb1m b3 hb3m
        have hX1 : x1 ∈ X := hXeq ▸ by simp
        have hX2 : x2 ∈ X := hXeq ▸ by simp
        have hb0Y : b0 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb0m)
        have hb1Y : b1 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb1m)
        have hb2Y : b2 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb2m)
        have hb3Y : b3 ∈ Y := Finset.mem_of_mem_erase (hsub2 hb3m)
        have hinj : Function.Injective ![x1, x2, y2, b0, b1, b2, b3] :=
          inj_vec_2_5 hd hX1 hX2 hy2Y hb0Y hb1Y hb2Y hb3Y hx12
            (Finset.ne_of_mem_erase hb0m).symm (Finset.ne_of_mem_erase hb1m).symm
            (Finset.ne_of_mem_erase hb2m).symm (Finset.ne_of_mem_erase hb3m).symm
            hb01 hb02 hb03 hb12 hb13 hb23
        exact ⟨Equiv.ofBijective ![x1, x2, y2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![x1, x2, y2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩),
          hx1_y2, hx2_y2, hx1_b0, hx1_b1, hx2_b2, hx2_b3⟩

private lemma classify_card7_34_X {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (X Y : Finset U)
    (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (hXi : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hXc : X.card = 3) :
    (∑ x ∈ X, Nat.choose (G.degree x) 2 = 6 ∧
      ∃ a0 a1 a2, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ X = {a0, a1, a2} ∧
        G.degree a0 = 4 ∧ G.degree a1 = 1 ∧ G.degree a2 = 1) ∨
    (∑ x ∈ X, Nat.choose (G.degree x) 2 = 4 ∧
      ∃ a0 a1 a2, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ X = {a0, a1, a2} ∧
        G.degree a0 = 3 ∧ G.degree a1 = 2 ∧ G.degree a2 = 1) ∨
    (∑ x ∈ X, Nat.choose (G.degree x) 2 = 3 ∧
      ∃ a0 a1 a2, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ X = {a0, a1, a2} ∧
        G.degree a0 = 2 ∧ G.degree a1 = 2 ∧ G.degree a2 = 2) := by
  have hsd := bipartition_sum_deg hG hd hu hXi hYi
  have hpos : ∀ v : U, 1 ≤ G.degree v := tree_deg_pos hG (by omega)
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hXc
  have hXs : G.degree u + G.degree v + G.degree w = 6 := by
    have := hsd.1; rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw, hU7] at this; omega
  have hpu := hpos u; have hpv := hpos v; have hpw := hpos w
  have hsc : ∑ x ∈ ({u, v, w} : Finset U), Nat.choose (G.degree x) 2 =
      Nat.choose (G.degree u) 2 + Nat.choose (G.degree v) 2 + Nat.choose (G.degree w) 2 := by
    rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]; ring
  rcases (show G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3 ∨ G.degree u = 4 by omega) with
    hu1 | hu2 | hu3 | hu4
  · rcases (show (G.degree v = 4 ∧ G.degree w = 1) ∨ (G.degree v = 1 ∧ G.degree w = 4) ∨
        (G.degree v = 3 ∧ G.degree w = 2) ∨ (G.degree v = 2 ∧ G.degree w = 3) by omega) with
      ⟨hv4, hw1⟩ | ⟨hv1, hw4⟩ | ⟨hv3, hw2⟩ | ⟨hv2, hw3⟩
    · exact Or.inl ⟨by rw [hsc, hu1, hv4, hw1]; rfl, v, u, w, huv.symm, hvw, huw, by ext z; simp; tauto, hv4, hu1, hw1⟩
    · exact Or.inl ⟨by rw [hsc, hu1, hv1, hw4]; rfl, w, u, v, huw.symm, hvw.symm, huv, by ext z; simp; tauto, hw4, hu1, hv1⟩
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu1, hv3, hw2]; rfl, v, w, u, hvw, huv.symm, huw.symm, by ext z; simp; tauto, hv3, hw2, hu1⟩)
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu1, hv2, hw3]; rfl, w, v, u, hvw.symm, huw.symm, huv.symm, by ext z; simp; tauto, hw3, hv2, hu1⟩)
  · rcases (show (G.degree v = 3 ∧ G.degree w = 1) ∨ (G.degree v = 1 ∧ G.degree w = 3) ∨
        (G.degree v = 2 ∧ G.degree w = 2) by omega) with ⟨hv3, hw1⟩ | ⟨hv1, hw3⟩ | ⟨hv2, hw2⟩
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu2, hv3, hw1]; rfl, v, u, w, huv.symm, hvw, huw, by ext z; simp; tauto, hv3, hu2, hw1⟩)
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu2, hv1, hw3]; rfl, w, u, v, huw.symm, hvw.symm, huv, by ext z; simp; tauto, hw3, hu2, hv1⟩)
    · exact Or.inr (Or.inr ⟨by rw [hsc, hu2, hv2, hw2]; rfl, u, v, w, huv, huw, hvw, rfl, hu2, hv2, hw2⟩)
  · rcases (show (G.degree v = 2 ∧ G.degree w = 1) ∨ (G.degree v = 1 ∧ G.degree w = 2) by omega) with
      ⟨hv2, hw1⟩ | ⟨hv1, hw2⟩
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu3, hv2, hw1]; rfl, u, v, w, huv, huw, hvw, rfl, hu3, hv2, hw1⟩)
    · exact Or.inr (Or.inl ⟨by rw [hsc, hu3, hv1, hw2]; rfl, u, w, v, huw, huv, hvw.symm, by ext z; simp; tauto, hu3, hw2, hv1⟩)
  · have hv1 : G.degree v = 1 := by omega
    have hw1 : G.degree w = 1 := by omega
    exact Or.inl ⟨by rw [hsc, hu4, hv1, hw1]; rfl, u, v, w, huv, huw, hvw, rfl, hu4, hv1, hw1⟩

private lemma classify_card7_34_Y {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (X Y : Finset U)
    (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (hXi : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hYc : Y.card = 4) :
    (∑ y ∈ Y, Nat.choose (G.degree y) 2 = 3 ∧
      ∃ b0 ∈ Y, G.degree b0 = 3 ∧ ∀ y ∈ Y.erase b0, G.degree y = 1) ∨
    (∑ y ∈ Y, Nat.choose (G.degree y) 2 = 2 ∧
      ∃ b0 ∈ Y, ∃ b1 ∈ Y, b0 ≠ b1 ∧ G.degree b0 = 2 ∧ G.degree b1 = 2 ∧
        ∀ y ∈ (Y.erase b0).erase b1, G.degree y = 1) := by
  have hsd := bipartition_sum_deg hG hd hu hXi hYi
  have hpos : ∀ v : U, 1 ≤ G.degree v := tree_deg_pos hG (by omega)
  have hYs : ∑ y ∈ Y, G.degree y = 6 := by have := hsd.2; omega
  by_cases h3 : ∃ b0 ∈ Y, 3 ≤ G.degree b0
  · obtain ⟨b0, hb0, hd3⟩ := h3
    have hrest : 3 ≤ ∑ y ∈ Y.erase b0, G.degree y := by
      calc
        3 = ∑ _y ∈ Y.erase b0, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hb0, hYc]; simp
        _ ≤ _ := Finset.sum_le_sum fun y _ => hpos y
    have hadd := Finset.add_sum_erase Y (fun v => G.degree v) hb0
    have hdb0 : G.degree b0 = 3 := by omega
    have hother : ∀ y ∈ Y.erase b0, G.degree y = 1 := by
      intro y hy; by_contra hne
      have hge2 : 2 ≤ G.degree y := by have := hpos y; omega
      have hr2 : 2 ≤ ∑ z ∈ (Y.erase b0).erase y, G.degree z := by
        calc
          2 = ∑ _z ∈ (Y.erase b0).erase y, 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hb0, hYc]; simp
          _ ≤ _ := Finset.sum_le_sum fun z _ => hpos z
      have hadd2 := Finset.add_sum_erase (Y.erase b0) (fun v => G.degree v) hy
      omega
    left
    refine ⟨?_, b0, hb0, hdb0, hother⟩
    rw [← Finset.add_sum_erase Y (fun y => Nat.choose (G.degree y) 2) hb0, hdb0]
    have h0 : ∑ y ∈ Y.erase b0, Nat.choose (G.degree y) 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hother y hy]; simp
    rw [h0]; rfl
  · push Not at h3
    have hle2 : ∀ y ∈ Y, G.degree y ≤ 2 := fun y hy => by have := h3 y hy; omega
    let Y2 := Y.filter fun y => G.degree y = 2
    have hY2_card : Y2.card = 2 := by
      have hs : ∑ y ∈ Y, (G.degree y - 1) = 2 := by
        have h1 : ∑ y ∈ Y, (G.degree y - 1) + 4 = ∑ y ∈ Y, G.degree y := by
          rw [← hYc, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_; have := hpos y; omega
        omega
      have heq : ∑ y ∈ Y, (G.degree y - 1) = Y2.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y hy => ?_
        have := hpos y; have := hle2 y hy
        by_cases h : G.degree y = 2
        · simp [h]
        · simp [h]; omega
      omega
    obtain ⟨b0, b1, hb01, hY2eq⟩ := Finset.card_eq_two.mp hY2_card
    have hb0m : b0 ∈ Y2 := hY2eq ▸ by simp
    have hb1m : b1 ∈ Y2 := hY2eq ▸ by simp
    have hb0Y : b0 ∈ Y := (Finset.mem_filter.mp hb0m).1
    have hb1Y : b1 ∈ Y := (Finset.mem_filter.mp hb1m).1
    have hdb0 : G.degree b0 = 2 := (Finset.mem_filter.mp hb0m).2
    have hdb1 : G.degree b1 = 2 := (Finset.mem_filter.mp hb1m).2
    have hother : ∀ y ∈ (Y.erase b0).erase b1, G.degree y = 1 := by
      intro y hy
      have hyY : y ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hny1 : y ≠ b1 := Finset.ne_of_mem_erase hy
      have hny0 : y ≠ b0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hnot2 : y ∉ Y2 := by rw [hY2eq]; simp [hny0, hny1]
      have hne2 : G.degree y ≠ 2 := fun h => hnot2 (Finset.mem_filter.mpr ⟨hyY, h⟩)
      have := hpos y; have := hle2 y hyY; omega
    right
    refine ⟨?_, b0, hb0Y, b1, hb1Y, hb01, hdb0, hdb1, hother⟩
    have hb1e : b1 ∈ Y.erase b0 := Finset.mem_erase.mpr ⟨hb01.symm, hb1Y⟩
    rw [← Finset.add_sum_erase Y (fun y => Nat.choose (G.degree y) 2) hb0Y,
      ← Finset.add_sum_erase (Y.erase b0) (fun y => Nat.choose (G.degree y) 2) hb1e, hdb0, hdb1]
    have h0 : ∑ y ∈ (Y.erase b0).erase b1, Nat.choose (G.degree y) 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hother y hy]; simp
    rw [h0]; rfl

private lemma classify_card7_34_321_2211 {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (X Y : Finset U)
    (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (hXi : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hYc : Y.card = 4)
    {a0 a1 a2 b0 b1 : U} (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hXeq : X = {a0, a1, a2}) (hda0 : G.degree a0 = 3) (hda1 : G.degree a1 = 2) (hda2 : G.degree a2 = 1)
    (hb0Y : b0 ∈ Y) (hb1Y : b1 ∈ Y) (hb01 : b0 ≠ b1)
    (hdb0 : G.degree b0 = 2) (hdb1 : G.degree b1 = 2)
    (hb_other : ∀ y ∈ (Y.erase b0).erase b1, G.degree y = 1) :
    (∃ e : Fin 7 ≃ U, ∀ p ∈ ({(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3)} : Finset (Fin 7 × Fin 7)),
      G.Adj (e p.1) (e p.2)) ∨
    (∃ e : Fin 7 ≃ U, ∀ p ∈ ({(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (2, 4)} : Finset (Fin 7 × Fin 7)),
      G.Adj (e p.1) (e p.2)) := by
  let E6b : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3)}
  let E6c : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (2, 4)}
  change (∃ e : Fin 7 ≃ U, ∀ p ∈ E6b, G.Adj (e p.1) (e p.2)) ∨
    (∃ e : Fin 7 ≃ U, ∀ p ∈ E6c, G.Adj (e p.1) (e p.2))
  have hb1e : b1 ∈ Y.erase b0 := Finset.mem_erase.mpr ⟨hb01.symm, hb1Y⟩
  have hrem_card : ((Y.erase b0).erase b1).card = 2 := by
    rw [Finset.card_erase_of_mem hb1e, Finset.card_erase_of_mem hb0Y, hYc]
  obtain ⟨l0, l1, hl01, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hl0m : l0 ∈ (Y.erase b0).erase b1 := hrem_eq ▸ by simp
  have hl1m : l1 ∈ (Y.erase b0).erase b1 := hrem_eq ▸ by simp
  have hl0Y : l0 ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl0m)
  have hl1Y : l1 ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl1m)
  have ha0X : a0 ∈ X := hXeq ▸ by simp
  have ha1X : a1 ∈ X := hXeq ▸ by simp
  have ha2X : a2 ∈ X := hXeq ▸ by simp
  -- a2 (deg 1) cannot be adjacent to a deg-1 vertex (connected, 7 vertices!), so adj to b0 or b1!
  have hno_leaf_leaf : ∀ x y : U, G.degree x = 1 → G.degree y = 1 → ¬ G.Adj x y := by
    intro x y hdx hdy hxy
    -- Pick a 3rd vertex z ∉ {x, y}; a walk from x to z must start with y, then go back to x, etc.!
    have hex : ∃ z : U, z ≠ x ∧ z ≠ y := by
      by_contra h; push Not at h
      have hsub : (Finset.univ : Finset U) ⊆ {x, y} := by
        intro z _; by_cases hzx : z = x
        · simp [hzx]
        · simp [h z hzx]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, hU7] at hc
      have := Finset.card_le_two (a := x) (b := y); omega
    obtain ⟨z, hzx, hzy⟩ := hex
    obtain ⟨p, hp⟩ := hG.existsUnique_path x z
    cases p with
    | nil => exact hzx rfl
    | cons hxw p1 =>
      rename_i w
      have hwy : w = y := by
        have h1 : (G.neighborFinset x).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdx]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
        have hm1 := hc ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxw
        have hm2 := hc ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
        exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
      subst hwy
      cases p1 with
      | nil => exact hzy rfl
      | cons hwu p2 =>
        rename_i u'
        have hux : u' = x := by
          have h1 : (G.neighborFinset w).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy]
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
          have hm1 := hc ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hwu
          have hm2 := hc ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
          exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
        subst hux
        have hnd := hp.1.support_nodup
        simp at hnd
  have ha2_nbr_card : (G.neighborFinset a2).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hda2]
  obtain ⟨y_a2, hy_a2_eq⟩ := Finset.card_eq_one.mp ha2_nbr_card
  have ha2_y : G.Adj a2 y_a2 := by rw [← SimpleGraph.mem_neighborFinset, hy_a2_eq]; simp
  have hy_a2_Y : y_a2 ∈ Y := bipartition_neighbor_subset hu hXi a2 ha2X (hy_a2_eq ▸ by simp)
  have hy_a2_b01 : y_a2 = b0 ∨ y_a2 = b1 := by
    by_contra hnot; push Not at hnot
    have hm : y_a2 ∈ (Y.erase b0).erase b1 :=
      Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hy_a2_Y⟩⟩
    exact hno_leaf_leaf a2 y_a2 hda2 (hb_other y_a2 hm) ha2_y
  -- WLOG rename (b0, b1) to (u0, u1) so that a2 is adj to u0!
  obtain ⟨u0, u1, hu01, hu0Y, hu1Y, hdu0, hdu1, ha2_u0, hu_other⟩ :
      ∃ u0 u1 : U, u0 ≠ u1 ∧ u0 ∈ Y ∧ u1 ∈ Y ∧ G.degree u0 = 2 ∧ G.degree u1 = 2 ∧
        G.Adj a2 u0 ∧ ∀ y ∈ (Y.erase u0).erase u1, G.degree y = 1 := by
    rcases hy_a2_b01 with hyb | hyb
    · exact ⟨b0, b1, hb01, hb0Y, hb1Y, hdb0, hdb1, hyb ▸ ha2_y, hb_other⟩
    · refine ⟨b1, b0, hb01.symm, hb1Y, hb0Y, hdb1, hdb0, hyb ▸ ha2_y, fun y hy => hb_other y ?_⟩
      rwa [Finset.erase_right_comm] at hy
  -- u0 has deg 2, one neighbor is a2, so its other neighbor is either a0 or a1!
  have hu0_other_card : ((G.neighborFinset u0).erase a2).card = 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha2_u0.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdu0]
  obtain ⟨p_u0, hp_u0_eq⟩ := Finset.card_eq_one.mp hu0_other_card
  have hp_u0_mem : p_u0 ∈ (G.neighborFinset u0).erase a2 := hp_u0_eq ▸ by simp
  have hp_u0_adj : G.Adj p_u0 u0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hp_u0_mem)).symm
  have hp_u0_a01 : p_u0 = a0 ∨ p_u0 = a1 := by
    have hm := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi u0 hu0Y (Finset.mem_of_mem_erase hp_u0_mem)
    rw [hXeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl (Finset.ne_of_mem_erase hp_u0_mem)
  -- Also u1 has deg 2, and u1 is NOT adj to a2 (since a2 has deg 1 and is already adj to u0 ≠ u1)!
  have hu1_na2 : ¬ G.Adj a2 u1 := by
    intro h
    have hm1 : u0 ∈ G.neighborFinset a2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2_u0
    have hm2 : u1 ∈ G.neighborFinset a2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [hy_a2_eq, Finset.mem_singleton] at hm1 hm2
    exact hu01 (hm1.trans hm2.symm)
  have hu1_nbr : G.neighborFinset u1 = {a0, a1} := by
    have hsub : G.neighborFinset u1 ⊆ {a0, a1} := by
      intro z hz
      have hm := bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi u1 hu1Y hz
      rw [hXeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).symm hu1_na2
    exact Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdu1, Finset.card_pair ha01])
  have ha0_u1 : G.Adj a0 u1 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hu1_nbr]; simp
  have ha1_u1 : G.Adj a1 u1 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hu1_nbr]; simp
  rcases hp_u0_a01 with hp_eq | hp_eq
  · -- Subcase E6b: p_u0 = a0! (a0 adj to u0, u1, and 1 leaf; a1 adj to u1 and 1 leaf; a2 adj to u0!)
    rw [hp_eq] at hp_u0_adj hp_u0_eq
    left
    have hN0_card : (((G.neighborFinset a0).erase u0).erase u1).card = 1 := by
      have hu1_in : u1 ∈ (G.neighborFinset a0).erase u0 :=
        Finset.mem_erase.mpr ⟨hu01.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_u1⟩
      rw [Finset.card_erase_of_mem hu1_in,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hp_u0_adj),
        SimpleGraph.card_neighborFinset_eq_degree, hda0]
    obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hN0_card
    have hN1_card : ((G.neighborFinset a1).erase u1).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_u1),
        SimpleGraph.card_neighborFinset_eq_degree, hda1]
    obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp hN1_card
    have hv0m : v0 ∈ ((G.neighborFinset a0).erase u0).erase u1 := hv0_eq ▸ by simp
    have hv1m : v1 ∈ (G.neighborFinset a1).erase u1 := hv1_eq ▸ by simp
    have ha0_v0 : G.Adj a0 v0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv0m))
    have ha1_v1 : G.Adj a1 v1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hv1m)
    have hv0Y : v0 ∈ Y := bipartition_neighbor_subset hu hXi a0 ha0X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv0m))
    have hv1Y : v1 ∈ Y := bipartition_neighbor_subset hu hXi a1 ha1X (Finset.mem_of_mem_erase hv1m)
    have hv0_nu1 : v0 ≠ u1 := Finset.ne_of_mem_erase hv0m
    have hv0_nu0 : v0 ≠ u0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv0m)
    have hv1_nu1 : v1 ≠ u1 := Finset.ne_of_mem_erase hv1m
    have hv1_nu0 : v1 ≠ u0 := by
      intro heq; subst heq
      have hm : a1 ∈ (G.neighborFinset v1).erase a2 :=
        Finset.mem_erase.mpr ⟨ha12, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_v1.symm⟩
      rw [hp_u0_eq, Finset.mem_singleton] at hm
      exact ha01 hm.symm
    have hv01 : v0 ≠ v1 := by
      intro heq; subst heq
      have hd1 := hu_other v0 (Finset.mem_erase.mpr ⟨hv0_nu1, Finset.mem_erase.mpr ⟨hv0_nu0, hv0Y⟩⟩)
      have hsub : ({a0, a1} : Finset U) ⊆ G.neighborFinset v0 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_v0.symm
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_v1.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair ha01, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
    have hinj : Function.Injective ![a0, a1, a2, u0, u1, v0, v1] :=
      inj_vec_3_4 hd ha0X ha1X ha2X hu0Y hu1Y hv0Y hv1Y
        ha01 ha02 ha12 hu01 hv0_nu0.symm hv1_nu0.symm hv0_nu1.symm hv1_nu1.symm hv01
    refine ⟨Equiv.ofBijective ![a0, a1, a2, u0, u1, v0, v1] ((Fintype.bijective_iff_injective_and_card ![a0, a1, a2, u0, u1, v0, v1]).mpr ⟨hinj, by simp [hU7]⟩), fun p hp => ?_⟩
    simp only [E6b, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- Subcase E6c: p_u0 = a1! (a0 adj to u1 and 2 leaves v0, v1; a1 adj to u1, u0; a2 adj to u0!)
    rw [hp_eq] at hp_u0_adj hp_u0_eq
    right
    have hN0_card : ((G.neighborFinset a0).erase u1).card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_u1),
        SimpleGraph.card_neighborFinset_eq_degree, hda0]
    obtain ⟨v0, v1, hv01, hN0_eq⟩ := Finset.card_eq_two.mp hN0_card
    have hv0m : v0 ∈ (G.neighborFinset a0).erase u1 := hN0_eq ▸ by simp
    have hv1m : v1 ∈ (G.neighborFinset a0).erase u1 := hN0_eq ▸ by simp
    have ha0_v0 : G.Adj a0 v0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hv0m)
    have ha0_v1 : G.Adj a0 v1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hv1m)
    have hv0Y : v0 ∈ Y := bipartition_neighbor_subset hu hXi a0 ha0X (Finset.mem_of_mem_erase hv0m)
    have hv1Y : v1 ∈ Y := bipartition_neighbor_subset hu hXi a0 ha0X (Finset.mem_of_mem_erase hv1m)
    have hv0_nu1 : v0 ≠ u1 := Finset.ne_of_mem_erase hv0m
    have hv1_nu1 : v1 ≠ u1 := Finset.ne_of_mem_erase hv1m
    have ha0_nu0 : ¬ G.Adj a0 u0 := by
      intro h
      have hm : a0 ∈ (G.neighborFinset u0).erase a2 :=
        Finset.mem_erase.mpr ⟨ha02, (SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm⟩
      rw [hp_u0_eq, Finset.mem_singleton] at hm
      exact ha01 hm
    have hv0_nu0 : v0 ≠ u0 := fun h => ha0_nu0 (h ▸ ha0_v0)
    have hv1_nu0 : v1 ≠ u0 := fun h => ha0_nu0 (h ▸ ha0_v1)
    have hinj : Function.Injective ![a0, a1, a2, u1, u0, v0, v1] :=
      inj_vec_3_4 hd ha0X ha1X ha2X hu1Y hu0Y hv0Y hv1Y
        ha01 ha02 ha12 hu01.symm hv0_nu1.symm hv1_nu1.symm hv0_nu0.symm hv1_nu0.symm hv01
    refine ⟨Equiv.ofBijective ![a0, a1, a2, u1, u0, v0, v1] ((Fintype.bijective_iff_injective_and_card ![a0, a1, a2, u1, u0, v0, v1]).mpr ⟨hinj, by simp [hU7]⟩), fun p hp => ?_⟩
    simp only [E6c, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma classify_card7_34 {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (X Y : Finset U)
    (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (hXi : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hXc : X.card = 3) (hYc : Y.card = 4)
    (hgt : 5 < ∑ v : U, Nat.choose (G.degree v) 2)
    (hlt : ∑ v : U, Nat.choose (G.degree v) 2 < 9) :
    let E8 : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (2, 4)}
    let E7 : Finset (Fin 7 × Fin 7) := {(0, 3), (1, 3), (2, 3), (0, 4), (0, 5), (1, 6)}
    let E6a : Finset (Fin 7 × Fin 7) := {(0, 3), (1, 3), (2, 3), (0, 4), (1, 5), (2, 6)}
    let E6b : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3)}
    let E6c : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (2, 4)}
    (∑ v : U, Nat.choose (G.degree v) 2 = 8 ∧ ∃ e : Fin 7 ≃ U, ∀ p ∈ E8, G.Adj (e p.1) (e p.2)) ∨
    (∑ v : U, Nat.choose (G.degree v) 2 = 7 ∧ ∃ e : Fin 7 ≃ U, ∀ p ∈ E7, G.Adj (e p.1) (e p.2)) ∨
    (∑ v : U, Nat.choose (G.degree v) 2 = 6 ∧
      ((∃ e : Fin 7 ≃ U, ∀ p ∈ E6a, G.Adj (e p.1) (e p.2)) ∨
       (∃ e : Fin 7 ≃ U, ∀ p ∈ E6b, G.Adj (e p.1) (e p.2)) ∨
       (∃ e : Fin 7 ≃ U, ∀ p ∈ E6c, G.Adj (e p.1) (e p.2)))) := by
  intro E8 E7 E6a E6b E6c
  have hXcl := classify_card7_34_X G hG hU7 X Y hd hu hXi hYi hXc
  have hYcl := classify_card7_34_Y G hG hU7 X Y hd hu hXi hYi hYc
  have htot : ∑ v : U, Nat.choose (G.degree v) 2 =
      ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
    rw [← Finset.sum_union hd, hu]
  rcases hXcl with ⟨hXs, a0, a1, a2, ha01, ha02, ha12, hXeq, hda0, hda1, hda2⟩ |
      ⟨hXs, a0, a1, a2, ha01, ha02, ha12, hXeq, hda0, hda1, hda2⟩ |
      ⟨hXs, a0, a1, a2, ha01, ha02, ha12, hXeq, hda0, hda1, hda2⟩ <;>
    rcases hYcl with ⟨hYs, b0, hb0Y, hdb0, hb_other⟩ |
      ⟨hYs, b0, hb0Y, b1, hb1Y, hb01, hdb0, hdb1, hb_other⟩
  · -- (4,1,1) + (3,1,1,1): sumC2 = 9, contradicts hlt
    omega
  · -- (4,1,1) + (2,2,1,1): sumC2 = 8 -> E8!
    left
    refine ⟨by omega, ?_⟩
    have hY_a0 : G.neighborFinset a0 = Y :=
      Finset.eq_of_subset_of_card_le (bipartition_neighbor_subset hu hXi a0 (hXeq ▸ by simp))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hda0, hYc])
    have hb1e : b1 ∈ Y.erase b0 := Finset.mem_erase.mpr ⟨hb01.symm, hb1Y⟩
    have hrem_card : ((Y.erase b0).erase b1).card = 2 := by
      rw [Finset.card_erase_of_mem hb1e, Finset.card_erase_of_mem hb0Y, hYc]
    obtain ⟨b2, b3, hb23, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hb2m : b2 ∈ (Y.erase b0).erase b1 := hrem_eq ▸ by simp
    have hb3m : b3 ∈ (Y.erase b0).erase b1 := hrem_eq ▸ by simp
    have hb2Y : b2 ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2m)
    have hb3Y : b3 ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3m)
    have ha0_b0 : G.Adj a0 b0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (hY_a0.symm ▸ hb0Y)
    have ha0_b1 : G.Adj a0 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (hY_a0.symm ▸ hb1Y)
    have ha0_b2 : G.Adj a0 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (hY_a0.symm ▸ hb2Y)
    have ha0_b3 : G.Adj a0 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (hY_a0.symm ▸ hb3Y)
    have hN0_card : ((G.neighborFinset b0).erase a0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b0.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdb0]
    obtain ⟨c1, hc1_eq⟩ := Finset.card_eq_one.mp hN0_card
    have hN1_card : ((G.neighborFinset b1).erase a0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b1.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdb1]
    obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp hN1_card
    have hc1m : c1 ∈ (G.neighborFinset b0).erase a0 := hc1_eq ▸ by simp
    have hc2m : c2 ∈ (G.neighborFinset b1).erase a0 := hc2_eq ▸ by simp
    have hc1_b0 : G.Adj c1 b0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hc1m)).symm
    have hc2_b1 : G.Adj c2 b1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hc2m)).symm
    have hc1X : c1 ∈ X.erase a0 :=
      Finset.erase_subset_erase a0 (bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi b0 hb0Y) hc1m
    have hc2X : c2 ∈ X.erase a0 :=
      Finset.erase_subset_erase a0 (bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi b1 hb1Y) hc2m
    have hc1_deg1 : G.degree c1 = 1 := by
      have hm := Finset.mem_of_mem_erase hc1X; have hne := Finset.ne_of_mem_erase hc1X
      rw [hXeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hda1
      · exact hda2
    have hc12 : c1 ≠ c2 := by
      intro heq; subst heq
      have hsub : ({b0, b1} : Finset U) ⊆ G.neighborFinset c1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hc1_b0
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hc2_b1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hb01, SimpleGraph.card_neighborFinset_eq_degree, hc1_deg1] at hc; omega
    have ha0X : a0 ∈ X := hXeq ▸ by simp
    have hc1_inX : c1 ∈ X := Finset.mem_of_mem_erase hc1X
    have hc2_inX : c2 ∈ X := Finset.mem_of_mem_erase hc2X
    have hinj : Function.Injective ![a0, c1, c2, b0, b1, b2, b3] :=
      inj_vec_3_4 hd ha0X hc1_inX hc2_inX hb0Y hb1Y hb2Y hb3Y
        (Finset.ne_of_mem_erase hc1X).symm (Finset.ne_of_mem_erase hc2X).symm hc12
        hb01 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb2m)).symm
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb3m)).symm
        (Finset.ne_of_mem_erase hb2m).symm (Finset.ne_of_mem_erase hb3m).symm hb23
    refine ⟨Equiv.ofBijective ![a0, c1, c2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![a0, c1, c2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩), fun p hp => ?_⟩
    simp only [E8, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- (3,2,1) + (3,1,1,1): sumC2 = 7 -> E7!
    right; left
    refine ⟨by omega, ?_⟩
    have hX_b0 : G.neighborFinset b0 = X :=
      Finset.eq_of_subset_of_card_le (bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi b0 hb0Y)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdb0, hXc])
    have ha0_b0 : G.Adj a0 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have ha1_b0 : G.Adj a1 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have ha2_b0 : G.Adj a2 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have hN0_card : ((G.neighborFinset a0).erase b0).card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b0),
        SimpleGraph.card_neighborFinset_eq_degree, hda0]
    obtain ⟨b1, b2, hb12, hN0_eq⟩ := Finset.card_eq_two.mp hN0_card
    have hN1_card : ((G.neighborFinset a1).erase b0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_b0),
        SimpleGraph.card_neighborFinset_eq_degree, hda1]
    obtain ⟨b3, hN1_eq⟩ := Finset.card_eq_one.mp hN1_card
    have hsub0 := Finset.erase_subset_erase b0 (bipartition_neighbor_subset hu hXi a0 (hXeq ▸ by simp))
    have hsub1 := Finset.erase_subset_erase b0 (bipartition_neighbor_subset hu hXi a1 (hXeq ▸ by simp))
    have hb1m : b1 ∈ (G.neighborFinset a0).erase b0 := hN0_eq ▸ by simp
    have hb2m : b2 ∈ (G.neighborFinset a0).erase b0 := hN0_eq ▸ by simp
    have hb3m : b3 ∈ (G.neighborFinset a1).erase b0 := hN1_eq ▸ by simp
    have ha0_b1 : G.Adj a0 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1m)
    have ha0_b2 : G.Adj a0 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2m)
    have ha1_b3 : G.Adj a1 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb3m)
    have hne_b3 : ∀ z ∈ (G.neighborFinset a0).erase b0, b3 ≠ z := by
      intro z hz heq; subst heq
      have hd1 := hb_other b3 (hsub1 hb3m)
      have hsub : ({a0, a1} : Finset U) ⊆ G.neighborFinset b3 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz)).symm
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_b3.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair ha01, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
    have hb31 : b3 ≠ b1 := hne_b3 b1 hb1m
    have hb32 : b3 ≠ b2 := hne_b3 b2 hb2m
    have ha0X : a0 ∈ X := hXeq ▸ by simp
    have ha1X : a1 ∈ X := hXeq ▸ by simp
    have ha2X : a2 ∈ X := hXeq ▸ by simp
    have hb1Y : b1 ∈ Y := Finset.mem_of_mem_erase (hsub0 hb1m)
    have hb2Y : b2 ∈ Y := Finset.mem_of_mem_erase (hsub0 hb2m)
    have hb3Y : b3 ∈ Y := Finset.mem_of_mem_erase (hsub1 hb3m)
    have hinj : Function.Injective ![a0, a1, a2, b0, b1, b2, b3] :=
      inj_vec_3_4 hd ha0X ha1X ha2X hb0Y hb1Y hb2Y hb3Y
        ha01 ha02 ha12
        (Finset.ne_of_mem_erase hb1m).symm (Finset.ne_of_mem_erase hb2m).symm
        (Finset.ne_of_mem_erase hb3m).symm hb12 hb31.symm hb32.symm
    refine ⟨Equiv.ofBijective ![a0, a1, a2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![a0, a1, a2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩), fun p hp => ?_⟩
    simp only [E7, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · right; right
    exact ⟨by omega, Or.inr (classify_card7_34_321_2211 G hG hU7 X Y hd hu hXi hYi hYc
      ha01 ha02 ha12 hXeq hda0 hda1 hda2 hb0Y hb1Y hb01 hdb0 hdb1 hb_other)⟩
  · -- (2,2,2) + (3,1,1,1): sumC2 = 6 -> E6a!
    right; right
    refine ⟨by omega, Or.inl ?_⟩
    have hX_b0 : G.neighborFinset b0 = X :=
      Finset.eq_of_subset_of_card_le (bipartition_neighbor_subset (Finset.union_comm X Y ▸ hu) hYi b0 hb0Y)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdb0, hXc])
    have ha0_b0 : G.Adj a0 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have ha1_b0 : G.Adj a1 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have ha2_b0 : G.Adj a2 b0 := by rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, hX_b0, hXeq]; simp
    have hN0_card : ((G.neighborFinset a0).erase b0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha0_b0),
        SimpleGraph.card_neighborFinset_eq_degree, hda0]
    obtain ⟨b1, hN0_eq⟩ := Finset.card_eq_one.mp hN0_card
    have hN1_card : ((G.neighborFinset a1).erase b0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha1_b0),
        SimpleGraph.card_neighborFinset_eq_degree, hda1]
    obtain ⟨b2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_card
    have hN2_card : ((G.neighborFinset a2).erase b0).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha2_b0),
        SimpleGraph.card_neighborFinset_eq_degree, hda2]
    obtain ⟨b3, hN2_eq⟩ := Finset.card_eq_one.mp hN2_card
    have hb1m : b1 ∈ (G.neighborFinset a0).erase b0 := hN0_eq ▸ by simp
    have hb2m : b2 ∈ (G.neighborFinset a1).erase b0 := hN1_eq ▸ by simp
    have hb3m : b3 ∈ (G.neighborFinset a2).erase b0 := hN2_eq ▸ by simp
    have ha0_b1 : G.Adj a0 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb1m)
    have ha1_b2 : G.Adj a1 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb2m)
    have ha2_b3 : G.Adj a2 b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hb3m)
    have ha0X : a0 ∈ X := hXeq ▸ by simp
    have ha1X : a1 ∈ X := hXeq ▸ by simp
    have ha2X : a2 ∈ X := hXeq ▸ by simp
    have hb1Y : b1 ∈ Y := bipartition_neighbor_subset hu hXi a0 ha0X (Finset.mem_of_mem_erase hb1m)
    have hb2Y : b2 ∈ Y := bipartition_neighbor_subset hu hXi a1 ha1X (Finset.mem_of_mem_erase hb2m)
    have hb3Y : b3 ∈ Y := bipartition_neighbor_subset hu hXi a2 ha2X (Finset.mem_of_mem_erase hb3m)
    have hb1_nb0 : b1 ≠ b0 := Finset.ne_of_mem_erase hb1m
    have hb2_nb0 : b2 ≠ b0 := Finset.ne_of_mem_erase hb2m
    have hb3_nb0 : b3 ≠ b0 := Finset.ne_of_mem_erase hb3m
    have hdisj_leaf : ∀ {x1 x2 y : U}, x1 ≠ x2 → y ∈ Y.erase b0 → G.Adj x1 y → G.Adj x2 y → False := by
      intro x1 x2 y hne hy h1 h2
      have hd1 := hb_other y hy
      have hsub : ({x1, x2} : Finset U) ⊆ G.neighborFinset y := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1.symm
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h2.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hd1] at hc; omega
    have hb12 : b1 ≠ b2 := fun h => hdisj_leaf ha01 (Finset.mem_erase.mpr ⟨hb1_nb0, hb1Y⟩) ha0_b1 (h ▸ ha1_b2)
    have hb13 : b1 ≠ b3 := fun h => hdisj_leaf ha02 (Finset.mem_erase.mpr ⟨hb1_nb0, hb1Y⟩) ha0_b1 (h ▸ ha2_b3)
    have hb23 : b2 ≠ b3 := fun h => hdisj_leaf ha12 (Finset.mem_erase.mpr ⟨hb2_nb0, hb2Y⟩) ha1_b2 (h ▸ ha2_b3)
    have hinj : Function.Injective ![a0, a1, a2, b0, b1, b2, b3] :=
      inj_vec_3_4 hd ha0X ha1X ha2X hb0Y hb1Y hb2Y hb3Y
        ha01 ha02 ha12 hb1_nb0.symm hb2_nb0.symm hb3_nb0.symm hb12 hb13 hb23
    refine ⟨Equiv.ofBijective ![a0, a1, a2, b0, b1, b2, b3] ((Fintype.bijective_iff_injective_and_card ![a0, a1, a2, b0, b1, b2, b3]).mpr ⟨hinj, by simp [hU7]⟩), fun p hp => ?_⟩
    simp only [E6a, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- (2,2,2) + (2,2,1,1): sumC2 = 5, contradicts hgt!
    omega

private lemma count_model_card7 {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
    (hU7 : Fintype.card U = 7) (E : Finset (Fin 7 × Fin 7))
    (hElt : ∀ p ∈ E, p.1 < p.2) (hEc : E.card = 6)
    (e : Fin 7 ≃ U) (he : ∀ p ∈ E, G.Adj (e p.1) (e p.2)) :
    (Finset.univ.filter fun I : Finset U => I.card = 4 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v).card =
      (Finset.univ.filter fun I : Finset (Fin 7) =>
        I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E ∨ (j, i) ∈ E)).card := by
  let GM : SimpleGraph (Fin 7) :=
    { Adj := fun i j => (i, j) ∈ E ∨ (j, i) ∈ E
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by rcases h with h | h <;> exact lt_irrefl i (hElt (i, i) h)⟩ }
  let EU : Finset (Sym2 U) := E.image fun p => s(e p.1, e p.2)
  have hEU_sub : EU ⊆ G.edgeFinset := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact SimpleGraph.mem_edgeFinset.mpr (he p hp)
  have hEU_card : EU.card = 6 := by
    rw [← hEc]
    refine Finset.card_image_of_injOn fun p hp q hq hEq => ?_
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (e.injective h1) (e.injective h2)
    · exfalso; have h1' := e.injective h1; have h2' := e.injective h2
      have hp' := hElt p hp; have hq' := hElt q hq
      rw [h1', h2'] at hp'; exact lt_asymm hp' hq'
  have hGE : G.edgeFinset = EU := by
    have hc := hG.card_edgeFinset
    exact (Finset.eq_of_subset_of_card_le hEU_sub (by omega)).symm
  let iso : GM ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} => by
        have hiff : G.Adj (e i) (e j) ↔ s(e i, e j) ∈ EU := by
          rw [← hGE, SimpleGraph.mem_edgeFinset]; rfl
        rw [hiff]
        simp only [EU, Finset.mem_image, Sym2.eq_iff, GM]
        constructor
        · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · left; have : p = (i, j) := Prod.ext (e.injective h1) (e.injective h2); exact this ▸ hp
          · right; have : p = (j, i) := Prod.ext (e.injective h1) (e.injective h2); exact this ▸ hp
        · rintro (h | h)
          · exact ⟨(i, j), h, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(j, i), h, Or.inr ⟨rfl, rfl⟩⟩ }
  convert (indep_count_iso_eq iso 4).symm

private lemma card_inter_pair_le_one {I : Finset (Fin 7)} {E : Finset (Fin 7 × Fin 7)}
    (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E ∨ (j, i) ∈ E))
    {a b : Fin 7} (hab : (a, b) ∈ E) :
    (I ∩ {a, b}).card ≤ 1 := by
  by_contra hgt
  have hsub : I ∩ {a, b} ⊆ {a, b} := Finset.inter_subset_right
  have heq : I ∩ {a, b} = {a, b} :=
    Finset.eq_of_subset_of_card_le hsub (by have := Finset.card_le_two (a := a) (b := b); omega)
  have ha : a ∈ I := (Finset.mem_inter.mp (by rw [heq]; simp)).1
  have hb : b ∈ I := (Finset.mem_inter.mp (by rw [heq]; simp)).1
  exact hI a ha b hb (Or.inl hab)

private lemma hi4_card7_models :
    let E6a : Finset (Fin 7 × Fin 7) := {(0, 3), (1, 3), (2, 3), (0, 4), (1, 5), (2, 6)}
    let E6b : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3)}
    let E6c : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (2, 4)}
    (Finset.univ.filter fun I : Finset (Fin 7) =>
      I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6a ∨ (j, i) ∈ E6a)).card = 1 ∧
    (Finset.univ.filter fun I : Finset (Fin 7) =>
      I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6b ∨ (j, i) ∈ E6b)).card = 2 ∧
    (Finset.univ.filter fun I : Finset (Fin 7) =>
      I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6c ∨ (j, i) ∈ E6c)).card = 3 := by
  intro E6a E6b E6c
  refine ⟨?_, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun I : Finset (Fin 7) =>
        I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6a ∨ (j, i) ∈ E6a)) = {{3, 4, 5, 6}} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hIc, hI⟩
        have h3 : (3 : Fin 7) ∈ I := by
          by_contra h3n
          have hsub : I ⊆ (I ∩ {0, 4}) ∪ (I ∩ {1, 5}) ∪ (I ∩ {2, 6}) := by
            intro x hx; fin_cases x <;> simp_all
          have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have c1 := card_inter_pair_le_one hI (a := 0) (b := 4) (by decide)
          have c2 := card_inter_pair_le_one hI (a := 1) (b := 5) (by decide)
          have c3 := card_inter_pair_le_one hI (a := 2) (b := 6) (by decide)
          omega
        have h0 : (0 : Fin 7) ∉ I := fun h => hI 0 h 3 h3 (Or.inl (by decide))
        have h1 : (1 : Fin 7) ∉ I := fun h => hI 1 h 3 h3 (Or.inl (by decide))
        have h2 : (2 : Fin 7) ∉ I := fun h => hI 2 h 3 h3 (Or.inl (by decide))
        have hsub : I ⊆ {3, 4, 5, 6} := fun x hx => by fin_cases x <;> simp_all
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
      · rintro rfl; refine ⟨by decide, by decide⟩
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun I : Finset (Fin 7) =>
        I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6b ∨ (j, i) ∈ E6b)) =
        {{2, 4, 5, 6}, {3, 4, 5, 6}} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hIc, hI⟩
        have h4 : (4 : Fin 7) ∈ I := by
          by_contra h4n
          have hsub : I ⊆ (I ∩ {2, 3}) ∪ (I ∩ {0, 5}) ∪ (I ∩ {1, 6}) := by
            intro x hx; fin_cases x <;> simp_all
          have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have c1 := card_inter_pair_le_one hI (a := 2) (b := 3) (by decide)
          have c2 := card_inter_pair_le_one hI (a := 0) (b := 5) (by decide)
          have c3 := card_inter_pair_le_one hI (a := 1) (b := 6) (by decide)
          omega
        have h0 : (0 : Fin 7) ∉ I := fun h => hI 0 h 4 h4 (Or.inl (by decide))
        have h1 : (1 : Fin 7) ∉ I := fun h => hI 1 h 4 h4 (Or.inl (by decide))
        by_cases h2 : (2 : Fin 7) ∈ I
        · have h3 : (3 : Fin 7) ∉ I := fun h => hI 2 h2 3 h (Or.inl (by decide))
          have hsub : I ⊆ {2, 4, 5, 6} := fun x hx => by fin_cases x <;> simp_all
          left; exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
        · have hsub : I ⊆ {3, 4, 5, 6} := fun x hx => by fin_cases x <;> simp_all
          right; exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
      · rintro (rfl | rfl) <;> refine ⟨by decide, by decide⟩
    rw [hfilt, Finset.card_pair (by decide)]
  · have hfilt : (Finset.univ.filter fun I : Finset (Fin 7) =>
        I.card = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ ((i, j) ∈ E6c ∨ (j, i) ∈ E6c)) =
        {{1, 2, 5, 6}, {2, 3, 5, 6}, {3, 4, 5, 6}} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hIc, hI⟩
        have h0 : (0 : Fin 7) ∉ I := by
          intro h0m
          have h3 : (3 : Fin 7) ∉ I := fun h => hI 0 h0m 3 h (Or.inl (by decide))
          have h5 : (5 : Fin 7) ∉ I := fun h => hI 0 h0m 5 h (Or.inl (by decide))
          have h6 : (6 : Fin 7) ∉ I := fun h => hI 0 h0m 6 h (Or.inl (by decide))
          have hsub : I ⊆ {0, 1, 2, 4} := fun x hx => by fin_cases x <;> simp_all
          have heq : I = {0, 1, 2, 4} := Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
          exact hI 1 (by rw [heq]; decide) 4 (by rw [heq]; decide) (Or.inl (by decide))
        by_cases h1 : (1 : Fin 7) ∈ I
        · have h3 : (3 : Fin 7) ∉ I := fun h => hI 1 h1 3 h (Or.inl (by decide))
          have h4 : (4 : Fin 7) ∉ I := fun h => hI 1 h1 4 h (Or.inl (by decide))
          have hsub : I ⊆ {1, 2, 5, 6} := fun x hx => by fin_cases x <;> simp_all
          left; exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
        · by_cases h2 : (2 : Fin 7) ∈ I
          · have h4 : (4 : Fin 7) ∉ I := fun h => hI 2 h2 4 h (Or.inl (by decide))
            have hsub : I ⊆ {2, 3, 5, 6} := fun x hx => by fin_cases x <;> simp_all
            right; left; exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
          · have hsub : I ⊆ {3, 4, 5, 6} := fun x hx => by fin_cases x <;> simp_all
            right; right; exact Finset.eq_of_subset_of_card_le hsub (by rw [hIc]; decide)
      · rintro (rfl | rfl | rfl) <;> refine ⟨by decide, by decide⟩
    rw [hfilt, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]

private lemma iso_of_card_seven_non_basic {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV7 : Fintype.card V = 7) (hW7 : Fintype.card W = 7)
    {A B : Finset V} {A' B' : Finset W}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v) (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ T.Adj u v)
    (hdisj' : Disjoint A' B') (huniv' : A' ∪ B' = Finset.univ)
    (hA'_ind : ∀ u ∈ A', ∀ v ∈ A', ¬ T'.Adj u v) (hB'_ind : ∀ u ∈ B', ∀ v ∈ B', ¬ T'.Adj u v)
    (hA2 : 2 ≤ A.card) (hAleB : A.card ≤ B.card)
    (hAeq : A.card = A'.card) (hBeq : B.card = B'.card)
    (hgt_path : 5 < ∑ v : V, Nat.choose (T.degree v) 2)
    (hlt_dstar : ∑ v : V, Nat.choose (T.degree v) 2 < Nat.choose A.card 2 + Nat.choose B.card 2)
    (hsum_eq : ∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2)
    (hi4_eq : (Finset.univ.filter fun I : Finset V => I.card = 4 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = 4 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card) :
    Nonempty (T ≃g T') := by
  have hAB7 : A.card + B.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, hV7]
  have hcases : (A.card = 2 ∧ B.card = 5) ∨ (A.card = 3 ∧ B.card = 4) := by omega
  rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hlt11 : ∑ v : V, Nat.choose (T.degree v) 2 < 11 := by
      rw [hA, hB] at hlt_dstar; exact hlt_dstar
    rcases extract_card7_25 T hT hV7 A B hdisj huniv hA_ind hB_ind hA hB hgt_path hlt11 with
      ⟨hsT, eV, hV1, hV2, hV3, hV4, hV5, hV6⟩ | ⟨hsT, eV, hV1, hV2, hV3, hV4, hV5, hV6⟩ <;>
    rcases extract_card7_25 T' hT' hW7 A' B' hdisj' huniv' hA'_ind hB'_ind (hAeq ▸ hA) (hBeq ▸ hB)
      (hsum_eq ▸ hgt_path) (hsum_eq ▸ hlt11) with
      ⟨hsT', eW, hW1, hW2, hW3, hW4, hW5, hW6⟩ | ⟨hsT', eW, hW1, hW2, hW3, hW4, hW5, hW6⟩
    · let E : Finset (Fin 7 × Fin 7) := {(0, 2), (1, 2), (0, 3), (0, 4), (0, 5), (1, 6)}
      refine iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E (by decide) (by decide) ?_ ?_
      · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · omega
    · omega
    · let E : Finset (Fin 7 × Fin 7) := {(0, 2), (1, 2), (0, 3), (0, 4), (1, 5), (1, 6)}
      refine iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E (by decide) (by decide) ?_ ?_
      · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hp; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- (3, 4): sumC2 ∈ {6, 7, 8}!
    let E8 : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (2, 4)}
    let E7 : Finset (Fin 7 × Fin 7) := {(0, 3), (1, 3), (2, 3), (0, 4), (0, 5), (1, 6)}
    let E6a : Finset (Fin 7 × Fin 7) := {(0, 3), (1, 3), (2, 3), (0, 4), (1, 5), (2, 6)}
    let E6b : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3)}
    let E6c : Finset (Fin 7 × Fin 7) := {(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (2, 4)}
    obtain ⟨hi4_6a, hi4_6b, hi4_6c⟩ := hi4_card7_models
    have hlt9 : ∑ v : V, Nat.choose (T.degree v) 2 < 9 := by
      rw [hA, hB] at hlt_dstar; exact hlt_dstar
    rcases classify_card7_34 T hT hV7 A B hdisj huniv hA_ind hB_ind hA hB hgt_path hlt9 with
      ⟨hsT, eV, hV⟩ | ⟨hsT, eV, hV⟩ | ⟨hsT, hV6⟩ <;>
    rcases classify_card7_34 T' hT' hW7 A' B' hdisj' huniv' hA'_ind hB'_ind (hAeq ▸ hA) (hBeq ▸ hB)
      (hsum_eq ▸ hgt_path) (hsum_eq ▸ hlt9) with
      ⟨hsT', eW, hW⟩ | ⟨hsT', eW, hW⟩ | ⟨hsT', hW6⟩
    · exact iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E8 (by decide) (by decide) hV hW
    · omega
    · omega
    · omega
    · exact iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E7 (by decide) (by decide) hV hW
    · omega
    · omega
    · omega
    · rcases hV6 with ⟨eV, hV⟩ | ⟨eV, hV⟩ | ⟨eV, hV⟩ <;>
      rcases hW6 with ⟨eW, hW⟩ | ⟨eW, hW⟩ | ⟨eW, hW⟩
      · exact iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E6a (by decide) (by decide) hV hW
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6a (by decide) (by decide) eV hV).trans hi4_6a
        have c2 := (count_model_card7 T' hT' hW7 E6b (by decide) (by decide) eW hW).trans hi4_6b
        omega
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6a (by decide) (by decide) eV hV).trans hi4_6a
        have c2 := (count_model_card7 T' hT' hW7 E6c (by decide) (by decide) eW hW).trans hi4_6c
        omega
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6b (by decide) (by decide) eV hV).trans hi4_6b
        have c2 := (count_model_card7 T' hT' hW7 E6a (by decide) (by decide) eW hW).trans hi4_6a
        omega
      · exact iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E6b (by decide) (by decide) hV hW
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6b (by decide) (by decide) eV hV).trans hi4_6b
        have c2 := (count_model_card7 T' hT' hW7 E6c (by decide) (by decide) eW hW).trans hi4_6c
        omega
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6c (by decide) (by decide) eV hV).trans hi4_6c
        have c2 := (count_model_card7 T' hT' hW7 E6a (by decide) (by decide) eW hW).trans hi4_6a
        omega
      · exfalso
        have c1 := (count_model_card7 T hT hV7 E6c (by decide) (by decide) eV hV).trans hi4_6c
        have c2 := (count_model_card7 T' hT' hW7 E6b (by decide) (by decide) eW hW).trans hi4_6b
        omega
      · exact iso_of_edges_subset T T' hT hT' hV7 hW7 eV eW E6c (by decide) (by decide) hV hW

/-! ## Section 4: Hypotheses `H1`, `H2`, and `theorem main` -/

/-- Remaining non-star, non-path, non-double-star trees of order `8 ≤ |V| ≤ 15`
with proved independence-polynomial and degree-square-sum invariants. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 8 ≤ Fintype.card V → Fintype.card V ≤ 15 →
    T.IsTree → T'.IsTree →
    (∃ v : V, 3 ≤ T.degree v) → (∃ w : W, 3 ≤ T'.degree w) →
    (3 ≤ (Finset.univ.filter fun v : V => 2 ≤ T.degree v).card) →
    (3 ≤ (Finset.univ.filter fun w : W => 2 ≤ T'.degree w).card) →
    (∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2) →
    (∀ k : ℕ,
      (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card) →
    (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

/-- Remaining non-star, non-path, non-double-star trees of order `16 ≤ |V| ≤ 29`
with proved independence-polynomial and degree-square-sum invariants. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 16 ≤ Fintype.card V → Fintype.card V ≤ 29 →
    T.IsTree → T'.IsTree →
    (∃ v : V, 3 ≤ T.degree v) → (∃ w : W, 3 ≤ T'.degree w) →
    (3 ≤ (Finset.univ.filter fun v : V => 2 ≤ T.degree v).card) →
    (3 ≤ (Finset.univ.filter fun w : W => 2 ≤ T'.degree w).card) →
    (∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2) →
    (∀ k : ℕ,
      (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card) →
    (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1.H1 := by
  intro h1 h2 V W _ _ T T' hcard hge3 hle29 hT hT' hcoeff
  have hind := indep_count_eq T T' hcard hcoeff
  have hsum_eq := sum_choose_deg_two_eq T T' hcard hT hT' hcoeff
  obtain ⟨A, B, A', B', hdisj, huniv, hA_ind, hB_ind, hdisj', huniv', hA'_ind, hB'_ind,
    hAeq, hBeq, hAleB⟩ := bipartition_exists_eq T T' hT hT' hcoeff
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hA_pos : 1 ≤ A.card := by
    by_contra h0
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hAe, Finset.empty_union] at huniv
    have hno : ∀ u v : V, ¬ T.Adj u v := fun u v => hB_ind u (huniv ▸ Finset.mem_univ u) v (huniv ▸ Finset.mem_univ v)
    obtain ⟨v⟩ := hT.connected.nonempty
    have hp := tree_deg_pos hT (by omega) v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hp
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
    exact hno v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
  -- Case 1: Stars (A.card = 1)
  by_cases hA1 : A.card = 1
  · exact iso_of_star T T' hT hT' (by omega) hdisj huniv hA_ind hB_ind
      hdisj' huniv' hA'_ind hB'_ind hA1 (hAeq ▸ hA1) hBeq
  · have hA2 : 2 ≤ A.card := by omega
    have hB2 : 2 ≤ B.card := by omega
    -- Case 2: Paths (∑ C(deg, 2) = n - 2)
    have hpathT := sum_choose_deg_two_ge_path T hT (by omega)
    have hpathT' := sum_choose_deg_two_ge_path T' hT' (by omega)
    by_cases hIsPath : ∑ v : V, Nat.choose (T.degree v) 2 = Fintype.card V - 2
    · exact iso_of_path T T' hcard (by omega) hT hT'
        (hpathT.2.mp hIsPath) (hpathT'.2.mp (by omega))
    · have hgt_path : Fintype.card V - 2 < ∑ v : V, Nat.choose (T.degree v) 2 := by omega
      -- Upper bound from bipartition convexity
      have hsdT := bipartition_sum_deg hT hdisj huniv hA_ind hB_ind
      have hbA := sum_choose_two_le_and_eq_iff A (fun v => T.degree v) (fun x _ => tree_deg_pos hT (by omega) x)
      have hbB := sum_choose_two_le_and_eq_iff B (fun v => T.degree v) (fun y _ => tree_deg_pos hT (by omega) y)
      dsimp only at hbA hbB
      have hkA : ∑ x ∈ A, (T.degree x - 1) = B.card - 1 := by
        have h1 : ∑ x ∈ A, (T.degree x - 1) + A.card = ∑ x ∈ A, T.degree x := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_; have := tree_deg_pos hT (by omega) x; omega
        omega
      have hkB : ∑ y ∈ B, (T.degree y - 1) = A.card - 1 := by
        have h1 : ∑ y ∈ B, (T.degree y - 1) + B.card = ∑ y ∈ B, T.degree y := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_; have := tree_deg_pos hT (by omega) y; omega
        omega
      rw [hkA, Nat.sub_add_cancel (by omega)] at hbA
      rw [hkB, Nat.sub_add_cancel (by omega)] at hbB
      have hsplitT : ∑ v : V, Nat.choose (T.degree v) 2 =
          ∑ x ∈ A, Nat.choose (T.degree x) 2 + ∑ y ∈ B, Nat.choose (T.degree y) 2 := by
        rw [← Finset.sum_union hdisj, huniv]
      -- Case 3: Double stars (equality in bipartition upper bound)
      by_cases hIsDStar : ∑ v : V, Nat.choose (T.degree v) 2 = Nat.choose A.card 2 + Nat.choose B.card 2
      · exact iso_of_double_star T T' hT hT' hdisj huniv hA_ind hB_ind
          hdisj' huniv' hA'_ind hB'_ind hA2 hB2 hAeq hBeq hIsDStar
          (by rw [← hsum_eq, hIsDStar, hAeq, hBeq])
      · have hlt_dstar : ∑ v : V, Nat.choose (T.degree v) 2 < Nat.choose A.card 2 + Nat.choose B.card 2 := by omega
        -- Case 4: 3 ≤ |V| ≤ 7 completely resolved!
        by_cases hle5 : Fintype.card V ≤ 5
        · -- Impossible: for n ≤ 5 and 2 ≤ A.card ≤ B.card, (A.card, B.card) ∈ {(2,2), (2,3)},
          -- so n - 2 < sumC2 < C(A,2) + C(B,2) has no integer solution!
          have : (A.card = 2 ∧ B.card = 2) ∨ (A.card = 2 ∧ B.card = 3) := by omega
          rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a, b] at hlt_dstar hAB_sum; norm_num at hlt_dstar; omega)
        · by_cases h6 : Fintype.card V = 6
          · exact iso_of_card_six_non_basic T T' hT hT' h6 (hcard ▸ h6)
              hdisj huniv hA_ind hB_ind hdisj' huniv' hA'_ind hB'_ind
              hA2 hAleB hAeq hBeq (by rw [h6] at hgt_path; exact hgt_path) hlt_dstar hsum_eq
          · by_cases h7 : Fintype.card V = 7
            · exact iso_of_card_seven_non_basic T T' hT hT' h7 (hcard ▸ h7)
                hdisj huniv hA_ind hB_ind hdisj' huniv' hA'_ind hB'_ind
                hA2 hAleB hAeq hBeq (by rw [h7] at hgt_path; exact hgt_path) hlt_dstar hsum_eq (hind 4)
            · -- Remaining range: 8 ≤ |V| ≤ 29, non-path (∃ deg ≥ 3), non-star & non-double-star (≥ 3 non-leaves)!
              have hge8 : 8 ≤ Fintype.card V := by omega
              have hdeg3T : ∃ v : V, 3 ≤ T.degree v := by
                by_contra h; push Not at h
                exact hIsPath (hpathT.2.mpr fun v => by have := h v; omega)
              have hdeg3T' : ∃ w : W, 3 ≤ T'.degree w := by
                by_contra h; push Not at h
                have := hpathT'.2.mpr fun w => by have := h w; omega
                omega
              have h3nl : ∀ {U : Type} [Fintype U] (G : SimpleGraph U) (hG : G.IsTree)
                  (X Y : Finset U), Disjoint X Y → X ∪ Y = Finset.univ →
                  (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
                  2 ≤ X.card → 2 ≤ Y.card →
                  ∑ v : U, Nat.choose (G.degree v) 2 < Nat.choose X.card 2 + Nat.choose Y.card 2 →
                  3 ≤ (Finset.univ.filter fun v : U => 2 ≤ G.degree v).card := by
                intro U _ G hG X Y hd hu hXi hYi hX2 hY2 hltU
                have hUcard : Fintype.card U = X.card + Y.card := by
                  rw [← Finset.card_univ, ← hu, Finset.card_union_of_disjoint hd]
                have hsd := bipartition_sum_deg hG hd hu hXi hYi
                have hXge1 : 1 ≤ (X.filter fun x => 2 ≤ G.degree x).card := by
                  by_contra h0
                  have hem : X.filter (fun x => 2 ≤ G.degree x) = ∅ := Finset.card_eq_zero.mp (by omega)
                  have hall1 : ∀ x ∈ X, G.degree x = 1 := fun x hx => by
                    have hp := tree_deg_pos hG (by omega) x
                    have hnt : ¬ 2 ≤ G.degree x := fun h => by
                      have : x ∈ X.filter (fun x => 2 ≤ G.degree x) := Finset.mem_filter.mpr ⟨hx, h⟩
                      rw [hem] at this; exact Finset.notMem_empty x this
                    omega
                  have hs : ∑ x ∈ X, G.degree x = X.card := by
                    rw [Finset.sum_congr rfl hall1, Finset.sum_const]; simp
                  omega
                have hYge1 : 1 ≤ (Y.filter fun y => 2 ≤ G.degree y).card := by
                  by_contra h0
                  have hem : Y.filter (fun y => 2 ≤ G.degree y) = ∅ := Finset.card_eq_zero.mp (by omega)
                  have hall1 : ∀ y ∈ Y, G.degree y = 1 := fun y hy => by
                    have hp := tree_deg_pos hG (by omega) y
                    have hnt : ¬ 2 ≤ G.degree y := fun h => by
                      have : y ∈ Y.filter (fun y => 2 ≤ G.degree y) := Finset.mem_filter.mpr ⟨hy, h⟩
                      rw [hem] at this; exact Finset.notMem_empty y this
                    omega
                  have hs : ∑ y ∈ Y, G.degree y = Y.card := by
                    rw [Finset.sum_congr rfl hall1, Finset.sum_const]; simp
                  omega
                have hpart : (Finset.univ.filter fun v : U => 2 ≤ G.degree v).card =
                    (X.filter fun x => 2 ≤ G.degree x).card + (Y.filter fun y => 2 ≤ G.degree y).card := by
                  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint]
                  exact Finset.disjoint_filter_filter hd
                by_contra hle2
                have hX1 : (X.filter fun x => 2 ≤ G.degree x).card = 1 := by omega
                have hY1 : (Y.filter fun y => 2 ≤ G.degree y).card = 1 := by omega
                obtain ⟨ux, hux⟩ := Finset.card_eq_one.mp hX1
                obtain ⟨uy, huy⟩ := Finset.card_eq_one.mp hY1
                have hXeq_c : ∑ x ∈ X, Nat.choose (G.degree x) 2 = Nat.choose Y.card 2 := by
                  have hbm := (sum_choose_two_le_and_eq_iff X (fun v => G.degree v) (fun x _ => tree_deg_pos hG (by omega) x)).2
                  have hk : ∑ x ∈ X, (G.degree x - 1) = Y.card - 1 := by
                    have h1 : ∑ x ∈ X, (G.degree x - 1) + X.card = ∑ x ∈ X, G.degree x := by
                      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun x _ => ?_; have := tree_deg_pos hG (by omega) x; omega
                    omega
                  rw [hk, Nat.sub_add_cancel (by omega)] at hbm
                  refine hbm.mpr fun a ha b hb hab => ?_
                  by_cases ha2 : 2 ≤ G.degree a
                  · have hau : a = ux := Finset.mem_singleton.mp (hux ▸ Finset.mem_filter.mpr ⟨ha, ha2⟩)
                    have hb1 : ¬ 2 ≤ G.degree b := fun hb2 => by
                      have hbu : b = ux := Finset.mem_singleton.mp (hux ▸ Finset.mem_filter.mpr ⟨hb, hb2⟩)
                      exact hab (hau.trans hbu.symm)
                    have := tree_deg_pos hG (by omega) b; have : G.degree b - 1 = 0 := by omega
                    rw [this, mul_zero]
                  · have := tree_deg_pos hG (by omega) a; have : G.degree a - 1 = 0 := by omega
                    rw [this, zero_mul]
                have hYeq_c : ∑ y ∈ Y, Nat.choose (G.degree y) 2 = Nat.choose X.card 2 := by
                  have hbm := (sum_choose_two_le_and_eq_iff Y (fun v => G.degree v) (fun y _ => tree_deg_pos hG (by omega) y)).2
                  have hk : ∑ y ∈ Y, (G.degree y - 1) = X.card - 1 := by
                    have h1 : ∑ y ∈ Y, (G.degree y - 1) + Y.card = ∑ y ∈ Y, G.degree y := by
                      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun y _ => ?_; have := tree_deg_pos hG (by omega) y; omega
                    omega
                  rw [hk, Nat.sub_add_cancel (by omega)] at hbm
                  refine hbm.mpr fun a ha b hb hab => ?_
                  by_cases ha2 : 2 ≤ G.degree a
                  · have hau : a = uy := Finset.mem_singleton.mp (huy ▸ Finset.mem_filter.mpr ⟨ha, ha2⟩)
                    have hb1 : ¬ 2 ≤ G.degree b := fun hb2 => by
                      have hbu : b = uy := Finset.mem_singleton.mp (huy ▸ Finset.mem_filter.mpr ⟨hb, hb2⟩)
                      exact hab (hau.trans hbu.symm)
                    have := tree_deg_pos hG (by omega) b; have : G.degree b - 1 = 0 := by omega
                    rw [this, mul_zero]
                  · have := tree_deg_pos hG (by omega) a; have : G.degree a - 1 = 0 := by omega
                    rw [this, zero_mul]
                have hsplit : ∑ v : U, Nat.choose (G.degree v) 2 =
                    ∑ x ∈ X, Nat.choose (G.degree x) 2 + ∑ y ∈ Y, Nat.choose (G.degree y) 2 := by
                  rw [← Finset.sum_union hd, hu]
                omega
              have h3T := h3nl T hT A B hdisj huniv hA_ind hB_ind hA2 hB2 hlt_dstar
              have h3T' := h3nl T' hT' A' B' hdisj' huniv' hA'_ind hB'_ind
                (hAeq ▸ hA2) (hBeq ▸ hB2) (by rw [← hsum_eq, ← hAeq, ← hBeq]; exact hlt_dstar)
              by_cases hle15 : Fintype.card V ≤ 15
              · exact h1 V W T T' hcard hge8 hle15 hT hT' hdeg3T hdeg3T' h3T h3T' hsum_eq hind hcoeff
              · exact h2 V W T T' hcard (by omega) hle29 hT hT' hdeg3T hdeg3T' h3T h3T' hsum_eq hind hcoeff

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1
