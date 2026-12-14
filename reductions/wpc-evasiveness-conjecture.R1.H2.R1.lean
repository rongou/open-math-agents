import OMAReductions.R_wpc_evasiveness_conjecture_R1

-- Reduction wpc-evasiveness-conjecture.R1.H2.R1 of odd non-prime-power Evasiveness
-- Credit: @jrobert1430-cyber
-- Exact Fermat-product dimension lower bound max_{G ∉ P} |E(G)| ≥ qr(q + r - 2) / 2
-- (and Alexander dual min_{G ∈ P} |E(G)| ≤ qr(q - 1)(r - 1) / 2) for all distinct odd
-- Fermat primes q > r ≥ 3, giving dim(Δ) ≥ 44 and min_forb ≤ 60 at n = 15.

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R1

open OMA.S_wpc_evasiveness_conjecture

section Internal

open scoped BigOperators Classical

/-! ### Part 1: Universal chain complex on lists of finsets -/

section ChainComplex

variable {E R : Type*} [CommRing R]

private lemma eraseIdx_map_eq {α β : Type*} (f : α → β) (L : List α) (i : ℕ) :
    (L.map f).eraseIdx i = (L.eraseIdx i).map f := by
  induction L generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

/-- Boundary of a single list `L` as a formal `R`-linear combination of its `eraseIdx` faces. -/
private noncomputable def bdList (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ i : Fin L.length, Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)

/-- Universal boundary operator on `List (Finset E) →₀ R`. -/
private noncomputable def bd (E R : Type*) [CommRing R] :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (bdList (E := E) (R := R))

private lemma bd_single (L : List (Finset E)) (r : R) :
    bd E R (Finsupp.single L r) = r • bdList (R := R) L := by
  simp [bd]

private lemma bd_single_one (L : List (Finset E)) :
    bd E R (Finsupp.single L (1 : R)) = bdList (R := R) L := by
  simp [bd]

private lemma bd_bdList (L : List (Finset E)) :
    bd E R (bdList (R := R) L) = 0 := by
  unfold bdList
  rw [map_sum]
  have hterm : ∀ i : Fin L.length,
      bd E R (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)) =
      ∑ j : Fin (L.eraseIdx i.1).length,
        Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1)) := by
    intro i
    rw [bd_single]
    unfold bdList
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hterm]
  generalize hlen : L.length = n
  cases n with
  | zero => simp
  | succ m =>
    have hlen_er : ∀ i : Fin (m + 1), (L.eraseIdx i.1).length = m := fun i => by
      rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
    let f : ℕ → ℕ → (List (Finset E) →₀ R) := fun i j =>
      Finsupp.single ((L.eraseIdx i).eraseIdx j) (((-1 : R) ^ i) * ((-1 : R) ^ j))
    have hsum_eq :
        (∑ i : Fin (m + 1), ∑ j : Fin (L.eraseIdx i.1).length,
          Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1))) =
        ∑ i : Fin (m + 1), ∑ j : Fin m, f i.1 j.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_equiv (finCongr (hlen_er i)) (by simp) fun j _ => ?_
      rfl
    rw [hsum_eq, ← Finset.sum_product', Finset.univ_product_univ]
    let S₁ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.1.1 ≤ p.2.1)
    let S₂ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.2.1 < p.1.1)
    have hpart : (∑ p : Fin (m + 1) × Fin m, f p.1.1 p.2.1) =
        (∑ p ∈ S₁, f p.1.1 p.2.1) + (∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_union]
      · congr 1
        ext p
        simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        omega
    rw [hpart]
    have hbij : (∑ p ∈ S₁, f p.1.1 p.2.1) = -(∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp =>
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
        (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · ext
          · simp; omega
          · simp
      · intro p hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [f]
        have her : (L.eraseIdx (p.2.1 + 1)).eraseIdx p.1.1 = (L.eraseIdx p.1.1).eraseIdx p.2.1 := by
          have h1 : p.2.1 + 1 < L.length := by omega
          have h2 : p.1.1 < (L.eraseIdx (p.2.1 + 1)).length := by
            rw [List.length_eraseIdx_of_lt h1]; omega
          have h3 : p.1.1 < L.length := by omega
          have h4 : p.2.1 < (L.eraseIdx p.1.1).length := by
            rw [List.length_eraseIdx_of_lt h3]; omega
          refine List.ext_getElem ?_ ?_
          · rw [List.length_eraseIdx_of_lt h2, List.length_eraseIdx_of_lt h1,
                List.length_eraseIdx_of_lt h4, List.length_eraseIdx_of_lt h3]
          · intro k hk1 hk2
            by_cases hkp1 : k < p.1.1
            · rw [List.getElem_eraseIdx_of_lt hk1 hkp1,
                  List.getElem_eraseIdx_of_lt _ (by omega),
                  List.getElem_eraseIdx_of_lt hk2 (by omega),
                  List.getElem_eraseIdx_of_lt _ hkp1]
            · by_cases hkp2 : k < p.2.1
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_lt _ (by omega),
                    List.getElem_eraseIdx_of_lt hk2 hkp2,
                    List.getElem_eraseIdx_of_ge _ (by omega)]
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega),
                    List.getElem_eraseIdx_of_ge hk2 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega)]
        rw [her, ← Finsupp.single_neg]
        congr 1
        rw [pow_succ]
        ring
    rw [hbij, neg_add_cancel]

private lemma bd_comp_bd (c : List (Finset E) →₀ R) : bd E R (bd E R c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r => rw [bd_single, map_smul, bd_bdList, smul_zero]

/-- A subcomplex is a set of lists closed under `eraseIdx`. -/
private def IsSubcomplex (K : Set (List (Finset E))) : Prop :=
  ∀ L ∈ K, ∀ i < L.length, L.eraseIdx i ∈ K

/-- Degree-`d` chains supported on `K`. -/
private def ChainSub (E R : Type*) [CommRing R] (K : Set (List (Finset E))) (d : ℕ) :
    Submodule R (List (Finset E) →₀ R) where
  carrier := { c | ∀ L ∈ c.support, L ∈ K ∧ L.length = d }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy L hL
    rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
    · exact hx L h
    · exact hy L h
  smul_mem' := by
    intro r x hx L hL
    exact hx L (Finsupp.support_smul hL)

private lemma single_mem_chainSub {K : Set (List (Finset E))} {d : ℕ} {L : List (Finset E)}
    {r : R} (hK : L ∈ K) (hlen : L.length = d) :
    Finsupp.single L r ∈ ChainSub E R K d := by
  intro M hM
  have hEq : M = L := Finset.mem_singleton.mp (Finsupp.support_single_subset hM)
  exact hEq ▸ ⟨hK, hlen⟩

private lemma bd_mem_chainSub {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K (d + 1)) :
    bd E R c ∈ ChainSub E R K d := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rcases hc L hL with ⟨hLK, hLlen⟩
  rw [bd_single]
  refine Submodule.smul_mem _ _ ?_
  unfold bdList
  refine Submodule.sum_mem _ fun i _ => ?_
  refine single_mem_chainSub (hK L hLK i.1 i.2) ?_
  rw [List.length_eraseIdx_of_lt i.2, hLlen]
  omega

private lemma bd_eq_zero_of_deg_zero {K : Set (List (Finset E))} {c : List (Finset E) →₀ R}
    (hc : c ∈ ChainSub E R K 0) : bd E R c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun L hL => ?_
  have hlen : L.length = 0 := (hc L hL).2
  rw [bd_single]
  unfold bdList
  have : Finset.univ (α := Fin L.length) = ∅ := by
    ext i
    have hi := i.2
    omega
  simp [this]

/-- Reduced `R`-acyclicity of a subcomplex `K` (shifted by `+1`: `d = 0` is `H̃_{-1}`). -/
private def Acyclic (R : Type*) [CommRing R] (K : Set (List (Finset E))) : Prop :=
  ∀ d : ℕ, ∀ c ∈ ChainSub E R K d, bd E R c = 0 →
    ∃ b ∈ ChainSub E R K (d + 1), bd E R b = c

end ChainComplex

/-! ### Part 2: Order complex `sd Δ`, `chainElem`, Cone Lemma, and Mayer-Vietoris -/

section OrderComplex

variable {E R : Type*} [CommRing R]

/-- The order complex `sd Δ` of strictly increasing chains of nonempty faces of `Δ`
(including the empty chain `[]`). -/
private def sd (Δ : Finset (Finset E)) : Set (List (Finset E)) :=
  { L | L.Pairwise (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty }

private lemma nil_mem_sd (Δ : Finset (Finset E)) : [] ∈ sd Δ :=
  ⟨List.Pairwise.nil, by simp⟩

private lemma isSubcomplex_sd (Δ : Finset (Finset E)) : IsSubcomplex (sd Δ) := by
  intro L hL i _
  refine ⟨hL.1.sublist (List.eraseIdx_sublist L i), fun A hA => ?_⟩
  exact hL.2 A ((List.eraseIdx_sublist L i).subset hA)

/-- Maps a strictly increasing list `L` to `Finsupp.single L 1`, and any other list to `0`. -/
private noncomputable def chainElem (R : Type*) [CommRing R] (L : List (Finset E)) :
    List (Finset E) →₀ R :=
  if L.Pairwise (· ⊂ ·) then Finsupp.single L 1 else 0

private lemma chainElem_of_pairwise {L : List (Finset E)} (h : L.Pairwise (· ⊂ ·)) :
    chainElem R L = Finsupp.single L 1 := by
  simp [chainElem, h]

private lemma chainElem_mem_chainSub {Δ : Finset (Finset E)} {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) :
    chainElem R L ∈ ChainSub E R (sd Δ) L.length := by
  unfold chainElem
  split_ifs with h
  · exact single_mem_chainSub ⟨h, hmem⟩ rfl
  · exact Submodule.zero_mem _

private lemma exists_adj_eq_of_pairwise_subset_not_ssubset {L : List (Finset E)}
    (hsub : L.Pairwise (· ⊆ ·)) (hnot : ¬ L.Pairwise (· ⊂ ·)) :
    ∃ k : ℕ, ∃ hk : k + 1 < L.length, L[k] = L[k + 1] := by
  induction L with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.pairwise_singleton _ a) hnot
    | cons b t' =>
      rw [List.pairwise_cons] at hsub
      by_cases hab : a = b
      · exact ⟨0, by simp, hab⟩
      · have hab_sub : a ⊆ b := hsub.1 b (by simp)
        have hab_ssub : a ⊂ b := ssubset_iff_subset_ne.mpr ⟨hab_sub, hab⟩
        have hall_ssub : ∀ x ∈ b :: t', a ⊂ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hab_ssub
          · exact lt_of_lt_of_le hab_ssub ((List.pairwise_cons.mp hsub.2).1 x hx')
        have ht_not : ¬ (b :: t').Pairwise (· ⊂ ·) := by
          intro ht
          exact hnot (List.pairwise_cons.mpr ⟨hall_ssub, ht⟩)
        rcases ih hsub.2 ht_not with ⟨k, hk, heq⟩
        exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, heq⟩

private lemma not_pairwise_ssubset_eraseIdx_of_adj_eq {L : List (Finset E)}
    {k : ℕ} (hk : k + 1 < L.length) (heq : L[k] = L[k + 1])
    {i : ℕ} (hi1 : i ≠ k) (hi2 : i ≠ k + 1) :
    ¬ (L.eraseIdx i).Pairwise (· ⊂ ·) := by
  intro hp
  rw [List.pairwise_iff_getElem] at hp
  by_cases hik : i < k
  · have h1 : k - 1 < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have h2 : k < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have hlt := hp (k - 1) k h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_ge h1 (by omega),
        List.getElem_eraseIdx_of_ge h2 (by omega)] at hlt
    have heq' : L[k - 1 + 1] = L[k + 1] := by
      have : k - 1 + 1 = k := by omega
      simp only [this, heq]
    exact lt_irrefl _ (heq' ▸ hlt)
  · have hki : k + 1 < i := by omega
    have h1 : k < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have h2 : k + 1 < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have hlt := hp k (k + 1) h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_lt h1 (by omega),
        List.getElem_eraseIdx_of_lt h2 (by omega)] at hlt
    exact lt_irrefl _ (heq ▸ hlt)

private lemma eraseIdx_eq_of_adj_eq {L : List (Finset E)} {k : ℕ}
    (hk : k + 1 < L.length) (heq : L[k] = L[k + 1]) :
    L.eraseIdx k = L.eraseIdx (k + 1) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt hk]
  · intro i h1 h2
    by_cases hik : i < k
    · rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_eraseIdx_of_lt h2 (by omega)]
    · by_cases hik' : i = k
      · subst hik'
        rw [List.getElem_eraseIdx_of_ge h1 (le_refl _),
            List.getElem_eraseIdx_of_lt h2 (by omega)]
        exact heq.symm
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega),
            List.getElem_eraseIdx_of_ge h2 (by omega)]

/-- Key universal identity: for any weakly increasing list `L`, `bd (chainElem L)` equals
the alternating sum of `chainElem (L.eraseIdx i)`. -/
private lemma bd_chainElem_of_mono {L : List (Finset E)} (hsub : L.Pairwise (· ⊆ ·)) :
    bd E R (chainElem R L) =
      ∑ i : Fin L.length, (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) := by
  by_cases hp : L.Pairwise (· ⊂ ·)
  · rw [chainElem_of_pairwise hp, bd_single_one]
    unfold bdList
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : (L.eraseIdx i.1).Pairwise (· ⊂ ·) := hp.sublist (List.eraseIdx_sublist _ _)
    rw [chainElem_of_pairwise hpi, Finsupp.smul_single, smul_eq_mul, mul_one]
  · have hlhs : chainElem R L = 0 := by simp [chainElem, hp]
    rw [hlhs, map_zero]
    rcases exists_adj_eq_of_pairwise_subset_not_ssubset hsub hp with ⟨k, hk, heq⟩
    let i₁ : Fin L.length := ⟨k, by omega⟩
    let i₂ : Fin L.length := ⟨k + 1, hk⟩
    have hne : i₁ ≠ i₂ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [i₁, i₂] at hv
      omega
    have hzero : ∀ i : Fin L.length, i ∉ ({i₁, i₂} : Finset (Fin L.length)) →
        (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.1 ≠ k := fun h => hi.1 (Fin.ext h)
      have h2 : i.1 ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      have hnot := not_pairwise_ssubset_eraseIdx_of_adj_eq hk heq h1 h2
      simp [chainElem, hnot]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin L.length)))
      (fun i _ hi => hzero i hi)]
    rw [Finset.sum_pair hne]
    simp only [i₁, i₂]
    rw [eraseIdx_eq_of_adj_eq hk heq, ← add_smul, pow_succ]
    simp

/-- Auxiliary list `L.take (k + 1) ++ (L.drop k).map (insert s)` for the first cone homotopy. -/
private def prismList [DecidableEq E] (s : E) (L : List (Finset E)) (k : ℕ) : List (Finset E) :=
  L.take (k + 1) ++ (L.drop k).map (insert s)

private lemma prismList_length [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).length = L.length + 1 := by
  unfold prismList
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

private lemma prismList_pairwise_subset [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) :
    ∀ k < L.length, (prismList s L k).Pairwise (· ⊆ ·) := by
  intro k hk
  have hsub : L.Pairwise (· ⊆ ·) := hL.imp (fun h => le_of_lt h)
  unfold prismList
  rw [List.pairwise_append]
  refine ⟨hsub.take, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hsub.drop.imp (fun h => Finset.insert_subset_insert s h)
  · intro a ha b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩
    rw [List.mem_iff_getElem] at ha hb'
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb' with ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop] at hi hj
    rw [List.getElem_take, List.getElem_drop]
    have hij : i ≤ k + j := by omega
    have hle : L[i] ⊆ L[k + j] := by
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hL) i (k + j) (by omega) (by omega) hlt)
      · simp [heq]
    exact hle.trans (Finset.subset_insert s _)

private lemma prismList_mem_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) (k : ℕ) :
    ∀ A ∈ prismList s L k, A ∈ Δ ∧ A.Nonempty := by
  intro A hA
  unfold prismList at hA
  rcases List.mem_append.mp hA with h1 | h2
  · exact hmem A (List.mem_of_mem_take h1)
  · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
    have hB' := hmem B (List.mem_of_mem_drop hB)
    exact ⟨hcone B hB'.1, Finset.insert_nonempty s B⟩

private lemma eraseIdx_prismList_lt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hjk : j < k) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx j) (k - 1) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by omega : j < (L.take (k + 1)).length),
        List.length_take, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : i < (L.eraseIdx j).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take]
      by_cases hij : i < j
      · rw [List.getElem_eraseIdx_of_lt h1 hij, List.getElem_take,
            List.getElem_eraseIdx_of_lt h2' hij]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_take,
            List.getElem_eraseIdx_of_ge h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_drop, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : k - 1 + i < (L.eraseIdx j).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop, List.getElem_drop, List.getElem_eraseIdx_of_ge h2' (by omega)]
      congr 1; omega

private lemma eraseIdx_prismList_gt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hj1 : k + 1 < j) (hj2 : j < L.length + 1) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx (j - 1)) k := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, eraseIdx_map_eq]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_take, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h1' : i < k + 1 := by simp only [List.length_take] at h1; omega
      have h2' : i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take, List.getElem_take, List.getElem_eraseIdx_of_lt h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by simp; omega : j - (k + 1) < (L.drop k).length),
        List.length_drop, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h2' : k + i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop]
      by_cases hi : i < j - (k + 1)
      · rw [List.getElem_eraseIdx_of_lt h1 hi, List.getElem_drop,
          List.getElem_eraseIdx_of_lt h2' (by omega)]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_drop,
          List.getElem_eraseIdx_of_ge h2' (by omega)]
        congr 1

private lemma eraseIdx_prismList_eq [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx k = L.take k ++ (L.drop k).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp [List.length_eraseIdx_of_lt (by omega : k < (L.take (k + 1)).length)]; omega
  · intro i h1 h2
    have hik : i < k := by simp only [List.length_take] at h2; omega
    rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_take, List.getElem_take]

private lemma eraseIdx_prismList_succ [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx (k + 1) = L.take (k + 1) ++ (L.drop (k + 1)).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, Nat.sub_self, eraseIdx_map_eq]
  congr 2
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    rw [List.getElem_eraseIdx_of_ge h1 (Nat.zero_le _), List.getElem_drop, List.getElem_drop]
    congr 1; omega

/-- First cone homotopy `h₁` from `id` to `L ↦ L.map (insert s)`. -/
private noncomputable def h1List [DecidableEq E] (R : Type*) [CommRing R] (s : E)
    (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ k : Fin L.length, (-1 : R) ^ k.1 • chainElem R (prismList s L k.1)

private noncomputable def h1Op [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (h1List R s)

private noncomputable def insOp [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R (L.map (insert s)))

private lemma bd_h1_add_h1_bd [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hne : L ≠ []) :
    bd E R (h1Op R s (Finsupp.single L 1)) + h1Op R s (bd E R (Finsupp.single L 1)) =
      insOp R s (Finsupp.single L 1) - Finsupp.single L 1 := by
  simp only [h1Op, insOp, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  let F : Fin L.length × Fin (L.length + 1) → (List (Finset E) →₀ R) := fun p =>
    ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) • chainElem R ((prismList s L p.1.1).eraseIdx p.2.1)
  let G : Fin L.length × Fin (L.length - 1) → (List (Finset E) →₀ R) := fun q =>
    ((-1 : R) ^ q.1.1 * (-1 : R) ^ q.2.1) • chainElem R (prismList s (L.eraseIdx q.1.1) q.2.1)
  have hterm1 : bd E R (h1List R s L) = ∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j) := by
    unfold h1List
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, bd_chainElem_of_mono (prismList_pairwise_subset s hL k.1 k.2), Finset.smul_sum]
    refine Finset.sum_equiv (finCongr (prismList_length s L k.2)) (by simp) fun j _ => ?_
    simp only [F, smul_smul]; rfl
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hterm2 :
      Finsupp.linearCombination R (h1List R s) (bdList (R := R) L) =
      ∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r) := by
    unfold bdList
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single]
    unfold h1List
    rw [Finset.smul_sum]
    have hler : (L.eraseIdx i.1).length = L.length - 1 := List.length_eraseIdx_of_lt i.2
    refine Finset.sum_equiv (finCongr hler) (by simp) fun r _ => ?_
    simp only [G, smul_smul]; rfl
  rw [hterm1, hterm2]
  have hsplit1 :
      (∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hdisj12 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hdisj123 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hdisj1234 : Disjoint
        ((Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
          Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_union hdisj1234]
    congr 1; ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hsplit2 :
      (∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r)) =
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  have hcancel1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1 + 1, by omega⟩, ⟨q.1.1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_lt s L p.1.2 hp, ← neg_smul]
        congr 1
        have hk : p.1.1 = (p.1.1 - 1) + 1 := by omega
        conv_lhs => rw [hk, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  have hcancel2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          have hp2 : p.2.1 < L.length + 1 := p.2.2
          (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_gt s L p.1.2 hp p.2.2, ← neg_smul]
        congr 1
        have hj : p.2.1 = (p.2.1 - 1) + 1 := by omega
        conv_lhs => rw [hj, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  let T : ℕ → (List (Finset E) →₀ R) := fun k =>
    chainElem R (L.take k ++ (L.drop k).map (insert s))
  have hdiag1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) =
      ∑ k ∈ Finset.range L.length, T k := by
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_eq s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ p.1.1 = 1 := by
        rw [← mul_pow]; simp
      rw [hsq, one_smul]
  have hdiag2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) =
      -(∑ k ∈ Finset.range L.length, T (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k + 1, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_succ s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ (p.1.1 + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
      rw [hsq, neg_one_smul]
  have htelesc : (∑ k ∈ Finset.range L.length, T k) + -(∑ k ∈ Finset.range L.length, T (k + 1)) =
      T 0 - T L.length := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' T L.length
  have hT0 : T 0 = chainElem R (L.map (insert s)) := by simp [T]
  have hTd : T L.length = Finsupp.single L 1 := by
    simp only [T, List.take_length, List.drop_length, List.map_nil, List.append_nil,
      chainElem_of_pairwise hL]
  rw [hsplit1, hsplit2, hdiag1, hdiag2]
  have hrearr :
      ∀ (a b c d e f : List (Finset E) →₀ R),
        a + e = 0 → d + f = 0 →
        (a + b + c + d) + (e + f) = b + c := by
    intro a b c d e f h1 h2
    calc (a + b + c + d) + (e + f)
        = (a + e) + (d + f) + (b + c) := by abel
      _ = 0 + 0 + (b + c) := by rw [h1, h2]
      _ = b + c := by simp
  rw [hrearr _ _ _ _ _ _ hcancel1 hcancel2, htelesc, hT0, hTd]

/-- Second cone homotopy `h₂`: prepend `{s}` to chains whose elements all contain `s`. -/
private noncomputable def h2Op (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R ({s} :: L))

private lemma bd_h2_add_h2_bd (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hs : ∀ A ∈ L, s ∈ A) :
    bd E R (h2Op R s (Finsupp.single L 1)) + h2Op R s (bd E R (Finsupp.single L 1)) =
      Finsupp.single L 1 := by
  simp only [h2Op, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  have hmono : ({s} :: L).Pairwise (· ⊆ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun A hA => Finset.singleton_subset_iff.mpr (hs A hA), hL.imp (fun h => le_of_lt h)⟩
  rw [bd_chainElem_of_mono hmono]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, List.eraseIdx_zero, List.tail_cons,
    chainElem_of_pairwise hL, Fin.val_succ, List.eraseIdx_cons_succ]
  unfold bdList
  rw [map_sum]
  have hcancel :
      (∑ i : Fin L.length, (-1 : R) ^ (i.1 + 1) • chainElem R ({s} :: L.eraseIdx i.1)) +
      (∑ i : Fin L.length,
        Finsupp.linearCombination R (fun M => chainElem R ({s} :: M))
          (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.linearCombination_single, ← add_smul, pow_succ]
    simp
  rw [add_assoc, hcancel, add_zero]

/-- **Cone Lemma**: if `Δ` is a nonempty downward-closed family with cone apex `s`,
then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
private lemma acyclic_sd_of_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hempty : ∅ ∈ Δ) (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) :
    Acyclic R (sd Δ) := by
  have hs_mem : {s} ∈ Δ := by
    have := hcone ∅ hempty
    simpa using this
  intro d c hc hbdc
  cases d with
  | zero =>
    refine ⟨h2Op R s c, ?_, ?_⟩
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      simp only [h2Op, Finsupp.linearCombination_single]
      refine Submodule.smul_mem _ _ ?_
      exact chainElem_mem_chainSub (by simp [hs_mem])
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      have h0 := bd_h2_add_h2_bd (R := R) s (L := []) List.Pairwise.nil (by simp)
      have hbd0 : bd E R (Finsupp.single ([] : List (Finset E)) (1 : R)) = 0 :=
        bd_eq_zero_of_deg_zero (single_mem_chainSub (nil_mem_sd Δ) rfl)
      rw [hbd0, map_zero, add_zero] at h0
      have hsmul : Finsupp.single ([] : List (Finset E)) (c []) =
          c [] • Finsupp.single [] (1 : R) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, h0]
  | succ m =>
    let c' := insOp R s c
    have hh1_eq : bd E R (h1Op R s c) = c' - c := by
      have htot : bd E R (h1Op R s c) + h1Op R s (bd E R c) = c' - c := by
        dsimp only [c']
        conv_lhs => rw [← Finsupp.sum_single c]
        conv_rhs => rw [← Finsupp.sum_single c]
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        have hne : L ≠ [] := by intro h; subst h; simp at hLlen
        have hsmul : Finsupp.single L (c L) = c L • Finsupp.single L (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, ← smul_sub, bd_h1_add_h1_bd s hLsd.1 hne]
      rw [hbdc, map_zero, add_zero] at htot
      exact htot
    have hc'_supp : ∀ M ∈ c'.support, M ∈ sd Δ ∧ M.length = m + 1 ∧ ∀ A ∈ M, s ∈ A := by
      let S : Submodule R (List (Finset E) →₀ R) :=
        { carrier := { x | ∀ N ∈ x.support, N ∈ sd Δ ∧ N.length = m + 1 ∧ ∀ A ∈ N, s ∈ A }
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy N hN
            rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
            · exact hx N h
            · exact hy N h
          smul_mem' := by
            intro r x hx N hN
            exact hx N (Finsupp.support_smul hN) }
      have hc'_in_S : c' ∈ S := by
        dsimp only [c']
        rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [insOp, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold chainElem
        split_ifs with hp
        · intro N hN
          have hNEq : N = L.map (insert s) :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hN)
          subst hNEq
          refine ⟨⟨hp, fun A hA => ?_⟩, by simp [hLlen], fun A hA => ?_⟩
          · rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
            exact ⟨hcone B (hLsd.2 B hB).1, Finset.insert_nonempty s B⟩
          · rcases List.mem_map.mp hA with ⟨B, _, rfl⟩
            exact Finset.mem_insert_self s B
        · exact Submodule.zero_mem _
      exact hc'_in_S
    have hbdc' : bd E R c' = 0 := by
      have : c' = c + bd E R (h1Op R s c) := by rw [hh1_eq]; abel
      rw [this, map_add, hbdc, bd_comp_bd, add_zero]
    have hh2_eq : bd E R (h2Op R s c') = c' := by
      have htot : bd E R (h2Op R s c') + h2Op R s (bd E R c') = c' := by
        conv_lhs => rw [← Finsupp.sum_single c']
        conv_rhs => rw [← Finsupp.sum_single c']
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, _, hMs⟩
        have hsmul : Finsupp.single M (c' M) = c' M • Finsupp.single M (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, bd_h2_add_h2_bd s hMsd.1 hMs]
      rw [hbdc', map_zero, add_zero] at htot
      exact htot
    refine ⟨h2Op R s c' - h1Op R s c, ?_, ?_⟩
    · refine Submodule.sub_mem _ ?_ ?_
      · rw [← Finsupp.sum_single c', Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, hMlen, _⟩
        simp only [h2Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        have hlen' : ({s} :: M).length = m + 1 + 1 := by simp [hMlen]
        rw [← hlen']
        refine chainElem_mem_chainSub fun A hA => ?_
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact ⟨hs_mem, Finset.singleton_nonempty s⟩
        · exact hMsd.2 A hA'
      · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [h1Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold h1List
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        have hlen' : (prismList s L k.1).length = m + 1 + 1 := by
          rw [prismList_length s L k.2, hLlen]
        rw [← hlen']
        exact chainElem_mem_chainSub (prismList_mem_cone hcone hLsd.2 k.1)
    · rw [map_sub, hh2_eq, hh1_eq]
      abel

/-- **Mayer-Vietoris Lemma**: if `K₁`, `K₂`, and `K₁ ∩ K₂` are `R`-acyclic subcomplexes,
then `K₁ ∪ K₂` is `R`-acyclic. -/
private lemma acyclic_union_of_acyclic {K₁ K₂ : Set (List (Finset E))}
    (hK₁ : IsSubcomplex K₁) (hK₂ : IsSubcomplex K₂)
    (hA₁ : Acyclic R K₁) (hA₂ : Acyclic R K₂) (hA₁₂ : Acyclic R (K₁ ∩ K₂)) :
    Acyclic R (K₁ ∪ K₂) := by
  intro d c hc hbdc
  let c₁ : List (Finset E) →₀ R := c.filter (fun L => L ∈ K₁)
  let c₂ : List (Finset E) →₀ R := c - c₁
  have hc_eq : c = c₁ + c₂ := by simp [c₂]
  have hc₁_mem : c₁ ∈ ChainSub E R K₁ d := by
    intro L hL
    have hne : c₁ L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases h1 : L ∈ K₁
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show c₁ L = c L from Finsupp.filter_apply_pos _ _ h1] at hne
      exact ⟨h1, (hc L hcL).2⟩
    · exfalso
      exact hne (Finsupp.filter_apply_neg _ _ h1)
  have hc₂_mem : c₂ ∈ ChainSub E R K₂ d := by
    intro L hL
    by_cases h1 : L ∈ K₁
    · exfalso
      have h0 : c₂ L = 0 := by simp [c₂, c₁, Finsupp.filter_apply_pos _ _ h1]
      exact (Finsupp.mem_support_iff.mp hL) h0
    · have hLc : L ∈ c.support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        intro hc0
        apply hL
        simp [c₂, c₁, hc0, Finsupp.filter_apply_neg _ _ h1]
      rcases (hc L hLc).1 with h1' | h2'
      · exact absurd h1' h1
      · exact ⟨h2', (hc L hLc).2⟩
  have hsub1 : ChainSub E R K₁ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inl (hx L hL).1, (hx L hL).2⟩
  have hsub2 : ChainSub E R K₂ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inr (hx L hL).1, (hx L hL).2⟩
  cases d with
  | zero =>
    rcases hA₁ 0 c₁ hc₁_mem (bd_eq_zero_of_deg_zero hc₁_mem) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ 0 c₂ hc₂_mem (bd_eq_zero_of_deg_zero hc₂_mem) with ⟨b₂, hb₂, hbdb₂⟩
    exact ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), by
      rw [map_add, hbdb₁, hbdb₂, ← hc_eq]⟩
  | succ m =>
    have hbd_rel : bd E R c₁ = - bd E R c₂ := by
      have : bd E R c₁ + bd E R c₂ = 0 := by rw [← map_add, ← hc_eq, hbdc]
      exact eq_neg_of_add_eq_zero_left this
    have hbdc₁_inter : bd E R c₁ ∈ ChainSub E R (K₁ ∩ K₂) m := by
      intro L hL
      have h1 := bd_mem_chainSub hK₁ hc₁_mem L hL
      have hL2 : L ∈ (bd E R c₂).support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        rw [hbd_rel] at hL
        simpa using hL
      have h2 := bd_mem_chainSub hK₂ hc₂_mem L hL2
      exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
    rcases hA₁₂ m (bd E R c₁) hbdc₁_inter (bd_comp_bd c₁) with ⟨a, ha, hbda⟩
    have ha₁ : a ∈ ChainSub E R K₁ (m + 1) := fun L hL => ⟨(ha L hL).1.1, (ha L hL).2⟩
    have ha₂ : a ∈ ChainSub E R K₂ (m + 1) := fun L hL => ⟨(ha L hL).1.2, (ha L hL).2⟩
    rcases hA₁ (m + 1) (c₁ - a) (Submodule.sub_mem _ hc₁_mem ha₁)
      (by rw [map_sub, hbda, sub_self]) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ (m + 1) (c₂ + a) (Submodule.add_mem _ hc₂_mem ha₂)
      (by rw [map_add, hbda, hbd_rel]; abel) with ⟨b₂, hb₂, hbdb₂⟩
    refine ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), ?_⟩
    rw [map_add, hbdb₁, hbdb₂]
    calc (c₁ - a) + (c₂ + a) = c₁ + c₂ := by abel
      _ = c := hc_eq.symm

end OrderComplex

/-! ### Part 3: Decision trees on finite ground sets and acyclicity of non-evasive complexes -/

section NonEvasive

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- Abstract Boolean decision tree querying membership in a finset `A : Finset E`. -/
private inductive BTree (E : Type*) : Type _
  | leaf : Bool → BTree E
  | node : E → BTree E → BTree E → BTree E

private def BTree.eval : BTree E → Finset E → Bool
  | .leaf b, _ => b
  | .node e l r, A => if e ∈ A then r.eval A else l.eval A

private def BTree.depth : BTree E → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Specialize a decision tree assuming `e ∈ A`. -/
private def BTree.fixTrue (e : E) : BTree E → BTree E
  | .leaf b => .leaf b
  | .node f l r => if f = e then r.fixTrue e else .node f (l.fixTrue e) (r.fixTrue e)

private lemma BTree.depth_fixTrue_le (e : E) (t : BTree E) :
    (t.fixTrue e).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [BTree.fixTrue, BTree.depth]
  | node f l r ihl ihr =>
    simp only [BTree.fixTrue]
    split_ifs
    · simp only [BTree.depth]; omega
    · simp only [BTree.depth]; omega

private lemma BTree.eval_fixTrue (e : E) (t : BTree E) (A : Finset E) :
    (t.fixTrue e).eval A = t.eval (insert e A) := by
  induction t with
  | leaf b => rfl
  | node f l r ihl ihr =>
    by_cases hfe : f = e
    · subst hfe
      simp [BTree.fixTrue, BTree.eval, ihr]
    · by_cases hfA : f ∈ A
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihr]
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihl]

private def DownClosed (Δ : Finset (Finset E)) : Prop :=
  ∀ A ∈ Δ, ∀ B : Finset E, B ⊆ A → B ∈ Δ

/-- **Non-evasive implies `R`-acyclic**: if `t` decides a nonempty downward-closed family `Δ`
on ground set `S` in depth `< |S|`, then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
private lemma acyclic_sd_of_btree_aux (d : ℕ) :
    ∀ (t : BTree E) (S : Finset E) (Δ : Finset (Finset E)),
      t.depth ≤ d →
      (∀ A ∈ Δ, A ⊆ S) → DownClosed Δ → ∅ ∈ Δ →
      (∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) →
      t.depth < S.card →
      Acyclic R (sd Δ) := by
  induction d with
  | zero =>
    intro t S Δ htd hsub _ hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node _ _ _ => simp [BTree.depth] at htd
  | succ d ih =>
    intro t S Δ htd hsub hdown hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node e l r =>
      have hl_le : l.depth ≤ d := by simp only [BTree.depth] at htd; omega
      have hr_le : r.depth ≤ d := by simp only [BTree.depth] at htd; omega
      by_cases heS : e ∈ S
      · have hl_depth : l.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        have hr_depth : r.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        let Δ_del : Finset (Finset E) := Δ.filter (fun A => e ∉ A)
        have hdel_sub : ∀ A ∈ Δ_del, A ⊆ S.erase e := by
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.subset_erase.mpr ⟨hsub A hAΔ, heA⟩
        have hdel_down : DownClosed Δ_del := by
          intro A hA B hBA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.mem_filter.mpr ⟨hdown A hAΔ B hBA, fun heB => heA (hBA heB)⟩
        have hdel_empty : ∅ ∈ Δ_del := Finset.mem_filter.mpr ⟨hempty, by simp⟩
        have hdel_eval : ∀ A : Finset E, A ⊆ S.erase e → (l.eval A = true ↔ A ∈ Δ_del) := by
          intro A hA
          have heA : e ∉ A := (Finset.subset_erase.mp hA).2
          have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
          have hte := heval A hAS
          simp only [BTree.eval, heA, ↓reduceIte] at hte
          rw [hte, Finset.mem_filter]
          exact ⟨fun h => ⟨h, heA⟩, fun h => h.1⟩
        have hAc_del : Acyclic R (sd Δ_del) :=
          ih l (S.erase e) Δ_del hl_le hdel_sub hdel_down hdel_empty hdel_eval hl_depth
        by_cases hsing : ({e} : Finset E) ∈ Δ
        · let Δ_lk : Finset (Finset E) := (Δ.filter (fun A => e ∈ A)).image (fun A => A.erase e)
          have hlk_iff : ∀ A : Finset E, A ∈ Δ_lk ↔ e ∉ A ∧ insert e A ∈ Δ := by
            intro A
            simp only [Δ_lk, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨B, ⟨hBΔ, heB⟩, rfl⟩
              exact ⟨Finset.notMem_erase e B, by rwa [Finset.insert_erase heB]⟩
            · rintro ⟨heA, hins⟩
              exact ⟨insert e A, ⟨hins, Finset.mem_insert_self e A⟩, Finset.erase_insert heA⟩
          have hlk_sub : ∀ A ∈ Δ_lk, A ⊆ S.erase e := by
            intro A hA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact Finset.subset_erase.mpr
              ⟨(Finset.subset_insert e A).trans (hsub _ hins), heA⟩
          have hlk_down : DownClosed Δ_lk := by
            intro A hA B hBA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact (hlk_iff B).mpr ⟨fun heB => heA (hBA heB),
              hdown _ hins _ (Finset.insert_subset_insert e hBA)⟩
          have hlk_empty : ∅ ∈ Δ_lk := (hlk_iff ∅).mpr ⟨by simp, by simpa using hsing⟩
          have hlk_eval : ∀ A : Finset E, A ⊆ S.erase e →
              ((r.fixTrue e).eval A = true ↔ A ∈ Δ_lk) := by
            intro A hA
            have heA : e ∉ A := (Finset.subset_erase.mp hA).2
            have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
            have hinsS : insert e A ⊆ S := Finset.insert_subset heS hAS
            have hte := heval (insert e A) hinsS
            simp only [BTree.eval, Finset.mem_insert_self, ↓reduceIte] at hte
            rw [BTree.eval_fixTrue, hte, hlk_iff]
            exact ⟨fun h => ⟨heA, h⟩, fun h => h.2⟩
          have hAc_lk : Acyclic R (sd Δ_lk) :=
            ih (r.fixTrue e) (S.erase e) Δ_lk
              ((BTree.depth_fixTrue_le e r).trans hr_le)
              hlk_sub hlk_down hlk_empty hlk_eval
              (lt_of_le_of_lt (BTree.depth_fixTrue_le e r) hr_depth)
          let Δ_st : Finset (Finset E) := Δ_lk ∪ Δ_lk.image (insert e)
          have hst_iff : ∀ A : Finset E, A ∈ Δ_st ↔ insert e A ∈ Δ := by
            intro A
            simp only [Δ_st, Finset.mem_union, Finset.mem_image, hlk_iff]
            constructor
            · rintro (⟨_, hins⟩ | ⟨B, ⟨_, hins⟩, rfl⟩)
              · exact hins
              · simpa using hins
            · intro hins
              by_cases heA : e ∈ A
              · right
                refine ⟨A.erase e, ⟨Finset.notMem_erase e A, ?_⟩, Finset.insert_erase heA⟩
                rw [Finset.insert_erase heA]
                rwa [Finset.insert_eq_of_mem heA] at hins
              · left; exact ⟨heA, hins⟩
          have hst_sub : ∀ A ∈ Δ_st, A ∈ Δ := fun A hA =>
            hdown _ ((hst_iff A).mp hA) A (Finset.subset_insert e A)
          have hst_down : DownClosed Δ_st := fun A hA B hBA =>
            (hst_iff B).mpr (hdown _ ((hst_iff A).mp hA) _ (Finset.insert_subset_insert e hBA))
          have hst_empty : ∅ ∈ Δ_st := (hst_iff ∅).mpr (by simpa using hsing)
          have hst_cone : ∀ A ∈ Δ_st, insert e A ∈ Δ_st := fun A hA => by
            rw [hst_iff] at hA ⊢; simpa using hA
          have hAc_st : Acyclic R (sd Δ_st) := acyclic_sd_of_cone hst_empty hst_cone
          have hsd_union : sd Δ = sd Δ_del ∪ sd Δ_st := by
            ext L
            simp only [Set.mem_union, sd]
            constructor
            · rintro ⟨hp, hmem⟩
              by_cases hall : ∀ A ∈ L, e ∉ A
              · left
                exact ⟨hp, fun A hA => ⟨Finset.mem_filter.mpr ⟨(hmem A hA).1, hall A hA⟩,
                  (hmem A hA).2⟩⟩
              · right
                push Not at hall
                rcases hall with ⟨A₀, hA₀L, heA₀⟩
                refine ⟨hp, fun A hA => ⟨?_, (hmem A hA).2⟩⟩
                have hneL : L ≠ [] := List.ne_nil_of_mem hA₀L
                let M := L.getLast hneL
                have hML : M ∈ L := List.getLast_mem hneL
                have hsub_M : ∀ B ∈ L, B ⊆ M := by
                  intro B hB
                  rw [List.mem_iff_getElem] at hB
                  rcases hB with ⟨i, hi, rfl⟩
                  have hMget : M = L[L.length - 1]'(by have := List.length_pos_of_ne_nil hneL; omega) :=
                    List.getLast_eq_getElem hneL
                  rw [hMget]
                  by_cases hil : i = L.length - 1
                  · subst hil; exact Finset.Subset.refl _
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hp) i (L.length - 1) hi
                      (by omega) (by omega))
                have heM : e ∈ M := hsub_M A₀ hA₀L heA₀
                have hMst : M ∈ Δ_st := (hst_iff M).mpr (by
                  rw [Finset.insert_eq_of_mem heM]; exact (hmem M hML).1)
                exact hst_down M hMst A (hsub_M A hA)
            · rintro (⟨hp, hmem⟩ | ⟨hp, hmem⟩)
              · exact ⟨hp, fun A hA => ⟨(Finset.mem_filter.mp (hmem A hA).1).1, (hmem A hA).2⟩⟩
              · exact ⟨hp, fun A hA => ⟨hst_sub A (hmem A hA).1, (hmem A hA).2⟩⟩
          have hsd_inter : sd Δ_del ∩ sd Δ_st = sd Δ_lk := by
            ext L
            simp only [Set.mem_inter_iff, sd]
            constructor
            · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
              refine ⟨hp, fun A hA => ⟨?_, (h1 A hA).2⟩⟩
              rw [hlk_iff]
              exact ⟨(Finset.mem_filter.mp (h1 A hA).1).2, (hst_iff A).mp (h2 A hA).1⟩
            · rintro ⟨hp, hmem⟩
              refine ⟨⟨hp, fun A hA => ?_⟩, ⟨hp, fun A hA => ?_⟩⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨heA, hins⟩
                exact ⟨Finset.mem_filter.mpr ⟨hdown _ hins A (Finset.subset_insert e A), heA⟩,
                  (hmem A hA).2⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨_, hins⟩
                exact ⟨(hst_iff A).mpr hins, (hmem A hA).2⟩
          rw [hsd_union]
          refine acyclic_union_of_acyclic (isSubcomplex_sd Δ_del) (isSubcomplex_sd Δ_st)
            hAc_del hAc_st ?_
          rw [hsd_inter]
          exact hAc_lk
        · have hEq : Δ = Δ_del := by
            ext A
            simp only [Δ_del, Finset.mem_filter]
            refine ⟨fun hA => ⟨hA, fun heA => hsing (hdown A hA {e}
              (Finset.singleton_subset_iff.mpr heA))⟩, fun h => h.1⟩
          rw [hEq]
          exact hAc_del
      · have hl_depth : l.depth < S.card := by
          simp only [BTree.depth] at hdepth; omega
        refine ih l S Δ hl_le hsub hdown hempty (fun A hAS => ?_) hl_depth
        have heA : e ∉ A := fun h => heS (hAS h)
        have hte := heval A hAS
        simpa [BTree.eval, heA] using hte

private lemma acyclic_sd_of_btree (t : BTree E) (S : Finset E) (Δ : Finset (Finset E))
    (hsub : ∀ A ∈ Δ, A ⊆ S) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (heval : ∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ))
    (hdepth : t.depth < S.card) :
    Acyclic R (sd Δ) :=
  acyclic_sd_of_btree_aux t.depth t S Δ (le_refl _) hsub hdown hempty heval hdepth

end NonEvasive

/-! ### Part 4: `𝔽_p`-Smith Theory for order-`p` permutation actions -/

section SmithTheory

variable {E : Type*}

/-- Action of a permutation `g` on faces `Finset E`. -/
private def actFace (g : Equiv.Perm E) (A : Finset E) : Finset E :=
  A.map g.toEmbedding

/-- Action of a permutation `g` on chains `List (Finset E)`. -/
private def actList (g : Equiv.Perm E) (L : List (Finset E)) : List (Finset E) :=
  L.map (actFace g)

private lemma actFace_one (A : Finset E) : actFace (1 : Equiv.Perm E) A = A := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

private lemma actFace_mul (g h : Equiv.Perm E) (A : Finset E) :
    actFace (g * h) A = actFace g (actFace h A) := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨h a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

private lemma actList_one (L : List (Finset E)) : actList (1 : Equiv.Perm E) L = L := by
  simp only [actList]
  have hf : actFace (1 : Equiv.Perm E) = id := funext actFace_one
  rw [hf, List.map_id]

private lemma actList_mul (g h : Equiv.Perm E) (L : List (Finset E)) :
    actList (g * h) L = actList g (actList h L) := by
  simp only [actList, List.map_map]
  refine List.map_congr_left fun A _ => actFace_mul g h A

private lemma actList_inv_left (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g⁻¹ (actList g L) = L := by
  rw [← actList_mul, inv_mul_cancel, actList_one]

private lemma actList_inv_right (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g (actList g⁻¹ L) = L := by
  rw [← actList_mul, mul_inv_cancel, actList_one]

private lemma actList_injective (g : Equiv.Perm E) : Function.Injective (actList g) :=
  Function.LeftInverse.injective (actList_inv_left g)

private lemma actList_length (g : Equiv.Perm E) (L : List (Finset E)) :
    (actList g L).length = L.length :=
  List.length_map _

private lemma actList_eraseIdx (g : Equiv.Perm E) (L : List (Finset E)) (i : ℕ) :
    (actList g L).eraseIdx i = actList g (L.eraseIdx i) :=
  eraseIdx_map_eq (actFace g) L i

private lemma actList_pow_fixed {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n) L = L := by
  induction n with
  | zero => simp [actList_one]
  | succ n ih => rw [pow_succ', actList_mul, ih, hfix]

private lemma actList_pow_fixed_inv {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n)⁻¹ L = L := by
  have h := congrArg (actList (g ^ n)⁻¹) (actList_pow_fixed hfix n)
  rw [actList_inv_left] at h
  exact h.symm

/-- Induced linear operator on `List (Finset E) →₀ R`. -/
private noncomputable def actOp (R : Type*) [CommRing R] (g : Equiv.Perm E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.lmapDomain R R (actList g)

private lemma actOp_single {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (L : List (Finset E)) (r : R) :
    actOp R g (Finsupp.single L r) = Finsupp.single (actList g L) r :=
  Finsupp.mapDomain_single

private lemma actOp_apply {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) (M : List (Finset E)) :
    actOp R g c M = c (actList g⁻¹ M) := by
  have h := Finsupp.mapDomain_apply (actList_injective g) c (actList g⁻¹ M)
  simpa [actOp, actList_inv_right] using h

private lemma actOp_one {R : Type*} [CommRing R] :
    actOp R (1 : Equiv.Perm E) = LinearMap.id := by
  ext L; simp [actOp_single, actList_one]

private lemma actOp_mul {R : Type*} [CommRing R] (g h : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    actOp R (g * h) c = actOp R g (actOp R h c) := by
  ext M
  simp only [actOp_apply, mul_inv_rev, actList_mul]

private lemma bd_actOp {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    bd E R (actOp R g c) = actOp R g (bd E R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r =>
    rw [actOp_single, bd_single, bd_single, map_smul]
    congr 1
    unfold bdList
    rw [map_sum]
    refine Finset.sum_equiv (finCongr (actList_length g L)) (by simp) fun i _ => ?_
    rw [actOp_single, actList_eraseIdx]
    rfl

private lemma actOp_mem_chainSub {R : Type*} [CommRing R] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    actOp R g c ∈ ChainSub E R K d := by
  intro M hM
  rw [Finsupp.mem_support_iff, actOp_apply] at hM
  have hinv := hc (actList g⁻¹ M) (Finsupp.mem_support_iff.mpr hM)
  refine ⟨?_, by simpa [actList_length] using hinv.2⟩
  have := (hKg (actList g⁻¹ M)).mp hinv.1
  rwa [actList_inv_right] at this

private lemma orbit_injective_of_ne {p : ℕ} [Fact p.Prime] {g : Equiv.Perm E}
    (hgp : g ^ p = 1) {L : List (Finset E)} (hne : actList g L ≠ L) :
    ∀ j₁ < p, ∀ j₂ < p, actList (g ^ j₁) L = actList (g ^ j₂) L → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this j₂ hj₂ j₁ hj₁ heq.symm (by omega)).symm
  by_contra hne_j
  have hdiff_pos : 0 < j₂ - j₁ := by omega
  have hdiff_lt : j₂ - j₁ < p := by omega
  have hfix_d : actList (g ^ (j₂ - j₁)) L = L := by
    have hmul : g ^ j₁ * g ^ (j₂ - j₁) = g ^ j₂ := by
      rw [← pow_add]; congr 1; omega
    have h1 := congrArg (actList (g ^ j₁)⁻¹) heq
    rw [actList_inv_left, ← actList_mul] at h1
    have h2 : (g ^ j₁)⁻¹ * g ^ j₂ = g ^ (j₂ - j₁) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h2] at h1
    exact h1.symm
  -- Since `0 < j₂ - j₁ < p` and `p` is prime, `(j₂ - j₁)` is invertible mod `p`
  have hz_ne : ((j₂ - j₁ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt
  let m : ℕ := (((j₂ - j₁ : ℕ) : ZMod p)⁻¹).val
  have hmod : ((j₂ - j₁) * m) % p = 1 := by
    have hmul_z : (((j₂ - j₁) * m : ℕ) : ZMod p) = 1 := by
      push_cast
      simp only [m, ZMod.natCast_zmod_val]
      exact mul_inv_cancel₀ hz_ne
    have h1 := congrArg ZMod.val hmul_z
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hgpow : g ^ ((j₂ - j₁) * m) = g := by
    have hdiv := Nat.div_add_mod ((j₂ - j₁) * m) p
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul, pow_one]
  have hfix1 : actList g L = L := by
    rw [← hgpow, pow_mul]
    exact actList_pow_fixed hfix_d m
  exact hne hfix1

private lemma actList_pow_mod {p : ℕ} {g : Equiv.Perm E} (hgp : g ^ p = 1) (n : ℕ) :
    g ^ n = g ^ (n % p) := by
  have hdiv := Nat.div_add_mod n p
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul]

/-- `τ = 1 - g` on `ZMod p`-chains. -/
private noncomputable def tauOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  LinearMap.id - actOp (ZMod p) g

/-- `σ = 1 + g + ... + g^{p-1}` on `ZMod p`-chains. -/
private noncomputable def sigmaOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  ∑ j ∈ Finset.range p, actOp (ZMod p) (g ^ j)

private lemma bd_tauOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (tauOp p g c) = tauOp p g (bd E (ZMod p) c) := by
  simp [tauOp, bd_actOp]

private lemma bd_sigmaOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (sigmaOp p g c) = sigmaOp p g (bd E (ZMod p) c) := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum, bd_actOp]

private lemma tauOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    tauOp p g c ∈ ChainSub E (ZMod p) K d :=
  Submodule.sub_mem _ hc (actOp_mem_chainSub hKg hc)

private lemma sigmaOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    sigmaOp p g c ∈ ChainSub E (ZMod p) K d := by
  simp only [sigmaOp, LinearMap.sum_apply]
  have hKgn : ∀ n L, L ∈ K ↔ actList (g ^ n) L ∈ K := by
    intro n
    induction n with
    | zero => intro L; simp [actList_one]
    | succ n ih =>
      intro L
      rw [pow_succ', actList_mul, ← hKg, ih]
  refine Submodule.sum_mem _ fun j _ => actOp_mem_chainSub (hKgn j) hc

private lemma actOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    actOp (ZMod p) g (sigmaOp p g c) = sigmaOp p g c := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum]
  have h1 : ∀ j, actOp (ZMod p) g (actOp (ZMod p) (g ^ j) c) = actOp (ZMod p) (g ^ (j + 1)) c :=
    fun j => by rw [← actOp_mul, pow_succ']
  simp_rw [h1]
  cases p with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, actOp_one, LinearMap.id_apply, hgp]

private lemma tauOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    tauOp p g (sigmaOp p g c) = 0 := by
  simp [tauOp, actOp_sigmaOp hp hgp]

private lemma sigmaOp_tauOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    sigmaOp p g (tauOp p g c) = 0 := by
  simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have hcomm : sigmaOp p g (actOp (ZMod p) g c) = actOp (ZMod p) g (sigmaOp p g c) := by
    simp only [sigmaOp, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← actOp_mul, ← actOp_mul, pow_mul_comm']
  rw [hcomm, actOp_sigmaOp hp hgp, sub_self]

private lemma tauOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    tauOp p g c L = 0 := by
  have hinv : actList g⁻¹ L = L := by
    have := congrArg (actList g⁻¹) hfix
    rw [actList_inv_left] at this
    exact this.symm
  simp [tauOp, actOp_apply, hinv]

private lemma sigmaOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    sigmaOp p g c L = 0 := by
  simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
    actList_pow_fixed_inv hfix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

private lemma fixed_eq_zero_of_eq_tau {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = tauOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, tauOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

private lemma fixed_eq_zero_of_eq_sigma {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = sigmaOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, sigmaOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

/-- Orbit of `L` under `⟨g⟩` of order dividing `p`. -/
private noncomputable def gOrb (p : ℕ) (g : Equiv.Perm E) (L : List (Finset E)) :
    Finset (List (Finset E)) :=
  (Finset.range p).image (fun j => actList (g ^ j) L)

private lemma mem_gOrb_self {p : ℕ} (hp : 0 < p) (g : Equiv.Perm E) (L : List (Finset E)) :
    L ∈ gOrb p g L :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp [actList_one]⟩

private lemma gOrb_eq_of_mem {p : ℕ} (hp : 0 < p) {g : Equiv.Perm E} (hgp : g ^ p = 1)
    {L M : List (Finset E)} (hM : M ∈ gOrb p g L) :
    gOrb p g M = gOrb p g L := by
  rcases Finset.mem_image.mp hM with ⟨j₀, hj₀, rfl⟩
  ext N
  simp only [gOrb, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + j₀) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add, ← actList_pow_mod hgp]
  · rintro ⟨j, hj, rfl⟩
    have hj₀lt : j₀ < p := Finset.mem_range.mp hj₀
    refine ⟨(j + (p - j₀)) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add]
    have hpow : g ^ ((j + (p - j₀)) % p + j₀) = g ^ j := by
      rw [actList_pow_mod hgp]
      have hmod : ((j + (p - j₀)) % p + j₀) % p = j % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j + (p - j₀) + j₀ = j + p := by omega
        rw [this, Nat.add_mod_right]
      rw [hmod, ← actList_pow_mod hgp]
    rw [hpow]

private lemma ker_tau_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (htau : tauOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + sigmaOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hcf_inv : ∀ L, cf (actList g L) = cf L := by
    have htf : tauOp p g f = 0 := by
      ext L
      by_cases hfix : actList g L = L
      · exact tauOp_apply_fixed f hfix
      · have h1 : f L = 0 := Finsupp.filter_apply_neg _ _ hfix
        have hfix' : actList g (actList g⁻¹ L) ≠ actList g⁻¹ L := by
          intro h; apply hfix
          have := congrArg (actList g) h
          rwa [actList_inv_right] at this
        have h2 : f (actList g⁻¹ L) = 0 := Finsupp.filter_apply_neg _ _ hfix'
        simp [tauOp, actOp_apply, h1, h2]
    have htcf : tauOp p g cf = 0 := by simp [cf, htau, htf]
    intro L
    have h0 := congrArg (fun x : List (Finset E) →₀ ZMod p => x (actList g L)) htcf
    simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply, actOp_apply,
      actList_inv_left, Finsupp.zero_apply, sub_eq_zero] at h0
    exact h0
  have hcf_pow : ∀ j L, cf (actList (g ^ j) L) = cf L := by
    intro j
    induction j with
    | zero => intro L; simp [actList_one]
    | succ j ih => intro L; rw [pow_succ', actList_mul, hcf_inv, ih]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let u : List (Finset E) →₀ ZMod p :=
    ∑ O ∈ orbs, Finsupp.single (rep O) (cf (rep O))
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn j L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  have hsig_u : sigmaOp p g u = cf := by
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply, sigmaOp, LinearMap.sum_apply,
      actOp_single, Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hrep_in_OM : rep OM ∈ OM := hrep_mem OM hOM_mem
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp hrep_in_OM
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      have hrep_free : actList g (rep OM) ≠ rep OM := by
        intro hfix
        have := actList_pow_fixed hfix j₀
        rw [hMj₀] at this
        rw [← this] at hfix
        exact hcf_free M hM hfix
      -- Only `O = OM` and `j = j₀` contribute
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp only [hMj₀, ↓reduceIte]
          rw [← hMj₀, hcf_pow]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp hrep_free j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O hO => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · rw [← heq, hcf_pow] at hcfM
        exact hcfM
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [hsig_u]
  simp [cf]

private lemma ker_sigma_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (hsig : sigmaOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + tauOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hsf : sigmaOp p g f = 0 := by
    ext L
    by_cases hfix : actList g L = L
    · exact sigmaOp_apply_fixed f hfix
    · simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
        Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : actList g (actList (g ^ j)⁻¹ L) ≠ actList (g ^ j)⁻¹ L := by
        intro h; apply hfix
        have h1 := congrArg (actList (g ^ j)) h
        have hcg : g ^ j * g = g * g ^ j := by rw [← pow_succ, pow_succ']
        rw [← actList_mul, ← actList_mul, hcg, mul_assoc, mul_inv_cancel,
          mul_one, actList_inv_right] at h1
        exact h1
      exact Finsupp.filter_apply_neg _ _ hne'
  have hscf : sigmaOp p g cf = 0 := by simp [cf, hsig, hsf]
  have hsum_orb_zero : ∀ x : List (Finset E),
      (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) = 0 := by
    intro x
    have h0 := congrArg (fun y : List (Finset E) →₀ ZMod p => y x) hscf
    simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
      Finsupp.zero_apply] at h0
    have hbij : (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) =
        ∑ j ∈ Finset.range p, cf (actList (g ^ j)⁻¹ x) := by
      refine Finset.sum_bij (fun j _ => (p - j) % p) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        by_cases hz1 : j₁ = 0 <;> by_cases hz2 : j₂ = 0
        · omega
        · subst hz1; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
        · subst hz2; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          omega
        · have hlt1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          have hlt2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        refine ⟨(p - k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
        by_cases hkz : k = 0
        · subst hkz; simp
        · have h1 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : p - (p - k) = k := by omega
          rw [h2, Nat.mod_eq_of_lt hklt]
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        congr 2
        have hinv_eq : (g ^ ((p - j) % p))⁻¹ = g ^ j := by
          rw [inv_eq_iff_mul_eq_one, ← pow_add, actList_pow_mod hgp]
          have hmod : ((p - j) % p + j) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : p - j + j = p := by omega
            rw [this, Nat.mod_self]
          rw [hmod, pow_zero]
        rw [hinv_eq]
    rw [hbij, h0]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let uOrb : List (Finset E) → (List (Finset E) →₀ ZMod p) := fun x =>
    ∑ m ∈ Finset.range p,
      Finsupp.single (actList (g ^ m) x)
        (∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x))
  let u : List (Finset E) →₀ ZMod p := ∑ O ∈ orbs, uOrb (rep O)
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => Submodule.sum_mem _ fun m _ => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq, ← actList_mul, ← pow_add]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn (m + j) L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  -- Evaluate `tauOp p g (uOrb x)` for any free point `x`
  have htau_uOrb : ∀ x : List (Finset E), actList g x ≠ x →
      tauOp p g (uOrb x) = ∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x)) := by
    intro x hxfree
    let a : ℕ → ZMod p := fun m => ∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x)
    have hap : a (p - 1) = 0 := by
      simp only [a]
      have : p - 1 + 1 = p := by omega
      rw [this, hsum_orb_zero x]
    have h1 : tauOp p g (uOrb x) =
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (a m)) -
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ (m + 1)) x) (a m)) := by
      simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply]
      dsimp only [uOrb, a]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [actOp_single, ← actList_mul, pow_succ']
    rw [h1]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨q, hpm⟩
    have haq : a q = 0 := by simpa [hpm] using hap
    have hrange : Finset.range p = Finset.range (q + 1) := by rw [hpm]
    rw [hrange]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (a m)) q]
    rw [Finset.sum_range_succ (fun m => Finsupp.single (actList (g ^ (m + 1)) x) (a m)) q]
    rw [haq, Finsupp.single_zero, add_zero]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x))) q]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finsupp.single_sub]
      congr 1
      simp only [a, Finset.sum_range_succ, add_sub_cancel_left]
    · simp [a]
  have htau_u : tauOp p g u = cf := by
    have horb_free : ∀ O ∈ orbs, actList g (rep O) ≠ rep O := by
      intro O hO hfix
      rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
      rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
      change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
      have hfixL : actList g L = L := by
        have := congrArg (actList (g ^ j)⁻¹) hfix
        have hcg : (g ^ j)⁻¹ * g = g * (g ^ j)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc,
            mul_inv_cancel, mul_one]
        rw [← hrep_eq, ← actList_mul, ← actList_mul, hcg, mul_assoc,
          inv_mul_cancel, mul_one, actList_inv_left] at this
        exact this
      exact hcf_free L hLsupp hfixL
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply]
    have hstep : ∀ O ∈ orbs,
        tauOp p g (uOrb (rep O)) M =
        ∑ m ∈ Finset.range p, (Finsupp.single (actList (g ^ m) (rep O)) (cf (actList (g ^ m) (rep O)))) M := by
      intro O hO
      rw [htau_uOrb (rep O) (horb_free O hO), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl hstep]
    simp only [Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp (hrep_mem OM hOM_mem)
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp [hMj₀]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp (horb_free OM hOM_mem) j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · rw [heq, hcfM]
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [htau_u]
  simp [cf]

/-- **`𝔽_p`-Smith Theory**: if `g` has order dividing prime `p` and preserves a bounded
`ZMod p`-acyclic subcomplex `K`, then the fixed subcomplex `K^g` is `ZMod p`-acyclic. -/
private lemma acyclic_fixed_of_order_p {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | actList g L = L } := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Kg : Set (List (Finset E)) := { L ∈ K | actList g L = L }
  have hKg_sub : IsSubcomplex Kg := by
    intro L hL i hi
    refine ⟨hK L hL.1 i hi, ?_⟩
    rw [← actList_eraseIdx, hL.2]
  -- Downward induction on `k` for `d = N + 1 - k`
  let P : ℕ → Prop := fun d =>
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (tauOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (tauOp p g b) = tauOp p g c) ∧
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (sigmaOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (sigmaOp p g b) = sigmaOp p g c) ∧
    (∀ f ∈ ChainSub E (ZMod p) Kg d, bd E (ZMod p) f = 0 →
      ∃ b ∈ ChainSub E (ZMod p) Kg (d + 1), bd E (ZMod p) b = f)
  have hzero_above : ∀ d > N, ∀ c ∈ ChainSub E (ZMod p) K d, c = 0 := by
    intro d hd c hc
    ext L
    by_contra hne
    have hL : L ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have h1 := hbdd L (hc L hL).1
    have h2 := (hc L hL).2
    omega
  have hstep : ∀ d, P (d + 1) → P d := by
    intro d ⟨hPt, hPs, _⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Prove `P_τ d`
      intro c hc hbd
      rcases hAc d (tauOp p g c) (tauOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_sx : bd E (ZMod p) (sigmaOp p g x) = 0 := by
        rw [bd_sigmaOp, hbdx, sigmaOp_tauOp hp hgp]
      rcases hPs x hx hbd_sx with ⟨y, hy, hbdsy⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = tauOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have hsx' : sigmaOp p g x' = 0 := by
        simp [x', ← bd_sigmaOp, hbdsy]
      rcases ker_sigma_decomp hgp hKg hx'_mem hsx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = tauOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_tauOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_tau hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_tauOp, hrel.symm]⟩
    · -- Prove `P_σ d`
      intro c hc hbd
      rcases hAc d (sigmaOp p g c) (sigmaOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, tauOp_sigmaOp hp hgp]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = sigmaOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by
        simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = sigmaOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_sigma hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_sigmaOp, hrel.symm]⟩
    · -- Prove `P_fix d`
      intro f hf hbd
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rcases hAc d f hfK hbd with ⟨x, hx, hbdx⟩
      have htf : tauOp p g f = 0 := by
        ext L
        by_cases hfix : actList g L = L
        · exact tauOp_apply_fixed f hfix
        · have h1 : f L = 0 := Finsupp.notMem_support_iff.mp fun hL => hfix (hf L hL).1.2
          have h2 : f (actList g⁻¹ L) = 0 := Finsupp.notMem_support_iff.mp fun hL => by
            apply hfix
            have := congrArg (actList g) (hf (actList g⁻¹ L) hL).1.2
            rwa [actList_inv_right] at this
          simp [tauOp, actOp_apply, h1, h2]
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, htf]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = f := by simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨b, hb, u, hu, hx'_eq⟩
      have hrel : f - bd E (ZMod p) b = sigmaOp p g (bd E (ZMod p) u) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        exact sub_eq_of_eq_add' this
      have hdiff_mem : f - bd E (ZMod p) b ∈ ChainSub E (ZMod p) Kg d :=
        Submodule.sub_mem _ hf (bd_mem_chainSub hKg_sub hb)
      have hdiff0 : f - bd E (ZMod p) b = 0 := fixed_eq_zero_of_eq_sigma hdiff_mem hrel
      exact ⟨b, hb, (sub_eq_zero.mp hdiff0).symm⟩
  have hP_above : ∀ d > N, P d := by
    intro d hd
    refine ⟨?_, ?_, ?_⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro f hf _
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rw [hzero_above d hd f hfK]; exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hP_all : ∀ k, k ≤ N + 1 → P (N + 1 - k) := by
    intro k
    induction k with
    | zero => intro _; exact hP_above (N + 1) (by omega)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have heq : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
      rw [heq] at hprev
      exact hstep _ hprev
  intro d f hf hbd
  by_cases hd : d ≤ N + 1
  · have hPd := hP_all (N + 1 - d) (by omega)
    have heq : N + 1 - (N + 1 - d) = d := by omega
    rw [heq] at hPd
    exact hPd.2.2 f hf hbd
  · exact (hP_above d (by omega)).2.2 f hf hbd

/-- Iterate `𝔽_p`-Smith Theory over a list of commuting order-`p` permutations. -/
private lemma acyclic_fixed_list {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (gs : List (Equiv.Perm E))
    (hgp : ∀ g ∈ gs, g ^ p = 1)
    (hcomm : ∀ g ∈ gs, ∀ h ∈ gs, g * h = h * g)
    (hKg : ∀ g ∈ gs, ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | ∀ g ∈ gs, actList g L = L } := by
  induction gs generalizing K with
  | nil =>
    have : { L ∈ K | ∀ g ∈ ([] : List (Equiv.Perm E)), actList g L = L } = K := by ext L; simp
    rw [this]; exact hAc
  | cons g gs' ih =>
    let K₁ := { L ∈ K | actList g L = L }
    have hK₁_sub : IsSubcomplex K₁ := by
      intro L hL i hi
      exact ⟨hK L hL.1 i hi, by rw [← actList_eraseIdx, hL.2]⟩
    have hK₁_bdd : ∀ L ∈ K₁, L.length ≤ N := fun L hL => hbdd L hL.1
    have hK₁_ac : Acyclic (ZMod p) K₁ :=
      acyclic_fixed_of_order_p hK hbdd (hgp g (by simp)) (hKg g (by simp)) hAc
    have hK₁_inv : ∀ h ∈ gs', ∀ L, L ∈ K₁ ↔ actList h L ∈ K₁ := by
      intro h hh L
      have hcgh : g * h = h * g := hcomm g (by simp) h (by simp [hh])
      have hK_h := hKg h (by simp [hh]) L
      simp only [K₁]
      constructor
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mp hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul, hfix]
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mpr hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul] at hfix
        exact actList_injective h hfix
    have hres := ih hK₁_sub hK₁_bdd
      (fun h hh => hgp h (by simp [hh]))
      (fun h₁ hh₁ h₂ hh₂ => hcomm h₁ (by simp [hh₁]) h₂ (by simp [hh₂]))
      hK₁_inv hK₁_ac
    have heq : { L ∈ K₁ | ∀ h ∈ gs', actList h L = L } =
        { L ∈ K | ∀ h ∈ g :: gs', actList h L = L } := by
      ext L
      simp only [K₁, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h hh => by rcases hh with rfl | hh'; exacts [h2, h3 h hh']⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 g (Or.inl rfl)⟩, fun h hh => h2 h (Or.inr hh)⟩
    rwa [heq] at hres

end SmithTheory

/-! ### Part 5: Universal-coefficients rank lifting (`ZMod p`-acyclic ⇒ `ℚ`-acyclic) -/

section RankLifting

/-- **Integer-matrix rank inequality**: for any prime `p` and integer matrix `M`,
`rank_{ZMod p}(M mod p) ≤ rank_ℚ(M)`. -/
private lemma finrank_range_zmod_le_rat {α β : Type*} [Fintype α] [Fintype β]
    {p : ℕ} [Fact p.Prime] (M : Matrix α β ℤ) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.castRingHom (ZMod p))).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin) := by
  let Mp : Matrix α β (ZMod p) := M.map (Int.castRingHom (ZMod p))
  let Mq : Matrix α β ℚ := M.map (Int.castRingHom ℚ)
  let cols_p : β → (α → ZMod p) := fun j => Mp.col j
  let cols_q : β → (α → ℚ) := fun j => Mq.col j
  have hspan_p : LinearMap.range Mp.mulVecLin = Submodule.span (ZMod p) (Set.range cols_p) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply, mul_comm]
  have hspan_q : LinearMap.range Mq.mulVecLin = Submodule.span ℚ (Set.range cols_q) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply, mul_comm]
  -- Extract a basis of `range Mp.mulVecLin` from a subset `s ⊆ Set.range cols_p`
  rcases exists_linearIndependent (ZMod p) (Set.range cols_p) with ⟨s, hs_sub, hs_span, hs_li⟩
  -- Pick preimages `idx : s → β` with `cols_p (idx x) = x.1`
  have hpre : ∀ x : s, ∃ j : β, cols_p j = x.1 := fun x => hs_sub x.2
  choose idx hidx using hpre
  have hli_p : LinearIndependent (ZMod p) (fun x : s => cols_p (idx x)) := by
    have heq : (fun x : s => cols_p (idx x)) = (fun x : s => (x : α → ZMod p)) :=
      funext hidx
    rw [heq]; exact hs_li
  have hfin_s : Finite s := Set.finite_coe_iff.mpr (Set.toFinite s)
  let : Fintype s := Fintype.ofFinite s
  -- Prove the same columns are `ℚ`-linearly independent
  have hli_q : LinearIndependent ℚ (fun x : s => cols_q (idx x)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x₀, hqx₀⟩
    -- Clear denominators
    let D : ℤ := ∏ x : s, ((q x).den : ℤ)
    have hD_pos : 0 < D := Finset.prod_pos fun x _ => Int.natCast_pos.mpr (q x).pos
    let c : s → ℤ := fun x => (q x).num * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ))
    have hc_cast : ∀ x : s, (c x : ℚ) = (D : ℚ) * q x := by
      intro x
      have hD_split : D = ((q x).den : ℤ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ) := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase Finset.univ (fun y : s => ((q y).den : ℤ)) (Finset.mem_univ x)]
      rw [hD_split]
      push_cast [c]
      have hden_ne : ((q x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q x).den_nz
      have hmul : ((q x).den : ℚ) * q x = ((q x).num : ℚ) := by
        have hqx := Rat.num_div_den (q x)
        calc ((q x).den : ℚ) * q x
            = ((q x).den : ℚ) * (((q x).num : ℚ) / ((q x).den : ℚ)) := by rw [hqx]
          _ = ((q x).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc ((q x).num : ℚ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)
          = ((q x).den : ℚ) * q x * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ) := by rw [hmul]
        _ = ((q x).den : ℚ) * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)) * q x := by ring
    have hcx₀_ne : c x₀ ≠ 0 := by
      intro h0
      have h1 := hc_cast x₀
      rw [h0, Int.cast_zero] at h1
      have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD_pos)
      exact (mul_ne_zero hD_ne hqx₀) h1.symm
    have hsum_int : ∀ i : α, ∑ x : s, c x * M i (idx x) = 0 := by
      intro i
      have hqi := congrFun hq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_q,
        Matrix.col_apply, Mq, Matrix.map_apply, Int.coe_castRingHom] at hqi
      have hmulD : ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ) = 0 := by
        calc ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ)
            = (D : ℚ) * ∑ x : s, q x * (M i (idx x) : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by rw [hqi, mul_zero]
      have hcast : ((∑ x : s, c x * M i (idx x) : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [hc_cast] using hmulD
      exact Int.cast_eq_zero.mp hcast
    -- Divide out `g = gcd_x |c x|` to get primitive integer coefficients
    let g : ℕ := Finset.univ.gcd (fun x : s => (c x).natAbs)
    have hg_pos : 0 < g := by
      rw [Nat.pos_iff_ne_zero]
      intro hg0
      have hdvd : (c x₀).natAbs = 0 :=
        Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ x₀))
      exact hcx₀_ne (Int.natAbs_eq_zero.mp hdvd)
    let c' : s → ℤ := fun x => c x / (g : ℤ)
    have hc_eq_g : ∀ x : s, c x = (g : ℤ) * c' x := by
      intro x
      have hdvd_nat : g ∣ (c x).natAbs := Finset.gcd_dvd (Finset.mem_univ x)
      have hdvd : (g : ℤ) ∣ c x := Int.natCast_dvd.mpr hdvd_nat
      exact (Int.mul_ediv_cancel' hdvd).symm
    have hsum_prim : ∀ i : α, ∑ x : s, c' x * M i (idx x) = 0 := by
      intro i
      have h1 := hsum_int i
      have h2 : (g : ℤ) * ∑ x : s, c' x * M i (idx x) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ x : s, (g : ℤ) * (c' x * M i (idx x))
            = ∑ x : s, c x * M i (idx x) := by
              refine Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← hc_eq_g]
          _ = 0 := h1
      exact (mul_eq_zero.mp h2).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hg_pos))
    -- Not all `c' x` are divisible by `p`
    have hex_not_dvd : ∃ x : s, ¬ ((p : ℤ) ∣ c' x) := by
      by_contra hall
      push Not at hall
      have hp_dvd_all : ∀ x ∈ (Finset.univ : Finset s), g * p ∣ (c x).natAbs := by
        intro x _
        have h1 : (p : ℤ) ∣ c' x := hall x
        have h2 : ((g * p : ℕ) : ℤ) ∣ c x := by
          rw [hc_eq_g x, Nat.cast_mul]
          exact mul_dvd_mul_left (g : ℤ) h1
        exact Int.natCast_dvd.mp h2
      have hgp_dvd : g * p ∣ g := Finset.dvd_gcd hp_dvd_all
      have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hgp_dvd
      have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
      nlinarith
    rcases hex_not_dvd with ⟨x₁, hx₁_ndvd⟩
    have hmod_zero : ∑ x : s, (c' x : ZMod p) • cols_p (idx x) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_p,
        Matrix.col_apply, Mp, Matrix.map_apply, Int.coe_castRingHom]
      have hcast := congrArg (Int.cast : ℤ → ZMod p) (hsum_prim i)
      simpa using hcast
    have hcoeff_zero := (Fintype.linearIndependent_iff.mp hli_p) (fun x => (c' x : ZMod p)) hmod_zero x₁
    exact hx₁_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (c' x₁) p).mp hcoeff_zero)
  -- Compare cardinalities / finranks
  have hrank_p : Module.finrank (ZMod p) (LinearMap.range Mp.mulVecLin) = Fintype.card s := by
    rw [hspan_p, ← hs_span]
    have h1 := Module.finrank_eq_card_basis (Module.Basis.span hs_li)
    have hr : Set.range (Subtype.val : s → α → ZMod p) = s := Subtype.range_coe
    rw [hr] at h1
    exact h1
  have hrank_q : Fintype.card s ≤ Module.finrank ℚ (LinearMap.range Mq.mulVecLin) := by
    have hle : Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x))) ≤
        LinearMap.range Mq.mulVecLin := by
      rw [hspan_q]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨idx x, rfl⟩
    have hcard_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x)))) =
        Fintype.card s :=
      Module.finrank_eq_card_basis (Module.Basis.span hli_q)
    rw [← hcard_eq]
    exact Submodule.finrank_mono hle
  exact hrank_p.le.trans hrank_q

/-- Integer boundary matrix between finite degree-`d` and degree-`(d + 1)` simplex sets. -/
private noncomputable def bdMat {E : Type*} (S₀ S₁ : Finset (List (Finset E))) :
    Matrix S₀ S₁ ℤ :=
  fun L₀ L₁ => (bdList (R := ℤ) L₁.1) L₀.1

/-- Boundary linear map `(S₁ → R) →ₗ[R] (S₀ → R)` induced by `bdMat`. -/
private noncomputable def bdLin {E : Type*} (R : Type*) [CommRing R]
    (S₀ S₁ : Finset (List (Finset E))) :
    (S₁ → R) →ₗ[R] (S₀ → R) :=
  ((bdMat S₀ S₁).map (Int.castRingHom R)).mulVecLin

private lemma bdList_cast {E R : Type*} [CommRing R] (L M : List (Finset E)) :
    ((bdList (R := ℤ) L M : ℤ) : R) = bdList (R := R) L M := by
  simp only [bdList, Finsupp.finsetSum_apply, Finsupp.single_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Converting a vector `v : S → R` into a `ChainSub` element. -/
private noncomputable def vecToChain {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) : List (Finset E) →₀ R :=
  ∑ L : S, Finsupp.single L.1 (v L)

private lemma vecToChain_apply {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) (L : List (Finset E)) :
    vecToChain S v L = if h : L ∈ S then v ⟨L, h⟩ else 0 := by
  simp only [vecToChain, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨L, h⟩ : S)]
    · simp
    · intro M _ hne
      rw [if_neg]; intro hEq; exact hne (Subtype.ext hEq)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun M _ => ?_
    rw [if_neg]; intro hEq; exact h (hEq ▸ M.2)

private lemma vecToChain_mem_chainSub {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d) (v : S → R) :
    vecToChain S v ∈ ChainSub E R K d := by
  intro L hL
  rw [Finsupp.mem_support_iff, vecToChain_apply] at hL
  by_cases h : L ∈ S
  · exact (hS L).mp h
  · simp [h] at hL

private lemma vecToChain_bd {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {S₀ S₁ : Finset (List (Finset E))}
    (hS₀ : ∀ L, L ∈ S₀ ↔ L ∈ K ∧ L.length = d)
    (hS₁ : ∀ L, L ∈ S₁ ↔ L ∈ K ∧ L.length = d + 1)
    (v : S₁ → R) :
    bd E R (vecToChain S₁ v) = vecToChain S₀ (bdLin R S₀ S₁ v) := by
  have hmem : bd E R (vecToChain S₁ v) ∈ ChainSub E R K d :=
    bd_mem_chainSub hK (vecToChain_mem_chainSub hS₁ v)
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · simp only [vecToChain, map_sum, bd_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, bdLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, bdMat]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [bdList_cast, mul_comm]
  · exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS₀ L).mpr (hmem L hsupp))

private lemma chain_eq_vecToChain {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d)
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    vecToChain S (fun L : S => c L.1) = c := by
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · rfl
  · symm; exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS L).mpr (hc L hsupp))

private lemma vecToChain_injective {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) : Function.Injective (vecToChain (R := R) S) := by
  intro v₁ v₂ h
  ext L
  have := congrArg (fun c : List (Finset E) →₀ R => c L.1) h
  simpa [vecToChain_apply, L.2] using this

private lemma bdLin_comp_eq_zero {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d) (d : ℕ) :
    (bdLin R (Sd d) (Sd (d + 1))).comp (bdLin R (Sd (d + 1)) (Sd (d + 2))) = 0 := by
  apply LinearMap.ext
  intro v
  ext L
  have h1 : vecToChain (Sd d) (bdLin R (Sd d) (Sd (d + 1)) (bdLin R (Sd (d + 1)) (Sd (d + 2)) v)) = 0 := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)),
        ← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), bd_comp_bd]
  have h0 : vecToChain (Sd d) (0 : Sd d → R) = 0 := by simp [vecToChain]
  have h2 := vecToChain_injective (Sd d) (h1.trans h0.symm)
  simpa using congrFun h2 L

/-- **Exactness over `ℚ` from `ZMod p`-acyclicity** for a finite bounded subcomplex `K`. -/
private lemma exact_rat_of_acyclic_zmod {E : Type*} {p : ℕ} [Fact p.Prime]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hAc : Acyclic (ZMod p) K) :
    LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ ∧
    ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  -- First translate `hAc` to exactness of `bdLin (ZMod p)`
  have hsurj_p : LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_mem := vecToChain_mem_chainSub (hSd 0) v
    rcases hAc 0 (vecToChain (Sd 0) v) hv_mem (bd_eq_zero_of_deg_zero hv_mem) with ⟨b, hb, hbdb⟩
    refine ⟨fun L : Sd 1 => b L.1, ?_⟩
    apply vecToChain_injective (Sd 0)
    rw [← vecToChain_bd hK (hSd 0) (hSd 1), chain_eq_vecToChain (hSd 1) hb, hbdb]
  have hexact_p : ∀ d : ℕ,
      LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin (ZMod p) (Sd d) (Sd (d + 1))) := by
    intro d
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp := bdLin_comp_eq_zero (R := ZMod p) hK Sd hSd d
      exact congrFun (congrArg DFunLike.coe hcomp) w
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv_mem := vecToChain_mem_chainSub (hSd (d + 1)) v
      have hbdv : bd E (ZMod p) (vecToChain (Sd (d + 1)) v) = 0 := by
        rw [vecToChain_bd hK (hSd d) (hSd (d + 1)), hv]
        simp [vecToChain]
      rcases hAc (d + 1) (vecToChain (Sd (d + 1)) v) hv_mem hbdv with ⟨b, hb, hbdb⟩
      refine ⟨fun L : Sd (d + 2) => b L.1, ?_⟩
      apply vecToChain_injective (Sd (d + 1))
      rw [← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), chain_eq_vecToChain (hSd (d + 2)) hb, hbdb]
  -- Lift `d = 0` surjectivity to `ℚ`
  have hsurj_q : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ := by
    have hrk_p : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1))) =
        Fintype.card (Sd 0) := by
      rw [hsurj_p, finrank_top, Module.finrank_pi]
    have hle1 : Fintype.card (Sd 0) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) := by
      rw [← hrk_p]
      exact finrank_range_zmod_le_rat (bdMat (Sd 0) (Sd 1))
    have hle2 : Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) ≤
        Module.finrank ℚ (Sd 0 → ℚ) := Submodule.finrank_le _
    rw [Module.finrank_pi] at hle2
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
  -- Lift `d + 1` exactness to `ℚ`
  have hexact_q : ∀ d : ℕ,
      LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
    intro d
    have hsub : LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) ≤
        LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrFun (congrArg DFunLike.coe (bdLin_comp_eq_zero (R := ℚ) hK Sd hSd d)) w
    have hrn_p := LinearMap.finrank_range_add_finrank_ker (bdLin (ZMod p) (Sd d) (Sd (d + 1)))
    rw [← hexact_p d, Module.finrank_pi] at hrn_p
    have hrn_q := LinearMap.finrank_range_add_finrank_ker (bdLin ℚ (Sd d) (Sd (d + 1)))
    rw [Module.finrank_pi] at hrn_q
    have hle_d : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd d) (Sd (d + 1)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd d) (Sd (d + 1)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd d) (Sd (d + 1)))
    have hle_d1 : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd (d + 1)) (Sd (d + 2)))
    have hmono := Submodule.finrank_mono hsub
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  exact ⟨hsurj_q, hexact_q⟩

end RankLifting

/-! ### Part 6: Trace additivity and the Hopf Trace Formula over `ℚ` -/

section HopfTrace

/-- Trace on a direct product `A × B` equals the sum of the diagonal block traces. -/
private lemma trace_prod_eq {k A B : Type*} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (Φ : A × B →ₗ[k] A × B) :
    LinearMap.trace k (A × B) Φ =
      LinearMap.trace k A ((LinearMap.fst k A B).comp (Φ.comp (LinearMap.inl k A B))) +
      LinearMap.trace k B ((LinearMap.snd k A B).comp (Φ.comp (LinearMap.inr k A B))) := by
  let bA := Module.finBasis k A
  let bB := Module.finBasis k B
  let bAB := bA.prod bB
  rw [LinearMap.trace_eq_matrix_trace k bAB,
      LinearMap.trace_eq_matrix_trace k bA,
      LinearMap.trace_eq_matrix_trace k bB]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]

/-- **Trace additivity on a short exact sequence**: if `f ∘ φ = ψ ∘ f`, then
`Tr(φ) = Tr(φ|_{ker f}) + Tr(ψ|_{range f})`. -/
private lemma trace_eq_trace_ker_add_trace_range {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (φ : V →ₗ[k] V) (ψ : W →ₗ[k] W)
    (hcomm : f.comp φ = ψ.comp f) :
    LinearMap.trace k V φ =
      LinearMap.trace k (LinearMap.ker f)
        (φ.restrict (p := LinearMap.ker f) fun x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simp only [LinearMap.comp_apply] at h
          rw [h, hx, map_zero]) +
      LinearMap.trace k (LinearMap.range f)
        (ψ.restrict (p := LinearMap.range f) fun y hy => by
          rcases hy with ⟨x, rfl⟩
          refine ⟨φ x, ?_⟩
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simpa using h) := by
  let K := LinearMap.ker f
  let I := LinearMap.range f
  have hφK : ∀ x ∈ K, φ x ∈ K := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  have hψI : ∀ y ∈ I, ψ y ∈ I := fun y hy => by
    rcases hy with ⟨x, rfl⟩
    exact ⟨φ x, congrArg (fun g : V →ₗ[k] W => g x) hcomm⟩
  rcases Submodule.exists_isCompl K with ⟨U, hKU⟩
  -- Equivalence `eU : U ≃ₗ[k] I` via `f`
  let fU : U →ₗ[k] I := f.restrict (p := U) (q := I) fun u _ => ⟨u, rfl⟩
  have hfU_inj : Function.Injective fU := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hfu : f u.1 = 0 := congrArg Subtype.val hu
    have huK : u.1 ∈ K := hfu
    have hu0 : u.1 ∈ K ⊓ U := ⟨huK, u.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  have hfU_surj : Function.Surjective fU := by
    intro y
    rcases y.2 with ⟨v, hv⟩
    have hv_top : v ∈ K ⊔ U := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, u, hu, rfl⟩
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    have hfa : f a = 0 := ha
    change f u = y.1
    rw [← hv, map_add, hfa, zero_add]
  let eU : U ≃ₗ[k] I := LinearEquiv.ofBijective fU ⟨hfU_inj, hfU_surj⟩
  -- Equivalence `eKU : (K × U) ≃ₗ[k] V` and `eTot : V ≃ₗ[k] (K × I)`
  let eKU : (K × U) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl K U hKU
  have heKU : ∀ x : K × U, eKU x = x.1.1 + x.2.1 := fun _ => rfl
  let eTot : V ≃ₗ[k] (K × I) := eKU.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl k K) eU)
  let Φ : K × I →ₗ[k] K × I := eTot.conj φ
  have hconj : LinearMap.trace k V φ = LinearMap.trace k (K × I) Φ :=
    (LinearMap.trace_conj' φ eTot).symm
  rw [hconj, trace_prod_eq Φ]
  congr 1
  · congr 1
    ext ⟨a, ha⟩
    have he1 : eTot.symm (⟨a, ha⟩, 0) = a := by
      simp [eTot, heKU]
    have he2 : eTot (φ a) = (⟨φ a, hφK a ha⟩, 0) := by
      apply eTot.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      simp [eTot, heKU]
    change (eTot (φ (eTot.symm (⟨a, ha⟩, 0)))).1.1 = φ a
    rw [he1, he2]
  · congr 1
    ext ⟨y, hy⟩
    let u : U := eU.symm ⟨y, hy⟩
    have hfu : f u.1 = y := congrArg Subtype.val (eU.apply_symm_apply ⟨y, hy⟩)
    have he1 : eTot.symm (0, ⟨y, hy⟩) = u.1 := by
      simp [eTot, u, heKU]
    have he2_snd : (eTot (φ u.1)).2.1 = f (φ u.1) := by
      -- For any `v`, `eTot v = (kPart, eU uPart)` with `v = kPart + uPart`, so `f v = f uPart`
      set p := eTot (φ u.1)
      have hv : φ u.1 = eTot.symm p := (eTot.symm_apply_apply (φ u.1)).symm
      have hv_eq : φ u.1 = p.1.1 + (eU.symm p.2).1 := by
        simpa [eTot, heKU] using hv
      rw [hv_eq, map_add]
      have hfk : f p.1.1 = 0 := p.1.2
      rw [hfk, zero_add]
      exact (congrArg Subtype.val (eU.apply_symm_apply p.2)).symm
    change (eTot (φ (eTot.symm (0, ⟨y, hy⟩)))).2.1 = ψ y
    rw [he1, he2_snd]
    have h := congrArg (fun g : V →ₗ[k] W => g u.1) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hfu]

/-- Permutation operator on `S → ℚ` induced by `g : Equiv.Perm E` preserving `S`. -/
private noncomputable def permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun v L := v ⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma trace_permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    LinearMap.trace ℚ (S → ℚ) (permLin g S hS) =
      ((S.filter (fun L => actList g L = L)).card : ℚ) := by
  let b := Pi.basisFun ℚ S
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  simp only [b, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, permLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_coe_sort S (fun L => if actList g L = L then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hiff : (⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩ : S) = L ↔
      actList g L.1 = L.1 := by
    constructor
    · intro h
      have h1 := congrArg (actList g) (congrArg Subtype.val h)
      rw [actList_inv_right] at h1
      exact h1.symm
    · intro h
      apply Subtype.ext
      have h1 := congrArg (actList g⁻¹) h
      rw [actList_inv_left] at h1
      exact h1.symm
  by_cases hfix : actList g L.1 = L.1
  · simp [hiff.mpr hfix, hfix]
  · simp [show ¬ ((⟨actList g⁻¹ L.1, _⟩ : S) = L) from mt hiff.mp hfix, hfix]

private lemma bdLin_permLin_comm {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (g : Equiv.Perm E)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d) (d : ℕ) :
    (bdLin ℚ (Sd d) (Sd (d + 1))).comp (permLin g (Sd (d + 1)) (hSd_g (d + 1))) =
      (permLin g (Sd d) (hSd_g d)).comp (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  apply LinearMap.ext
  intro v
  ext L
  have hvec : ∀ (k : ℕ) (w : Sd k → ℚ),
      vecToChain (Sd k) (permLin g (Sd k) (hSd_g k) w) =
      actOp ℚ g (vecToChain (Sd k) w) := by
    intro k w
    ext M
    rw [vecToChain_apply, actOp_apply, vecToChain_apply]
    by_cases hM : M ∈ Sd k
    · have hM' : actList g⁻¹ M ∈ Sd k := (hSd_g k _).mpr (by rw [actList_inv_right]; exact hM)
      simp [hM, hM', permLin]
    · have hM' : actList g⁻¹ M ∉ Sd k := fun h =>
        hM (by have := (hSd_g k _).mp h; rwa [actList_inv_right] at this)
      simp [hM, hM']
  have h1 : vecToChain (Sd d)
      (bdLin ℚ (Sd d) (Sd (d + 1)) (permLin g (Sd (d + 1)) (hSd_g (d + 1)) v)) =
      vecToChain (Sd d) (permLin g (Sd d) (hSd_g d) (bdLin ℚ (Sd d) (Sd (d + 1)) v)) := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)), hvec (d + 1), bd_actOp,
        vecToChain_bd hK (hSd d) (hSd (d + 1)), ← hvec d]
  exact congrFun (vecToChain_injective (Sd d) h1) L

/-- **Hopf Trace Contradiction**: a finite bounded `ℚ`-exact subcomplex `K` with `[] ∈ K`
cannot admit an automorphism `g` with no fixed chains of length `d ≥ 1`. -/
private lemma hopf_trace_contradiction {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (hnil : [] ∈ K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hfree : ∀ L ∈ K, L ≠ [] → actList g L ≠ L)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    False := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  -- Compute `trace (T 0) = 1` and `trace (T (d + 1)) = 0`
  have htr0 : LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) = 1 := by
    rw [trace_permLin]
    have hfilt : (Sd 0).filter (fun L => actList g L = L) = {[]} := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlen⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
      · rintro rfl; exact ⟨⟨hnil, rfl⟩, rfl⟩
    rw [hfilt]; simp
  have htr_succ : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 1) → ℚ) (T (d + 1)) = 0 := by
    intro d
    rw [trace_permLin]
    have hfilt : (Sd (d + 1)).filter (fun L => actList g L = L) = ∅ := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hLK, hlen⟩ hfix
      have hne : L ≠ [] := by intro h; subst h; simp at hlen
      exact hfree L hLK hne hfix
    rw [hfilt]; simp
  -- Define `trKer d = trace (T (d + 1)|_{ker (bd_q d)})` for `d : ℕ`
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  -- Relate `trace (T (d + 1))` to `trKer`
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
    -- `range (bd_q 0) = ⊤`, so trace of `T 0` restricted to `range (bd_q 0)` equals `trace (T 0)`
    let e : (LinearMap.range (bd_q 0)) ≃ₗ[ℚ] (Sd 0 → ℚ) :=
      (LinearEquiv.ofEq _ _ hsurj).trans Submodule.topEquiv
    have hconj := LinearMap.trace_conj'
      ((T 0).restrict (p := LinearMap.range (bd_q 0)) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T 1 x, congrArg (fun f => f x) (hcomm 0)⟩) e
    rw [← hconj]
    congr 1
  have htr_step : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 2) → ℚ) (T (d + 2)) =
      trKer (d + 1) + trKer d := by
    intro d
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1)) (hcomm (d + 1))
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q (d + 1))) ≃ₗ[ℚ] (LinearMap.ker (bd_q d)) :=
      LinearEquiv.ofEq _ _ (hexact d)
    have hconj := LinearMap.trace_conj'
      ((T (d + 1)).restrict (p := LinearMap.range (bd_q (d + 1))) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T (d + 2) x, congrArg (fun f => f x) (hcomm (d + 1))⟩) e
    rw [← hconj]
    congr 1
  -- By induction, `trKer d = (-1 : ℚ) ^ (d + 1)` for all `d`
  have htrKer_eq : ∀ d : ℕ, trKer d = (-1 : ℚ) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      have h1 := htr_step0
      rw [htr_succ 0, htr0] at h1
      simp only [zero_add, pow_one]
      linarith
    | succ d ih =>
      have h1 := htr_step d
      rw [htr_succ (d + 1), ih] at h1
      rw [pow_succ]
      linarith
  -- For `d = N`, `Sd (N + 1) = ∅`, so `trKer N = 0`, contradicting `trKer N = (-1)^(N + 1)`
  have hSd_empty : Sd (N + 1) = ∅ := by
    ext L
    simp only [hSd, Finset.notMem_empty, iff_false, not_and]
    intro hLK hlen
    have := hbdd L hLK
    omega
  have hsubsing : Subsingleton (LinearMap.ker (bd_q N)) := by
    constructor
    intro a b
    apply Subtype.ext
    ext L
    exact ((Finset.eq_empty_iff_forall_notMem.mp hSd_empty L.1) L.2).elim
  have htrN_zero : trKer N = 0 := by
    dsimp only [trKer]
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 := Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hcontra := htrKer_eq N
  rw [htrN_zero] at hcontra
  have hne : ((-1 : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hne hcontra.symm

end HopfTrace

/-! ### Part 7: Kahn-Saks-Sturtevant Prime-Power Theorem (1984) and Reduction -/

section KahnSaksSturtevant

/-- Unordered pairs of distinct vertices of `V`. -/
private abbrev Edge (V : Type*) := { s : Sym2 V // ¬ s.IsDiag }

private lemma card_edge_eq_choose_two (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (Edge V) = (Fintype.card V).choose 2 := by
  have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
  rw [← htop]
  have heq : (⊤ : SimpleGraph V).edgeFinset = Finset.univ.filter (fun s : Sym2 V => ¬ s.IsDiag) := by
    ext s
    simp
  rw [heq, Fintype.card_subtype]

/-- Build a simple graph on `V` from a finset of non-diagonal pairs `A : Finset (Edge V)`. -/
private def graphOf {V : Type*} (A : Finset (Edge V)) : SimpleGraph V where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, (⟨s(u, v), h⟩ : Edge V) ∈ A
  symm := ⟨fun u v ⟨h, hmem⟩ => by
    have h' : ¬ s(v, u).IsDiag := by rwa [Sym2.eq_swap]
    refine ⟨h', ?_⟩
    have heq : (⟨s(v, u), h'⟩ : Edge V) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]⟩
  loopless := by
    refine ⟨fun u ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.mpr rfl)⟩

private lemma mem_edgeSet_graphOf {V : Type*} (A : Finset (Edge V)) (e : Edge V) :
    e.1 ∈ (graphOf A).edgeSet ↔ e ∈ A := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    change (graphOf A).Adj u v ↔ ⟨s(u, v), hs⟩ ∈ A
    exact ⟨fun ⟨_, hmem⟩ => hmem, fun hmem => ⟨hs, hmem⟩⟩

private lemma graphOf_mono {V : Type*} {A B : Finset (Edge V)} (h : A ⊆ B) :
    graphOf A ≤ graphOf B :=
  fun _ _ ⟨hd, hmem⟩ => ⟨hd, h hmem⟩

private lemma graphOf_empty {V : Type*} : graphOf (∅ : Finset (Edge V)) = ⊥ := by
  ext u v; simp [graphOf]

private lemma graphOf_univ {V : Type*} [Fintype V] [DecidableEq V] :
    graphOf (Finset.univ : Finset (Edge V)) = ⊤ := by
  ext u v
  simp only [graphOf, SimpleGraph.top_adj]
  exact ⟨fun ⟨h, _⟩ => Sym2.mk_isDiag_iff.not.mp h,
    fun h => ⟨Sym2.mk_isDiag_iff.not.mpr h, Finset.mem_univ _⟩⟩

/-- Permutation of `Edge V` induced by a vertex permutation `σ : Equiv.Perm V`. -/
private def edgePerm {V : Type*} (σ : Equiv.Perm V) : Equiv.Perm (Edge V) where
  toFun e := ⟨e.1.map σ, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
      exact fun h => hs (σ.injective h)⟩
  invFun e := ⟨e.1.map σ.symm, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
      exact fun h => hs (σ.symm.injective h)⟩
  left_inv e := by ext; simp [Sym2.map_map]
  right_inv e := by ext; simp [Sym2.map_map]

private lemma edgePerm_one {V : Type*} : edgePerm (1 : Equiv.Perm V) = 1 := by
  ext ⟨s, hs⟩; simp [edgePerm]

private lemma edgePerm_mul {V : Type*} (σ τ : Equiv.Perm V) :
    edgePerm (σ * τ) = edgePerm σ * edgePerm τ := by
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => simp [edgePerm]

private lemma edgePerm_pow {V : Type*} (σ : Equiv.Perm V) (n : ℕ) :
    edgePerm (σ ^ n) = (edgePerm σ) ^ n := by
  induction n with
  | zero => simp [edgePerm_one]
  | succ n ih => rw [pow_succ, pow_succ, edgePerm_mul, ih]

private lemma graphOf_actFace_iso {V : Type*} (σ : Equiv.Perm V) (A : Finset (Edge V)) :
    Nonempty (graphOf A ≃g graphOf (actFace (edgePerm σ) A)) := by
  refine ⟨⟨σ, ?_⟩⟩
  intro u v
  simp only [graphOf, actFace, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hd, e, heA, hEq⟩
    have hd' : ¬ s(u, v).IsDiag := by
      rw [Sym2.mk_isDiag_iff] at hd ⊢
      exact fun h => hd (congrArg σ h)
    refine ⟨hd', ?_⟩
    have he_eq : e = ⟨s(u, v), hd'⟩ := by
      apply (edgePerm σ).injective
      apply Subtype.ext
      have := congrArg Subtype.val hEq
      simpa [edgePerm] using this
    rwa [← he_eq]
  · rintro ⟨hd', hmem⟩
    have hd : ¬ s(σ u, σ v).IsDiag := by
      rw [Sym2.mk_isDiag_iff] at hd' ⊢
      exact fun h => hd' (σ.injective h)
    refine ⟨hd, ⟨s(u, v), hd'⟩, hmem, ?_⟩
    ext; simp [edgePerm]

/-- Translate a `DTree n` into a `BTree (Edge V)` via `e : Fin n ≃ V`, skipping diagonal queries
and flipping leaves so `eval` computes `¬ P`. -/
private def translateDTree {n : ℕ} {V : Type*} (e : Fin n ≃ V) : DTree n → BTree (Edge V)
  | .leaf b => .leaf (!b)
  | .node s l r =>
    if h : s.IsDiag then translateDTree e l
    else
      let s' : Edge V := ⟨s.map e, by
        induction s using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at h ⊢
          exact fun heq => h (e.injective heq)⟩
      .node s' (translateDTree e l) (translateDTree e r)

private lemma depth_translateDTree_le {n : ℕ} {V : Type*} (e : Fin n ≃ V) (t : DTree n) :
    (translateDTree e t).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [translateDTree, BTree.depth, DTree.depth]
  | node s l r ihl ihr =>
    simp only [translateDTree]
    split_ifs
    · simp only [DTree.depth]; omega
    · simp only [BTree.depth, DTree.depth]; omega

private lemma eval_translateDTree {n : ℕ} {V : Type*} (e : Fin n ≃ V) (t : DTree n)
    (A : Finset (Edge V)) :
    (translateDTree e t).eval A = !(t.eval ((graphOf A).comap e)) := by
  induction t with
  | leaf b => rfl
  | node s l r ihl ihr =>
    by_cases hdiag : s.IsDiag
    · simp only [translateDTree, hdiag, ↓reduceDIte, DTree.eval]
      have hnot : s ∉ ((graphOf A).comap e).edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff] at hdiag
          subst hdiag
          exact ((graphOf A).comap e).loopless.irrefl u
      simp [hnot, ihl]
    · simp only [translateDTree, hdiag, ↓reduceDIte, BTree.eval, DTree.eval]
      have hmem_iff : (⟨s.map e, by
          induction s using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag ⊢
            exact fun heq => hdiag (e.injective heq)⟩ : Edge V) ∈ A ↔
          s ∈ ((graphOf A).comap e).edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          change (⟨s(e u, e v), _⟩ : Edge V) ∈ A ↔ (graphOf A).Adj (e u) (e v)
          exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
      by_cases hmem : s ∈ ((graphOf A).comap e).edgeSet
      · simp [hmem, hmem_iff.mpr hmem, ihr]
      · simp [hmem, mt hmem_iff.mp hmem, ihl]


end KahnSaksSturtevant

/-! ### Part 8: Generalized Hopf Trace, Orbit Congruences, and Fermat-Product Lower Bound -/

section HopfGeneralized

private lemma hopf_trace_sum_eq_zero {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    ∑ d ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ d * (((Sd d).filter (fun L => actList g L = L)).card : ℚ) = 0 := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q 0)) ≃ₗ[ℚ] (Sd 0 → ℚ) :=
      (LinearEquiv.ofEq _ _ hsurj).trans Submodule.topEquiv
    have hconj := LinearMap.trace_conj'
      ((T 0).restrict (p := LinearMap.range (bd_q 0)) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T 1 x, congrArg (fun f => f x) (hcomm 0)⟩) e
    rw [← hconj]
    congr 1
  have htr_step : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 2) → ℚ) (T (d + 2)) =
      trKer (d + 1) + trKer d := by
    intro d
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1)) (hcomm (d + 1))
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q (d + 1))) ≃ₗ[ℚ] (LinearMap.ker (bd_q d)) :=
      LinearEquiv.ofEq _ _ (hexact d)
    have hconj := LinearMap.trace_conj'
      ((T (d + 1)).restrict (p := LinearMap.range (bd_q (d + 1))) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T (d + 2) x, congrArg (fun f => f x) (hcomm (d + 1))⟩) e
    rw [← hconj]
    congr 1
  have htrKer_sum : ∀ d : ℕ, (-1 : ℚ) ^ (d + 1) * trKer d =
      ∑ j ∈ Finset.range (d + 2), (-1 : ℚ) ^ j * LinearMap.trace ℚ (Sd j → ℚ) (T j) := by
    intro d
    induction d with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul]
      linarith
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih, htr_step d]
      rw [pow_succ, pow_succ]
      ring
  have hSd_empty : Sd (N + 1) = ∅ := by
    ext L
    simp only [hSd, Finset.notMem_empty, iff_false, not_and]
    intro hLK hlen
    have := hbdd L hLK
    omega
  have htrN1 : LinearMap.trace ℚ (Sd (N + 1) → ℚ) (T (N + 1)) = 0 := by
    rw [trace_permLin, hSd_empty]
    simp
  have hsubsing : Subsingleton (LinearMap.ker (bd_q N)) := by
    constructor
    intro a b
    apply Subtype.ext
    ext L
    exact ((Finset.eq_empty_iff_forall_notMem.mp hSd_empty L.1) L.2).elim
  have htrKerN : trKer N = 0 := by
    dsimp only [trKer]
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 := Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hmain := htrKer_sum N
  rw [htrKerN, mul_zero, Finset.sum_range_succ, htrN1, mul_zero, add_zero] at hmain
  have hcongr : (∑ j ∈ Finset.range (N + 1), (-1 : ℚ) ^ j * LinearMap.trace ℚ (Sd j → ℚ) (T j)) =
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℚ) ^ j * (((Sd j).filter (fun L => actList g L = L)).card : ℚ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_permLin]
  rw [← hcongr]
  exact hmain.symm

private lemma hopf_trace_sum_int_eq_zero {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    ∑ d ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ d * (((Sd d).filter (fun L => actList g L = L)).card : ℤ) = 0 := by
  have hq := hopf_trace_sum_eq_zero hK hbdd Sd hSd g hKg hsurj hexact
  exact Int.cast_injective (α := ℚ) (by push_cast; exact hq)

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬ p x)).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : p x <;> simp [h]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- For an additive `p`-group `G` (`|G| = p ^ k`) acting on a finite set `S`, the number of
non-fixed elements is divisible by `p`. -/
private lemma p_dvd_sub_fixed_of_add_action {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq α] {p k : ℕ} (hp : p.Prime) (hcardG : Fintype.card G = p ^ k)
    (S : Finset α) (act : G → Equiv.Perm α)
    (hact0 : act 0 = 1) (hact_add : ∀ a b : G, act (a + b) = act a * act b)
    (hpres : ∀ t : G, ∀ x, x ∈ S ↔ act t x ∈ S) :
    (p : ℤ) ∣ (S.card : ℤ) - ((S.filter (fun x => ∀ t : G, act t x = x)).card : ℤ) := by
  let T := S.filter (fun x => ¬ ∀ t : G, act t x = x)
  have hsum : (S.filter (fun x => ∀ t : G, act t x = x)).card + T.card = S.card :=
    card_filter_add_card_filter_not' S (fun x => ∀ t : G, act t x = x)
  let orb : α → Finset α := fun x => Finset.univ.image (fun t : G => act t x)
  have horb_mem_self : ∀ x, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [hact0]⟩
  have horb_eq_of_mem : ∀ x y, y ∈ orb x → orb y = orb x := by
    intro x y hy
    rcases Finset.mem_image.mp hy with ⟨t₀, _, rfl⟩
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t + t₀, ?_⟩
      rw [hact_add, Equiv.Perm.mul_apply]
    · rintro ⟨t, rfl⟩
      refine ⟨t - t₀, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← hact_add, sub_add_cancel]
  have horb_sub : ∀ x ∈ T, orb x ⊆ T := by
    intro x hx y hy
    rcases Finset.mem_filter.mp hx with ⟨hxS, hnotfix⟩
    rcases Finset.mem_image.mp hy with ⟨t₀, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨(hpres t₀ x).mp hxS, fun hfix => hnotfix fun t => ?_⟩
    have h1 := hfix t
    rw [← Equiv.Perm.mul_apply, ← hact_add, add_comm, hact_add, Equiv.Perm.mul_apply] at h1
    exact (act t₀).injective h1
  have horb_dvd : ∀ x ∈ T, p ∣ (orb x).card := by
    intro x hx
    let H : AddSubgroup G :=
      { carrier := { t : G | act t x = x }
        zero_mem' := by simp [hact0]
        add_mem' := fun {a b} ha hb => by
          change act (a + b) x = x
          rw [hact_add, Equiv.Perm.mul_apply, hb, ha]
        neg_mem' := fun {a} ha => by
          change act (-a) x = x
          have h1 : act (-a) (act a x) = x := by
            rw [← Equiv.Perm.mul_apply, ← hact_add, neg_add_cancel, hact0]; rfl
          rwa [ha] at h1 }
    have hcard_mul : (orb x).card * Fintype.card H = Fintype.card G := by
      have hfib : (Finset.univ : Finset G).card =
          ∑ y ∈ orb x, (Finset.univ.filter (fun t : G => act t x = y)).card := by
        rw [Finset.card_eq_sum_card_image (fun t : G => act t x) Finset.univ]
      rw [Finset.card_univ] at hfib
      have hconst : ∀ y ∈ orb x, (Finset.univ.filter (fun t : G => act t x = y)).card =
          Fintype.card H := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t₀, _, rfl⟩
        have heq : (Finset.univ.filter (fun t : G => act t x = act t₀ x)) =
            (Finset.univ : Finset H).image (fun h : H => t₀ + h.1) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ht
            refine ⟨⟨t - t₀, ?_⟩, add_sub_cancel t₀ t⟩
            change act (t - t₀) x = x
            have h1 : act t₀ (act (t - t₀) x) = act t₀ x := by
              rw [← Equiv.Perm.mul_apply, ← hact_add, add_sub_cancel, ht]
            exact (act t₀).injective h1
          · rintro ⟨h, rfl⟩
            rw [hact_add, Equiv.Perm.mul_apply, h.2]
        rw [heq, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (add_left_cancel hab)),
          Finset.card_univ]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hfib
      exact hfib.symm
    have hdvd_pow : (orb x).card ∣ p ^ k := by
      rw [← hcardG, ← hcard_mul]
      exact dvd_mul_right _ _
    have hne1 : (orb x).card ≠ 1 := by
      intro h1
      have hnotfix := (Finset.mem_filter.mp hx).2
      apply hnotfix
      intro t
      have hmem1 : act t x ∈ orb x := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have hmem2 : x ∈ orb x := horb_mem_self x
      rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
      rw [hc, Finset.mem_singleton] at hmem1 hmem2
      rw [hmem1, hmem2]
    rcases (Nat.dvd_prime_pow hp).mp hdvd_pow with ⟨j, _, hj⟩
    have hj_pos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp at hj; exact absurd hj hne1
      · exact hpos
    rw [hj]
    exact dvd_pow_self p (Nat.ne_of_gt hj_pos)
  have hpart : T = (T.image orb).biUnion id := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hy
      exact ⟨orb y, ⟨y, hy, rfl⟩, horb_mem_self y⟩
    · rintro ⟨O, ⟨x, hx, rfl⟩, hyO⟩
      exact horb_sub x hx hyO
  have hdisj : Set.PairwiseDisjoint (T.image orb : Set (Finset α)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
    change Disjoint (orb x₁) (orb x₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((horb_eq_of_mem x₁ y hy₁).symm.trans (horb_eq_of_mem x₂ y hy₂))
  have hT_dvd : p ∣ T.card := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.dvd_sum fun O hO => ?_
    rcases Finset.mem_image.mp hO with ⟨x, hx, rfl⟩
    exact horb_dvd x hx
  rcases hT_dvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  omega

private noncomputable def sliceOf {E : Type*} [Fintype E] [DecidableEq E]
    (K : Set (List (Finset E))) (d : ℕ) : Finset (List (Finset E)) :=
  ((Finset.univ : Finset (Fin d → Finset E)).image List.ofFn).filter (fun M => M ∈ K)

private lemma sliceOf_spec {E : Type*} [Fintype E] [DecidableEq E]
    (K : Set (List (Finset E))) (d : ℕ) (L : List (Finset E)) :
    L ∈ sliceOf K d ↔ L ∈ K ∧ L.length = d := by
  simp only [sliceOf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hK⟩; exact ⟨hK, List.length_ofFn⟩
  · rintro ⟨hK, hlen⟩
    refine ⟨⟨fun i : Fin d => L[i.1]'(hlen.symm ▸ i.2), ?_⟩, hK⟩
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp

end HopfGeneralized

section FermatProductBound

private lemma ncard_edgeSet_graphOf_comap {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (e : Fin n ≃ V) (A : Finset (Edge V)) :
    ((graphOf A).comap e).edgeSet.ncard = A.card := by
  have himg : ((graphOf A).comap e).edgeSet =
      (fun x : Edge V => x.1.map e.symm) '' (A : Set (Edge V)) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe]
    induction s using Sym2.ind with
    | _ u v =>
      constructor
      · intro h
        have hadj : (graphOf A).Adj (e u) (e v) := h
        rcases hadj with ⟨hnd, hmem⟩
        refine ⟨⟨s(e u, e v), hnd⟩, hmem, ?_⟩
        simp
      · rintro ⟨⟨t, ht⟩, hmem, heq⟩
        induction t using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk] at heq
          have hmap : s(e u, e v) = s(x, y) := by
            have h1 := congrArg (Sym2.map e) heq
            simp only [Sym2.map_mk, Equiv.apply_symm_apply] at h1
            exact h1.symm
          change (graphOf A).Adj (e u) (e v)
          refine ⟨by rw [hmap]; exact ht, ?_⟩
          have hsub : (⟨s(e u, e v), by rw [hmap]; exact ht⟩ : Edge V) = ⟨s(x, y), ht⟩ :=
            Subtype.ext hmap
          rwa [hsub]
  have hinj : Function.Injective (fun x : Edge V => x.1.map e.symm) := by
    intro x y hxy
    apply Subtype.ext
    have h1 := congrArg (Sym2.map e) hxy
    rcases x with ⟨sx, hsx⟩
    rcases y with ⟨sy, hsy⟩
    induction sx using Sym2.ind with
    | _ ux vx =>
      induction sy using Sym2.ind with
      | _ uy vy =>
        simpa using h1
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-! #### Canonical edge classes and permutations on `ZMod q × ZMod r` -/

private def isCol {A B : Type*} (e : Edge (A × B)) : Prop :=
  Sym2.lift ⟨fun u v : A × B => u.2 = v.2, fun _ _ => propext eq_comm⟩ e.1

private def isRow {A B : Type*} (e : Edge (A × B)) : Prop :=
  Sym2.lift ⟨fun u v : A × B => u.1 = v.1, fun _ _ => propext eq_comm⟩ e.1

private def isDiagEdge {A B : Type*} (e : Edge (A × B)) : Prop :=
  ¬ isCol e ∧ ¬ isRow e

private noncomputable def E_col (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Finset (Edge (A × B)) :=
  Finset.univ.filter isCol

private noncomputable def E_row (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Finset (Edge (A × B)) :=
  Finset.univ.filter isRow

private noncomputable def E_diag (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Finset (Edge (A × B)) :=
  Finset.univ.filter isDiagEdge

private def mkCol {A B : Type*} (x₁ x₂ : A) (y : B) (hne : x₁ ≠ x₂) : Edge (A × B) :=
  ⟨s((x₁, y), (x₂, y)), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact hne (Prod.mk.inj h).1⟩

private def mkRow {A B : Type*} (x : A) (y₁ y₂ : B) (hne : y₁ ≠ y₂) : Edge (A × B) :=
  ⟨s((x, y₁), (x, y₂)), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact hne (Prod.mk.inj h).2⟩

private def mkDiff {A B : Type*} (x₁ x₂ : A) (y₁ y₂ : B) (hne : y₁ ≠ y₂) : Edge (A × B) :=
  ⟨s((x₁, y₁), (x₂, y₂)), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact hne (Prod.mk.inj h).2⟩

private lemma disj_E_col_row (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Disjoint (E_col A B) (E_row A B) := by
  rw [Finset.disjoint_left]
  intro ⟨s, hs⟩ hc hr
  induction s using Sym2.ind with
  | _ u v =>
    have h1 : u.2 = v.2 := (Finset.mem_filter.mp hc).2
    have h2 : u.1 = v.1 := (Finset.mem_filter.mp hr).2
    exact Sym2.mk_isDiag_iff.not.mp hs (Prod.ext h2 h1)

private lemma disj_E_col_diag (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Disjoint (E_col A B) (E_diag A B) := by
  rw [Finset.disjoint_left]
  intro e hc hd
  exact (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hc).2

private lemma disj_E_row_diag (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Disjoint (E_row A B) (E_diag A B) := by
  rw [Finset.disjoint_left]
  intro e hr hd
  exact (Finset.mem_filter.mp hd).2.2 (Finset.mem_filter.mp hr).2

private lemma union_E_col_row_diag (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    E_col A B ∪ (E_row A B ∪ E_diag A B) = Finset.univ := by
  ext e
  simp only [E_col, E_row, E_diag, isDiagEdge, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  by_cases hc : isCol e
  · exact Or.inl hc
  · by_cases hr : isRow e
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨hc, hr⟩)

private lemma card_E_col (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (E_col A B).card = Fintype.card B * (Fintype.card A).choose 2 := by
  let f : B × Edge A → Edge (A × B) := fun p =>
    ⟨p.2.1.map (fun x => (x, p.1)), by
      rcases p with ⟨y, ⟨s, hs⟩⟩
      induction s using Sym2.ind with
      | _ x₁ x₂ =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        intro h
        exact Sym2.mk_isDiag_iff.not.mp hs (Prod.mk.inj h).1⟩
  have hfinj : Function.Injective f := by
    intro ⟨y₁, ⟨s₁, hs₁⟩⟩ ⟨y₂, ⟨s₂, hs₂⟩⟩ heq
    have h1 := congrArg Subtype.val heq
    induction s₁ using Sym2.ind with
    | _ a₁ a₂ =>
      induction s₂ using Sym2.ind with
      | _ b₁ b₂ =>
        simp only [f, Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨h11, hy⟩, ⟨h12, _⟩⟩ | ⟨⟨h21, hy⟩, ⟨h22, _⟩⟩
        · subst hy; refine Prod.ext rfl (Subtype.ext ?_); dsimp only; rw [h11, h12]
        · subst hy; refine Prod.ext rfl (Subtype.ext ?_); dsimp only; rw [h21, h22, Sym2.eq_swap]
  have himg : E_col A B = (Finset.univ : Finset (B × Edge A)).image f := by
    ext ⟨s, hs⟩
    simp only [E_col, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    induction s using Sym2.ind with
    | _ u v =>
      rcases u with ⟨ux, uy⟩
      rcases v with ⟨vx, vy⟩
      change uy = vy ↔ ∃ p : B × Edge A, f p = ⟨s((ux, uy), (vx, vy)), hs⟩
      constructor
      · intro hy
        subst hy
        have hne : ux ≠ vx := fun h => Sym2.mk_isDiag_iff.not.mp hs (Prod.ext h rfl)
        refine ⟨(uy, ⟨s(ux, vx), Sym2.mk_isDiag_iff.not.mpr hne⟩), ?_⟩
        apply Subtype.ext; rfl
      · rintro ⟨⟨y, ⟨t, ht⟩⟩, heq⟩
        have h1 := congrArg Subtype.val heq
        induction t using Sym2.ind with
        | _ a₁ a₂ =>
          simp only [f, Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩ | ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩ <;> rw [← hy1, ← hy2]
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
    card_edge_eq_choose_two]

private lemma card_E_row (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (E_row A B).card = Fintype.card A * (Fintype.card B).choose 2 := by
  let sw : Edge (B × A) → Edge (A × B) := fun ⟨s, hs⟩ =>
    ⟨s.map (Equiv.prodComm B A), by
      induction s using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        intro h
        exact Sym2.mk_isDiag_iff.not.mp hs ((Equiv.prodComm B A).injective h)⟩
  have hsw_inj : Function.Injective sw := by
    intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    apply Subtype.ext
    have h1 := congrArg (Sym2.map (Equiv.prodComm B A).symm) (congrArg Subtype.val heq)
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simpa [sw] using h1
  have heq : E_row A B = (E_col B A).image sw := by
    ext ⟨s, hs⟩
    simp only [E_row, E_col, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    induction s using Sym2.ind with
    | _ u v =>
      rcases u with ⟨ux, uy⟩
      rcases v with ⟨vx, vy⟩
      change ux = vx ↔ ∃ x : Edge (B × A), isCol x ∧ sw x = ⟨s((ux, uy), (vx, vy)), hs⟩
      constructor
      · intro hx
        have hne : uy ≠ vy := fun hy => Sym2.mk_isDiag_iff.not.mp hs (Prod.ext hx hy)
        refine ⟨⟨s((uy, ux), (vy, vx)), by
          rw [Sym2.mk_isDiag_iff]; intro h; exact hne (Prod.mk.inj h).1⟩, hx, ?_⟩
        apply Subtype.ext; rfl
      · rintro ⟨⟨t, ht⟩, hct, heq⟩
        have h1 := congrArg Subtype.val heq
        induction t using Sym2.ind with
        | _ a b =>
          rcases a with ⟨ay, ax⟩
          rcases b with ⟨by', bx⟩
          change ax = bx at hct
          simp only [sw, Equiv.prodComm_apply, Prod.swap_prod_mk, Sym2.map_mk, Sym2.eq_iff,
            Prod.mk.injEq] at h1
          rcases h1 with ⟨⟨h11, _⟩, ⟨h12, _⟩⟩ | ⟨⟨h21, _⟩, ⟨h22, _⟩⟩
          · rw [← h11, ← h12, hct]
          · rw [← h21, ← h22, hct]
  rw [heq, Finset.card_image_of_injective _ hsw_inj, card_E_col]

private lemma card_E_diag (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (E_diag A B).card + (E_col A B).card + (E_row A B).card =
      (Fintype.card A * Fintype.card B).choose 2 := by
  have h1 : Disjoint (E_col A B) (E_row A B ∪ E_diag A B) :=
    Finset.disjoint_union_right.mpr ⟨disj_E_col_row A B, disj_E_col_diag A B⟩
  have htot : (E_col A B).card + ((E_row A B).card + (E_diag A B).card) =
      (Fintype.card A * Fintype.card B).choose 2 := by
    rw [← Finset.card_union_of_disjoint (disj_E_row_diag A B),
      ← Finset.card_union_of_disjoint h1, union_E_col_row_diag,
      Finset.card_univ, card_edge_eq_choose_two, Fintype.card_prod]
  omega

/-- Exact integer arithmetic identities for distinct odd primes `q, r ≥ 3`. -/
private lemma fermat_card_bounds {q r : ℕ} (hq_odd : Odd q) (hr_odd : Odd r)
    (hr3 : 3 ≤ r) (hq3 : 3 ≤ q) :
    r * q.choose 2 + q * r.choose 2 = q * r * (q + r - 2) / 2 ∧
    (q * r).choose 2 - (r * q.choose 2 + q * r.choose 2) = q * r * (q - 1) * (r - 1) / 2 ∧
    (5 ≤ q ∨ 5 ≤ r → q * r * (q + r - 2) / 2 ≤ q * r * (q - 1) * (r - 1) / 2) := by
  rcases hq_odd with ⟨sq, rfl⟩
  rcases hr_odd with ⟨sr, rfl⟩
  have hsq : 1 ≤ sq := by omega
  have hsr : 1 ≤ sr := by omega
  have hcq : (2 * sq + 1).choose 2 = (2 * sq + 1) * sq := by
    rw [Nat.choose_two_right]
    have : (2 * sq + 1) * (2 * sq + 1 - 1) = 2 * ((2 * sq + 1) * sq) := by
      have : 2 * sq + 1 - 1 = 2 * sq := by omega
      rw [this]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hcr : (2 * sr + 1).choose 2 = (2 * sr + 1) * sr := by
    rw [Nat.choose_two_right]
    have : (2 * sr + 1) * (2 * sr + 1 - 1) = 2 * ((2 * sr + 1) * sr) := by
      have : 2 * sr + 1 - 1 = 2 * sr := by omega
      rw [this]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hcqr : ((2 * sq + 1) * (2 * sr + 1)).choose 2 =
      (2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr + sq + sr) := by
    rw [Nat.choose_two_right]
    have hsub : (2 * sq + 1) * (2 * sr + 1) - 1 = 2 * (2 * sq * sr + sq + sr) := by
      have : (2 * sq + 1) * (2 * sr + 1) = 2 * (2 * sq * sr + sq + sr) + 1 := by ring
      omega
    rw [hsub]
    have : (2 * sq + 1) * (2 * sr + 1) * (2 * (2 * sq * sr + sq + sr)) =
        2 * ((2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr + sq + sr)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hB : (2 * sq + 1) * (2 * sr + 1) * (2 * sq + 1 + (2 * sr + 1) - 2) / 2 =
      (2 * sq + 1) * (2 * sr + 1) * (sq + sr) := by
    have hsub : 2 * sq + 1 + (2 * sr + 1) - 2 = 2 * (sq + sr) := by omega
    rw [hsub]
    have : (2 * sq + 1) * (2 * sr + 1) * (2 * (sq + sr)) =
        2 * ((2 * sq + 1) * (2 * sr + 1) * (sq + sr)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hD : (2 * sq + 1) * (2 * sr + 1) * (2 * sq + 1 - 1) * (2 * sr + 1 - 1) / 2 =
      (2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr) := by
    have h1 : 2 * sq + 1 - 1 = 2 * sq := by omega
    have h2 : 2 * sr + 1 - 1 = 2 * sr := by omega
    rw [h1, h2]
    have : (2 * sq + 1) * (2 * sr + 1) * (2 * sq) * (2 * sr) =
        2 * ((2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [hcq, hcr, hcqr, hB, hD]
  refine ⟨by ring, ?_, ?_⟩
  · have hsum : (2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr) +
        ((2 * sr + 1) * ((2 * sq + 1) * sq) + (2 * sq + 1) * ((2 * sr + 1) * sr)) =
        (2 * sq + 1) * (2 * sr + 1) * (2 * sq * sr + sq + sr) := by ring
    omega
  · intro h5
    have hle : sq + sr ≤ 2 * sq * sr := by nlinarith
    exact Nat.mul_le_mul_left _ hle

/-! #### Permutations on `ZMod q × ZMod r` -/

private def colTransAt {q r : ℕ} [NeZero q] [NeZero r] (z : ZMod r) : Equiv.Perm (ZMod q × ZMod r) where
  toFun v := if v.2 = z then (v.1 + 1, v.2) else v
  invFun v := if v.2 = z then (v.1 - 1, v.2) else v
  left_inv := fun ⟨x, y⟩ => by by_cases h : y = z <;> simp [h]
  right_inv := fun ⟨x, y⟩ => by by_cases h : y = z <;> simp [h]

private def colShift {q r : ℕ} [NeZero q] [NeZero r] (t : ZMod q) : Equiv.Perm (ZMod q × ZMod r) where
  toFun v := (v.1 + t, v.2)
  invFun v := (v.1 - t, v.2)
  left_inv := fun ⟨x, y⟩ => by simp
  right_inv := fun ⟨x, y⟩ => by simp

private def rowShift {q r : ℕ} [NeZero q] [NeZero r] (t : ZMod r) : Equiv.Perm (ZMod q × ZMod r) where
  toFun v := (v.1, v.2 + t)
  invFun v := (v.1, v.2 - t)
  left_inv := fun ⟨x, y⟩ => by simp
  right_inv := fun ⟨x, y⟩ => by simp

private def scaleXY {q r : ℕ} [NeZero q] [NeZero r]
    (c : (ZMod q)ˣ) (d : (ZMod r)ˣ) : Equiv.Perm (ZMod q × ZMod r) where
  toFun v := ((c : ZMod q) * v.1, (d : ZMod r) * v.2)
  invFun v := (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * v.1, ((d⁻¹ : (ZMod r)ˣ) : ZMod r) * v.2)
  left_inv := fun ⟨x, y⟩ => by simp
  right_inv := fun ⟨x, y⟩ => by simp

private lemma scaleXY_one {q r : ℕ} [NeZero q] [NeZero r] :
    scaleXY (q := q) (r := r) 1 1 = 1 := by
  ext ⟨x, y⟩ <;> simp [scaleXY]

private lemma scaleXY_mul {q r : ℕ} [NeZero q] [NeZero r]
    (c₁ c₂ : (ZMod q)ˣ) (d₁ d₂ : (ZMod r)ˣ) :
    scaleXY (c₁ * c₂) (d₁ * d₂) = scaleXY c₁ d₁ * scaleXY c₂ d₂ := by
  ext ⟨x, y⟩ <;> simp [scaleXY, mul_assoc]

private lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Group G] {g : G} {m : ℕ}
    (hgm : g ^ m = 1) (n : ℕ) : g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hgm, one_pow, one_mul]

private lemma units_pow_card_eq_one {q a : ℕ} [Fact q.Prime] (hqa : q - 1 = 2 ^ a)
    (α : (ZMod q)ˣ) : α ^ (2 ^ a) = 1 := by
  have hcard : Fintype.card (ZMod q)ˣ = 2 ^ a := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, hqa]
  rw [← hcard]
  exact pow_card_eq_one

private lemma exists_pow_eq_of_gen_units {q : ℕ} [Fact q.Prime]
    (α : (ZMod q)ˣ) (hα : ∀ c : (ZMod q)ˣ, c ∈ Subgroup.zpowers α) (c : (ZMod q)ˣ) :
    ∃ m : ℕ, α ^ m = c := by
  rcases Subgroup.mem_zpowers_iff.mp (hα c) with ⟨z, rfl⟩
  let ord := orderOf α
  have hord_pos : 0 < ord := orderOf_pos α
  let r : ℕ := (z % (ord : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (ord : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr (ne_of_gt hord_pos)))
  refine ⟨r, ?_⟩
  rw [← zpow_natCast, hr_eq, zpow_mod_orderOf]

private lemma colTransAt_pow {q r : ℕ} [Fact q.Prime] [NeZero r] (z : ZMod r) :
    (edgePerm (colTransAt (q := q) z)) ^ q = 1 := by
  rw [← edgePerm_pow]
  have hiter : ∀ m : ℕ, ∀ v : ZMod q × ZMod r, ((colTransAt (q := q) z) ^ m) v =
      if v.2 = z then (v.1 + (m : ZMod q), v.2) else v := by
    intro m
    induction m with
    | zero => intro ⟨x, y⟩; by_cases h : y = z <;> simp [h]
    | succ m ih =>
      intro ⟨x, y⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      by_cases h : y = z
      · simp only [h, ↓reduceIte, colTransAt, Equiv.coe_fn_mk, Nat.cast_succ]
        apply Prod.ext
        · dsimp only; ring
        · rfl
      · simp [h, colTransAt]
  have hq1 : (colTransAt (q := q) z) ^ q = 1 := by
    ext ⟨x, y⟩
    · have h := congrArg Prod.fst (hiter q (x, y))
      by_cases hy : y = z <;> simpa [hy] using h
    · have h := congrArg Prod.snd (hiter q (x, y))
      by_cases hy : y = z <;> simpa [hy] using h
  rw [hq1, edgePerm_one]

private lemma colTransAt_comm {q r : ℕ} [NeZero q] [NeZero r] (z₁ z₂ : ZMod r) :
    edgePerm (colTransAt (q := q) z₁) * edgePerm (colTransAt (q := q) z₂) =
    edgePerm (colTransAt (q := q) z₂) * edgePerm (colTransAt (q := q) z₁) := by
  rw [← edgePerm_mul, ← edgePerm_mul]
  congr 1
  ext ⟨x, y⟩
  · by_cases h1 : y = z₁ <;> by_cases h2 : y = z₂
    · subst h1; subst h2; simp [colTransAt]
    · simp_all [colTransAt]
    · simp_all [colTransAt]
    · simp_all [colTransAt]
  · by_cases h1 : y = z₁ <;> by_cases h2 : y = z₂ <;> simp_all [colTransAt]

private lemma colTransAt_iter {q r : ℕ} [NeZero q] [NeZero r] (z : ZMod r) (m : ℕ)
    (x : ZMod q) (y : ZMod r) :
    ((colTransAt (q := q) z) ^ m) (x, y) = if y = z then (x + (m : ZMod q), y) else (x, y) := by
  induction m with
  | zero => by_cases h : y = z <;> simp [h]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    by_cases h : y = z
    · simp only [h, ↓reduceIte, colTransAt, Equiv.coe_fn_mk, Nat.cast_succ]
      apply Prod.ext
      · dsimp only; ring
      · rfl
    · simp [h, colTransAt]

private lemma rowShift_pow_iter {q r : ℕ} [NeZero q] [NeZero r] (t : ZMod r) (m : ℕ)
    (x : ZMod q) (y : ZMod r) :
    ((rowShift (q := q) t) ^ m) (x, y) = (x, y + (m : ZMod r) * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [rowShift, Equiv.coe_fn_mk, Nat.cast_succ]
    apply Prod.ext
    · rfl
    · dsimp only; ring

private lemma colShift_pow_iter {q r : ℕ} [NeZero q] [NeZero r] (t : ZMod q) (m : ℕ)
    (x : ZMod q) (y : ZMod r) :
    ((colShift (r := r) t) ^ m) (x, y) = (x + (m : ZMod q) * t, y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [colShift, Equiv.coe_fn_mk, Nat.cast_succ]
    apply Prod.ext
    · dsimp only; ring
    · rfl

/-! #### Step 1 (and by symmetry Step 2): `E_col (ZMod q) (ZMod r) ∈ Δ` via `G₁⁺` -/

private lemma step1_col_mem {q r a b : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hqa : q - 1 = 2 ^ a) (hrb : r - 1 = 2 ^ b)
    (hB_le_O23 : ∀ A : Finset (Edge (ZMod q × ZMod r)),
      A ∈ (Finset.univ : Finset (Finset (Edge (ZMod q × ZMod r)))) →
      (E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r)) ⊆ A →
      q * r * (q + r - 2) / 2 ≤ A.card)
    {Δ : Finset (Finset (Edge (ZMod q × ZMod r)))}
    (hΔ_card_lt : ∀ A ∈ Δ, A.card < q * r * (q + r - 2) / 2)
    (hperm_pres_sd : ∀ σ : Equiv.Perm (ZMod q × ZMod r), ∀ L,
      L ∈ sd Δ ↔ actList (edgePerm σ) L ∈ sd Δ)
    (hsd_bdd : ∀ L ∈ sd Δ, L.length ≤ Fintype.card (Edge (ZMod q × ZMod r)))
    (hAc_q : Acyclic (ZMod q) (sd Δ)) :
    E_col (ZMod q) (ZMod r) ∈ Δ := by
  by_contra hnot_col
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have h2a_gt1 : 1 < 2 ^ a := by omega
  have h2b_gt1 : 1 < 2 ^ b := by omega
  let gs1 : List (Equiv.Perm (Edge (ZMod q × ZMod r))) :=
    (Finset.univ : Finset (ZMod r)).toList.map (fun z => edgePerm (colTransAt (q := q) z))
  have hAc_K1 : Acyclic (ZMod q) { L ∈ sd Δ | ∀ g ∈ gs1, actList g L = L } :=
    acyclic_fixed_list (isSubcomplex_sd Δ) hsd_bdd gs1
      (fun g hg => by rcases List.mem_map.mp hg with ⟨z, _, rfl⟩; exact colTransAt_pow z)
      (fun g₁ hg₁ g₂ hg₂ => by
        rcases List.mem_map.mp hg₁ with ⟨z₁, _, rfl⟩
        rcases List.mem_map.mp hg₂ with ⟨z₂, _, rfl⟩
        exact colTransAt_comm z₁ z₂)
      (fun g hg => by rcases List.mem_map.mp hg with ⟨z, _, rfl⟩; exact hperm_pres_sd (colTransAt z))
      hAc_q
  let K1 : Set (List (Finset (Edge (ZMod q × ZMod r)))) :=
    { L ∈ sd Δ | ∀ z : ZMod r, actList (edgePerm (colTransAt (q := q) z)) L = L }
  have hK1_eq : K1 = { L ∈ sd Δ | ∀ g ∈ gs1, actList g L = L } := by
    ext L
    simp only [K1, gs1, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro _ ⟨z, rfl⟩; exact h2 z
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun z => h2 (edgePerm (colTransAt z)) ⟨z, rfl⟩⟩
  rw [← hK1_eq] at hAc_K1
  have hK1_sub : IsSubcomplex K1 := fun L hL i hi =>
    ⟨isSubcomplex_sd Δ L hL.1 i hi, fun z => by rw [← actList_eraseIdx, hL.2 z]⟩
  have hK1_nil : [] ∈ K1 := ⟨nil_mem_sd Δ, fun _ => rfl⟩
  let N := Fintype.card (Edge (ZMod q × ZMod r))
  have hK1_bdd : ∀ L ∈ K1, L.length ≤ N := fun L hL => hsd_bdd L hL.1
  let Sd1 : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := sliceOf K1
  have hSd1_spec : ∀ d L, L ∈ Sd1 d ↔ L ∈ K1 ∧ L.length = d := sliceOf_spec K1
  rcases exact_rat_of_acyclic_zmod hK1_sub Sd1 hSd1_spec hAc_K1 with ⟨hsurj1, hexact1⟩
  -- `rowShift 1` preserves `K1`
  have hK1_rs : ∀ L, L ∈ K1 ↔ actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L ∈ K1 := by
    have hdir : ∀ t : ZMod r, ∀ L ∈ K1, actList (edgePerm (rowShift (q := q) t)) L ∈ K1 := by
      intro t L hL
      refine ⟨(hperm_pres_sd (rowShift t) L).mp hL.1, fun z => ?_⟩
      have hcomm : colTransAt (q := q) z * rowShift (q := q) t =
          rowShift (q := q) t * colTransAt (q := q) (z - t) := by
        ext ⟨x, y⟩
        · by_cases h : y + t = z
          · have h' : y = z - t := by rw [← h]; abel
            simp [colTransAt, rowShift, h']
          · have h' : y ≠ z - t := fun he => h (by rw [he]; abel)
            simp [colTransAt, rowShift, h, h']
        · by_cases h : y + t = z
          · have h' : y = z - t := by rw [← h]; abel
            simp [colTransAt, rowShift, h']
          · have h' : y ≠ z - t := fun he => h (by rw [he]; abel)
            simp [colTransAt, rowShift, h, h']
      rw [← actList_mul, ← edgePerm_mul, hcomm, edgePerm_mul, actList_mul, hL.2 (z - t)]
    intro L
    refine ⟨hdir 1 L, fun h => ?_⟩
    have h1 := hdir (-1) _ h
    have hmul : rowShift (q := q) (-1 : ZMod r) * rowShift (q := q) (1 : ZMod r) = 1 := by
      ext ⟨x, y⟩ <;> simp [rowShift]
    rw [← actList_mul, ← edgePerm_mul, hmul, edgePerm_one, actList_one] at h1
    exact h1
  have hsum_rs :=
    hopf_trace_sum_int_eq_zero hK1_sub hK1_bdd Sd1 hSd1_spec (edgePerm (rowShift (q := q) (1 : ZMod r)))
      hK1_rs hsurj1 hexact1
  -- Top 2-group `T = ZMod (2^a) × ZMod (2^b)` acting via `scaleXY (α^m₁) (β^m₂)`
  rcases IsCyclic.exists_generator (α := (ZMod q)ˣ) with ⟨α, hα⟩
  rcases IsCyclic.exists_generator (α := (ZMod r)ˣ) with ⟨β, hβ⟩
  have hα_pow : α ^ (2 ^ a) = 1 := units_pow_card_eq_one hqa α
  have hβ_pow : β ^ (2 ^ b) = 1 := units_pow_card_eq_one hrb β
  let Tgrp := ZMod (2 ^ a) × ZMod (2 ^ b)
  let scPerm : Tgrp → Equiv.Perm (ZMod q × ZMod r) := fun u =>
    scaleXY (α ^ u.1.val) (β ^ u.2.val)
  have hsc0 : scPerm (0, 0) = 1 := by simp [scPerm, scaleXY_one]
  have hsc_add : ∀ u v : Tgrp, scPerm (u + v) = scPerm u * scPerm v := by
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    change scaleXY (α ^ (u₁ + v₁).val) (β ^ (u₂ + v₂).val) =
      scaleXY (α ^ u₁.val) (β ^ u₂.val) * scaleXY (α ^ v₁.val) (β ^ v₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_of_pow_eq_one hα_pow,
      pow_mod_eq_of_pow_eq_one hβ_pow, pow_add, pow_add, scaleXY_mul]
  let actT : Tgrp → Equiv.Perm (List (Finset (Edge (ZMod q × ZMod r)))) := fun u =>
    { toFun := actList (edgePerm (scPerm u))
      invFun := actList (edgePerm (scPerm (-u)))
      left_inv := fun L => by
        rw [← actList_mul, ← edgePerm_mul, ← hsc_add, neg_add_cancel,
          show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one]
      right_inv := fun L => by
        rw [← actList_mul, ← edgePerm_mul, ← hsc_add, add_neg_cancel,
          show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one] }
  have hactT0 : actT 0 = 1 := by
    ext L; simp [actT, show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one]
  have hactT_add : ∀ u v : Tgrp, actT (u + v) = actT u * actT v := by
    intro u v; ext L; simp [actT, hsc_add, edgePerm_mul, actList_mul]
  -- `scaleXY c d` preserves `K1` and `rowShift 1`-fixedness
  have hscale_pres : ∀ (c : (ZMod q)ˣ) (d : (ZMod r)ˣ) (L : List (Finset (Edge (ZMod q × ZMod r)))),
      L ∈ K1 → actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L = L →
      actList (edgePerm (scaleXY c d)) L ∈ K1 ∧
        actList (edgePerm (rowShift (q := q) (1 : ZMod r))) (actList (edgePerm (scaleXY c d)) L) =
          actList (edgePerm (scaleXY c d)) L := by
    intro c d L hLK hLrs
    have hK1_pow : ∀ (z : ZMod r) (m : ℕ), actList (edgePerm ((colTransAt (q := q) z) ^ m)) L = L := by
      intro z m
      induction m with
      | zero => simp [edgePerm_one, actList_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actList_mul, ih, hLK.2 z]
    have hrs_pow : ∀ m : ℕ, actList (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ m)) L = L := by
      intro m
      induction m with
      | zero => simp [edgePerm_one, actList_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actList_mul, ih, hLrs]
    constructor
    · refine ⟨(hperm_pres_sd (scaleXY c d) L).mp hLK.1, fun z => ?_⟩
      let m : ℕ := ((c⁻¹ : (ZMod q)ˣ) : ZMod q).val
      have hm : (m : ZMod q) = ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      have hcomm : colTransAt (q := q) z * scaleXY c d =
          scaleXY c d * (colTransAt (q := q) (((d⁻¹ : (ZMod r)ˣ) : ZMod r) * z)) ^ m := by
        ext ⟨x, y⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, colTransAt_iter]
          by_cases h : (d : ZMod r) * y = z
          · have h' : y = ((d⁻¹ : (ZMod r)ˣ) : ZMod r) * z := by
              rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
            simp only [scaleXY, colTransAt, Equiv.coe_fn_mk, h, ↓reduceIte, hm]
            simp only [h', ↓reduceIte]
            rw [mul_add, Units.mul_inv]
          · have h' : y ≠ ((d⁻¹ : (ZMod r)ˣ) : ZMod r) * z := fun he => h (by
              rw [he, ← mul_assoc, Units.mul_inv, one_mul])
            simp only [scaleXY, colTransAt, Equiv.coe_fn_mk, h, h', ↓reduceIte]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, colTransAt_iter]
          by_cases h : (d : ZMod r) * y = z
          · have h' : y = ((d⁻¹ : (ZMod r)ˣ) : ZMod r) * z := by
              rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
            simp only [scaleXY, colTransAt, Equiv.coe_fn_mk, h, ↓reduceIte]
            simp only [h', ↓reduceIte]
            rw [← mul_assoc, Units.mul_inv, one_mul]
          · have h' : y ≠ ((d⁻¹ : (ZMod r)ˣ) : ZMod r) * z := fun he => h (by
              rw [he, ← mul_assoc, Units.mul_inv, one_mul])
            simp only [scaleXY, colTransAt, Equiv.coe_fn_mk, h, h', ↓reduceIte]
      rw [← actList_mul, ← edgePerm_mul, hcomm, edgePerm_mul, actList_mul, hK1_pow]
    · let m : ℕ := ((d⁻¹ : (ZMod r)ˣ) : ZMod r).val
      have hm : (m : ZMod r) = ((d⁻¹ : (ZMod r)ˣ) : ZMod r) := ZMod.natCast_zmod_val _
      have hcomm : rowShift (q := q) (1 : ZMod r) * scaleXY c d =
          scaleXY c d * (rowShift (q := q) (1 : ZMod r)) ^ m := by
        ext ⟨x, y⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rowShift_pow_iter]
          simp only [rowShift, scaleXY, Equiv.coe_fn_mk]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rowShift_pow_iter]
          simp only [rowShift, scaleXY, Equiv.coe_fn_mk, hm, mul_one]
          rw [mul_add, Units.mul_inv]
      rw [← actList_mul, ← edgePerm_mul, hcomm, edgePerm_mul, actList_mul, hrs_pow]
  let Fd : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := fun d =>
    (Sd1 d).filter (fun L => actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L = L)
  have hFd_pres : ∀ d (u : Tgrp) L, L ∈ Fd d ↔ actT u L ∈ Fd d := by
    have hdir : ∀ d (u : Tgrp) L, L ∈ Fd d → actT u L ∈ Fd d := by
      intro d u L hL
      rcases Finset.mem_filter.mp hL with ⟨hSd, hLrs⟩
      rcases (hSd1_spec d L).mp hSd with ⟨hLK, hlen⟩
      rcases hscale_pres (α ^ u.1.val) (β ^ u.2.val) L hLK hLrs with ⟨hK', hrs'⟩
      exact Finset.mem_filter.mpr ⟨(hSd1_spec d _).mpr ⟨hK', actList_length _ L ▸ hlen⟩, hrs'⟩
    intro d u L
    refine ⟨hdir d u L, fun h => ?_⟩
    have h1 := hdir d (-u) _ h
    have hinv : actT (-u) (actT u L) = L := by
      rw [← Equiv.Perm.mul_apply, ← hactT_add, neg_add_cancel, hactT0, Equiv.Perm.one_apply]
    rwa [hinv] at h1
  have hcardT : Fintype.card Tgrp = 2 ^ (a + b) := by
    simp [Tgrp, Fintype.card_prod, ZMod.card, pow_add]
  have hFd_sum : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((Fd d).card : ℤ)) = 0 := by
    rw [← hsum_rs]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 3
    ext L
    simp [Fd]
  let G1d : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := fun d =>
    (Fd d).filter (fun L => ∀ u : Tgrp, actT u L = L)
  have htwo_dvd : (2 : ℤ) ∣ ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G1d d).card : ℤ) := by
    have hdiff : (2 : ℤ) ∣ (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((Fd d).card : ℤ)) -
        (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G1d d).card : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun d _ => ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (p_dvd_sub_fixed_of_add_action Nat.prime_two hcardT (Fd d) actT
        hactT0 hactT_add (hFd_pres d)) _
    rw [hFd_sum, zero_sub, dvd_neg] at hdiff
    exact hdiff
  -- Show no nonempty chain lies in `G1d` (assuming `E_col ∉ Δ`)
  have hG1_empty : ∀ d : ℕ, G1d (d + 1) = ∅ := by
    intro d
    ext L
    simp only [Finset.notMem_empty, iff_false]
    intro hL
    rcases Finset.mem_filter.mp hL with ⟨hF, hTfix⟩
    rcases Finset.mem_filter.mp hF with ⟨hSd, hLrs⟩
    rcases (hSd1_spec (d + 1) L).mp hSd with ⟨hLK, hlen⟩
    cases L with
    | nil => simp at hlen
    | cons A tL =>
      have hA_mem : A ∈ Δ ∧ A.Nonempty := hLK.1.2 A (by simp)
      have hA_ct : ∀ z : ZMod r, actFace (edgePerm (colTransAt (q := q) z)) A = A := fun z =>
        (List.cons.inj (hLK.2 z)).1
      have hA_ct_pow : ∀ (z : ZMod r) (m : ℕ), actFace (edgePerm ((colTransAt (q := q) z) ^ m)) A = A := by
        intro z m
        induction m with
        | zero => simp [edgePerm_one, actFace_one]
        | succ m ih => rw [pow_succ', edgePerm_mul, actFace_mul, ih, hA_ct z]
      have hA_rs : actFace (edgePerm (rowShift (q := q) (1 : ZMod r))) A = A :=
        (List.cons.inj hLrs).1
      have hA_rs_pow : ∀ m : ℕ, actFace (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ m)) A = A := by
        intro m
        induction m with
        | zero => simp [edgePerm_one, actFace_one]
        | succ m ih => rw [pow_succ', edgePerm_mul, actFace_mul, ih, hA_rs]
      have hA_sc : ∀ (c : (ZMod q)ˣ) (d : (ZMod r)ˣ), actFace (edgePerm (scaleXY c d)) A = A := by
        intro c d
        rcases exists_pow_eq_of_gen_units α hα c with ⟨m₁, rfl⟩
        rcases exists_pow_eq_of_gen_units β hβ d with ⟨m₂, rfl⟩
        have h1 := (List.cons.inj (hTfix ((m₁ : ZMod (2 ^ a)), (m₂ : ZMod (2 ^ b))))).1
        have heq : scPerm ((m₁ : ZMod (2 ^ a)), (m₂ : ZMod (2 ^ b))) = scaleXY (α ^ m₁) (β ^ m₂) := by
          simp only [scPerm, ZMod.val_natCast]
          rw [pow_mod_eq_of_pow_eq_one hα_pow, pow_mod_eq_of_pow_eq_one hβ_pow]
        simpa [actT, heq] using h1
      rcases hA_mem.2 with ⟨⟨s₀, hs₀⟩, he₀⟩
      induction s₀ using Sym2.ind with
      | _ u v =>
        rcases u with ⟨x₀, y₀⟩
        rcases v with ⟨x₁, y₁⟩
        by_cases hy : y₀ = y₁
        · -- `e₀ ∈ E_col`: orbit fills all of `E_col`
          subst hy
          have hne₀ : x₀ ≠ x₁ := fun hx => Sym2.mk_isDiag_iff.not.mp hs₀ (Prod.ext hx rfl)
          have hsub₀ : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hne₀
          have hsub_col : E_col (ZMod q) (ZMod r) ⊆ A := by
            intro e₁ he₁
            have hc₁ := (Finset.mem_filter.mp he₁).2
            rcases e₁ with ⟨s₁, hs₁⟩
            induction s₁ using Sym2.ind with
            | _ u' v' =>
              rcases u' with ⟨a₁, b₁⟩
              rcases v' with ⟨a₂, b₂⟩
              change b₁ = b₂ at hc₁
              subst hc₁
              have hne₁ : a₁ ≠ a₂ := fun hx => Sym2.mk_isDiag_iff.not.mp hs₁ (Prod.ext hx rfl)
              have hsub₁ : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne₁
              let c : (ZMod q)ˣ := Units.mk0 ((a₁ - a₂) * (x₀ - x₁)⁻¹)
                (mul_ne_zero hsub₁ (inv_ne_zero hsub₀))
              have h1 : edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩ ∈ A := by
                rw [← hA_sc c 1]; exact Finset.mem_map.mpr ⟨_, he₀, rfl⟩
              let tx : ZMod q := a₁ - (c : ZMod q) * x₀
              let mx : ℕ := tx.val
              have hmx : (mx : ZMod q) = tx := ZMod.natCast_zmod_val tx
              have hcx : (c : ZMod q) * x₀ + (mx : ZMod q) = a₁ := by simp [hmx, tx]
              have hcy : (c : ZMod q) * x₁ + (mx : ZMod q) = a₂ := by
                simp only [hmx, tx, c, Units.val_mk0]
                have : (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₁ + (a₁ - (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₀) =
                    a₁ - (a₁ - a₂) * ((x₀ - x₁) * (x₀ - x₁)⁻¹) := by ring
                rw [this, mul_inv_cancel₀ hsub₀, mul_one, sub_sub_cancel]
              have h2 : edgePerm ((colTransAt (q := q) y₀) ^ mx)
                  (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩) ∈ A := by
                rw [← hA_ct_pow y₀ mx]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
              let my : ℕ := (b₁ - y₀).val
              have hmy : (my : ZMod r) = b₁ - y₀ := ZMod.natCast_zmod_val _
              have h3 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                  (edgePerm ((colTransAt (q := q) y₀) ^ mx)
                    (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩)) ∈ A := by
                rw [← hA_rs_pow my]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
              have heq : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                  (edgePerm ((colTransAt (q := q) y₀) ^ mx)
                    (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩)) =
                  ⟨s((a₁, b₁), (a₂, b₁)), hs₁⟩ := by
                apply Subtype.ext
                simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk, Units.val_one, one_mul,
                  colTransAt_iter, ↓reduceIte, rowShift_pow_iter, mul_one, hcx, hcy, hmy,
                  add_sub_cancel]
              rwa [heq] at h3
          have hA_eq : A = E_col (ZMod q) (ZMod r) := by
            refine Finset.Subset.antisymm ?_ hsub_col
            intro e₁ he₁
            by_contra hnc
            -- Actually simpler: `E_col ⊆ A` and `Δ` is not even needed to be downward closed if we only show `A` has no non-col edges;
            -- WAIT: if `A` has any non-col edge, that edge fills `E_row ∪ E_diag` contradicting `hΔ_card_lt`!
            -- So we check `E_row ∪ E_diag ⊆ A` below; better: factor `hno_noncol` before `by_cases hy`!
            exfalso
            have hmem_u : e₁ ∈ E_col (ZMod q) (ZMod r) ∪ (E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r)) := by
              rw [union_E_col_row_diag]; exact Finset.mem_univ _
            have hny : ¬ isCol e₁ := fun hc => hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
            rcases e₁ with ⟨s₁, hs₁⟩
            induction s₁ using Sym2.ind with
            | _ u' v' =>
              rcases u' with ⟨a₀, b₀⟩
              rcases v' with ⟨a₁, b₁⟩
              have hneb : b₀ ≠ b₁ := hny
              have hsubb : b₀ - b₁ ≠ 0 := sub_ne_zero.mpr hneb
              have hsub23 : E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r) ⊆ A := by
                intro e₂ he₂
                have hny₂ : ¬ isCol e₂ := by
                  rcases Finset.mem_union.mp he₂ with hr₂ | hd₂
                  · exact fun hc₂ => Finset.disjoint_left.mp (disj_E_col_row _ _)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩) hr₂
                  · exact (Finset.mem_filter.mp hd₂).2.1
                rcases e₂ with ⟨s₂, hs₂⟩
                induction s₂ using Sym2.ind with
                | _ p₁ p₂ =>
                  rcases p₁ with ⟨u₁, v₁⟩
                  rcases p₂ with ⟨u₂, v₂⟩
                  have hnev : v₁ ≠ v₂ := hny₂
                  have hsubv : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hnev
                  let dv : (ZMod r)ˣ := Units.mk0 ((v₁ - v₂) * (b₀ - b₁)⁻¹)
                    (mul_ne_zero hsubv (inv_ne_zero hsubb))
                  have h1 : edgePerm (scaleXY 1 dv) ⟨s((a₀, b₀), (a₁, b₁)), hs₁⟩ ∈ A := by
                    rw [← hA_sc 1 dv]; exact Finset.mem_map.mpr ⟨_, he₁, rfl⟩
                  let ty : ZMod r := v₁ - (dv : ZMod r) * b₀
                  let my : ℕ := ty.val
                  have hmy : (my : ZMod r) = ty := ZMod.natCast_zmod_val ty
                  have hvy1 : (dv : ZMod r) * b₀ + (my : ZMod r) = v₁ := by simp [hmy, ty]
                  have hvy2 : (dv : ZMod r) * b₁ + (my : ZMod r) = v₂ := by
                    simp only [hmy, ty, dv, Units.val_mk0]
                    have : (v₁ - v₂) * (b₀ - b₁)⁻¹ * b₁ + (v₁ - (v₁ - v₂) * (b₀ - b₁)⁻¹ * b₀) =
                        v₁ - (v₁ - v₂) * ((b₀ - b₁) * (b₀ - b₁)⁻¹) := by ring
                    rw [this, mul_inv_cancel₀ hsubb, mul_one, sub_sub_cancel]
                  have h2 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                      (edgePerm (scaleXY 1 dv) ⟨s((a₀, b₀), (a₁, b₁)), hs₁⟩) ∈ A := by
                    rw [← hA_rs_pow my]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
                  let m1 : ℕ := (u₁ - a₀).val
                  let m2 : ℕ := (u₂ - a₁).val
                  have hm1 : (m1 : ZMod q) = u₁ - a₀ := ZMod.natCast_zmod_val _
                  have hm2 : (m2 : ZMod q) = u₂ - a₁ := ZMod.natCast_zmod_val _
                  have h3 : edgePerm ((colTransAt (q := q) v₁) ^ m1)
                      (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                        (edgePerm (scaleXY 1 dv) ⟨s((a₀, b₀), (a₁, b₁)), hs₁⟩)) ∈ A := by
                    rw [← hA_ct_pow v₁ m1]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
                  have h4 : edgePerm ((colTransAt (q := q) v₂) ^ m2)
                      (edgePerm ((colTransAt (q := q) v₁) ^ m1)
                        (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                          (edgePerm (scaleXY 1 dv) ⟨s((a₀, b₀), (a₁, b₁)), hs₁⟩))) ∈ A := by
                    rw [← hA_ct_pow v₂ m2]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
                  have heq : edgePerm ((colTransAt (q := q) v₂) ^ m2)
                      (edgePerm ((colTransAt (q := q) v₁) ^ m1)
                        (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                          (edgePerm (scaleXY 1 dv) ⟨s((a₀, b₀), (a₁, b₁)), hs₁⟩))) =
                      ⟨s((u₁, v₁), (u₂, v₂)), hs₂⟩ := by
                    apply Subtype.ext
                    simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk, Units.val_one,
                      one_mul, rowShift_pow_iter, mul_one, hvy1, hvy2, colTransAt_iter, ↓reduceIte,
                      hnev, Ne.symm hnev, hm1, hm2, add_sub_cancel]
                  rwa [heq] at h4
              have hle := hB_le_O23 A (Finset.mem_univ _) hsub23
              have hlt := hΔ_card_lt A hA_mem.1
              omega
          exact hnot_col (hA_eq ▸ hA_mem.1)
        · -- `y₀ ≠ y₁`: orbit fills all of `E_row ∪ E_diag` -> contradiction with `hΔ_card_lt`
          have hsubb : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
          have hsub23 : E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r) ⊆ A := by
            intro e₂ he₂
            have hny₂ : ¬ isCol e₂ := by
              rcases Finset.mem_union.mp he₂ with hr₂ | hd₂
              · exact fun hc₂ => Finset.disjoint_left.mp (disj_E_col_row _ _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩) hr₂
              · exact (Finset.mem_filter.mp hd₂).2.1
            rcases e₂ with ⟨s₂, hs₂⟩
            induction s₂ using Sym2.ind with
            | _ p₁ p₂ =>
              rcases p₁ with ⟨u₁, v₁⟩
              rcases p₂ with ⟨u₂, v₂⟩
              have hnev : v₁ ≠ v₂ := hny₂
              have hsubv : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hnev
              let dv : (ZMod r)ˣ := Units.mk0 ((v₁ - v₂) * (y₀ - y₁)⁻¹)
                (mul_ne_zero hsubv (inv_ne_zero hsubb))
              have h1 : edgePerm (scaleXY 1 dv) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩ ∈ A := by
                rw [← hA_sc 1 dv]; exact Finset.mem_map.mpr ⟨_, he₀, rfl⟩
              let ty : ZMod r := v₁ - (dv : ZMod r) * y₀
              let my : ℕ := ty.val
              have hmy : (my : ZMod r) = ty := ZMod.natCast_zmod_val ty
              have hvy1 : (dv : ZMod r) * y₀ + (my : ZMod r) = v₁ := by simp [hmy, ty]
              have hvy2 : (dv : ZMod r) * y₁ + (my : ZMod r) = v₂ := by
                simp only [hmy, ty, dv, Units.val_mk0]
                have : (v₁ - v₂) * (y₀ - y₁)⁻¹ * y₁ + (v₁ - (v₁ - v₂) * (y₀ - y₁)⁻¹ * y₀) =
                    v₁ - (v₁ - v₂) * ((y₀ - y₁) * (y₀ - y₁)⁻¹) := by ring
                rw [this, mul_inv_cancel₀ hsubb, mul_one, sub_sub_cancel]
              have h2 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                  (edgePerm (scaleXY 1 dv) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩) ∈ A := by
                rw [← hA_rs_pow my]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
              let m1 : ℕ := (u₁ - x₀).val
              let m2 : ℕ := (u₂ - x₁).val
              have hm1 : (m1 : ZMod q) = u₁ - x₀ := ZMod.natCast_zmod_val _
              have hm2 : (m2 : ZMod q) = u₂ - x₁ := ZMod.natCast_zmod_val _
              have h3 : edgePerm ((colTransAt (q := q) v₁) ^ m1)
                  (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                    (edgePerm (scaleXY 1 dv) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩)) ∈ A := by
                rw [← hA_ct_pow v₁ m1]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
              have h4 : edgePerm ((colTransAt (q := q) v₂) ^ m2)
                  (edgePerm ((colTransAt (q := q) v₁) ^ m1)
                    (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                      (edgePerm (scaleXY 1 dv) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩))) ∈ A := by
                rw [← hA_ct_pow v₂ m2]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
              have heq : edgePerm ((colTransAt (q := q) v₂) ^ m2)
                  (edgePerm ((colTransAt (q := q) v₁) ^ m1)
                    (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
                      (edgePerm (scaleXY 1 dv) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩))) =
                  ⟨s((u₁, v₁), (u₂, v₂)), hs₂⟩ := by
                apply Subtype.ext
                simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk, Units.val_one, one_mul,
                  rowShift_pow_iter, mul_one, hvy1, hvy2, colTransAt_iter, ↓reduceIte,
                  hnev, Ne.symm hnev, hm1, hm2, add_sub_cancel]
              rwa [heq] at h4
          have hle := hB_le_O23 A (Finset.mem_univ _) hsub23
          have hlt := hΔ_card_lt A hA_mem.1
          omega
  have hG1_0 : G1d 0 = {[]} := by
    ext L
    simp only [G1d, Fd, Finset.mem_filter, hSd1_spec, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hlen⟩, _⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl; exact ⟨⟨⟨hK1_nil, rfl⟩, rfl⟩, fun _ => rfl⟩
  have hsum_one : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G1d d).card : ℤ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [hG1_0]; simp
    · intro d _ hd0
      rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨m, rfl⟩
      rw [hG1_empty m]; simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
  rw [hsum_one] at htwo_dvd
  omega

/-! #### Step 3: Contradiction via `G₃ = AGL(1, q) × AGL(1, r)` -/

private lemma g3_fermat_face_class {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hq_odd : Odd q) (hr_odd : Odd r) (hr3 : 3 ≤ r) (hq5 : 5 ≤ q)
    {Δ : Finset (Finset (Edge (ZMod q × ZMod r)))}
    (hΔ_card_lt : ∀ A ∈ Δ, A.card < q * r * (q + r - 2) / 2)
    {A : Finset (Edge (ZMod q × ZMod r))} (hAΔ : A ∈ Δ) (hAne : A.Nonempty)
    (hA_cs : ∀ m : ℕ, actFace (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ m)) A = A)
    (hA_rs : ∀ m : ℕ, actFace (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ m)) A = A)
    (hA_sc : ∀ (c : (ZMod q)ˣ) (d : (ZMod r)ˣ), actFace (edgePerm (scaleXY c d)) A = A) :
    A = E_col (ZMod q) (ZMod r) ∨ A = E_row (ZMod q) (ZMod r) := by
  have h_col : (∃ e ∈ A, isCol e) → E_col (ZMod q) (ZMod r) ⊆ A := by
    rintro ⟨⟨s₀, hs₀⟩, he₀, hc₀⟩
    induction s₀ using Sym2.ind with
    | _ u v =>
      rcases u with ⟨x₀, y₀⟩
      rcases v with ⟨x₁, y₁⟩
      change y₀ = y₁ at hc₀; subst hc₀
      have hne₀ : x₀ ≠ x₁ := fun h => Sym2.mk_isDiag_iff.not.mp hs₀ (Prod.ext h rfl)
      have hsub₀ : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hne₀
      intro e₁ he₁
      have hc₁ := (Finset.mem_filter.mp he₁).2
      rcases e₁ with ⟨s₁, hs₁⟩
      induction s₁ using Sym2.ind with
      | _ u' v' =>
        rcases u' with ⟨a₁, b₁⟩
        rcases v' with ⟨a₂, b₂⟩
        change b₁ = b₂ at hc₁; subst hc₁
        have hne₁ : a₁ ≠ a₂ := fun h => Sym2.mk_isDiag_iff.not.mp hs₁ (Prod.ext h rfl)
        have hsub₁ : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne₁
        let c : (ZMod q)ˣ := Units.mk0 ((a₁ - a₂) * (x₀ - x₁)⁻¹)
          (mul_ne_zero hsub₁ (inv_ne_zero hsub₀))
        have h1 : edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩ ∈ A := by
          rw [← hA_sc c 1]; exact Finset.mem_map.mpr ⟨_, he₀, rfl⟩
        let tx : ZMod q := a₁ - (c : ZMod q) * x₀
        let mx : ℕ := tx.val
        have hmx : (mx : ZMod q) = tx := ZMod.natCast_zmod_val tx
        have hcx : (c : ZMod q) * x₀ + (mx : ZMod q) = a₁ := by simp [hmx, tx]
        have hcy : (c : ZMod q) * x₁ + (mx : ZMod q) = a₂ := by
          simp only [hmx, tx, c, Units.val_mk0]
          have : (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₁ + (a₁ - (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₀) =
              a₁ - (a₁ - a₂) * ((x₀ - x₁) * (x₀ - x₁)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hsub₀, mul_one, sub_sub_cancel]
        have h2 : edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
            (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩) ∈ A := by
          rw [← hA_cs mx]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        let my : ℕ := (b₁ - y₀).val
        have hmy : (my : ZMod r) = b₁ - y₀ := ZMod.natCast_zmod_val _
        have h3 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
            (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
              (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩)) ∈ A := by
          rw [← hA_rs my]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        have heq : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
            (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
              (edgePerm (scaleXY c 1) ⟨s((x₀, y₀), (x₁, y₀)), hs₀⟩)) =
            ⟨s((a₁, b₁), (a₂, b₁)), hs₁⟩ := by
          apply Subtype.ext
          simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk, Units.val_one, one_mul,
            colShift_pow_iter, rowShift_pow_iter, mul_one, hcx, hcy, hmy, add_sub_cancel]
        rwa [heq] at h3
  have h_row : (∃ e ∈ A, isRow e) → E_row (ZMod q) (ZMod r) ⊆ A := by
    rintro ⟨⟨s₀, hs₀⟩, he₀, hr₀⟩
    induction s₀ using Sym2.ind with
    | _ u v =>
      rcases u with ⟨x₀, y₀⟩
      rcases v with ⟨x₁, y₁⟩
      change x₀ = x₁ at hr₀; subst hr₀
      have hne₀ : y₀ ≠ y₁ := fun h => Sym2.mk_isDiag_iff.not.mp hs₀ (Prod.ext rfl h)
      have hsub₀ : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hne₀
      intro e₁ he₁
      have hr₁ := (Finset.mem_filter.mp he₁).2
      rcases e₁ with ⟨s₁, hs₁⟩
      induction s₁ using Sym2.ind with
      | _ u' v' =>
        rcases u' with ⟨a₁, b₁⟩
        rcases v' with ⟨a₂, b₂⟩
        change a₁ = a₂ at hr₁; subst hr₁
        have hne₁ : b₁ ≠ b₂ := fun h => Sym2.mk_isDiag_iff.not.mp hs₁ (Prod.ext rfl h)
        have hsub₁ : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne₁
        let d : (ZMod r)ˣ := Units.mk0 ((b₁ - b₂) * (y₀ - y₁)⁻¹)
          (mul_ne_zero hsub₁ (inv_ne_zero hsub₀))
        have h1 : edgePerm (scaleXY 1 d) ⟨s((x₀, y₀), (x₀, y₁)), hs₀⟩ ∈ A := by
          rw [← hA_sc 1 d]; exact Finset.mem_map.mpr ⟨_, he₀, rfl⟩
        let ty : ZMod r := b₁ - (d : ZMod r) * y₀
        let my : ℕ := ty.val
        have hmy : (my : ZMod r) = ty := ZMod.natCast_zmod_val ty
        have hcy1 : (d : ZMod r) * y₀ + (my : ZMod r) = b₁ := by simp [hmy, ty]
        have hcy2 : (d : ZMod r) * y₁ + (my : ZMod r) = b₂ := by
          simp only [hmy, ty, d, Units.val_mk0]
          have : (b₁ - b₂) * (y₀ - y₁)⁻¹ * y₁ + (b₁ - (b₁ - b₂) * (y₀ - y₁)⁻¹ * y₀) =
              b₁ - (b₁ - b₂) * ((y₀ - y₁) * (y₀ - y₁)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hsub₀, mul_one, sub_sub_cancel]
        have h2 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
            (edgePerm (scaleXY 1 d) ⟨s((x₀, y₀), (x₀, y₁)), hs₀⟩) ∈ A := by
          rw [← hA_rs my]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        let mx : ℕ := (a₁ - x₀).val
        have hmx : (mx : ZMod q) = a₁ - x₀ := ZMod.natCast_zmod_val _
        have h3 : edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
            (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
              (edgePerm (scaleXY 1 d) ⟨s((x₀, y₀), (x₀, y₁)), hs₀⟩)) ∈ A := by
          rw [← hA_cs mx]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        have heq : edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
            (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
              (edgePerm (scaleXY 1 d) ⟨s((x₀, y₀), (x₀, y₁)), hs₀⟩)) =
            ⟨s((a₁, b₁), (a₁, b₂)), hs₁⟩ := by
          apply Subtype.ext
          simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk, Units.val_one, one_mul,
            rowShift_pow_iter, colShift_pow_iter, mul_one, hcy1, hcy2, hmx, add_sub_cancel]
        rwa [heq] at h3
  have h_diag : (∃ e ∈ A, isDiagEdge e) → E_diag (ZMod q) (ZMod r) ⊆ A := by
    rintro ⟨⟨s₀, hs₀⟩, he₀, hnc₀, hnr₀⟩
    induction s₀ using Sym2.ind with
    | _ u v =>
      rcases u with ⟨x₀, y₀⟩
      rcases v with ⟨x₁, y₁⟩
      have hnex₀ : x₀ ≠ x₁ := hnr₀
      have hney₀ : y₀ ≠ y₁ := hnc₀
      have hsubx₀ : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hnex₀
      have hsuby₀ : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hney₀
      intro e₁ he₁
      rcases (Finset.mem_filter.mp he₁).2 with ⟨hnc₁, hnr₁⟩
      rcases e₁ with ⟨s₁, hs₁⟩
      induction s₁ using Sym2.ind with
      | _ u' v' =>
        rcases u' with ⟨a₁, b₁⟩
        rcases v' with ⟨a₂, b₂⟩
        have hnex₁ : a₁ ≠ a₂ := hnr₁
        have hney₁ : b₁ ≠ b₂ := hnc₁
        have hsubx₁ : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hnex₁
        have hsuby₁ : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hney₁
        let c : (ZMod q)ˣ := Units.mk0 ((a₁ - a₂) * (x₀ - x₁)⁻¹)
          (mul_ne_zero hsubx₁ (inv_ne_zero hsubx₀))
        let d : (ZMod r)ˣ := Units.mk0 ((b₁ - b₂) * (y₀ - y₁)⁻¹)
          (mul_ne_zero hsuby₁ (inv_ne_zero hsuby₀))
        have h1 : edgePerm (scaleXY c d) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩ ∈ A := by
          rw [← hA_sc c d]; exact Finset.mem_map.mpr ⟨_, he₀, rfl⟩
        let tx : ZMod q := a₁ - (c : ZMod q) * x₀
        let mx : ℕ := tx.val
        have hmx : (mx : ZMod q) = tx := ZMod.natCast_zmod_val tx
        have hcx1 : (c : ZMod q) * x₀ + (mx : ZMod q) = a₁ := by simp [hmx, tx]
        have hcx2 : (c : ZMod q) * x₁ + (mx : ZMod q) = a₂ := by
          simp only [hmx, tx, c, Units.val_mk0]
          have : (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₁ + (a₁ - (a₁ - a₂) * (x₀ - x₁)⁻¹ * x₀) =
              a₁ - (a₁ - a₂) * ((x₀ - x₁) * (x₀ - x₁)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hsubx₀, mul_one, sub_sub_cancel]
        let ty : ZMod r := b₁ - (d : ZMod r) * y₀
        let my : ℕ := ty.val
        have hmy : (my : ZMod r) = ty := ZMod.natCast_zmod_val ty
        have hcy1 : (d : ZMod r) * y₀ + (my : ZMod r) = b₁ := by simp [hmy, ty]
        have hcy2 : (d : ZMod r) * y₁ + (my : ZMod r) = b₂ := by
          simp only [hmy, ty, d, Units.val_mk0]
          have : (b₁ - b₂) * (y₀ - y₁)⁻¹ * y₁ + (b₁ - (b₁ - b₂) * (y₀ - y₁)⁻¹ * y₀) =
              b₁ - (b₁ - b₂) * ((y₀ - y₁) * (y₀ - y₁)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hsuby₀, mul_one, sub_sub_cancel]
        have h2 : edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
            (edgePerm (scaleXY c d) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩) ∈ A := by
          rw [← hA_cs mx]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        have h3 : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
            (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
              (edgePerm (scaleXY c d) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩)) ∈ A := by
          rw [← hA_rs my]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        have heq : edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ my)
            (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ mx)
              (edgePerm (scaleXY c d) ⟨s((x₀, y₀), (x₁, y₁)), hs₀⟩)) =
            ⟨s((a₁, b₁), (a₂, b₂)), hs₁⟩ := by
          apply Subtype.ext
          simp only [edgePerm, Equiv.coe_fn_mk, scaleXY, Sym2.map_mk,
            colShift_pow_iter, rowShift_pow_iter, mul_one, hcx1, hcx2, hcy1, hcy2]
        rwa [heq] at h3
  rcases fermat_card_bounds hq_odd hr_odd hr3 (by omega) with ⟨hcr_sum, hdiag_eq, hdiag_ge⟩
  have hcard_col : (E_col (ZMod q) (ZMod r)).card = r * q.choose 2 := by
    rw [card_E_col, ZMod.card, ZMod.card]
  have hcard_row : (E_row (ZMod q) (ZMod r)).card = q * r.choose 2 := by
    rw [card_E_row, ZMod.card, ZMod.card]
  have hcard_diag : (E_diag (ZMod q) (ZMod r)).card = q * r * (q - 1) * (r - 1) / 2 := by
    have hsum := card_E_diag (ZMod q) (ZMod r)
    rw [ZMod.card, ZMod.card, hcard_col, hcard_row] at hsum
    omega
  have hno_diag : ¬ ∃ e ∈ A, isDiagEdge e := by
    intro hd
    have hle := Finset.card_le_card (h_diag hd)
    rw [hcard_diag] at hle
    have hge := hdiag_ge (Or.inl hq5)
    have hlt := hΔ_card_lt A hAΔ
    omega
  have hno_both : ¬ ((∃ e ∈ A, isCol e) ∧ (∃ e ∈ A, isRow e)) := by
    rintro ⟨hc, hr⟩
    have hsub : E_col (ZMod q) (ZMod r) ∪ E_row (ZMod q) (ZMod r) ⊆ A :=
      Finset.union_subset (h_col hc) (h_row hr)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (disj_E_col_row _ _), hcard_col, hcard_row, hcr_sum] at hle
    have hlt := hΔ_card_lt A hAΔ
    omega
  have hpart : ∀ e : Edge (ZMod q × ZMod r), isCol e ∨ isRow e ∨ isDiagEdge e := by
    intro e
    have hmem : e ∈ E_col (ZMod q) (ZMod r) ∪ (E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r)) := by
      rw [union_E_col_row_diag]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with hc | hrd
    · exact Or.inl (Finset.mem_filter.mp hc).2
    · rcases Finset.mem_union.mp hrd with hr | hd
      · exact Or.inr (Or.inl (Finset.mem_filter.mp hr).2)
      · exact Or.inr (Or.inr (Finset.mem_filter.mp hd).2)
  rcases hAne with ⟨e₀, he₀⟩
  rcases hpart e₀ with hc₀ | hr₀ | hd₀
  · left
    refine Finset.Subset.antisymm ?_ (h_col ⟨e₀, he₀, hc₀⟩)
    intro y hy
    rcases hpart y with hcy | hry | hdy
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩
    · exact absurd ⟨⟨e₀, he₀, hc₀⟩, ⟨y, hy, hry⟩⟩ hno_both
    · exact absurd ⟨y, hy, hdy⟩ hno_diag
  · right
    refine Finset.Subset.antisymm ?_ (h_row ⟨e₀, he₀, hr₀⟩)
    intro y hy
    rcases hpart y with hcy | hry | hdy
    · exact absurd ⟨⟨y, hy, hcy⟩, ⟨e₀, he₀, hr₀⟩⟩ hno_both
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry⟩
    · exact absurd ⟨y, hy, hdy⟩ hno_diag
  · exact absurd ⟨e₀, he₀, hd₀⟩ hno_diag

private lemma step3_fermat_contradiction {q r a b : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hq_odd : Odd q) (hr_odd : Odd r) (hr3 : 3 ≤ r) (hq5 : 5 ≤ q)
    (hqa : q - 1 = 2 ^ a) (hrb : r - 1 = 2 ^ b)
    {Δ : Finset (Finset (Edge (ZMod q × ZMod r)))}
    (hΔ_card_lt : ∀ A ∈ Δ, A.card < q * r * (q + r - 2) / 2)
    (hperm_pres_sd : ∀ σ : Equiv.Perm (ZMod q × ZMod r), ∀ L,
      L ∈ sd Δ ↔ actList (edgePerm σ) L ∈ sd Δ)
    (hsd_bdd : ∀ L ∈ sd Δ, L.length ≤ Fintype.card (Edge (ZMod q × ZMod r)))
    (hAc_q : Acyclic (ZMod q) (sd Δ))
    (hEc_mem : E_col (ZMod q) (ZMod r) ∈ Δ)
    (hEr_mem : E_row (ZMod q) (ZMod r) ∈ Δ) :
    False := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have hcs_pow : (edgePerm (colShift (r := r) (1 : ZMod q))) ^ q = 1 := by
    rw [← edgePerm_pow]
    have hq1 : (colShift (r := r) (1 : ZMod q)) ^ q = 1 := by
      ext ⟨x, y⟩
      · have h := congrArg Prod.fst (colShift_pow_iter (r := r) (1 : ZMod q) q x y)
        simpa using h
      · have h := congrArg Prod.snd (colShift_pow_iter (r := r) (1 : ZMod q) q x y)
        simpa using h
    rw [hq1, edgePerm_one]
  let K3 : Set (List (Finset (Edge (ZMod q × ZMod r)))) :=
    { L ∈ sd Δ | actList (edgePerm (colShift (r := r) (1 : ZMod q))) L = L }
  have hAc_K3 : Acyclic (ZMod q) K3 :=
    acyclic_fixed_of_order_p (isSubcomplex_sd Δ) hsd_bdd hcs_pow (hperm_pres_sd (colShift 1)) hAc_q
  have hK3_sub : IsSubcomplex K3 := fun L hL i hi =>
    ⟨isSubcomplex_sd Δ L hL.1 i hi, by rw [← actList_eraseIdx, hL.2]⟩
  have hK3_nil : [] ∈ K3 := ⟨nil_mem_sd Δ, rfl⟩
  let N := Fintype.card (Edge (ZMod q × ZMod r))
  have hK3_bdd : ∀ L ∈ K3, L.length ≤ N := fun L hL => hsd_bdd L hL.1
  let Sd3 : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := sliceOf K3
  have hSd3_spec : ∀ d L, L ∈ Sd3 d ↔ L ∈ K3 ∧ L.length = d := sliceOf_spec K3
  rcases exact_rat_of_acyclic_zmod hK3_sub Sd3 hSd3_spec hAc_K3 with ⟨hsurj3, hexact3⟩
  have hcs_rs_comm : ∀ t : ZMod r, colShift (r := r) (1 : ZMod q) * rowShift (q := q) t =
      rowShift (q := q) t * colShift (r := r) (1 : ZMod q) := by
    intro t; ext ⟨x, y⟩ <;> simp [colShift, rowShift]
  have hK3_rs : ∀ L, L ∈ K3 ↔ actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L ∈ K3 := by
    have hdir : ∀ t : ZMod r, ∀ L ∈ K3, actList (edgePerm (rowShift (q := q) t)) L ∈ K3 := by
      intro t L hL
      refine ⟨(hperm_pres_sd (rowShift t) L).mp hL.1, ?_⟩
      rw [← actList_mul, ← edgePerm_mul, hcs_rs_comm t, edgePerm_mul, actList_mul, hL.2]
    intro L
    refine ⟨hdir 1 L, fun h => ?_⟩
    have h1 := hdir (-1) _ h
    have hmul : rowShift (q := q) (-1 : ZMod r) * rowShift (q := q) (1 : ZMod r) = 1 := by
      ext ⟨x, y⟩ <;> simp [rowShift]
    rw [← actList_mul, ← edgePerm_mul, hmul, edgePerm_one, actList_one] at h1
    exact h1
  have hsum_rs :=
    hopf_trace_sum_int_eq_zero hK3_sub hK3_bdd Sd3 hSd3_spec
      (edgePerm (rowShift (q := q) (1 : ZMod r))) hK3_rs hsurj3 hexact3
  rcases IsCyclic.exists_generator (α := (ZMod q)ˣ) with ⟨α, hα⟩
  rcases IsCyclic.exists_generator (α := (ZMod r)ˣ) with ⟨β, hβ⟩
  have hα_pow : α ^ (2 ^ a) = 1 := units_pow_card_eq_one hqa α
  have hβ_pow : β ^ (2 ^ b) = 1 := units_pow_card_eq_one hrb β
  let Tgrp := ZMod (2 ^ a) × ZMod (2 ^ b)
  let scPerm : Tgrp → Equiv.Perm (ZMod q × ZMod r) := fun u =>
    scaleXY (α ^ u.1.val) (β ^ u.2.val)
  have hsc0 : scPerm (0, 0) = 1 := by simp [scPerm, scaleXY_one]
  have hsc_add : ∀ u v : Tgrp, scPerm (u + v) = scPerm u * scPerm v := by
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    change scaleXY (α ^ (u₁ + v₁).val) (β ^ (u₂ + v₂).val) =
      scaleXY (α ^ u₁.val) (β ^ u₂.val) * scaleXY (α ^ v₁.val) (β ^ v₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_of_pow_eq_one hα_pow,
      pow_mod_eq_of_pow_eq_one hβ_pow, pow_add, pow_add, scaleXY_mul]
  let actT : Tgrp → Equiv.Perm (List (Finset (Edge (ZMod q × ZMod r)))) := fun u =>
    { toFun := actList (edgePerm (scPerm u))
      invFun := actList (edgePerm (scPerm (-u)))
      left_inv := fun L => by
        rw [← actList_mul, ← edgePerm_mul, ← hsc_add, neg_add_cancel,
          show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one]
      right_inv := fun L => by
        rw [← actList_mul, ← edgePerm_mul, ← hsc_add, add_neg_cancel,
          show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one] }
  have hactT0 : actT 0 = 1 := by
    ext L; simp [actT, show (0 : Tgrp) = (0, 0) from rfl, hsc0, edgePerm_one, actList_one]
  have hactT_add : ∀ u v : Tgrp, actT (u + v) = actT u * actT v := by
    intro u v; ext L; simp [actT, hsc_add, edgePerm_mul, actList_mul]
  have hscale_pres : ∀ (c : (ZMod q)ˣ) (d : (ZMod r)ˣ) (L : List (Finset (Edge (ZMod q × ZMod r)))),
      L ∈ K3 → actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L = L →
      actList (edgePerm (scaleXY c d)) L ∈ K3 ∧
        actList (edgePerm (rowShift (q := q) (1 : ZMod r))) (actList (edgePerm (scaleXY c d)) L) =
          actList (edgePerm (scaleXY c d)) L := by
    intro c d L hLK hLrs
    have hcs_p : ∀ m : ℕ, actList (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ m)) L = L := by
      intro m
      induction m with
      | zero => simp [edgePerm_one, actList_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actList_mul, ih, hLK.2]
    have hrs_p : ∀ m : ℕ, actList (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ m)) L = L := by
      intro m
      induction m with
      | zero => simp [edgePerm_one, actList_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actList_mul, ih, hLrs]
    constructor
    · refine ⟨(hperm_pres_sd (scaleXY c d) L).mp hLK.1, ?_⟩
      let m : ℕ := ((c⁻¹ : (ZMod q)ˣ) : ZMod q).val
      have hm : (m : ZMod q) = ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      have hcomm : colShift (r := r) (1 : ZMod q) * scaleXY c d =
          scaleXY c d * (colShift (r := r) (1 : ZMod q)) ^ m := by
        ext ⟨x, y⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, colShift_pow_iter]
          simp only [colShift, scaleXY, Equiv.coe_fn_mk, hm, mul_one]
          rw [mul_add, Units.mul_inv]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, colShift_pow_iter]
          simp only [colShift, scaleXY, Equiv.coe_fn_mk]
      rw [← actList_mul, ← edgePerm_mul, hcomm, edgePerm_mul, actList_mul, hcs_p]
    · let m : ℕ := ((d⁻¹ : (ZMod r)ˣ) : ZMod r).val
      have hm : (m : ZMod r) = ((d⁻¹ : (ZMod r)ˣ) : ZMod r) := ZMod.natCast_zmod_val _
      have hcomm : rowShift (q := q) (1 : ZMod r) * scaleXY c d =
          scaleXY c d * (rowShift (q := q) (1 : ZMod r)) ^ m := by
        ext ⟨x, y⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rowShift_pow_iter]
          simp only [rowShift, scaleXY, Equiv.coe_fn_mk]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rowShift_pow_iter]
          simp only [rowShift, scaleXY, Equiv.coe_fn_mk, hm, mul_one]
          rw [mul_add, Units.mul_inv]
      rw [← actList_mul, ← edgePerm_mul, hcomm, edgePerm_mul, actList_mul, hrs_p]
  let Fd : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := fun d =>
    (Sd3 d).filter (fun L => actList (edgePerm (rowShift (q := q) (1 : ZMod r))) L = L)
  have hFd_pres : ∀ d (u : Tgrp) L, L ∈ Fd d ↔ actT u L ∈ Fd d := by
    have hdir : ∀ d (u : Tgrp) L, L ∈ Fd d → actT u L ∈ Fd d := by
      intro d u L hL
      rcases Finset.mem_filter.mp hL with ⟨hSd, hLrs⟩
      rcases (hSd3_spec d L).mp hSd with ⟨hLK, hlen⟩
      rcases hscale_pres (α ^ u.1.val) (β ^ u.2.val) L hLK hLrs with ⟨hK', hrs'⟩
      exact Finset.mem_filter.mpr ⟨(hSd3_spec d _).mpr ⟨hK', actList_length _ L ▸ hlen⟩, hrs'⟩
    intro d u L
    refine ⟨hdir d u L, fun h => ?_⟩
    have h1 := hdir d (-u) _ h
    have hinv : actT (-u) (actT u L) = L := by
      rw [← Equiv.Perm.mul_apply, ← hactT_add, neg_add_cancel, hactT0, Equiv.Perm.one_apply]
    rwa [hinv] at h1
  have hcardT : Fintype.card Tgrp = 2 ^ (a + b) := by
    simp [Tgrp, Fintype.card_prod, ZMod.card, pow_add]
  have hFd_sum : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((Fd d).card : ℤ)) = 0 := by
    rw [← hsum_rs]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 3
    ext L
    simp [Fd]
  let G3d : ℕ → Finset (List (Finset (Edge (ZMod q × ZMod r)))) := fun d =>
    (Fd d).filter (fun L => ∀ u : Tgrp, actT u L = L)
  have htwo_dvd : (2 : ℤ) ∣ ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G3d d).card : ℤ) := by
    have hdiff : (2 : ℤ) ∣ (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((Fd d).card : ℤ)) -
        (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G3d d).card : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun d _ => ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (p_dvd_sub_fixed_of_add_action Nat.prime_two hcardT (Fd d) actT
        hactT0 hactT_add (hFd_pres d)) _
    rw [hFd_sum, zero_sub, dvd_neg] at hdiff
    exact hdiff
  -- `E_col` and `E_row` are nonempty, disjoint, and `G₃`-invariant
  have hEc_ne : (E_col (ZMod q) (ZMod r)).Nonempty := by
    rw [← Finset.card_pos, card_E_col, ZMod.card, ZMod.card]
    have hq2 : 1 ≤ q.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 ≤ q * (q - 1) := by
        have h1 : 1 ≤ q - 1 := by omega
        nlinarith
      omega
    exact Nat.mul_pos (by omega) hq2
  have hEr_ne : (E_row (ZMod q) (ZMod r)).Nonempty := by
    rw [← Finset.card_pos, card_E_row, ZMod.card, ZMod.card]
    have hr2 : 1 ≤ r.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 ≤ r * (r - 1) := by
        have h1 : 1 ≤ r - 1 := by omega
        nlinarith
      omega
    exact Nat.mul_pos (by omega) hr2
  have hEc_ne_Er : E_col (ZMod q) (ZMod r) ≠ E_row (ZMod q) (ZMod r) := by
    intro heq
    rcases hEc_ne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp (disj_E_col_row _ _) hx (heq ▸ hx)
  have hEc_inv : ∀ π : Equiv.Perm (ZMod q × ZMod r),
      (∀ x, isCol x ↔ isCol (edgePerm π x)) →
      actFace (edgePerm π) (E_col (ZMod q) (ZMod r)) = E_col (ZMod q) (ZMod r) := by
    intro π hπ
    ext x
    simp only [actFace, E_col, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hπ y).mp hy
    · intro hx
      refine ⟨(edgePerm π).symm x, ?_, Equiv.apply_symm_apply _ _⟩
      rw [hπ, Equiv.apply_symm_apply]; exact hx
  have hEr_inv : ∀ π : Equiv.Perm (ZMod q × ZMod r),
      (∀ x, isRow x ↔ isRow (edgePerm π x)) →
      actFace (edgePerm π) (E_row (ZMod q) (ZMod r)) = E_row (ZMod q) (ZMod r) := by
    intro π hπ
    ext x
    simp only [actFace, E_row, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hπ y).mp hy
    · intro hx
      refine ⟨(edgePerm π).symm x, ?_, Equiv.apply_symm_apply _ _⟩
      rw [hπ, Equiv.apply_symm_apply]; exact hx
  have hEc_G3 : ([E_col (ZMod q) (ZMod r)] : List (Finset (Edge (ZMod q × ZMod r)))) ∈ G3d 1 := by
    have hcs : actFace (edgePerm (colShift (r := r) (1 : ZMod q))) (E_col (ZMod q) (ZMod r)) =
        E_col (ZMod q) (ZMod r) :=
      hEc_inv _ fun ⟨s, hs⟩ => by induction s using Sym2.ind with | _ u v => simp [isCol, edgePerm, colShift]
    have hrs : actFace (edgePerm (rowShift (q := q) (1 : ZMod r))) (E_col (ZMod q) (ZMod r)) =
        E_col (ZMod q) (ZMod r) :=
      hEc_inv _ fun ⟨s, hs⟩ => by induction s using Sym2.ind with | _ u v => simp [isCol, edgePerm, rowShift]
    have hsc : ∀ u : Tgrp, actFace (edgePerm (scPerm u)) (E_col (ZMod q) (ZMod r)) =
        E_col (ZMod q) (ZMod r) := fun u =>
      hEc_inv _ fun ⟨s, hs⟩ => by
        induction s using Sym2.ind with
        | _ x y => simp [isCol, edgePerm, scPerm, scaleXY]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hSd3_spec 1 _).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ?_⟩, ?_⟩
    · exact List.pairwise_singleton _ _
    · intro A hA; rw [List.mem_singleton.mp hA]; exact ⟨hEc_mem, hEc_ne⟩
    · simp [actList, hcs]
    · simp [actList, hrs]
    · intro u; simp [actT, actList, hsc u]
  have hEr_G3 : ([E_row (ZMod q) (ZMod r)] : List (Finset (Edge (ZMod q × ZMod r)))) ∈ G3d 1 := by
    have hcs : actFace (edgePerm (colShift (r := r) (1 : ZMod q))) (E_row (ZMod q) (ZMod r)) =
        E_row (ZMod q) (ZMod r) :=
      hEr_inv _ fun ⟨s, hs⟩ => by induction s using Sym2.ind with | _ u v => simp [isRow, edgePerm, colShift]
    have hrs : actFace (edgePerm (rowShift (q := q) (1 : ZMod r))) (E_row (ZMod q) (ZMod r)) =
        E_row (ZMod q) (ZMod r) :=
      hEr_inv _ fun ⟨s, hs⟩ => by induction s using Sym2.ind with | _ u v => simp [isRow, edgePerm, rowShift]
    have hsc : ∀ u : Tgrp, actFace (edgePerm (scPerm u)) (E_row (ZMod q) (ZMod r)) =
        E_row (ZMod q) (ZMod r) := fun u =>
      hEr_inv _ fun ⟨s, hs⟩ => by
        induction s using Sym2.ind with
        | _ x y => simp [isRow, edgePerm, scPerm, scaleXY]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hSd3_spec 1 _).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ?_⟩, ?_⟩
    · exact List.pairwise_singleton _ _
    · intro A hA; rw [List.mem_singleton.mp hA]; exact ⟨hEr_mem, hEr_ne⟩
    · simp [actList, hcs]
    · simp [actList, hrs]
    · intro u; simp [actT, actList, hsc u]
  -- Helper lifting face invariance from generators to `g3_fermat_face_class`
  have hface_lift : ∀ A : Finset (Edge (ZMod q × ZMod r)),
      A ∈ Δ → A.Nonempty →
      actFace (edgePerm (colShift (r := r) (1 : ZMod q))) A = A →
      actFace (edgePerm (rowShift (q := q) (1 : ZMod r))) A = A →
      (∀ u : Tgrp, actFace (edgePerm (scPerm u)) A = A) →
      A = E_col (ZMod q) (ZMod r) ∨ A = E_row (ZMod q) (ZMod r) := by
    intro A hAΔ hAne hAcs hArs hAsc
    have hcs_p : ∀ m : ℕ, actFace (edgePerm ((colShift (r := r) (1 : ZMod q)) ^ m)) A = A := by
      intro m
      induction m with
      | zero => simp [edgePerm_one, actFace_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actFace_mul, ih, hAcs]
    have hrs_p : ∀ m : ℕ, actFace (edgePerm ((rowShift (q := q) (1 : ZMod r)) ^ m)) A = A := by
      intro m
      induction m with
      | zero => simp [edgePerm_one, actFace_one]
      | succ m ih => rw [pow_succ', edgePerm_mul, actFace_mul, ih, hArs]
    have hsc_all : ∀ (c : (ZMod q)ˣ) (d : (ZMod r)ˣ), actFace (edgePerm (scaleXY c d)) A = A := by
      intro c d
      rcases exists_pow_eq_of_gen_units α hα c with ⟨m₁, rfl⟩
      rcases exists_pow_eq_of_gen_units β hβ d with ⟨m₂, rfl⟩
      have h1 := hAsc ((m₁ : ZMod (2 ^ a)), (m₂ : ZMod (2 ^ b)))
      have heq : scPerm ((m₁ : ZMod (2 ^ a)), (m₂ : ZMod (2 ^ b))) = scaleXY (α ^ m₁) (β ^ m₂) := by
        simp only [scPerm, ZMod.val_natCast]
        rw [pow_mod_eq_of_pow_eq_one hα_pow, pow_mod_eq_of_pow_eq_one hβ_pow]
      rwa [heq] at h1
    exact g3_fermat_face_class hq_odd hr_odd hr3 hq5 hΔ_card_lt hAΔ hAne hcs_p hrs_p hsc_all
  have hG3_0 : G3d 0 = {[]} := by
    ext L
    simp only [G3d, Fd, Finset.mem_filter, hSd3_spec, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hlen⟩, _⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl; exact ⟨⟨⟨hK3_nil, rfl⟩, rfl⟩, fun _ => rfl⟩
  have hG3_1 : G3d 1 = {[E_col (ZMod q) (ZMod r)], [E_row (ZMod q) (ZMod r)]} := by
    ext L
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hL
      rcases Finset.mem_filter.mp hL with ⟨hF, hTfix⟩
      rcases Finset.mem_filter.mp hF with ⟨hSd, hLrs⟩
      rcases (hSd3_spec 1 L).mp hSd with ⟨hLK, hlen⟩
      rcases List.length_eq_one_iff.mp hlen with ⟨A, rfl⟩
      have hA_mem := hLK.1.2 A (by simp)
      have hAcs : actFace (edgePerm (colShift (r := r) (1 : ZMod q))) A = A := by
        simpa [actList] using hLK.2
      have hArs : actFace (edgePerm (rowShift (q := q) (1 : ZMod r))) A = A := by
        simpa [actList] using hLrs
      have hAsc : ∀ u : Tgrp, actFace (edgePerm (scPerm u)) A = A := fun u => by
        simpa [actT, actList] using hTfix u
      rcases hface_lift A hA_mem.1 hA_mem.2 hAcs hArs hAsc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hEc_G3
      · exact hEr_G3
  have hG3_ge2 : ∀ d : ℕ, G3d (d + 2) = ∅ := by
    intro d
    ext L
    simp only [Finset.notMem_empty, iff_false]
    intro hL
    rcases Finset.mem_filter.mp hL with ⟨hF, hTfix⟩
    rcases Finset.mem_filter.mp hF with ⟨hSd, hLrs⟩
    rcases (hSd3_spec (d + 2) L).mp hSd with ⟨hLK, hlen⟩
    cases L with
    | nil => simp at hlen
    | cons A rest =>
      cases rest with
      | nil => simp at hlen
      | cons B tail =>
        have hAB : A ⊂ B := (List.pairwise_cons.mp hLK.1.1).1 B (by simp)
        have hA_mem := hLK.1.2 A (by simp)
        have hB_mem := hLK.1.2 B (by simp)
        have hAcs := (List.cons.inj hLK.2).1
        have hBcs := (List.cons.inj (List.cons.inj hLK.2).2).1
        have hArs := (List.cons.inj hLrs).1
        have hBrs := (List.cons.inj (List.cons.inj hLrs).2).1
        have hAsc : ∀ u : Tgrp, actFace (edgePerm (scPerm u)) A = A := fun u =>
          (List.cons.inj (hTfix u)).1
        have hBsc : ∀ u : Tgrp, actFace (edgePerm (scPerm u)) B = B := fun u =>
          (List.cons.inj (List.cons.inj (hTfix u)).2).1
        rcases hface_lift A hA_mem.1 hA_mem.2 hAcs hArs hAsc with rfl | rfl <;>
          rcases hface_lift B hB_mem.1 hB_mem.2 hBcs hBrs hBsc with rfl | rfl
        · exact hAB.ne rfl
        · rcases hEc_ne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp (disj_E_col_row _ _) hx (hAB.subset hx)
        · rcases hEr_ne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp (disj_E_col_row _ _) (hAB.subset hx) hx
        · exact hAB.ne rfl
  have hN_ge1 : 1 ≤ N := by
    have h1 : N = (q * r).choose 2 := by
      dsimp only [N]
      rw [card_edge_eq_choose_two, Fintype.card_prod, ZMod.card, ZMod.card]
    have h2 : 1 ≤ (q * r).choose 2 := by
      rw [Nat.choose_two_right]
      have hpos1 : 2 ≤ q * r := by nlinarith
      have hpos2 : 1 ≤ q * r - 1 := by omega
      have : 2 ≤ q * r * (q * r - 1) := by nlinarith
      omega
    omega
  have hsum_G3 : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ d * ((G3d d).card : ℤ)) = -1 := by
    have hsplit : Finset.range (N + 1) = {0, 1} ∪ (Finset.range (N + 1) \ {0, 1}) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.mem_range]
      omega
    have hdisj_s : Disjoint ({0, 1} : Finset ℕ) (Finset.range (N + 1) \ {0, 1}) :=
      Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj_s]
    have hrest : ∑ d ∈ Finset.range (N + 1) \ {0, 1},
        (-1 : ℤ) ^ d * ((G3d d).card : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hge2 : 2 ≤ d := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge2
      rw [hG3_ge2 m]; simp
    rw [hrest, add_zero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hG3_0, hG3_1,
      Finset.card_singleton, Finset.card_pair (by intro h; exact hEc_ne_Er (List.cons.inj h).1)]
    norm_num
  rw [hsum_G3] at htwo_dvd
  omega

/-- **Fermat-Product Dimension Lower Bound**: for distinct odd Fermat primes `q > r ≥ 3`
and `n = q * r` (starting at `n = 15` -> `max_edges ≥ 45`, `dim ≥ 44`), every non-evasive
nontrivial monotone graph property on `n` vertices rejects a graph with at least
`q * r * (q + r - 2) / 2` edges. -/
private theorem exists_reject_card_ge_fermat_of_lt_depth
    (q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hr2 : 2 < r) (hrq : r < q)
    (hqa : ∃ a : ℕ, q - 1 = 2 ^ a) (hrb : ∃ b : ℕ, r - 1 = 2 ^ b)
    (P : SimpleGraph (Fin (q * r)) → Prop) (hP : NontrivialMonotoneProperty (q * r) P)
    (t : DTree (q * r)) (ht : ∀ G, t.eval G = true ↔ P G)
    (hlt : t.depth < (q * r).choose 2) :
    ∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard := by
  by_contra hno
  push Not at hno
  rcases hqa with ⟨a, hqa⟩
  rcases hrb with ⟨b, hrb⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hr3 : 3 ≤ r := by omega
  have hq5 : 5 ≤ q := by
    have hne4 : q ≠ 4 := by intro h; subst h; exact absurd hq (by decide)
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  let V := ZMod q × ZMod r
  have hcardV : Fintype.card V = q * r := by simp [V, Fintype.card_prod, ZMod.card]
  let e : Fin (q * r) ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardV])
  let PV : SimpleGraph V → Prop := fun G => P (G.comap e)
  have hPV_iso : ∀ G H : SimpleGraph V, Nonempty (G ≃g H) → (PV G ↔ PV H) := by
    intro G H ⟨iso⟩
    refine hP.1 (G.comap e) (H.comap e) ⟨⟨(e.trans iso.toEquiv).trans e.symm, ?_⟩⟩
    intro u v
    simp only [SimpleGraph.comap_adj, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact iso.map_rel_iff
  have hPV_mono : ∀ G H : SimpleGraph V, G ≤ H → PV G → PV H :=
    fun G H hGH hG => hP.2.1 (G.comap e) (H.comap e) (fun _ _ h => hGH h) hG
  have hPV_bot : ¬ PV ⊥ := by
    rcases hP.2.2.2 with ⟨G, hG⟩
    intro hbot
    exact hG (hP.2.1 ((⊥ : SimpleGraph V).comap e) G (fun _ _ h => by simp at h) hbot)
  let Δ : Finset (Finset (Edge V)) := Finset.univ.filter (fun A => ¬ PV (graphOf A))
  have hΔ_down : DownClosed Δ := by
    intro A hA B hBA
    have hnot : ¬ PV (graphOf A) := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hB => hnot (hPV_mono _ _ (graphOf_mono hBA) hB)⟩
  have hΔ_empty : ∅ ∈ Δ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [graphOf_empty]⟩
  have hΔ_card_lt : ∀ A ∈ Δ, A.card < q * r * (q + r - 2) / 2 := by
    intro A hA
    have hnot : ¬ P ((graphOf A).comap e) := (Finset.mem_filter.mp hA).2
    have hltA := hno ((graphOf A).comap e) hnot
    rwa [ncard_edgeSet_graphOf_comap e A] at hltA
  have hΔ_perm : ∀ σ : Equiv.Perm V, ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ := by
    intro σ A
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hPV_iso _ _ (graphOf_actFace_iso σ A))
  let t' : BTree (Edge V) := translateDTree e t
  have ht'_depth : t'.depth < (Finset.univ : Finset (Edge V)).card := by
    rw [Finset.card_univ, card_edge_eq_choose_two, hcardV]
    exact lt_of_le_of_lt (depth_translateDTree_le e t) hlt
  have ht'_eval : ∀ A : Finset (Edge V), A ⊆ Finset.univ → (t'.eval A = true ↔ A ∈ Δ) := by
    intro A _
    have hev : t'.eval A = !(t.eval ((graphOf A).comap e)) := by
      dsimp only [t']
      convert eval_translateDTree e t A
    rw [hev]
    simp only [Bool.not_eq_true', Δ, Finset.mem_filter, Finset.mem_univ, true_and, PV]
    have hiff := ht ((graphOf A).comap e)
    cases hval : t.eval ((graphOf A).comap e) <;> simp [hval] at hiff ⊢ <;> exact hiff
  have hAc_q : Acyclic (ZMod q) (sd Δ) :=
    acyclic_sd_of_btree t' Finset.univ Δ (fun _ _ => Finset.subset_univ _) hΔ_down hΔ_empty
      ht'_eval ht'_depth
  have hsd_bdd : ∀ L ∈ sd Δ, L.length ≤ Fintype.card (Edge V) := by
    intro L hL
    have hcard_inc : (L.map Finset.card).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hL.1.imp (fun h => Finset.card_lt_card h)
    have hle_N : ∀ x ∈ L.map Finset.card, 1 ≤ x ∧ x ≤ Fintype.card (Edge V) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩
      exact ⟨Finset.card_pos.mpr (hL.2 A hA).2, Finset.card_le_univ A⟩
    have hnodup : (L.map Finset.card).Nodup := hcard_inc.imp (fun h => ne_of_lt h)
    have hsub : (L.map Finset.card).toFinset ⊆ Finset.Icc 1 (Fintype.card (Edge V)) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hle_N x hx)
    have hlen_eq : L.length = (L.map Finset.card).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen_eq]
    calc (L.map Finset.card).toFinset.card ≤ (Finset.Icc 1 (Fintype.card (Edge V))).card :=
          Finset.card_le_card hsub
      _ = Fintype.card (Edge V) := by simp
  have hperm_pres_sd : ∀ σ : Equiv.Perm V, ∀ L, L ∈ sd Δ ↔ actList (edgePerm σ) L ∈ sd Δ := by
    have hdir : ∀ σ : Equiv.Perm V, ∀ L ∈ sd Δ, actList (edgePerm σ) L ∈ sd Δ := by
      intro σ L hL
      refine ⟨?_, ?_⟩
      · simp only [actList, List.pairwise_map]
        exact hL.1.imp fun {A B} hAB => by
          rw [ssubset_iff_subset_ne] at hAB ⊢
          refine ⟨Finset.map_subset_map.mpr hAB.1, fun heq => hAB.2 ?_⟩
          have := congrArg (actFace (edgePerm σ)⁻¹) heq
          simpa [actFace, ← actFace_mul] using this
      · intro B hB
        rcases List.mem_map.mp hB with ⟨A, hAL, rfl⟩
        rcases hL.2 A hAL with ⟨hAΔ, hAne⟩
        exact ⟨(hΔ_perm σ A).mp hAΔ, hAne.map⟩
    intro σ L
    refine ⟨hdir σ L, fun h => ?_⟩
    have h1 := hdir σ⁻¹ _ h
    have heq : edgePerm σ⁻¹ = (edgePerm σ)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← edgePerm_mul, inv_mul_cancel, edgePerm_one]
    rw [heq, actList_inv_left] at h1
    exact h1
  -- Step 1: `E_col (ZMod q) (ZMod r) ∈ Δ`
  rcases fermat_card_bounds hq_odd hr_odd hr3 (by omega) with ⟨hcr_sum, hdiag_eq, hdiag_ge⟩
  have hB_le_O23 : ∀ A : Finset (Edge V), A ∈ Finset.univ →
      (E_row (ZMod q) (ZMod r) ∪ E_diag (ZMod q) (ZMod r)) ⊆ A →
      q * r * (q + r - 2) / 2 ≤ A.card := by
    intro A _ hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (disj_E_row_diag _ _)] at hle
    have hcd : (E_diag (ZMod q) (ZMod r)).card = q * r * (q - 1) * (r - 1) / 2 := by
      have hsum := card_E_diag (ZMod q) (ZMod r)
      rw [card_E_col, card_E_row, ZMod.card, ZMod.card] at hsum
      omega
    have hge := hdiag_ge (Or.inl hq5)
    omega
  have hEc_mem : E_col (ZMod q) (ZMod r) ∈ Δ :=
    step1_col_mem (by omega) hr3 hqa hrb hB_le_O23 hΔ_card_lt hperm_pres_sd hsd_bdd hAc_q
  -- Step 2: `E_row (ZMod q) (ZMod r) ∈ Δ` by applying `step1_col_mem` to swapped coordinates `ZMod r × ZMod q`
  let V' := ZMod r × ZMod q
  let sw : V' ≃ V := Equiv.prodComm (ZMod r) (ZMod q)
  let e' : Fin (q * r) ≃ V' := e.trans sw.symm
  let PV' : SimpleGraph V' → Prop := fun G => P (G.comap e')
  have hPV'_iso : ∀ G H : SimpleGraph V', Nonempty (G ≃g H) → (PV' G ↔ PV' H) := by
    intro G H ⟨iso⟩
    refine hP.1 (G.comap e') (H.comap e') ⟨⟨(e'.trans iso.toEquiv).trans e'.symm, ?_⟩⟩
    intro u v
    simp only [SimpleGraph.comap_adj, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact iso.map_rel_iff
  have hPV'_mono : ∀ G H : SimpleGraph V', G ≤ H → PV' G → PV' H :=
    fun G H hGH hG => hP.2.1 (G.comap e') (H.comap e') (fun _ _ h => hGH h) hG
  let Δ' : Finset (Finset (Edge V')) := Finset.univ.filter (fun A => ¬ PV' (graphOf A))
  have hΔ'_down : DownClosed Δ' := by
    intro A hA B hBA
    have hnot : ¬ PV' (graphOf A) := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hB => hnot (hPV'_mono _ _ (graphOf_mono hBA) hB)⟩
  have hΔ'_empty : ∅ ∈ Δ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [graphOf_empty]
    rcases hP.2.2.2 with ⟨G, hG⟩
    intro hbot
    exact hG (hP.2.1 ((⊥ : SimpleGraph V').comap e') G (fun _ _ h => by simp at h) hbot)⟩
  have hΔ'_card_lt : ∀ A ∈ Δ', A.card < r * q * (r + q - 2) / 2 := by
    intro A hA
    have hnot : ¬ P ((graphOf A).comap e') := (Finset.mem_filter.mp hA).2
    have hltA := hno ((graphOf A).comap e') hnot
    rw [ncard_edgeSet_graphOf_comap e' A] at hltA
    have heq : r * q * (r + q - 2) = q * r * (q + r - 2) := by
      have : r + q = q + r := add_comm r q
      rw [this, mul_comm r q]
    rwa [heq]
  have hΔ'_perm : ∀ σ : Equiv.Perm V', ∀ A, A ∈ Δ' ↔ actFace (edgePerm σ) A ∈ Δ' := by
    intro σ A
    simp only [Δ', Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hPV'_iso _ _ (graphOf_actFace_iso σ A))
  let t'' : BTree (Edge V') := translateDTree e' t
  have ht''_depth : t''.depth < (Finset.univ : Finset (Edge V')).card := by
    rw [Finset.card_univ, card_edge_eq_choose_two]
    have hcardV' : Fintype.card V' = q * r := by simp [V', Fintype.card_prod, ZMod.card, mul_comm]
    rw [hcardV']
    exact lt_of_le_of_lt (depth_translateDTree_le e' t) hlt
  have ht''_eval : ∀ A : Finset (Edge V'), A ⊆ Finset.univ → (t''.eval A = true ↔ A ∈ Δ') := by
    intro A _
    have hev : t''.eval A = !(t.eval ((graphOf A).comap e')) := by
      dsimp only [t'']
      convert eval_translateDTree e' t A
    rw [hev]
    simp only [Bool.not_eq_true', Δ', Finset.mem_filter, Finset.mem_univ, true_and, PV']
    have hiff := ht ((graphOf A).comap e')
    cases hval : t.eval ((graphOf A).comap e') <;> simp [hval] at hiff ⊢ <;> exact hiff
  have hAc_r : Acyclic (ZMod r) (sd Δ') :=
    acyclic_sd_of_btree t'' Finset.univ Δ' (fun _ _ => Finset.subset_univ _) hΔ'_down hΔ'_empty
      ht''_eval ht''_depth
  have hsd'_bdd : ∀ L ∈ sd Δ', L.length ≤ Fintype.card (Edge V') := by
    intro L hL
    have hcard_inc : (L.map Finset.card).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hL.1.imp (fun h => Finset.card_lt_card h)
    have hle_N : ∀ x ∈ L.map Finset.card, 1 ≤ x ∧ x ≤ Fintype.card (Edge V') := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩
      exact ⟨Finset.card_pos.mpr (hL.2 A hA).2, Finset.card_le_univ A⟩
    have hnodup : (L.map Finset.card).Nodup := hcard_inc.imp (fun h => ne_of_lt h)
    have hsub : (L.map Finset.card).toFinset ⊆ Finset.Icc 1 (Fintype.card (Edge V')) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hle_N x hx)
    have hlen_eq : L.length = (L.map Finset.card).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen_eq]
    calc (L.map Finset.card).toFinset.card ≤ (Finset.Icc 1 (Fintype.card (Edge V'))).card :=
          Finset.card_le_card hsub
      _ = Fintype.card (Edge V') := by simp
  have hperm'_pres_sd : ∀ σ : Equiv.Perm V', ∀ L, L ∈ sd Δ' ↔ actList (edgePerm σ) L ∈ sd Δ' := by
    have hdir : ∀ σ : Equiv.Perm V', ∀ L ∈ sd Δ', actList (edgePerm σ) L ∈ sd Δ' := by
      intro σ L hL
      refine ⟨?_, ?_⟩
      · simp only [actList, List.pairwise_map]
        exact hL.1.imp fun {A B} hAB => by
          rw [ssubset_iff_subset_ne] at hAB ⊢
          refine ⟨Finset.map_subset_map.mpr hAB.1, fun heq => hAB.2 ?_⟩
          have := congrArg (actFace (edgePerm σ)⁻¹) heq
          simpa [actFace, ← actFace_mul] using this
      · intro B hB
        rcases List.mem_map.mp hB with ⟨A, hAL, rfl⟩
        rcases hL.2 A hAL with ⟨hAΔ, hAne⟩
        exact ⟨(hΔ'_perm σ A).mp hAΔ, hAne.map⟩
    intro σ L
    refine ⟨hdir σ L, fun h => ?_⟩
    have h1 := hdir σ⁻¹ _ h
    have heq : edgePerm σ⁻¹ = (edgePerm σ)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← edgePerm_mul, inv_mul_cancel, edgePerm_one]
    rw [heq, actList_inv_left] at h1
    exact h1
  have hB'_le_O23 : ∀ A : Finset (Edge V'), A ∈ Finset.univ →
      (E_row (ZMod r) (ZMod q) ∪ E_diag (ZMod r) (ZMod q)) ⊆ A →
      r * q * (r + q - 2) / 2 ≤ A.card := by
    intro A _ hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (disj_E_row_diag _ _)] at hle
    rcases fermat_card_bounds hr_odd hq_odd (by omega) hr3 with ⟨hcr', hdiag', hge'⟩
    have hcd' : (E_diag (ZMod r) (ZMod q)).card = r * q * (r - 1) * (q - 1) / 2 := by
      have hsum := card_E_diag (ZMod r) (ZMod q)
      rw [card_E_col, card_E_row, ZMod.card, ZMod.card] at hsum
      omega
    have hge := hge' (Or.inr hq5)
    omega
  have hEc'_mem : E_col (ZMod r) (ZMod q) ∈ Δ' :=
    step1_col_mem hr3 (by omega) hrb hqa hB'_le_O23 hΔ'_card_lt hperm'_pres_sd hsd'_bdd hAc_r
  have hEr_mem : E_row (ZMod q) (ZMod r) ∈ Δ := by
    have hnot' : ¬ P ((graphOf (E_col (ZMod r) (ZMod q))).comap e') :=
      (Finset.mem_filter.mp hEc'_mem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEr => hnot' ?_⟩
    have hiso : ((graphOf (E_row (ZMod q) (ZMod r))).comap e) ≃g
        ((graphOf (E_col (ZMod r) (ZMod q))).comap e') := by
      refine ⟨Equiv.refl (Fin (q * r)), fun {u v} => ?_⟩
      simp only [Equiv.refl_apply, SimpleGraph.comap_adj, e', Equiv.trans_apply]
      change (graphOf (E_col (ZMod r) (ZMod q))).Adj (sw.symm (e u)) (sw.symm (e v)) ↔
        (graphOf (E_row (ZMod q) (ZMod r))).Adj (e u) (e v)
      rcases hu : e u with ⟨ux, uy⟩
      rcases hv : e v with ⟨vx, vy⟩
      change (graphOf (E_col (ZMod r) (ZMod q))).Adj (uy, ux) (vy, vx) ↔
        (graphOf (E_row (ZMod q) (ZMod r))).Adj (ux, uy) (vx, vy)
      constructor
      · rintro ⟨hnd, hmem⟩
        have hcol : ux = vx := (Finset.mem_filter.mp hmem).2
        have hnd' : ¬ (s((ux, uy), (vx, vy))).IsDiag := by
          rw [Sym2.mk_isDiag_iff] at hnd ⊢
          intro h; apply hnd; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
        exact ⟨hnd', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩
      · rintro ⟨hnd, hmem⟩
        have hrow : ux = vx := (Finset.mem_filter.mp hmem).2
        have hnd' : ¬ (s((uy, ux), (vy, vx))).IsDiag := by
          rw [Sym2.mk_isDiag_iff] at hnd ⊢
          intro h; apply hnd; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
        exact ⟨hnd', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow⟩⟩
    exact (hP.1 _ _ ⟨hiso⟩).mp hEr
  -- Step 3: Contradiction via `G₃ = AGL(1, q) × AGL(1, r)`
  exact step3_fermat_contradiction hq_odd hr_odd hr3 hq5 hqa hrb hΔ_card_lt hperm_pres_sd hsd_bdd
    hAc_q hEc_mem hEr_mem

/-- Alexander dual of a decision tree: negates outputs and swaps branches at non-diagonal queries. -/
private def dualDTree {n : ℕ} : DTree n → DTree n
  | .leaf b => .leaf (!b)
  | .node s l r =>
    if s.IsDiag then .node s (dualDTree l) (dualDTree r)
    else .node s (dualDTree r) (dualDTree l)

private lemma depth_dualDTree {n : ℕ} (t : DTree n) : (dualDTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node s l r ihl ihr =>
    simp only [dualDTree]
    split_ifs <;> simp only [DTree.depth, ihl, ihr, max_comm]

private lemma eval_dualDTree {n : ℕ} (t : DTree n) (G : SimpleGraph (Fin n)) :
    (dualDTree t).eval G = !(t.eval Gᶜ) := by
  induction t with
  | leaf b => rfl
  | node s l r ihl ihr =>
    by_cases hdiag : s.IsDiag
    · simp only [dualDTree, hdiag, ↓reduceIte, DTree.eval]
      have hnotG : s ∉ G.edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag
          exact G.loopless.irrefl u
      have hnotGc : s ∉ Gᶜ.edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag
          exact Gᶜ.loopless.irrefl u
      simp [hnotG, hnotGc, ihl]
    · simp only [dualDTree, hdiag, ↓reduceIte, DTree.eval]
      have hiff : s ∈ Gᶜ.edgeSet ↔ s ∉ G.edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
          simp [SimpleGraph.compl_adj, hne]
      by_cases hmem : s ∈ G.edgeSet
      · have hnotGc : s ∉ Gᶜ.edgeSet := fun h => (hiff.mp h) hmem
        simp [hmem, hnotGc, ihl]
      · have hmemGc : s ∈ Gᶜ.edgeSet := hiff.mpr hmem
        simp [hmem, hmemGc, ihr]

private lemma nontrivialMonotone_dual {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (hP : NontrivialMonotoneProperty n P) :
    NontrivialMonotoneProperty n (fun G => ¬ P Gᶜ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H ⟨iso⟩
    refine not_congr (hP.1 Gᶜ Hᶜ ⟨⟨iso.toEquiv, ?_⟩⟩)
    intro u v
    simp only [SimpleGraph.compl_adj, iso.toEquiv.injective.ne_iff]
    exact and_congr_right fun _ => not_congr (iso.map_rel_iff (a := u) (b := v))
  · intro G H hGH hG hHc
    exact hG (hP.2.1 Hᶜ Gᶜ (compl_le_compl hGH) hHc)
  · rcases hP.2.2.2 with ⟨G, hG⟩
    exact ⟨Gᶜ, by simpa [compl_compl] using hG⟩
  · rcases hP.2.2.1 with ⟨G, hG⟩
    exact ⟨Gᶜ, by simpa [compl_compl] using hG⟩

private lemma ncard_edgeSet_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = n.choose 2 := by
  have hdisj : Disjoint G.edgeSet Gᶜ.edgeSet := by
    rw [Set.disjoint_left]
    intro s hsG hsGc
    induction s using Sym2.ind with
    | _ u v => exact hsGc.2 hsG
  have hunion : G.edgeSet ∪ Gᶜ.edgeSet = (⊤ : SimpleGraph (Fin n)).edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj,
        SimpleGraph.top_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact G.ne_of_adj h
        · exact hne
      · intro hne
        by_cases h : G.Adj u v
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
  rw [← Set.ncard_union_eq hdisj G.edgeSet.toFinite Gᶜ.edgeSet.toFinite, hunion]
  have htop : (⊤ : SimpleGraph (Fin n)).edgeSet =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset : Set (Sym2 (Fin n))) := by
    ext s; simp
  rw [htop, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Alexander-dual consequence of the Fermat-product bound: if `t.depth < (q * r).choose 2`,
then some graph accepted by `P` has at most `q * r * (q - 1) * (r - 1) / 2` edges. -/
private theorem exists_accept_card_le_fermat_of_lt_depth
    (q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hr2 : 2 < r) (hrq : r < q)
    (hqa : ∃ a : ℕ, q - 1 = 2 ^ a) (hrb : ∃ b : ℕ, r - 1 = 2 ^ b)
    (P : SimpleGraph (Fin (q * r)) → Prop) (hP : NontrivialMonotoneProperty (q * r) P)
    (t : DTree (q * r)) (ht : ∀ G, t.eval G = true ↔ P G)
    (hlt : t.depth < (q * r).choose 2) :
    ∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2 := by
  let Pdual : SimpleGraph (Fin (q * r)) → Prop := fun G => ¬ P Gᶜ
  have hPdual : NontrivialMonotoneProperty (q * r) Pdual := nontrivialMonotone_dual P hP
  have htdual : ∀ G, (dualDTree t).eval G = true ↔ Pdual G := by
    intro G
    rw [eval_dualDTree]
    have hiff := ht Gᶜ
    cases hval : t.eval Gᶜ <;> simp [Pdual, hval] at hiff ⊢ <;> exact hiff
  have hlt_dual : (dualDTree t).depth < (q * r).choose 2 := by rwa [depth_dualDTree]
  rcases exists_reject_card_ge_fermat_of_lt_depth q r hq hr hr2 hrq hqa hrb Pdual hPdual
    (dualDTree t) htdual hlt_dual with ⟨G, hnot, hcard⟩
  have hPGc : P Gᶜ := not_not.mp hnot
  refine ⟨Gᶜ, hPGc, ?_⟩
  have hsum := ncard_edgeSet_add_compl G
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  rcases fermat_card_bounds hq_odd hr_odd (by omega) (by omega) with ⟨hcr, hdiag, _⟩
  omega

end FermatProductBound

end Internal

/-! ### Subgoals and main reduction -/

/-- Odd Fermat-prime product orders `n = q * r` (`q > r ≥ 3` distinct odd Fermat primes,
starting at the smallest open odd order `n = 15 = 5 * 3`) narrowed by our exact dimension
and Alexander-dual edge bounds (`max_{G ∉ P} |E(G)| ≥ qr(q + r - 2)/2` and
`min_{G ∈ P} |E(G)| ≤ qr(q - 1)(r - 1)/2`, giving `≥ 45` and `≤ 60` at `n = 15`). -/
def H1 : Prop :=
  ∀ q r : ℕ, Nat.Prime q → Nat.Prime r → 2 < r → r < q →
    (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) →
    ∀ P : SimpleGraph (Fin (q * r)) → Prop, NontrivialMonotoneProperty (q * r) P →
      (∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard) →
      (∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2) →
      ∀ t : DTree (q * r), (∀ G, t.eval G = true ↔ P G) → (q * r).choose 2 ≤ t.depth

/-- Remaining odd non-prime-power orders `n ≥ 2` not a product of two distinct odd Fermat
primes (e.g. `n = 21, 33, 35, 39, 45, …`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ q r : ℕ, Nat.Prime q → Nat.Prime r → 2 < r → r < q →
      (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) → n ≠ q * r) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1.H2 := by
  intro h1 h2 n h2n hodd hnpp P hP t ht
  by_cases hfp : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ 2 < r ∧ r < q ∧
      (∃ a : ℕ, q - 1 = 2 ^ a) ∧ (∃ b : ℕ, r - 1 = 2 ^ b) ∧ n = q * r
  · rcases hfp with ⟨q, r, hq, hr, hr2, hrq, hqa, hrb, rfl⟩
    by_contra hlt
    push Not at hlt
    have hdim := exists_reject_card_ge_fermat_of_lt_depth q r hq hr hr2 hrq hqa hrb P hP t ht hlt
    have hdual := exists_accept_card_le_fermat_of_lt_depth q r hq hr hr2 hrq hqa hrb P hP t ht hlt
    exact (not_le_of_gt hlt) (h1 q r hq hr hr2 hrq hqa hrb P hP hdim hdual t ht)
  · push Not at hfp
    exact h2 n h2n hodd hnpp hfp P hP t ht

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R1
