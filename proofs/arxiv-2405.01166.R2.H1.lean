import OMAReductions.R_arxiv_2405_01166_R2

-- Proof of step H1 of reduction R1 of arxiv-2405.01166 (e-positivity of theta(a, 2, 1))
-- Credit: @dynamicwebpaige
-- Proves H1: for every a >= 2, the theta graph theta(a, 2, 1) is e-positive.
-- Works polymorphically over any commutative ring R and weights x : Fin N -> R:
-- identifies the proper-coloring generating sum of theta(a, 2, 1) with theta21Poly x a,
-- establishes the formal power series identity
--   Z * Q(Z) * F(Z) = e_1 * (Z^2 E'' - 2 Z E' + 2 E) + 2 Z E'' - 2 E',
-- extracts the exact nonnegative recurrence
--   theta21Poly x a = a(a-1) e_{a+1} e_1 + 2a(a+2) e_{a+2}
--     + sum_{k=2}^{a-1} (k-1) e_k * theta21Poly x (a-k),
-- and specializes to R = MvPolynomial (Fin N) ℚ, x = MvPolynomial.X to conclude e-positivity
-- for all a >= 1 and all N by strong induction on a using the conic closure lemmas from R1.

/-! ### Path-coloring weights and combinatorial identity for theta(a, 2, 1) -/

private def esPoly {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (k : ℕ) : R :=
  ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ t, x i

private lemma esPoly_zero {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    esPoly x 0 = 1 := by
  simp [esPoly]

private lemma esPoly_one {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    esPoly x 1 = ∑ i : Fin N, x i := by
  simp [esPoly, Finset.powersetCard_one]

private def pathWeight {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    ℕ → Fin N → Fin N → R
  | 0, i, j => if i = j then x i else 0
  | a + 1, i, j => x j * ∑ k ∈ Finset.univ.erase j, pathWeight x a i k

private def theta21Poly {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (a : ℕ) : R :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (esPoly x 1 - x i - x j) * pathWeight x a i j

private lemma theta21Poly_zero {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    theta21Poly x 0 = 0 := by
  unfold theta21Poly pathWeight
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [hne]

private lemma pathWeight_eq_sum {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R)
    (a : ℕ) (i j : Fin N) :
    pathWeight x a i j =
      ∑ κ ∈ (Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
          (fun κ => (∀ t : Fin a, κ t.castSucc ≠ κ t.succ) ∧
            κ 0 = i ∧ κ (Fin.last a) = j),
        ∏ v : Fin (a + 1), x (κ v) := by
  classical
  induction a generalizing i j with
  | zero =>
    rw [Finset.sum_filter]
    let e : (Fin 1 → Fin N) ≃ Fin N :=
      { toFun := fun κ => κ 0
        invFun := fun c _ => c
        left_inv := fun κ => by
          funext v
          fin_cases v
          rfl
        right_inv := fun _ => rfl }
    have hbij :
        (∑ κ : Fin 1 → Fin N,
            if (∀ t : Fin 0, κ t.castSucc ≠ κ t.succ) ∧ κ 0 = i ∧ κ (Fin.last 0) = j
            then ∏ v : Fin 1, x (κ v)
            else 0) =
          ∑ c : Fin N, if c = i ∧ c = j then x c else 0 := by
      refine Fintype.sum_equiv e _ _ fun κ => ?_
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      have hvac : ∀ t : Fin 0, κ t.castSucc ≠ κ t.succ := fun t => Fin.elim0 t
      simp only [e, Equiv.coe_fn_mk, hlast, Fin.prod_univ_one]
      by_cases h : κ 0 = i ∧ κ 0 = j
      · rw [if_pos ⟨hvac, h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun hc => h hc.2), if_neg h]
    rw [hbij]
    unfold pathWeight
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  | succ m ih =>
    rw [Finset.sum_filter]
    let e : (Fin (m + 2) → Fin N) ≃ (Fin (m + 1) → Fin N) × Fin N :=
      { toFun := fun κ => (fun v : Fin (m + 1) => κ v.castSucc, κ (Fin.last (m + 1)))
        invFun := fun p v => if h : v.val < m + 1 then p.1 ⟨v.val, h⟩ else p.2
        left_inv := fun κ => by
          funext v
          by_cases hv : v.val < m + 1
          · simp only [dif_pos hv]
            congr 1
          · simp only [dif_neg hv]
            congr 1
            ext
            simp only [Fin.val_last]
            omega
        right_inv := fun p => by
          ext v
          · simp only [Fin.val_castSucc, v.isLt, ↓reduceDIte, Fin.eta]
          · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] }
    have hbij :
        (∑ κ : Fin (m + 2) → Fin N,
            if (∀ t : Fin (m + 1), κ t.castSucc ≠ κ t.succ) ∧ κ 0 = i ∧ κ (Fin.last (m + 1)) = j
            then ∏ v : Fin (m + 2), x (κ v)
            else 0) =
          ∑ p : (Fin (m + 1) → Fin N) × Fin N,
            if ((∀ t : Fin m, p.1 t.castSucc ≠ p.1 t.succ) ∧
                p.1 (Fin.last m) ≠ p.2) ∧ p.1 0 = i ∧ p.2 = j
            then (∏ v : Fin (m + 1), x (p.1 v)) * x p.2
            else 0 := by
      refine Fintype.sum_equiv e _ _ fun κ => ?_
      have hcond :
          (∀ t : Fin (m + 1), κ t.castSucc ≠ κ t.succ) ↔
            (∀ t : Fin m, κ t.castSucc.castSucc ≠ κ t.succ.castSucc) ∧
              κ (Fin.last m).castSucc ≠ κ (Fin.last (m + 1)) := by
        constructor
        · intro h
          refine ⟨fun t => ?_, ?_⟩
          · have h1 := h t.castSucc
            have hcast : t.castSucc.succ = t.succ.castSucc := by
              ext
              simp
            rwa [hcast] at h1
          · have h2 := h (Fin.last m)
            have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
              ext
              simp
            rwa [hlast] at h2
        · rintro ⟨h1, h2⟩ t
          by_cases ht : t.val < m
          · let t' : Fin m := ⟨t.val, ht⟩
            have ht_eq : t = t'.castSucc := Fin.ext rfl
            rw [ht_eq]
            have hcast : t'.castSucc.succ = t'.succ.castSucc := by
              ext
              simp
            rw [hcast]
            exact h1 t'
          · have ht_eq : t = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [ht_eq]
            have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
              ext
              simp
            rw [hlast]
            exact h2
      have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      have hprod :
          (∏ v : Fin (m + 2), x (κ v)) =
            (∏ v : Fin (m + 1), x (κ v.castSucc)) * x (κ (Fin.last (m + 1))) :=
        Fin.prod_univ_castSucc (fun v : Fin (m + 2) => x (κ v))
      simp only [e, Equiv.coe_fn_mk, hcond, hzero, hprod]
    rw [hbij, Fintype.sum_prod_type]
    have hinner : ∀ κ' : Fin (m + 1) → Fin N,
        (∑ c : Fin N,
            if ((∀ t : Fin m, κ' t.castSucc ≠ κ' t.succ) ∧ κ' (Fin.last m) ≠ c) ∧
                κ' 0 = i ∧ c = j
            then (∏ v : Fin (m + 1), x (κ' v)) * x c
            else 0) =
          x j *
            ∑ k ∈ Finset.univ.erase j,
              if (∀ t : Fin m, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 = i ∧ κ' (Fin.last m) = k
              then ∏ v : Fin (m + 1), x (κ' v)
              else 0 := by
      intro κ'
      rw [Finset.sum_eq_single j]
      · by_cases hgood : (∀ t : Fin m, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 = i ∧ κ' (Fin.last m) ≠ j
        · rw [if_pos ⟨⟨hgood.1, hgood.2.2⟩, hgood.2.1, rfl⟩]
          have hmem : κ' (Fin.last m) ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨hgood.2.2, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single (κ' (Fin.last m))]
          · rw [if_pos ⟨hgood.1, hgood.2.1, rfl⟩, mul_comm]
          · intro k _ hk
            rw [if_neg]
            rintro ⟨_, _, heq⟩
            exact hk heq.symm
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg]
          · symm
            have hzero_sum :
                (∑ k ∈ Finset.univ.erase j,
                    if (∀ t : Fin m, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 = i ∧ κ' (Fin.last m) = k
                    then ∏ v : Fin (m + 1), x (κ' v)
                    else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              rw [if_neg]
              rintro ⟨hp, h0, hlast⟩
              apply hgood
              refine ⟨hp, h0, ?_⟩
              rw [hlast]
              exact (Finset.mem_erase.mp hk).1
            rw [hzero_sum, mul_zero]
          · rintro ⟨⟨hp, hne⟩, h0, _⟩
            exact hgood ⟨hp, h0, hne⟩
      · intro c _ hcj
        rw [if_neg]
        rintro ⟨_, _, heq⟩
        exact hcj heq
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold pathWeight
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih i k, Finset.sum_filter]

private lemma proper_theta_a_2_1_iff (a N : ℕ) (ha : 2 ≤ a) (κ : Fin (a + 2) → Fin N) :
    (∀ x y : Fin (a + 2), (OMA.S_arxiv_2405_01166.theta a 2 1).Adj x y → κ x ≠ κ y) ↔
      (∀ t : Fin a, κ t.castSucc.castSucc ≠ κ t.succ.castSucc) ∧
        κ (0 : Fin (a + 1)).castSucc ≠ κ (Fin.last a).castSucc ∧
        κ (Fin.last (a + 1)) ≠ κ (0 : Fin (a + 1)).castSucc ∧
        κ (Fin.last (a + 1)) ≠ κ (Fin.last a).castSucc := by
  have hrel : ∀ x y : Fin (a + 2),
      OMA.S_arxiv_2405_01166.thetaRel a 2 1 x.val y.val ↔
        (y.val = x.val + 1 ∧ y.val < a + 2) ∨
        (x.val = 0 ∧ y.val = a + 1) ∨
        (x.val = 0 ∧ y.val = a) := by
    intro x y
    unfold OMA.S_arxiv_2405_01166.thetaRel OMA.S_arxiv_2405_01166.pathVertex
    constructor
    · rintro (h | ⟨h0, hy⟩ | ⟨k, hk, hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h0, by omega⟩)
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [↓reduceIte, zero_add, one_ne_zero] at hx hy
        exact Or.inr (Or.inr ⟨hx, hy⟩)
    · rintro (h | ⟨h0, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h0, by omega⟩)
      · exact Or.inr (Or.inr ⟨0, by omega, by simp [hx], by simp [hy]⟩)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      apply h t.castSucc.castSucc t.succ.castSucc
      rw [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ((hrel _ _).mpr (Or.inl ⟨by simp, by simp⟩))⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · apply h (0 : Fin (a + 1)).castSucc (Fin.last a).castSucc
      rw [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ((hrel _ _).mpr (Or.inr (Or.inr ⟨rfl, by simp⟩)))⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · apply h (Fin.last (a + 1)) (0 : Fin (a + 1)).castSucc
      rw [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr ((hrel _ _).mpr (Or.inr (Or.inl ⟨rfl, by simp⟩)))⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · apply h (Fin.last (a + 1)) (Fin.last a).castSucc
      rw [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr ((hrel _ _).mpr (Or.inl ⟨by simp, by simp⟩))⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
  · rintro ⟨hpath, h0a, hlast0, hlasta⟩ x y hxy
    rw [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj] at hxy
    have hdir : ∀ u v : Fin (a + 2),
        OMA.S_arxiv_2405_01166.thetaRel a 2 1 u.val v.val → κ u ≠ κ v := by
      intro u v huv
      rw [hrel] at huv
      rcases huv with ⟨hv, hlt⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · by_cases hu_lt : u.val < a
        · let t : Fin a := ⟨u.val, hu_lt⟩
          have hu_eq : u = t.castSucc.castSucc := Fin.ext rfl
          have hv_eq : v = t.succ.castSucc := Fin.ext (by simp [t, hv])
          rw [hu_eq, hv_eq]
          exact hpath t
        · have hu_eq : u = (Fin.last a).castSucc := Fin.ext (by simp; omega)
          have hv_eq : v = Fin.last (a + 1) := Fin.ext (by simp; omega)
          rw [hu_eq, hv_eq]
          exact hlasta.symm
      · have hu_eq : u = (0 : Fin (a + 1)).castSucc := Fin.ext hu
        have hv_eq : v = Fin.last (a + 1) := Fin.ext (by simp [hv])
        rw [hu_eq, hv_eq]
        exact hlast0.symm
      · have hu_eq : u = (0 : Fin (a + 1)).castSucc := Fin.ext hu
        have hv_eq : v = (Fin.last a).castSucc := Fin.ext (by simp [hv])
        rw [hu_eq, hv_eq]
        exact h0a
    rcases hxy.2 with huv | hvu
    · exact hdir x y huv
    · exact (hdir y x hvu).symm

open Classical in
private lemma sum_theta_a_2_1_eq {R : Type*} [CommRing R] (a N : ℕ) (ha : 2 ≤ a) (x : Fin N → R) :
    (∑ κ ∈ (Finset.univ : Finset (Fin (a + 2 + 1 - 1) → Fin N)).filter
        (fun κ => ∀ u v, (OMA.S_arxiv_2405_01166.theta a 2 1).Adj u v → κ u ≠ κ v),
        ∏ v, x (κ v)) =
      theta21Poly x a := by
  rw [Finset.sum_filter]
  let e : (Fin (a + 2) → Fin N) ≃ (Fin (a + 1) → Fin N) × Fin N :=
    { toFun := fun κ => (fun v : Fin (a + 1) => κ v.castSucc, κ (Fin.last (a + 1)))
      invFun := fun p v => if h : v.val < a + 1 then p.1 ⟨v.val, h⟩ else p.2
      left_inv := fun κ => by
        funext v
        by_cases hv : v.val < a + 1
        · simp only [dif_pos hv]
          congr 1
        · simp only [dif_neg hv]
          congr 1
          ext
          simp only [Fin.val_last]
          omega
      right_inv := fun p => by
        ext v
        · simp only [Fin.val_castSucc, v.isLt, ↓reduceDIte, Fin.eta]
        · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] }
  have hbij :
      (∑ κ : Fin (a + 2 + 1 - 1) → Fin N,
          if ∀ u v : Fin (a + 2 + 1 - 1), (OMA.S_arxiv_2405_01166.theta a 2 1).Adj u v → κ u ≠ κ v
          then ∏ v : Fin (a + 2 + 1 - 1), x (κ v)
          else 0) =
        ∑ p : (Fin (a + 1) → Fin N) × Fin N,
          if (∀ t : Fin a, p.1 t.castSucc ≠ p.1 t.succ) ∧
              p.1 0 ≠ p.1 (Fin.last a) ∧ p.2 ≠ p.1 0 ∧ p.2 ≠ p.1 (Fin.last a)
          then (∏ v : Fin (a + 1), x (p.1 v)) * x p.2
          else 0 := by
    refine Fintype.sum_equiv e _ _ fun κ => ?_
    have hiff := proper_theta_a_2_1_iff a N ha κ
    have hprod :
        (∏ v : Fin (a + 2), x (κ v)) =
          (∏ v : Fin (a + 1), x (κ v.castSucc)) * x (κ (Fin.last (a + 1))) :=
      Fin.prod_univ_castSucc (fun v : Fin (a + 2) => x (κ v))
    simp only [e, Equiv.coe_fn_mk]
    by_cases h : ∀ u v : Fin (a + 2 + 1 - 1), (OMA.S_arxiv_2405_01166.theta a 2 1).Adj u v → κ u ≠ κ v
    · rw [if_pos h, if_pos (hiff.mp h)]
      exact hprod
    · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
  rw [hbij, Fintype.sum_prod_type]
  have hinner : ∀ κ' : Fin (a + 1) → Fin N,
      (∑ c : Fin N,
          if (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧
              κ' 0 ≠ κ' (Fin.last a) ∧ c ≠ κ' 0 ∧ c ≠ κ' (Fin.last a)
          then (∏ v : Fin (a + 1), x (κ' v)) * x c
          else 0) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          if (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 = i ∧ κ' (Fin.last a) = j
          then (esPoly x 1 - x i - x j) * ∏ v : Fin (a + 1), x (κ' v)
          else 0 := by
    intro κ'
    by_cases hgood : (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 ≠ κ' (Fin.last a)
    · have hlhs :
          (∑ c : Fin N,
              if (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧
                  κ' 0 ≠ κ' (Fin.last a) ∧ c ≠ κ' 0 ∧ c ≠ κ' (Fin.last a)
              then (∏ v : Fin (a + 1), x (κ' v)) * x c
              else 0) =
            (esPoly x 1 - x (κ' 0) - x (κ' (Fin.last a))) * ∏ v : Fin (a + 1), x (κ' v) := by
        have hset :
            (Finset.univ.erase (κ' 0)).erase (κ' (Fin.last a)) =
              Finset.univ.filter (fun c : Fin N => c ≠ κ' 0 ∧ c ≠ κ' (Fin.last a)) := by
          ext c
          simp [and_comm]
        have hsum_c :
            ∑ c ∈ (Finset.univ.erase (κ' 0)).erase (κ' (Fin.last a)), x c =
              esPoly x 1 - x (κ' 0) - x (κ' (Fin.last a)) := by
          have hjmem : κ' (Fin.last a) ∈ Finset.univ.erase (κ' 0) :=
            Finset.mem_erase.mpr ⟨hgood.2.symm, Finset.mem_univ _⟩
          rw [Finset.sum_erase_eq_sub hjmem, Finset.sum_erase_eq_sub (Finset.mem_univ _),
            ← esPoly_one]
        rw [← hsum_c, Finset.sum_mul, hset, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ κ' 0 ∧ c ≠ κ' (Fin.last a)
        · rw [if_pos ⟨hgood.1, hgood.2, hc.1, hc.2⟩, if_pos hc, mul_comm]
        · rw [if_neg (by tauto), if_neg hc]
      rw [hlhs]
      symm
      rw [Finset.sum_eq_single (κ' 0)]
      · have hjmem : κ' (Fin.last a) ∈ Finset.univ.erase (κ' 0) :=
          Finset.mem_erase.mpr ⟨hgood.2.symm, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (κ' (Fin.last a))]
        · rw [if_pos ⟨hgood.1, rfl, rfl⟩]
        · intro j _ hjne
          rw [if_neg]
          rintro ⟨_, _, heq⟩
          exact hjne heq.symm
        · intro hnot
          exact absurd hjmem hnot
      · intro i _ hine
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        rintro ⟨_, heq, _⟩
        exact hine heq.symm
      · intro hnot
        exact absurd (Finset.mem_univ (κ' 0)) hnot
    · have hlhs :
          (∑ c : Fin N,
              if (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧
                  κ' 0 ≠ κ' (Fin.last a) ∧ c ≠ κ' 0 ∧ c ≠ κ' (Fin.last a)
              then (∏ v : Fin (a + 1), x (κ' v)) * x c
              else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        rw [if_neg (by tauto)]
      rw [hlhs]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      rintro ⟨hp, rfl, rfl⟩
      exact hgood ⟨hp, (Finset.mem_erase.mp hj).1.symm⟩
  simp_rw [hinner]
  rw [Finset.sum_comm]
  unfold theta21Poly
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pathWeight_eq_sum x a i j, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  by_cases hc : (∀ t : Fin a, κ' t.castSucc ≠ κ' t.succ) ∧ κ' 0 = i ∧ κ' (Fin.last a) = j
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, mul_zero]

/-! ### Formal power series generating function for theta21Poly -/

private noncomputable def Z (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X

private noncomputable def xS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    PowerSeries R :=
  PowerSeries.C (x i)

private noncomputable def dS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    PowerSeries R :=
  1 + xS x i * Z R

private noncomputable def uS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    PowerSeries R :=
  PowerSeries.invOfUnit (dS x i) 1

private noncomputable def aS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    PowerSeries R :=
  xS x i * uS x i

private noncomputable def ES {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : PowerSeries R :=
  ∏ i : Fin N, dS x i

private noncomputable def E'S {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : PowerSeries R :=
  PowerSeries.derivative R (ES x)

private noncomputable def E''S {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : PowerSeries R :=
  PowerSeries.derivative R (E'S x)

private noncomputable def QS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : PowerSeries R :=
  ES x - Z R * E'S x

private noncomputable def GS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i j : Fin N) :
    PowerSeries R :=
  PowerSeries.mk fun a => pathWeight x a i j

private noncomputable def SS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    PowerSeries R :=
  ∑ j : Fin N, GS x i j

private noncomputable def FS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : PowerSeries R :=
  PowerSeries.mk fun a => theta21Poly x a

private lemma coeff_prod_one_add_subset {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R)
    (s : Finset (Fin N)) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, dS x i) = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ m =>
      have hempty : Finset.powersetCard (m + 1) (∅ : Finset (Fin N)) = ∅ := by
        ext u
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        simp
      simp [hempty]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hmul :
        dS x a * (∏ i ∈ t, dS x i) =
          (∏ i ∈ t, dS x i) + xS x a * (Z R * ∏ i ∈ t, dS x i) := by
      unfold dS
      ring
    rw [hmul, map_add]
    cases k with
    | zero =>
      simp only [xS, Z, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
        ih 0, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
    | succ m =>
      simp only [xS, Z, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [ih (m + 1), ih m, Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image, Finset.mul_sum]
        · congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
          rw [Finset.prod_insert hau]
        · intro u₁ hu₁ u₂ hu₂ heq
          have ha₁ : a ∉ u₁ := fun h => ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have ha₂ : a ∉ u₂ := fun h => ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          have := congrArg (fun w => w.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₂ with ⟨v, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hu₁).1 (Finset.mem_insert_self a v))

private lemma coeff_ES {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (k : ℕ) :
    PowerSeries.coeff k (ES x) = esPoly x k :=
  coeff_prod_one_add_subset x Finset.univ k

private lemma dS_mul_uS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    dS x i * uS x i = 1 :=
  PowerSeries.mul_invOfUnit (dS x i) 1 (by simp [dS, Z])

private lemma Z_mul_aS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    Z R * aS x i = 1 - uS x i := by
  have h := dS_mul_uS x i
  unfold dS at h
  unfold aS
  linear_combination h

private lemma E'S_eq {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    E'S x = ES x * ∑ i : Fin N, aS x i :=
  OMA.R_arxiv_2405_01166_R2.derivative_prod_one_add_C_mul_X x

private lemma E''S_eq {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    E''S x = ES x * ((∑ i : Fin N, aS x i) ^ 2 - ∑ i : Fin N, (aS x i) ^ 2) :=
  OMA.R_arxiv_2405_01166_R2.derivative_derivative_prod_one_add_C_mul_X x

private lemma dS_mul_GS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i j : Fin N) :
    dS x j * GS x i j = (if i = j then xS x i else 0) + xS x j * Z R * SS x i := by
  ext n
  have hlhs : dS x j * GS x i j = GS x i j + xS x j * (Z R * GS x i j) := by
    unfold dS
    ring
  have hrhs : xS x j * Z R * SS x i = xS x j * (Z R * SS x i) := by ring
  rw [hlhs, hrhs, map_add, map_add]
  cases n with
  | zero =>
    simp only [xS, Z, GS, SS, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
      add_zero, PowerSeries.coeff_mk, pathWeight]
    split_ifs <;> simp
  | succ m =>
    have hconst : PowerSeries.coeff (m + 1) (if i = j then xS x i else 0) = 0 := by
      split_ifs <;> simp [xS]
    rw [hconst, zero_add]
    simp only [xS, Z, GS, SS, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, map_sum]
    change x j * (∑ k ∈ Finset.univ.erase j, pathWeight x m i k) + x j * pathWeight x m i j =
      x j * ∑ k : Fin N, pathWeight x m i k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring

private lemma GS_eq {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i j : Fin N) :
    GS x i j = (if i = j then aS x i else 0) + Z R * aS x j * SS x i := by
  have h := congrArg (uS x j * ·) (dS_mul_GS x i j)
  have hdu : uS x j * dS x j = 1 := by
    rw [mul_comm]
    exact dS_mul_uS x j
  have h1 : uS x j * (dS x j * GS x i j) = GS x i j := by
    rw [← mul_assoc, hdu, one_mul]
  rw [h1, mul_add] at h
  rw [h]
  congr 1
  · split_ifs with hij
    · subst hij
      unfold aS
      ring
    · simp
  · unfold aS
    ring

private lemma QS_mul_SS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    QS x * SS x i = ES x * aS x i := by
  have hsum : SS x i = aS x i + (Z R * ∑ j : Fin N, aS x j) * SS x i := by
    conv_lhs => unfold SS
    simp_rw [GS_eq x i]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [← Finset.sum_mul, Finset.mul_sum]
  have h1 : (1 - Z R * ∑ j : Fin N, aS x j) * SS x i = aS x i := by
    linear_combination hsum
  have hQ : QS x = ES x * (1 - Z R * ∑ j : Fin N, aS x j) := by
    unfold QS
    rw [E'S_eq]
    ring
  rw [hQ, mul_assoc, h1]

private lemma QS_mul_GS_of_ne {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R)
    (i j : Fin N) (hne : i ≠ j) :
    QS x * GS x i j = Z R * ES x * aS x i * aS x j := by
  have hG := GS_eq x i j
  rw [if_neg hne, zero_add] at hG
  calc QS x * GS x i j
      = QS x * (Z R * aS x j * SS x i) := by rw [hG]
    _ = Z R * aS x j * (QS x * SS x i) := by ring
    _ = Z R * aS x j * (ES x * aS x i) := by rw [QS_mul_SS]
    _ = Z R * ES x * aS x i * aS x j := by ring

private lemma FS_eq_sum {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    FS x =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (PowerSeries.C (esPoly x 1) - xS x i - xS x j) * GS x i j := by
  ext n
  simp only [FS, GS, xS, PowerSeries.coeff_mk, map_sum, theta21Poly]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, ← map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

private lemma Z_mul_QS_mul_FS {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    Z R * QS x * FS x =
      PowerSeries.C (esPoly x 1) * ((Z R) ^ 2 * E''S x - 2 * Z R * E'S x + 2 * ES x) +
        2 * Z R * E''S x - 2 * E'S x := by
  set e1S : PowerSeries R := PowerSeries.C (esPoly x 1)
  set A : PowerSeries R := ∑ i : Fin N, aS x i
  set B : PowerSeries R := ∑ i : Fin N, (aS x i) ^ 2
  set C1 : PowerSeries R := ∑ i : Fin N, xS x i * aS x i
  set C2 : PowerSeries R := ∑ i : Fin N, xS x i * (aS x i) ^ 2
  have he1 : ∑ i : Fin N, xS x i = e1S := by
    simp only [e1S, xS, esPoly_one, map_sum]
  have hZC1 : Z R * C1 = e1S - A := by
    simp only [C1, A, Finset.mul_sum, ← he1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := Z_mul_aS x i
    have hx : Z R * (xS x i * aS x i) = xS x i * (Z R * aS x i) := by ring
    rw [hx, hz]
    unfold aS
    ring
  have hZC2 : Z R * C2 = C1 - B := by
    simp only [C2, C1, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := Z_mul_aS x i
    have hx : Z R * (xS x i * (aS x i) ^ 2) = (xS x i * aS x i) * (Z R * aS x i) := by ring
    rw [hx, hz]
    unfold aS
    ring
  have hQF : QS x * FS x = Z R * ES x * (e1S * (A ^ 2 - B) - 2 * A * C1 + 2 * C2) := by
    rw [FS_eq_sum, Finset.mul_sum]
    have hstep1 :
        (∑ i : Fin N, QS x *
            ∑ j ∈ Finset.univ.erase i, (e1S - xS x i - xS x j) * GS x i j) =
          Z R * ES x *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              (e1S - xS x i - xS x j) * aS x i * aS x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      calc QS x * ((e1S - xS x i - xS x j) * GS x i j)
          = (e1S - xS x i - xS x j) * (QS x * GS x i j) := by ring
        _ = (e1S - xS x i - xS x j) * (Z R * ES x * aS x i * aS x j) := by
            rw [QS_mul_GS_of_ne x i j hne]
        _ = Z R * ES x * ((e1S - xS x i - xS x j) * aS x i * aS x j) := by ring
    rw [hstep1]
    congr 1
    have hsub_diag :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (e1S - xS x i - xS x j) * aS x i * aS x j) =
          (∑ i : Fin N, ∑ j : Fin N, (e1S - xS x i - xS x j) * aS x i * aS x j) -
            ∑ i : Fin N, (e1S - xS x i - xS x i) * aS x i * aS x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hsub_diag]
    have hfull :
        (∑ i : Fin N, ∑ j : Fin N, (e1S - xS x i - xS x j) * aS x i * aS x j) =
          e1S * A ^ 2 - 2 * A * C1 := by
      have hexp : ∀ i j : Fin N,
          (e1S - xS x i - xS x j) * aS x i * aS x j =
            e1S * (aS x i * aS x j) - (xS x i * aS x i) * aS x j -
              aS x i * (xS x j * aS x j) := by
        intro i j
        ring
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change e1S * (A * A) - C1 * A - A * C1 = e1S * A ^ 2 - 2 * A * C1
      ring
    have hdiag :
        (∑ i : Fin N, (e1S - xS x i - xS x i) * aS x i * aS x i) =
          e1S * B - 2 * C2 := by
      have hexp : ∀ i : Fin N,
          (e1S - xS x i - xS x i) * aS x i * aS x i =
            e1S * (aS x i) ^ 2 - 2 * (xS x i * (aS x i) ^ 2) := by
        intro i
        ring
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hfull, hdiag]
    ring
  have hE' : ES x * A = E'S x := (E'S_eq x).symm
  have hE'' : ES x * (A ^ 2 - B) = E''S x := (E''S_eq x).symm
  have hZQF : Z R * QS x * FS x = Z R * (QS x * FS x) := by ring
  rw [hZQF, hQF]
  linear_combination
    ((Z R) ^ 2 * e1S + 2 * Z R) * hE''
    + (-2 * Z R * ES x * A) * hZC1
    + (2 * Z R * ES x) * hZC2
    + (2 * ES x) * hZC1
    + (-2 * (Z R * e1S + 1)) * hE'

/-! ### Coefficient extraction and positive recurrence -/

private lemma coeff_E'S {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (k : ℕ) :
    PowerSeries.coeff k (E'S x) = ((k + 1 : ℕ) : R) * esPoly x (k + 1) := by
  unfold E'S
  rw [PowerSeries.coeff_derivative, coeff_ES, mul_comm]
  push_cast
  rfl

private lemma coeff_E''S {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (k : ℕ) :
    PowerSeries.coeff k (E''S x) =
      ((k + 1 : ℕ) : R) * ((k + 2 : ℕ) : R) * esPoly x (k + 2) := by
  unfold E''S
  rw [PowerSeries.coeff_derivative, coeff_E'S]
  push_cast
  ring

private lemma coeff_QS_zero {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    PowerSeries.coeff 0 (QS x) = 1 := by
  unfold QS Z
  rw [map_sub, coeff_ES, esPoly_zero, PowerSeries.coeff_zero_X_mul, sub_zero]

private lemma coeff_QS_succ {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (QS x) = -(((m : ℕ) : R) * esPoly x (m + 1)) := by
  unfold QS Z
  rw [map_sub, coeff_ES, PowerSeries.coeff_succ_X_mul, coeff_E'S]
  push_cast
  ring

private lemma coeff_QS_one {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    PowerSeries.coeff 1 (QS x) = 0 := by
  simpa using coeff_QS_succ x 0

private lemma theta21Poly_recurrence {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R)
    (a : ℕ) (ha : 1 ≤ a) :
    theta21Poly x a =
      ((a * (a - 1) : ℕ) : R) * (esPoly x (a + 1) * esPoly x 1) +
        ((2 * a * (a + 2) : ℕ) : R) * esPoly x (a + 2) +
        ∑ k ∈ Finset.Ico 2 a, ((k - 1 : ℕ) : R) * (esPoly x k * theta21Poly x (a - k)) := by
  have hcoeff := congrArg (PowerSeries.coeff (a + 1)) (Z_mul_QS_mul_FS x)
  have hlhs :
      PowerSeries.coeff (a + 1) (Z R * QS x * FS x) =
        theta21Poly x a -
          ∑ k ∈ Finset.Ico 2 a, ((k - 1 : ℕ) : R) * (esPoly x k * theta21Poly x (a - k)) := by
    have hassoc : Z R * QS x * FS x = Z R * (QS x * FS x) := by ring
    rw [hassoc]
    unfold Z
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image,
      Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)]
    simp only [FS, PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ, Nat.sub_self, theta21Poly_zero, mul_zero, add_zero]
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.sub_zero, coeff_QS_zero, one_mul, add_comm]
    cases m with
    | zero =>
      simp
    | succ r =>
      rw [Finset.sum_range_succ', coeff_QS_one, zero_mul, add_zero]
      have hico :
          (∑ k ∈ Finset.range r,
              PowerSeries.coeff (k + 1 + 1) (QS x) * theta21Poly x (r + 1 + 1 - (k + 1 + 1))) =
            -(∑ k ∈ Finset.Ico 2 (r + 1 + 1),
              ((k - 1 : ℕ) : R) * (esPoly x k * theta21Poly x (r + 1 + 1 - k))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]
          omega
        · intro k₁ _ k₂ _ heq
          omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          refine ⟨b - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          have hsub : k + 2 - 1 = k + 1 := by omega
          rw [hsub]
          change PowerSeries.coeff (k + 1 + 1) (QS x) * theta21Poly x (r + 1 + 1 - (k + 2)) =
            -(((k + 1 : ℕ) : R) * (esPoly x (k + 2) * theta21Poly x (r + 1 + 1 - (k + 2))))
          rw [coeff_QS_succ x (k + 1)]
          ring
      rw [hico, ← sub_eq_add_neg]
  have hrhs :
      PowerSeries.coeff (a + 1)
        (PowerSeries.C (esPoly x 1) * ((Z R) ^ 2 * E''S x - 2 * Z R * E'S x + 2 * ES x) +
          2 * Z R * E''S x - 2 * E'S x) =
        ((a * (a - 1) : ℕ) : R) * (esPoly x (a + 1) * esPoly x 1) +
          ((2 * a * (a + 2) : ℕ) : R) * esPoly x (a + 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have hpow2 : (Z R) ^ 2 * E''S x = Z R * (Z R * E''S x) := by ring
    have h2Z1 : 2 * Z R * E'S x = PowerSeries.C (2 : R) * (Z R * E'S x) := by
      rw [map_ofNat]
      ring
    have h2E : 2 * ES x = PowerSeries.C (2 : R) * ES x := by
      rw [map_ofNat]
    have h2Z2 : 2 * Z R * E''S x = PowerSeries.C (2 : R) * (Z R * E''S x) := by
      rw [map_ofNat]
      ring
    have h2E' : 2 * E'S x = PowerSeries.C (2 : R) * E'S x := by
      rw [map_ofNat]
    rw [hpow2, h2Z1, h2E, h2Z2, h2E']
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    unfold Z
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_E''S, coeff_E'S, coeff_ES, coeff_E''S, coeff_E'S]
    have hsub1 : m + 1 - 1 = m := by omega
    have ha2 : m + 1 + 1 = m + 2 := by omega
    have ha3 : m + 1 + 2 = m + 3 := by omega
    rw [hsub1, ha2, ha3]
    push_cast
    ring
  rw [hlhs, hrhs] at hcoeff
  linear_combination hcoeff

/-! ### Specialization to MvPolynomial and strong induction for e-positivity -/

private lemma theta21Poly_epos (N : ℕ) :
    ∀ a : ℕ, 1 ≤ a →
      ∃ coef : Nat.Partition (a + 2) → ℚ, (∀ l, 0 ≤ coef l) ∧
        theta21Poly (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ)) a =
          ∑ l : Nat.Partition (a + 2), coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    have hrec := theta21Poly_recurrence
      (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ)) a ha
    have hes : ∀ k : ℕ,
        esPoly (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ)) k =
          MvPolynomial.esymm (Fin N) ℚ k := fun _ => rfl
    have hcast : ∀ (n : ℕ) (P : MvPolynomial (Fin N) ℚ),
        ((n : ℕ) : MvPolynomial (Fin N) ℚ) * P = ((n : ℕ) : ℚ) • P := by
      intro n P
      rw [Algebra.smul_def, map_natCast]
    simp_rw [hes, hcast] at hrec
    rw [hrec]
    refine OMA.R_arxiv_2405_01166_R2.epos_add N (a + 2) ?_ ?_
    · refine OMA.R_arxiv_2405_01166_R2.epos_add N (a + 2) ?_ ?_
      · exact OMA.R_arxiv_2405_01166_R2.epos_smul N (a + 2) (Nat.cast_nonneg _)
          (OMA.R_arxiv_2405_01166_R2.epos_mul N (a + 1) 1
            (OMA.R_arxiv_2405_01166_R2.epos_esymm N (a + 1))
            (OMA.R_arxiv_2405_01166_R2.epos_esymm N 1))
      · exact OMA.R_arxiv_2405_01166_R2.epos_smul N (a + 2) (Nat.cast_nonneg _)
          (OMA.R_arxiv_2405_01166_R2.epos_esymm N (a + 2))
    · refine OMA.R_arxiv_2405_01166_R2.epos_sum N (a + 2) (Finset.Ico 2 a) _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hsub_lt : a - k < a := by omega
      have hsub_ge : 1 ≤ a - k := by omega
      have hdeg : k + (a - k + 2) = a + 2 := by omega
      exact OMA.R_arxiv_2405_01166_R2.epos_smul N (a + 2) (Nat.cast_nonneg _)
        (OMA.R_arxiv_2405_01166_R2.epos_cast N (k + (a - k + 2)) (a + 2) hdeg
          (OMA.R_arxiv_2405_01166_R2.epos_esymm_mul N k (a - k + 2)
            (ih (a - k) hsub_lt hsub_ge)))

/-- Complete proof of step H1: every theta graph `θ_{a, 2, 1}` (`a ≥ 2`) is e-positive. -/
theorem OMA.solution : OMA.R_arxiv_2405_01166_R2.H1 := by
  intro a ha
  unfold OMA.S_arxiv_2405_01166.EPositive
  change ∃ coef : Nat.Partition (a + 2) → ℚ, (∀ l, 0 ≤ coef l) ∧
    OMA.S_arxiv_2405_01166.chromSymm (OMA.S_arxiv_2405_01166.theta a 2 1) (a + 2) =
      ∑ l : Nat.Partition (a + 2), coef l • OMA.S_arxiv_2405_01166.eProd (a + 2) l
  have hchrom :
      OMA.S_arxiv_2405_01166.chromSymm (OMA.S_arxiv_2405_01166.theta a 2 1) (a + 2) =
        theta21Poly (fun i : Fin (a + 2) => (MvPolynomial.X i : MvPolynomial (Fin (a + 2)) ℚ)) a := by
    rw [← sum_theta_a_2_1_eq a (a + 2) ha (fun i : Fin (a + 2) => MvPolynomial.X i)]
    unfold OMA.S_arxiv_2405_01166.chromSymm
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext κ
    simp
  rw [hchrom]
  exact theta21Poly_epos (a + 2) a (by omega)
