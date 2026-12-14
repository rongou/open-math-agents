import OMAStatements.S_mo_128755

namespace OMA.P_mo_128755

open OMA.S_mo_128755 Finset Polynomial

private def bsign (b : Bool) : ℚ := if b then -1 else 1

private lemma bsign_bne (a b : Bool) : bsign (a != b) = bsign a * bsign b := by
  cases a <;> cases b <;> norm_num [bsign]

private lemma sum_bool_bsign_pow (d : ℕ) :
    ∑ x : Bool, bsign x ^ d = if d % 2 = 0 then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [bsign, ite_true, ite_false, one_pow]
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow]
    simp only [Nat.mul_mod_right, ite_true]; norm_num
  · rw [pow_add, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, pow_one, one_mul]
    have : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg this]; norm_num

private lemma sum_prod_bsign {α : Type*} [DecidableEq α] {m : ℕ}
    (s : Finset α) (g : α → Fin m) :
    ∑ b : Fin m → Bool, ∏ p ∈ s, bsign (b (g p)) =
      if ∀ u : Fin m, (s.filter (fun p => g p = u)).card % 2 = 0 then (2 : ℚ) ^ m else 0 := by
  have hgroup : ∀ b : Fin m → Bool,
      ∏ p ∈ s, bsign (b (g p)) =
        ∏ u : Fin m, bsign (b u) ^ (s.filter (fun p => g p = u)).card := by
    intro b
    rw [← prod_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun u _ => ?_
    rw [prod_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), prod_const]
  simp_rw [hgroup]
  rw [← Fintype.prod_sum (fun u x => bsign x ^ (s.filter (fun p => g p = u)).card)]
  simp_rw [sum_bool_bsign_pow]
  by_cases hall : ∀ u : Fin m, (s.filter (fun p => g p = u)).card % 2 = 0
  · rw [if_pos hall]
    simp [hall]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨u, hu⟩ := hall
    exact prod_eq_zero (mem_univ u) (if_neg hu)

private lemma le_foldl_min (f : ℕ → ℕ) (L : List ℕ) (acc r : ℕ) :
    r ≤ L.foldl (fun a i => min a (f i)) acc ↔ r ≤ acc ∧ ∀ i ∈ L, r ≤ f i := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private lemma minWindowWeight_le {n m : ℕ} (k : ℕ) (a : Fin n → Bool) (b : Fin m → Bool) :
    minWindowWeight k a b ≤ n := by
  unfold minWindowWeight
  have h : ∀ (L : List ℕ) (acc : ℕ), acc ≤ n →
      L.foldl (fun x i => min x (windowWeight a b i)) acc ≤ n := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; exact ih _ (min_le_of_left_le h)
  exact h (List.range k) n le_rfl

private lemma minWindowWeight_eq_sum {n k : ℕ} (a : Fin n → Bool) (b : Fin (n + k - 1) → Bool) :
    (minWindowWeight k a b : ℚ) =
      ∑ r ∈ Finset.Icc 1 n, ∏ i : Fin k,
        if r ≤ windowWeight a b i.val then (1 : ℚ) else 0 := by
  have hle : minWindowWeight k a b ≤ n := minWindowWeight_le k a b
  have h1 : (minWindowWeight k a b : ℚ) =
      ∑ r ∈ Finset.Icc 1 n, if r ≤ minWindowWeight k a b then (1 : ℚ) else 0 := by
    rw [sum_boole]
    have hf : (Finset.Icc 1 n).filter (fun r => r ≤ minWindowWeight k a b) =
        Finset.Icc 1 (minWindowWeight k a b) := by
      ext r; simp only [mem_filter, mem_Icc]; omega
    rw [hf, Nat.card_Icc]; simp
  rw [h1]
  refine sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := (mem_Icc.1 hr).2
  have hiff : r ≤ minWindowWeight k a b ↔ ∀ i : Fin k, r ≤ windowWeight a b i.val := by
    unfold minWindowWeight
    rw [le_foldl_min]
    simp only [hrn, true_and, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  by_cases h : ∀ i : Fin k, r ≤ windowWeight a b i.val
  · rw [if_pos (hiff.2 h)]
    exact (prod_eq_one fun i _ => if_pos (h i)).symm
  · rw [if_neg (fun h' => h (hiff.1 h'))]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg (not_le.2 hi))).symm

private def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (univ.filter fun j => x j = true).card

private lemma fourier_inversion {n : ℕ} (f : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), (∑ y : Fin n → Bool, f y * ∏ j ∈ S, bsign (y j)) *
      ∏ j ∈ S, bsign (x j) = (2 : ℚ) ^ n * f x := by
  simp_rw [sum_mul, mul_assoc, ← prod_mul_distrib, ← bsign_bne]
  rw [sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ S : Finset (Fin n), f y * ∏ j ∈ S, bsign (y j != x j) =
        if y = x then (2 : ℚ) ^ n * f x else 0 := by
    intro y
    rw [← mul_sum]
    have hprod : ∑ S : Finset (Fin n), ∏ j ∈ S, bsign (y j != x j) =
        ∏ j : Fin n, (1 + bsign (y j != x j)) := by
      simp_rw [add_comm (1 : ℚ), Fintype.prod_add]
      refine sum_congr rfl fun S _ => ?_
      simp [prod_const_one]
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx
      have : ∏ j : Fin n, (1 + bsign (y j != y j)) = (2 : ℚ) ^ n := by
        simp [bsign]; norm_num
      rw [if_pos rfl, this, mul_comm]
    · rw [if_neg hyx]
      have hex : ∃ j : Fin n, y j ≠ x j := by
        by_contra! hall; exact hyx (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : 1 + bsign (y j != x j) = 0 := by
        cases h1 : y j <;> cases h2 : x j <;> simp_all [bsign]
      rw [prod_eq_zero (mem_univ j) h0, mul_zero]
  simp_rw [hinner]
  simp

private lemma coeff_one_sub_pow : ∀ m j : ℕ,
    ((1 - X : ℚ[X]) ^ m).coeff j = (-1 : ℚ) ^ j * (m.choose j : ℚ)
  | 0, 0 => by simp
  | 0, _ + 1 => by simp [Polynomial.coeff_one]
  | m + 1, 0 => by rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, sub_zero, coeff_one_sub_pow m 0]; simp
  | m + 1, j + 1 => by
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, coeff_one_sub_pow m (j + 1),
      coeff_one_sub_pow m j, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private lemma coeff_one_add_pow : ∀ m j : ℕ,
    ((1 + X : ℚ[X]) ^ m).coeff j = (m.choose j : ℚ)
  | 0, 0 => by simp
  | 0, _ + 1 => by simp [Polynomial.coeff_one]
  | m + 1, 0 => by rw [pow_succ, mul_add, mul_one, coeff_add, coeff_mul_X_zero, add_zero, coeff_one_add_pow m 0]; simp
  | m + 1, j + 1 => by
    rw [pow_succ, mul_add, mul_one, coeff_add, coeff_mul_X, coeff_one_add_pow m (j + 1),
      coeff_one_add_pow m j, Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma fourier_coeff_wt {n r : ℕ} (hr : 1 ≤ r) (S : Finset (Fin n)) :
    ∑ y : Fin n → Bool, (if r ≤ wt y then (1 : ℚ) else 0) * ∏ j ∈ S, bsign (y j) =
      signedTail n r S.card := by
  let P : ℚ[X] := (1 - X) ^ S.card * (1 + X) ^ (n - S.card)
  have hP_eq : P = ∑ y : Fin n → Bool, C (∏ j ∈ S, bsign (y j)) * X ^ wt y := by
    have h1 : P = ∏ j : Fin n, (1 + C (if j ∈ S then (-1 : ℚ) else 1) * X) := by
      rw [← prod_filter_mul_prod_filter_not univ (· ∈ S)]
      have hA : ∏ j ∈ univ.filter (· ∈ S), (1 + C (if j ∈ S then (-1 : ℚ) else 1) * X) =
          (1 - X) ^ S.card := by
        have hf : univ.filter (· ∈ S) = S := by ext j; simp
        rw [hf, prod_congr rfl (g := fun _ => 1 - X) (fun j hj => by simp [hj, sub_eq_add_neg]),
          prod_const]
      have hB : ∏ j ∈ univ.filter (· ∉ S), (1 + C (if j ∈ S then (-1 : ℚ) else 1) * X) =
          (1 + X) ^ (n - S.card) := by
        have hf : univ.filter (· ∉ S) = Sᶜ := by ext j; simp
        have hcard : (univ.filter (· ∉ S)).card = n - S.card := by
          rw [hf, card_compl, Fintype.card_fin]
        rw [prod_congr rfl (g := fun _ => 1 + X) (fun j hj => by simp [(mem_filter.1 hj).2]),
          prod_const, hcard]
      rw [hA, hB]
    rw [h1]
    have hstep : ∏ j : Fin n, (1 + C (if j ∈ S then (-1 : ℚ) else 1) * X) =
        ∏ j : Fin n, ∑ b : Bool, (if b then C (if j ∈ S then (-1 : ℚ) else 1) * X else 1) := by
      refine prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]; simp [add_comm]
    rw [hstep, Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    have hprod_y : ∏ j : Fin n, (if y j then C (if j ∈ S then (-1 : ℚ) else 1) * X else 1) =
        (∏ j : Fin n, C (if j ∈ S then bsign (y j) else 1)) * ∏ j : Fin n, (if y j then X else 1) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      cases hy : y j <;> by_cases hj : j ∈ S <;> simp [bsign, hj]
    rw [hprod_y, ← map_prod, prod_ite_mem, univ_inter]
    congr 1
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    rfl
  have hsum_coeff : ∑ y : Fin n → Bool, (if r ≤ wt y then (1 : ℚ) else 0) * ∏ j ∈ S, bsign (y j) =
      ∑ d ∈ Finset.Icc r n, P.coeff d := by
    have hcoeff : ∀ d, P.coeff d =
        ∑ y ∈ univ.filter (fun y : Fin n → Bool => wt y = d), ∏ j ∈ S, bsign (y j) := by
      intro d
      rw [hP_eq, finsetSum_coeff, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      simp only [eq_comm]
    simp_rw [hcoeff]
    rw [← sum_biUnion]
    · have hset : univ.filter (fun y : Fin n → Bool => r ≤ wt y) =
          (Finset.Icc r n).biUnion (fun d => univ.filter (fun y : Fin n → Bool => wt y = d)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
        have hwt : wt y ≤ n := by
          unfold wt
          calc (univ.filter fun j => y j = true).card ≤ (univ : Finset (Fin n)).card :=
                card_filter_le _ _
            _ = n := by simp
        exact ⟨fun h => ⟨wt y, ⟨h, hwt⟩, rfl⟩, fun ⟨d, ⟨hd, _⟩, heq⟩ => heq ▸ hd⟩
      rw [← hset, sum_filter]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    · intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro y hy1 hy2
      exact hne ((mem_filter.1 hy1).2.symm.trans (mem_filter.1 hy2).2)
  rw [hsum_coeff]
  unfold signedTail
  by_cases h0 : S.card = 0
  · rw [if_pos h0]
    refine sum_congr rfl fun d _ => ?_
    simp only [P, h0, pow_zero, one_mul, Nat.sub_zero, coeff_one_add_pow]
  · rw [if_neg h0]
    let h := S.card
    let Q : ℚ[X] := (1 - X) ^ (h - 1) * (1 + X) ^ (n - h)
    have hPQ : P = (1 - X) * Q := by
      dsimp only [P, Q, h]
      rw [← mul_assoc, ← pow_succ', show h - 1 + 1 = h by omega]
    have hdeg : P.natDegree ≤ n := by
      have h1 : ((1 - X : ℚ[X]) ^ h).natDegree ≤ h := by
        calc ((1 - X : ℚ[X]) ^ h).natDegree ≤ h * (1 - X : ℚ[X]).natDegree := natDegree_pow_le
          _ ≤ h * 1 := Nat.mul_le_mul_left h (by compute_degree!)
          _ = h := mul_one h
      have h2 : ((1 + X : ℚ[X]) ^ (n - h)).natDegree ≤ n - h := by
        calc ((1 + X : ℚ[X]) ^ (n - h)).natDegree ≤ (n - h) * (1 + X : ℚ[X]).natDegree := natDegree_pow_le
          _ ≤ (n - h) * 1 := Nat.mul_le_mul_left (n - h) (by compute_degree!)
          _ = n - h := mul_one _
      have hhn : h ≤ n := by
        calc S.card ≤ (univ : Finset (Fin n)).card := card_le_univ S
          _ = n := by simp
      calc P.natDegree ≤ ((1 - X : ℚ[X]) ^ h).natDegree + ((1 + X : ℚ[X]) ^ (n - h)).natDegree :=
            natDegree_mul_le
        _ ≤ h + (n - h) := Nat.add_le_add h1 h2
        _ = n := by omega
    have hsum_all : ∑ d ∈ range (n + 1), P.coeff d = 0 := by
      have heval : P.eval 1 = ∑ d ∈ range (n + 1), P.coeff d := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
        simp
      rw [← heval]
      simp [P, h0]
    have htele : ∀ m : ℕ, ∑ d ∈ range (m + 1), P.coeff d = Q.coeff m := by
      intro m
      induction m with
      | zero =>
        simp [hPQ, sub_mul]
      | succ m ih =>
        rw [sum_range_succ, ih, hPQ, sub_mul, one_mul, coeff_sub, coeff_X_mul]
        ring
    have hsplit : ∑ d ∈ Finset.Icc r n, P.coeff d = - ∑ d ∈ range r, P.coeff d := by
      by_cases hrn : r ≤ n
      · have hunion : range (n + 1) = range r ∪ Finset.Icc r n := by
          ext d; simp only [mem_range, mem_union, mem_Icc]; omega
        have hdisj : Disjoint (range r) (Finset.Icc r n) := by
          rw [disjoint_left]; intro d h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
        rw [hunion, sum_union hdisj] at hsum_all
        linarith
      · have hIcc : Finset.Icc r n = ∅ := Finset.Icc_eq_empty (by omega)
        have hzero : ∑ d ∈ range r, P.coeff d = 0 := by
          have hunion : range r = range (n + 1) ∪ Finset.Ico (n + 1) r := by
            ext d; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdisj : Disjoint (range (n + 1)) (Finset.Ico (n + 1) r) := by
            rw [disjoint_left]; intro d h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
          rw [hunion, sum_union hdisj, hsum_all, zero_add]
          exact sum_eq_zero fun d hd =>
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by rw [mem_Ico] at hd; omega))
        rw [hIcc, hzero]; simp
    rw [hsplit, show r = (r - 1) + 1 by omega, htele (r - 1)]
    congr 1
    dsimp only [Q]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_one_sub_pow, coeff_one_add_pow]
    rfl

private lemma indicator_eq_fourier {n r : ℕ} (hr : 1 ≤ r) (x : Fin n → Bool) :
    (if r ≤ wt x then (1 : ℚ) else 0) =
      (∑ S : Finset (Fin n), signedTail n r S.card * ∏ j ∈ S, bsign (x j)) / (2 : ℚ) ^ n := by
  have hinv := fourier_inversion (fun y : Fin n → Bool => if r ≤ wt y then (1 : ℚ) else 0) x
  simp_rw [fourier_coeff_wt hr] at hinv
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [eq_div_iff h2, mul_comm, hinv]

theorem main_proof : ∀ n k : ℕ, 0 < k → expectedMin n k = exactFormula n k := by
  intro n k hk
  unfold expectedMin exactFormula
  simp_rw [minWindowWeight_eq_sum]
  have hwin : ∀ (a : Fin n → Bool) (b : Fin (n + k - 1) → Bool) (i : Fin k),
      windowWeight a b i.val = wt (fun j : Fin n => a j != b ⟨i.val + j.val, by omega⟩) := by
    intro a b i
    unfold windowWeight wt
    congr 1; ext j
    have hij : i.val + j.val < n + k - 1 := by omega
    simp [hij]
  simp_rw [hwin]
  have hprod_f : ∀ (a : Fin n → Bool) (b : Fin (n + k - 1) → Bool) (r : ℕ), 1 ≤ r →
      (∏ i : Fin k, if r ≤ wt (fun j : Fin n => a j != b ⟨i.val + j.val, by omega⟩) then (1 : ℚ) else 0) =
        (∑ e : Finset (Fin k × Fin n),
          (∏ i : Fin k, signedTail n r (e.filter (fun p => p.1 = i)).card) *
          (∏ p ∈ e, bsign (a p.2)) * (∏ p ∈ e, bsign (b ⟨p.1.val + p.2.val, by omega⟩))) /
        (2 : ℚ) ^ (n * k) := by
    intro a b r hr
    simp_rw [indicator_eq_fourier hr, prod_div_distrib, prod_const, card_univ,
      Fintype.card_fin, ← pow_mul]
    congr 1
    rw [Fintype.prod_sum]
    let φ : (Fin k → Finset (Fin n)) ≃ Finset (Fin k × Fin n) :=
      { toFun := fun f => univ.filter fun p => p.2 ∈ f p.1
        invFun := fun e i => (e.filter fun p => p.1 = i).image Prod.snd
        left_inv := fun f => by
          funext i; ext j
          simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
          exact ⟨fun ⟨i', j', ⟨h1, h2⟩, h3⟩ => by subst h2; subst h3; exact h1,
            fun h => ⟨i, j, ⟨h, rfl⟩, rfl⟩⟩
        right_inv := fun e => by
          ext ⟨i, j⟩
          simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
          exact ⟨fun ⟨i', j', ⟨h1, h2⟩, h3⟩ => by subst h2; subst h3; exact h1,
            fun h => ⟨i, j, ⟨h, rfl⟩, rfl⟩⟩ }
    refine Fintype.sum_equiv φ _ _ fun f => ?_
    rw [prod_mul_distrib]
    have hfib : ∀ i : Fin k, ((φ f).filter (fun p => p.1 = i)).card = (f i).card := by
      intro i
      refine card_bij (fun p _ => p.2) (fun p hp => by
        have h1 := mem_filter.1 hp
        have h2 := (mem_filter.1 h1.1).2
        rwa [h1.2] at h2)
        (fun p1 hp1 p2 hp2 h => Prod.ext ((mem_filter.1 hp1).2.trans (mem_filter.1 hp2).2.symm) h)
        (fun j hj => ⟨(i, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩, rfl⟩)
    simp_rw [hfib]
    rw [mul_assoc]
    congr 1
    rw [← prod_mul_distrib]
    simp_rw [← bsign_bne]
    rw [← prod_fiberwise_of_maps_to (t := (univ : Finset (Fin k))) (g := Prod.fst)
      (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun i _ => ?_
    symm
    refine prod_bij (fun p _ => p.2) (fun p hp => by
      have h1 := mem_filter.1 hp
      have h2 := (mem_filter.1 h1.1).2
      rwa [h1.2] at h2)
      (fun p1 hp1 p2 hp2 h => Prod.ext ((mem_filter.1 hp1).2.trans (mem_filter.1 hp2).2.symm) h)
      (fun j hj => ⟨(i, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩, rfl⟩)
      (fun p hp => by
        rcases p with ⟨i', j⟩
        have hi : i' = i := (mem_filter.1 hp).2
        subst hi; rfl)
  have hstep1 : ∑ a : Fin n → Bool, ∑ b : Fin (n + k - 1) → Bool,
      ∑ r ∈ Finset.Icc 1 n, ∏ i : Fin k,
        (if r ≤ wt (fun j : Fin n => a j != b ⟨i.val + j.val, by omega⟩) then (1 : ℚ) else 0) =
      (∑ r ∈ Finset.Icc 1 n, ∑ e : Finset (Fin k × Fin n),
        (∏ i : Fin k, signedTail n r (e.filter (fun p => p.1 = i)).card) *
        (∑ a : Fin n → Bool, ∏ p ∈ e, bsign (a p.2)) *
        (∑ b : Fin (n + k - 1) → Bool, ∏ p ∈ e, bsign (b ⟨p.1.val + p.2.val, by omega⟩))) /
      (2 : ℚ) ^ (n * k) := by
    have hcongr : ∀ (a : Fin n → Bool) (b : Fin (n + k - 1) → Bool), ∑ r ∈ Finset.Icc 1 n, ∏ i : Fin k,
        (if r ≤ wt (fun j : Fin n => a j != b ⟨i.val + j.val, by omega⟩) then (1 : ℚ) else 0) =
        (∑ r ∈ Finset.Icc 1 n, ∑ e : Finset (Fin k × Fin n),
          (∏ i : Fin k, signedTail n r (e.filter (fun p => p.1 = i)).card) *
          (∏ p ∈ e, bsign (a p.2)) * (∏ p ∈ e, bsign (b ⟨p.1.val + p.2.val, by omega⟩))) /
        (2 : ℚ) ^ (n * k) := by
      intro a b
      rw [sum_div]
      exact sum_congr rfl fun r hr => hprod_f a b r (mem_Icc.1 hr).1
    simp_rw [hcongr, ← sum_div]
    congr 1
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  rw [hstep1]
  simp_rw [sum_prod_bsign]
  have heven : ∀ r ∈ Finset.Icc 1 n,
      ∑ e : Finset (Fin k × Fin n),
        (∏ i : Fin k, signedTail n r (e.filter (fun p => p.1 = i)).card) *
        (if ∀ u : Fin n, (e.filter (fun p => p.2 = u)).card % 2 = 0 then (2 : ℚ) ^ n else 0) *
        (if ∀ u : Fin (n + k - 1),
          (e.filter (fun p => (⟨p.1.val + p.2.val, by omega⟩ : Fin (n + k - 1)) = u)).card % 2 = 0
          then (2 : ℚ) ^ (n + k - 1) else 0) =
      (2 : ℚ) ^ (n + (n + k - 1)) * ∑ e ∈ evenEdgeSets n k,
        ∏ i : Fin k, signedTail n r (e.filter (fun p => p.1 = i)).card := by
    intro r _
    rw [mul_sum]
    unfold evenEdgeSets
    rw [sum_filter]
    have hsub : (univ : Finset (Fin k × Fin n)).powerset = univ := by
      ext e; simp
    rw [hsub]
    refine sum_congr rfl fun e _ => ?_
    have hiff : (∀ u : Fin (n + k - 1),
        (e.filter (fun p => (⟨p.1.val + p.2.val, by omega⟩ : Fin (n + k - 1)) = u)).card % 2 = 0) ↔
        (∀ u : Fin (n + k - 1), (e.filter (fun p => p.1.val + p.2.val = u.val)).card % 2 = 0) := by
      constructor <;> intro h u <;> simpa [Fin.ext_iff] using h u
    by_cases h1 : ∀ u : Fin n, (e.filter (fun p => p.2 = u)).card % 2 = 0
    · by_cases h2 : ∀ u : Fin (n + k - 1), (e.filter (fun p => p.1.val + p.2.val = u.val)).card % 2 = 0
      · rw [if_pos h1, if_pos (hiff.2 h2), if_pos ⟨h1, h2⟩, pow_add]; ring
      · rw [if_pos h1, if_neg (fun h => h2 (hiff.1 h)), mul_zero, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, mul_zero, zero_mul, if_neg (fun h => h1 h.1)]
  rw [sum_congr rfl heven, ← mul_sum, div_div, mul_comm ((2 : ℚ) ^ (n * k)),
    ← div_div, mul_div_cancel_left₀ _ (by positivity)]

end OMA.P_mo_128755

theorem OMA.solution : type_of% @OMA.S_mo_128755.main := OMA.P_mo_128755.main_proof
