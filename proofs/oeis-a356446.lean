import OMAStatements.S_oeis_a356446

namespace OMAProof_oeis_a356446

open Finset

/-!
## Proof of OEIS A356446 (Zhi-Wei Sun, 2022)

For every `n > 5`, we construct an explicit permutation `σ` of `Fin n` with `σ 0 = 1`, `σ 1 = 0`
(i.e. `f(1) = 2`, `f(2) = 1` for `f(k+1) = σ(k)+1`) such that the adjacent products
`f(k) * f(k+1)` (`1 ≤ k < n`) are pairwise distinct and `∑ k, 1 / (f(k) * f(k+1)) = 1`.

- For `6 ≤ n ≤ 80`, we exhibit explicit verified permutations directly.
- For `n ≥ 81`, we use two arithmetic-chain templates built from the sum-preserving identity
  `1 / (a * (a + d)) + 1 / ((a + d) * d) = 1 / (a * d)`:
  1. `listT1 n` (17-element base with 7 disjoint generating edges of steps `3, 6, 6, 9, 9, 18, 18`):
     works for every `n ≥ 81` whenever `n / 9` is not pronic (`t * (t + 1)`).
  2. `listT2 n` (18-element base with 8 disjoint generating edges of steps `3, 6, 6, 9, 9, 18, 36, 36`):
     works for every `n ∈ [108, 116] ∪ [180, ∞)` (hence every `n ≥ 81` with `n / 9` pronic)
     whenever `n / 36` is not pronic.
- Since `36 = 4 * 9`, `n / 9` and `n / 36` can never both be pronic for `n ≥ 36`.
-/

/-! ### Part 1: Adjacent sums, adjacent products, and list-to-permutation bridge -/

private def adjSum : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (1 : ℚ) / ((a : ℚ) * (b : ℚ)) + adjSum (b :: t)

private def adjProds : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: t => (a * b) :: adjProds (b :: t)

private lemma adjSum_append_cons (l₁ : List ℕ) (x : ℕ) (l₂ : List ℕ) :
    adjSum (l₁ ++ x :: l₂) = adjSum (l₁ ++ [x]) + adjSum (x :: l₂) := by
  induction l₁ with
  | nil => simp [adjSum]
  | cons a t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons b t' =>
      simp only [List.cons_append, adjSum] at ih ⊢
      rw [ih]
      ring

private lemma adjSum_reverse (l : List ℕ) : adjSum l.reverse = adjSum l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons b t' =>
      simp only [List.reverse_cons]
      have h1 : (t'.reverse ++ [b]) ++ [a] = t'.reverse ++ b :: [a] := by simp
      rw [h1, adjSum_append_cons]
      simp only [List.reverse_cons] at ih
      rw [ih]
      simp only [adjSum, add_zero]
      ring

private lemma adjProds_append_cons (l₁ : List ℕ) (x : ℕ) (l₂ : List ℕ) :
    adjProds (l₁ ++ x :: l₂) = adjProds (l₁ ++ [x]) ++ adjProds (x :: l₂) := by
  induction l₁ with
  | nil => simp [adjProds]
  | cons a t ih =>
    cases t with
    | nil => simp [adjProds]
    | cons b t' =>
      simp only [List.cons_append, adjProds] at ih ⊢
      rw [ih]

private lemma adjProds_reverse (l : List ℕ) : adjProds l.reverse = (adjProds l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [adjProds]
    | cons b t' =>
      simp only [List.reverse_cons]
      have h1 : (t'.reverse ++ [b]) ++ [a] = t'.reverse ++ b :: [a] := by simp
      rw [h1, adjProds_append_cons]
      simp only [List.reverse_cons] at ih
      rw [ih]
      simp only [adjProds, List.reverse_cons, Nat.mul_comm]

private lemma adjProds_length (l : List ℕ) : (adjProds l).length = l.length - 1 := by
  induction l with
  | nil => simp [adjProds]
  | cons a t ih =>
    cases t with
    | nil => simp [adjProds]
    | cons b t' =>
      simp only [adjProds, List.length_cons] at ih ⊢
      omega

private lemma adjProds_getElem (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length) :
    (adjProds l)[i]'(by rw [adjProds_length]; omega) =
      l[i]'(by omega) * l[i + 1]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases i with
      | zero => simp [adjProds]
      | succ j =>
        simp only [adjProds, List.getElem_cons_succ]
        exact ih j (by simp only [List.length_cons] at hi ⊢; omega)

private lemma adjSum_eq_sum_range (l : List ℕ) :
    adjSum l = ∑ i ∈ Finset.range (l.length - 1),
      (1 : ℚ) / (((adjProds l).getD i 0 : ℕ) : ℚ) := by
  induction l with
  | nil => simp [adjSum]
  | cons a t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons b t' =>
      have hlen : (a :: b :: t').length - 1 = ((b :: t').length - 1) + 1 := by simp
      rw [hlen, Finset.sum_range_succ']
      simp only [adjSum, adjProds, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_mul]
      rw [ih]
      ring

private lemma exists_from_list (n : ℕ) (hn : 5 < n) (l : List ℕ)
    (hlen : l.length = n)
    (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n)
    (hsurj : ∀ x, 1 ≤ x → x ≤ n → x ∈ l)
    (h0 : l.getD 0 0 = 2)
    (h1 : l.getD 1 0 = 1)
    (hnodup : (adjProds l).Nodup)
    (hsum : adjSum l = 1) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ k : Fin n, k.val = 0 → (σ k).val = 1) ∧
      (∀ k : Fin n, k.val = 1 → (σ k).val = 0) ∧
      Set.InjOn (OMA.S_oeis_a356446.g σ) (Finset.range (n - 1) : Set ℕ) ∧
      ∑ i ∈ Finset.range (n - 1), (1 : ℚ) / OMA.S_oeis_a356446.g σ i = 1 := by
  have hget_bounds : ∀ k : Fin n, 1 ≤ l[k.val]'(by omega) ∧ l[k.val]'(by omega) ≤ n := by
    intro k
    exact hmem _ (List.getElem_mem (by omega))
  let f : Fin n → Fin n := fun k => ⟨l[k.val]'(by omega) - 1, by
    have hb := hget_bounds k; omega⟩
  have hf_surj : Function.Surjective f := by
    intro y
    have hmem_y : y.val + 1 ∈ l := hsurj (y.val + 1) (by omega) (by omega)
    obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hmem_y
    refine ⟨⟨i, by omega⟩, ?_⟩
    apply Fin.ext
    change l[i]'hi - 1 = y.val
    omega
  have hf_bij : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
  have hσ_val : ∀ (i : ℕ) (hi : i < n), (σ ⟨i, hi⟩).val + 1 = l[i]'(by omega) := by
    intro i hi
    have hb := hmem _ (List.getElem_mem (by omega : i < l.length))
    change (l[i]'(by omega) - 1) + 1 = l[i]'(by omega)
    omega
  have hg_eq : ∀ (i : ℕ) (hi : i + 1 < n),
      OMA.S_oeis_a356446.g σ i = (adjProds l)[i]'(by rw [adjProds_length]; omega) := by
    intro i hi
    simp only [OMA.S_oeis_a356446.g, dif_pos hi]
    rw [hσ_val i (by omega), hσ_val (i + 1) hi, adjProds_getElem l i (by omega)]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have h0' : l[0]'(by omega) = 2 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < l.length)] using h0
    have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [hkeq]
    have := hσ_val 0 (by omega)
    omega
  · intro k hk
    have h1' : l[1]'(by omega) = 1 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < l.length)] using h1
    have hkeq : k = ⟨1, by omega⟩ := Fin.ext hk
    rw [hkeq]
    have := hσ_val 1 (by omega)
    omega
  · intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rw [hg_eq i (by omega), hg_eq j (by omega)] at hij
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin := @hinj ⟨i, by rw [adjProds_length]; omega⟩ ⟨j, by rw [adjProds_length]; omega⟩ hij
    exact congrArg Fin.val hfin
  · calc ∑ i ∈ Finset.range (n - 1), (1 : ℚ) / OMA.S_oeis_a356446.g σ i
        = ∑ i ∈ Finset.range (l.length - 1), (1 : ℚ) / (((adjProds l).getD i 0 : ℕ) : ℚ) := by
          rw [hlen]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [hg_eq i (by omega)]
          have hlen' : i < (adjProds l).length := by rw [adjProds_length]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen']
      _ = adjSum l := (adjSum_eq_sum_range l).symm
      _ = 1 := hsum

/-! ### Part 2: Arithmetic chains and sum-preserving identities -/

private def chainUp (a d k : ℕ) : List ℕ :=
  (List.range (k + 1)).map (fun i => a + i * d)

private def intChain (a d k : ℕ) : List ℕ :=
  (List.range k).map (fun i => (a + i * d) * (a + (i + 1) * d))

private lemma chainUp_zero (a d : ℕ) : chainUp a d 0 = [a] := by
  simp [chainUp]

private lemma chainUp_succ (a d k : ℕ) :
    chainUp a d (k + 1) = a :: chainUp (a + d) d k := by
  conv_lhs =>
    rw [chainUp, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, zero_mul, add_zero]
  rw [chainUp]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  ring

private lemma chainUp_length (a d k : ℕ) : (chainUp a d k).length = k + 1 := by
  simp [chainUp]

private lemma chainUp_head (a d k : ℕ) : ∃ t, chainUp a d k = a :: t := by
  cases k with
  | zero => exact ⟨[], chainUp_zero a d⟩
  | succ k => exact ⟨chainUp (a + d) d k, chainUp_succ a d k⟩

private lemma mem_chainUp_iff (a d k x : ℕ) :
    x ∈ chainUp a d k ↔ ∃ i ≤ k, x = a + i * d := by
  simp only [chainUp, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

private lemma mem_intChain_iff (a d k x : ℕ) :
    x ∈ intChain a d k ↔ ∃ i < k, x = (a + i * d) * (a + (i + 1) * d) := by
  simp only [intChain, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

private lemma intChain_zero (a d : ℕ) : intChain a d 0 = [] := by
  simp [intChain]

private lemma intChain_succ (a d k : ℕ) :
    intChain a d (k + 1) = (a * (a + d)) :: intChain (a + d) d k := by
  conv_lhs =>
    rw [intChain, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, zero_mul, add_zero, zero_add, one_mul]
  rw [intChain]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  ring

private lemma intChain_nodup (a d k : ℕ) (hd : 0 < d) : (intChain a d k).Nodup := by
  rw [intChain, List.nodup_map_iff_inj_on List.nodup_range]
  intro i _ j _ hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : a + i * d < a + j * d := by nlinarith
    have h2 : a + (i + 1) * d ≤ a + (j + 1) * d := by nlinarith
    have hpos : 0 < a + (j + 1) * d := by nlinarith
    have hlt1 : (a + i * d) * (a + (i + 1) * d) ≤ (a + i * d) * (a + (j + 1) * d) :=
      Nat.mul_le_mul_left _ h2
    have hlt2 : (a + i * d) * (a + (j + 1) * d) < (a + j * d) * (a + (j + 1) * d) :=
      Nat.mul_lt_mul_of_pos_right h1 hpos
    omega
  · have h1 : a + j * d < a + i * d := by nlinarith
    have h2 : a + (j + 1) * d ≤ a + (i + 1) * d := by nlinarith
    have hpos : 0 < a + (i + 1) * d := by nlinarith
    have hlt1 : (a + j * d) * (a + (j + 1) * d) ≤ (a + j * d) * (a + (i + 1) * d) :=
      Nat.mul_le_mul_left _ h2
    have hlt2 : (a + j * d) * (a + (i + 1) * d) < (a + i * d) * (a + (i + 1) * d) :=
      Nat.mul_lt_mul_of_pos_right h1 hpos
    omega

private lemma adjSum_chainUp_append (a d k : ℕ) (ha : 0 < a) (hd : 0 < d) :
    adjSum (chainUp a d k ++ [d]) = (1 : ℚ) / ((a : ℚ) * (d : ℚ)) := by
  induction k generalizing a with
  | zero => simp [chainUp_zero, adjSum]
  | succ k ih =>
    rw [chainUp_succ]
    obtain ⟨t, ht⟩ := chainUp_head (a + d) d k
    have hcons : (a :: chainUp (a + d) d k) ++ [d] = a :: (a + d) :: (t ++ [d]) := by
      simp [ht]
    rw [hcons, adjSum]
    have hback : (a + d) :: (t ++ [d]) = chainUp (a + d) d k ++ [d] := by simp [ht]
    rw [hback, ih (a + d) (by omega)]
    have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have had' : ((a + d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at had' ⊢
    field_simp [ha', hd', had']
    ring

private lemma adjSum_cons_chainUp_reverse (a d k : ℕ) (ha : 0 < a) (hd : 0 < d) :
    adjSum (d :: (chainUp a d k).reverse) = (1 : ℚ) / ((d : ℚ) * (a : ℚ)) := by
  have hrev : (d :: (chainUp a d k).reverse).reverse = chainUp a d k ++ [d] := by simp
  rw [← adjSum_reverse, hrev, adjSum_chainUp_append a d k ha hd]
  ring

private lemma adjProds_chainUp_append (a d k : ℕ) :
    adjProds (chainUp a d k ++ [d]) = intChain a d k ++ [(a + k * d) * d] := by
  induction k generalizing a with
  | zero => simp [chainUp_zero, intChain_zero, adjProds]
  | succ k ih =>
    rw [chainUp_succ, intChain_succ]
    obtain ⟨t, ht⟩ := chainUp_head (a + d) d k
    have hcons : (a :: chainUp (a + d) d k) ++ [d] = a :: (a + d) :: (t ++ [d]) := by
      simp [ht]
    rw [hcons, adjProds]
    have hback : (a + d) :: (t ++ [d]) = chainUp (a + d) d k ++ [d] := by simp [ht]
    rw [hback, ih (a + d)]
    simp only [List.cons_append]
    congr 2
    ring

private lemma adjProds_cons_chainUp_reverse (a d k : ℕ) :
    adjProds (d :: (chainUp a d k).reverse) =
      (intChain a d k ++ [(a + k * d) * d]).reverse := by
  have hrev : (d :: (chainUp a d k).reverse).reverse = chainUp a d k ++ [d] := by simp
  have h1 := adjProds_reverse (d :: (chainUp a d k).reverse)
  rw [hrev, adjProds_chainUp_append] at h1
  have h2 := congrArg List.reverse h1
  simpa using h2.symm

private lemma lastVal_spec (n a d : ℕ) (hd : 0 < d) (ha : a ≤ n) :
    n < a + ((n - a) / d) * d + d ∧
    a + ((n - a) / d) * d ≤ n ∧
    (a + ((n - a) / d) * d) % d = a % d := by
  have h1 := Nat.div_add_mod (n - a) d
  have h2 := Nat.mod_lt (n - a) hd
  have h3 : d * ((n - a) / d) = ((n - a) / d) * d := Nat.mul_comm _ _
  have h4 : a + (n - a) = n := Nat.add_sub_of_le ha
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_mul_mod_self_right]

private lemma last_ne_diff_step {n L1 L2 d1 d2 : ℕ}
    (hd2 : 0 < d2) (h1 : L1 ≤ n) (h2 : n < L2 + d2) (hlt : d1 * n + d2 * d2 ≤ d2 * n) :
    L1 * d1 ≠ L2 * d2 := by
  have h1' : L1 * d1 ≤ n * d1 := Nat.mul_le_mul_right d1 h1
  have h2' : (n + 1) * d2 ≤ (L2 + d2) * d2 := Nat.mul_le_mul_right d2 h2
  nlinarith

private lemma last_ne_same_step {L1 L2 d r1 r2 : ℕ}
    (hd : 0 < d) (h1 : L1 % d = r1) (h2 : L2 % d = r2) (hne : r1 ≠ r2) :
    L1 * d ≠ L2 * d := by
  intro h
  have hL : L1 = L2 := Nat.eq_of_mul_eq_mul_right hd h
  rw [hL] at h1
  exact hne (h1.symm.trans h2)

private lemma add_mul_div_eq (a b c d : ℕ) (hd : 0 < d) :
    (a + b * d + c) / d = b + (a + c) / d := by
  have : a + b * d + c = (a + c) + d * b := by ring
  rw [this, Nat.add_mul_div_left _ _ hd, Nat.add_comm]

private lemma last_mod_mul {L d r : ℕ} (h : L % d = r) :
    (L * d) % (d * d) = (r * d) % (d * d) := by
  have h1 : L = d * (L / d) + r := by rw [← h]; exact (Nat.div_add_mod L d).symm
  rw [h1, Nat.add_mul]
  have h2 : d * (L / d) * d = (L / d) * (d * d) := by ring
  rw [h2, Nat.mul_add_mod_self_right]

/-! ### Part 3: Non-simultaneous pronic lemma & quadratic separation -/

private def IsPronic (m : ℕ) : Prop := ∃ t : ℕ, m = t * (t + 1)

private lemma not_both_pronic (n : ℕ) (hn : 36 ≤ n) :
    ¬ (IsPronic (n / 9) ∧ IsPronic (n / 36)) := by
  rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
  have hdiv : 4 * (n / 36) ≤ n / 9 ∧ n / 9 ≤ 4 * (n / 36) + 3 := by omega
  have hc1 : 1 ≤ c := by
    by_contra h
    have : c = 0 := by omega
    subst this
    omega
  by_cases hle : a ≤ 2 * c
  · nlinarith
  · nlinarith

private lemma pronic_div9_bounds (n : ℕ) (hn : 81 ≤ n) (hp : IsPronic (n / 9)) :
    (108 ≤ n ∧ n ≤ 116) ∨ 180 ≤ n := by
  obtain ⟨t, ht⟩ := hp
  have h9 : 9 ≤ t * (t + 1) := by omega
  have ht3 : 3 ≤ t := by
    by_contra h
    have : t ≤ 2 := by omega
    nlinarith
  by_cases h3 : t = 3
  · subst h3; left; omega
  · have ht4 : 4 ≤ t := by omega
    have : 20 ≤ t * (t + 1) := by nlinarith
    right; omega

private lemma prod_3_6_ne (x y : ℕ) (hy : 8 ≤ y) :
    x * (x + 3) ≠ y * (y + 6) := by
  intro h
  have hsq : (2 * y + 6) ^ 2 = (2 * x + 3) ^ 2 + 27 := by nlinarith
  have hgt : 2 * x + 3 < 2 * y + 6 := by nlinarith
  have hge : 2 * x + 4 ≤ 2 * y + 6 := by omega
  nlinarith

private lemma prod_9_18_mul3_ne (u v : ℕ) (hv : 8 ≤ v) :
    (3 * u) * (3 * u + 9) ≠ (3 * v) * (3 * v + 18) := by
  intro h
  have h1 : u * (u + 3) = v * (v + 6) := by nlinarith
  exact prod_3_6_ne u v hv h1

/-! ### Part 4: Template 1 (`listT1`, works for all `n ≥ 81` with `¬ IsPronic (n / 9)`) -/

private def listT1 (n : ℕ) : List ℕ :=
  [2, 1, 3] ++ (chainUp 7 3 ((n - 7) / 3)).reverse ++
  [8] ++ chainUp 15 18 ((n - 15) / 18) ++
  [18] ++ (chainUp 24 18 ((n - 24) / 18)).reverse ++
  [27, 4] ++ chainUp 36 9 ((n - 36) / 9) ++
  [9] ++ (chainUp 21 9 ((n - 21) / 9)).reverse ++
  chainUp 5 6 ((n - 5) / 6) ++
  [6] ++ (chainUp 14 6 ((n - 14) / 6)).reverse ++
  [12]

private lemma div_sum_T1 (n : ℕ) (hn : 36 ≤ n) :
    17 + (n - 7) / 3 + (n - 15) / 18 + (n - 24) / 18 + (n - 36) / 9 +
      (n - 21) / 9 + (n - 5) / 6 + (n - 14) / 6 = n := by
  set m := n - 36
  set q := m / 18
  set r := m % 18
  have hr : r < 18 := Nat.mod_lt m (by omega)
  have hqr : 18 * q + r = m := Nat.div_add_mod m 18
  have hn_eq : n = 36 + 18 * q + r := by omega
  have h1 : (n - 7) / 3 = 6 * q + (29 + r) / 3 := by
    rw [show n - 7 = 29 + (6 * q) * 3 + r by omega]; exact add_mul_div_eq 29 (6 * q) r 3 (by omega)
  have h2 : (n - 15) / 18 = q + (21 + r) / 18 := by
    rw [show n - 15 = 21 + q * 18 + r by omega]; exact add_mul_div_eq 21 q r 18 (by omega)
  have h3 : (n - 24) / 18 = q + (12 + r) / 18 := by
    rw [show n - 24 = 12 + q * 18 + r by omega]; exact add_mul_div_eq 12 q r 18 (by omega)
  have h4 : (n - 36) / 9 = 2 * q + r / 9 := by
    rw [show n - 36 = 0 + (2 * q) * 9 + r by omega]; simpa using add_mul_div_eq 0 (2 * q) r 9 (by omega)
  have h5 : (n - 21) / 9 = 2 * q + (15 + r) / 9 := by
    rw [show n - 21 = 15 + (2 * q) * 9 + r by omega]; exact add_mul_div_eq 15 (2 * q) r 9 (by omega)
  have h6 : (n - 5) / 6 = 3 * q + (31 + r) / 6 := by
    rw [show n - 5 = 31 + (3 * q) * 6 + r by omega]; exact add_mul_div_eq 31 (3 * q) r 6 (by omega)
  have h7 : (n - 14) / 6 = 3 * q + (22 + r) / 6 := by
    rw [show n - 14 = 22 + (3 * q) * 6 + r by omega]; exact add_mul_div_eq 22 (3 * q) r 6 (by omega)
  have hrem_all : ∀ k < 18, 17 + (29 + k) / 3 + (21 + k) / 18 + (12 + k) / 18 + k / 9 +
      (15 + k) / 9 + (31 + k) / 6 + (22 + k) / 6 = 36 + k := by decide
  have hrem := hrem_all r hr
  rw [h1, h2, h3, h4, h5, h6, h7, hn_eq]
  linarith [hrem]

private lemma listT1_length (n : ℕ) (hn : 81 ≤ n) : (listT1 n).length = n := by
  simp only [listT1, List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    chainUp_length]
  linarith [div_sum_T1 n (by omega)]

private lemma listT1_mem_sub (n : ℕ) (hn : 81 ≤ n) :
    ∀ x ∈ listT1 n, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  simp only [listT1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_reverse, mem_chainUp_iff] at hx
  rcases hx with (((((((((((((rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl) |
    ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl <;> omega

private lemma listT1_surj (n : ℕ) (hn : 81 ≤ n) :
    ∀ x, 1 ≤ x → x ≤ n → x ∈ listT1 n := by
  intro x hx1 hxn
  simp only [listT1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_reverse, mem_chainUp_iff]
  by_cases hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 ∨ x = 12 ∨ x = 18 ∨ x = 27
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; right; left; rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; left; rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; right; right; rfl
    · left; left; left; left; left; left; left; right; right; rfl
    · left; left; right; rfl
    · left; left; left; left; left; left; left; left; left; left; left; right; rfl
    · left; left; left; left; left; right; rfl
    · right; rfl
    · left; left; left; left; left; left; left; left; left; right; rfl
    · left; left; left; left; left; left; left; right; left; rfl
  · by_cases h1 : x % 3 = 1
    · left; left; left; left; left; left; left; left; left; left; left; left; right
      exact ⟨(x - 7) / 3, by omega, by omega⟩
    · by_cases h2 : x % 6 = 5
      · left; left; left; right
        exact ⟨(x - 5) / 6, by omega, by omega⟩
      · by_cases h3 : x % 6 = 2
        · left; right
          exact ⟨(x - 14) / 6, by omega, by omega⟩
        · by_cases h4 : x % 9 = 3
          · left; left; left; left; right
            exact ⟨(x - 21) / 9, by omega, by omega⟩
          · by_cases h5 : x % 9 = 0
            · left; left; left; left; left; left; right
              exact ⟨(x - 36) / 9, by omega, by omega⟩
            · by_cases h6 : x % 18 = 6
              · left; left; left; left; left; left; left; left; right
                exact ⟨(x - 24) / 18, by omega, by omega⟩
              · left; left; left; left; left; left; left; left; left; left; right
                exact ⟨(x - 15) / 18, by omega, by omega⟩

private lemma listT1_adjSum (n : ℕ) : adjSum (listT1 n) = 1 := by
  set k1 := (n - 7) / 3
  set k2 := (n - 15) / 18
  set k3 := (n - 24) / 18
  set k4 := (n - 36) / 9
  set k5 := (n - 21) / 9
  set k6 := (n - 5) / 6
  set k7 := (n - 14) / 6
  obtain ⟨t1, ht1⟩ := chainUp_head 7 3 k1
  obtain ⟨t2, ht2⟩ := chainUp_head 15 18 k2
  obtain ⟨t3, ht3⟩ := chainUp_head 24 18 k3
  obtain ⟨t4, ht4⟩ := chainUp_head 36 9 k4
  obtain ⟨t5, ht5⟩ := chainUp_head 21 9 k5
  obtain ⟨t6, ht6⟩ := chainUp_head 5 6 k6
  obtain ⟨t7, ht7⟩ := chainUp_head 14 6 k7
  have hdecomp : listT1 n =
      [2, 1] ++ 3 :: (t1.reverse ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))))) := by
    dsimp only [listT1]
    rw [show (n - 7) / 3 = k1 from rfl, show (n - 15) / 18 = k2 from rfl,
      show (n - 24) / 18 = k3 from rfl, show (n - 36) / 9 = k4 from rfl,
      show (n - 21) / 9 = k5 from rfl, show (n - 5) / 6 = k6 from rfl,
      show (n - 14) / 6 = k7 from rfl, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    simp [List.append_assoc]
  rw [hdecomp]
  rw [adjSum_append_cons]
  have hA : adjSum ([2, 1] ++ [3]) = 5 / 6 := by norm_num [adjSum]
  rw [hA]
  have s1 : 3 :: (t1.reverse ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))))) =
      (3 :: t1.reverse) ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))))) := by simp
  rw [s1, adjSum_append_cons, show (3 :: t1.reverse) ++ [7] = 3 :: (chainUp 7 3 k1).reverse by simp [ht1],
    adjSum_cons_chainUp_reverse 7 3 k1 (by omega) (by omega)]
  have s2 : 7 :: 8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) =
      [7, 8] ++ 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) := by simp
  rw [s2, adjSum_append_cons]
  have hB : adjSum ([7, 8] ++ [15]) = 1 / 56 + 1 / 120 := by norm_num [adjSum]
  rw [hB]
  have s3 : 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) =
      chainUp 15 18 k2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))) := by simp [ht2]
  rw [s3, adjSum_append_cons, adjSum_chainUp_append 15 18 k2 (by omega) (by omega)]
  have s4 : 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))) =
      (18 :: t3.reverse) ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))) := by simp
  rw [s4, adjSum_append_cons, show (18 :: t3.reverse) ++ [24] = 18 :: (chainUp 24 18 k3).reverse by simp [ht3],
    adjSum_cons_chainUp_reverse 24 18 k3 (by omega) (by omega)]
  have s5 : 24 :: 27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) =
      [24, 27, 4] ++ 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) := by simp
  rw [s5, adjSum_append_cons]
  have hC : adjSum ([24, 27, 4] ++ [36]) = 1 / 648 + 1 / 108 + 1 / 144 := by norm_num [adjSum]
  rw [hC]
  have s6 : 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) =
      chainUp 36 9 k4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) := by simp [ht4]
  rw [s6, adjSum_append_cons, adjSum_chainUp_append 36 9 k4 (by omega) (by omega)]
  have s7 : 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) =
      (9 :: t5.reverse) ++ 21 :: (5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) := by simp
  rw [s7, adjSum_append_cons, show (9 :: t5.reverse) ++ [21] = 9 :: (chainUp 21 9 k5).reverse by simp [ht5],
    adjSum_cons_chainUp_reverse 21 9 k5 (by omega) (by omega)]
  have s8 : 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) =
      [21] ++ 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) := by simp
  rw [s8, adjSum_append_cons]
  have hD : adjSum ([21] ++ [5]) = 1 / 105 := by norm_num [adjSum]
  rw [hD]
  have s9 : 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) =
      chainUp 5 6 k6 ++ 6 :: (t7.reverse ++ [14, 12]) := by simp [ht6]
  rw [s9, adjSum_append_cons, adjSum_chainUp_append 5 6 k6 (by omega) (by omega)]
  have s10 : 6 :: (t7.reverse ++ [14, 12]) = (6 :: t7.reverse) ++ 14 :: [12] := by simp
  rw [s10, adjSum_append_cons, show (6 :: t7.reverse) ++ [14] = 6 :: (chainUp 14 6 k7).reverse by simp [ht7],
    adjSum_cons_chainUp_reverse 14 6 k7 (by omega) (by omega)]
  norm_num [adjSum]

private def fixedProds1 : List ℕ := [2, 3, 56, 120, 648, 108, 144, 105, 168]

private def lastProds1 (n : ℕ) : List ℕ :=
  [(7 + ((n - 7) / 3) * 3) * 3,
   (15 + ((n - 15) / 18) * 18) * 18,
   (24 + ((n - 24) / 18) * 18) * 18,
   (36 + ((n - 36) / 9) * 9) * 9,
   (21 + ((n - 21) / 9) * 9) * 9,
   (5 + ((n - 5) / 6) * 6) * 6,
   (14 + ((n - 14) / 6) * 6) * 6]

private def intProds1 (n : ℕ) : List ℕ :=
  intChain 7 3 ((n - 7) / 3) ++
  intChain 15 18 ((n - 15) / 18) ++
  intChain 24 18 ((n - 24) / 18) ++
  intChain 36 9 ((n - 36) / 9) ++
  intChain 21 9 ((n - 21) / 9) ++
  intChain 5 6 ((n - 5) / 6) ++
  intChain 14 6 ((n - 14) / 6)

private lemma listT1_adjProds_perm (n : ℕ) :
    (adjProds (listT1 n)).Perm (fixedProds1 ++ lastProds1 n ++ intProds1 n) := by
  set k1 := (n - 7) / 3
  set k2 := (n - 15) / 18
  set k3 := (n - 24) / 18
  set k4 := (n - 36) / 9
  set k5 := (n - 21) / 9
  set k6 := (n - 5) / 6
  set k7 := (n - 14) / 6
  obtain ⟨t1, ht1⟩ := chainUp_head 7 3 k1
  obtain ⟨t2, ht2⟩ := chainUp_head 15 18 k2
  obtain ⟨t3, ht3⟩ := chainUp_head 24 18 k3
  obtain ⟨t4, ht4⟩ := chainUp_head 36 9 k4
  obtain ⟨t5, ht5⟩ := chainUp_head 21 9 k5
  obtain ⟨t6, ht6⟩ := chainUp_head 5 6 k6
  obtain ⟨t7, ht7⟩ := chainUp_head 14 6 k7
  have hdecomp : listT1 n =
      [2, 1] ++ 3 :: (t1.reverse ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))))) := by
    dsimp only [listT1]
    rw [show (n - 7) / 3 = k1 from rfl, show (n - 15) / 18 = k2 from rfl,
      show (n - 24) / 18 = k3 from rfl, show (n - 36) / 9 = k4 from rfl,
      show (n - 21) / 9 = k5 from rfl, show (n - 5) / 6 = k6 from rfl,
      show (n - 14) / 6 = k7 from rfl, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    simp [List.append_assoc]
  have hprods : adjProds (listT1 n) =
      [2, 3] ++ (intChain 7 3 k1 ++ [(7 + k1 * 3) * 3]).reverse ++
      [56, 120] ++ (intChain 15 18 k2 ++ [(15 + k2 * 18) * 18]) ++
      (intChain 24 18 k3 ++ [(24 + k3 * 18) * 18]).reverse ++
      [648, 108, 144] ++ (intChain 36 9 k4 ++ [(36 + k4 * 9) * 9]) ++
      (intChain 21 9 k5 ++ [(21 + k5 * 9) * 9]).reverse ++
      [105] ++ (intChain 5 6 k6 ++ [(5 + k6 * 6) * 6]) ++
      (intChain 14 6 k7 ++ [(14 + k7 * 6) * 6]).reverse ++
      [168] := by
    rw [hdecomp]
    rw [adjProds_append_cons, show adjProds ([2, 1] ++ [3]) = [2, 3] from rfl]
    have s1 : 3 :: (t1.reverse ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))))) =
        (3 :: t1.reverse) ++ 7 :: (8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))))) := by simp
    rw [s1, adjProds_append_cons, show (3 :: t1.reverse) ++ [7] = 3 :: (chainUp 7 3 k1).reverse by simp [ht1],
      adjProds_cons_chainUp_reverse]
    have s2 : 7 :: 8 :: 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) =
        [7, 8] ++ 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) := by simp
    rw [s2, adjProds_append_cons, show adjProds ([7, 8] ++ [15]) = [56, 120] from rfl]
    have s3 : 15 :: (t2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))))) =
        chainUp 15 18 k2 ++ 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))) := by simp [ht2]
    rw [s3, adjProds_append_cons, adjProds_chainUp_append]
    have s4 : 18 :: (t3.reverse ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))))) =
        (18 :: t3.reverse) ++ 24 :: (27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))))) := by simp
    rw [s4, adjProds_append_cons, show (18 :: t3.reverse) ++ [24] = 18 :: (chainUp 24 18 k3).reverse by simp [ht3],
      adjProds_cons_chainUp_reverse]
    have s5 : 24 :: 27 :: 4 :: 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) =
        [24, 27, 4] ++ 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) := by simp
    rw [s5, adjProds_append_cons, show adjProds ([24, 27, 4] ++ [36]) = [648, 108, 144] from rfl]
    have s6 : 36 :: (t4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])))) =
        chainUp 36 9 k4 ++ 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) := by simp [ht4]
    rw [s6, adjProds_append_cons, adjProds_chainUp_append]
    have s7 : 9 :: (t5.reverse ++ 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) =
        (9 :: t5.reverse) ++ 21 :: (5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12]))) := by simp
    rw [s7, adjProds_append_cons, show (9 :: t5.reverse) ++ [21] = 9 :: (chainUp 21 9 k5).reverse by simp [ht5],
      adjProds_cons_chainUp_reverse]
    have s8 : 21 :: 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) =
        [21] ++ 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) := by simp
    rw [s8, adjProds_append_cons, show adjProds ([21] ++ [5]) = [105] from rfl]
    have s9 : 5 :: (t6 ++ 6 :: (t7.reverse ++ [14, 12])) =
        chainUp 5 6 k6 ++ 6 :: (t7.reverse ++ [14, 12]) := by simp [ht6]
    rw [s9, adjProds_append_cons, adjProds_chainUp_append]
    have s10 : 6 :: (t7.reverse ++ [14, 12]) = (6 :: t7.reverse) ++ 14 :: [12] := by simp
    rw [s10, adjProds_append_cons, show (6 :: t7.reverse) ++ [14] = 6 :: (chainUp 14 6 k7).reverse by simp [ht7],
      adjProds_cons_chainUp_reverse, show adjProds (14 :: [12]) = [168] from rfl]
    simp [List.append_assoc]
  rw [hprods, List.perm_iff_count]
  intro x
  dsimp only [fixedProds1, lastProds1, intProds1]
  rw [show (n - 7) / 3 = k1 from rfl, show (n - 15) / 18 = k2 from rfl,
    show (n - 24) / 18 = k3 from rfl, show (n - 36) / 9 = k4 from rfl,
    show (n - 21) / 9 = k5 from rfl, show (n - 5) / 6 = k6 from rfl,
    show (n - 14) / 6 = k7 from rfl]
  simp only [List.count_append, List.count_reverse, List.count_cons, List.count_nil]
  ring

private lemma intProds1_nodup (n : ℕ) : (intProds1 n).Nodup := by
  dsimp only [intProds1]
  have mc1 : ∀ x ∈ intChain 7 3 ((n - 7) / 3), x % 3 = 1 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
      omega
    · have : (7 + i * 3) % 2 = 0 ∨ (7 + (i + 1) * 3) % 2 = 0 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
  have mc2 : ∀ x ∈ intChain 15 18 ((n - 15) / 18), x % 27 = 9 ∧ x % 2 = 1 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (15 + i * 18) * (15 + (i + 1) * 18) = 27 * (12 * i * i + 32 * i + 18) + 9 := by ring
      omega
    · have : (15 + i * 18) * (15 + (i + 1) * 18) = 2 * (162 * i * i + 432 * i + 247) + 1 := by ring
      omega
  have mc3 : ∀ x ∈ intChain 24 18 ((n - 24) / 18), x % 27 = 9 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (24 + i * 18) * (24 + (i + 1) * 18) = 27 * (12 * i * i + 44 * i + 37) + 9 := by ring
      omega
    · have : (24 + i * 18) * (24 + (i + 1) * 18) = 2 * (162 * i * i + 594 * i + 504) := by ring
      omega
  have mc4 : ∀ x ∈ intChain 36 9 ((n - 36) / 9), x % 27 = 0 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (36 + i * 9) * (36 + (i + 1) * 9) = 27 * (3 * (4 + i) * (5 + i)) := by ring
      omega
    · have : (36 + i * 9) % 2 = 0 ∨ (36 + (i + 1) * 9) % 2 = 0 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
  have mc5 : ∀ x ∈ intChain 21 9 ((n - 21) / 9), x % 27 = 9 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
      omega
    · have : (21 + i * 9) % 2 = 0 ∨ (21 + (i + 1) * 9) % 2 = 0 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
  have mc6 : ∀ x ∈ intChain 5 6 ((n - 5) / 6), x % 3 = 1 ∧ x % 2 = 1 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (5 + i * 6) * (5 + (i + 1) * 6) = 6 * (6 * i * i + 16 * i + 9) + 1 := by ring
    omega
  have mc7 : ∀ x ∈ intChain 14 6 ((n - 14) / 6), x % 3 = 1 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (14 + i * 6) * (14 + (i + 1) * 6) = 6 * (6 * i * i + 34 * i + 46) + 4 := by ring
    omega
  have h17 : ∀ x ∈ intChain 7 3 ((n - 7) / 3), ∀ y ∈ intChain 14 6 ((n - 14) / 6), x ≠ y := by
    intro x hx y hy hxy; rw [mem_intChain_iff] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    exact prod_3_6_ne (7 + i * 3) (14 + j * 6) (by omega) (by linarith)
  have h35 : ∀ x ∈ intChain 24 18 ((n - 24) / 18), ∀ y ∈ intChain 21 9 ((n - 21) / 9), x ≠ y := by
    intro x hx y hy hxy; rw [mem_intChain_iff] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    exact prod_9_18_mul3_ne (7 + 3 * j) (8 + 6 * i) (by omega) (by linarith)
  have hnd : ∀ a d k, 0 < d → (intChain a d k).Nodup := fun a d k hd => intChain_nodup a d k hd
  simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨⟨⟨⟨hnd _ _ _ (by omega), hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩, hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩, hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩
  · intro x hx y hy; have := mc1 x hx; have := mc2 y hy; omega
  · intro x hx y hy; have := mc3 y hy; rcases hx with h | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
  · intro x hx y hy; have := mc4 y hy; rcases hx with (h | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
  · intro x hx y hy; have := mc5 y hy; rcases hx with ((h | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · exact h35 x h y hy
    · have := mc4 x h; omega
  · intro x hx y hy; have := mc6 y hy; rcases hx with (((h | h) | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
    · have := mc5 x h; omega
  · intro x hx y hy; have := mc7 y hy; rcases hx with ((((h | h) | h) | h) | h) | h
    · exact h17 x h y hy
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
    · have := mc5 x h; omega
    · have := mc6 x h; omega

private lemma lastProds1_nodup (n : ℕ) (hn : 81 ≤ n) : (lastProds1 n).Nodup := by
  dsimp only [lastProds1]
  set L1 := 7 + ((n - 7) / 3) * 3
  set L2 := 15 + ((n - 15) / 18) * 18
  set L3 := 24 + ((n - 24) / 18) * 18
  set L4 := 36 + ((n - 36) / 9) * 9
  set L5 := 21 + ((n - 21) / 9) * 9
  set L6 := 5 + ((n - 5) / 6) * 6
  set L7 := 14 + ((n - 14) / 6) * 6
  have ⟨h1a, h1b, _⟩ := lastVal_spec n 7 3 (by omega) (by omega)
  have ⟨h2a, h2b, h2c⟩ := lastVal_spec n 15 18 (by omega) (by omega)
  have ⟨h3a, h3b, h3c⟩ := lastVal_spec n 24 18 (by omega) (by omega)
  have ⟨h4a, h4b, h4c⟩ := lastVal_spec n 36 9 (by omega) (by omega)
  have ⟨h5a, h5b, h5c⟩ := lastVal_spec n 21 9 (by omega) (by omega)
  have ⟨h6a, h6b, h6c⟩ := lastVal_spec n 5 6 (by omega) (by omega)
  have ⟨h7a, h7b, h7c⟩ := lastVal_spec n 14 6 (by omega) (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨last_ne_diff_step (by omega) h1b h2a (by omega), last_ne_diff_step (by omega) h1b h3a (by omega),
      last_ne_diff_step (by omega) h1b h4a (by omega), last_ne_diff_step (by omega) h1b h5a (by omega),
      last_ne_diff_step (by omega) h1b h6a (by omega), last_ne_diff_step (by omega) h1b h7a (by omega)⟩,
    ⟨last_ne_same_step (by omega) h2c h3c (by decide),
      (last_ne_diff_step (by omega) h4b h2a (by omega)).symm, (last_ne_diff_step (by omega) h5b h2a (by omega)).symm,
      (last_ne_diff_step (by omega) h6b h2a (by omega)).symm, (last_ne_diff_step (by omega) h7b h2a (by omega)).symm⟩,
    ⟨(last_ne_diff_step (by omega) h4b h3a (by omega)).symm, (last_ne_diff_step (by omega) h5b h3a (by omega)).symm,
      (last_ne_diff_step (by omega) h6b h3a (by omega)).symm, (last_ne_diff_step (by omega) h7b h3a (by omega)).symm⟩,
    ⟨last_ne_same_step (by omega) h4c h5c (by decide),
      (last_ne_diff_step (by omega) h6b h4a (by omega)).symm, (last_ne_diff_step (by omega) h7b h4a (by omega)).symm⟩,
    ⟨(last_ne_diff_step (by omega) h6b h5a (by omega)).symm, (last_ne_diff_step (by omega) h7b h5a (by omega)).symm⟩,
    last_ne_same_step (by omega) h6c h7c (by decide)⟩

private lemma fixed_ne_last1 (n : ℕ) (hn : 81 ≤ n) :
    ∀ x ∈ fixedProds1, ∀ y ∈ lastProds1 n, x ≠ y := by
  intro x hx y hy
  dsimp only [fixedProds1, lastProds1] at hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨ha, _, hc⟩ := lastVal_spec n 7 3 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 15 18 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 24 18 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 36 9 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 21 9 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 5 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 14 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma last1_ne_int1 (n : ℕ) (hn : 81 ≤ n) (hnp : ¬ IsPronic (n / 9)) :
    ∀ x ∈ lastProds1 n, ∀ y ∈ intProds1 n, x ≠ y := by
  intro x hx y hy
  -- Every y ∈ intProds1 n satisfies ONE of three modular invariants, OR is in intChain 36 9!
  dsimp only [intProds1] at hy
  simp only [List.mem_append, mem_intChain_iff] at hy
  have hint : y % 3 = 1 ∨ y % 27 = 9 ∨ ∃ i, y = (36 + i * 9) * (36 + (i + 1) * 9) := by
    rcases hy with (((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · left; have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
      omega
    · right; left
      have : (15 + i * 18) * (15 + (i + 1) * 18) = 27 * (12 * i * i + 32 * i + 18) + 9 := by ring
      omega
    · right; left
      have : (24 + i * 18) * (24 + (i + 1) * 18) = 27 * (12 * i * i + 44 * i + 37) + 9 := by ring
      omega
    · right; right; exact ⟨i, rfl⟩
    · right; left
      have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
      omega
    · left; have : (5 + i * 6) * (5 + (i + 1) * 6) = 3 * (12 * i * i + 32 * i + 18) + 1 := by ring
      omega
    · left; have : (14 + i * 6) * (14 + (i + 1) * 6) = 3 * (12 * i * i + 68 * i + 93) + 1 := by ring
      omega
  dsimp only [lastProds1] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨_, _, hc⟩ := lastVal_spec n 7 3 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 9 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 9 * (9 * (4 + i) * (5 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 15 18 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 81 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 81 * ((4 + i) * (5 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 24 18 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 81 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 81 * ((4 + i) * (5 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 36 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · intro heq
      apply hnp
      refine ⟨4 + i, ?_⟩
      have hk : 36 + (n - 36) / 9 * 9 = 9 * (n / 9) := by omega
      have h1 : 81 * (n / 9) = 81 * ((4 + i) * (4 + i + 1)) := by linarith
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 21 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 81 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 81 * ((4 + i) * (5 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 5 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 9 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 9 * (9 * (4 + i) * (5 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 14 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | ⟨i, rfl⟩
    · omega
    · omega
    · have : ((36 + i * 9) * (36 + (i + 1) * 9)) % 9 = 0 := by
        have : (36 + i * 9) * (36 + (i + 1) * 9) = 9 * (9 * (4 + i) * (5 + i)) := by ring
        omega
      omega

private lemma listT1_adjProds_nodup (n : ℕ) (hn : 81 ≤ n) (hnp : ¬ IsPronic (n / 9)) :
    (adjProds (listT1 n)).Nodup := by
  rw [(listT1_adjProds_perm n).nodup_iff, List.nodup_append, List.nodup_append]
  refine ⟨⟨by decide, lastProds1_nodup n hn, fixed_ne_last1 n hn⟩, intProds1_nodup n, ?_⟩
  intro x hx y hy
  rw [List.mem_append] at hx
  rcases hx with hfix | hlast
  · dsimp only [fixedProds1] at hfix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfix
    dsimp only [intProds1] at hy
    simp only [List.mem_append, mem_intChain_iff] at hy
    have hint : y % 3 = 1 ∨ (y % 27 = 9 ∧ 495 ≤ y) ∨ 1008 ≤ y := by
      rcases hy with (((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
      · left; have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
        omega
      · right; left; refine ⟨?_, by nlinarith⟩
        have : (15 + i * 18) * (15 + (i + 1) * 18) = 27 * (12 * i * i + 32 * i + 18) + 9 := by ring
        omega
      · right; right; nlinarith
      · right; right; nlinarith
      · right; left; refine ⟨?_, by nlinarith⟩
        have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
        omega
      · left; have : (5 + i * 6) * (5 + (i + 1) * 6) = 3 * (12 * i * i + 32 * i + 18) + 1 := by ring
        omega
      · left; have : (14 + i * 6) * (14 + (i + 1) * 6) = 3 * (12 * i * i + 68 * i + 93) + 1 := by ring
        omega
    rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hint with h | ⟨h1, h2⟩ | h <;> omega
  · exact last1_ne_int1 n hn hnp x hlast y hy

/-! ### Part 5: Template 2 (`listT2`, works for `n ∈ [108, 116] ∪ [180, ∞)` with `¬ IsPronic (n / 36)`) -/

private def listT2 (n : ℕ) : List ℕ :=
  [2, 1, 3] ++ (chainUp 7 3 ((n - 7) / 3)).reverse ++
  [12] ++ chainUp 5 6 ((n - 5) / 6) ++
  [6] ++ (chainUp 8 6 ((n - 8) / 6)).reverse ++
  [27, 4] ++ chainUp 72 36 ((n - 72) / 36) ++
  [36] ++ (chainUp 54 36 ((n - 54) / 36)).reverse ++
  chainUp 45 18 ((n - 45) / 18) ++
  [18] ++ chainUp 15 9 ((n - 15) / 9) ++
  [9] ++ (chainUp 21 9 ((n - 21) / 9)).reverse

private lemma div_sum_T2 (n : ℕ) (hn : 72 ≤ n) :
    18 + (n - 7) / 3 + (n - 5) / 6 + (n - 8) / 6 + (n - 72) / 36 +
      (n - 54) / 36 + (n - 45) / 18 + (n - 15) / 9 + (n - 21) / 9 = n := by
  set m := n - 72
  set q := m / 36
  set r := m % 36
  have hr : r < 36 := Nat.mod_lt m (by omega)
  have hqr : 36 * q + r = m := Nat.div_add_mod m 36
  have hn_eq : n = 72 + 36 * q + r := by omega
  have h1 : (n - 7) / 3 = 12 * q + (65 + r) / 3 := by
    rw [show n - 7 = 65 + (12 * q) * 3 + r by omega]; exact add_mul_div_eq 65 (12 * q) r 3 (by omega)
  have h2 : (n - 5) / 6 = 6 * q + (67 + r) / 6 := by
    rw [show n - 5 = 67 + (6 * q) * 6 + r by omega]; exact add_mul_div_eq 67 (6 * q) r 6 (by omega)
  have h3 : (n - 8) / 6 = 6 * q + (64 + r) / 6 := by
    rw [show n - 8 = 64 + (6 * q) * 6 + r by omega]; exact add_mul_div_eq 64 (6 * q) r 6 (by omega)
  have h5 : (n - 54) / 36 = q + (18 + r) / 36 := by
    rw [show n - 54 = 18 + q * 36 + r by omega]; exact add_mul_div_eq 18 q r 36 (by omega)
  have h6 : (n - 45) / 18 = 2 * q + (27 + r) / 18 := by
    rw [show n - 45 = 27 + (2 * q) * 18 + r by omega]; exact add_mul_div_eq 27 (2 * q) r 18 (by omega)
  have h7 : (n - 15) / 9 = 4 * q + (57 + r) / 9 := by
    rw [show n - 15 = 57 + (4 * q) * 9 + r by omega]; exact add_mul_div_eq 57 (4 * q) r 9 (by omega)
  have h8 : (n - 21) / 9 = 4 * q + (51 + r) / 9 := by
    rw [show n - 21 = 51 + (4 * q) * 9 + r by omega]; exact add_mul_div_eq 51 (4 * q) r 9 (by omega)
  have hrem_all : ∀ k < 36, 18 + (65 + k) / 3 + (67 + k) / 6 + (64 + k) / 6 + (18 + k) / 36 +
      (27 + k) / 18 + (57 + k) / 9 + (51 + k) / 9 = 72 + k := by decide
  have hrem := hrem_all r hr
  rw [h1, h2, h3, h5, h6, h7, h8, hn_eq]
  linarith [hrem]

private lemma listT2_length (n : ℕ) (hn : 72 ≤ n) : (listT2 n).length = n := by
  simp only [listT2, List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    chainUp_length]
  linarith [div_sum_T2 n hn]

private lemma listT2_mem_sub (n : ℕ) (hn : 72 ≤ n) :
    ∀ x ∈ listT2 n, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  simp only [listT2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_reverse, mem_chainUp_iff] at hx
  rcases hx with ((((((((((((((rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl) |
    ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩ <;> omega

private lemma listT2_surj (n : ℕ) (hn : 72 ≤ n) :
    ∀ x, 1 ≤ x → x ≤ n → x ∈ listT2 n := by
  intro x hx1 hxn
  simp only [listT2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_reverse, mem_chainUp_iff]
  by_cases hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 9 ∨ x = 12 ∨ x = 18 ∨ x = 27 ∨ x = 36
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; left; rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; right; rfl
    · left; left; left; left; left; left; left; left; right; right; rfl
    · left; left; left; left; left; left; left; left; left; left; right; rfl
    · left; right; rfl
    · left; left; left; left; left; left; left; left; left; left; left; left; right; rfl
    · left; left; left; right; rfl
    · left; left; left; left; left; left; left; left; right; left; rfl
    · left; left; left; left; left; left; right; rfl
  · by_cases h1 : x % 3 = 1
    · left; left; left; left; left; left; left; left; left; left; left; left; left; right
      exact ⟨(x - 7) / 3, by omega, by omega⟩
    · by_cases h2 : x % 6 = 5
      · left; left; left; left; left; left; left; left; left; left; left; right
        exact ⟨(x - 5) / 6, by omega, by omega⟩
      · by_cases h3 : x % 6 = 2
        · left; left; left; left; left; left; left; left; left; right
          exact ⟨(x - 8) / 6, by omega, by omega⟩
        · by_cases h4 : x % 9 = 3
          · right
            exact ⟨(x - 21) / 9, by omega, by omega⟩
          · by_cases h5 : x % 9 = 6
            · left; left; right
              exact ⟨(x - 15) / 9, by omega, by omega⟩
            · by_cases h6 : x % 18 = 9
              · left; left; left; left; right
                exact ⟨(x - 45) / 18, by omega, by omega⟩
              · by_cases h7 : x % 36 = 18
                · left; left; left; left; left; right
                  exact ⟨(x - 54) / 36, by omega, by omega⟩
                · left; left; left; left; left; left; left; right
                  exact ⟨(x - 72) / 36, by omega, by omega⟩

private lemma listT2_adjSum (n : ℕ) : adjSum (listT2 n) = 1 := by
  set k1 := (n - 7) / 3
  set k2 := (n - 5) / 6
  set k3 := (n - 8) / 6
  set k4 := (n - 72) / 36
  set k5 := (n - 54) / 36
  set k6 := (n - 45) / 18
  set k7 := (n - 15) / 9
  set k8 := (n - 21) / 9
  obtain ⟨t1, ht1⟩ := chainUp_head 7 3 k1
  obtain ⟨t2, ht2⟩ := chainUp_head 5 6 k2
  obtain ⟨t3, ht3⟩ := chainUp_head 8 6 k3
  obtain ⟨t4, ht4⟩ := chainUp_head 72 36 k4
  obtain ⟨t5, ht5⟩ := chainUp_head 54 36 k5
  obtain ⟨t6, ht6⟩ := chainUp_head 45 18 k6
  obtain ⟨t7, ht7⟩ := chainUp_head 15 9 k7
  obtain ⟨t8, ht8⟩ := chainUp_head 21 9 k8
  have hdecomp : listT2 n =
      [2, 1] ++ 3 :: (t1.reverse ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))))) := by
    dsimp only [listT2]
    rw [show (n - 7) / 3 = k1 from rfl, show (n - 5) / 6 = k2 from rfl,
      show (n - 8) / 6 = k3 from rfl, show (n - 72) / 36 = k4 from rfl,
      show (n - 54) / 36 = k5 from rfl, show (n - 45) / 18 = k6 from rfl,
      show (n - 15) / 9 = k7 from rfl, show (n - 21) / 9 = k8 from rfl,
      ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
    simp [List.append_assoc]
  rw [hdecomp]
  rw [adjSum_append_cons]
  have hA : adjSum ([2, 1] ++ [3]) = 5 / 6 := by norm_num [adjSum]
  rw [hA]
  have s1 : 3 :: (t1.reverse ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))))) =
      (3 :: t1.reverse) ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))))) := by simp
  rw [s1, adjSum_append_cons, show (3 :: t1.reverse) ++ [7] = 3 :: (chainUp 7 3 k1).reverse by simp [ht1],
    adjSum_cons_chainUp_reverse 7 3 k1 (by omega) (by omega)]
  have s2 : 7 :: 12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) =
      [7, 12] ++ 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) := by simp
  rw [s2, adjSum_append_cons]
  have hB : adjSum ([7, 12] ++ [5]) = 1 / 84 + 1 / 60 := by norm_num [adjSum]
  rw [hB]
  have s3 : 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) =
      chainUp 5 6 k2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))) := by simp [ht2]
  rw [s3, adjSum_append_cons, adjSum_chainUp_append 5 6 k2 (by omega) (by omega)]
  have s4 : 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))) =
      (6 :: t3.reverse) ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))) := by simp
  rw [s4, adjSum_append_cons, show (6 :: t3.reverse) ++ [8] = 6 :: (chainUp 8 6 k3).reverse by simp [ht3],
    adjSum_cons_chainUp_reverse 8 6 k3 (by omega) (by omega)]
  have s5 : 8 :: 27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) =
      [8, 27, 4] ++ 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) := by simp
  rw [s5, adjSum_append_cons]
  have hC : adjSum ([8, 27, 4] ++ [72]) = 1 / 216 + 1 / 108 + 1 / 288 := by norm_num [adjSum]
  rw [hC]
  have s6 : 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) =
      chainUp 72 36 k4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) := by simp [ht4]
  rw [s6, adjSum_append_cons, adjSum_chainUp_append 72 36 k4 (by omega) (by omega)]
  have s7 : 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) =
      (36 :: t5.reverse) ++ 54 :: (45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) := by simp
  rw [s7, adjSum_append_cons, show (36 :: t5.reverse) ++ [54] = 36 :: (chainUp 54 36 k5).reverse by simp [ht5],
    adjSum_cons_chainUp_reverse 54 36 k5 (by omega) (by omega)]
  have s8 : 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) =
      [54] ++ 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) := by simp
  rw [s8, adjSum_append_cons]
  have hD : adjSum ([54] ++ [45]) = 1 / 2430 := by norm_num [adjSum]
  rw [hD]
  have s9 : 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) =
      chainUp 45 18 k6 ++ 18 :: (15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) := by simp [ht6]
  rw [s9, adjSum_append_cons, adjSum_chainUp_append 45 18 k6 (by omega) (by omega)]
  have s10 : 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) =
      [18] ++ 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) := by simp
  rw [s10, adjSum_append_cons]
  have hE : adjSum ([18] ++ [15]) = 1 / 270 := by norm_num [adjSum]
  rw [hE]
  have s11 : 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) =
      chainUp 15 9 k7 ++ 9 :: (t8.reverse ++ [21]) := by simp [ht7]
  rw [s11, adjSum_append_cons, adjSum_chainUp_append 15 9 k7 (by omega) (by omega)]
  rw [show 9 :: (t8.reverse ++ [21]) = 9 :: (chainUp 21 9 k8).reverse by simp [ht8],
    adjSum_cons_chainUp_reverse 21 9 k8 (by omega) (by omega)]
  norm_num

private def fixedProds2 : List ℕ := [2, 3, 84, 60, 216, 108, 288, 2430, 270]

private def lastProds2 (n : ℕ) : List ℕ :=
  [(7 + ((n - 7) / 3) * 3) * 3,
   (5 + ((n - 5) / 6) * 6) * 6,
   (8 + ((n - 8) / 6) * 6) * 6,
   (72 + ((n - 72) / 36) * 36) * 36,
   (54 + ((n - 54) / 36) * 36) * 36,
   (45 + ((n - 45) / 18) * 18) * 18,
   (15 + ((n - 15) / 9) * 9) * 9,
   (21 + ((n - 21) / 9) * 9) * 9]

private def intProds2 (n : ℕ) : List ℕ :=
  intChain 7 3 ((n - 7) / 3) ++
  intChain 5 6 ((n - 5) / 6) ++
  intChain 8 6 ((n - 8) / 6) ++
  intChain 72 36 ((n - 72) / 36) ++
  intChain 54 36 ((n - 54) / 36) ++
  intChain 45 18 ((n - 45) / 18) ++
  intChain 15 9 ((n - 15) / 9) ++
  intChain 21 9 ((n - 21) / 9)

private lemma listT2_adjProds_perm (n : ℕ) :
    (adjProds (listT2 n)).Perm (fixedProds2 ++ lastProds2 n ++ intProds2 n) := by
  set k1 := (n - 7) / 3
  set k2 := (n - 5) / 6
  set k3 := (n - 8) / 6
  set k4 := (n - 72) / 36
  set k5 := (n - 54) / 36
  set k6 := (n - 45) / 18
  set k7 := (n - 15) / 9
  set k8 := (n - 21) / 9
  obtain ⟨t1, ht1⟩ := chainUp_head 7 3 k1
  obtain ⟨t2, ht2⟩ := chainUp_head 5 6 k2
  obtain ⟨t3, ht3⟩ := chainUp_head 8 6 k3
  obtain ⟨t4, ht4⟩ := chainUp_head 72 36 k4
  obtain ⟨t5, ht5⟩ := chainUp_head 54 36 k5
  obtain ⟨t6, ht6⟩ := chainUp_head 45 18 k6
  obtain ⟨t7, ht7⟩ := chainUp_head 15 9 k7
  obtain ⟨t8, ht8⟩ := chainUp_head 21 9 k8
  have hdecomp : listT2 n =
      [2, 1] ++ 3 :: (t1.reverse ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))))) := by
    dsimp only [listT2]
    rw [show (n - 7) / 3 = k1 from rfl, show (n - 5) / 6 = k2 from rfl,
      show (n - 8) / 6 = k3 from rfl, show (n - 72) / 36 = k4 from rfl,
      show (n - 54) / 36 = k5 from rfl, show (n - 45) / 18 = k6 from rfl,
      show (n - 15) / 9 = k7 from rfl, show (n - 21) / 9 = k8 from rfl,
      ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
    simp [List.append_assoc]
  have hprods : adjProds (listT2 n) =
      [2, 3] ++ (intChain 7 3 k1 ++ [(7 + k1 * 3) * 3]).reverse ++
      [84, 60] ++ (intChain 5 6 k2 ++ [(5 + k2 * 6) * 6]) ++
      (intChain 8 6 k3 ++ [(8 + k3 * 6) * 6]).reverse ++
      [216, 108, 288] ++ (intChain 72 36 k4 ++ [(72 + k4 * 36) * 36]) ++
      (intChain 54 36 k5 ++ [(54 + k5 * 36) * 36]).reverse ++
      [2430] ++ (intChain 45 18 k6 ++ [(45 + k6 * 18) * 18]) ++
      [270] ++ (intChain 15 9 k7 ++ [(15 + k7 * 9) * 9]) ++
      (intChain 21 9 k8 ++ [(21 + k8 * 9) * 9]).reverse := by
    rw [hdecomp]
    rw [adjProds_append_cons, show adjProds ([2, 1] ++ [3]) = [2, 3] from rfl]
    have s1 : 3 :: (t1.reverse ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))))) =
        (3 :: t1.reverse) ++ 7 :: (12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))))) := by simp
    rw [s1, adjProds_append_cons, show (3 :: t1.reverse) ++ [7] = 3 :: (chainUp 7 3 k1).reverse by simp [ht1],
      adjProds_cons_chainUp_reverse]
    have s2 : 7 :: 12 :: 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) =
        [7, 12] ++ 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) := by simp
    rw [s2, adjProds_append_cons, show adjProds ([7, 12] ++ [5]) = [84, 60] from rfl]
    have s3 : 5 :: (t2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))))) =
        chainUp 5 6 k2 ++ 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))) := by simp [ht2]
    rw [s3, adjProds_append_cons, adjProds_chainUp_append]
    have s4 : 6 :: (t3.reverse ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))))) =
        (6 :: t3.reverse) ++ 8 :: (27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))))) := by simp
    rw [s4, adjProds_append_cons, show (6 :: t3.reverse) ++ [8] = 6 :: (chainUp 8 6 k3).reverse by simp [ht3],
      adjProds_cons_chainUp_reverse]
    have s5 : 8 :: 27 :: 4 :: 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) =
        [8, 27, 4] ++ 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) := by simp
    rw [s5, adjProds_append_cons, show adjProds ([8, 27, 4] ++ [72]) = [216, 108, 288] from rfl]
    have s6 : 72 :: (t4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))))) =
        chainUp 72 36 k4 ++ 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) := by simp [ht4]
    rw [s6, adjProds_append_cons, adjProds_chainUp_append]
    have s7 : 36 :: (t5.reverse ++ 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) =
        (36 :: t5.reverse) ++ 54 :: (45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])))) := by simp
    rw [s7, adjProds_append_cons, show (36 :: t5.reverse) ++ [54] = 36 :: (chainUp 54 36 k5).reverse by simp [ht5],
      adjProds_cons_chainUp_reverse]
    have s8 : 54 :: 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) =
        [54] ++ 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) := by simp
    rw [s8, adjProds_append_cons, show adjProds ([54] ++ [45]) = [2430] from rfl]
    have s9 : 45 :: (t6 ++ 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) =
        chainUp 45 18 k6 ++ 18 :: (15 :: (t7 ++ 9 :: (t8.reverse ++ [21]))) := by simp [ht6]
    rw [s9, adjProds_append_cons, adjProds_chainUp_append]
    have s10 : 18 :: 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) =
        [18] ++ 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) := by simp
    rw [s10, adjProds_append_cons, show adjProds ([18] ++ [15]) = [270] from rfl]
    have s11 : 15 :: (t7 ++ 9 :: (t8.reverse ++ [21])) =
        chainUp 15 9 k7 ++ 9 :: (t8.reverse ++ [21]) := by simp [ht7]
    rw [s11, adjProds_append_cons, adjProds_chainUp_append]
    rw [show 9 :: (t8.reverse ++ [21]) = 9 :: (chainUp 21 9 k8).reverse by simp [ht8],
      adjProds_cons_chainUp_reverse]
    simp [List.append_assoc]
  rw [hprods, List.perm_iff_count]
  intro x
  dsimp only [fixedProds2, lastProds2, intProds2]
  rw [show (n - 7) / 3 = k1 from rfl, show (n - 5) / 6 = k2 from rfl,
    show (n - 8) / 6 = k3 from rfl, show (n - 72) / 36 = k4 from rfl,
    show (n - 54) / 36 = k5 from rfl, show (n - 45) / 18 = k6 from rfl,
    show (n - 15) / 9 = k7 from rfl, show (n - 21) / 9 = k8 from rfl]
  simp only [List.count_append, List.count_reverse, List.count_cons, List.count_nil]
  ring

private lemma intProds2_nodup (n : ℕ) : (intProds2 n).Nodup := by
  dsimp only [intProds2]
  have mc1 : ∀ x ∈ intChain 7 3 ((n - 7) / 3), x % 3 = 1 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
      omega
    · have : (7 + i * 3) % 2 = 0 ∨ (7 + (i + 1) * 3) % 2 = 0 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
  have mc2 : ∀ x ∈ intChain 5 6 ((n - 5) / 6), x % 3 = 1 ∧ x % 2 = 1 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (5 + i * 6) * (5 + (i + 1) * 6) = 6 * (6 * i * i + 16 * i + 9) + 1 := by ring
    omega
  have mc3 : ∀ x ∈ intChain 8 6 ((n - 8) / 6), x % 3 = 1 ∧ x % 2 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (8 + i * 6) * (8 + (i + 1) * 6) = 6 * (6 * i * i + 22 * i + 18) + 4 := by ring
    omega
  have mc4 : ∀ x ∈ intChain 72 36 ((n - 72) / 36), x % 1296 = 0 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (72 + i * 36) * (72 + (i + 1) * 36) = 1296 * ((2 + i) * (3 + i)) := by ring
    omega
  have mc5 : ∀ x ∈ intChain 54 36 ((n - 54) / 36), x % 1296 = 972 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (54 + i * 36) * (54 + (i + 1) * 36) = 1296 * (i * i + 4 * i + 3) + 972 := by ring
    omega
  have mc6 : ∀ x ∈ intChain 45 18 ((n - 45) / 18), x % 324 = 243 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (45 + i * 18) * (45 + (i + 1) * 18) = 324 * (i * i + 6 * i + 8) + 243 := by ring
    omega
  have mc7 : ∀ x ∈ intChain 15 9 ((n - 15) / 9), x % 27 = 9 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (15 + i * 9) * (15 + (i + 1) * 9) = 27 * (3 * i * i + 13 * i + 13) + 9 := by ring
    omega
  have mc8 : ∀ x ∈ intChain 21 9 ((n - 21) / 9), x % 27 = 9 := by
    intro x hx; rw [mem_intChain_iff] at hx; rcases hx with ⟨i, _, rfl⟩
    have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
    omega
  have h13 : ∀ x ∈ intChain 7 3 ((n - 7) / 3), ∀ y ∈ intChain 8 6 ((n - 8) / 6), x ≠ y := by
    intro x hx y hy hxy; rw [mem_intChain_iff] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    exact prod_3_6_ne (7 + i * 3) (8 + j * 6) (by omega) (by linarith)
  have h78 : ∀ x ∈ intChain 15 9 ((n - 15) / 9), ∀ y ∈ intChain 21 9 ((n - 21) / 9), x ≠ y := by
    intro x hx y hy hxy; rw [mem_intChain_iff] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    have hneq : 15 + i * 9 ≠ 21 + j * 9 := by omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt <;> nlinarith
  have hnd : ∀ a d k, 0 < d → (intChain a d k).Nodup := fun a d k hd => intChain_nodup a d k hd
  simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨hnd _ _ _ (by omega), hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩, hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩, hnd _ _ _ (by omega), ?_⟩,
    hnd _ _ _ (by omega), ?_⟩, hnd _ _ _ (by omega), ?_⟩
  · intro x hx y hy; have := mc1 x hx; have := mc2 y hy; omega
  · intro x hx y hy; rcases hx with h | h
    · exact h13 x h y hy
    · have := mc2 x h; have := mc3 y hy; omega
  · intro x hx y hy; have := mc4 y hy
    rcases hx with (h | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
  · intro x hx y hy; have := mc5 y hy
    rcases hx with ((h | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
  · intro x hx y hy; have := mc6 y hy
    rcases hx with (((h | h) | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
    · have := mc5 x h; omega
  · intro x hx y hy; have := mc7 y hy
    rcases hx with ((((h | h) | h) | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
    · have := mc5 x h; omega
    · have := mc6 x h; omega
  · intro x hx y hy; have := mc8 y hy
    rcases hx with (((((h | h) | h) | h) | h) | h) | h
    · have := mc1 x h; omega
    · have := mc2 x h; omega
    · have := mc3 x h; omega
    · have := mc4 x h; omega
    · have := mc5 x h; omega
    · have := mc6 x h; omega
    · exact h78 x h y hy

private lemma lastProds2_nodup (n : ℕ) (hn : 108 ≤ n) : (lastProds2 n).Nodup := by
  dsimp only [lastProds2]
  set L1 := 7 + ((n - 7) / 3) * 3
  set L2 := 5 + ((n - 5) / 6) * 6
  set L3 := 8 + ((n - 8) / 6) * 6
  set L4 := 72 + ((n - 72) / 36) * 36
  set L5 := 54 + ((n - 54) / 36) * 36
  set L6 := 45 + ((n - 45) / 18) * 18
  set L7 := 15 + ((n - 15) / 9) * 9
  set L8 := 21 + ((n - 21) / 9) * 9
  have ⟨h1a, h1b, _⟩ := lastVal_spec n 7 3 (by omega) (by omega)
  have ⟨h2a, h2b, h2c⟩ := lastVal_spec n 5 6 (by omega) (by omega)
  have ⟨h3a, h3b, h3c⟩ := lastVal_spec n 8 6 (by omega) (by omega)
  have ⟨h4a, h4b, h4c⟩ := lastVal_spec n 72 36 (by omega) (by omega)
  have ⟨h5a, h5b, h5c⟩ := lastVal_spec n 54 36 (by omega) (by omega)
  have ⟨h6a, h6b, _⟩ := lastVal_spec n 45 18 (by omega) (by omega)
  have ⟨h7a, h7b, h7c⟩ := lastVal_spec n 15 9 (by omega) (by omega)
  have ⟨h8a, h8b, h8c⟩ := lastVal_spec n 21 9 (by omega) (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨last_ne_diff_step (by omega) h1b h2a (by omega), last_ne_diff_step (by omega) h1b h3a (by omega),
      last_ne_diff_step (by omega) h1b h4a (by omega), last_ne_diff_step (by omega) h1b h5a (by omega),
      last_ne_diff_step (by omega) h1b h6a (by omega), last_ne_diff_step (by omega) h1b h7a (by omega),
      last_ne_diff_step (by omega) h1b h8a (by omega)⟩,
    ⟨last_ne_same_step (by omega) h2c h3c (by decide),
      last_ne_diff_step (by omega) h2b h4a (by omega), last_ne_diff_step (by omega) h2b h5a (by omega),
      last_ne_diff_step (by omega) h2b h6a (by omega), last_ne_diff_step (by omega) h2b h7a (by omega),
      last_ne_diff_step (by omega) h2b h8a (by omega)⟩,
    ⟨last_ne_diff_step (by omega) h3b h4a (by omega), last_ne_diff_step (by omega) h3b h5a (by omega),
      last_ne_diff_step (by omega) h3b h6a (by omega), last_ne_diff_step (by omega) h3b h7a (by omega),
      last_ne_diff_step (by omega) h3b h8a (by omega)⟩,
    ⟨last_ne_same_step (by omega) h4c h5c (by decide),
      (last_ne_diff_step (by omega) h6b h4a (by omega)).symm, (last_ne_diff_step (by omega) h7b h4a (by omega)).symm,
      (last_ne_diff_step (by omega) h8b h4a (by omega)).symm⟩,
    ⟨(last_ne_diff_step (by omega) h6b h5a (by omega)).symm, (last_ne_diff_step (by omega) h7b h5a (by omega)).symm,
      (last_ne_diff_step (by omega) h8b h5a (by omega)).symm⟩,
    ⟨(last_ne_diff_step (by omega) h7b h6a (by omega)).symm, (last_ne_diff_step (by omega) h8b h6a (by omega)).symm⟩,
    last_ne_same_step (by omega) h7c h8c (by decide)⟩

private lemma fixed_ne_last2 (n : ℕ) (hn : (108 ≤ n ∧ n ≤ 116) ∨ 180 ≤ n) :
    ∀ x ∈ fixedProds2, ∀ y ∈ lastProds2 n, x ≠ y := by
  intro x hx y hy
  have hn108 : 108 ≤ n := by omega
  dsimp only [fixedProds2, lastProds2] at hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨ha, _, hc⟩ := lastVal_spec n 7 3 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 5 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 8 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 72 36 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, _⟩ := lastVal_spec n 54 36 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, hb, _⟩ := lastVal_spec n 45 18 (by omega) (by omega)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 15 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ⟨ha, _, hc⟩ := lastVal_spec n 21 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma last2_ne_int2 (n : ℕ) (hn : 108 ≤ n) (hnp : ¬ IsPronic (n / 36)) :
    ∀ x ∈ lastProds2 n, ∀ y ∈ intProds2 n, x ≠ y := by
  intro x hx y hy
  dsimp only [intProds2] at hy
  simp only [List.mem_append, mem_intChain_iff] at hy
  have hint : y % 3 = 1 ∨ y % 27 = 9 ∨ y % 324 = 243 ∨ y % 1296 = 972 ∨
      ∃ i, y = (72 + i * 36) * (72 + (i + 1) * 36) := by
    rcases hy with ((((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · left; have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
      omega
    · left; have : (5 + i * 6) * (5 + (i + 1) * 6) = 3 * (12 * i * i + 32 * i + 18) + 1 := by ring
      omega
    · left; have : (8 + i * 6) * (8 + (i + 1) * 6) = 3 * (12 * i * i + 44 * i + 37) + 1 := by ring
      omega
    · right; right; right; right; exact ⟨i, rfl⟩
    · right; right; right; left
      have : (54 + i * 36) * (54 + (i + 1) * 36) = 1296 * (i * i + 4 * i + 3) + 972 := by ring
      omega
    · right; right; left
      have : (45 + i * 18) * (45 + (i + 1) * 18) = 324 * (i * i + 6 * i + 8) + 243 := by ring
      omega
    · right; left
      have : (15 + i * 9) * (15 + (i + 1) * 9) = 27 * (3 * i * i + 13 * i + 13) + 9 := by ring
      omega
    · right; left
      have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
      omega
  dsimp only [lastProds2] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨_, _, hc⟩ := lastVal_spec n 7 3 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 9 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 9 * (144 * (2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 5 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 36 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 36 * (36 * (2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 8 6 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 36 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 36 * (36 * (2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 72 36 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · intro heq
      apply hnp
      refine ⟨2 + i, ?_⟩
      have hk : 72 + (n - 72) / 36 * 36 = 36 * (n / 36) := by omega
      have h1 : 1296 * (n / 36) = 1296 * ((2 + i) * (2 + i + 1)) := by linarith
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 54 36 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 1296 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 1296 * ((2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 45 18 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 324 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 324 * (4 * (2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 15 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 81 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 81 * (16 * (2 + i) * (3 + i)) := by ring
        omega
      omega
  · have ⟨_, _, hc⟩ := lastVal_spec n 21 9 (by omega) (by omega)
    have hm := last_mod_mul hc
    rcases hint with h | h | h | h | ⟨i, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have : ((72 + i * 36) * (72 + (i + 1) * 36)) % 81 = 0 := by
        have : (72 + i * 36) * (72 + (i + 1) * 36) = 81 * (16 * (2 + i) * (3 + i)) := by ring
        omega
      omega

private lemma listT2_adjProds_nodup (n : ℕ)
    (hn : (108 ≤ n ∧ n ≤ 116) ∨ 180 ≤ n) (hnp : ¬ IsPronic (n / 36)) :
    (adjProds (listT2 n)).Nodup := by
  rw [(listT2_adjProds_perm n).nodup_iff, List.nodup_append, List.nodup_append]
  have hn108 : 108 ≤ n := by omega
  refine ⟨⟨by decide, lastProds2_nodup n hn108, fixed_ne_last2 n hn⟩, intProds2_nodup n, ?_⟩
  intro x hx y hy
  rw [List.mem_append] at hx
  rcases hx with hfix | hlast
  · dsimp only [fixedProds2] at hfix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfix
    dsimp only [intProds2] at hy
    simp only [List.mem_append, mem_intChain_iff] at hy
    have hint : y % 3 = 1 ∨ y % 27 = 9 ∨ 2835 ≤ y := by
      rcases hy with ((((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
      · left; have : (7 + i * 3) * (7 + (i + 1) * 3) = 3 * (3 * i * i + 17 * i + 23) + 1 := by ring
        omega
      · left; have : (5 + i * 6) * (5 + (i + 1) * 6) = 3 * (12 * i * i + 32 * i + 18) + 1 := by ring
        omega
      · left; have : (8 + i * 6) * (8 + (i + 1) * 6) = 3 * (12 * i * i + 44 * i + 37) + 1 := by ring
        omega
      · right; right; nlinarith
      · right; right; nlinarith
      · right; right; nlinarith
      · right; left
        have : (15 + i * 9) * (15 + (i + 1) * 9) = 27 * (3 * i * i + 13 * i + 13) + 9 := by ring
        omega
      · right; left
        have : (21 + i * 9) * (21 + (i + 1) * 9) = 27 * (3 * i * i + 17 * i + 23) + 9 := by ring
        omega
    rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hint with h | h | h <;> omega
  · exact last2_ne_int2 n hn108 hnp x hlast y hy

/-! ### Part 6: Computable base-case verifier for `6 ≤ n ≤ 80` -/

private def addFrac (p q : ℕ × ℕ) : ℕ × ℕ :=
  let num := p.1 * q.2 + q.1 * p.2
  let den := p.2 * q.2
  let g := Nat.gcd num den
  (num / g, den / g)

private lemma addFrac_spec (p q : ℕ × ℕ) (hp : 0 < p.2) (hq : 0 < q.2) :
    0 < (addFrac p q).2 ∧
    ((addFrac p q).1 : ℚ) / ((addFrac p q).2 : ℚ) =
      (p.1 : ℚ) / (p.2 : ℚ) + (q.1 : ℚ) / (q.2 : ℚ) := by
  dsimp only [addFrac]
  set num := p.1 * q.2 + q.1 * p.2
  set den := p.2 * q.2
  set g := Nat.gcd num den
  have hden : 0 < den := Nat.mul_pos hp hq
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num hden
  have hg_num : g ∣ num := Nat.gcd_dvd_left num den
  have hg_den : g ∣ den := Nat.gcd_dvd_right num den
  have hden_div : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hden hg_den) hg_pos
  refine ⟨hden_div, ?_⟩
  have hnum_eq : num / g * g = num := Nat.div_mul_cancel hg_num
  have hden_eq : den / g * g = den := Nat.div_mul_cancel hg_den
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpq : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqq : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnumq : ((num / g : ℕ) : ℚ) * (g : ℚ) = (num : ℚ) := by exact_mod_cast hnum_eq
  have hdenq' : ((den / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) := by exact_mod_cast hden_eq
  rw [div_add_div _ _ hpq hqq]
  have hnum_cast : (num : ℚ) = (p.1 : ℚ) * (q.2 : ℚ) + (p.2 : ℚ) * (q.1 : ℚ) := by
    dsimp only [num]; push_cast; ring
  have hden_cast : (den : ℚ) = (p.2 : ℚ) * (q.2 : ℚ) := by
    dsimp only [den]; push_cast; ring
  rw [← hnum_cast, ← hden_cast, ← hnumq, ← hdenq', mul_div_mul_right _ _ hgq]

private def sumRecip : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | p :: t => addFrac (1, p) (sumRecip t)

private lemma sumRecip_spec (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    0 < (sumRecip ps).2 ∧
    ((sumRecip ps).1 : ℚ) / ((sumRecip ps).2 : ℚ) =
      (ps.map (fun (p : ℕ) => (1 : ℚ) / (p : ℚ))).sum := by
  induction ps with
  | nil => simp [sumRecip]
  | cons p t ih =>
    have hp : 0 < p := hpos p (by simp)
    have ht : ∀ q ∈ t, 0 < q := fun q hq => hpos q (by simp [hq])
    obtain ⟨hd, hq⟩ := ih ht
    obtain ⟨hd', hq'⟩ := addFrac_spec (1, p) (sumRecip t) hp hd
    refine ⟨hd', ?_⟩
    simp only [sumRecip, List.map_cons, List.sum_cons]
    rw [hq', hq]
    simp

private lemma adjSum_eq_sum_adjProds (l : List ℕ) :
    adjSum l = ((adjProds l).map (fun (p : ℕ) => (1 : ℚ) / (p : ℚ))).sum := by
  induction l with
  | nil => simp [adjSum, adjProds]
  | cons a t ih =>
    cases t with
    | nil => simp [adjSum, adjProds]
    | cons b t' =>
      simp only [adjSum, adjProds, List.map_cons, List.sum_cons, Nat.cast_mul]
      rw [ih]

private lemma adjProds_pos (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    ∀ p ∈ adjProds l, 0 < p := by
  induction l with
  | nil => simp [adjProds]
  | cons a t ih =>
    cases t with
    | nil => simp [adjProds]
    | cons b t' =>
      intro p hp
      simp only [adjProds, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Nat.mul_pos (hpos a (by simp)) (hpos b (by simp))
      · exact ih (fun x hx => hpos x (by simp [hx])) p hp

private def sumRecipChunked (ps : List ℕ) : ℕ × ℕ :=
  addFrac (sumRecip (ps.take 27))
    (addFrac (sumRecip ((ps.drop 27).take 27)) (sumRecip (ps.drop 54)))

private lemma sumRecipChunked_spec (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    ((sumRecipChunked ps).1 : ℚ) / ((sumRecipChunked ps).2 : ℚ) =
      (ps.map (fun (p : ℕ) => (1 : ℚ) / (p : ℚ))).sum := by
  have h1 : ∀ p ∈ ps.take 27, 0 < p := fun p hp => hpos p (List.mem_of_mem_take hp)
  have h2 : ∀ p ∈ (ps.drop 27).take 27, 0 < p :=
    fun p hp => hpos p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have h3 : ∀ p ∈ ps.drop 54, 0 < p := fun p hp => hpos p (List.mem_of_mem_drop hp)
  obtain ⟨hd1, hq1⟩ := sumRecip_spec _ h1
  obtain ⟨hd2, hq2⟩ := sumRecip_spec _ h2
  obtain ⟨hd3, hq3⟩ := sumRecip_spec _ h3
  obtain ⟨hd23, hq23⟩ := addFrac_spec _ _ hd2 hd3
  obtain ⟨_, hq123⟩ := addFrac_spec _ _ hd1 hd23
  dsimp only [sumRecipChunked]
  rw [hq123, hq23, hq1, hq2, hq3]
  have hsplit : ps = ps.take 27 ++ ((ps.drop 27).take 27 ++ ps.drop 54) := by
    have ha : (ps.drop 27).take 27 ++ (ps.drop 27).drop 27 = ps.drop 27 := List.take_append_drop 27 _
    have hb : (ps.drop 27).drop 27 = ps.drop 54 := by simp [List.drop_drop]
    rw [hb] at ha
    rw [ha, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.sum_append]

private def noDupBool : List ℕ → Bool
  | [] => true
  | a :: t => !(t.elem a) && noDupBool t

private lemma noDupBool_spec (l : List ℕ) (h : noDupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have : t.elem a = true := List.elem_eq_true_of_mem hmem
    rw [this] at h
    exact Bool.false_ne_true h.1.symm

private def checkBase (n : ℕ) (l : List ℕ) : Bool :=
  (l.length == n) &&
  l.all (fun x => Nat.ble 1 x && Nat.ble x n) &&
  (List.range n).all (fun i => l.elem (i + 1)) &&
  (l.getD 0 0 == 2) &&
  (l.getD 1 0 == 1) &&
  noDupBool (adjProds l) &&
  (sumRecipChunked (adjProds l) == (1, 1))

private lemma exists_of_checkBase (n : ℕ) (l : List ℕ) (hn : 5 < n)
    (hok : checkBase n l = true) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ k : Fin n, k.val = 0 → (σ k).val = 1) ∧
      (∀ k : Fin n, k.val = 1 → (σ k).val = 0) ∧
      Set.InjOn (OMA.S_oeis_a356446.g σ) (Finset.range (n - 1) : Set ℕ) ∧
      ∑ i ∈ Finset.range (n - 1), (1 : ℚ) / OMA.S_oeis_a356446.g σ i = 1 := by
  simp only [checkBase, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlen, hmem_b⟩, hsurj_b⟩, h0⟩, h1⟩, hnodup_b⟩, hfrac⟩ := hok
  have hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    have h := List.all_eq_true.mp hmem_b x hx
    simp only [Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  have hsurj : ∀ x, 1 ≤ x → x ≤ n → x ∈ l := by
    intro x hx1 hxn
    have hr : x - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have h := List.mem_of_elem_eq_true (List.all_eq_true.mp hsurj_b (x - 1) hr)
    simpa [Nat.sub_add_cancel hx1] using h
  have hpos : ∀ x ∈ l, 0 < x := fun x hx => by have := (hmem x hx).1; omega
  have hsum : adjSum l = 1 := by
    rw [adjSum_eq_sum_adjProds]
    have hspec := sumRecipChunked_spec (adjProds l) (adjProds_pos l hpos)
    rw [hfrac] at hspec
    simpa using hspec.symm
  exact exists_from_list n hn l hlen hmem hsurj h0 h1 (noDupBool_spec _ hnodup_b) hsum

private def baseW : List ℕ :=
  [3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]

private def baseTab : List ℕ :=
  [3427, 27451, 4548483, 76900227, 2844222772, 45507589428, 444691367220, 7522797471028, 112071998539572, 1521719206123572, 303440486039007248484, 7271774872968734524644, 235243457747926470994020, 6467671216806103017103460, 200955927292944144520564836, 8986336851253707385739516068, 407600453128822588420022251876, 13043214500122322829440712072548, 250707256065949302860003549646052, 6766431341239048426553058025278692, 258653106350101529481172318077904996, 8110579760028327802337153913988115300, 134553559003080989802507228945901809860, 4305713888098608559644098846734427222212, 451062158997335054436629057153561773973668, 14433989107343961599715355793738726321135780, 73896397916930995683956368727716989992276479864500612, 14034198820393888470537589816594381893731021257880678724, 302075313548806708697493132240732530167724990350364123524, 38353959387458773885963652629146967945465729132457177262276, 4910695764948684566668878402130985603079972351337305377732739, 314284528956715812266808217736383078597118230485587544174897475, 20114209901577537750138331913009897920193520643821193900152727875, 1287309433700962416008853244949519228653346750721982432311001360707, 82387803756861594624566607676769970876304044285559451413435889101123, 2232764502207868386722012013224547766541243325128992092543541393906179, 142896928141303576750208768846420835074722007266045124661566773857507843, 21597468428041174528758272499099758350619918871077656405137698177605339843, 1382237979456266906381446118686250629759998722645484528739011428062250568387, 88463230685201082008412551595920043612953781598839569201926175249551668447939, 5661646763852869248538403302138882791229042022325732428923275215971306780670851, 362345392886584273809949885819628638821777583155289369396911557337842688024820611, 23190105144741393523836792692456236395834821465854196872585032799786595863597595523, 1484166729263449185525554732317199129333428573814668599845442099186342135270246116419, 94986670672937359887321581663422559524276820323096495558772853618504497519020812987459, 6079146923067991032788581226459043809553716500678176095483740084142819328692349075123267, 389065403076351426098469198493378803811437856043403270110959365385140437036310340807892227, 24900185796886491959540655116163710965533586685719437633045758021015996483389650669743578371, 1593611891000735485410601927434477501794152970690112698593735970541818861786692195231362391299, 101991161024047071066278523355806560114825790124167212709999102114676407154348300494807193046467, 6527434305539106014734032414596405767262144265531967672974161556659166135468766846908348909440451, 417755795554502784942978074534169969104781872077107592512085634019898411541458276416808717463801283, 26736370915488178236350596770186878022706039812934885920773480577273498338653329690675757917683285635, 1711127738591243407866502533187475880109468895879362379547866926993692127462054924600970641320621342339, 109512175269839578103456162123998456327006009336279192291064408559614808151914405998527488809353700671107, 7008779217269732998621194375935901204928384597521868306628122147815347721722521983905759283798636842954563, 448561869905263024301882000425334250209862711949360166457491688353027570900458863903825874078920767241695043, 28707959673936833555320448027221392013431213564762723689002233144467445043777330049714991007016575267204214595, 4197339549042152397458132551423034447587615811915654244972154822187870249038779754306692665870425293229827005591988991256393900035, 537259462277395506874642741858431450928930388426359698402702504215714732043024480507621381862983985499500760232340971727243468300291, 68769211171506624879954270957879225718903089718574041395955380752504583608315529006397177266452897595652941317303978271581645556375555, 8802459029952847984634146682608540892019595483977477298682288736320586701864387712818838690105970892243576488614909218762450631216079235, 1126714755833964542038020329503910469794499334990229521610008136212551987020023661568178676244118623030728048135859999369356868944481231235, 144219488746747461380866602176500540133695914878749378766081041435206654338563028680838079022014129082535583012490936708352774913667915325827, 18460094559583675056750925078592069137113077104479920482058373303706451755336067671147274114817808522564554625598839898669155188949493161714435, 2362892103626710407264118471057813465776661026598390580735273492637463840011499229375012354733418305616642596237000972210390290767408736741942019, 682583955100052144164939518655479811650369265879057545287433938924015470844600272102340587693347066108263480142950691121304296165376344138282230531, 16261418715213489201736414835882712385179364566763622187275233086958018598066154431693061725982063115596819653514933259853468957041859254081595483267, 2081461595547326617822261099992378886151208514930285954076428303669429597984724184142119934121451633692905819814714858514391633623122950775963449926787, 266427084230057807081249420799024497427354689911076602121782822869686988542044695570191351573232974495256445372837933995623630892458018664774257685406851, 34102666781447399306399925862275135670701400308617805071588201327319934533381721032984493001373820735392825007723255551439824754234626389091104983732086275, 4365141348025267111219193636572671520695231139713772011764464966188293858420458886071992772284802172453627526884926883616219350668626278618915916962031887875, 558738092547234190236056785481301954648989585883362817505851515672101902591579162776264793554469733154063167968742136395913107004350739141106187831776172467715, 71518475846045976350215268541606650195070666993070440640748994006029043531722132835361893574972125843720085499998993458676877696556894610061592042467350075877251, 9154364908293884972827554373359990062337341763642905861902059569502412532807127257265680564066690092895625045274569936978666796552651975625867156969250711535822723]

private def baseList (n : ℕ) : List ℕ :=
  2 :: 1 :: (List.range (n - 2)).map fun i =>
    let w := baseTab.getD (n - 6) 0
    let b := baseW.getD (n - 6) 0
    (w >>> (b * i)) &&& (((1 : ℕ) <<< b) - 1)


private lemma baseBatch1 :
    (List.range 15).all (fun i => checkBase (i + 6) (baseList (i + 6))) = true := rfl
private lemma baseBatch2 :
    (List.range 15).all (fun i => checkBase (i + 21) (baseList (i + 21))) = true := rfl
private lemma baseBatch3 :
    (List.range 15).all (fun i => checkBase (i + 36) (baseList (i + 36))) = true := rfl
private lemma baseBatch4 :
    (List.range 15).all (fun i => checkBase (i + 51) (baseList (i + 51))) = true := rfl
private lemma baseBatch5a :
    (List.range 8).all (fun i => checkBase (i + 66) (baseList (i + 66))) = true := rfl
private lemma baseBatch5b :
    (List.range 7).all (fun i => checkBase (i + 74) (baseList (i + 74))) = true := rfl

private lemma baseCase_ok (n : ℕ) (hn1 : 6 ≤ n) (hn2 : n ≤ 80) :
    checkBase n (baseList n) = true := by
  by_cases h1 : n ≤ 20
  · have := List.all_eq_true.mp baseBatch1 (n - 6) (List.mem_range.mpr (by omega))
    simpa [Nat.sub_add_cancel hn1] using this
  · by_cases h2 : n ≤ 35
    · have := List.all_eq_true.mp baseBatch2 (n - 21) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 21 ≤ n)] using this
    · by_cases h3 : n ≤ 50
      · have := List.all_eq_true.mp baseBatch3 (n - 36) (List.mem_range.mpr (by omega))
        simpa [Nat.sub_add_cancel (by omega : 36 ≤ n)] using this
      · by_cases h4 : n ≤ 65
        · have := List.all_eq_true.mp baseBatch4 (n - 51) (List.mem_range.mpr (by omega))
          simpa [Nat.sub_add_cancel (by omega : 51 ≤ n)] using this
        · by_cases h5 : n ≤ 73
          · have := List.all_eq_true.mp baseBatch5a (n - 66) (List.mem_range.mpr (by omega))
            simpa [Nat.sub_add_cancel (by omega : 66 ≤ n)] using this
          · have := List.all_eq_true.mp baseBatch5b (n - 74) (List.mem_range.mpr (by omega))
            simpa [Nat.sub_add_cancel (by omega : 74 ≤ n)] using this

/-! ### Part 7: Main theorem -/

theorem main_proof : ∀ n : ℕ, 5 < n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 1) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 0) ∧
    Set.InjOn (OMA.S_oeis_a356446.g σ) (Finset.range (n - 1) : Set ℕ) ∧
    ∑ i ∈ Finset.range (n - 1), (1 : ℚ) / OMA.S_oeis_a356446.g σ i = 1 := by
  intro n hn
  by_cases h81 : 81 ≤ n
  · by_cases hp : IsPronic (n / 9)
    · have hbounds := pronic_div9_bounds n h81 hp
      have hnp36 : ¬ IsPronic (n / 36) := fun hp36 => not_both_pronic n (by omega) ⟨hp, hp36⟩
      exact exists_from_list n hn (listT2 n)
        (listT2_length n (by omega)) (listT2_mem_sub n (by omega)) (listT2_surj n (by omega))
        (by simp [listT2]) (by simp [listT2])
        (listT2_adjProds_nodup n hbounds hnp36) (listT2_adjSum n)
    · exact exists_from_list n hn (listT1 n)
        (listT1_length n h81) (listT1_mem_sub n h81) (listT1_surj n h81)
        (by simp [listT1]) (by simp [listT1])
        (listT1_adjProds_nodup n h81 hp) (listT1_adjSum n)
  · exact exists_of_checkBase n (baseList n) hn (baseCase_ok n (by omega) (by omega))

end OMAProof_oeis_a356446

theorem OMA.solution : type_of% @OMA.S_oeis_a356446.main :=
  OMAProof_oeis_a356446.main_proof
