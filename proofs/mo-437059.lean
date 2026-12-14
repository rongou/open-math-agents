import OMAStatements.S_mo_437059

namespace OMA.Mo437059Proof

open scoped BigOperators
open OMA.S_mo_437059

private noncomputable def fourthSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 4

private lemma sum_separable {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

-- The odd cross terms cancel because type A weights have coordinate sum zero.
private lemma quarticA_expand {n : ℕ} (x : Fin n → ℝ) (h : (∑ i, x i) = 0) :
    quarticA x = 2 * n * fourthSum x + 6 * squaredNorm x ^ 2 := by
  have expand (i j : Fin n) :
      (x i - x j) ^ 4 =
        x i ^ 4 * 1 + 1 * x j ^ 4 - 4 * (x i ^ 3 * x j) -
          4 * (x i * x j ^ 3) + 6 * (x i ^ 2 * x j ^ 2) := by ring1
  simp only [quarticA, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (4 : ℝ), ← Finset.mul_sum _ _ (6 : ℝ),
    sum_separable, h, mul_zero, zero_mul, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, fourthSum, squaredNorm]
  rw [← Finset.mul_sum]
  simp only [one_mul]
  ring1

-- Subtract the diagonal of the full ordered-pair sum.
private lemma quarticD_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticD x = (4 * n - 16) * fourthSum x + 12 * squaredNorm x ^ 2 := by
  have expand (i j : Fin n) :
      (if i = j then 0 else (x i + x j) ^ 4 + (x i - x j) ^ 4) =
        2 * (x i ^ 4 * 1) + 2 * (1 * x j ^ 4) + 12 * (x i ^ 2 * x j ^ 2) -
          (if i = j then 16 * x i ^ 4 else 0) := by
    split_ifs with hij
    · subst j
      ring1
    · ring1
  simp only [quarticD, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (2 : ℝ), ← Finset.mul_sum _ _ (12 : ℝ),
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_separable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum _ _ (16 : ℝ), fourthSum, squaredNorm]
  rw [← Finset.mul_sum]
  simp only [one_mul]
  ring1

private lemma quarticB_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticB x = (4 * n - 14) * fourthSum x + 12 * squaredNorm x ^ 2 := by
  rw [quarticB, quarticD_expand, ← Finset.mul_sum]
  unfold fourthSum
  ring1

private lemma quarticC_expand {n : ℕ} (x : Fin n → ℝ) :
    quarticC x = ((4 * n + 16) * fourthSum x + 12 * squaredNorm x ^ 2) / 16 := by
  have expand (i : Fin n) : 2 * (2 * x i) ^ 4 = 32 * x i ^ 4 := by ring1
  simp only [quarticC, quarticD_expand, expand, ← Finset.mul_sum, fourthSum]
  ring1

private lemma integral_add {a b : ℝ} (ha : Integral a) (hb : Integral b) :
    Integral (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, Int.cast_add u v⟩

private lemma integral_sub {a b : ℝ} (ha : Integral a) (hb : Integral b) :
    Integral (a - b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u - v, Int.cast_sub u v⟩

private lemma weightD_of_weightC {n : ℕ} {x : Fin n → ℝ} (hx : weightC x) :
    weightD x := fun i j _ => ⟨integral_add (hx i) (hx j), integral_sub (hx i) (hx j)⟩

private lemma weightB_of_weightC {n : ℕ} {x : Fin n → ℝ} (hx : weightC x) :
    weightB x :=
  ⟨weightD_of_weightC hx, fun i => by simpa only [two_mul] using integral_add (hx i) (hx i)⟩

private noncomputable def pad {k m : ℕ} (v : Fin k → ℤ) : Fin (k + m) → ℝ :=
  Fin.addCases (fun i => (v i : ℝ)) (fun _ => 0)

private lemma pad_integral {k m : ℕ} (v : Fin k → ℤ) : weightC (pad (m := m) v) := by
  intro i
  refine Fin.addCases (m := k) (n := m) ?_ ?_ i
  · intro j
    exact ⟨v j, by simp [pad]⟩
  · intro j
    exact ⟨0, by simp [pad]⟩

private lemma pad_sum {k m : ℕ} (v : Fin k → ℤ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i : Fin (k + m), f (pad v i)) = ∑ i : Fin k, f (v i : ℝ) := by
  rw [Fin.sum_univ_add]
  simp [pad, hf]

private lemma pad_weightA {k m : ℕ} (v : Fin k → ℤ) (hv : ∑ i, (v i : ℝ) = 0) :
    weightA (pad (m := m) v) := by
  refine ⟨?_, fun i j => integral_sub (pad_integral v i) (pad_integral v j)⟩
  change (∑ i : Fin (k + m), id (pad v i)) = 0
  rw [pad_sum v id rfl]
  exact hv

private lemma witnessA_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, weightA x ∧ squaredNorm x = 2 ∧ fourthSum x = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let v : Fin 2 → ℤ := ![1, -1]
  refine ⟨pad v, pad_weightA v ?_, ?_, ?_⟩
  · norm_num [v, Fin.sum_univ_two]
  · rw [squaredNorm, pad_sum v (fun x => x ^ 2) (by norm_num)]
    norm_num [v, Fin.sum_univ_two]
  · rw [fourthSum, pad_sum v (fun x => x ^ 4) (by norm_num)]
    norm_num [v, Fin.sum_univ_two]

private lemma witnessA_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ x : Fin n → ℝ, weightA x ∧ squaredNorm x = 4 ∧ fourthSum x = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let v : Fin 4 → ℤ := ![1, -1, 1, -1]
  refine ⟨pad v, pad_weightA v ?_, ?_, ?_⟩
  · norm_num [v, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · rw [squaredNorm, pad_sum v (fun x => x ^ 2) (by norm_num)]
    norm_num [v, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · rw [fourthSum, pad_sum v (fun x => x ^ 4) (by norm_num)]
    norm_num [v, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

private lemma lowRankA {n : ℕ} (hn : n = 2 ∨ n = 3) (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) : 2 * fourthSum x = squaredNorm x ^ 2 := by
  rcases hn with rfl | rfl
  · simp only [Fin.sum_univ_two] at hx
    have hz : x 1 = -x 0 := by linarith
    simp only [fourthSum, squaredNorm, Fin.sum_univ_two, hz]
    ring1
  · simp only [Fin.sum_univ_three] at hx
    have hz : x 2 = -(x 0 + x 1) := by linarith
    simp only [fourthSum, squaredNorm, Fin.sum_univ_three, hz]
    ring1

private lemma classifyA {n : ℕ} (hn : 2 ≤ n) (N : ℝ) :
    (∀ x : Fin n → ℝ, weightA x → quarticA x = N * squaredNorm x ^ 2) ↔
      (n = 2 ∧ N = 8) ∨ (n = 3 ∧ N = 9) := by
  constructor
  · intro h
    obtain ⟨x, hx, hs, hq⟩ := witnessA_two hn
    have hN := h x hx
    rw [quarticA_expand x hx.1, hs, hq] at hN
    have hN' : N = (n : ℝ) + 6 := by linarith
    have hn' : n < 4 := by
      by_contra! hn4
      obtain ⟨y, hy, hys, hyq⟩ := witnessA_four hn4
      have hyN := h y hy
      rw [quarticA_expand y hy.1, hys, hyq, hN'] at hyN
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith
    have hrank : n = 2 ∨ n = 3 := by omega
    rcases hrank with rfl | rfl
    · left
      exact ⟨rfl, by norm_num at hN' ⊢; exact hN'⟩
    · right
      exact ⟨rfl, by norm_num at hN' ⊢; exact hN'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx
    · rw [quarticA_expand x hx.1]
      have he := lowRankA (Or.inl rfl) x hx.1
      norm_num1
      linear_combination 2 * he
    · rw [quarticA_expand x hx.1]
      have he := lowRankA (Or.inr rfl) x hx.1
      norm_num1
      linear_combination 3 * he

-- The weights e₁ and e₁ + e₂ give two distinct ratios of fourth to squared second moments.
private lemma signed_coefficients {n : ℕ} (hn : 2 ≤ n) {a b c : ℝ}
    (h : ∀ x : Fin n → ℝ, weightC x →
      a * fourthSum x + b * squaredNorm x ^ 2 = c * squaredNorm x ^ 2) :
    a = 0 ∧ b = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let u : Fin 2 → ℤ := ![1, 0]
  let v : Fin 2 → ℤ := ![1, 1]
  have hu := h (pad u) (pad_integral u)
  have hv := h (pad v) (pad_integral v)
  have expand (w : Fin 2 → ℤ) (k : ℕ) (hk : k ≠ 0) :
      (∑ i : Fin (2 + m), pad w i ^ k) = ∑ i : Fin 2, (w i : ℝ) ^ k :=
    pad_sum w (fun x => x ^ k) (zero_pow hk)
  norm_num [fourthSum, squaredNorm, expand, u, v, Fin.sum_univ_two] at hu hv
  constructor <;> linarith

private lemma classifyB {n : ℕ} (hn : 2 ≤ n) (N : ℝ) :
    ¬ (∀ x : Fin n → ℝ, weightB x → quarticB x = N * squaredNorm x ^ 2) := by
  intro h
  have hz := signed_coefficients hn (a := 4 * n - 14) (b := 12) (c := N)
    (fun x hx => quarticB_expand x ▸ h x (weightB_of_weightC hx))
  have hnR : (n : ℝ) = (7 : ℝ) / 2 := by linarith [hz.1]
  have hnlt : n < 4 := by
    exact_mod_cast (show (n : ℝ) < 4 by linarith)
  have hnle : n ≤ 3 := by omega
  have hc : (n : ℝ) ≤ 3 := by exact_mod_cast hnle
  linarith

private lemma classifyC {n : ℕ} (hn : 2 ≤ n) (N : ℝ) :
    ¬ (∀ x : Fin n → ℝ, weightC x → quarticC x = N * (squaredNorm x / 2) ^ 2) := by
  intro h
  have hz := signed_coefficients hn (a := 4 * n + 16) (b := 12) (c := 4 * N)
    (fun x hx => by
      have he := h x hx
      rw [quarticC_expand] at he
      linear_combination 16 * he)
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith [hz.1]

private lemma classifyD {n : ℕ} (hn : 4 ≤ n) (N : ℝ) :
    (∀ x : Fin n → ℝ, weightD x → quarticD x = N * squaredNorm x ^ 2) ↔
      n = 4 ∧ N = 12 := by
  constructor
  · intro h
    have hz := signed_coefficients (by omega : 2 ≤ n) (a := 4 * n - 16)
      (b := 12) (c := N) (fun x hx => quarticD_expand x ▸ h x (weightD_of_weightC hx))
    have hnR : (n : ℝ) = 4 := by linarith [hz.1]
    exact ⟨by exact_mod_cast hnR, hz.2.symm⟩
  · rintro ⟨rfl, rfl⟩ x _
    rw [quarticD_expand]
    ring1

end OMA.Mo437059Proof

theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  constructor
  · intro n hn N
    exact ⟨Mo437059Proof.classifyA hn N, Mo437059Proof.classifyB hn N,
      Mo437059Proof.classifyC hn N⟩
  · intro n hn N
    exact Mo437059Proof.classifyD hn N
