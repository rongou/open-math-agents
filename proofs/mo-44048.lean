import OMAStatements.S_mo_44048

open PowerSeries
open scoped BigOperators

namespace OMA.S_mo_44048

noncomputable section

private lemma qFactorial_zero : qFactorial 0 = 1 := by simp [qFactorial]

private lemma qFactorial_succ (n : ℕ) :
    qFactorial (n + 1) = qFactorial n * (1 - X ^ (n + 1)) := by
  simp only [qFactorial, Finset.prod_range_succ]

private lemma qFactorial_inv (n : ℕ) : qFactorial n * (qFactorial n)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [qFactorial]

private lemma qWalk_convolution (k n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), qChoose n j * qTwo k j * qWalk k (n - j)) =
      ∑ j ∈ Finset.range (n + 1), qChoose n j ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ']
  have hchoose : qChoose (m + 2) 0 = 1 := by
    simpa [qChoose, qFactorial_zero] using qFactorial_inv (m + 2)
  have htwo : qTwo k 0 = 1 := by simp [qTwo]
  rw [hchoose, htwo]
  simp only [one_mul, Nat.sub_zero]
  rw [qWalk]
  have hsub (j : ℕ) : m + 2 - (j + 1) = m + 1 - j := by omega
  simp_rw [hsub]
  abel

private def cutIdeal (h : ℕ) : Ideal Series := Ideal.span {((X : Series) ^ h)}
private abbrev Quot (h : ℕ) := Series ⧸ cutIdeal h
private def cut (h : ℕ) : Series →+* Quot h := Ideal.Quotient.mk (cutIdeal h)
private def q (h : ℕ) : Quot h := cut h X
private def D (h n : ℕ) : Quot h := cut h (qFactorial n)
private def E (h n : ℕ) : Quot h := cut h ((qFactorial n)⁻¹)

private lemma q_pow_zero {h j : ℕ} (hj : h ≤ j) : q h ^ j = 0 := by
  rw [q, ← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hj)

private lemma D_mul_E (h n : ℕ) : D h n * E h n = 1 := by
  simp only [D, E, ← map_mul, qFactorial_inv, map_one]

private lemma E_zero (h : ℕ) : E h 0 = 1 := by simp [E, qFactorial_zero]

private lemma E_step (h j : ℕ) : E h (j + 1) - E h j = q h ^ (j + 1) * E h (j + 1) := by
  have hf : D h (j + 1) = D h j * (1 - q h ^ (j + 1)) := by
    rw [D, qFactorial_succ, map_mul, map_sub, map_one, map_pow]; rfl
  have he : (1 - q h ^ (j + 1)) * E h (j + 1) = E h j := by
    calc
      _ = E h j * (D h (j + 1) * E h (j + 1)) := by
        rw [hf, ← mul_assoc (E h j), ← mul_assoc (E h j), mul_comm (E h j) (D h j),
          D_mul_E, one_mul]
      _ = _ := by rw [D_mul_E, mul_one]
  rw [← he]
  ring

private lemma E_stable {h n : ℕ} (hn : h ≤ n) : E h n = E h h := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      have hs := E_step h n
      rw [q_pow_zero (by omega), zero_mul, sub_eq_zero] at hs
      exact hs.trans ih

private lemma D_stable {h n : ℕ} (hn : h ≤ n) : D h n = D h h := by
  calc
    D h n = D h n * (E h h * D h h) := by rw [mul_comm (E h h), D_mul_E, mul_one]
    _ = (D h n * E h n) * D h h := by rw [E_stable hn, mul_assoc]
    _ = D h h := by rw [D_mul_E, one_mul]

private lemma cut_qTwo {h k : ℕ} (hk : h ≤ k) (j : ℕ) : cut h (qTwo k j) = 1 := by
  simp only [qTwo, map_prod, map_add, map_one, map_pow]
  apply Finset.prod_eq_one
  intro i _
  change 1 + q h ^ (k + i + 1) = 1
  rw [q_pow_zero (by omega), add_zero]

private def convolution {R : Type*} [CommRing R] (B F : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), B j * F (n - j)

private lemma convolution_increment {R : Type*} [CommRing R] (B F : ℕ → R) (n : ℕ) :
    convolution B F (n + 1) - convolution B F n = B 0 * F (n + 1) +
        ∑ j ∈ Finset.range (n + 1), (B (j + 1) - B j) * F (n - j) := by
  unfold convolution
  rw [Finset.sum_range_succ' (fun j => B j * F (n + 1 - j))]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, sub_mul, Finset.sum_sub_distrib]
  abel

private lemma convolution_increment_short {R : Type*} [CommRing R] (B F : ℕ → R)
    {h n : ℕ} (hn : h ≤ n + 1) (hB : ∀ j, h ≤ j → B j = B h) :
    convolution B F (n + 1) - convolution B F n = B 0 * F (n + 1) +
        ∑ j ∈ Finset.range h, (B (j + 1) - B j) * F (n - j) := by
  rw [convolution_increment]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro j _ hj
  have hj' : h ≤ j := by simpa using hj
  rw [hB j hj', hB (j + 1) (by omega), sub_self, zero_mul]

private def U (h k n : ℕ) : Quot h := E h n * cut h (qWalk k n)
private def B (h n : ℕ) : Quot h := E h n ^ 3

private lemma normalized_walk {h k n : ℕ} (hk : h ≤ k) (hn : 2 ≤ n) :
    convolution (E h) (U h k) n = (D h n) ^ 2 * convolution (B h) (B h) n := by
  have heq := congrArg (fun p => E h n * cut h p) (qWalk_convolution k n hn)
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum] at heq
  have hchoose (j : ℕ) : cut h (qChoose n j) = D h n * E h j * E h (n - j) := by
    simp only [qChoose, map_mul, D, E]
  calc
    convolution (E h) (U h k) n =
        ∑ j ∈ Finset.range (n + 1), E h n *
          (cut h (qChoose n j) * cut h (qTwo k j) * cut h (qWalk k (n - j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [cut_qTwo hk, hchoose, mul_one, U]
      calc
        _ = (E h n * D h n) * (E h j * (E h (n - j) * cut h (qWalk k (n - j)))) := by
          rw [mul_comm (E h n), D_mul_E, one_mul]
        _ = _ := by ring
    _ = ∑ j ∈ Finset.range (n + 1), E h n * cut h (qChoose n j) ^ 3 := heq
    _ = _ := by
      unfold convolution
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hchoose, B, B]
      calc
        _ = (E h n * D h n) * (D h n ^ 2 * (E h j ^ 3 * E h (n - j) ^ 3)) := by ring
        _ = _ := by rw [mul_comm (E h n), D_mul_E, one_mul]

private lemma slope {h n : ℕ} (hn : 2 * h ≤ n) :
    convolution (B h) (B h) (n + 1) - convolution (B h) (B h) n = B h h ^ 2 := by
  have hs (j : ℕ) (hj : h ≤ j) : B h j = B h h := by simp only [B, E_stable hj]
  rw [convolution_increment_short _ _ (by omega) hs, hs (n + 1) (by omega)]
  have he : (∑ j ∈ Finset.range h, (B h (j + 1) - B h j) * B h (n - j)) =
      (B h h - B h 0) * B h h := by
    rw [Finset.sum_congr rfl (g := fun j => (B h (j + 1) - B h j) * B h h)]
    · rw [← Finset.sum_mul, Finset.sum_range_sub]
    · intro j hj
      rw [hs (n - j) (by simp only [Finset.mem_range] at hj; omega)]
  rw [he]
  ring

private lemma walk_increment {h k n : ℕ} (hk : h ≤ k) (hn : 2 * h + 2 ≤ n) :
    U h k (n + 1) + ∑ j ∈ Finset.range h, (E h (j + 1) - E h j) * U h k (n - j) =
      E h h ^ 4 := by
  have he := convolution_increment_short (E h) (U h k) (by omega : h ≤ n + 1)
    (fun _ hj => E_stable hj)
  simp only [E_zero, one_mul] at he
  rw [← he, normalized_walk hk (by omega : 2 ≤ n + 1),
    normalized_walk hk (by omega : 2 ≤ n), D_stable (by omega : h ≤ n + 1),
    D_stable (by omega : h ≤ n), ← mul_sub, slope (by omega : 2 * h ≤ n)]
  unfold B
  calc
    _ = (D h h * E h h) ^ 2 * E h h ^ 4 := by ring
    _ = _ := by rw [D_mul_E, one_pow, one_mul]

private lemma constant_increment (h : ℕ) :
    E h h ^ 3 + ∑ j ∈ Finset.range h, (E h (j + 1) - E h j) * E h h ^ 3 = E h h ^ 4 := by
  rw [← Finset.sum_mul, Finset.sum_range_sub, E_zero]
  ring

private lemma error_increment {h k n : ℕ} (hk : h ≤ k) (hn : 2 * h + 2 ≤ n) :
    U h k (n + 1) - E h h ^ 3 =
      -∑ j ∈ Finset.range h, (E h (j + 1) - E h j) * (U h k (n - j) - E h h ^ 3) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination walk_increment hk hn - constant_increment h

private lemma error_dvd {h k : ℕ} (hk : h ≤ k) (r : ℕ) :
    ∀ n, 2 * h + 3 + r * h ≤ n → q h ^ r ∣ U h k n - E h h ^ 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro n hn
    rw [Nat.succ_mul r h] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [error_increment hk (by omega)]
    have hs : q h ^ (r + 1) ∣
        ∑ j ∈ Finset.range h, (E h (j + 1) - E h j) * (U h k (m - j) - E h h ^ 3) := by
      apply Finset.dvd_sum
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [E_step, pow_succ']
      have hd : q h ∣ q h ^ (j + 1) * E h (j + 1) := by
        rw [pow_succ', mul_assoc]
        exact dvd_mul_right _ _
      exact mul_dvd_mul hd (ih (m - j) (by omega))
    obtain ⟨a, ha⟩ := hs
    exact ⟨-a, (congrArg (fun x : Quot h => -x) ha).trans (mul_neg (q h ^ (r + 1)) a).symm⟩

private lemma cut_walk {d h k n : ℕ} (hh : h = d + 1) (hk : h ≤ k)
    (hn : 2 * h + 3 + h * h ≤ n) : cut h (qWalk k n) = E h d ^ 2 := by
  have hz := error_dvd hk h n hn
  rw [q_pow_zero le_rfl, zero_dvd_iff, sub_eq_zero] at hz
  rw [U, E_stable (by omega : h ≤ n)] at hz
  have hcut : cut h (qWalk k n) = E h h ^ 2 := by
    calc
      _ = D h h * (E h h * cut h (qWalk k n)) := by rw [← mul_assoc, D_mul_E, one_mul]
      _ = D h h * E h h ^ 3 := by rw [hz]
      _ = (D h h * E h h) * E h h ^ 2 := by ring
      _ = _ := by rw [D_mul_E, one_mul]
  have hs := E_step h d
  rw [q_pow_zero (by omega), zero_mul, sub_eq_zero, ← hh] at hs
  rwa [hs] at hcut

end

end OMA.S_mo_44048

open OMA.S_mo_44048

theorem OMA.solution : type_of% @OMA.S_mo_44048.main := by
  intro d
  let h := d + 1
  refine ⟨2 * h + 3 + h * h, ?_⟩
  intro n k hn hk
  have he := cut_walk (d := d) (h := h) rfl (by omega : h ≤ k) hn
  change cut h (qWalk k n) = cut h ((qFactorial d)⁻¹) ^ 2 at he
  rw [← map_pow] at he
  have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := cutIdeal h) _ _).1 he
  have hd := Ideal.mem_span_singleton.mp hm
  have hz := PowerSeries.X_pow_dvd_iff.mp hd d (by omega)
  simpa only [map_sub, sub_eq_zero] using hz
