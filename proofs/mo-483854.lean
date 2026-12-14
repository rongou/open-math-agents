import OMAStatements.S_mo_483854
import Mathlib

namespace OMAH
open Matrix Finset

theorem count (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)).card = n * (n - 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i.val < j.val then 1 else 0) = j.val := by
    intro j
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun i : Fin n => i.val < j.val)) = Finset.Iio j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl
    rw [this, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n, mul_comm, Finset.sum_range_id_mul_two]

theorem altq {n : ℕ} {K : Type} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (h1 : ∀ i j, A i j = -A j i) (h2 : ∀ i, A i i = 0) (x : Fin n → K) :
    ∑ k, ∑ l, x k * A k l * x l = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; rw [h1 p.2 p.1]; ring
  · intro p _ hp heq
    apply hp
    have : p.1 = p.2 := by
      have := congrArg Prod.fst heq; simpa using this.symm
    rw [this, h2]; ring
  · intro p _; simp
  · intro p _; simp

theorem part1 : (∀ (n : ℕ) (K : Type 0) [CommRing K] (g h A : Matrix (Fin n) (Fin n) K),
      (OMA.S_mo_483854.IsAlt A → OMA.S_mo_483854.IsAlt (OMA.S_mo_483854.congAct g A)) ∧
      OMA.S_mo_483854.congAct 1 A = A ∧
      OMA.S_mo_483854.congAct (g * h) A = OMA.S_mo_483854.congAct g (OMA.S_mo_483854.congAct h A)) := by
  intro n K _ g h A
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    unfold OMA.S_mo_483854.congAct
    have e : ∀ i j, (g * A * gᵀ) i j = ∑ k, ∑ l, g i k * A k l * g j l := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [e, e, ← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [h1 l k]; ring
    · rw [e]; exact altq A h1 h2 (g i)
  · simp [OMA.S_mo_483854.congAct]
  · simp [OMA.S_mo_483854.congAct, Matrix.transpose_mul, Matrix.mul_assoc]

theorem part2 : (∀ (n : ℕ) (K : Type 0) [CommRing K] (c : K) (A : Matrix (Fin n) (Fin n) K),
      OMA.S_mo_483854.congAct (c • (1 : Matrix (Fin n) (Fin n) K)) A = (c * c) • A ∧
      OMA.S_mo_483854.lieCong (c • (1 : Matrix (Fin n) (Fin n) K)) A = (2 * c) • A) := by
  intro n K _ c A
  constructor
  · simp [OMA.S_mo_483854.congAct, Matrix.transpose_smul, smul_smul]
  · simp [OMA.S_mo_483854.lieCong, Matrix.transpose_smul, two_mul, add_smul]

theorem part3 : (∀ (n : ℕ) (K : Type 0) [CommRing K] (g A B : Matrix (Fin n) (Fin n) K),
      OMA.S_mo_483854.altPairing (OMA.S_mo_483854.congAct g A) B =
        OMA.S_mo_483854.altPairing A (OMA.S_mo_483854.congAct g.transpose B)) := by
  intro n K _ g A B
  have pairing_trace : ∀ (A B : Matrix (Fin n) (Fin n) K),
    OMA.S_mo_483854.altPairing A B = Matrix.trace (Aᵀ * B) := by
    intro A B
    simp only [OMA.S_mo_483854.altPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [pairing_trace, pairing_trace]
  simp only [OMA.S_mo_483854.congAct, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm g]
  simp only [Matrix.mul_assoc]

theorem part4 : (∀ (n k : ℕ), k ≤ n * (n - 1) / 2 →
      OMA.S_mo_483854.naiveModuliBound n (n * (n - 1) / 2 - k) = OMA.S_mo_483854.naiveModuliBound n k) ∧
    (∀ (n k : ℕ), 6 ≤ n → 3 ≤ k → k + 3 ≤ n * (n - 1) / 2 →
      1 ≤ OMA.S_mo_483854.naiveModuliBound n k) ∧
    (OMA.S_mo_483854.naiveModuliBound 5 5 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → OMA.S_mo_483854.naiveModuliBound n 1 ≤ 0) ∧
      (∀ n : ℕ, 3 ≤ n → OMA.S_mo_483854.naiveModuliBound n 2 < 0)) := by
  have hN : ∀ n : ℕ, n ≥ 1 → (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n hn
    have h := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    obtain ⟨N, hNe⟩ : ∃ N, N = n * (n - 1) / 2 := ⟨_, rfl⟩
    rw [← hNe] at h ⊢
    have h' : ((N * 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.cast_sub hn] at h'
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k hk
    unfold OMA.S_mo_483854.naiveModuliBound
    rw [Nat.cast_sub hk]
    ring
  · intro n k hn hk hkN
    unfold OMA.S_mo_483854.naiveModuliBound
    have h2 := hN n (by omega)
    set N : ℕ := n * (n - 1) / 2
    have hk' : (k : ℤ) + 3 ≤ (N : ℤ) := by exact_mod_cast hkN
    have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have hn6 : (6 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hk3) (by linarith : (0:ℤ) ≤ N - k - 3),
      mul_nonneg (sub_nonneg.mpr hn6) (by linarith : (0:ℤ) ≤ n + 3)]
  · decide
  · intro n hn
    unfold OMA.S_mo_483854.naiveModuliBound
    have h2 := hN n (by omega)
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    simp only [Nat.cast_one]
    nlinarith
  · intro n hn
    unfold OMA.S_mo_483854.naiveModuliBound
    have h2 := hN n (by omega)
    have : (3 : ℤ) ≤ n := by exact_mod_cast hn
    simp only [Nat.cast_ofNat]
    nlinarith

theorem part5 : (∀ (r : ℕ) (K : Type 0) [CommRing K] (c : K)
      (A B C D : Matrix (Fin r) (Fin r) K),
      OMA.S_mo_483854.lieCong (Matrix.fromBlocks A B C D) (OMA.S_mo_483854.sympJ r K) = c • OMA.S_mo_483854.sympJ r K ↔
        (B.transpose = B ∧ C.transpose = C ∧ A + D.transpose = c • 1)) := by
  intro r K _ c A B C D
  simp only [OMA.S_mo_483854.lieCong, OMA.S_mo_483854.sympJ, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, add_zero, zero_add, smul_zero, smul_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, h2⟩
    · have := congrArg (· + B) h1; simpa using this
    · have := congrArg (· + Cᵀ) h4; simpa using this.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3, ?_, ?_⟩
    · rw [h1]; abel
    · have := congrArg Matrix.transpose h3
      simp only [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_smul,
        Matrix.transpose_one] at this
      rw [← this]; abel
    · rw [h2]; abel

theorem p5a : (∀ (n : ℕ) (K : Type 0) [CommRing K]
      (A Ainv B g ginv : Matrix (Fin n) (Fin n) K),
      A * Ainv = 1 → Ainv * A = 1 → g * ginv = 1 → ginv * g = 1 →
      let Ag := OMA.S_mo_483854.congAct g A
      let Bg := OMA.S_mo_483854.congAct g B
      let Aginv := ginv.transpose * Ainv * ginv
      Ag * Aginv = 1 ∧ Aginv * Ag = 1 ∧
      Aginv * Bg = ginv.transpose * (Ainv * B) * g.transpose) := by
  intro n K _ A Ainv B g ginv h1 h2 h3 h4
  have t1 : gᵀ * ginvᵀ = 1 := by rw [← Matrix.transpose_mul, h4, Matrix.transpose_one]
  have t2 : ginvᵀ * gᵀ = 1 := by rw [← Matrix.transpose_mul, h3, Matrix.transpose_one]
  simp only [OMA.S_mo_483854.congAct]
  refine ⟨?_, ?_, ?_⟩
  · calc g * A * gᵀ * (ginvᵀ * Ainv * ginv) = g * (A * (gᵀ * ginvᵀ) * Ainv) * ginv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [t1, Matrix.mul_one, h1, Matrix.mul_one, h3]
  · calc ginvᵀ * Ainv * ginv * (g * A * gᵀ) = ginvᵀ * (Ainv * (ginv * g) * A) * gᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h4, Matrix.mul_one, h2, Matrix.mul_one, t2]
  · calc ginvᵀ * Ainv * ginv * (g * B * gᵀ) = ginvᵀ * (Ainv * (ginv * g) * B) * gᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4, Matrix.mul_one]

theorem p5b : (∀ (r : ℕ) (K : Type 0) [CommRing K] (lam : Fin r → K),
      OMA.S_mo_483854.sympJ r K * (-OMA.S_mo_483854.sympJ r K) = 1 ∧
      (-OMA.S_mo_483854.sympJ r K) * OMA.S_mo_483854.pencilB lam =
        Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal lam)) := by
  intro r K _ lam
  simp [OMA.S_mo_483854.sympJ, OMA.S_mo_483854.pencilB, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem mob {K : Type} [Field K] (a b c d x y : K) (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  rw [div_sub_div _ _ hx hy]; congr 1; ring

theorem p5c : (∀ (K : Type 0) [Field K] (a b c d x₁ x₂ x₃ x₄ : K),
      a * d - b * c ≠ 0 →
      c * x₁ + d ≠ 0 → c * x₂ + d ≠ 0 → c * x₃ + d ≠ 0 → c * x₄ + d ≠ 0 →
      x₁ ≠ x₄ → x₂ ≠ x₃ →
      OMA.S_mo_483854.crossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
        ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
      OMA.S_mo_483854.crossRatio x₁ x₂ x₃ x₄) := by
  intro K _ a b c d x₁ x₂ x₃ x₄ hD h1 h2 h3 h4 h14 h23
  unfold OMA.S_mo_483854.crossRatio
  rw [mob a b c d _ _ h1 h3, mob a b c d _ _ h2 h4, mob a b c d _ _ h1 h4, mob a b c d _ _ h2 h3]
  have e14 : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr h14
  have e23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr h23
  field_simp

theorem cr {K : Type} [Field K] (s : K) (h2 : (2:K) ≠ 0) (hs : s + 1 ≠ 0) :
    OMA.S_mo_483854.crossRatio 1 (-1) 0 ((s - 1) / (s + 1)) = s := by
  unfold OMA.S_mo_483854.crossRatio
  rw [show (1:K) - (s-1)/(s+1) = 2/(s+1) by field_simp; ring,
    show (-1:K) - (s-1)/(s+1) = -(2*s)/(s+1) by field_simp; ring]
  field_simp
  ring

theorem p5d : (∀ (K : Type 0) [Field K] (r : ℕ) (t : Fin (r - 3) → K),
      (2 : K) ≠ 0 → (∀ j, t j + 1 ≠ 0) →
      ∃ (lam : Fin r → K),
        ∀ (j : Fin (r - 3)) (h0 : 0 < r) (h1 : 1 < r) (h2 : 2 < r) (hj : j.val + 3 < r),
          OMA.S_mo_483854.crossRatio (lam ⟨0, h0⟩) (lam ⟨1, h1⟩) (lam ⟨2, h2⟩) (lam ⟨j.val + 3, hj⟩) = t j) := by
  intro K _ r t h2 ht
  refine ⟨fun i => if h : 3 ≤ i.val then (t ⟨i.val - 3, by omega⟩ - 1) / (t ⟨i.val - 3, by omega⟩ + 1)
    else if i.val = 0 then 1 else if i.val = 1 then -1 else 0, ?_⟩
  intro j h0 h1 h2' hj
  have e : (⟨j.val + 3 - 3, by omega⟩ : Fin (r - 3)) = j := by ext; simp
  simp only [show ¬ (3 ≤ 0) by omega, show ¬ (3 ≤ 1) by omega, show ¬ (3 ≤ 2) by omega,
    show 3 ≤ j.val + 3 by omega, dite_true, dite_false, if_true, if_false,
    show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, e]
  exact cr _ h2 (ht j)

theorem p6conv (r : ℕ) (K : Type 0) [CommRing K]
      (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K)
      (h1 : ∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0)
      (h2 : ∀ i : Fin r, D i i = -A i i) :
      (-B + Bᵀ = 0 ∧ A + Dᵀ = 0 ∧ -D + -Aᵀ = 0 ∧ C + -Cᵀ = 0) ∧
      (-(B * diagonal lam) + diagonal lam * Bᵀ = 0 ∧ A * diagonal lam + diagonal lam * Dᵀ = 0 ∧
       -(D * diagonal lam) + -(diagonal lam * Aᵀ) = 0 ∧ C * diagonal lam + -(diagonal lam * Cᵀ) = 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ext i j <;>
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul] <;>
      by_cases hij : i = j
    all_goals first
      | (subst hij; (try simp only [h2]); ring)
      | (obtain ⟨a1, b1, c1, d1⟩ := h1 i j hij
         obtain ⟨a2, b2, c2, d2⟩ := h1 j i (Ne.symm hij)
         simp [a1, b1, c1, d1, a2, b2, c2, d2])

theorem p6 : (∀ (r : ℕ) (K : Type 0) [CommRing K] [IsDomain K]
      (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K),
      (2 : K) ≠ 0 →
      (∀ i j : Fin r, i ≠ j → lam i ≠ lam j) →
      ((OMA.S_mo_483854.lieCong (Matrix.fromBlocks A B C D) (OMA.S_mo_483854.sympJ r K) = 0 ∧
        OMA.S_mo_483854.lieCong (Matrix.fromBlocks A B C D) (OMA.S_mo_483854.pencilB lam) = 0) ↔
      ((∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0) ∧
        (∀ i : Fin r, D i i = -A i i)))) := by
  intro r K _ _ lam A B C D _ hlam
  simp only [OMA.S_mo_483854.lieCong, OMA.S_mo_483854.sympJ, OMA.S_mo_483854.pencilB,
    Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero,
    Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, add_zero, zero_add]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4⟩⟩
    have e1 := fun i j => congrFun (congrFun h1 i) j
    have e2 := fun i j => congrFun (congrFun h2 i) j
    have e4 := fun i j => congrFun (congrFun h4 i) j
    have f1 := fun i j => congrFun (congrFun g1 i) j
    have f2 := fun i j => congrFun (congrFun g2 i) j
    have f4 := fun i j => congrFun (congrFun g4 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at e1 e2 e4 f1 f2 f4
    have hD : ∀ i j, D i j = - A j i := fun i j => by linear_combination e2 j i
    refine ⟨fun i j hij => ?_, fun i => hD i i⟩
    have hl : lam j - lam i ≠ 0 := sub_ne_zero.mpr (hlam j i (Ne.symm hij))
    have hA : A i j = 0 := by
      have := f2 i j
      rw [hD j i] at this
      have h' : A i j * (lam j - lam i) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h').resolve_right hl
    have hB : B i j = 0 := by
      have := f1 i j
      have h' : B i j * (lam j - lam i) = 0 := by linear_combination -this + lam i * e1 i j
      exact (mul_eq_zero.mp h').resolve_right hl
    have hC : C i j = 0 := by
      have := f4 i j
      have h' : C i j * (lam j - lam i) = 0 := by linear_combination this - lam i * e4 i j
      exact (mul_eq_zero.mp h').resolve_right hl
    have hA' : A j i = 0 := by
      have := f2 j i
      rw [hD i j] at this
      have h' : A j i * (lam i - lam j) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (hlam i j hij))
    refine ⟨hA, hB, hC, ?_⟩
    rw [hD, hA']; simp
  · rintro ⟨h1, h2⟩
    exact p6conv r K lam A B C D h1 h2

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_483854.main :=
  ⟨OMAH.part1, OMAH.part2, OMAH.part3, OMAH.count, OMAH.part4.1, OMAH.part4.2.1, OMAH.part4.2.2,
    OMAH.part5, OMAH.p5a, OMAH.p5b, OMAH.p5c, OMAH.p5d, OMAH.p6⟩
