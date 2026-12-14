import OMAStatements.S_mo_501971
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_501971

theorem x191_foldl_gen {α : Type} (f : α → ℤ) (l : List α) (c : ℤ) :
    l.foldl (fun acc j => acc + f j) c = c + (l.map f).sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem x191_fold_sum (N : Nat) (f : Fin N → ℤ) :
    (List.finRange N).foldl (fun acc j => acc + f j) 0 = ∑ j, f j := by
  rw [x191_foldl_gen, zero_add, Fin.sum_univ_def]

theorem x191_symm_sum {N : Nat} (F : Fin N → Fin N → ℤ) :
    ∑ j, ∑ k, (F j k + F k j) = 2 * ∑ j, ∑ k, F j k := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => F k j)]
  ring

theorem x191_cs_id {N : Nat} (w s : Fin N → ℤ) :
    ∑ j, ∑ k, w j * w k * (s j - s k) ^ 2 =
      2 * ((∑ j, s j * s j * w j) * (∑ j, w j) - (∑ j, s j * w j) * (∑ j, s j * w j)) := by
  have e : ∀ j k, w j * w k * (s j - s k) ^ 2 =
      (s j * s j * w j * w k - s j * w j * (s k * w k)) +
      (s k * s k * w k * w j - s k * w k * (s j * w j)) := by intros; ring
  simp only [e]
  rw [x191_symm_sum (fun j k => s j * s j * w j * w k - s j * w j * (s k * w k))]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul_sum]

theorem x191_mono_id {N : Nat} (s u v : Fin N → ℤ) :
    ∑ j, ∑ k, (s j - s k) * (v j * u k - u j * v k) =
      2 * ((∑ j, s j * v j) * (∑ j, u j) - (∑ j, s j * u j) * (∑ j, v j)) := by
  have e : ∀ j k, (s j - s k) * (v j * u k - u j * v k) =
      (s j * v j * u k - s j * u j * v k) + (s k * v k * u j - s k * u k * v j) := by
    intros; ring
  simp only [e]
  rw [x191_symm_sum (fun j k => s j * v j * u k - s j * u j * v k)]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul_sum]

theorem x191_cross (a1 a2 P1 Q1 P2 Q2 : ℤ) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hP1 : 0 ≤ P1) (hQ1 : 0 ≤ Q1) (hP2 : 0 ≤ P2) (hQ2 : 0 ≤ Q2)
    (h : P1 * Q2 ≤ P2 * Q1) (rk t m : ℕ) :
    a1 * P1 ^ (2 * (rk + t)) * Q1 ^ (2 * m) * (a2 * P2 ^ (2 * rk) * Q2 ^ (2 * (m + t))) ≤
      a1 * P2 ^ (2 * (rk + t)) * Q2 ^ (2 * m) * (a2 * P1 ^ (2 * rk) * Q1 ^ (2 * (m + t))) := by
  have e1 : a1 * P1 ^ (2 * (rk + t)) * Q1 ^ (2 * m) * (a2 * P2 ^ (2 * rk) * Q2 ^ (2 * (m + t))) =
      (a1 * a2 * P1 ^ (2 * rk) * P2 ^ (2 * rk) * Q1 ^ (2 * m) * Q2 ^ (2 * m)) *
        (P1 * Q2) ^ (2 * t) := by ring
  have e2 : a1 * P2 ^ (2 * (rk + t)) * Q2 ^ (2 * m) * (a2 * P1 ^ (2 * rk) * Q1 ^ (2 * (m + t))) =
      (a1 * a2 * P1 ^ (2 * rk) * P2 ^ (2 * rk) * Q1 ^ (2 * m) * Q2 ^ (2 * m)) *
        (P2 * Q1) ^ (2 * t) := by ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) h _


theorem x191_N_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knNormSq N r a R p q = ∑ j, wTerm r a R p q j := x191_fold_sum _ _

theorem x191_M_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knMomentNum N r a R p q = ∑ j, (r j : ℤ) * wTerm r a R p q j := x191_fold_sum _ _

theorem x191_Q_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knSecondNum N r a R p q = ∑ j, (r j : ℤ) * (r j : ℤ) * wTerm r a R p q j :=
  x191_fold_sum _ _

theorem x191_w_nonneg {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) :
    0 ≤ wTerm r a R p q j := by unfold wTerm; positivity

theorem x191_w_pos {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a j) : 0 < wTerm r a R p q j := by
  unfold wTerm
  have : (0 : ℤ) < a j := by exact_mod_cast ha
  have : (0 : ℤ) < p := by exact_mod_cast hp
  have : (0 : ℤ) < q := by exact_mod_cast hq
  positivity

theorem x191_w_zero {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N)
    (ha : a j = 0) : wTerm r a R p q j = 0 := by simp [wTerm, ha]

theorem x191_q1 (N R : Nat) (r a : Fin N → Nat) (hj : ∃ j, 0 < a j)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < knNormSq N r a R p q ∧
    knMomentNum N r a R p q * knMomentNum N r a R p q ≤
      knSecondNum N r a R p q * knNormSq N r a R p q ∧
    (knMomentNum N r a R p q * knMomentNum N r a R p q =
      knSecondNum N r a R p q * knNormSq N r a R p q ↔
      ∀ j k : Fin N, 0 < a j → 0 < a k → r j = r k) := by
  rw [x191_N_eq, x191_M_eq, x191_Q_eq]
  set w := wTerm r a R p q with hw
  have key := x191_cs_id w (fun j => (r j : ℤ))
  have hterm : ∀ j k, 0 ≤ w j * w k * ((r j : ℤ) - r k) ^ 2 := fun j k => by
    have := x191_w_nonneg r a R p q j
    have := x191_w_nonneg r a R p q k
    positivity
  have hS : 0 ≤ ∑ j, ∑ k, w j * w k * ((r j : ℤ) - r k) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hterm j k
  obtain ⟨j0, hj0⟩ := hj
  refine ⟨?_, ?_, ?_⟩
  · calc (0 : ℤ) < w j0 := x191_w_pos r a R p q j0 hp hq hj0
      _ ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => x191_w_nonneg r a R p q j)
            (Finset.mem_univ _)
  · linarith
  · constructor
    · intro heq j k hj hk
      have h0 : ∑ j, ∑ k, w j * w k * ((r j : ℤ) - r k) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => hterm j k)] at h0
      have h1 := h0 j (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm j k)] at h1
      have h2 := h1 k (Finset.mem_univ _)
      have pj := x191_w_pos r a R p q j hp hq hj
      have pk := x191_w_pos r a R p q k hp hq hk
      have : ((r j : ℤ) - r k) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (by positivity)
        · exact h
      have : (r j : ℤ) = r k := by nlinarith
      exact_mod_cast this
    · intro hall
      have h0 : ∑ j, ∑ k, w j * w k * ((r j : ℤ) - r k) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro k _
        rcases Nat.eq_zero_or_pos (a j) with hj | hj
        · simp [hw, x191_w_zero r a R p q j hj]
        rcases Nat.eq_zero_or_pos (a k) with hk | hk
        · simp [hw, x191_w_zero r a R p q k hk]
        simp [hall j k hj hk]
      linarith

theorem x191_q2 (N R : Nat) (r a : Fin N → Nat) (hR : ∀ j, r j ≤ R)
    (p₁ q₁ p₂ q₂ : Nat) (h : p₁ * q₂ ≤ p₂ * q₁) :
    knMomentNum N r a R p₁ q₁ * knNormSq N r a R p₂ q₂ ≤
      knMomentNum N r a R p₂ q₂ * knNormSq N r a R p₁ q₁ := by
  rw [x191_N_eq, x191_M_eq, x191_N_eq, x191_M_eq]
  have key := x191_mono_id (fun j => (r j : ℤ)) (wTerm r a R p₁ q₁) (wTerm r a R p₂ q₂)
  have hZ : ((p₁ : ℤ) * q₂ ≤ (p₂ : ℤ) * q₁) := by exact_mod_cast h
  have hS : 0 ≤ ∑ j, ∑ k, ((r j : ℤ) - r k) *
      (wTerm r a R p₂ q₂ j * wTerm r a R p₁ q₁ k - wTerm r a R p₁ q₁ j * wTerm r a R p₂ q₂ k) := by
    apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro k _
    rcases le_total (r k) (r j) with hkj | hjk
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkj
      have hRk : R - r k = R - r j + t := by have := hR j; omega
      apply mul_nonneg
      · have : (r k : ℤ) ≤ r j := by exact_mod_cast hkj
        linarith
      · apply sub_nonneg.2
        unfold wTerm
        rw [hRk, ht]
        have := x191_cross (a j) (a k) p₁ q₁ p₂ q₂ (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) (by positivity) hZ (r k) t (R - (r k + t))
        linarith
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjk
      have hRj : R - r j = R - r k + t := by have := hR k; omega
      apply mul_nonneg_of_nonpos_of_nonpos
      · have : (r j : ℤ) ≤ r k := by exact_mod_cast hjk
        linarith
      · apply sub_nonpos.2
        unfold wTerm
        rw [hRj, ht]
        have := x191_cross (a k) (a j) p₁ q₁ p₂ q₂ (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) (by positivity) hZ (r j) t (R - (r j + t))
        linarith
  linarith


theorem x191_q3 (N R : Nat) (r a : Fin N → Nat) (r₀ : Nat) (h0 : ∀ j, 0 < a j → r j = r₀)
    (p q : Nat) :
    knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q ∧
    -knMomentNum N r a R p q = -(r₀ : Int) * knNormSq N r a R p q := by
  have : knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q := by
    rw [x191_N_eq, x191_M_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rcases Nat.eq_zero_or_pos (a j) with hj | hj
    · simp [x191_w_zero r a R p q j hj]
    · rw [h0 j hj]
  exact ⟨this, by rw [this]; ring⟩

theorem x191_q4a (N R : Nat) (r a : Fin N → Nat) (rMin : Nat)
    (hmin : ∀ j, 0 < a j → rMin ≤ r j) (p q : Nat) :
    (rMin : Int) * knNormSq N r a R p q ≤ knMomentNum N r a R p q := by
  rw [x191_N_eq, x191_M_eq, Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rcases Nat.eq_zero_or_pos (a j) with hj | hj
  · simp [x191_w_zero r a R p q j hj]
  · apply mul_le_mul_of_nonneg_right _ (x191_w_nonneg r a R p q j)
    exact_mod_cast hmin j hj

theorem x191_term_bound {N : Nat} (r a : Fin N → Nat) (R p q rMin : Nat) (j : Fin N)
    (hR : r j ≤ R) (hmin : 0 < a j → rMin ≤ r j) (hpq : p ≤ q) :
    (q : ℤ) * (((r j : ℤ) - rMin) * wTerm r a R p q j) ≤
      (R : ℤ) * a j * p * ((p : ℤ) ^ (2 * rMin) * (q : ℤ) ^ (2 * (R - rMin))) := by
  have hP : (0 : ℤ) ≤ p := by positivity
  have hQ : (0 : ℤ) ≤ q := by positivity
  have hPQ : (p : ℤ) ≤ q := by exact_mod_cast hpq
  rcases Nat.eq_zero_or_pos (a j) with hj | hj
  · simp [x191_w_zero r a R p q j hj]
    positivity
  have hm := hmin hj
  rcases Nat.eq_or_lt_of_le hm with he | hlt
  · rw [← he, sub_self, zero_mul, mul_zero]; positivity
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
  have hRm : R - rMin = R - r j + (t + 1) := by omega
  have hrR : ((r j : ℤ) - rMin) ≤ R := by
    have : (r j : ℤ) ≤ R := by exact_mod_cast hR
    have : (0 : ℤ) ≤ rMin := by positivity
    linarith
  unfold wTerm
  rw [hRm, ht]
  have hpow : (p : ℤ) ^ (2 * t + 1) ≤ (q : ℤ) ^ (2 * t + 1) := pow_le_pow_left₀ hP hPQ _
  have e1 : (q : ℤ) * (((↑(rMin + t + 1) : ℤ) - rMin) * ((a j : ℤ) * (p : ℤ) ^ (2 * (rMin + t + 1)) *
      (q : ℤ) ^ (2 * (R - (rMin + t + 1))))) =
      ((↑(rMin + t + 1) : ℤ) - rMin) * ((a j : ℤ) * p * q * (p : ℤ) ^ (2 * rMin) *
        (q : ℤ) ^ (2 * (R - (rMin + t + 1)))) * (p : ℤ) ^ (2 * t + 1) := by ring
  have e2 : (R : ℤ) * a j * p * ((p : ℤ) ^ (2 * rMin) * (q : ℤ) ^ (2 * (R - (rMin + t + 1) + (t + 1)))) =
      (R : ℤ) * ((a j : ℤ) * p * q * (p : ℤ) ^ (2 * rMin) *
        (q : ℤ) ^ (2 * (R - (rMin + t + 1)))) * (q : ℤ) ^ (2 * t + 1) := by ring
  rw [e1, e2]
  have hC : (0 : ℤ) ≤ (a j : ℤ) * p * q * (p : ℤ) ^ (2 * rMin) *
        (q : ℤ) ^ (2 * (R - (rMin + t + 1))) := by positivity
  have hsub : (0 : ℤ) ≤ (↑(rMin + t + 1) : ℤ) - rMin := by push_cast; linarith
  apply mul_le_mul (mul_le_mul_of_nonneg_right (by rw [← ht]; exact hrR) hC) hpow
    (by positivity) (by positivity)

theorem x191_q4b (N R : Nat) (r a : Fin N → Nat) (hR : ∀ j, r j ≤ R) (rMin : Nat)
    (hmin : ∀ j, 0 < a j → rMin ≤ r j) (hex : ∃ j, 0 < a j ∧ r j = rMin)
    (e₁ e₂ : Nat) (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    ∃ D : Nat, 0 < D ∧
      ∀ p q : Nat, 0 < p → 0 < q → p * D < q →
        (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) <
          (e₁ : Int) * knNormSq N r a R p q := by
  obtain ⟨j0, hj0, hr0⟩ := hex
  refine ⟨e₂ * R * (∑ j, a j) + 1, by omega, ?_⟩
  intro p q hp hq hD
  set A : ℕ := ∑ j, a j with hA
  have hpq : p ≤ q := by
    have : p ≤ p * (e₂ * R * A + 1) := Nat.le_mul_of_pos_right p (by omega)
    omega
  set T : ℤ := (p : ℤ) ^ (2 * rMin) * (q : ℤ) ^ (2 * (R - rMin)) with hT
  have hTpos : 0 < T := by
    have : (0 : ℤ) < p := by exact_mod_cast hp
    have : (0 : ℤ) < q := by exact_mod_cast hq
    positivity
  have hdiff : knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q =
      ∑ j, (((r j : ℤ) - rMin) * wTerm r a R p q j) := by
    rw [x191_N_eq, x191_M_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hbound : (q : ℤ) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) ≤
      (R : ℤ) * A * p * T := by
    rw [hdiff, Finset.mul_sum, hA]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    exact x191_term_bound r a R p q rMin j (hR j) (hmin j) hpq
  have hNlow : (a j0 : ℤ) * T ≤ knNormSq N r a R p q := by
    rw [x191_N_eq]
    have : wTerm r a R p q j0 = (a j0 : ℤ) * T := by
      unfold wTerm; rw [hr0, hT]; ring
    rw [← this]
    exact Finset.single_le_sum (fun j _ => x191_w_nonneg r a R p q j) (Finset.mem_univ _)
  have hDz : (p : ℤ) * (e₂ * R * A + 1) < q := by exact_mod_cast hD
  have ha0 : (1 : ℤ) ≤ a j0 := by exact_mod_cast hj0
  have he1 : (1 : ℤ) ≤ e₁ := by exact_mod_cast he₁
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
  have hpz : (0 : ℤ) ≤ p := by positivity
  have he2 : (0 : ℤ) ≤ e₂ := by positivity
  -- q * e2 * diff ≤ e2 R A p T < q T ≤ q e1 N
  have s1 : (q : ℤ) * ((e₂ : ℤ) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q))
      ≤ (e₂ : ℤ) * ((R : ℤ) * A * p * T) := by
    have := mul_le_mul_of_nonneg_left hbound he2
    linarith
  have s2 : (e₂ : ℤ) * ((R : ℤ) * A * p * T) < (q : ℤ) * T := by
    have : (e₂ : ℤ) * R * A * p < q := by nlinarith
    have := mul_lt_mul_of_pos_right this hTpos
    linarith
  have s3 : (q : ℤ) * T ≤ (q : ℤ) * ((e₁ : ℤ) * knNormSq N r a R p q) := by
    apply mul_le_mul_of_nonneg_left _ hqpos.le
    have : T ≤ (a j0 : ℤ) * T := by nlinarith
    have hN0 : 0 ≤ knNormSq N r a R p q := by linarith
    nlinarith
  have := lt_of_le_of_lt s1 (lt_of_lt_of_le s2 s3)
  exact lt_of_mul_lt_mul_left this hqpos.le

theorem x191_futaki (M : Type) (n : Nat) (I : (M → Int) → Int) (vol : Int) (S H : M → Int)
    (hadd : ∀ u v : M → Int, I (fun x => u x + v x) = I u + I v)
    (hsmul : ∀ c : Int, ∀ u : M → Int, I (fun x => c * u x) = c * I u)
    (hvol : I (fun _ => 1) = vol) :
    0 < factNat n ∧
    I (fun x => vol * S x - I S) = 0 ∧
    (∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H) ∧
    (∀ cRe cIm Fval : Int, (factNat n : Int) * Fval = futakiNum I vol S H →
      (futakiNum I vol S (fun _ => cRe), futakiNum I vol S (fun x => H x + cIm)) =
        (0, (factNat n : Int) * Fval)) ∧
    (∀ s₀ : Int, (∀ x, S x = s₀) → futakiNum I vol S H = 0) := by
  have hfact : ∀ m, 0 < factNat m := by
    intro m; induction m with
    | zero => simp [factNat]
    | succ m ih => simp only [factNat]; positivity
  have hconst : ∀ c : Int, I (fun _ => c) = c * vol := by
    intro c
    have := hsmul c (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hvol]
  have hzero : I (fun x => vol * S x - I S) = 0 := by
    have e : (fun x => vol * S x - I S) = (fun x => (fun y => vol * S y) x + (fun _ => -I S) x) := by
      funext x; simp; ring
    rw [e, hadd, hsmul, hconst]
    ring
  have hshift : ∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
    intro c
    unfold futakiNum
    have e : (fun x => (H x + c) * (vol * S x - I S)) =
        (fun x => (fun y => H y * (vol * S y - I S)) x +
          (fun y => c * (fun z => vol * S z - I S) y) x) := by
      funext x; simp; ring
    rw [e, hadd, hsmul, hzero]
    simp
  have hconstH : ∀ c : Int, futakiNum I vol S (fun _ => c) = 0 := by
    intro c
    unfold futakiNum
    rw [hsmul c (fun x => vol * S x - I S), hzero, mul_zero]
  refine ⟨hfact n, hzero, hshift, ?_, ?_⟩
  · intro cRe cIm Fval hF
    rw [hconstH, hshift, hF]
  · intro s₀ hs
    unfold futakiNum
    have hS : S = fun _ => s₀ := funext hs
    have e : (fun x => H x * (vol * S x - I S)) = (fun x => (0 : ℤ) * (fun _ => (1 : ℤ)) x) := by
      funext x
      rw [hS, hconst]; ring
    rw [e, hsmul]; simp

end OMA.S_mo_501971

theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  refine ⟨?_, OMA.S_mo_501971.x191_futaki⟩
  intro N R r a hR hj
  refine ⟨fun p q hp hq => OMA.S_mo_501971.x191_q1 N R r a hj p q hp hq,
    fun p₁ q₁ p₂ q₂ _ _ _ _ h => OMA.S_mo_501971.x191_q2 N R r a hR p₁ q₁ p₂ q₂ h,
    fun r₀ h0 p q _ _ => OMA.S_mo_501971.x191_q3 N R r a r₀ h0 p q,
    fun rMin hmin hex => ⟨fun p q _ _ => OMA.S_mo_501971.x191_q4a N R r a rMin hmin p q,
      fun e₁ e₂ he₁ he₂ => OMA.S_mo_501971.x191_q4b N R r a hR rMin hmin hex e₁ e₂ he₁ he₂⟩⟩
