import OMAStatements.S_mo_397814

namespace OMA.P_mo_397814

open OMA.S_mo_397814

private theorem strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have aux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      exact h n (fun m hm => ih m (by omega))
  intro n
  exact aux (n + 1) n (Nat.lt_succ_self n)

-- ============================================================================
-- Section 1: Binomial Coefficients mod 2 & Lucas's Theorem
-- ============================================================================

private theorem chooseMod2_gt : ∀ a b : Nat, a < b → chooseMod2 a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    simp only [chooseMod2]
    rw [chooseMod2_gt a b (by omega), chooseMod2_gt a (b + 1) (by omega)]
    rfl

private theorem chooseMod2_self : ∀ a : Nat, chooseMod2 a a = true
  | 0 => rfl
  | a + 1 => by
    simp only [chooseMod2]
    rw [chooseMod2_self a, chooseMod2_gt a (a + 1) (Nat.lt_succ_self a)]
    rfl

private theorem chooseMod2_add2 (a b : Nat) :
    chooseMod2 (a + 2) (b + 2) = xor (chooseMod2 a b) (chooseMod2 a (b + 2)) := by
  simp only [chooseMod2]
  cases chooseMod2 a b <;> cases chooseMod2 a (b + 1) <;> cases chooseMod2 a (b + 2) <;> rfl

private theorem chooseMod2_even_odd : ∀ a b : Nat, chooseMod2 (2 * a) (2 * b + 1) = false
  | 0, _ => rfl
  | a + 1, 0 => by
    have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
    rw [h1]
    simp only [chooseMod2]
    rw [chooseMod2_even_odd a 0]
    cases chooseMod2 (2 * a) 0 <;> rfl
  | a + 1, b + 1 => by
    have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
    have h2 : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
    rw [h1, h2, chooseMod2_add2, chooseMod2_even_odd a b, ← h2, chooseMod2_even_odd a (b + 1)]
    rfl

private theorem chooseMod2_even_even : ∀ a b : Nat, chooseMod2 (2 * a) (2 * b) = chooseMod2 a b
  | _, 0 => by simp [chooseMod2]
  | 0, _ + 1 => rfl
  | a + 1, b + 1 => by
    have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
    have h2 : 2 * (b + 1) = 2 * b + 2 := by omega
    rw [h1, h2, chooseMod2_add2, chooseMod2_even_even a b, ← h2, chooseMod2_even_even a (b + 1)]
    rfl

private theorem chooseMod2_odd_even (a b : Nat) :
    chooseMod2 (2 * a + 1) (2 * b) = chooseMod2 a b := by
  cases b with
  | zero => simp [chooseMod2]
  | succ b =>
    have h : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
    rw [h]
    simp only [chooseMod2]
    rw [chooseMod2_even_odd a b]
    have h2 : 2 * b + 2 = 2 * (b + 1) := by omega
    rw [h2, chooseMod2_even_even a (b + 1)]
    cases chooseMod2 a (b + 1) <;> rfl

private theorem chooseMod2_odd_odd (a b : Nat) :
    chooseMod2 (2 * a + 1) (2 * b + 1) = chooseMod2 a b := by
  simp only [chooseMod2]
  rw [chooseMod2_even_even a b, chooseMod2_even_odd a b]
  cases chooseMod2 a b <;> rfl

private theorem lucas_mod2 (a b : Nat) :
    chooseMod2 a b = (chooseMod2 (a / 2) (b / 2) && chooseMod2 (a % 2) (b % 2)) := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have hma : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hmb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hma with h0 | h1 <;> rcases hmb with g0 | g1
  · have hL : chooseMod2 a b = chooseMod2 (2 * (a / 2)) (2 * (b / 2)) := by congr 1 <;> omega
    rw [hL, chooseMod2_even_even, h0, g0]; simp [chooseMod2]
  · have hL : chooseMod2 a b = chooseMod2 (2 * (a / 2)) (2 * (b / 2) + 1) := by congr 1 <;> omega
    rw [hL, chooseMod2_even_odd, h0, g1]; simp [chooseMod2]
  · have hL : chooseMod2 a b = chooseMod2 (2 * (a / 2) + 1) (2 * (b / 2)) := by congr 1 <;> omega
    rw [hL, chooseMod2_odd_even, h1, g0]; simp [chooseMod2]
  · have hL : chooseMod2 a b = chooseMod2 (2 * (a / 2) + 1) (2 * (b / 2) + 1) := by congr 1 <;> omega
    rw [hL, chooseMod2_odd_odd, h1, g1]; simp [chooseMod2]

private theorem chooseMod2_pow2_shift : ∀ (r a b : Nat),
    chooseMod2 (a * 2 ^ r) (b * 2 ^ r) = chooseMod2 a b
  | 0, a, b => by simp
  | r + 1, a, b => by
    have h1 : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ r) 2]
    have h2 : b * 2 ^ (r + 1) = 2 * (b * 2 ^ r) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ r) 2]
    rw [h1, h2, chooseMod2_even_even, chooseMod2_pow2_shift r a b]

private theorem chooseMod2_block : ∀ (r a b j : Nat), j < 2 ^ r →
    chooseMod2 (a * 2 ^ r + j) (b * 2 ^ r) = chooseMod2 a b
  | 0, a, b, j, hj => by
    have : j = 0 := by omega
    subst this; simp
  | r + 1, a, b, j, hj => by
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [lucas_mod2]
    have ha2 : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    have hb2 : b * 2 ^ (r + 1) = 2 * (b * 2 ^ r) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    have hdiv1 : (a * 2 ^ (r + 1) + j) / 2 = a * 2 ^ r + j / 2 := by rw [ha2]; omega
    have hdiv2 : (b * 2 ^ (r + 1)) / 2 = b * 2 ^ r := by rw [hb2]; omega
    have hmod2 : (b * 2 ^ (r + 1)) % 2 = 0 := by rw [hb2]; omega
    rw [hdiv1, hdiv2, hmod2]
    simp only [chooseMod2, Bool.and_true]
    exact chooseMod2_block r a b (j / 2) (by rw [hpow] at hj; omega)

private theorem chooseMod2_block_self (r m j : Nat) (hj : j < 2 ^ r) :
    chooseMod2 (m * 2 ^ r + j) (m * 2 ^ r) = true := by
  rw [chooseMod2_block r m m j hj, chooseMod2_self]

private theorem chooseMod2_block_low : ∀ (r m a b : Nat), a < 2 ^ r → b < 2 ^ r →
    chooseMod2 (m * 2 ^ r + a) b = chooseMod2 a b
  | 0, _, a, b, ha, hb => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp [chooseMod2]
  | r + 1, m, a, b, ha, hb => by
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [lucas_mod2 (m * 2 ^ (r + 1) + a) b, lucas_mod2 a b]
    have hm2 : m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    have hdiv1 : (m * 2 ^ (r + 1) + a) / 2 = m * 2 ^ r + a / 2 := by rw [hm2]; omega
    have hmod1 : (m * 2 ^ (r + 1) + a) % 2 = a % 2 := by rw [hm2]; omega
    rw [hdiv1, hmod1, chooseMod2_block_low r m (a / 2) (b / 2) (by rw [hpow] at ha; omega) (by rw [hpow] at hb; omega)]

private theorem chooseMod2_pow2_odd (r m : Nat) (hm : m % 2 = 1) :
    chooseMod2 (2 ^ r * m) (2 ^ r) = true := by
  have h1 : chooseMod2 (2 ^ r * m) (2 ^ r) = chooseMod2 (m * 2 ^ r) (1 * 2 ^ r) := by
    rw [Nat.mul_comm (2 ^ r) m, Nat.one_mul]
  rw [h1, chooseMod2_pow2_shift]
  have hm' : m = 2 * (m / 2) + 1 := by omega
  have h1' : (1 : Nat) = 2 * 0 + 1 := rfl
  rw [hm', h1', chooseMod2_odd_odd (m / 2) 0]
  simp [chooseMod2]

private theorem chooseMod2_pow2_add_pow2 : ∀ (i j : Nat),
    chooseMod2 (2 ^ i + 2 ^ j) (2 ^ i) = decide (i ≠ j)
  | 0, 0 => rfl
  | 0, j + 1 => by
    have h : 2 ^ 0 + 2 ^ (j + 1) = 2 * (2 ^ j) + 1 := by rw [Nat.pow_succ]; omega
    rw [h, Nat.pow_zero]
    have h2 : (1 : Nat) = 2 * 0 + 1 := rfl
    rw [h2, chooseMod2_odd_odd]
    simp [chooseMod2]
  | i + 1, 0 => by
    have h : 2 ^ (i + 1) + 2 ^ 0 = 2 * (2 ^ i) + 1 := by rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (i + 1) = 2 * (2 ^ i) := by rw [Nat.pow_succ]; omega
    rw [h, h2, chooseMod2_odd_even, chooseMod2_self]
    simp
  | i + 1, j + 1 => by
    have h1 : 2 ^ (i + 1) + 2 ^ (j + 1) = 2 * (2 ^ i + 2 ^ j) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have h2 : 2 ^ (i + 1) = 2 * (2 ^ i) := by rw [Nat.pow_succ]; omega
    rw [h1, h2, chooseMod2_even_even, chooseMod2_pow2_add_pow2 i j]
    by_cases hij : i = j <;> simp [hij]

private theorem chooseMod2_add_assoc_mul : ∀ (s : Nat) (a i j : Nat),
    a + i + j ≤ s →
    (chooseMod2 (a + i) i && chooseMod2 (a + i + j) j) =
    (chooseMod2 (i + j) i && chooseMod2 (a + i + j) (i + j))
  | 0, a, i, j, hs => by
    have : a = 0 := by omega
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | s + 1, a, i, j, hs => by
    rw [lucas_mod2 (a + i) i, lucas_mod2 (a + i + j) j,
        lucas_mod2 (i + j) i, lucas_mod2 (a + i + j) (i + j)]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hi with hi | hi <;> rcases hj with hj | hj
    · have d1 : (a + i) / 2 = a / 2 + i / 2 := by omega
      have d2 : (a + i + j) / 2 = a / 2 + i / 2 + j / 2 := by omega
      have d3 : (i + j) / 2 = i / 2 + j / 2 := by omega
      have m1 : (a + i) % 2 = 0 := by omega
      have m2 : (a + i + j) % 2 = 0 := by omega
      have m3 : (i + j) % 2 = 0 := by omega
      rw [d1, d2, d3, m1, m2, m3, hi, hj]
      simp only [chooseMod2, Bool.and_true]
      exact chooseMod2_add_assoc_mul s (a / 2) (i / 2) (j / 2) (by omega)
    · have d1 : (a + i) / 2 = a / 2 + i / 2 := by omega
      have d2 : (a + i + j) / 2 = a / 2 + i / 2 + j / 2 := by omega
      have d3 : (i + j) / 2 = i / 2 + j / 2 := by omega
      have m1 : (a + i) % 2 = 0 := by omega
      have m2 : (a + i + j) % 2 = 1 := by omega
      have m3 : (i + j) % 2 = 1 := by omega
      rw [d1, d2, d3, m1, m2, m3, hi, hj]
      simp only [chooseMod2, Bool.xor_false, Bool.and_true]
      exact chooseMod2_add_assoc_mul s (a / 2) (i / 2) (j / 2) (by omega)
    · have d1 : (a + i) / 2 = a / 2 + i / 2 := by omega
      have d2 : (a + i + j) / 2 = a / 2 + i / 2 + j / 2 := by omega
      have d3 : (i + j) / 2 = i / 2 + j / 2 := by omega
      have m1 : (a + i) % 2 = 1 := by omega
      have m2 : (a + i + j) % 2 = 1 := by omega
      have m3 : (i + j) % 2 = 1 := by omega
      rw [d1, d2, d3, m1, m2, m3, hi, hj]
      simp only [chooseMod2, Bool.xor_false, Bool.and_true]
      exact chooseMod2_add_assoc_mul s (a / 2) (i / 2) (j / 2) (by omega)
    · have m2 : (a + i + j) % 2 = 0 := by omega
      have m3 : (i + j) % 2 = 0 := by omega
      rw [m2, m3, hi, hj]
      simp [chooseMod2]
    · have d1 : (a + i) / 2 = a / 2 + i / 2 := by omega
      have d2 : (a + i + j) / 2 = a / 2 + i / 2 + j / 2 := by omega
      have d3 : (i + j) / 2 = i / 2 + j / 2 := by omega
      have m1 : (a + i) % 2 = 1 := by omega
      have m2 : (a + i + j) % 2 = 1 := by omega
      have m3 : (i + j) % 2 = 0 := by omega
      rw [d1, d2, d3, m1, m2, m3, hi, hj]
      simp only [chooseMod2, Bool.and_true]
      exact chooseMod2_add_assoc_mul s (a / 2) (i / 2) (j / 2) (by omega)
    · have m2 : (a + i + j) % 2 = 0 := by omega
      have m3 : (i + j) % 2 = 1 := by omega
      rw [m2, m3, hi, hj]
      simp [chooseMod2]
    · have m1 : (a + i) % 2 = 0 := by omega
      have m2 : (a + i + j) % 2 = 0 := by omega
      have m3 : (i + j) % 2 = 1 := by omega
      rw [m1, m2, m3, hi, hj]
      simp [chooseMod2]
    · have m1 : (a + i) % 2 = 0 := by omega
      have m3 : (i + j) % 2 = 0 := by omega
      rw [m1, m3, hi, hj]
      simp [chooseMod2]

-- ============================================================================
-- Section 2: General Algebra Helpers on F2AlgData & sumFinAlg
-- ============================================================================

private theorem alg_zero_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) (a : A.R) :
    A.add A.zero a = a := by
  rw [hA.add_comm, hA.add_zero]

private theorem alg_zero_mul {A : F2AlgData} (hA : IsF2ComoduleAlg A) (a : A.R) :
    A.mul A.zero a = A.zero := by
  rw [hA.mul_comm, hA.mul_zero]

private theorem alg_one_mul {A : F2AlgData} (hA : IsF2ComoduleAlg A) (a : A.R) :
    A.mul A.one a = a := by
  rw [hA.mul_comm, hA.mul_one]

private theorem alg_add_mul {A : F2AlgData} (hA : IsF2ComoduleAlg A) (a b c : A.R) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [hA.mul_comm, hA.mul_add, hA.mul_comm c a, hA.mul_comm c b]

private theorem alg_d_zero_val {A : F2AlgData} (hA : IsF2ComoduleAlg A) (j : Nat) :
    A.d j A.zero = A.zero := by
  have h := hA.d_add j A.zero A.zero
  rw [hA.add_zero, hA.add_self] at h
  exact h

private theorem alg_add_cancel_left {A : F2AlgData} (hA : IsF2ComoduleAlg A) (a b : A.R) :
    A.add a (A.add a b) = b := by
  rw [← hA.add_assoc, hA.add_self, alg_zero_add hA]

private theorem alg_eq_of_add_eq_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) {a b : A.R}
    (h : A.add a b = A.zero) : a = b := by
  have h1 := congrArg (A.add a) h
  rw [alg_add_cancel_left hA, hA.add_zero] at h1
  exact h1.symm

private theorem sumFinAlg_congr {A : F2AlgData} : ∀ {n : Nat} {f g : Fin n → A.R},
    (∀ i, f i = g i) → sumFinAlg A n f = sumFinAlg A n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFinAlg]
    rw [sumFinAlg_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFinAlg_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) : ∀ (n : Nat),
    sumFinAlg A n (fun _ => A.zero) = A.zero
  | 0 => rfl
  | n + 1 => by
    simp only [sumFinAlg]
    rw [sumFinAlg_zero hA n, hA.add_zero]

private theorem sumFinAlg_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (f g : Fin n → A.R),
    sumFinAlg A n (fun i => A.add (f i) (g i)) = A.add (sumFinAlg A n f) (sumFinAlg A n g)
  | 0, _, _ => (hA.add_zero A.zero).symm
  | n + 1, f, g => by
    simp only [sumFinAlg]
    rw [sumFinAlg_add hA n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [hA.add_assoc, ← hA.add_assoc (sumFinAlg A n (fun i => g i.castSucc)),
        hA.add_comm (sumFinAlg A n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        hA.add_assoc, ← hA.add_assoc]

private theorem sumFinAlg_mul_left {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (c : A.R) (f : Fin n → A.R),
    sumFinAlg A n (fun i => A.mul c (f i)) = A.mul c (sumFinAlg A n f)
  | 0, c, _ => (hA.mul_zero c).symm
  | n + 1, c, f => by
    simp only [sumFinAlg]
    rw [sumFinAlg_mul_left hA n c (fun i => f i.castSucc), hA.mul_add]

private theorem sumFinAlg_mul_right {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (f : Fin n → A.R) (c : A.R),
    sumFinAlg A n (fun i => A.mul (f i) c) = A.mul (sumFinAlg A n f) c
  | 0, _, c => (alg_zero_mul hA c).symm
  | n + 1, f, c => by
    simp only [sumFinAlg]
    rw [sumFinAlg_mul_right hA n (fun i => f i.castSucc) c, alg_add_mul hA]

private theorem sumFinAlg_d {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n j : Nat) (f : Fin n → A.R),
    A.d j (sumFinAlg A n f) = sumFinAlg A n (fun i => A.d j (f i))
  | 0, j, _ => alg_d_zero_val hA j
  | n + 1, j, f => by
    simp only [sumFinAlg]
    rw [hA.d_add, sumFinAlg_d hA n j (fun i => f i.castSucc)]

private theorem sumFinAlg_ite_eq {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → A.R),
    sumFinAlg A n (fun i => if i = k then f i else A.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
    simp only [sumFinAlg]
    by_cases hk : k.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq; rw [← heq] at hk; exact Nat.lt_irrefl n hk
      let k' : Fin n := ⟨k.val, hk⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hsub :
          sumFinAlg A n (fun i => if i.castSucc = k then f i.castSucc else A.zero) =
          sumFinAlg A n (fun i => if i = k' then f i.castSucc else A.zero) := by
        apply sumFinAlg_congr; intro i
        by_cases hi : i = k'
        · subst hi; simp [hcast]
        · have hi2 : i.castSucc ≠ k := by
            intro heq; apply hi; apply Fin.ext; exact (congrArg Fin.val heq : i.val = k.val)
          simp [hi, hi2]
      rw [hsub, sumFinAlg_ite_eq hA k' (fun i => f i.castSucc), if_neg hne, hA.add_zero, hcast]
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp; have := k.isLt; omega
      subst hkeq
      have hsub :
          sumFinAlg A n (fun i => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then f i.castSucc else A.zero) =
          sumFinAlg A n (fun _ => A.zero) := by
        apply sumFinAlg_congr; intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq; have hv : i.val = n := congrArg Fin.val heq; have := i.isLt; omega
        simp [hne]
      rw [hsub, sumFinAlg_zero hA, if_pos rfl, alg_zero_add hA]

private theorem sumFinAlg_single {A : F2AlgData} (hA : IsF2ComoduleAlg A)
    {n : Nat} (k : Fin n) (f : Fin n → A.R) (h0 : ∀ i, i ≠ k → f i = A.zero) :
    sumFinAlg A n f = f k := by
  have hEq : sumFinAlg A n f = sumFinAlg A n (fun i => if i = k then f i else A.zero) := by
    apply sumFinAlg_congr; intro i
    by_cases hi : i = k
    · simp [hi]
    · simp [hi, h0 i hi]
  rw [hEq, sumFinAlg_ite_eq hA k f]

private theorem sumFinAlg_swap {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (m n : Nat) (F : Fin m → Fin n → A.R),
    sumFinAlg A m (fun i => sumFinAlg A n (fun j => F i j)) =
    sumFinAlg A n (fun j => sumFinAlg A m (fun i => F i j))
  | 0, n, _ => by
    simp only [sumFinAlg]
    exact (sumFinAlg_zero hA n).symm
  | m + 1, n, F => by
    simp only [sumFinAlg]
    rw [sumFinAlg_swap hA m n (fun i j => F i.castSucc j),
        ← sumFinAlg_add hA n (fun j => sumFinAlg A m (fun i => F i.castSucc j))
                             (fun j => F ⟨m, Nat.lt_succ_self m⟩ j)]

private theorem sumFinAlg_rev {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (f : Fin n → A.R),
    sumFinAlg A n (fun i => f ⟨n - 1 - i.val, by omega⟩) = sumFinAlg A n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFinAlg]
    have h0 : (⟨n + 1 - 1 - n, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [h0]
    have hsub :
        sumFinAlg A n (fun i => f ⟨n + 1 - 1 - i.castSucc.val, by omega⟩) =
        sumFinAlg A n (fun i => f ⟨n - 1 - i.val + 1, by omega⟩) := by
      apply sumFinAlg_congr; intro i
      congr 1; apply Fin.ext; dsimp; omega
    rw [hsub, sumFinAlg_rev hA n (fun i => f ⟨i.val + 1, by omega⟩)]
    -- Now prove: sum_{i < n} f(i+1) + f(0) = sum_{i < n} f(i) + f(n)
    clear h0 hsub
    induction n with
    | zero =>
      simp only [sumFinAlg, alg_zero_add hA]
    | succ k ih =>
      rw [sumFinAlg, sumFinAlg]
      have hstep := ih (fun i => f i.castSucc)
      have hcast :
          sumFinAlg A k (fun i => f ⟨i.castSucc.val + 1, by omega⟩) =
          sumFinAlg A k (fun i => f (⟨i.val + 1, by omega⟩ : Fin (k + 1)).castSucc) := by
        apply sumFinAlg_congr; intro i; rfl
      have h0eq : (⟨0, by omega⟩ : Fin (k + 2)) = (⟨0, by omega⟩ : Fin (k + 1)).castSucc := rfl
      rw [hA.add_assoc, hA.add_comm (f ⟨k + 1, by omega⟩) (f ⟨0, by omega⟩), ← hA.add_assoc,
          hcast, h0eq, hstep]

private theorem sumFinAlg_eq_cast {A : F2AlgData} {n m : Nat} (h : n = m)
    (f : Fin n → A.R) (g : Fin m → A.R) (hfg : ∀ i j, i.val = j.val → f i = g j) :
    sumFinAlg A n f = sumFinAlg A m g := by
  subst h; apply sumFinAlg_congr; intro i; exact hfg i i rfl

private theorem sumFinAlg_tri_swap {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (m : Nat) (F : Nat → Nat → Nat → A.R),
    sumFinAlg A (m + 1) (fun s =>
      sumFinAlg A (m - s.val + 1) (fun t => F s.val t.val (m - s.val - t.val))) =
    sumFinAlg A (m + 1) (fun u =>
      sumFinAlg A (u.val + 1) (fun s => F s.val (u.val - s.val) (m - u.val)))
  | 0, F => by simp [sumFinAlg, alg_zero_add hA]
  | m + 1, F => by
    -- Peel off s = m + 1 on LHS, and u = m + 1 on RHS? Better: peel off u = m+1 on RHS vs t = m+1-s on LHS!
    have hL :
        sumFinAlg A (m + 2) (fun s =>
          sumFinAlg A (m + 1 - s.val + 1) (fun t => F s.val t.val (m + 1 - s.val - t.val))) =
        A.add
          (sumFinAlg A (m + 1) (fun s =>
            sumFinAlg A (m - s.val + 1) (fun t => F s.val t.val (m + 1 - s.val - t.val))))
          (sumFinAlg A (m + 2) (fun s => F s.val (m + 1 - s.val) 0)) := by
      rw [sumFinAlg]
      have hsplit :
          sumFinAlg A (m + 1) (fun s =>
            sumFinAlg A (m + 1 - s.castSucc.val + 1) (fun t => F s.castSucc.val t.val (m + 1 - s.castSucc.val - t.val))) =
          sumFinAlg A (m + 1) (fun s =>
            A.add
              (sumFinAlg A (m - s.val + 1) (fun t => F s.val t.val (m + 1 - s.val - t.val)))
              (F s.val (m + 1 - s.val) 0)) := by
        apply sumFinAlg_congr; intro s
        have hlen : m + 1 - s.val + 1 = (m - s.val + 1) + 1 := by omega
        have hsub :
            sumFinAlg A (m + 1 - s.castSucc.val + 1) (fun t => F s.castSucc.val t.val (m + 1 - s.castSucc.val - t.val)) =
            sumFinAlg A ((m - s.val + 1) + 1) (fun t => F s.val t.val (m + 1 - s.val - t.val)) :=
          sumFinAlg_eq_cast hlen _ _ (fun i j hij => by dsimp; rw [hij])
        rw [hsub, sumFinAlg]
        congr 1
        have hz : m + 1 - s.val - (m - s.val + 1) = 0 := by omega
        have heq : m - s.val + 1 = m + 1 - s.val := by omega
        rw [hz, heq]
      rw [hsplit, sumFinAlg_add hA]
      have hlast :
          sumFinAlg A (m + 1 - (m + 1) + 1) (fun t => F (m + 1) t.val (m + 1 - (m + 1) - t.val)) =
          F (m + 1) 0 0 := by
        have hsub :
            sumFinAlg A (m + 1 - (m + 1) + 1) (fun t => F (m + 1) t.val (m + 1 - (m + 1) - t.val)) =
            sumFinAlg A 1 (fun _ => F (m + 1) 0 0) :=
          sumFinAlg_eq_cast (by omega) _ _ (fun i j hij => by
            have hi0 : i.val = 0 := by omega
            have h00 : m + 1 - (m + 1) - 0 = 0 := by omega
            rw [hi0, h00])
        rw [hsub, sumFinAlg, sumFinAlg, alg_zero_add hA]
      rw [hlast, hA.add_assoc]
      congr 1
      rw [sumFinAlg]
      congr 1
      dsimp only
      have hz2 : m + 1 - (m + 1) = 0 := Nat.sub_self _
      rw [hz2]
    rw [hL]
    have hR :
        sumFinAlg A (m + 2) (fun u =>
          sumFinAlg A (u.val + 1) (fun s => F s.val (u.val - s.val) (m + 1 - u.val))) =
        A.add
          (sumFinAlg A (m + 1) (fun u =>
            sumFinAlg A (u.val + 1) (fun s => F s.val (u.val - s.val) (m + 1 - u.val))))
          (sumFinAlg A (m + 2) (fun s => F s.val (m + 1 - s.val) 0)) := by
      rw [sumFinAlg]
      congr 1
      apply sumFinAlg_congr; intro s
      have hz : m + 1 - (m + 1) = 0 := Nat.sub_self _
      rw [hz]
    rw [hR]
    congr 1
    have ih := sumFinAlg_tri_swap hA m (fun a b c => F a b (c + 1))
    have h1 :
        sumFinAlg A (m + 1) (fun s =>
          sumFinAlg A (m - s.val + 1) (fun t => F s.val t.val (m + 1 - s.val - t.val))) =
        sumFinAlg A (m + 1) (fun s =>
          sumFinAlg A (m - s.val + 1) (fun t => F s.val t.val (m - s.val - t.val + 1))) := by
      apply sumFinAlg_congr; intro s
      apply sumFinAlg_congr; intro t
      have : m + 1 - s.val - t.val = m - s.val - t.val + 1 := by omega
      rw [this]
    have h2 :
        sumFinAlg A (m + 1) (fun u =>
          sumFinAlg A (u.val + 1) (fun s => F s.val (u.val - s.val) (m + 1 - u.val))) =
        sumFinAlg A (m + 1) (fun u =>
          sumFinAlg A (u.val + 1) (fun s => F s.val (u.val - s.val) (m - u.val + 1))) := by
      apply sumFinAlg_congr; intro u
      apply sumFinAlg_congr; intro s
      have : m + 1 - u.val = m - u.val + 1 := by omega
      rw [this]
    rw [h1, h2]
    exact ih

-- ============================================================================
-- Section 3: Polynomial Adjunction adjoinVarData & Chern-Class Algebra H*(BU(n))
-- ============================================================================

private def lcoeff (A : F2AlgData) (l : List A.R) (m : Nat) : A.R :=
  l.getD m A.zero

private theorem lcoeff_nil (A : F2AlgData) (m : Nat) : lcoeff A [] m = A.zero := rfl

private theorem lcoeff_cons_zero (A : F2AlgData) (a : A.R) (l : List A.R) :
    lcoeff A (a :: l) 0 = a := rfl

private theorem lcoeff_cons_succ (A : F2AlgData) (a : A.R) (l : List A.R) (m : Nat) :
    lcoeff A (a :: l) (m + 1) = lcoeff A l m := rfl

private theorem trimZero_nil_iff {α : Type} [DecidableEq α] (z : α) :
    ∀ l : List α, trimZero z l = [] ↔ ∀ m, l.getD m z = z
  | [] => by simp [trimZero]
  | a :: as => by
    simp only [trimZero]
    cases h : trimZero z as with
    | nil =>
      have ih := (trimZero_nil_iff z as).mp h
      by_cases ha : a = z
      · subst ha
        simp only [↓reduceIte, true_iff]
        intro m; cases m with
        | zero => rfl
        | succ m => exact ih m
      · simp only [if_neg ha, List.cons_ne_nil, false_iff]
        intro hall; exact ha (hall 0)
    | cons b bs =>
      simp only [List.cons_ne_nil, false_iff]
      intro hall
      have has : trimZero z as = [] := (trimZero_nil_iff z as).mpr (fun m => hall (m + 1))
      rw [h] at has
      cases has

private theorem lcoeff_trimZero (A : F2AlgData) [DecidableEq A.R] :
    ∀ (l : List A.R) (m : Nat), lcoeff A (trimZero A.zero l) m = lcoeff A l m
  | [], _ => rfl
  | a :: as, m => by
    simp only [trimZero]
    cases h : trimZero A.zero as with
    | nil =>
      have has := (trimZero_nil_iff A.zero as).mp h
      by_cases ha : a = A.zero
      · simp only [if_pos ha, lcoeff_nil]
        cases m with
        | zero => exact ha.symm
        | succ m => exact (has m).symm
      · simp only [if_neg ha]
        cases m with
        | zero => rfl
        | succ m => exact (has m).symm
    | cons b bs =>
      cases m with
      | zero => rfl
      | succ m =>
        have ih := lcoeff_trimZero A as m
        rw [h] at ih
        exact ih

private theorem trimZero_eq_of_lcoeff (A : F2AlgData) [DecidableEq A.R] :
    ∀ (l1 l2 : List A.R),
    trimZero A.zero l1 = l1 → trimZero A.zero l2 = l2 →
    (∀ m, lcoeff A l1 m = lcoeff A l2 m) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, h2, hc => by
    have hnil : trimZero A.zero (b :: bs) = [] :=
      (trimZero_nil_iff A.zero (b :: bs)).mpr (fun m => (hc m).symm)
    rw [h2] at hnil; cases hnil
  | a :: as, [], h1, _, hc => by
    have hnil : trimZero A.zero (a :: as) = [] :=
      (trimZero_nil_iff A.zero (a :: as)).mpr (fun m => hc m)
    rw [h1] at hnil; cases hnil
  | a :: as, b :: bs, h1, h2, hc => by
    have hab : a = b := hc 0
    have h1' : trimZero A.zero as = as := by
      simp only [trimZero] at h1
      cases ht : trimZero A.zero as with
      | nil =>
        rw [ht] at h1
        by_cases ha : a = A.zero
        · rw [if_pos ha] at h1; cases h1
        · rw [if_neg ha] at h1
          have : as = [] := (List.cons.inj h1).2.symm
          rw [this]
      | cons c cs =>
        rw [ht] at h1
        exact (List.cons.inj h1).2
    have h2' : trimZero A.zero bs = bs := by
      simp only [trimZero] at h2
      cases ht : trimZero A.zero bs with
      | nil =>
        rw [ht] at h2
        by_cases hb : b = A.zero
        · rw [if_pos hb] at h2; cases h2
        · rw [if_neg hb] at h2
          have : bs = [] := (List.cons.inj h2).2.symm
          rw [this]
      | cons c cs =>
        rw [ht] at h2
        exact (List.cons.inj h2).2
    have htail := trimZero_eq_of_lcoeff A as bs h1' h2' (fun m => hc (m + 1))
    rw [hab, htail]

private theorem normPoly_ext (A : F2AlgData) [DecidableEq A.R]
    {p q : NormPoly A.R A.zero} (h : ∀ m, lcoeff A p.val m = lcoeff A q.val m) : p = q :=
  Subtype.ext (trimZero_eq_of_lcoeff A p.val q.val p.property q.property h)

private theorem mkNormPoly_eq_iff (A : F2AlgData) [DecidableEq A.R] (l1 l2 : List A.R) :
    mkNormPoly A l1 = mkNormPoly A l2 ↔ ∀ m, lcoeff A l1 m = lcoeff A l2 m := by
  constructor
  · intro h m
    have hv := congrArg Subtype.val h
    have h1 := lcoeff_trimZero A l1 m
    have h2 := lcoeff_trimZero A l2 m
    rw [← h1, ← h2]
    exact congrArg (fun l => lcoeff A l m) hv
  · intro h
    apply normPoly_ext A
    intro m
    simp only [mkNormPoly, lcoeff_trimZero]
    exact h m

private theorem lcoeff_listAdd {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (p q : List A.R) (m : Nat),
    lcoeff A (listAdd A p q) m = A.add (lcoeff A p m) (lcoeff A q m)
  | [], q, m => by simp only [listAdd, lcoeff_nil, alg_zero_add hA]
  | a :: p, [], m => by simp only [listAdd, lcoeff_nil, hA.add_zero]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, m + 1 => lcoeff_listAdd hA p q m

private theorem lcoeff_listScale {A : F2AlgData} (hA : IsF2ComoduleAlg A) (c : A.R) :
    ∀ (p : List A.R) (m : Nat),
    lcoeff A (listScale A c p) m = A.mul c (lcoeff A p m)
  | [], _ => by simp only [listScale, lcoeff_nil, hA.mul_zero]
  | _ :: _, 0 => rfl
  | _ :: p, m + 1 => lcoeff_listScale hA c p m

private theorem sumFinAlg_peel_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (f : Fin (n + 1) → A.R),
    sumFinAlg A (n + 1) f = A.add (f ⟨0, Nat.zero_lt_succ n⟩)
      (sumFinAlg A n (fun i => f ⟨i.val + 1, by omega⟩))
  | 0, f => by simp [sumFinAlg, alg_zero_add hA, hA.add_zero]
  | n + 1, f => by
    rw [sumFinAlg, sumFinAlg_peel_zero hA n (fun i => f i.castSucc), hA.add_assoc, sumFinAlg]
    rfl

private theorem lcoeff_listMul {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (p q : List A.R) (m : Nat),
    lcoeff A (listMul A p q) m =
    sumFinAlg A (m + 1) (fun s => A.mul (lcoeff A p s.val) (lcoeff A q (m - s.val)))
  | [], q, m => by
    simp only [listMul, lcoeff_nil]
    symm
    have h0 : ∀ s : Fin (m + 1), A.mul A.zero (lcoeff A q (m - s.val)) = A.zero := by
      intro s; exact alg_zero_mul hA _
    rw [sumFinAlg_congr h0, sumFinAlg_zero hA]
  | a :: p, q, 0 => by
    simp only [listMul, lcoeff_listAdd hA, lcoeff_listScale hA, lcoeff_cons_zero,
               sumFinAlg, alg_zero_add hA, hA.add_zero]
  | a :: p, q, m + 1 => by
    simp only [listMul, lcoeff_listAdd hA, lcoeff_listScale hA, lcoeff_cons_succ]
    rw [lcoeff_listMul hA p q m, sumFinAlg_peel_zero hA (m + 1)]
    congr 1
    apply sumFinAlg_congr; intro s
    have : m + 1 - (s.val + 1) = m - s.val := by omega
    dsimp only; rw [this]; rfl

private theorem lcoeff_listCoact_sumDelta {A : F2AlgData} (hA : IsF2ComoduleAlg A)
    (δ : Nat → A.R) (j : Nat) (p : List A.R) (m : Nat) :
    ∀ k : Nat,
    lcoeff A (listCoact.sumDelta A δ j p k) m =
    sumFinAlg A k (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) p) m))
  | 0 => by simp [listCoact.sumDelta, lcoeff_nil, sumFinAlg]
  | k + 1 => by
    simp only [listCoact.sumDelta, lcoeff_listAdd hA, lcoeff_listScale hA, sumFinAlg]
    rw [lcoeff_listCoact_sumDelta hA δ j p m k]
    rfl

private theorem lcoeff_listCoact_cons {A : F2AlgData} (hA : IsF2ComoduleAlg A)
    (δ : Nat → A.R) (j : Nat) (a : A.R) (p : List A.R) (m : Nat) :
    lcoeff A (listCoact A δ j (a :: p)) m =
    A.add (if m = 0 then A.d j a else A.zero)
      (A.add (match m with | 0 => A.zero | k + 1 => lcoeff A (listCoact A δ j p) k)
        (sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) p) m)))) := by
  simp only [listCoact, lcoeff_listAdd hA, lcoeff_listCoact_sumDelta hA]
  cases m with
  | zero => rfl
  | succ k => rfl

private theorem listCoact_allZero {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) :
    ∀ (p : List A.R), (∀ m, lcoeff A p m = A.zero) →
    ∀ j m, lcoeff A (listCoact A δ j p) m = A.zero
  | [], _, _, _ => by simp [listCoact, lcoeff_nil]
  | a :: ps, h0, j, m => by
    have ha : a = A.zero := h0 0
    have hps : ∀ k, lcoeff A ps k = A.zero := fun k => h0 (k + 1)
    rw [lcoeff_listCoact_cons hA, ha, alg_d_zero_val hA]
    have h3 : sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) ps) m)) = A.zero := by
      have hz : ∀ i : Fin j, A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) ps) m) = A.zero := by
        intro i; rw [listCoact_allZero hA δ ps hps (j - (i.val + 1)) m, hA.mul_zero]
      rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
    rw [h3, hA.add_zero]
    cases m with
    | zero => simp [hA.add_zero]
    | succ k => simp [listCoact_allZero hA δ ps hps j k, hA.add_zero]

private theorem listCoact_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) :
    ∀ (p q : List A.R) (j m : Nat),
    lcoeff A (listCoact A δ j (listAdd A p q)) m =
    A.add (lcoeff A (listCoact A δ j p) m) (lcoeff A (listCoact A δ j q) m)
  | [], q, j, m => by simp only [listAdd, listCoact, lcoeff_nil, alg_zero_add hA]
  | a :: ps, [], j, m => by simp only [listAdd, listCoact, lcoeff_nil, hA.add_zero]
  | a :: ps, b :: qs, j, m => by
    simp only [listAdd]
    rw [lcoeff_listCoact_cons hA, lcoeff_listCoact_cons hA, lcoeff_listCoact_cons hA]
    have h3 :
        sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) (listAdd A ps qs)) m)) =
        A.add
          (sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) ps) m)))
          (sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) qs) m))) := by
      rw [← sumFinAlg_add hA]
      apply sumFinAlg_congr; intro i
      rw [listCoact_add hA δ ps qs (j - (i.val + 1)) m, hA.mul_add]
    have swap4 : ∀ u1 v1 u2 v2 : A.R,
        A.add (A.add u1 v1) (A.add u2 v2) = A.add (A.add u1 u2) (A.add v1 v2) := by
      intro u1 v1 u2 v2
      rw [hA.add_assoc, ← hA.add_assoc v1 u2 v2, hA.add_comm v1 u2, hA.add_assoc u2 v1 v2, ← hA.add_assoc]
    rw [h3]
    cases m with
    | zero =>
      dsimp only
      rw [if_pos rfl, if_pos rfl, if_pos rfl, alg_zero_add hA, alg_zero_add hA, alg_zero_add hA, hA.d_add]
      exact swap4 _ _ _ _
    | succ k =>
      dsimp only
      rw [if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k),
          alg_zero_add hA, alg_zero_add hA, alg_zero_add hA, listCoact_add hA δ ps qs j k]
      exact swap4 _ _ _ _

private theorem listCoact_congr {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R)
    {p q : List A.R} (h : ∀ m, lcoeff A p m = lcoeff A q m) (j m : Nat) :
    lcoeff A (listCoact A δ j p) m = lcoeff A (listCoact A δ j q) m := by
  have hzero : ∀ k, lcoeff A (listAdd A p q) k = A.zero := by
    intro k; rw [lcoeff_listAdd hA, h k, hA.add_self]
  have hcz := listCoact_allZero hA δ (listAdd A p q) hzero j m
  rw [listCoact_add hA δ p q j m] at hcz
  exact alg_eq_of_add_eq_zero hA hcz

private theorem listCoact_zero_j {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) :
    ∀ (p : List A.R) (m : Nat), lcoeff A (listCoact A δ 0 p) m = lcoeff A p m
  | [], _ => by simp [listCoact]
  | a :: ps, m => by
    rw [lcoeff_listCoact_cons hA]
    simp only [sumFinAlg, hA.add_zero, hA.d_zero]
    cases m with
    | zero => simp [hA.add_zero, lcoeff_cons_zero]
    | succ k => simp [alg_zero_add hA, lcoeff_cons_succ, listCoact_zero_j hA δ ps k]

private theorem listCoact_scale {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) :
    ∀ (c : A.R) (p : List A.R) (j m : Nat),
    lcoeff A (listCoact A δ j (listScale A c p)) m =
    sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val c) (lcoeff A (listCoact A δ (j - s.val) p) m))
  | c, [], j, m => by
    simp only [listScale, listCoact, lcoeff_nil]
    symm
    have h0 : ∀ s : Fin (j + 1), A.mul (A.d s.val c) A.zero = A.zero := fun s => hA.mul_zero _
    rw [sumFinAlg_congr h0, sumFinAlg_zero hA]
  | c, a :: ps, j, m => by
    simp only [listScale]
    rw [lcoeff_listCoact_cons hA]
    -- Expand RHS using lcoeff_listCoact_cons on ps
    have hR :
        sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val c) (lcoeff A (listCoact A δ (j - s.val) (a :: ps)) m)) =
        A.add
          (sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val c) (if m = 0 then A.d (j - s.val) a else A.zero)))
          (A.add
            (sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val c)
              (match m with | 0 => A.zero | k + 1 => lcoeff A (listCoact A δ (j - s.val) ps) k)))
            (sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val c)
              (sumFinAlg A (j - s.val) (fun i =>
                A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - s.val - (i.val + 1)) ps) m)))))) := by
      rw [← sumFinAlg_add hA, ← sumFinAlg_add hA]
      apply sumFinAlg_congr; intro s
      rw [lcoeff_listCoact_cons hA, hA.mul_add, hA.mul_add]
      cases m <;> rfl
    rw [hR]
    congr 1
    · cases m with
      | zero =>
        exact hA.d_mul j c a
      | succ k =>
        simp only [Nat.succ_ne_zero, if_false]
        symm
        rw [sumFinAlg_congr (fun s => hA.mul_zero (A.d s.val c)), sumFinAlg_zero hA]
    · congr 1
      · cases m with
        | zero =>
          symm
          rw [sumFinAlg_congr (fun s => hA.mul_zero (A.d s.val c)), sumFinAlg_zero hA]
        | succ k =>
          exact listCoact_scale hA δ c ps j k
      · -- Double sum swap on s and i
        have hLHS :
            sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) (listScale A c ps)) m)) =
            sumFinAlg A j (fun i =>
              sumFinAlg A (j - (i.val + 1) + 1) (fun s =>
                A.mul (δ (i.val + 1)) (A.mul (A.d s.val c) (lcoeff A (listCoact A δ (j - (i.val + 1) - s.val) ps) m)))) := by
          apply sumFinAlg_congr; intro i
          rw [listCoact_scale hA δ c ps (j - (i.val + 1)) m, ← sumFinAlg_mul_left hA]
        rw [hLHS]
        cases j with
        | zero => simp [sumFinAlg, hA.mul_zero, alg_zero_add hA]
        | succ j' =>
          have htri := sumFinAlg_tri_swap hA j'
            (fun s i t => A.mul (A.d s c) (A.mul (δ (i + 1)) (lcoeff A (listCoact A δ t ps) m)))
          -- Rewrite RHS of goal to match LHS of htri
          have hR2 :
              sumFinAlg A (j' + 2) (fun s =>
                A.mul (A.d s.val c)
                  (sumFinAlg A (j' + 1 - s.val) (fun i =>
                    A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j' + 1 - s.val - (i.val + 1)) ps) m)))) =
              sumFinAlg A (j' + 1) (fun s =>
                sumFinAlg A (j' - s.val + 1) (fun i =>
                  A.mul (A.d s.val c) (A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j' - s.val - i.val) ps) m)))) := by
            rw [sumFinAlg]
            have hz : j' + 1 - (j' + 1) = 0 := Nat.sub_self _
            have hlast : A.mul (A.d (j' + 1) c) (sumFinAlg A (j' + 1 - (j' + 1)) (fun i =>
                A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j' + 1 - (j' + 1) - (i.val + 1)) ps) m))) = A.zero := by
              rw [hz]; exact hA.mul_zero _
            rw [hlast, hA.add_zero]
            apply sumFinAlg_congr; intro s
            rw [← sumFinAlg_mul_left hA]
            have hcast : s.castSucc.val = s.val := rfl
            exact sumFinAlg_eq_cast (by omega) _ _ (fun i k hik => by
              have : j' + 1 - s.val - (k.val + 1) = j' - s.val - k.val := by omega
              dsimp; rw [hik, this])
          rw [hR2, htri]
          -- Now swap inner sum and reindex u -> i via rev
          have hL2 :
              sumFinAlg A (j' + 1) (fun i =>
                sumFinAlg A (j' + 1 - (i.val + 1) + 1) (fun s =>
                  A.mul (δ (i.val + 1)) (A.mul (A.d s.val c) (lcoeff A (listCoact A δ (j' + 1 - (i.val + 1) - s.val) ps) m)))) =
              sumFinAlg A (j' + 1) (fun i =>
                sumFinAlg A (j' - i.val + 1) (fun s =>
                  A.mul (A.d s.val c) (A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j' - i.val - s.val) ps) m)))) := by
            apply sumFinAlg_congr; intro i
            have hlen : j' + 1 - (i.val + 1) = j' - i.val := by omega
            rw [hlen]
            apply sumFinAlg_congr; intro s
            rw [← hA.mul_assoc, hA.mul_comm (δ (i.val + 1)) (A.d s.val c), hA.mul_assoc]
          rw [hL2]
          have htri2 := sumFinAlg_tri_swap hA j'
            (fun i s t => A.mul (A.d s c) (A.mul (δ (i + 1)) (lcoeff A (listCoact A δ t ps) m)))
          rw [htri2]
          apply sumFinAlg_congr; intro u
          rw [← sumFinAlg_rev hA (u.val + 1)]
          apply sumFinAlg_congr; intro s
          dsimp only
          have h1 : u.val - (u.val + 1 - 1 - s.val) = s.val := by omega
          have h2 : u.val + 1 - 1 - s.val = u.val - s.val := by omega
          rw [h1, h2]

private theorem listCoact_mul {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) :
    ∀ (p q : List A.R) (j m : Nat),
    lcoeff A (listCoact A δ j (listMul A p q)) m =
    sumFinAlg A (j + 1) (fun s =>
      lcoeff A (listMul A (listCoact A δ s.val p) (listCoact A δ (j - s.val) q)) m)
  | [], q, j, m => by
    simp only [listMul, listCoact, lcoeff_nil]
    symm
    exact sumFinAlg_zero hA (j + 1)
  | a :: ps, q, j, m => by
    simp only [listMul]
    rw [listCoact_add hA δ, listCoact_scale hA δ a q j m]
    -- Compute lcoeff (listCoact j (A.zero :: listMul ps q)) m
    have hshift :
        lcoeff A (listCoact A δ j (A.zero :: listMul A ps q)) m =
        A.add (match m with | 0 => A.zero | k + 1 => lcoeff A (listCoact A δ j (listMul A ps q)) k)
          (sumFinAlg A j (fun i =>
            A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) (listMul A ps q)) m))) := by
      rw [lcoeff_listCoact_cons hA, alg_d_zero_val hA]
      have : (if m = 0 then A.zero else A.zero) = A.zero := by split <;> rfl
      rw [this, alg_zero_add hA]
    rw [hshift]
    -- On RHS, expand listCoact s (a :: ps) as [A.d s a] + (0 :: listCoact s ps) + sumDelta s
    have hR :
        sumFinAlg A (j + 1) (fun s =>
          lcoeff A (listMul A (listCoact A δ s.val (a :: ps)) (listCoact A δ (j - s.val) q)) m) =
        A.add
          (sumFinAlg A (j + 1) (fun s =>
            A.mul (A.d s.val a) (lcoeff A (listCoact A δ (j - s.val) q) m)))
          (A.add
            (match m with
             | 0 => A.zero
             | k + 1 =>
               sumFinAlg A (j + 1) (fun s =>
                 lcoeff A (listMul A (listCoact A δ s.val ps) (listCoact A δ (j - s.val) q)) k))
            (sumFinAlg A (j + 1) (fun s =>
              sumFinAlg A s.val (fun i =>
                A.mul (δ (i.val + 1))
                  (lcoeff A (listMul A (listCoact A δ (s.val - (i.val + 1)) ps) (listCoact A δ (j - s.val) q)) m))))) := by
      -- First prove pointwise for each s:
      have hpt : ∀ s : Fin (j + 1),
          lcoeff A (listMul A (listCoact A δ s.val (a :: ps)) (listCoact A δ (j - s.val) q)) m =
          A.add (A.mul (A.d s.val a) (lcoeff A (listCoact A δ (j - s.val) q) m))
            (A.add
              (match m with
               | 0 => A.zero
               | k + 1 => lcoeff A (listMul A (listCoact A δ s.val ps) (listCoact A δ (j - s.val) q)) k)
              (sumFinAlg A s.val (fun i =>
                A.mul (δ (i.val + 1))
                  (lcoeff A (listMul A (listCoact A δ (s.val - (i.val + 1)) ps) (listCoact A δ (j - s.val) q)) m)))) := by
        intro s
        rw [lcoeff_listMul hA]
        have h1 :
            sumFinAlg A (m + 1) (fun t =>
              A.mul (lcoeff A (listCoact A δ s.val (a :: ps)) t.val) (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))) =
            A.add
              (sumFinAlg A (m + 1) (fun t =>
                A.mul (if t.val = 0 then A.d s.val a else A.zero) (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))))
              (A.add
                (sumFinAlg A (m + 1) (fun t =>
                  A.mul (match t.val with | 0 => A.zero | k + 1 => lcoeff A (listCoact A δ s.val ps) k)
                    (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))))
                (sumFinAlg A (m + 1) (fun t =>
                  A.mul (sumFinAlg A s.val (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (s.val - (i.val + 1)) ps) t.val)))
                    (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))))) := by
          rw [← sumFinAlg_add hA, ← sumFinAlg_add hA]
          apply sumFinAlg_congr; intro t
          rw [lcoeff_listCoact_cons hA, alg_add_mul hA, alg_add_mul hA]
        rw [h1]
        congr 1
        · rw [sumFinAlg_single hA ⟨0, Nat.zero_lt_succ m⟩]
          · simp
          · intro t ht
            have hne : t.val ≠ 0 := fun hv => ht (Fin.ext hv)
            simp [hne, alg_zero_mul hA]
        · congr 1
          · cases m with
            | zero => simp [sumFinAlg, alg_zero_add hA, alg_zero_mul hA]
            | succ k =>
              dsimp only
              rw [sumFinAlg_peel_zero hA, alg_zero_mul hA, alg_zero_add hA, lcoeff_listMul hA]
              apply sumFinAlg_congr; intro t
              dsimp only
              have : k + 1 - (t.val + 1) = k - t.val := by omega
              rw [this]
          · have hsw :
                sumFinAlg A (m + 1) (fun t =>
                  A.mul (sumFinAlg A s.val (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (s.val - (i.val + 1)) ps) t.val)))
                    (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))) =
                sumFinAlg A (m + 1) (fun t =>
                  sumFinAlg A s.val (fun i =>
                    A.mul (δ (i.val + 1))
                      (A.mul (lcoeff A (listCoact A δ (s.val - (i.val + 1)) ps) t.val)
                             (lcoeff A (listCoact A δ (j - s.val) q) (m - t.val))))) := by
              apply sumFinAlg_congr; intro t
              rw [← sumFinAlg_mul_right hA]
              apply sumFinAlg_congr; intro i
              exact hA.mul_assoc _ _ _
            rw [hsw, sumFinAlg_swap hA]
            apply sumFinAlg_congr; intro i
            rw [sumFinAlg_mul_left hA, lcoeff_listMul hA]
      rw [sumFinAlg_congr hpt, sumFinAlg_add hA, sumFinAlg_add hA]
      congr 1; congr 1
      cases m with
      | zero => exact sumFinAlg_zero hA (j + 1)
      | succ k => rfl
    rw [hR]
    congr 1
    congr 1
    · cases m with
      | zero => rfl
      | succ k => exact listCoact_mul hA δ ps q j k
    · -- Match the two double sums over (i, s)
      have hL2 :
          sumFinAlg A j (fun i =>
            A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) (listMul A ps q)) m)) =
          sumFinAlg A j (fun i =>
            sumFinAlg A (j - (i.val + 1) + 1) (fun t =>
              A.mul (δ (i.val + 1))
                (lcoeff A (listMul A (listCoact A δ t.val ps) (listCoact A δ (j - (i.val + 1) - t.val) q)) m))) := by
        apply sumFinAlg_congr; intro i
        rw [listCoact_mul hA δ ps q (j - (i.val + 1)) m, ← sumFinAlg_mul_left hA]
      rw [hL2]
      cases j with
      | zero => simp [sumFinAlg, alg_zero_add hA]
      | succ j' =>
        have htri := sumFinAlg_tri_swap hA j'
          (fun i t u => A.mul (δ (i + 1)) (lcoeff A (listMul A (listCoact A δ t ps) (listCoact A δ u q)) m))
        have hL3 :
            sumFinAlg A (j' + 1) (fun i =>
              sumFinAlg A (j' + 1 - (i.val + 1) + 1) (fun t =>
                A.mul (δ (i.val + 1))
                  (lcoeff A (listMul A (listCoact A δ t.val ps) (listCoact A δ (j' + 1 - (i.val + 1) - t.val) q)) m))) =
            sumFinAlg A (j' + 1) (fun i =>
              sumFinAlg A (j' - i.val + 1) (fun t =>
                A.mul (δ (i.val + 1))
                  (lcoeff A (listMul A (listCoact A δ t.val ps) (listCoact A δ (j' - i.val - t.val) q)) m))) := by
          apply sumFinAlg_congr; intro i
          have hlen : j' + 1 - (i.val + 1) = j' - i.val := by omega
          rw [hlen]
        rw [hL3, htri]
        rw [sumFinAlg_peel_zero hA (j' + 1)]
        dsimp only
        rw [sumFinAlg, alg_zero_add hA]
        apply sumFinAlg_congr; intro u
        apply sumFinAlg_congr; intro i
        have h1 : u.val + 1 - (i.val + 1) = u.val - i.val := by omega
        have h2 : j' + 1 - (u.val + 1) = j' - u.val := by omega
        rw [h1, h2]

private theorem lcoeff_listCoact_nil (A : F2AlgData) (δ : Nat → A.R) (j m : Nat) :
    lcoeff A (listCoact A δ j []) m = A.zero := by
  simp [listCoact, lcoeff_nil]

private theorem lcoeff_listCoact_singleton {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R)
    (j : Nat) (a : A.R) (m : Nat) :
    lcoeff A (listCoact A δ j [a]) m = if m = 0 then A.d j a else A.zero := by
  rw [lcoeff_listCoact_cons hA]
  have h3 : sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) []) m)) = A.zero := by
    rw [sumFinAlg_congr (fun i => by rw [lcoeff_listCoact_nil, hA.mul_zero]), sumFinAlg_zero hA]
  rw [h3, hA.add_zero]
  cases m with
  | zero => simp [hA.add_zero]
  | succ k => simp [lcoeff_listCoact_nil, hA.add_zero]

private def listSum (A : F2AlgData) : (n : Nat) → (Fin n → List A.R) → List A.R
  | 0, _ => []
  | n' + 1, G => listAdd A (listSum A n' (fun s => G s.castSucc)) (G ⟨n', Nat.lt_succ_self n'⟩)

private theorem lcoeff_listSum {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (n : Nat) (G : Fin n → List A.R) (r : Nat),
    lcoeff A (listSum A n G) r = sumFinAlg A n (fun s => lcoeff A (G s) r)
  | 0, _, _ => rfl
  | n + 1, G, r => by
    simp only [listSum, lcoeff_listAdd hA, sumFinAlg, lcoeff_listSum hA n]

private theorem listCoact_listSum {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R) (j : Nat) :
    ∀ (n : Nat) (G : Fin n → List A.R) (r : Nat),
    lcoeff A (listCoact A δ j (listSum A n G)) r =
    sumFinAlg A n (fun s => lcoeff A (listCoact A δ j (G s)) r)
  | 0, _, _ => by simp [listSum, listCoact, lcoeff_nil, sumFinAlg]
  | n + 1, G, r => by
    simp only [listSum, listCoact_add hA δ, sumFinAlg, listCoact_listSum hA δ j n]

private theorem listCoact_coassoc {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R)
    (hδ : ∀ i ≥ 1, ∀ j, A.d j (δ i) = if chooseMod2 (i + j) i then δ (i + j) else A.zero) :
    ∀ (p : List A.R) (i j m : Nat),
    lcoeff A (listCoact A δ j (listCoact A δ i p)) m =
    if chooseMod2 (i + j) i then lcoeff A (listCoact A δ (i + j) p) m else A.zero
  | [], _, _, _ => by
    simp only [listCoact, lcoeff_nil]
    split <;> rfl
  | a :: ps, i, j, m => by
    -- Write a :: ps = [a] + [0, 1] * ps!
    have hsplit : ∀ k, lcoeff A (a :: ps) k =
        lcoeff A (listAdd A [a] (listMul A [A.zero, A.one] ps)) k := by
      intro k
      rw [lcoeff_listAdd hA, lcoeff_listMul hA]
      cases k with
      | zero =>
        simp [sumFinAlg, alg_zero_add hA, alg_zero_mul hA, hA.add_zero, lcoeff_cons_zero]
      | succ k' =>
        simp only [lcoeff_cons_succ, lcoeff_nil, alg_zero_add hA]
        rw [sumFinAlg_single hA ⟨1, by omega⟩]
        · simp [lcoeff_cons_succ, lcoeff_cons_zero, alg_one_mul hA]
        · intro s hs
          have hne : s.val ≠ 1 := fun hv => hs (Fin.ext hv)
          have h0 : lcoeff A [A.zero, A.one] s.val = A.zero := by
            cases s with
            | mk v hv =>
              cases v with
              | zero => rfl
              | succ v' =>
                cases v' with
                | zero => exact absurd rfl hne
                | succ _ => rfl
          rw [h0, alg_zero_mul hA]
    -- Coassoc on [a]
    have hconst : ∀ (c : A.R) (i' j' k : Nat),
        lcoeff A (listCoact A δ j' (listCoact A δ i' [c])) k =
        if chooseMod2 (i' + j') i' then lcoeff A (listCoact A δ (i' + j') [c]) k else A.zero := by
      intro c i' j' k
      have h1 : ∀ t, lcoeff A (listCoact A δ i' [c]) t = lcoeff A [A.d i' c] t := by
        intro t; rw [lcoeff_listCoact_singleton hA]; cases t <;> rfl
      rw [listCoact_congr hA δ h1 j' k, lcoeff_listCoact_singleton hA, lcoeff_listCoact_singleton hA, hA.d_coassoc]
      cases k <;> simp
    -- Coassoc on T = [0, 1]
    have hT_eval : ∀ (t k : Nat),
        lcoeff A (listCoact A δ t [A.zero, A.one]) k =
        if t = 0 then lcoeff A [A.zero, A.one] k
        else if k = 0 then δ t else A.zero := by
      intro t k
      cases t with
      | zero => exact listCoact_zero_j hA δ [A.zero, A.one] k
      | succ t' =>
        simp only [Nat.succ_ne_zero, if_false]
        rw [lcoeff_listCoact_cons hA, alg_d_zero_val hA]
        have hsum : sumFinAlg A (t' + 1) (fun s => A.mul (δ (s.val + 1)) (lcoeff A (listCoact A δ (t' + 1 - (s.val + 1)) [A.one]) k)) =
            if k = 0 then δ (t' + 1) else A.zero := by
          rw [sumFinAlg_single hA ⟨t', Nat.lt_succ_self t'⟩]
          · have hz : t' + 1 - (t' + 1) = 0 := Nat.sub_self _
            rw [hz, listCoact_zero_j hA δ [A.one] k]
            cases k with
            | zero => exact hA.mul_one _
            | succ _ => exact hA.mul_zero _
          · intro s hs
            have hpos : t' + 1 - (s.val + 1) ≥ 1 := by
              have : s.val ≠ t' := fun hv => hs (Fin.ext hv)
              omega
            rw [lcoeff_listCoact_singleton hA, hA.d_one _ hpos]
            cases k <;> simp [hA.mul_zero]
        rw [hsum]
        cases k with
        | zero => simp [alg_zero_add hA]
        | succ r =>
          dsimp only
          rw [if_neg (Nat.succ_ne_zero r), lcoeff_listCoact_singleton hA, hA.d_one (t' + 1) (by omega)]
          cases r <;> simp [alg_zero_add hA]
    have hT : ∀ (i' j' k : Nat),
        lcoeff A (listCoact A δ j' (listCoact A δ i' [A.zero, A.one])) k =
        if chooseMod2 (i' + j') i' then lcoeff A (listCoact A δ (i' + j') [A.zero, A.one]) k else A.zero := by
      intro i' j' k
      cases i' with
      | zero =>
        simp only [Nat.zero_add, chooseMod2, if_true]
        exact listCoact_congr hA δ (listCoact_zero_j hA δ [A.zero, A.one]) j' k
      | succ i'' =>
        have h1 : ∀ t, lcoeff A (listCoact A δ (i'' + 1) [A.zero, A.one]) t = lcoeff A [δ (i'' + 1)] t := by
          intro t; rw [hT_eval]; simp only [Nat.succ_ne_zero, if_false]; cases t <;> rfl
        rw [listCoact_congr hA δ h1 j' k, lcoeff_listCoact_singleton hA, hδ (i'' + 1) (by omega) j', hT_eval]
        have hne : i'' + 1 + j' ≠ 0 := by omega
        simp only [hne, if_false]
        cases k <;> simp
    -- Now combine [a] + T * ps using listCoact_congr, listCoact_add, listCoact_mul, and IH on ps!
    have hstep1 :
        lcoeff A (listCoact A δ j (listCoact A δ i (a :: ps))) m =
        A.add
          (lcoeff A (listCoact A δ j (listCoact A δ i [a])) m)
          (lcoeff A (listCoact A δ j (listCoact A δ i (listMul A [A.zero, A.one] ps))) m) := by
      have hc1 := fun k => listCoact_congr hA δ hsplit i k
      rw [listCoact_congr hA δ hc1 j m]
      have hc2 : ∀ k, lcoeff A (listCoact A δ i (listAdd A [a] (listMul A [A.zero, A.one] ps))) k =
          lcoeff A (listAdd A (listCoact A δ i [a]) (listCoact A δ i (listMul A [A.zero, A.one] ps))) k := by
        intro k; rw [listCoact_add hA δ, lcoeff_listAdd hA]
      rw [listCoact_congr hA δ hc2 j m, listCoact_add hA δ]
    have hstep2 :
        lcoeff A (listCoact A δ (i + j) (a :: ps)) m =
        A.add
          (lcoeff A (listCoact A δ (i + j) [a]) m)
          (lcoeff A (listCoact A δ (i + j) (listMul A [A.zero, A.one] ps)) m) := by
      rw [listCoact_congr hA δ hsplit (i + j) m, listCoact_add hA δ]
    rw [hstep1, hstep2, hconst a i j m]
    -- Show coassoc on listMul [0, 1] ps using hT and IH on ps!
    have hmul_coassoc :
        lcoeff A (listCoact A δ j (listCoact A δ i (listMul A [A.zero, A.one] ps))) m =
        if chooseMod2 (i + j) i then lcoeff A (listCoact A δ (i + j) (listMul A [A.zero, A.one] ps)) m else A.zero := by
      -- General coassoc for product of two lists satisfying coassoc:
      have hmul_inner : ∀ (l1 l2 : List A.R) (s : Nat),
          lcoeff A (listCoact A δ j (listMul A l1 l2)) m =
          sumFinAlg A (j + 1) (fun t => lcoeff A (listMul A (listCoact A δ t.val l1) (listCoact A δ (j - t.val) l2)) m) :=
        fun l1 l2 _ => listCoact_mul hA δ l1 l2 j m
      -- Compute LHS via listCoact_mul twice
      have hLHS :
          lcoeff A (listCoact A δ j (listCoact A δ i (listMul A [A.zero, A.one] ps))) m =
          sumFinAlg A (i + 1) (fun s =>
            sumFinAlg A (j + 1) (fun t =>
              lcoeff A (listMul A
                (listCoact A δ t.val (listCoact A δ s.val [A.zero, A.one]))
                (listCoact A δ (j - t.val) (listCoact A δ (i - s.val) ps))) m)) := by
        have hsum_coact : ∀ (n : Nat) (F : Fin n → List A.R) (k : Nat),
            (∀ r, lcoeff A (listCoact A δ i (listMul A [A.zero, A.one] ps)) r =
              sumFinAlg A n (fun s => lcoeff A (F s) r)) →
            lcoeff A (listCoact A δ j (listCoact A δ i (listMul A [A.zero, A.one] ps))) k =
            sumFinAlg A n (fun s => lcoeff A (listCoact A δ j (F s)) k) := by
          intro n F k hF
          rw [listCoact_congr hA δ (fun r => (hF r).trans (lcoeff_listSum hA n F r).symm) j k,
              listCoact_listSum hA δ j n F k]
        rw [hsum_coact (i + 1) (fun s => listMul A (listCoact A δ s.val [A.zero, A.one]) (listCoact A δ (i - s.val) ps)) m
              (fun r => listCoact_mul hA δ [A.zero, A.one] ps i r)]
        apply sumFinAlg_congr; intro s
        exact listCoact_mul hA δ _ _ j m
      rw [hLHS]
      -- Apply hT and IH (listCoact_coassoc on ps) inside!
      have hsub :
          sumFinAlg A (i + 1) (fun s =>
            sumFinAlg A (j + 1) (fun t =>
              lcoeff A (listMul A
                (listCoact A δ t.val (listCoact A δ s.val [A.zero, A.one]))
                (listCoact A δ (j - t.val) (listCoact A δ (i - s.val) ps))) m)) =
          sumFinAlg A (i + 1) (fun s =>
            sumFinAlg A (j + 1) (fun t =>
              if chooseMod2 (s.val + t.val) s.val && chooseMod2 (i - s.val + (j - t.val)) (i - s.val) then
                lcoeff A (listMul A (listCoact A δ (s.val + t.val) [A.zero, A.one])
                  (listCoact A δ (i - s.val + (j - t.val)) ps)) m
              else A.zero)) := by
        apply sumFinAlg_congr; intro s
        apply sumFinAlg_congr; intro t
        rw [lcoeff_listMul hA]
        by_cases h1 : chooseMod2 (s.val + t.val) s.val = true <;>
        by_cases h2 : chooseMod2 (i - s.val + (j - t.val)) (i - s.val) = true
        · simp only [h1, h2, Bool.and_true, if_true, lcoeff_listMul hA]
          apply sumFinAlg_congr; intro r
          rw [hT s.val t.val r.val, listCoact_coassoc hA δ hδ ps (i - s.val) (j - t.val) (m - r.val)]
          simp [h1, h2]
        · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.and_false, Bool.false_eq_true, if_false]
          have hz : ∀ r : Fin (m + 1),
              A.mul (lcoeff A (listCoact A δ t.val (listCoact A δ s.val [A.zero, A.one])) r.val)
                    (lcoeff A (listCoact A δ (j - t.val) (listCoact A δ (i - s.val) ps)) (m - r.val)) = A.zero := by
            intro r
            rw [listCoact_coassoc hA δ hδ ps (i - s.val) (j - t.val) (m - r.val), if_neg h2, hA.mul_zero]
          rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_and, Bool.false_eq_true, if_false]
          have hz : ∀ r : Fin (m + 1),
              A.mul (lcoeff A (listCoact A δ t.val (listCoact A δ s.val [A.zero, A.one])) r.val)
                    (lcoeff A (listCoact A δ (j - t.val) (listCoact A δ (i - s.val) ps)) (m - r.val)) = A.zero := by
            intro r
            rw [hT s.val t.val r.val, if_neg h1, alg_zero_mul hA]
          rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_and, Bool.false_eq_true, if_false]
          have hz : ∀ r : Fin (m + 1),
              A.mul (lcoeff A (listCoact A δ t.val (listCoact A δ s.val [A.zero, A.one])) r.val)
                    (lcoeff A (listCoact A δ (j - t.val) (listCoact A δ (i - s.val) ps)) (m - r.val)) = A.zero := by
            intro r
            rw [hT s.val t.val r.val, if_neg h1, alg_zero_mul hA]
          rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
      rw [hsub]
      -- Group by k = s + t (0 <= k <= i + j): Vandermonde mod 2!
      -- sum_{s <= i} sum_{t <= j} [s+t=k] C(k, s) C(i+j-k, i-s) = C(i+j, i) mod 2!
      let G : Nat → A.R := fun k =>
        lcoeff A (listMul A (listCoact A δ k [A.zero, A.one]) (listCoact A δ (i + j - k) ps)) m
      -- Prove Vandermonde mod 2 on Bool!
      have hvand : ∀ (i1 j1 k : Nat), k ≤ i1 + j1 →
          (sumFinAlg A (i1 + 1) (fun s =>
            sumFinAlg A (j1 + 1) (fun t =>
              if s.val + t.val = k ∧ chooseMod2 k s.val = true ∧ chooseMod2 (i1 + j1 - k) (i1 - s.val) = true
              then G k else A.zero))) =
          (if chooseMod2 (i1 + j1) i1 then G k else A.zero) := by
        intro i1 j1 k hk
        -- Induct on i1 + j1 using Pascal's rule on chooseMod2 (with fixed v := G k)!
        have hbool : ∀ (v : A.R) (n a1 b1 c1 : Nat), a1 + b1 = n → c1 ≤ n →
            sumFinAlg A (a1 + 1) (fun s =>
              sumFinAlg A (b1 + 1) (fun t =>
                if s.val + t.val = c1 ∧ chooseMod2 c1 s.val = true ∧ chooseMod2 (n - c1) (a1 - s.val) = true
                then v else A.zero)) =
            if chooseMod2 n a1 then v else A.zero := by
          intro v n
          induction n with
          | zero =>
            intro a1 b1 c1 hn hc
            have : a1 = 0 := by omega
            have : b1 = 0 := by omega
            have : c1 = 0 := by omega
            subst_vars; simp [sumFinAlg, chooseMod2, alg_zero_add hA]
          | succ n ih =>
            intro a1 b1 c1 hn hc
            cases a1 with
            | zero =>
              have hc_lt : c1 < b1 + 1 := by omega
              rw [sumFinAlg, sumFinAlg, alg_zero_add hA]
              rw [sumFinAlg_single hA ⟨c1, hc_lt⟩]
              · simp [chooseMod2]
              · intro t ht
                have hne : t.val ≠ c1 := fun hv => ht (Fin.ext hv)
                dsimp only
                rw [if_neg (fun h => hne (by simpa using h.1))]
            | succ a1' =>
              cases b1 with
              | zero =>
                have hni : a1' + 1 = n + 1 := by omega
                have hsingle :
                    sumFinAlg A (a1' + 2) (fun s =>
                      sumFinAlg A 1 (fun t =>
                        if s.val + t.val = c1 ∧ chooseMod2 c1 s.val = true ∧ chooseMod2 (n + 1 - c1) (a1' + 1 - s.val) = true
                        then v else A.zero)) =
                    if chooseMod2 c1 c1 = true ∧ chooseMod2 (n + 1 - c1) (a1' + 1 - c1) = true then v else A.zero := by
                  rw [sumFinAlg_single hA ⟨c1, by omega⟩]
                  · simp [sumFinAlg, alg_zero_add hA]
                  · intro s hs
                    have : s.val ≠ c1 := fun hv => hs (Fin.ext hv)
                    simp [sumFinAlg, alg_zero_add hA, this]
                rw [hsingle, chooseMod2_self, hni, chooseMod2_self, chooseMod2_self]
                simp
              | succ b1' =>
                cases c1 with
                | zero =>
                  rw [sumFinAlg_single hA ⟨0, Nat.zero_lt_succ _⟩]
                  · rw [sumFinAlg_single hA ⟨0, Nat.zero_lt_succ _⟩]
                    · simp [chooseMod2]
                    · intro t ht; have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); simp [this]
                  · intro s hs
                    have hne : s.val ≠ 0 := fun hv => hs (Fin.ext hv)
                    have hz : ∀ t : Fin (b1' + 2),
                        (if s.val + t.val = 0 ∧ chooseMod2 0 s.val = true ∧ chooseMod2 (n + 1 - 0) (a1' + 1 - s.val) = true
                         then v else A.zero) = A.zero := by
                      intro t
                      have hne' : s.val + t.val ≠ 0 := by omega
                      rw [if_neg (fun h => hne' h.1)]
                    rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
                | succ c1' =>
                  have h1 := ih a1' (b1' + 1) c1' (by omega) (by omega)
                  have h2 := ih (a1' + 1) b1' c1' (by omega) (by omega)
                  have hpascal :
                      (if chooseMod2 (n + 1) (a1' + 1) then v else A.zero) =
                      A.add (if chooseMod2 n a1' then v else A.zero)
                            (if chooseMod2 n (a1' + 1) then v else A.zero) := by
                    simp only [chooseMod2]
                    by_cases hc1 : chooseMod2 n a1' = true <;> by_cases hc2 : chooseMod2 n (a1' + 1) = true
                    · simp [hc1, hc2, hA.add_self]
                    · simp [hc1, Bool.eq_false_iff.mpr hc2, hA.add_zero]
                    · simp [Bool.eq_false_iff.mpr hc1, hc2, alg_zero_add hA]
                    · simp [Bool.eq_false_iff.mpr hc1, Bool.eq_false_iff.mpr hc2, hA.add_zero]
                  rw [hpascal, ← h1, ← h2]
                  have h1_shift :
                      sumFinAlg A (a1' + 1) (fun s =>
                        sumFinAlg A (b1' + 2) (fun t =>
                          if s.val + t.val = c1' ∧ chooseMod2 c1' s.val = true ∧ chooseMod2 (n - c1') (a1' - s.val) = true
                          then v else A.zero)) =
                      sumFinAlg A (a1' + 2) (fun s =>
                        sumFinAlg A (b1' + 2) (fun t =>
                          if s.val ≥ 1 ∧ s.val + t.val = c1' + 1 ∧ chooseMod2 c1' (s.val - 1) = true ∧
                             chooseMod2 (n + 1 - (c1' + 1)) (a1' + 1 - s.val) = true
                          then v else A.zero)) := by
                    rw [sumFinAlg_peel_zero hA (a1' + 1)]
                    have hz : sumFinAlg A (b1' + 2) (fun t =>
                        if 0 ≥ 1 ∧ 0 + t.val = c1' + 1 ∧ chooseMod2 c1' (0 - 1) = true ∧
                           chooseMod2 (n + 1 - (c1' + 1)) (a1' + 1 - 0) = true
                        then v else A.zero) = A.zero := by
                      simp [sumFinAlg_zero hA]
                    rw [hz, alg_zero_add hA]
                    apply sumFinAlg_congr; intro s
                    apply sumFinAlg_congr; intro t
                    have e1 : s.val + 1 ≥ 1 := by omega
                    have e2 : (s.val + 1 + t.val = c1' + 1) ↔ (s.val + t.val = c1') := by omega
                    have e3 : s.val + 1 - 1 = s.val := by omega
                    have e4 : n + 1 - (c1' + 1) = n - c1' := by omega
                    have e5 : a1' + 1 - (s.val + 1) = a1' - s.val := by omega
                    simp [e1, e2, e3, e4, e5]
                  have h2_shift :
                      sumFinAlg A (a1' + 2) (fun s =>
                        sumFinAlg A (b1' + 1) (fun t =>
                          if s.val + t.val = c1' ∧ chooseMod2 c1' s.val = true ∧ chooseMod2 (n - c1') (a1' + 1 - s.val) = true
                          then v else A.zero)) =
                      sumFinAlg A (a1' + 2) (fun s =>
                        sumFinAlg A (b1' + 2) (fun t =>
                          if t.val ≥ 1 ∧ s.val + t.val = c1' + 1 ∧ chooseMod2 c1' s.val = true ∧
                             chooseMod2 (n + 1 - (c1' + 1)) (a1' + 1 - s.val) = true
                          then v else A.zero)) := by
                    apply sumFinAlg_congr; intro s
                    rw [sumFinAlg_peel_zero hA (b1' + 1)]
                    have hz0 : (if (⟨0, Nat.zero_lt_succ (b1' + 1)⟩ : Fin (b1' + 2)).val ≥ 1 ∧
                        s.val + (⟨0, Nat.zero_lt_succ (b1' + 1)⟩ : Fin (b1' + 2)).val = c1' + 1 ∧
                        chooseMod2 c1' s.val = true ∧
                        chooseMod2 (n + 1 - (c1' + 1)) (a1' + 1 - s.val) = true then v else A.zero) = A.zero :=
                      if_neg (fun h => Nat.not_succ_le_zero 0 h.1)
                    rw [hz0, alg_zero_add hA]
                    apply sumFinAlg_congr; intro t
                    have e1 : t.val + 1 ≥ 1 := by omega
                    have e2 : (s.val + (t.val + 1) = c1' + 1) ↔ (s.val + t.val = c1') := by omega
                    have e4 : n + 1 - (c1' + 1) = n - c1' := by omega
                    simp [e1, e2, e4]
                  rw [h1_shift, h2_shift, ← sumFinAlg_add hA]
                  apply sumFinAlg_congr; intro s
                  rw [← sumFinAlg_add hA]
                  apply sumFinAlg_congr; intro t
                  by_cases hst : s.val + t.val = c1' + 1
                  · by_cases hc2 : chooseMod2 (n + 1 - (c1' + 1)) (a1' + 1 - s.val) = true
                    · cases hs0 : s.val with
                      | zero =>
                        have ht1 : t.val ≥ 1 := by omega
                        have h0 : ¬ (0 ≥ 1) := Nat.not_succ_le_zero 0
                        rw [hs0] at hst hc2
                        simp only [hst, hc2, ht1, h0, chooseMod2, true_and, false_and, if_true, if_false, alg_zero_add hA]
                      | succ s' =>
                        cases ht0 : t.val with
                        | zero =>
                          have hsk : s' = c1' := by omega
                          have h0 : ¬ (0 ≥ 1) := Nat.not_succ_le_zero 0
                          have hge1 : s' + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le s')
                          have hsub1 : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
                          rw [hs0] at hst hc2
                          rw [ht0] at hst
                          rw [hsk] at hst hc2 hge1 hsub1 ⊢
                          simp only [hst, hc2, h0, hge1, hsub1, chooseMod2_self, true_and, false_and, if_true, if_false, hA.add_zero]
                        | succ t' =>
                          have hge1s : s' + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le s')
                          have hge1t : t' + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le t')
                          have hsub1 : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
                          rw [hs0] at hst hc2
                          rw [ht0] at hst
                          simp only [hst, hc2, hge1s, hge1t, hsub1, true_and, chooseMod2]
                          by_cases hc3 : chooseMod2 c1' s' = true <;> by_cases hc4 : chooseMod2 c1' (s' + 1) = true
                          · simp [hc3, hc4, hA.add_self]
                          · simp [hc3, Bool.eq_false_iff.mpr hc4, hA.add_zero]
                          · simp [Bool.eq_false_iff.mpr hc3, hc4, alg_zero_add hA]
                          · simp [Bool.eq_false_iff.mpr hc3, Bool.eq_false_iff.mpr hc4, hA.add_zero]
                    · rw [if_neg (fun h => hc2 h.2.2), if_neg (fun h => hc2 h.2.2.2),
                          if_neg (fun h => hc2 h.2.2.2), hA.add_zero]
                  · rw [if_neg (fun h => hst h.1), if_neg (fun h => hst h.2.1),
                        if_neg (fun h => hst h.2.1), hA.add_zero]
        exact hbool (G k) (i1 + j1) i1 j1 k rfl hk
      -- Now sum hvand over k = 0 .. i + j!
      have hLHS_group :
          sumFinAlg A (i + 1) (fun s =>
            sumFinAlg A (j + 1) (fun t =>
              if chooseMod2 (s.val + t.val) s.val && chooseMod2 (i - s.val + (j - t.val)) (i - s.val) then
                lcoeff A (listMul A (listCoact A δ (s.val + t.val) [A.zero, A.one])
                  (listCoact A δ (i - s.val + (j - t.val)) ps)) m
              else A.zero)) =
          sumFinAlg A (i + j + 1) (fun k =>
            sumFinAlg A (i + 1) (fun s =>
              sumFinAlg A (j + 1) (fun t =>
                if s.val + t.val = k.val ∧ chooseMod2 k.val s.val = true ∧ chooseMod2 (i + j - k.val) (i - s.val) = true
                then G k.val else A.zero))) := by
        rw [sumFinAlg_swap hA (i + j + 1) (i + 1)]
        apply sumFinAlg_congr; intro s
        rw [sumFinAlg_swap hA (i + j + 1) (j + 1)]
        apply sumFinAlg_congr; intro t
        rw [sumFinAlg_single hA ⟨s.val + t.val, by omega⟩]
        · have heq : i - s.val + (j - t.val) = i + j - (s.val + t.val) := by omega
          rw [heq]
          dsimp only [G]
          by_cases h1 : chooseMod2 (s.val + t.val) s.val = true <;>
          by_cases h2 : chooseMod2 (i + j - (s.val + t.val)) (i - s.val) = true <;>
            simp [h1, h2]
        · intro k hk
          have : s.val + t.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
          simp [this]
      rw [hLHS_group]
      have hV :
          sumFinAlg A (i + j + 1) (fun k =>
            sumFinAlg A (i + 1) (fun s =>
              sumFinAlg A (j + 1) (fun t =>
                if s.val + t.val = k.val ∧ chooseMod2 k.val s.val = true ∧ chooseMod2 (i + j - k.val) (i - s.val) = true
                then G k.val else A.zero))) =
          sumFinAlg A (i + j + 1) (fun k => if chooseMod2 (i + j) i then G k.val else A.zero) := by
        apply sumFinAlg_congr; intro k
        exact hvand i j k.val (by omega)
      rw [hV, listCoact_mul hA δ [A.zero, A.one] ps (i + j) m]
      by_cases hij : chooseMod2 (i + j) i = true
      · simp [hij, G]
      · simp only [if_neg hij]
        exact sumFinAlg_zero hA (i + j + 1)
    rw [hmul_coassoc]
    by_cases hij : chooseMod2 (i + j) i = true <;> simp [hij, hA.add_zero]

private theorem listCoact_fin {A : F2AlgData} (hA : IsF2ComoduleAlg A) (δ : Nat → A.R)
    (hδfin : ∃ D, ∀ i > D, δ i = A.zero) :
    ∀ p : List A.R, ∃ N, ∀ j > N, ∀ m, lcoeff A (listCoact A δ j p) m = A.zero
  | [] => ⟨0, fun j _ m => lcoeff_listCoact_nil A δ j m⟩
  | a :: ps => by
    rcases hδfin with ⟨D, hD⟩
    rcases hA.d_fin a with ⟨Na, hNa⟩
    rcases listCoact_fin hA δ ⟨D, hD⟩ ps with ⟨Np, hNp⟩
    refine ⟨Na + Np + D, fun j hj m => ?_⟩
    rw [lcoeff_listCoact_cons hA]
    have h3 : sumFinAlg A j (fun i => A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) ps) m)) = A.zero := by
      have hz : ∀ i : Fin j, A.mul (δ (i.val + 1)) (lcoeff A (listCoact A δ (j - (i.val + 1)) ps) m) = A.zero := by
        intro i
        by_cases hi : i.val + 1 > D
        · rw [hD (i.val + 1) hi, alg_zero_mul hA]
        · rw [hNp (j - (i.val + 1)) (by omega) m, hA.mul_zero]
      rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
    rw [h3, hA.add_zero]
    cases m with
    | zero => simp [hNa j (by omega), hA.add_zero]
    | succ k => simp [hNp j (by omega) k, hA.add_zero]

private theorem isF2ComoduleAlg_adjoinVar {A : F2AlgData} [DecidableEq A.R]
    (hA : IsF2ComoduleAlg A) (δ : Nat → A.R)
    (hδ : ∀ i ≥ 1, ∀ j, A.d j (δ i) = if chooseMod2 (i + j) i then δ (i + j) else A.zero)
    (hδfin : ∃ D, ∀ i > D, δ i = A.zero) :
    IsF2ComoduleAlg (adjoinVarData A δ) where
  add_assoc p q r := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA]
    exact hA.add_assoc _ _ _
  add_comm p q := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA]
    exact hA.add_comm _ _
  add_zero p := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA, lcoeff_nil]
    exact hA.add_zero _
  add_self p := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA, lcoeff_nil]
    exact hA.add_self _
  mul_assoc p q r := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listMul hA]
    have hL :
        sumFinAlg A (m + 1) (fun s =>
          A.mul (sumFinAlg A (s.val + 1) (fun t => A.mul (lcoeff A p.val t.val) (lcoeff A q.val (s.val - t.val))))
                (lcoeff A r.val (m - s.val))) =
        sumFinAlg A (m + 1) (fun s =>
          sumFinAlg A (s.val + 1) (fun t =>
            A.mul (A.mul (lcoeff A p.val t.val) (lcoeff A q.val (s.val - t.val))) (lcoeff A r.val (m - s.val)))) := by
      apply sumFinAlg_congr; intro s; exact (sumFinAlg_mul_right hA _ _ _).symm
    have hR :
        sumFinAlg A (m + 1) (fun t =>
          A.mul (lcoeff A p.val t.val)
            (sumFinAlg A (m - t.val + 1) (fun u => A.mul (lcoeff A q.val u.val) (lcoeff A r.val (m - t.val - u.val))))) =
        sumFinAlg A (m + 1) (fun t =>
          sumFinAlg A (m - t.val + 1) (fun u =>
            A.mul (A.mul (lcoeff A p.val t.val) (lcoeff A q.val u.val)) (lcoeff A r.val (m - t.val - u.val)))) := by
      apply sumFinAlg_congr; intro t
      rw [← sumFinAlg_mul_left hA]
      apply sumFinAlg_congr; intro u
      exact (hA.mul_assoc _ _ _).symm
    rw [hL, hR]
    exact (sumFinAlg_tri_swap hA m (fun a b c => A.mul (A.mul (lcoeff A p.val a) (lcoeff A q.val b)) (lcoeff A r.val c))).symm
  mul_comm p q := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listMul hA]
    rw [← sumFinAlg_rev hA (m + 1)]
    apply sumFinAlg_congr; intro s
    dsimp only
    have h1 : m + 1 - 1 - s.val = m - s.val := by omega
    have h2 : m - (m - s.val) = s.val := by omega
    rw [h1, h2, hA.mul_comm]
  mul_one p := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listMul hA]
    rw [sumFinAlg_single hA ⟨m, Nat.lt_succ_self m⟩]
    · simp [Nat.sub_self, lcoeff_cons_zero, hA.mul_one]
    · intro s hs
      have hne : m - s.val ≠ 0 := by
        have : s.val ≠ m := fun hv => hs (Fin.ext hv)
        omega
      have h0 : lcoeff A [A.one] (m - s.val) = A.zero := by
        cases hm : m - s.val with
        | zero => exact absurd hm hne
        | succ _ => rfl
      rw [h0, hA.mul_zero]
  mul_zero p := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listMul hA, lcoeff_nil]
    rw [sumFinAlg_congr (fun s => hA.mul_zero _), sumFinAlg_zero hA]
  mul_add p q r := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA, lcoeff_listMul hA]
    rw [← sumFinAlg_add hA]
    apply sumFinAlg_congr; intro s
    rw [hA.mul_add]
  d_zero p := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero]
    exact listCoact_zero_j hA δ p.val m
  d_add j p q := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_listAdd hA]
    rw [listCoact_congr hA δ (lcoeff_trimZero A (listAdd A p.val q.val)) j m]
    exact listCoact_add hA δ p.val q.val j m
  d_one j hj := by
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_nil]
    rw [listCoact_congr hA δ (lcoeff_trimZero A [A.one]) j m, lcoeff_listCoact_singleton hA, hA.d_one j hj]
    cases m <;> rfl
  d_mul j p q := by
    apply normPoly_ext A; intro m
    have hsum_coeff : ∀ (n : Nat) (F : Fin n → (adjoinVarData A δ).R) (r : Nat),
        lcoeff A (sumFinAlg (adjoinVarData A δ) n F).val r =
        sumFinAlg A n (fun s => lcoeff A (F s).val r) := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n' ihn =>
        intro F r
        change lcoeff A (trimZero A.zero (listAdd A (sumFinAlg (adjoinVarData A δ) n' (fun s => F s.castSucc)).val (F ⟨n', Nat.lt_succ_self n'⟩).val)) r =
          A.add (sumFinAlg A n' (fun s => lcoeff A (F s.castSucc).val r)) (lcoeff A (F ⟨n', Nat.lt_succ_self n'⟩).val r)
        rw [lcoeff_trimZero, lcoeff_listAdd hA, ihn]
    rw [hsum_coeff]
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero]
    rw [listCoact_congr hA δ (lcoeff_trimZero A (listMul A p.val q.val)) j m, listCoact_mul hA δ p.val q.val j m]
    apply sumFinAlg_congr; intro s
    rw [lcoeff_listMul hA, lcoeff_listMul hA]
    apply sumFinAlg_congr; intro t
    rw [lcoeff_trimZero, lcoeff_trimZero]
  d_coassoc i j p := by
    apply normPoly_ext A; intro m
    by_cases hij : chooseMod2 (i + j) i = true
    · rw [if_pos hij]
      simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero]
      rw [listCoact_congr hA δ (lcoeff_trimZero A (listCoact A δ i p.val)) j m,
          listCoact_coassoc hA δ hδ p.val i j m, if_pos hij]
    · rw [if_neg hij]
      simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_nil]
      rw [listCoact_congr hA δ (lcoeff_trimZero A (listCoact A δ i p.val)) j m,
          listCoact_coassoc hA δ hδ p.val i j m, if_neg hij]
  d_fin p := by
    rcases listCoact_fin hA δ hδfin p.val with ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    apply normPoly_ext A; intro m
    simp only [adjoinVarData, mkNormPoly, lcoeff_trimZero, lcoeff_nil]
    exact hN j hj m

private theorem isF2ComoduleAlg_f2Trivial : IsF2ComoduleAlg f2TrivialData where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_zero a := by cases a <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_one a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_add a b c := by cases a <;> cases b <;> cases c <;> rfl
  d_zero _ := rfl
  d_add j a b := by cases j <;> cases a <;> cases b <;> rfl
  d_one j hj := by cases j with | zero => omega | succ _ => rfl
  d_mul j a b := by
    cases j with
    | zero => simp [f2TrivialData, sumFinAlg]
    | succ j' =>
      have hzero : ∀ n, sumFinAlg f2TrivialData n (fun _ => false) = false := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          change xor (sumFinAlg f2TrivialData n (fun _ => false)) false = false
          rw [ih]; rfl
      have hz : ∀ s : Fin (j' + 2),
          f2TrivialData.mul (f2TrivialData.d s.val a) (f2TrivialData.d (j' + 1 - s.val) b) = false := by
        intro s
        dsimp only [f2TrivialData]
        by_cases hs : s.val = 0
        · cases a <;> simp [hs]
        · simp [hs]
      rw [sumFinAlg_congr hz, hzero]
      rfl
  d_coassoc i j a := by
    cases i with
    | zero =>
      cases j with
      | zero => cases a <;> rfl
      | succ j' => simp [f2TrivialData, chooseMod2]
    | succ i' =>
      cases j with
      | zero => simp [f2TrivialData, chooseMod2]
      | succ j' => simp [f2TrivialData]
  d_fin _ := ⟨0, fun j hj => by cases j with | zero => omega | succ _ => rfl⟩

private theorem chernAlgStep_spec (n : Nat) :
    ∀ k : Nat, k ≤ n →
    let st := chernAlgStep n k
    IsF2ComoduleAlg st.1 ∧
    st.2.2 0 = st.1.one ∧
    (∀ j ≤ k, ∀ t,
      st.1.d t (st.2.2 j) =
      if t ≤ j ∧ chooseMod2 (n - j + t) t then st.2.2 (j - t) else st.1.zero)
  | 0, _ => by
    refine ⟨isF2ComoduleAlg_f2Trivial, rfl, ?_⟩
    intro j hj t
    have : j = 0 := by omega
    subst this
    cases t with
    | zero => simp [chernAlgStep, f2TrivialData, chooseMod2]
    | succ t' => simp [chernAlgStep, f2TrivialData]
  | k + 1, hk => by
    rcases chernAlgStep_spec n k (by omega) with ⟨hA, h0, hco⟩
    dsimp only [chernAlgStep]
    let A := (chernAlgStep n k).1
    let _ : DecidableEq A.R := (chernAlgStep n k).2.1
    let cPrev := (chernAlgStep n k).2.2
    let δ : Nat → A.R := fun t =>
      if t ≤ k + 1 then
        if chooseMod2 (n - (k + 1) + t) t then cPrev (k + 1 - t) else A.zero
      else A.zero
    have hδ_coassoc : ∀ i ≥ 1, ∀ j,
        A.d j (δ i) = if chooseMod2 (i + j) i then δ (i + j) else A.zero := by
      intro i hi j
      dsimp only [δ]
      by_cases hil : i ≤ k + 1
      · simp only [if_pos hil]
        by_cases hci : chooseMod2 (n - (k + 1) + i) i = true
        · simp only [if_pos hci]
          rw [hco (k + 1 - i) (by omega) j]
          have hsub : n - (k + 1 - i) + j = n - (k + 1) + i + j := by omega
          rw [hsub]
          by_cases hjl : j ≤ k + 1 - i
          · have hijl : i + j ≤ k + 1 := by omega
            have hassoc := chooseMod2_add_assoc_mul (n - (k + 1) + i + j) (n - (k + 1)) i j (by omega)
            rw [hci, Bool.true_and] at hassoc
            simp only [if_pos hijl, hjl, true_and]
            have hsub2 : k + 1 - i - j = k + 1 - (i + j) := by omega
            rw [hsub2]
            have heq : n - (k + 1) + (i + j) = n - (k + 1) + i + j := by omega
            rw [heq]
            cases hc1 : chooseMod2 (n - (k + 1) + i + j) j <;>
            cases hc2 : chooseMod2 (i + j) i <;>
            cases hc3 : chooseMod2 (n - (k + 1) + i + j) (i + j)
            · rfl
            · rfl
            · rfl
            · rw [hc1, hc2, hc3] at hassoc; cases hassoc
            · rw [hc1, hc2, hc3] at hassoc; cases hassoc
            · rw [hc1, hc2, hc3] at hassoc; cases hassoc
            · rw [hc1, hc2, hc3] at hassoc; cases hassoc
            · rfl
          · have hijl : ¬ (i + j ≤ k + 1) := by omega
            rw [if_neg (fun h => hjl h.1), if_neg hijl]; split <;> rfl
        · rw [if_neg hci, alg_d_zero_val hA]
          by_cases hijl : i + j ≤ k + 1
          · simp only [if_pos hijl]
            have hassoc := chooseMod2_add_assoc_mul (n - (k + 1) + i + j) (n - (k + 1)) i j (by omega)
            have hcif : chooseMod2 (n - (k + 1) + i) i = false := Bool.eq_false_iff.mpr hci
            rw [hcif, Bool.false_and] at hassoc
            have heq : n - (k + 1) + (i + j) = n - (k + 1) + i + j := by omega
            rw [heq]
            cases hc2 : chooseMod2 (i + j) i <;> cases hc3 : chooseMod2 (n - (k + 1) + i + j) (i + j)
            · rfl
            · rfl
            · rfl
            · rw [hc2, hc3] at hassoc; cases hassoc
          · rw [if_neg hijl]; split <;> rfl
      · have hijl : ¬ (i + j ≤ k + 1) := by omega
        rw [if_neg hil, alg_d_zero_val hA, if_neg hijl]; split <;> rfl
    have hδ_fin : ∃ D, ∀ i > D, δ i = A.zero := ⟨k + 1, fun i hi => by dsimp only [δ]; simp [show ¬ i ≤ k + 1 by omega]⟩
    have hA' := isF2ComoduleAlg_adjoinVar hA δ hδ_coassoc hδ_fin
    refine ⟨hA', ?_, ?_⟩
    · simp only [Nat.zero_ne_add_one, if_false, h0]
      rfl
    · intro j hj t
      dsimp only [adjoinVarData]
      by_cases hjk : j = k + 1
      · subst hjk
        rw [if_pos rfl]
        cases t with
        | zero =>
          have hc0 : 0 ≤ k + 1 ∧ chooseMod2 (n - (k + 1) + 0) 0 = true := ⟨Nat.zero_le _, by simp [chooseMod2]⟩
          rw [if_pos hc0, Nat.sub_zero, if_pos rfl]
          apply normPoly_ext A; intro m
          change lcoeff A (trimZero A.zero (listCoact A δ 0 (trimZero A.zero [A.zero, A.one]))) m =
                 lcoeff A (trimZero A.zero [A.zero, A.one]) m
          rw [lcoeff_trimZero, lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [A.zero, A.one]) 0 m,
              listCoact_zero_j hA δ [A.zero, A.one] m]
        | succ t' =>
          have hT_val : ∀ m, lcoeff A (listCoact A δ (t' + 1) [A.zero, A.one]) m =
              if m = 0 then δ (t' + 1) else A.zero := by
            intro m
            rw [lcoeff_listCoact_cons hA, alg_d_zero_val hA]
            have hsum : sumFinAlg A (t' + 1) (fun s => A.mul (δ (s.val + 1)) (lcoeff A (listCoact A δ (t' + 1 - (s.val + 1)) [A.one]) m)) =
                if m = 0 then δ (t' + 1) else A.zero := by
              rw [sumFinAlg_single hA ⟨t', Nat.lt_succ_self t'⟩]
              · have hz : t' + 1 - (t' + 1) = 0 := Nat.sub_self _
                rw [hz, listCoact_zero_j hA δ [A.one] m]
                cases m with
                | zero => exact hA.mul_one _
                | succ _ => exact hA.mul_zero _
              · intro s hs
                have hpos : t' + 1 - (s.val + 1) ≥ 1 := by
                  have : s.val ≠ t' := fun hv => hs (Fin.ext hv)
                  omega
                rw [lcoeff_listCoact_singleton hA, hA.d_one _ hpos]
                cases m with
                | zero => exact hA.mul_zero _
                | succ _ => exact hA.mul_zero _
            rw [hsum]
            cases m with
            | zero => simp [alg_zero_add hA]
            | succ r =>
              dsimp only
              rw [if_neg (Nat.succ_ne_zero r), lcoeff_listCoact_singleton hA, hA.d_one (t' + 1) (by omega)]
              cases r <;> simp [alg_zero_add hA]
          have hne : k + 1 - (t' + 1) ≠ k + 1 := by omega
          by_cases htl : t' + 1 ≤ k + 1
          · by_cases hct : chooseMod2 (n - (k + 1) + (t' + 1)) (t' + 1) = true
            · rw [if_pos ⟨htl, hct⟩, if_neg hne]
              apply normPoly_ext A; intro m
              change lcoeff A (trimZero A.zero (listCoact A δ (t' + 1) (trimZero A.zero [A.zero, A.one]))) m =
                     lcoeff A (trimZero A.zero [cPrev (k + 1 - (t' + 1))]) m
              rw [lcoeff_trimZero, lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [A.zero, A.one]) (t' + 1) m,
                  hT_val m]
              dsimp only [δ]
              rw [if_pos htl, if_pos hct]
              cases m <;> rfl
            · rw [if_neg (fun h => hct h.2)]
              apply normPoly_ext A; intro m
              change lcoeff A (trimZero A.zero (listCoact A δ (t' + 1) (trimZero A.zero [A.zero, A.one]))) m = lcoeff A [] m
              rw [lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [A.zero, A.one]) (t' + 1) m, hT_val m]
              dsimp only [δ]
              rw [if_pos htl, if_neg hct]
              cases m <;> rfl
          · rw [if_neg (fun h => htl h.1)]
            apply normPoly_ext A; intro m
            change lcoeff A (trimZero A.zero (listCoact A δ (t' + 1) (trimZero A.zero [A.zero, A.one]))) m = lcoeff A [] m
            rw [lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [A.zero, A.one]) (t' + 1) m, hT_val m]
            dsimp only [δ]
            rw [if_neg htl]
            cases m <;> rfl
      · have hjk' : j ≤ k := by omega
        have hjt_ne : j - t ≠ k + 1 := by omega
        rw [if_neg hjk]
        by_cases hcond : t ≤ j ∧ chooseMod2 (n - j + t) t = true
        · rw [if_pos hcond, if_neg hjt_ne]
          apply normPoly_ext A; intro m
          change lcoeff A (trimZero A.zero (listCoact A δ t (trimZero A.zero [cPrev j]))) m =
                 lcoeff A (trimZero A.zero [cPrev (j - t)]) m
          rw [lcoeff_trimZero, lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [cPrev j]) t m,
              lcoeff_listCoact_singleton hA, hco j hjk' t, if_pos hcond]
          cases m <;> rfl
        · rw [if_neg hcond]
          apply normPoly_ext A; intro m
          change lcoeff A (trimZero A.zero (listCoact A δ t (trimZero A.zero [cPrev j]))) m = lcoeff A [] m
          rw [lcoeff_trimZero, listCoact_congr hA δ (lcoeff_trimZero A [cPrev j]) t m,
              lcoeff_listCoact_singleton hA, hco j hjk' t, if_neg hcond]
          cases m <;> rfl

private theorem part1a_chernAlg (n : Nat) : IsF2ComoduleAlg (chernAlgData n) :=
  (chernAlgStep_spec n n (Nat.le_refl n)).1

private theorem part1b_chern_cq (n r m : Nat) (hm : m % 2 = 1) (hn : n = 2 ^ r * m) :
    (chernAlgData n).d (2 ^ r) (chernClass n (2 ^ r)) = (chernAlgData n).one ∧
    ∀ j, j > 2 ^ r → (chernAlgData n).d j (chernClass n (2 ^ r)) = (chernAlgData n).zero := by
  rcases chernAlgStep_spec n n (Nat.le_refl n) with ⟨_, h0, hco⟩
  have hqr : 2 ^ r ≤ n := by
    have hm1 : m ≥ 1 := by omega
    calc 2 ^ r = 2 ^ r * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ r * m := Nat.mul_le_mul_left _ hm1
      _ = n := hn.symm
  constructor
  · have h := hco (2 ^ r) hqr (2 ^ r)
    have hsub : n - 2 ^ r + 2 ^ r = n := Nat.sub_add_cancel hqr
    have hch : chooseMod2 n (2 ^ r) = true := by rw [hn]; exact chooseMod2_pow2_odd r m hm
    rw [hsub, hch, Nat.sub_self] at h
    simp only [Nat.le_refl, and_self, if_true] at h
    exact h.trans h0
  · intro j hj
    have h := hco (2 ^ r) hqr j
    have hnot : ¬ (j ≤ 2 ^ r) := by omega
    simp only [hnot, false_and, if_false] at h
    exact h

private theorem alg_d_sq_even {A : F2AlgData} (hA : IsF2ComoduleAlg A) (k : Nat) (a : A.R) :
    A.d (2 * k) (A.mul a a) = A.mul (A.d k a) (A.d k a) := by
  rw [hA.d_mul]
  -- Pair s and 2k - s for s != k
  have hpair : ∀ (n : Nat) (f : Fin (2 * n + 1) → A.R),
      (∀ i : Fin (2 * n + 1), f ⟨2 * n - i.val, by omega⟩ = f i) →
      sumFinAlg A (2 * n + 1) f = f ⟨n, by omega⟩ := by
    intro n
    induction n with
    | zero => intro f _; simp [sumFinAlg, alg_zero_add hA]
    | succ n ih =>
      intro f hsym
      have hcast : sumFinAlg A (2 * (n + 1) + 1) f = sumFinAlg A ((2 * n + 2) + 1) (fun i => f ⟨i.val, by omega⟩) :=
        sumFinAlg_eq_cast (by omega) _ _ (fun i j hij => by congr 1; exact Fin.ext hij)
      rw [hcast, sumFinAlg_peel_zero hA (2 * n + 2), sumFinAlg]
      have hlast : f ⟨2 * n + 2, by omega⟩ = f ⟨0, by omega⟩ := by
        have hfeq : (⟨2 * n + 2, by omega⟩ : Fin (2 * (n + 1) + 1)) = ⟨2 * (n + 1) - 0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq]
        exact hsym ⟨0, by omega⟩
      dsimp only
      rw [hlast, hA.add_comm (sumFinAlg A (2 * n + 1) _) (f ⟨0, by omega⟩), alg_add_cancel_left hA]
      have ih_res := ih (fun i => f ⟨i.val + 1, by omega⟩) (by
        intro i
        have hs := hsym ⟨i.val + 1, by omega⟩
        have hidx : 2 * (n + 1) - (i.val + 1) = (2 * n - i.val) + 1 := by omega
        simpa [hidx] using hs)
      exact ih_res
  have hres := hpair k (fun s => A.mul (A.d s.val a) (A.d (2 * k - s.val) a)) (by
    intro i; dsimp only
    have h1 : 2 * k - (2 * k - i.val) = i.val := by omega
    rw [h1, hA.mul_comm])
  have hk2 : 2 * k - k = k := by omega
  simpa [hk2] using hres

private theorem part1c_n4_counterexample :
    InB (chernAlgData 4) 2 (chernClass 4 2) ∧
    (chernAlgData 4).d 4 (powAlg (chernAlgData 4) (chernClass 4 2) 4) ≠ (chernAlgData 4).zero := by
  rcases chernAlgStep_spec 4 4 (Nat.le_refl 4) with ⟨hA', _, hco⟩
  have hA : IsF2ComoduleAlg (chernAlgData 4) := hA'
  constructor
  · intro j hj
    have h := hco 2 (by omega) j
    have hnot : ¬ (j ≤ 2) := by omega
    simp only [hnot, false_and, if_false] at h
    exact h
  · -- Compute d 4 (c_2^4) = (d 1 c_2)^4 = c_1^4 != 0
    have hpow4 : ∀ a : (chernAlgData 4).R,
        powAlg (chernAlgData 4) a 4 = (chernAlgData 4).mul ((chernAlgData 4).mul a a) ((chernAlgData 4).mul a a) := by
      intro a
      simp only [powAlg]
      rw [alg_one_mul hA, hA.mul_assoc]
    rw [hpow4, alg_d_sq_even hA 2, alg_d_sq_even hA 1]
    have hdc2 : (chernAlgData 4).d 1 (chernClass 4 2) = chernClass 4 1 := by
      have h := hco 2 (by omega) 1
      have hch : chooseMod2 (4 - 2 + 1) 1 = true := rfl
      simp only [show (1 : Nat) ≤ 2 by omega, hch, and_self, if_true] at h
      exact h
    rw [hdc2]
    -- Now show (chernClass 4 1)^4 != 0 directly by decide (chernAlgData 4 is concrete with DecidableEq!)
    intro heq
    let _ : DecidableEq (chernAlgData 4).R := (chernAlgStep 4 4).2.1
    have hne : (chernAlgData 4).mul ((chernAlgData 4).mul (chernClass 4 1) (chernClass 4 1))
                 ((chernAlgData 4).mul (chernClass 4 1) (chernClass 4 1)) ≠ (chernAlgData 4).zero := by
      decide
    exact hne heq

-- ============================================================================
-- Section 4: Part 2 - Subspace B and Decomposition R = direct_sum B * u^m
-- ============================================================================

private theorem part2a_B_closed (A : F2AlgData) (r : Nat) (hA : IsF2ComoduleAlg A) :
    InB A r A.zero ∧
    (∀ a b : A.R, InB A r a → InB A r b → InB A r (A.add a b)) ∧
    (∀ i (a : A.R), InB A r a → InB A r (A.d i a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j _; exact alg_d_zero_val hA j
  · intro a b ha hb j hj
    rw [hA.d_add, ha j hj, hb j hj, hA.add_zero]
  · intro i a ha j hj
    rw [hA.d_coassoc, ha (i + j) (by omega)]
    split <;> rfl

private theorem powAlg_u_coact {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero) :
    ∀ m : Nat,
    A.d (m * 2 ^ r) (powAlg A u m) = A.one ∧
    ∀ j, j > m * 2 ^ r → A.d j (powAlg A u m) = A.zero
  | 0 => by
    simp only [Nat.zero_mul, powAlg]
    exact ⟨hA.d_zero A.one, fun j hj => hA.d_one j hj⟩
  | m + 1 => by
    rcases powAlg_u_coact hA r u hu1 hu0 m with ⟨ih1, ih0⟩
    have hm : (m + 1) * 2 ^ r = m * 2 ^ r + 2 ^ r := Nat.succ_mul m (2 ^ r)
    have hpos : 2 ^ r > 0 := Nat.two_pow_pos r
    constructor
    · simp only [powAlg]
      rw [hA.d_mul]
      rw [sumFinAlg_single hA ⟨m * 2 ^ r, by omega⟩]
      · have hsub : (m + 1) * 2 ^ r - m * 2 ^ r = 2 ^ r := by omega
        rw [hsub, ih1, hu1, hA.mul_one]
      · intro s hs
        have hne : s.val ≠ m * 2 ^ r := fun hv => hs (Fin.ext hv)
        by_cases hgt : s.val > m * 2 ^ r
        · rw [ih0 s.val hgt, alg_zero_mul hA]
        · have hgt2 : (m + 1) * 2 ^ r - s.val > 2 ^ r := by omega
          rw [hu0 _ hgt2, hA.mul_zero]
    · intro j hj
      simp only [powAlg]
      rw [hA.d_mul]
      have hz : ∀ s : Fin (j + 1), A.mul (A.d s.val (powAlg A u m)) (A.d (j - s.val) u) = A.zero := by
        intro s
        by_cases hgt : s.val > m * 2 ^ r
        · rw [ih0 s.val hgt, alg_zero_mul hA]
        · have hgt2 : j - s.val > 2 ^ r := by omega
          rw [hu0 _ hgt2, hA.mul_zero]
      rw [sumFinAlg_congr hz, sumFinAlg_zero hA]

private theorem d_mul_bound {A : F2AlgData} (hA : IsF2ComoduleAlg A) {a b : A.R} {Na Nb : Nat}
    (ha : ∀ j > Na, A.d j a = A.zero) (hb : ∀ j > Nb, A.d j b = A.zero) :
    ∀ j > Na + Nb, A.d j (A.mul a b) = A.zero := by
  intro j hj
  rw [hA.d_mul]
  have hz : ∀ s : Fin (j + 1), A.mul (A.d s.val a) (A.d (j - s.val) b) = A.zero := by
    intro s
    by_cases hs : s.val > Na
    · rw [ha s.val hs, alg_zero_mul hA]
    · rw [hb (j - s.val) (by omega), hA.mul_zero]
  rw [sumFinAlg_congr hz, sumFinAlg_zero hA]

private theorem d_mul_top {A : F2AlgData} (hA : IsF2ComoduleAlg A) {a b : A.R} {Na Nb : Nat}
    (ha : ∀ j > Na, A.d j a = A.zero) (hb : ∀ j > Nb, A.d j b = A.zero) :
    A.d (Na + Nb) (A.mul a b) = A.mul (A.d Na a) (A.d Nb b) := by
  rw [hA.d_mul]
  rw [sumFinAlg_single hA ⟨Na, by omega⟩]
  · have : Na + Nb - Na = Nb := by omega
    rw [this]
  · intro s hs
    have hne : s.val ≠ Na := fun hv => hs (Fin.ext hv)
    by_cases hgt : s.val > Na
    · rw [ha s.val hgt, alg_zero_mul hA]
    · rw [hb (Na + Nb - s.val) (by omega), hA.mul_zero]

private theorem part2b_existence_aux {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero) :
    ∀ (N : Nat) (a : A.R), (∀ j > N, A.d j a = A.zero) → HasFinBExpansion A r u a := by
  refine strong_ind (P := fun N => ∀ a : A.R, (∀ j > N, A.d j a = A.zero) → HasFinBExpansion A r u a) ?_
  intro N ih a ha
  by_cases hlt : N < 2 ^ r
  · refine ⟨1, fun _ => a, ?_, ?_⟩
    · intro _ j hj; exact ha j (by omega)
    · simp [sumFinAlg, powAlg, alg_zero_add hA, hA.mul_one]
  · have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
    let M := N / 2 ^ r
    let j0 := N % 2 ^ r
    have hN : N = M * 2 ^ r + j0 := by
      have := Nat.div_add_mod N (2 ^ r)
      rw [Nat.mul_comm] at this
      exact this.symm
    have hj0 : j0 < 2 ^ r := Nat.mod_lt N hpow_pos
    let b := A.d (M * 2 ^ r) a
    have hb_deg : ∀ j > j0, A.d j b = A.zero := by
      intro j hj
      dsimp only [b]
      rw [hA.d_coassoc, ha (M * 2 ^ r + j) (by omega)]
      split <;> rfl
    have hb_inB : InB A r b := fun j hj => hb_deg j (by omega)
    have hb_top : A.d j0 b = A.d N a := by
      dsimp only [b]
      rw [hA.d_coassoc, chooseMod2_block_self r M j0 hj0, ← hN]
      rfl
    rcases powAlg_u_coact hA r u hu1 hu0 M with ⟨huM1, huM0⟩
    let a' := A.add a (A.mul b (powAlg A u M))
    have ha'_bound : ∀ j > N - 1, A.d j a' = A.zero := by
      intro j hj
      dsimp only [a']
      rw [hA.d_add]
      by_cases hjeq : j = N
      · rw [hjeq]
        have htop : A.d N (A.mul b (powAlg A u M)) = A.d N a := by
          have hN' : N = j0 + M * 2 ^ r := by omega
          rw [hN', d_mul_top hA hb_deg huM0, ← hN', hb_top, huM1, hA.mul_one]
        rw [htop, hA.add_self]
      · have hjgt : j > N := by omega
        rw [ha j hjgt, d_mul_bound hA hb_deg huM0 j (by omega), hA.add_zero]
    have hltN : N - 1 < N := by omega
    rcases ih (N - 1) hltN a' ha'_bound with ⟨K, f, hfB, ha'eq⟩
    let K' := max K (M + 1)
    refine ⟨K', fun k => A.add (if hk : k.val < K then f ⟨k.val, hk⟩ else A.zero)
                               (if k.val = M then b else A.zero), ?_, ?_⟩
    · intro k
      apply (part2a_B_closed A r hA).2.1
      · split
        · exact hfB _
        · exact (part2a_B_closed A r hA).1
      · split
        · exact hb_inB
        · exact (part2a_B_closed A r hA).1
    · have hsplit :
          sumFinAlg A K' (fun k => A.mul (A.add (if hk : k.val < K then f ⟨k.val, hk⟩ else A.zero)
                                                (if k.val = M then b else A.zero)) (powAlg A u k.val)) =
          A.add
            (sumFinAlg A K' (fun k => A.mul (if hk : k.val < K then f ⟨k.val, hk⟩ else A.zero) (powAlg A u k.val)))
            (sumFinAlg A K' (fun k => A.mul (if k.val = M then b else A.zero) (powAlg A u k.val))) := by
        rw [← sumFinAlg_add hA]
        apply sumFinAlg_congr; intro k; exact alg_add_mul hA _ _ _
      rw [hsplit]
      have hpart1 :
          sumFinAlg A K' (fun k => A.mul (if hk : k.val < K then f ⟨k.val, hk⟩ else A.zero) (powAlg A u k.val)) =
          sumFinAlg A K (fun k => A.mul (f k) (powAlg A u k.val)) := by
        have hge : K' ≥ K := Nat.le_max_left K (M + 1)
        have hpad : ∀ (n1 n2 : Nat) (hn : n1 ≤ n2) (g : Fin n1 → A.R),
            sumFinAlg A n2 (fun k => if hk : k.val < n1 then g ⟨k.val, hk⟩ else A.zero) =
            sumFinAlg A n1 g := by
          intro n1 n2 hn g
          induction n2 with
          | zero =>
            have : n1 = 0 := by omega
            subst this; rfl
          | succ n2 ih2 =>
            by_cases hlt2 : n1 ≤ n2
            · simp only [sumFinAlg]
              have hnot : ¬ (n2 < n1) := by omega
              rw [dif_neg hnot, hA.add_zero]
              exact ih2 hlt2
            · have heq : n1 = n2 + 1 := by omega
              subst heq
              apply sumFinAlg_congr; intro k; simp [k.isLt]
        have hrew :
            sumFinAlg A K' (fun k => A.mul (if hk : k.val < K then f ⟨k.val, hk⟩ else A.zero) (powAlg A u k.val)) =
            sumFinAlg A K' (fun k => if hk : k.val < K then A.mul (f ⟨k.val, hk⟩) (powAlg A u k.val) else A.zero) := by
          apply sumFinAlg_congr; intro k
          by_cases hk : k.val < K
          · simp [hk]
          · simp [hk, alg_zero_mul hA]
        rw [hrew, hpad K K' hge (fun k => A.mul (f k) (powAlg A u k.val))]
      have hpart2 :
          sumFinAlg A K' (fun k => A.mul (if k.val = M then b else A.zero) (powAlg A u k.val)) =
          A.mul b (powAlg A u M) := by
        have hMlt : M < K' := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_max_right K (M + 1))
        rw [sumFinAlg_single hA ⟨M, hMlt⟩]
        · simp
        · intro k hk
          have : k.val ≠ M := fun hv => hk (Fin.ext hv)
          simp [this, alg_zero_mul hA]
      rw [hpart1, hpart2, ← ha'eq]
      dsimp only [a']
      rw [hA.add_assoc, hA.add_self, hA.add_zero]

private theorem part2b_existence (A : F2AlgData) (r : Nat) (u : A.R)
    (hA : IsF2ComoduleAlg A) (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero)
    (a : A.R) : HasFinBExpansion A r u a := by
  rcases hA.d_fin a with ⟨N, hN⟩
  exact part2b_existence_aux hA r u hu1 hu0 N a hN

private theorem part2c_uniqueness (A : F2AlgData) (r : Nat) (u : A.R)
    (hA : IsF2ComoduleAlg A) (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero) :
    ∀ (M : Nat) (b : Fin M → A.R),
    (∀ m : Fin M, InB A r (b m)) →
    sumFinAlg A M (fun m => A.mul (b m) (powAlg A u m.val)) = A.zero →
    ∀ m : Fin M, b m = A.zero
  | 0, _, _, _, m => Fin.elim0 m
  | M + 1, b, hbB, hsum, m => by
    have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
    -- First show b M = 0 by downward induction on j < 2^r
    have hd_bM : ∀ (k : Nat), k < 2 ^ r → A.d (2 ^ r - 1 - k) (b ⟨M, Nat.lt_succ_self M⟩) = A.zero := by
      refine strong_ind (P := fun k => k < 2 ^ r → A.d (2 ^ r - 1 - k) (b ⟨M, Nat.lt_succ_self M⟩) = A.zero) ?_
      intro k ihk hk
      let j := 2 ^ r - 1 - k
      have hjlt : j < 2 ^ r := by omega
      have happ := congrArg (A.d (M * 2 ^ r + j)) hsum
      rw [alg_d_zero_val hA, sumFinAlg_d hA] at happ
      simp only [sumFinAlg] at happ
      have hprev : sumFinAlg A M (fun i => A.d (M * 2 ^ r + j) (A.mul (b i.castSucc) (powAlg A u i.castSucc.val))) = A.zero := by
        have hz : ∀ i : Fin M, A.d (M * 2 ^ r + j) (A.mul (b i.castSucc) (powAlg A u i.castSucc.val)) = A.zero := by
          intro i
          have hbi : ∀ t > 2 ^ r - 1, A.d t (b i.castSucc) = A.zero := fun t ht => hbB i.castSucc t (by omega)
          have hui := (powAlg_u_coact hA r u hu1 hu0 i.val).2
          have hgt : M * 2 ^ r + j > (2 ^ r - 1) + i.val * 2 ^ r := by
            have hle : (i.val + 1) * 2 ^ r ≤ M * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) (by omega)
            rw [Nat.succ_mul] at hle
            omega
          exact d_mul_bound hA hbi hui (M * 2 ^ r + j) hgt
        rw [sumFinAlg_congr hz, sumFinAlg_zero hA]
      rw [hprev, alg_zero_add hA] at happ
      -- Now evaluate A.d (M * 2^r + j) (b M * u^M)
      have hbi_deg : ∀ s > j, A.d s (b ⟨M, Nat.lt_succ_self M⟩) = A.zero := by
        intro s hs
        by_cases hge : s ≥ 2 ^ r
        · exact hbB ⟨M, Nat.lt_succ_self M⟩ s hge
        · have hk' : 2 ^ r - 1 - s < k := by omega
          have heq : 2 ^ r - 1 - (2 ^ r - 1 - s) = s := by omega
          have hres := ihk (2 ^ r - 1 - s) hk' (by omega)
          rw [heq] at hres
          exact hres
      rcases powAlg_u_coact hA r u hu1 hu0 M with ⟨huM1, huM0⟩
      have htop : A.d (M * 2 ^ r + j) (A.mul (b ⟨M, Nat.lt_succ_self M⟩) (powAlg A u M)) =
                  A.d j (b ⟨M, Nat.lt_succ_self M⟩) := by
        have hcomm : M * 2 ^ r + j = j + M * 2 ^ r := Nat.add_comm _ _
        rw [hcomm, d_mul_top hA hbi_deg huM0, huM1, hA.mul_one]
      rw [htop] at happ
      exact happ
    have hbM : b ⟨M, Nat.lt_succ_self M⟩ = A.zero := by
      have h0 := hd_bM (2 ^ r - 1) (by omega)
      have hz : 2 ^ r - 1 - (2 ^ r - 1) = 0 := Nat.sub_self _
      rw [hz, hA.d_zero] at h0
      exact h0
    by_cases hm : m = ⟨M, Nat.lt_succ_self M⟩
    · subst hm; exact hbM
    · have hmlt : m.val < M := by
        have hne : m.val ≠ M := fun hv => hm (Fin.ext hv)
        have := m.isLt; omega
      simp only [sumFinAlg] at hsum
      rw [hbM, alg_zero_mul hA, hA.add_zero] at hsum
      have ih := part2c_uniqueness A r u hA hu1 hu0 M (fun i => b i.castSucc) (fun i => hbB i.castSucc) hsum ⟨m.val, hmlt⟩
      exact ih

-- ============================================================================
-- Section 5: Part 3 - Toda's Cochain Complex (E_1, d) & Cohomology Isomorphism
-- ============================================================================

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: rest => if x ≤ a then x :: a :: rest else a :: insertSorted x rest

private def weightHigh (r : Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => (if i ≥ r then 2 ^ i else 0) + weightHigh r rest

private def allHighGe (r bound : Nat) : List Nat → Bool
  | [] => true
  | i :: rest => (if i ≥ r then decide (bound ≤ i) else true) && allHighGe r bound rest

/-- Least significant 1-bit index of a positive Nat (0 if n = 0). -/
private def lsb : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 0 else lsb ((n + 1) / 2) + 1
termination_by n => n

private theorem lsb_spec : ∀ m : Nat, m > 0 →
    chooseMod2 m (2 ^ lsb m) = true ∧ ∀ s < lsb m, chooseMod2 m (2 ^ s) = false := by
  refine strong_ind (P := fun m => m > 0 → chooseMod2 m (2 ^ lsb m) = true ∧ ∀ s < lsb m, chooseMod2 m (2 ^ s) = false) ?_
  intro m ih hm
  cases m with
  | zero => omega
  | succ m' =>
    by_cases hodd : (m' + 1) % 2 = 1
    · have hlsb : lsb (m' + 1) = 0 := by unfold lsb; simp [hodd]
      rw [hlsb]
      refine ⟨?_, fun s hs => by omega⟩
      have h1 : m' + 1 = 2 * ((m' + 1) / 2) + 1 := by omega
      rw [h1, Nat.pow_zero]
      have := chooseMod2_odd_odd ((m' + 1) / 2) 0
      simpa [chooseMod2] using this
    · have heven : (m' + 1) % 2 = 0 := by omega
      have hlsb : lsb (m' + 1) = lsb ((m' + 1) / 2) + 1 := by rw [lsb]; simp [hodd]
      rw [hlsb]
      have hhalf_pos : (m' + 1) / 2 > 0 := by omega
      have hhalf_lt : (m' + 1) / 2 < m' + 1 := by omega
      rcases ih ((m' + 1) / 2) hhalf_lt hhalf_pos with ⟨ih1, ih0⟩
      have h2 : m' + 1 = 2 * ((m' + 1) / 2) := by omega
      constructor
      · have hp : 2 ^ (lsb ((m' + 1) / 2) + 1) = 2 * 2 ^ lsb ((m' + 1) / 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hrew : chooseMod2 (m' + 1) (2 * 2 ^ lsb ((m' + 1) / 2)) =
            chooseMod2 (2 * ((m' + 1) / 2)) (2 * 2 ^ lsb ((m' + 1) / 2)) := by rw [← h2]
        rw [hp, hrew, chooseMod2_even_even]
        exact ih1
      · intro s hs
        cases s with
        | zero =>
          rw [h2, Nat.pow_zero]
          exact chooseMod2_even_odd ((m' + 1) / 2) 0
        | succ s' =>
          have hp : 2 ^ (s' + 1) = 2 * 2 ^ s' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [h2, hp, chooseMod2_even_even]
          exact ih0 s' (by omega)

private theorem pow2_le_of_chooseMod2 : ∀ (m s : Nat), chooseMod2 m (2 ^ s) = true → 2 ^ s ≤ m := by
  intro m s h
  by_cases hlt : m < 2 ^ s
  · rw [chooseMod2_gt m (2 ^ s) hlt] at h; cases h
  · omega

private theorem chooseMod2_add_pow2_eq : ∀ (s m : Nat),
    chooseMod2 (m + 2 ^ s) (2 ^ s) = !(chooseMod2 m (2 ^ s))
  | 0, m => by
    rw [Nat.pow_zero]
    rw [lucas_mod2 (m + 1) 1, lucas_mod2 m 1]
    have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h with h | h
    · have h1 : (m + 1) % 2 = 1 := by omega
      simp [h, h1, chooseMod2]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [h, h1, chooseMod2]
  | s + 1, m => by
    rw [lucas_mod2 (m + 2 ^ (s + 1)) (2 ^ (s + 1)), lucas_mod2 m (2 ^ (s + 1))]
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd1 : (m + 2 ^ (s + 1)) / 2 = m / 2 + 2 ^ s := by rw [hp]; omega
    have hd2 : 2 ^ (s + 1) / 2 = 2 ^ s := by rw [hp]; omega
    have hm2 : 2 ^ (s + 1) % 2 = 0 := by rw [hp]; omega
    rw [hd1, hd2, hm2]
    simp only [chooseMod2, Bool.and_true]
    exact chooseMod2_add_pow2_eq s (m / 2)

private theorem chooseMod2_add_pow2_other : ∀ (s t m : Nat),
    chooseMod2 m (2 ^ s) = false → s ≠ t →
    chooseMod2 (m + 2 ^ s) (2 ^ t) = chooseMod2 m (2 ^ t)
  | 0, 0, _, _, hne => absurd rfl hne
  | 0, t + 1, m, h0, _ => by
    rw [Nat.pow_zero] at h0 ⊢
    rw [lucas_mod2 m 1] at h0
    have hm : m % 2 = 0 := by
      have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases h with h | h
      · exact h
      · rw [h] at h0; simp [chooseMod2] at h0
    have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [lucas_mod2 (m + 1) (2 ^ (t + 1)), lucas_mod2 m (2 ^ (t + 1))]
    have hd1 : (m + 1) / 2 = m / 2 := by omega
    have hm2 : 2 ^ (t + 1) % 2 = 0 := by rw [hp]; omega
    rw [hd1, hm2]
    simp [chooseMod2]
  | s + 1, 0, m, _, _ => by
    rw [Nat.pow_zero]
    rw [lucas_mod2 (m + 2 ^ (s + 1)) 1, lucas_mod2 m 1]
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hm1 : (m + 2 ^ (s + 1)) % 2 = m % 2 := by rw [hp]; omega
    rw [hm1]
    simp [chooseMod2]
  | s + 1, t + 1, m, h0, hne => by
    have hps : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpt : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [lucas_mod2 m (2 ^ (s + 1))] at h0
    have hms : 2 ^ (s + 1) % 2 = 0 := by rw [hps]; omega
    have hds : 2 ^ (s + 1) / 2 = 2 ^ s := by rw [hps]; omega
    rw [hms, hds] at h0
    simp only [chooseMod2, Bool.and_true] at h0
    rw [lucas_mod2 (m + 2 ^ (s + 1)) (2 ^ (t + 1)), lucas_mod2 m (2 ^ (t + 1))]
    have hmt : 2 ^ (t + 1) % 2 = 0 := by rw [hpt]; omega
    have hdt : 2 ^ (t + 1) / 2 = 2 ^ t := by rw [hpt]; omega
    have hdm : (m + 2 ^ (s + 1)) / 2 = m / 2 + 2 ^ s := by rw [hps]; omega
    rw [hmt, hdt, hdm]
    simp only [chooseMod2, Bool.and_true]
    exact chooseMod2_add_pow2_other s t (m / 2) h0 (by omega)

private theorem lsb_eq_of_spec (m s : Nat) (hm : m > 0)
    (h1 : chooseMod2 m (2 ^ s) = true) (h0 : ∀ t < s, chooseMod2 m (2 ^ t) = false) :
    lsb m = s := by
  rcases lsb_spec m hm with ⟨hl1, hl0⟩
  by_cases hlt : lsb m < s
  · rw [h0 (lsb m) hlt] at hl1; cases hl1
  · by_cases hgt : s < lsb m
    · rw [hl0 s hgt] at h1; cases h1
    · omega

private theorem chooseMod2_sub_pow2_other (s0 s m : Nat)
    (h1 : chooseMod2 m (2 ^ s0) = true) (hne : s0 ≠ s) :
    chooseMod2 (m - 2 ^ s0) (2 ^ s) = chooseMod2 m (2 ^ s) := by
  have hle : 2 ^ s0 ≤ m := pow2_le_of_chooseMod2 m s0 h1
  have h0 : chooseMod2 (m - 2 ^ s0) (2 ^ s0) = false := by
    have heq := chooseMod2_add_pow2_eq s0 (m - 2 ^ s0)
    rw [Nat.sub_add_cancel hle, h1] at heq
    cases hc : chooseMod2 (m - 2 ^ s0) (2 ^ s0)
    · rfl
    · rw [hc] at heq; cases heq
  have h := chooseMod2_add_pow2_other s0 s (m - 2 ^ s0) h0 hne
  rw [Nat.sub_add_cancel hle] at h
  exact h.symm

-- List helpers for E1

private theorem sumListAlg_congr {A : F2AlgData} :
    ∀ {l : List Nat} {f g : Nat → A.R},
    (∀ x ∈ l, f x = g x) → sumListAlg A l f = sumListAlg A l g
  | [], _, _, _ => rfl
  | a :: rest, f, g, h => by
    simp only [sumListAlg]
    rw [h a (List.Mem.head rest), sumListAlg_congr (fun x hx => h x (List.Mem.tail a hx))]

private theorem sumListAlg_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ {l : List Nat} {f : Nat → A.R},
    (∀ x ∈ l, f x = A.zero) → sumListAlg A l f = A.zero
  | [], _, _ => rfl
  | a :: rest, f, h => by
    simp only [sumListAlg]
    rw [h a (List.Mem.head rest), sumListAlg_zero hA (fun x hx => h x (List.Mem.tail a hx)), hA.add_zero]

private theorem sumListAlg_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (l : List Nat) (f g : Nat → A.R),
    sumListAlg A l (fun x => A.add (f x) (g x)) = A.add (sumListAlg A l f) (sumListAlg A l g)
  | [], _, _ => (hA.add_zero A.zero).symm
  | a :: rest, f, g => by
    simp only [sumListAlg]
    rw [sumListAlg_add hA rest f g]
    rw [hA.add_assoc, ← hA.add_assoc (g a), hA.add_comm (g a) (sumListAlg A rest f),
        hA.add_assoc (sumListAlg A rest f), ← hA.add_assoc]

private theorem sumListAlg_d {A : F2AlgData} (hA : IsF2ComoduleAlg A) (j : Nat) :
    ∀ (l : List Nat) (f : Nat → A.R),
    A.d j (sumListAlg A l f) = sumListAlg A l (fun x => A.d j (f x))
  | [], _ => alg_d_zero_val hA j
  | a :: rest, f => by
    simp only [sumListAlg]
    rw [hA.d_add, sumListAlg_d hA j rest f]

private theorem mem_dedupNat : ∀ (l : List Nat) (x : Nat), x ∈ dedupNat l ↔ x ∈ l
  | [], _ => by simp [dedupNat]
  | a :: rest, x => by
    simp only [dedupNat]
    by_cases hc : (dedupNat rest).contains a = true
    · simp only [hc, if_true]
      have ha_in : a ∈ rest := (mem_dedupNat rest a).mp (List.contains_iff_mem.mp hc)
      rw [mem_dedupNat rest x]
      constructor
      · intro hx; exact List.Mem.tail a hx
      · intro hx; cases hx with
        | head => exact ha_in
        | tail _ h => exact h
    · have hcf : (dedupNat rest).contains a = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_dedupNat rest x]

private theorem nodup_dedupNat : ∀ l : List Nat, List.Nodup (dedupNat l)
  | [] => List.nodup_nil
  | a :: rest => by
    simp only [dedupNat]
    by_cases hc : (dedupNat rest).contains a = true
    · simp only [hc, if_true]; exact nodup_dedupNat rest
    · have hcf : (dedupNat rest).contains a = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hnot : a ∉ dedupNat rest := fun h => hc (List.contains_iff_mem.mpr h)
      exact List.nodup_cons.mpr ⟨hnot, nodup_dedupNat rest⟩

private theorem sumListAlg_eraseFirst {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (l : List Nat) (x : Nat) (f : Nat → A.R),
    x ∈ l → sumListAlg A l f = A.add (f x) (sumListAlg A (eraseFirstNat x l) f)
  | [], _, _, hx => by cases hx
  | a :: rest, x, f, hx => by
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · subst hax; simp [sumListAlg]
    · simp only [if_neg hax, sumListAlg]
      have hxr : x ∈ rest := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      rw [sumListAlg_eraseFirst hA rest x f hxr, ← hA.add_assoc, hA.add_comm (f a) (f x), hA.add_assoc]

private theorem mem_eraseFirstNat_of_ne : ∀ (l : List Nat) (x y : Nat),
    y ≠ x → (y ∈ eraseFirstNat x l ↔ y ∈ l)
  | [], _, _, _ => by simp [eraseFirstNat]
  | a :: rest, x, y, hne => by
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · subst hax
      simp only [List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | h
        · exact absurd rfl hne
        · exact h
    · simp only [if_neg hax, List.mem_cons]
      rw [mem_eraseFirstNat_of_ne rest x y hne]

private theorem not_mem_eraseFirstNat_of_nodup : ∀ {l : List Nat} {x : Nat},
    List.Nodup l → x ∉ eraseFirstNat x l
  | [], _, _ => by simp [eraseFirstNat]
  | a :: rest, x, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hndr⟩
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · subst hax; simp [ha]
    · simp only [if_neg hax, List.mem_cons, not_or]
      exact ⟨fun h => hax h.symm, not_mem_eraseFirstNat_of_nodup hndr⟩

private theorem nodup_eraseFirstNat : ∀ {l : List Nat} (x : Nat),
    List.Nodup l → List.Nodup (eraseFirstNat x l)
  | [], _, _ => List.nodup_nil
  | a :: rest, x, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hndr⟩
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · simp [hax, hndr]
    · simp only [if_neg hax]
      refine List.nodup_cons.mpr ⟨?_, nodup_eraseFirstNat x hndr⟩
      intro hmem
      exact ha ((mem_eraseFirstNat_of_ne rest x a hax).mp hmem)

private theorem sumListAlg_nodup_equiv {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (l1 l2 : List Nat) (f : Nat → A.R),
    List.Nodup l1 → List.Nodup l2 → (∀ x, x ∈ l1 ↔ x ∈ l2) →
    sumListAlg A l1 f = sumListAlg A l2 f
  | [], l2, _, _, _, heq => by
    cases l2 with
    | nil => rfl
    | cons b _ =>
      have := (heq b).mpr (List.Mem.head _)
      cases this
  | a :: rest, l2, f, hnd1, hnd2, heq => by
    rcases List.nodup_cons.mp hnd1 with ⟨ha, hndr1⟩
    have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head rest)
    rw [sumListAlg_eraseFirst hA l2 a f ha2]
    simp only [sumListAlg]
    congr 1
    apply sumListAlg_nodup_equiv hA rest (eraseFirstNat a l2) f hndr1 (nodup_eraseFirstNat a hnd2)
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp [ha, not_mem_eraseFirstNat_of_nodup hnd2]
    · rw [mem_eraseFirstNat_of_ne l2 a x hxa]
      have hx := heq x
      simp only [List.mem_cons, hxa, false_or] at hx
      exact hx

private theorem sumListAlg_single {A : F2AlgData} (hA : IsF2ComoduleAlg A)
    {l : List Nat} {x : Nat} {f : Nat → A.R}
    (hnd : List.Nodup l) (hx : x ∈ l) (h0 : ∀ y ∈ l, y ≠ x → f y = A.zero) :
    sumListAlg A l f = f x := by
  rw [sumListAlg_eraseFirst hA l x f hx]
  have hz : sumListAlg A (eraseFirstNat x l) f = A.zero := by
    apply sumListAlg_zero hA
    intro y hy
    have hne : y ≠ x := fun h => by subst h; exact not_mem_eraseFirstNat_of_nodup hnd hy
    exact h0 y ((mem_eraseFirstNat_of_ne l x y hne).mp hy) hne
  rw [hz, hA.add_zero]

private theorem sumListAlg_symm_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) :
    ∀ (l : List Nat) (F : Nat → Nat → A.R),
    (∀ x ∈ l, ∀ y ∈ l, F x y = F y x) → (∀ x ∈ l, F x x = A.zero) →
    sumListAlg A l (fun x => sumListAlg A l (fun y => F x y)) = A.zero
  | [], _, _, _ => rfl
  | a :: rest, F, hsym, hdiag => by
    simp only [sumListAlg]
    rw [hdiag a (List.Mem.head rest), alg_zero_add hA]
    rw [sumListAlg_add hA rest (fun x => F x a) (fun x => sumListAlg A rest (fun y => F x y))]
    have h1 : sumListAlg A rest (fun x => F x a) = sumListAlg A rest (fun y => F a y) :=
      sumListAlg_congr (fun x hx => hsym x (List.Mem.tail a hx) a (List.Mem.head rest))
    have h2 : sumListAlg A rest (fun x => sumListAlg A rest (fun y => F x y)) = A.zero :=
      sumListAlg_symm_zero hA rest F
        (fun x hx y hy => hsym x (List.Mem.tail a hx) y (List.Mem.tail a hy))
        (fun x hx => hdiag x (List.Mem.tail a hx))
    rw [h1, h2, hA.add_zero, hA.add_self]

-- Sorted list helpers

private theorem isSortedBool_cons_iff (a : Nat) (rest : List Nat) :
    isSortedBool (a :: rest) = true ↔ (∀ b ∈ rest, a ≤ b) ∧ isSortedBool rest = true := by
  induction rest generalizing a with
  | nil => simp [isSortedBool]
  | cons b bs ih =>
    simp only [isSortedBool, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hab, hbs⟩
      rcases (ih b).mp hbs with ⟨hb_le, _⟩
      refine ⟨?_, hbs⟩
      intro c hc
      cases hc with
      | head => exact hab
      | tail _ hc' => exact Nat.le_trans hab (hb_le c hc')
    · intro ⟨hall, hbs⟩
      exact ⟨hall b (List.Mem.head bs), hbs⟩

private theorem mem_eraseFirstNat_imp : ∀ {l : List Nat} {x y : Nat},
    y ∈ eraseFirstNat x l → y ∈ l
  | [], _, _, hy => by cases hy
  | a :: rest, x, y, hy => by
    simp only [eraseFirstNat] at hy
    by_cases hax : a = x
    · rw [if_pos hax] at hy; exact List.Mem.tail a hy
    · rw [if_neg hax] at hy
      cases hy with
      | head => exact List.Mem.head rest
      | tail _ h => exact List.Mem.tail a (mem_eraseFirstNat_imp h)

private theorem isSortedBool_eraseFirstNat : ∀ (x : Nat) (l : List Nat),
    isSortedBool l = true → isSortedBool (eraseFirstNat x l) = true
  | _, [], _ => rfl
  | x, a :: rest, h => by
    rcases (isSortedBool_cons_iff a rest).mp h with ⟨hle, hrest⟩
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · simp [hax, hrest]
    · simp only [if_neg hax]
      exact (isSortedBool_cons_iff a (eraseFirstNat x rest)).mpr
        ⟨fun b hb => hle b (mem_eraseFirstNat_imp hb), isSortedBool_eraseFirstNat x rest hrest⟩

private theorem mem_insertSorted : ∀ (x y : Nat) (l : List Nat),
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l
  | x, y, [] => by simp [insertSorted]
  | x, y, a :: rest => by
    simp only [insertSorted]
    by_cases hxa : x ≤ a
    · simp [hxa]
    · simp only [if_neg hxa, List.mem_cons, mem_insertSorted x y rest]
      constructor
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem isSortedBool_insertSorted : ∀ (x : Nat) (l : List Nat),
    isSortedBool l = true → isSortedBool (insertSorted x l) = true
  | x, [], _ => rfl
  | x, a :: rest, h => by
    rcases (isSortedBool_cons_iff a rest).mp h with ⟨hle, hrest⟩
    simp only [insertSorted]
    by_cases hxa : x ≤ a
    · simp only [if_pos hxa]
      exact (isSortedBool_cons_iff x (a :: rest)).mpr
        ⟨fun b hb => by cases hb with
          | head => exact hxa
          | tail _ h' => exact Nat.le_trans hxa (hle b h'), h⟩
    · simp only [if_neg hxa]
      exact (isSortedBool_cons_iff a (insertSorted x rest)).mpr
        ⟨fun b hb => by
          rcases (mem_insertSorted x b rest).mp hb with rfl | hb'
          · omega
          · exact hle b hb', isSortedBool_insertSorted x rest hrest⟩

private theorem eraseFirstNat_insertSorted : ∀ (x : Nat) (l : List Nat),
    eraseFirstNat x (insertSorted x l) = l
  | x, [] => by simp [insertSorted, eraseFirstNat]
  | x, a :: rest => by
    simp only [insertSorted]
    by_cases hxa : x ≤ a
    · simp [hxa, eraseFirstNat]
    · have hne : a ≠ x := by omega
      simp [hxa, eraseFirstNat, hne, eraseFirstNat_insertSorted x rest]

private theorem insertSorted_eraseFirstNat : ∀ (x : Nat) (l : List Nat),
    isSortedBool l = true → x ∈ l → insertSorted x (eraseFirstNat x l) = l
  | _, [], _, hx => by cases hx
  | x, a :: rest, h, hx => by
    rcases (isSortedBool_cons_iff a rest).mp h with ⟨hle, hrest⟩
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · subst hax
      cases rest with
      | nil => simp [insertSorted]
      | cons b bs =>
        have hab : a ≤ b := hle b (List.Mem.head bs)
        simp [insertSorted, hab]
    · simp only [if_neg hax]
      have hxr : x ∈ rest := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      have hax_lt : a < x := by have := hle x hxr; omega
      have hnot : ¬ (x ≤ a) := by omega
      simp [insertSorted, hnot, insertSorted_eraseFirstNat x rest hrest hxr]

private theorem eraseFirstNat_comm : ∀ (x y : Nat) (l : List Nat),
    eraseFirstNat x (eraseFirstNat y l) = eraseFirstNat y (eraseFirstNat x l)
  | _, _, [] => rfl
  | x, y, a :: rest => by
    by_cases hax : a = x <;> by_cases hay : a = y
    · subst hax; subst hay; simp [eraseFirstNat]
    · subst hax; simp [eraseFirstNat, hay]
    · subst hay; simp [eraseFirstNat, hax]
    · simp [eraseFirstNat, hax, hay, eraseFirstNat_comm x y rest]

private theorem eraseFirstNat_insertSorted_ne : ∀ (x y : Nat) (l : List Nat),
    isSortedBool l = true → x ≠ y →
    eraseFirstNat x (insertSorted y l) = insertSorted y (eraseFirstNat x l)
  | x, y, [], _, hne => by simp [insertSorted, eraseFirstNat, hne.symm]
  | x, y, a :: rest, h, hne => by
    rcases (isSortedBool_cons_iff a rest).mp h with ⟨hle, hrest⟩
    simp only [insertSorted, eraseFirstNat]
    by_cases hya : y ≤ a
    · by_cases hax : a = x
      · subst hax
        simp only [if_pos hya, eraseFirstNat, if_neg hne.symm]
        cases rest with
        | nil => rfl
        | cons b bs =>
          have hyb : y ≤ b := Nat.le_trans hya (hle b (List.Mem.head bs))
          simp [insertSorted, hyb]
      · simp [hya, hax, eraseFirstNat, insertSorted, hne.symm]
    · by_cases hax : a = x
      · subst hax; simp [hya, eraseFirstNat]
      · simp [hya, hax, eraseFirstNat, insertSorted, eraseFirstNat_insertSorted_ne x y rest hrest hne]

private theorem weightHigh_insertSorted (r x : Nat) : ∀ l : List Nat,
    weightHigh r (insertSorted x l) = (if x ≥ r then 2 ^ x else 0) + weightHigh r l
  | [] => by simp [insertSorted, weightHigh]
  | a :: rest => by
    simp only [insertSorted]
    by_cases hxa : x ≤ a
    · simp [hxa, weightHigh]
    · simp only [if_neg hxa, weightHigh, weightHigh_insertSorted r x rest]
      omega

private theorem weightHigh_eraseFirstNat (r x : Nat) : ∀ l : List Nat, x ∈ l →
    weightHigh r (eraseFirstNat x l) + (if x ≥ r then 2 ^ x else 0) = weightHigh r l
  | [], hx => by cases hx
  | a :: rest, hx => by
    simp only [eraseFirstNat]
    by_cases hax : a = x
    · subst hax; simp [weightHigh]; omega
    · simp only [if_neg hax, weightHigh]
      have hxr : x ∈ rest := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      have ih := weightHigh_eraseFirstNat r x rest hxr
      omega

private theorem weightHigh_zero_iff (r : Nat) : ∀ l : List Nat,
    weightHigh r l = 0 ↔ ∀ i ∈ l, i < r
  | [] => by simp [weightHigh]
  | a :: rest => by
    simp only [weightHigh, List.mem_cons]
    have hpos : 2 ^ a > 0 := Nat.two_pow_pos a
    constructor
    · intro h i hi
      rcases hi with rfl | hi'
      · by_cases har : i ≥ r
        · rw [if_pos har] at h; omega
        · omega
      · have hw0 : weightHigh r rest = 0 := by omega
        exact (weightHigh_zero_iff r rest).mp hw0 i hi'
    · intro hall
      have ha : ¬ (a ≥ r) := by have := hall a (Or.inl rfl); omega
      have hrest : weightHigh r rest = 0 := (weightHigh_zero_iff r rest).mpr (fun i hi => hall i (Or.inr hi))
      simp [ha, hrest]

private theorem allHighGe_iff (r b : Nat) : ∀ l : List Nat,
    allHighGe r b l = true ↔ ∀ i ∈ l, i ≥ r → b ≤ i
  | [] => by simp [allHighGe]
  | a :: rest => by
    simp only [allHighGe, Bool.and_eq_true, allHighGe_iff r b rest, List.mem_cons]
    constructor
    · intro ⟨ha, hrest⟩ i hi hir
      rcases hi with rfl | hi'
      · simp only [if_pos hir, decide_eq_true_eq] at ha
        exact ha
      · exact hrest i hi' hir
    · intro hall
      refine ⟨?_, fun i hi hir => hall i (Or.inr hi) hir⟩
      by_cases har : a ≥ r
      · simp only [if_pos har, decide_eq_true_eq]
        exact hall a (Or.inl rfl) har
      · simp [har]

-- WeightLe predicate and properties

private def WeightLe (A : F2AlgData) (r W : Nat) (f : E1 A) : Prop :=
  ∀ (l : List Nat) (j : Nat), j + weightHigh r l > W → A.d j (f l) = A.zero

private theorem weightLe_mono {A : F2AlgData} {r W1 W2 : Nat} {f : E1 A}
    (hle : W1 ≤ W2) (h : WeightLe A r W1 f) : WeightLe A r W2 f :=
  fun l j hj => h l j (by omega)

private theorem weightLe_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) {r W : Nat} {f g : E1 A}
    (hf : WeightLe A r W f) (hg : WeightLe A r W g) : WeightLe A r W (addE1 A f g) := by
  intro l j hj
  simp only [addE1]
  rw [hA.d_add, hf l j hj, hg l j hj, hA.add_zero]

private theorem weightLe_inCB_iff {A : F2AlgData} (hA : IsF2ComoduleAlg A) {r : Nat} {f : E1 A}
    (hfin : HasFinSupp A f) :
    WeightLe A r (2 ^ r - 1) f ↔ InCB A r f := by
  have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
  constructor
  · intro hw
    refine ⟨hfin, fun l hne => ⟨?_, ?_⟩⟩
    · have hw0 : weightHigh r l = 0 := by
        by_cases hgt : weightHigh r l > 0
        · -- Every element >= r adds >= 2^r, so weightHigh r l >= 2^r!
          have hge : ∀ ll : List Nat, weightHigh r ll > 0 → weightHigh r ll ≥ 2 ^ r := by
            intro ll; induction ll with
            | nil => simp [weightHigh]
            | cons a rest ih =>
              intro hpos
              simp only [weightHigh] at hpos ⊢
              by_cases har : a ≥ r
              · rw [if_pos har]
                have : 2 ^ a ≥ 2 ^ r := Nat.pow_le_pow_right (by omega) har
                omega
              · rw [if_neg har, Nat.zero_add] at hpos ⊢
                exact ih hpos
          have hge2 := hge l hgt
          have h0 := hw l 0 (by omega)
          rw [hA.d_zero] at h0
          exact absurd h0 hne
        · omega
      exact (weightHigh_zero_iff r l).mp hw0
    · intro j hj
      exact hw l j (by omega)
  · intro ⟨_, hcb⟩ l j hj
    by_cases hf0 : f l = A.zero
    · rw [hf0, alg_d_zero_val hA]
    · rcases hcb l hf0 with ⟨hlow, hB⟩
      have hw0 : weightHigh r l = 0 := (weightHigh_zero_iff r l).mpr hlow
      rw [hw0, Nat.add_zero] at hj
      exact hB j (by omega)

private theorem dE1_add {A : F2AlgData} (hA : IsF2ComoduleAlg A) (f g : E1 A) :
    dE1 A (addE1 A f g) = addE1 A (dE1 A f) (dE1 A g) := by
  funext l
  simp only [dE1, addE1]
  by_cases hs : isSortedBool l = true
  · simp only [hs, if_true]
    rw [← sumListAlg_add hA]
    apply sumListAlg_congr; intro i _
    exact hA.d_add (2 ^ i) _ _
  · simp [hs, hA.add_zero]

private theorem dE1_weightLe {A : F2AlgData} (hA : IsF2ComoduleAlg A) {r W : Nat} {f : E1 A}
    (hf : WeightLe A r W f) : WeightLe A r W (dE1 A f) := by
  intro l j hj
  simp only [dE1]
  by_cases hs : isSortedBool l = true
  · simp only [hs, if_true, sumListAlg_d hA]
    apply sumListAlg_zero hA
    intro i hi
    have hil : i ∈ l := (mem_dedupNat l i).mp hi
    rw [hA.d_coassoc]
    have hwh := weightHigh_eraseFirstNat r i l hil
    have hgt : 2 ^ i + j + weightHigh r (eraseFirstNat i l) > W := by
      have hpi : 2 ^ i > 0 := Nat.two_pow_pos i
      by_cases hir : i ≥ r
      · rw [if_pos hir] at hwh; omega
      · rw [if_neg hir] at hwh; omega
    rw [hf (eraseFirstNat i l) (2 ^ i + j) hgt]
    split <;> rfl
  · simp [hs, alg_d_zero_val hA]

private theorem list_global_d_bound {A : F2AlgData} (hA : IsF2ComoduleAlg A) (f : E1 A) :
    ∀ L : List (List Nat), ∃ N : Nat, ∀ l ∈ L, ∀ j > N, A.d j (f l) = A.zero
  | [] => ⟨0, fun _ h => by cases h⟩
  | l :: rest => by
    rcases hA.d_fin (f l) with ⟨N1, hN1⟩
    rcases list_global_d_bound hA f rest with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun l' hl' j hj => ?_⟩
    cases hl' with
    | head => exact hN1 j (by have := Nat.le_max_left N1 N2; omega)
    | tail _ h => exact hN2 l' h j (by have := Nat.le_max_right N1 N2; omega)

private theorem hasFinSupp_weight_bound {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat)
    {f : E1 A} (hfin : HasFinSupp A f) : ∃ W : Nat, WeightLe A r W f := by
  rcases hfin with ⟨_, L, hL⟩
  rcases list_global_d_bound hA f L with ⟨N, hN⟩
  let maxW : List (List Nat) → Nat := fun ll => ll.foldl (fun acc x => max acc (weightHigh r x)) 0
  have hmaxW : ∀ (ll : List (List Nat)) (acc : Nat) (x : List Nat),
      x ∈ ll → weightHigh r x ≤ ll.foldl (fun a y => max a (weightHigh r y)) acc := by
    intro ll
    induction ll with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
      intro acc x hx
      simp only [List.foldl]
      cases hx with
      | head =>
        have hmono : ∀ (zs : List (List Nat)) (a : Nat),
            a ≤ zs.foldl (fun b z => max b (weightHigh r z)) a := by
          intro zs; induction zs with
          | nil => intro a; exact Nat.le_refl a
          | cons z zs' ihz =>
            intro a; simp only [List.foldl]
            exact Nat.le_trans (Nat.le_max_left a (weightHigh r z)) (ihz _)
        exact Nat.le_trans (Nat.le_max_right acc (weightHigh r y)) (hmono ys _)
      | tail _ hx' => exact ih (max acc (weightHigh r y)) x hx'
  refine ⟨N + maxW L, fun l j hj => ?_⟩
  by_cases hf0 : f l = A.zero
  · rw [hf0, alg_d_zero_val hA]
  · have hl : l ∈ L := hL l hf0
    have hwl : weightHigh r l ≤ maxW L := hmaxW L 0 l hl
    exact hN l hl j (by omega)

private theorem pow2_gt_self : ∀ i : Nat, 2 ^ i > i
  | 0 => by simp
  | i + 1 => by
    have ih := pow2_gt_self i
    rw [Nat.pow_succ]
    omega

private theorem dE1_finSupp {A : F2AlgData} (hA : IsF2ComoduleAlg A)
    {f : E1 A} (hfin : HasFinSupp A f) : HasFinSupp A (dE1 A f) := by
  rcases hfin with ⟨hsort, L, hL⟩
  rcases list_global_d_bound hA f L with ⟨N, hN⟩
  constructor
  · intro l hns; simp [dE1, hns]
  · refine ⟨L.flatMap (fun l0 => (List.range (N + 1)).map (fun i => insertSorted i l0)), ?_⟩
    intro l hne
    simp only [dE1] at hne
    by_cases hs : isSortedBool l = true
    · simp only [hs, if_true] at hne
      -- There must exist some i in dedupNat l with A.d (2^i) (f (eraseFirstNat i l)) != A.zero
      have hex : ∀ (ks : List Nat), sumListAlg A ks (fun i => A.d (2 ^ i) (f (eraseFirstNat i l))) ≠ A.zero →
          ∃ i ∈ ks, A.d (2 ^ i) (f (eraseFirstNat i l)) ≠ A.zero := by
        intro ks
        induction ks with
        | nil => intro h; exact absurd rfl h
        | cons k rest ih =>
          intro h
          simp only [sumListAlg] at h
          by_cases hk : A.d (2 ^ k) (f (eraseFirstNat k l)) = A.zero
          · rw [hk, alg_zero_add hA] at h
            rcases ih h with ⟨i, hi, hni⟩
            exact ⟨i, List.Mem.tail k hi, hni⟩
          · exact ⟨k, List.Mem.head rest, hk⟩
      rcases hex (dedupNat l) hne with ⟨i, hi, hdi⟩
      have hil : i ∈ l := (mem_dedupNat l i).mp hi
      have hfne : f (eraseFirstNat i l) ≠ A.zero := by
        intro h0; rw [h0, alg_d_zero_val hA] at hdi; exact hdi rfl
      have hl0 : eraseFirstNat i l ∈ L := hL _ hfne
      have hiN : i < N + 1 := by
        by_cases hgt : i > N
        · have hpow : 2 ^ i > N := by have := pow2_gt_self i; omega
          exact absurd (hN _ hl0 (2 ^ i) hpow) hdi
        · omega
      rw [List.mem_flatMap]
      refine ⟨eraseFirstNat i l, hl0, ?_⟩
      rw [List.mem_map]
      refine ⟨i, List.mem_range.mpr hiN, insertSorted_eraseFirstNat i l hs hil⟩
    · simp [hs] at hne

private theorem dE1_sq_zero {A : F2AlgData} (hA : IsF2ComoduleAlg A) (f : E1 A) :
    dE1 A (dE1 A f) = fun _ => A.zero := by
  funext l
  simp only [dE1]
  by_cases hs : isSortedBool l = true
  · simp only [hs, if_true]
    -- Rewrite inner sum over dedupNat (eraseFirstNat i l) to a sum over dedupNat l with a guard
    let F : Nat → Nat → A.R := fun i j =>
      if i = j then A.zero
      else A.d (2 ^ i + 2 ^ j) (f (eraseFirstNat j (eraseFirstNat i l)))
    have hinner : ∀ i ∈ dedupNat l,
        A.d (2 ^ i) (if isSortedBool (eraseFirstNat i l) = true then
          sumListAlg A (dedupNat (eraseFirstNat i l)) (fun j => A.d (2 ^ j) (f (eraseFirstNat j (eraseFirstNat i l))))
          else A.zero) =
        sumListAlg A (dedupNat l) (fun j => F i j) := by
      intro i hi
      have hsi : isSortedBool (eraseFirstNat i l) = true := isSortedBool_eraseFirstNat i l hs
      simp only [hsi, if_true, sumListAlg_d hA]
      -- Each term in dedupNat (eraseFirstNat i l) has A.d (2^i) (A.d (2^j) ...) = F i j
      have hterm : ∀ j, A.d (2 ^ i) (A.d (2 ^ j) (f (eraseFirstNat j (eraseFirstNat i l)))) = F i j := by
        intro j
        rw [hA.d_coassoc, chooseMod2_pow2_add_pow2 j i]
        dsimp only [F]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          rw [decide_eq_true hji, if_pos rfl, if_neg hij, Nat.add_comm]
      rw [sumListAlg_congr (fun j _ => hterm j)]
      -- Compare dedupNat (eraseFirstNat i l) and dedupNat l: they agree on all j != i!
      by_cases hi2 : i ∈ eraseFirstNat i l
      · apply sumListAlg_nodup_equiv hA _ _ _ (nodup_dedupNat _) (nodup_dedupNat _)
        intro j
        rw [mem_dedupNat, mem_dedupNat]
        by_cases hji : j = i
        · subst hji; exact ⟨fun _ => (mem_dedupNat l j).mp hi, fun _ => hi2⟩
        · exact mem_eraseFirstNat_of_ne l i j hji
      · -- dedupNat (eraseFirstNat i l) has the exact same elements as eraseFirstNat i (dedupNat l)
        rw [sumListAlg_eraseFirst hA (dedupNat l) i (fun j => F i j) hi]
        have hdiag : F i i = A.zero := by simp [F]
        rw [hdiag, alg_zero_add hA]
        apply sumListAlg_nodup_equiv hA _ _ _ (nodup_dedupNat _) (nodup_eraseFirstNat i (nodup_dedupNat l))
        intro j
        by_cases hji : j = i
        · subst hji
          rw [mem_dedupNat]
          exact ⟨fun h => absurd h hi2, fun h => absurd h (not_mem_eraseFirstNat_of_nodup (nodup_dedupNat l))⟩
        · rw [mem_dedupNat, mem_eraseFirstNat_of_ne (dedupNat l) i j hji, mem_dedupNat]
          exact mem_eraseFirstNat_of_ne l i j hji
    rw [sumListAlg_congr hinner]
    apply sumListAlg_symm_zero hA (dedupNat l) F
    · intro x _ y _
      dsimp only [F]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp only [hxy, hyx, if_false]
        rw [Nat.add_comm (2 ^ x) (2 ^ y), eraseFirstNat_comm y x l]
    · intro x _; simp [F]
  · simp [hs]

private theorem part3b_preserves_CB {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat)
    (f : E1 A) (hf : InCB A r f) : InCB A r (dE1 A f) := by
  have hfin := dE1_finSupp hA hf.1
  have hw := (weightLe_inCB_iff hA hf.1).mpr hf
  exact (weightLe_inCB_iff hA hfin).mp (dE1_weightLe hA hw)

-- Explicit contracting homotopy hTop at weight W >= 2^r

private def hTop (A : F2AlgData) (r : Nat) (u : A.R) (W : Nat) (x : E1 A) : E1 A :=
  fun l' =>
    if isSortedBool l' then
      if weightHigh r l' ≤ W then
        let m' := (W - weightHigh r l') / 2 ^ r
        if m' > 0 then
          let s0 := lsb m'
          if allHighGe r (r + s0) l' then
            let l := insertSorted (r + s0) l'
            let m := m' - 2 ^ s0
            A.mul (A.d (m * 2 ^ r) (x l)) (powAlg A u m')
          else A.zero
        else A.zero
      else A.zero
    else A.zero

private theorem hTop_finSupp {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R) (W : Nat)
    {x : E1 A} (hfin : HasFinSupp A x) : HasFinSupp A (hTop A r u W x) := by
  rcases hfin with ⟨_, L, hL⟩
  constructor
  · intro l' hns; simp only [hTop, hns, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨L.flatMap (fun l => l.map (fun i => eraseFirstNat i l)), ?_⟩
    intro l' hne
    unfold hTop at hne
    by_cases hs : isSortedBool l' = true
    · rw [if_pos hs] at hne
      by_cases hle : weightHigh r l' ≤ W
      · rw [if_pos hle] at hne
        let m' := (W - weightHigh r l') / 2 ^ r
        by_cases hm' : m' > 0
        · rw [if_pos hm'] at hne
          let s0 := lsb m'
          by_cases hall : allHighGe r (r + s0) l' = true
          · rw [if_pos hall] at hne
            let l := insertSorted (r + s0) l'
            have hxne : x l ≠ A.zero := by
              intro h0; dsimp only at hne; rw [h0, alg_d_zero_val hA, alg_zero_mul hA] at hne; exact hne rfl
            have hlL : l ∈ L := hL l hxne
            rw [List.mem_flatMap]
            refine ⟨l, hlL, ?_⟩
            rw [List.mem_map]
            refine ⟨r + s0, (mem_insertSorted (r + s0) (r + s0) l').mpr (Or.inl rfl),
                    eraseFirstNat_insertSorted (r + s0) l'⟩
          · rw [if_neg hall] at hne; exact absurd rfl hne
        · rw [if_neg hm'] at hne; exact absurd rfl hne
      · rw [if_neg hle] at hne; exact absurd rfl hne
    · rw [if_neg hs] at hne; exact absurd rfl hne

private theorem hTop_weightLe {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero)
    (W : Nat) {x : E1 A} (hx : WeightLe A r W x) :
    WeightLe A r W (hTop A r u W x) := by
  intro l' j hj
  unfold hTop
  by_cases hs : isSortedBool l' = true
  · rw [if_pos hs]
    by_cases hle : weightHigh r l' ≤ W
    · rw [if_pos hle]
      let m' := (W - weightHigh r l') / 2 ^ r
      let j0 := (W - weightHigh r l') % 2 ^ r
      by_cases hm' : m' > 0
      · rw [if_pos hm']
        let s0 := lsb m'
        by_cases hall : allHighGe r (r + s0) l' = true
        · rw [if_pos hall]
          let l := insertSorted (r + s0) l'
          let m := m' - 2 ^ s0
          have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
          have hs0_le : 2 ^ s0 ≤ m' := pow2_le_of_chooseMod2 m' s0 (lsb_spec m' hm').1
          have hrem : W - weightHigh r l' = m' * 2 ^ r + j0 := by
            have := Nat.div_add_mod (W - weightHigh r l') (2 ^ r)
            rw [Nat.mul_comm] at this; exact this.symm
          have hwl : weightHigh r l = 2 ^ (r + s0) + weightHigh r l' := by
            dsimp only [l]; rw [weightHigh_insertSorted, if_pos (by omega)]
          have hpow_add : 2 ^ (r + s0) = 2 ^ s0 * 2 ^ r := by
            rw [Nat.pow_add, Nat.mul_comm]
          have hb_deg : ∀ t > j0, A.d t (A.d (m * 2 ^ r) (x l)) = A.zero := by
            intro t ht
            rw [hA.d_coassoc]
            have hgt : m * 2 ^ r + t + weightHigh r l > W := by
              rw [hwl, hpow_add]
              have hms : m * 2 ^ r + 2 ^ s0 * 2 ^ r = m' * 2 ^ r := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hs0_le]
              omega
            rw [hx l (m * 2 ^ r + t) hgt]
            split <;> rfl
          have hu_deg := (powAlg_u_coact hA r u hu1 hu0 m').2
          exact d_mul_bound hA hb_deg hu_deg j (by omega)
        · rw [if_neg hall, alg_d_zero_val hA]
      · rw [if_neg hm', alg_d_zero_val hA]
    · rw [if_neg hle, alg_d_zero_val hA]
  · rw [if_neg hs, alg_d_zero_val hA]

private theorem reduce_weight {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero)
    (W : Nat) (hW : W ≥ 2 ^ r) {x : E1 A}
    (hsort : ∀ l, isSortedBool l = false → x l = A.zero)
    (hx : WeightLe A r W x) (hdx : WeightLe A r (W - 1) (dE1 A x)) :
    WeightLe A r (W - 1) (addE1 A x (dE1 A (hTop A r u W x))) := by
  intro l j hj
  by_cases hgt : j + weightHigh r l > W
  · simp only [addE1]
    rw [hA.d_add, hx l j hgt, dE1_weightLe hA (hTop_weightLe hA r u hu1 hu0 W hx) l j hgt, hA.add_zero]
  · have heqW : j + weightHigh r l = W := by omega
    simp only [addE1]
    rw [hA.d_add]
    by_cases hs : isSortedBool l = true
    · -- We prove: A.d j (dE1 A (hTop A r u W x) l) = A.d j (x l)
      have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
      let m := j / 2 ^ r
      let j0 := j % 2 ^ r
      have hj_eq : j = m * 2 ^ r + j0 := by
        have := Nat.div_add_mod j (2 ^ r)
        rw [Nat.mul_comm] at this; exact this.symm
      have hj0_lt : j0 < 2 ^ r := Nat.mod_lt j hpow_pos
      have hLHS_exp :
          A.d j (dE1 A (hTop A r u W x) l) =
          sumListAlg A (dedupNat l) (fun i =>
            if hir : i ≥ r then
              let s := i - r
              let l' := eraseFirstNat i l
              let m' := m + 2 ^ s
              let s0 := lsb m'
              if chooseMod2 m' (2 ^ s) && allHighGe r (r + s0) l' then
                A.d ((m' - 2 ^ s0) * 2 ^ r + j0) (x (insertSorted (r + s0) l'))
              else A.zero
            else A.zero) := by
        simp only [dE1, hs, if_true, sumListAlg_d hA]
        apply sumListAlg_congr
        intro i hi
        have hil : i ∈ l := (mem_dedupNat l i).mp hi
        have hwh := weightHigh_eraseFirstNat r i l hil
        rw [hA.d_coassoc]
        by_cases hir : i ≥ r
        · simp only [hir, dite_true]
          let s := i - r
          let l' := eraseFirstNat i l
          let m' := m + 2 ^ s
          let s0 := lsb m'
          have his : i = r + s := by omega
          have hpow_i : 2 ^ i = 2 ^ s * 2 ^ r := by rw [his, Nat.pow_add, Nat.mul_comm]
          have h2ij : 2 ^ i + j = m' * 2 ^ r + j0 := by
            rw [hpow_i, hj_eq]; dsimp only [m']; rw [Nat.add_mul]; omega
          have hch : chooseMod2 (2 ^ i + j) (2 ^ i) = chooseMod2 m' (2 ^ s) := by
            rw [h2ij, hpow_i, chooseMod2_block r m' (2 ^ s) j0 hj0_lt]
          rw [hch]
          -- Unfold hTop on l'
          have hsl' : isSortedBool l' = true := isSortedBool_eraseFirstNat i l hs
          have hwl' : weightHigh r l' + 2 ^ i = weightHigh r l := by rw [if_pos hir] at hwh; exact hwh
          have hle' : weightHigh r l' ≤ W := by omega
          have hWsub : W - weightHigh r l' = m' * 2 ^ r + j0 := by
            rw [← heqW, ← hwl']
            have : j + (weightHigh r l' + 2 ^ i) - weightHigh r l' = 2 ^ i + j := by omega
            rw [this]
            exact h2ij
          have hm'_eq : (W - weightHigh r l') / 2 ^ r = m' := by
            rw [hWsub, Nat.mul_comm m' (2 ^ r), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hj0_lt, Nat.add_zero]
          have hm'_pos : m' > 0 := Nat.add_pos_right m (Nat.two_pow_pos s)
          by_cases hc1 : chooseMod2 m' (2 ^ s) = true
          · by_cases hc2 : allHighGe r (r + s0) l' = true
            · rw [if_pos hc1]
              have hhTop_eq : hTop A r u W x l' =
                  A.mul (A.d ((m' - 2 ^ s0) * 2 ^ r) (x (insertSorted (r + s0) l'))) (powAlg A u m') := by
                unfold hTop
                rw [if_pos hsl', if_pos hle']
                dsimp only
                rw [hm'_eq, if_pos hm'_pos, if_pos hc2]
              rw [hhTop_eq, h2ij]
              -- Apply d_mul_top on b * u^m'
              have hs0_le : 2 ^ s0 ≤ m' := pow2_le_of_chooseMod2 m' s0 (lsb_spec m' hm'_pos).1
              have hb_deg : ∀ t > j0, A.d t (A.d ((m' - 2 ^ s0) * 2 ^ r) (x (insertSorted (r + s0) l'))) = A.zero := by
                intro t ht
                rw [hA.d_coassoc]
                have hwl2 : weightHigh r (insertSorted (r + s0) l') = 2 ^ (r + s0) + weightHigh r l' := by
                  rw [weightHigh_insertSorted, if_pos (by omega)]
                have hpow_s0 : 2 ^ (r + s0) = 2 ^ s0 * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
                have hgt2 : (m' - 2 ^ s0) * 2 ^ r + t + weightHigh r (insertSorted (r + s0) l') > W := by
                  rw [hwl2, hpow_s0]
                  have hms : (m' - 2 ^ s0) * 2 ^ r + 2 ^ s0 * 2 ^ r = m' * 2 ^ r := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hs0_le]
                  omega
                rw [hx _ _ hgt2]
                split <;> rfl
              rcases powAlg_u_coact hA r u hu1 hu0 m' with ⟨hum1, hum0⟩
              have hcomm : m' * 2 ^ r + j0 = j0 + m' * 2 ^ r := Nat.add_comm _ _
              rw [hcomm, d_mul_top hA hb_deg hum0, hum1, hA.mul_one, hA.d_coassoc,
                  chooseMod2_block_self r (m' - 2 ^ s0) j0 hj0_lt, if_pos rfl]
              change A.d ((m' - 2 ^ s0) * 2 ^ r + j0) (x (insertSorted (r + s0) l')) =
                if (chooseMod2 m' (2 ^ s) && allHighGe r (r + s0) l') = true then
                  A.d ((m' - 2 ^ s0) * 2 ^ r + j0) (x (insertSorted (r + s0) l'))
                else A.zero
              rw [hc1, hc2]; rfl
            · rw [if_pos hc1]
              have hhTop0 : hTop A r u W x l' = A.zero := by
                unfold hTop
                rw [if_pos hsl', if_pos hle']
                dsimp only
                rw [hm'_eq, if_pos hm'_pos, if_neg hc2]
              rw [hhTop0, alg_d_zero_val hA]
              change A.zero = if (chooseMod2 m' (2 ^ s) && allHighGe r (r + s0) l') = true then _ else A.zero
              rw [hc1, Bool.true_and, if_neg hc2]
          · rw [if_neg hc1]
            change A.zero = if (chooseMod2 m' (2 ^ s) && allHighGe r (r + s0) l') = true then _ else A.zero
            rw [Bool.eq_false_iff.mpr hc1, Bool.false_and]; rfl
        · simp only [hir, dite_false]
          rw [if_neg hir] at hwh
          have hgt2 : 2 ^ i + j + weightHigh r (eraseFirstNat i l) > W := by
            have := Nat.two_pow_pos i; omega
          rw [hTop_weightLe hA r u hu1 hu0 W hx _ _ hgt2]
          split <;> rfl
      -- Now split into Case 1 vs Case 2 depending on (m > 0 /\ allHighGe r (r + lsb m) l)
      by_cases hcase2 : m > 0 ∧ allHighGe r (r + lsb m) l = true
      · -- Case 2: m > 0 and all elements >= r in l are >= r + s0 where s0 = lsb m
        rcases hcase2 with ⟨hm_pos, hall_l⟩
        let s0 := lsb m
        have hs0_spec := lsb_spec m hm_pos
        have hs0_1 : chooseMod2 m (2 ^ s0) = true := hs0_spec.1
        have hs0_le : 2 ^ s0 ≤ m := pow2_le_of_chooseMod2 m s0 hs0_1
        let lStar := insertSorted (r + s0) l
        let jStar := (m - 2 ^ s0) * 2 ^ r + j0
        have hwlStar : weightHigh r lStar = 2 ^ (r + s0) + weightHigh r l := by
          dsimp only [lStar]; rw [weightHigh_insertSorted, if_pos (by omega)]
        have hpow_s0 : 2 ^ (r + s0) = 2 ^ s0 * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
        have hWStar : jStar + weightHigh r lStar = W := by
          dsimp only [jStar]; rw [hwlStar, hpow_s0]
          have hms : (m - 2 ^ s0) * 2 ^ r + 2 ^ s0 * 2 ^ r = m * 2 ^ r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hs0_le]
          omega
        have hzeroStar : A.d jStar (dE1 A x lStar) = A.zero := hdx lStar jStar (by omega)
        have hslStar : isSortedBool lStar = true := isSortedBool_insertSorted (r + s0) l hs
        simp only [dE1, hslStar, if_true, sumListAlg_d hA] at hzeroStar
        have hrs0_mem : r + s0 ∈ dedupNat lStar :=
          (mem_dedupNat lStar (r + s0)).mpr ((mem_insertSorted (r + s0) (r + s0) l).mpr (Or.inl rfl))
        rw [sumListAlg_eraseFirst hA (dedupNat lStar) (r + s0) _ hrs0_mem] at hzeroStar
        -- First term (i = r + s0) equals A.d j (x l)!
        have hfirst : A.d jStar (A.d (2 ^ (r + s0)) (x (eraseFirstNat (r + s0) lStar))) = A.d j (x l) := by
          dsimp only [lStar]
          rw [eraseFirstNat_insertSorted, hA.d_coassoc]
          have hsum_eq : 2 ^ (r + s0) + jStar = j := by
            dsimp only [jStar]; rw [hpow_s0, hj_eq]
            have hms : 2 ^ s0 * 2 ^ r + (m - 2 ^ s0) * 2 ^ r = m * 2 ^ r := by
              rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel hs0_le]
            omega
          rw [hsum_eq, hj_eq, hpow_s0, chooseMod2_block r m (2 ^ s0) j0 hj0_lt, hs0_1]
          rfl
        rw [hfirst] at hzeroStar
        -- Remaining sum over eraseFirstNat (r + s0) (dedupNat lStar) equals A.d j (dE1 (hTop ...) l)!
        have hrest_eq :
            sumListAlg A (eraseFirstNat (r + s0) (dedupNat lStar))
              (fun i => A.d jStar (A.d (2 ^ i) (x (eraseFirstNat i lStar)))) =
            A.d j (dE1 A (hTop A r u W x) l) := by
          rw [hLHS_exp]
          -- Define common term G i (vanishes at i = r + s0 and at i < r)
          let G : Nat → A.R := fun i =>
            if hir : i ≥ r then
              let s := i - r
              if hs_gt : s > s0 then
                if chooseMod2 (m + 2 ^ s) (2 ^ s) then
                  A.d ((m + 2 ^ s - 2 ^ s0) * 2 ^ r + j0) (x (insertSorted (r + s0) (eraseFirstNat i l)))
                else A.zero
              else A.zero
            else A.zero
          have hL_G :
              sumListAlg A (eraseFirstNat (r + s0) (dedupNat lStar))
                (fun i => A.d jStar (A.d (2 ^ i) (x (eraseFirstNat i lStar)))) =
              sumListAlg A (eraseFirstNat (r + s0) (dedupNat lStar)) G := by
            apply sumListAlg_congr
            intro i hi
            have hne : i ≠ r + s0 := fun h => by
              subst h; exact not_mem_eraseFirstNat_of_nodup (nodup_dedupNat lStar) hi
            have hilStar : i ∈ lStar := (mem_dedupNat lStar i).mp (mem_eraseFirstNat_imp hi)
            have hil : i ∈ l := by
              rcases (mem_insertSorted (r + s0) i l).mp hilStar with rfl | h'
              · exact absurd rfl hne
              · exact h'
            rw [hA.d_coassoc]
            dsimp only [G]
            by_cases hir : i ≥ r
            · simp only [hir, dite_true]
              let s := i - r
              have hge_s0 : r + s0 ≤ i := (allHighGe_iff r (r + s0) l).mp hall_l i hil hir
              have hs_gt : s > s0 := by omega
              rw [dif_pos hs_gt]
              have his : i = r + s := by omega
              have hpow_i : 2 ^ i = 2 ^ s * 2 ^ r := by rw [his, Nat.pow_add, Nat.mul_comm]
              have h2ijStar : 2 ^ i + jStar = (m + 2 ^ s - 2 ^ s0) * 2 ^ r + j0 := by
                dsimp only [jStar]; rw [hpow_i]
                have : 2 ^ s + (m - 2 ^ s0) = m + 2 ^ s - 2 ^ s0 := by rw [Nat.add_comm, Nat.sub_add_comm hs0_le]
                rw [← Nat.add_assoc, ← Nat.add_mul, this]
              rw [h2ijStar, hpow_i, chooseMod2_block r (m + 2 ^ s - 2 ^ s0) (2 ^ s) j0 hj0_lt]
              have hsub_ch : chooseMod2 (m + 2 ^ s - 2 ^ s0) (2 ^ s) = chooseMod2 (m + 2 ^ s) (2 ^ s) := by
                have heq1 : m + 2 ^ s - 2 ^ s0 = (m - 2 ^ s0) + 2 ^ s := Nat.sub_add_comm hs0_le
                have hne_s0 : s0 ≠ s := Nat.ne_of_lt hs_gt
                rw [heq1, chooseMod2_add_pow2_eq s (m - 2 ^ s0), chooseMod2_add_pow2_eq s m,
                    chooseMod2_sub_pow2_other s0 s m hs0_1 hne_s0]
              rw [hsub_ch]
              have herase : eraseFirstNat i lStar = insertSorted (r + s0) (eraseFirstNat i l) :=
                eraseFirstNat_insertSorted_ne i (r + s0) l hs hne
              rw [herase]
            · simp only [hir, dite_false]
              have hwh := weightHigh_eraseFirstNat r i lStar hilStar
              rw [if_neg hir] at hwh
              have hgt2 : 2 ^ i + jStar + weightHigh r (eraseFirstNat i lStar) > W := by
                have := Nat.two_pow_pos i; omega
              rw [hx _ _ hgt2]
              split <;> rfl
          have hR_G :
              sumListAlg A (dedupNat l) (fun i =>
                if hir : i ≥ r then
                  let s := i - r
                  let l' := eraseFirstNat i l
                  let m' := m + 2 ^ s
                  let s0' := lsb m'
                  if chooseMod2 m' (2 ^ s) && allHighGe r (r + s0') l' then
                    A.d ((m' - 2 ^ s0') * 2 ^ r + j0) (x (insertSorted (r + s0') l'))
                  else A.zero
                else A.zero) =
              sumListAlg A (dedupNat l) G := by
            apply sumListAlg_congr
            intro i hi
            have hil : i ∈ l := (mem_dedupNat l i).mp hi
            dsimp only [G]
            by_cases hir : i ≥ r
            · simp only [hir, dite_true]
              let s := i - r
              let l' := eraseFirstNat i l
              let m' := m + 2 ^ s
              have hge_s0 : r + s0 ≤ i := (allHighGe_iff r (r + s0) l).mp hall_l i hil hir
              by_cases hs_gt : s > s0
              · rw [dif_pos hs_gt]
                by_cases hcm : chooseMod2 m' (2 ^ s) = true
                · have hcm0 : chooseMod2 m (2 ^ s) = false := by
                    have h := chooseMod2_add_pow2_eq s m
                    rw [hcm] at h
                    cases hc : chooseMod2 m (2 ^ s)
                    · rfl
                    · rw [hc] at h; cases h
                  have hm'_pos : m' > 0 := Nat.add_pos_right m (Nat.two_pow_pos s)
                  have hlsb_m' : lsb m' = s0 := by
                    apply lsb_eq_of_spec m' s0 hm'_pos
                    · rw [chooseMod2_add_pow2_other s s0 m hcm0 (by omega)]
                      exact hs0_1
                    · intro t ht
                      rw [chooseMod2_add_pow2_other s t m hcm0 (by omega)]
                      exact hs0_spec.2 t ht
                  have hall' : allHighGe r (r + s0) l' = true :=
                    (allHighGe_iff r (r + s0) l').mpr (fun y hy hyr =>
                      (allHighGe_iff r (r + s0) l).mp hall_l y (mem_eraseFirstNat_imp hy) hyr)
                  rw [hlsb_m', hcm, hall', Bool.and_true, if_pos rfl]
                · rw [Bool.eq_false_iff.mpr hcm, Bool.false_and, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
              · have hs_eq : s = s0 := by omega
                rw [dif_neg hs_gt]
                have hcm_false : chooseMod2 m' (2 ^ s) = false := by
                  dsimp only [m']; rw [hs_eq, chooseMod2_add_pow2_eq s0 m, hs0_1]; rfl
                rw [hcm_false, Bool.false_and, if_neg Bool.false_ne_true]
            · simp [hir]
          rw [hL_G, hR_G]
          -- Compare eraseFirstNat (r + s0) (dedupNat lStar) and dedupNat l: they agree on all i != r + s0, and G (r + s0) = 0!
          by_cases hrs0_l : r + s0 ∈ dedupNat l
          · rw [sumListAlg_eraseFirst hA (dedupNat l) (r + s0) G hrs0_l]
            have hg0 : G (r + s0) = A.zero := by
              dsimp only [G]
              have hge : r + s0 ≥ r := by omega
              have hng : ¬ (r + s0 - r > s0) := by omega
              rw [dif_pos hge, dif_neg hng]
            rw [hg0, alg_zero_add hA]
            apply sumListAlg_nodup_equiv hA _ _ G
              (nodup_eraseFirstNat _ (nodup_dedupNat lStar))
              (nodup_eraseFirstNat _ (nodup_dedupNat l))
            intro x
            by_cases hxeq : x = r + s0
            · subst hxeq
              simp [not_mem_eraseFirstNat_of_nodup (nodup_dedupNat lStar),
                    not_mem_eraseFirstNat_of_nodup (nodup_dedupNat l)]
            · rw [mem_eraseFirstNat_of_ne _ _ _ hxeq, mem_eraseFirstNat_of_ne _ _ _ hxeq,
                  mem_dedupNat, mem_dedupNat, mem_insertSorted]
              simp [hxeq]
          · apply sumListAlg_nodup_equiv hA _ _ G
              (nodup_eraseFirstNat _ (nodup_dedupNat lStar))
              (nodup_dedupNat l)
            intro x
            by_cases hxeq : x = r + s0
            · subst hxeq
              simp [not_mem_eraseFirstNat_of_nodup (nodup_dedupNat lStar), hrs0_l]
            · rw [mem_eraseFirstNat_of_ne _ _ _ hxeq, mem_dedupNat, mem_dedupNat, mem_insertSorted]
              simp [hxeq]
        rw [hrest_eq] at hzeroStar
        exact hzeroStar
      · -- Case 1: m = 0 or there exists i in l with i >= r and i < r + lsb m
        -- In either case, weightHigh r l > 0 (since if m = 0 then weightHigh r l = W - j0 >= 2^r - (2^r - 1) > 0)!
        have hex_high : ∃ i ∈ l, i ≥ r ∧ (m = 0 ∨ i < r + lsb m) := by
          by_cases hm0 : m = 0
          · have hwh_pos : weightHigh r l > 0 := by rw [hm0, Nat.zero_mul, Nat.zero_add] at hj_eq; omega
            have hex1 : ∀ ll : List Nat, weightHigh r ll > 0 → ∃ i ∈ ll, i ≥ r := by
              intro ll; induction ll with
              | nil => simp [weightHigh]
              | cons a rest ih =>
                intro hpos; simp only [weightHigh] at hpos
                by_cases har : a ≥ r
                · exact ⟨a, List.Mem.head rest, har⟩
                · rw [if_neg har, Nat.zero_add] at hpos
                  rcases ih hpos with ⟨i, hi, hir⟩
                  exact ⟨i, List.Mem.tail a hi, hir⟩
            rcases hex1 l hwh_pos with ⟨i, hi, hir⟩
            exact ⟨i, hi, hir, Or.inl hm0⟩
          · have hm_pos : m > 0 := Nat.pos_of_ne_zero hm0
            have hnot_all : allHighGe r (r + lsb m) l = false := by
              cases h : allHighGe r (r + lsb m) l
              · rfl
              · exact absurd ⟨hm_pos, h⟩ hcase2
            have hex2 : ∀ ll : List Nat, allHighGe r (r + lsb m) ll = false →
                ∃ i ∈ ll, i ≥ r ∧ i < r + lsb m := by
              intro ll; induction ll with
              | nil => simp [allHighGe]
              | cons a rest ih =>
                intro hf; simp only [allHighGe, Bool.and_eq_false_iff] at hf
                rcases hf with ha | hr
                · by_cases har : a ≥ r
                  · simp only [if_pos har, decide_eq_false_iff_not] at ha
                    exact ⟨a, List.Mem.head rest, har, by omega⟩
                  · simp [har] at ha
                · rcases ih hr with ⟨i, hi, hir, hlt⟩
                  exact ⟨i, List.Mem.tail a hi, hir, hlt⟩
            rcases hex2 l hnot_all with ⟨i, hi, hir, hlt⟩
            exact ⟨i, hi, hir, Or.inr hlt⟩
        -- Find the minimum element >= r in l!
        have hex_min : ∃ i0 ∈ l, i0 ≥ r ∧ (∀ i ∈ l, i ≥ r → i0 ≤ i) := by
          rcases hex_high with ⟨i1, hi1, hi1r, _⟩
          have hmin_aux : ∀ ll : List Nat, (∃ i ∈ ll, i ≥ r) →
              ∃ i0 ∈ ll, i0 ≥ r ∧ ∀ i ∈ ll, i ≥ r → i0 ≤ i := by
            intro ll; induction ll with
            | nil => intro ⟨_, h, _⟩; cases h
            | cons a rest ih =>
              intro hex
              by_cases hrest : ∃ i ∈ rest, i ≥ r
              · rcases ih hrest with ⟨i0, hi0, hi0r, hmin⟩
                by_cases har : a ≥ r
                · by_cases hle : a ≤ i0
                  · refine ⟨a, List.Mem.head rest, har, fun i hi hir => ?_⟩
                    cases hi with
                    | head => exact Nat.le_refl a
                    | tail _ hi' => exact Nat.le_trans hle (hmin i hi' hir)
                  · refine ⟨i0, List.Mem.tail a hi0, hi0r, fun i hi hir => ?_⟩
                    cases hi with
                    | head => omega
                    | tail _ hi' => exact hmin i hi' hir
                · refine ⟨i0, List.Mem.tail a hi0, hi0r, fun i hi hir => ?_⟩
                  cases hi with
                  | head => omega
                  | tail _ hi' => exact hmin i hi' hir
              · rcases hex with ⟨i, hi, hir⟩
                cases hi with
                | head =>
                  refine ⟨a, List.Mem.head rest, hir, fun y hy hyr => ?_⟩
                  cases hy with
                  | head => exact Nat.le_refl a
                  | tail _ hy' => exact absurd ⟨y, hy', hyr⟩ hrest
                | tail _ hi' => exact absurd ⟨i, hi', hir⟩ hrest
          exact hmin_aux l ⟨i1, hi1, hi1r⟩
        rcases hex_min with ⟨i0, hi0_mem, hi0_ge, hi0_min⟩
        have hi0_lt : m = 0 ∨ i0 < r + lsb m := by
          rcases hex_high with ⟨i1, hi1, hi1r, h1⟩
          rcases h1 with hm0 | hlt1
          · exact Or.inl hm0
          · have := hi0_min i1 hi1 hi1r; exact Or.inr (by omega)
        let sMin := i0 - r
        have hi0_eq : i0 = r + sMin := by omega
        -- In hLHS_exp, ONLY the i = i0 term survives, and it equals A.d j (x l)!
        rw [hLHS_exp]
        rw [sumListAlg_single hA (nodup_dedupNat l) ((mem_dedupNat l i0).mpr hi0_mem)]
        · simp only [hi0_ge, dite_true]
          have hcm0 : chooseMod2 m (2 ^ sMin) = false := by
            rcases hi0_lt with hm0 | hlt
            · rw [hm0]; exact chooseMod2_gt 0 (2 ^ sMin) (Nat.two_pow_pos sMin)
            · have hm_pos : m > 0 := by
                by_cases h : m = 0
                · rw [h] at hlt; simp [lsb] at hlt; omega
                · exact Nat.pos_of_ne_zero h
              exact (lsb_spec m hm_pos).2 sMin (by omega)
          have hcm1 : chooseMod2 (m + 2 ^ sMin) (2 ^ sMin) = true := by
            rw [chooseMod2_add_pow2_eq, hcm0]; rfl
          have hm'_pos : m + 2 ^ sMin > 0 := Nat.add_pos_right m (Nat.two_pow_pos sMin)
          have hlsb_eq : lsb (m + 2 ^ sMin) = sMin := by
            apply lsb_eq_of_spec (m + 2 ^ sMin) sMin hm'_pos hcm1
            intro t ht
            rw [chooseMod2_add_pow2_other sMin t m hcm0 (by omega)]
            rcases hi0_lt with hm0 | hlt
            · rw [hm0]; exact chooseMod2_gt 0 (2 ^ t) (Nat.two_pow_pos t)
            · have hm_pos : m > 0 := by
                by_cases h : m = 0
                · rw [h] at hlt; simp [lsb] at hlt; omega
                · exact Nat.pos_of_ne_zero h
              exact (lsb_spec m hm_pos).2 t (by omega)
          have hall' : allHighGe r (r + sMin) (eraseFirstNat i0 l) = true :=
            (allHighGe_iff r (r + sMin) _).mpr (fun y hy hyr => by
              have := hi0_min y (mem_eraseFirstNat_imp hy) hyr; omega)
          rw [hlsb_eq, hcm1, hall', Bool.and_true, if_pos rfl]
          have hsub_m : m + 2 ^ sMin - 2 ^ sMin = m := Nat.add_sub_cancel m (2 ^ sMin)
          rw [hsub_m, ← hi0_eq, insertSorted_eraseFirstNat i0 l hs hi0_mem, ← hj_eq, hA.add_self]
        · intro i hi hne
          have hil : i ∈ l := (mem_dedupNat l i).mp hi
          by_cases hir : i ≥ r
          · rw [dif_pos hir]
            let s := i - r
            have hs_gt : s > sMin := by have := hi0_min i hil hir; omega
            by_cases hcm : chooseMod2 (m + 2 ^ s) (2 ^ s) = true
            · have hcm0 : chooseMod2 m (2 ^ s) = false := by
                have h := chooseMod2_add_pow2_eq s m
                rw [hcm] at h
                cases hc : chooseMod2 m (2 ^ s)
                · rfl
                · rw [hc] at h; cases h
              have hm'_pos : m + 2 ^ s > 0 := Nat.add_pos_right m (Nat.two_pow_pos s)
              have hlsb_gt : lsb (m + 2 ^ s) > sMin := by
                by_cases hle : lsb (m + 2 ^ s) ≤ sMin
                · have h1 := (lsb_spec (m + 2 ^ s) hm'_pos).1
                  rw [chooseMod2_add_pow2_other s (lsb (m + 2 ^ s)) m hcm0 (by omega)] at h1
                  rcases hi0_lt with hm0 | hlt
                  · rw [hm0, chooseMod2_gt 0 (2 ^ lsb (0 + 2 ^ s)) (Nat.two_pow_pos _)] at h1
                    cases h1
                  · have hm_pos : m > 0 := by
                      by_cases h : m = 0
                      · rw [h] at hlt; simp [lsb] at hlt; omega
                      · exact Nat.pos_of_ne_zero h
                    have h0 := (lsb_spec m hm_pos).2 (lsb (m + 2 ^ s)) (by omega)
                    rw [h0] at h1; cases h1
                · omega
              have hi0_in : i0 ∈ eraseFirstNat i l :=
                (mem_eraseFirstNat_of_ne l i i0 (fun h => hne h.symm)).mpr hi0_mem
              have hall_false : allHighGe r (r + lsb (m + 2 ^ s)) (eraseFirstNat i l) = false := by
                cases h : allHighGe r (r + lsb (m + 2 ^ s)) (eraseFirstNat i l)
                · rfl
                · have hle := (allHighGe_iff r (r + lsb (m + 2 ^ s)) _).mp h i0 hi0_in hi0_ge
                  omega
              dsimp only; rw [hcm, hall_false]; rfl
            · dsimp only; rw [Bool.eq_false_iff.mpr hcm, Bool.false_and]; rfl
          · rw [dif_neg hir]
    · have hns : isSortedBool l = false := by
        cases h : isSortedBool l
        · rfl
        · exact absurd h hs
      rw [hsort l hns]
      simp only [dE1, hns, Bool.false_eq_true, ↓reduceIte, alg_d_zero_val hA, hA.add_zero]

private theorem part3c_surj_aux {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero) :
    ∀ (W : Nat) (z : E1 A), HasFinSupp A z → WeightLe A r W z → dE1 A z = (fun _ => A.zero) →
    ∃ z0 w : E1 A,
      InCB A r z0 ∧
      dE1 A z0 = (fun _ => A.zero) ∧
      HasFinSupp A w ∧
      z = addE1 A z0 (dE1 A w)
  | 0, z, hfin, hw, hdz => by
    have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
    have hcb : InCB A r z := (weightLe_inCB_iff hA hfin).mp (weightLe_mono (by omega) hw)
    refine ⟨z, fun _ => A.zero, hcb, hdz, ⟨fun _ _ => rfl, [], fun _ h => absurd rfl h⟩, ?_⟩
    funext l
    simp only [addE1, dE1]
    by_cases hs : isSortedBool l = true
    · simp only [hs, if_true]
      rw [sumListAlg_zero hA (fun _ _ => alg_d_zero_val hA _), hA.add_zero]
    · simp [hs, hA.add_zero]
  | W + 1, z, hfin, hw, hdz => by
    by_cases hge : W + 1 ≥ 2 ^ r
    · let v := hTop A r u (W + 1) z
      have hv_fin : HasFinSupp A v := hTop_finSupp hA r u (W + 1) hfin
      have hdv_fin : HasFinSupp A (dE1 A v) := dE1_finSupp hA hv_fin
      let z' := addE1 A z (dE1 A v)
      have hz'_fin : HasFinSupp A z' := by
        rcases hfin with ⟨hs1, L1, hL1⟩
        rcases hdv_fin with ⟨hs2, L2, hL2⟩
        refine ⟨fun l hns => by simp [z', addE1, hs1 l hns, hs2 l hns, hA.add_zero], L1 ++ L2, fun l hne => ?_⟩
        by_cases h1 : z l = A.zero
        · have h2 : dE1 A v l ≠ A.zero := by
            intro h0; simp [z', addE1, h1, h0, hA.add_zero] at hne
          exact List.mem_append_right L1 (hL2 l h2)
        · exact List.mem_append_left L2 (hL1 l h1)
      have hdz_w : WeightLe A r W (dE1 A z) := by
        intro l j _; rw [hdz]; exact alg_d_zero_val hA j
      have hz'_w : WeightLe A r W z' :=
        reduce_weight hA r u hu1 hu0 (W + 1) hge hfin.1 hw hdz_w
      have hdz' : dE1 A z' = (fun _ => A.zero) := by
        dsimp only [z']
        rw [dE1_add hA, hdz, dE1_sq_zero hA]
        funext l; exact hA.add_zero A.zero
      rcases part3c_surj_aux hA r u hu1 hu0 W z' hz'_fin hz'_w hdz' with ⟨z0, w', hz0_cb, hdz0, hw'_fin, hz'eq⟩
      refine ⟨z0, addE1 A w' v, hz0_cb, hdz0, ?_, ?_⟩
      · rcases hw'_fin with ⟨hs1, L1, hL1⟩
        rcases hv_fin with ⟨hs2, L2, hL2⟩
        refine ⟨fun l hns => by simp [addE1, hs1 l hns, hs2 l hns, hA.add_zero], L1 ++ L2, fun l hne => ?_⟩
        by_cases h1 : w' l = A.zero
        · have h2 : v l ≠ A.zero := by
            intro h0; simp [addE1, h1, h0, hA.add_zero] at hne
          exact List.mem_append_right L1 (hL2 l h2)
        · exact List.mem_append_left L2 (hL1 l h1)
      · funext l
        have hl := congrFun hz'eq l
        simp only [z', addE1] at hl
        rw [dE1_add hA]
        simp only [addE1]
        have h1 := congrArg (fun t => A.add t (dE1 A v l)) hl
        rw [hA.add_assoc (z l), hA.add_self, hA.add_zero, hA.add_assoc] at h1
        exact h1
    · have hcb : InCB A r z := (weightLe_inCB_iff hA hfin).mp (weightLe_mono (by omega) hw)
      refine ⟨z, fun _ => A.zero, hcb, hdz, ⟨fun _ _ => rfl, [], fun _ h => absurd rfl h⟩, ?_⟩
      funext l
      simp only [addE1, dE1]
      by_cases hs : isSortedBool l = true
      · simp only [hs, if_true]
        rw [sumListAlg_zero hA (fun _ _ => alg_d_zero_val hA _), hA.add_zero]
      · simp [hs, hA.add_zero]

private theorem part3d_inj_aux {A : F2AlgData} (hA : IsF2ComoduleAlg A) (r : Nat) (u : A.R)
    (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero) :
    ∀ (W : Nat) (z0 w : E1 A), InCB A r z0 → HasFinSupp A w → WeightLe A r W w → z0 = dE1 A w →
    ∃ w0 : E1 A, InCB A r w0 ∧ z0 = dE1 A w0
  | 0, z0, w, _, hw_fin, hw, hdw => by
    have hpow_pos : 2 ^ r > 0 := Nat.two_pow_pos r
    exact ⟨w, (weightLe_inCB_iff hA hw_fin).mp (weightLe_mono (by omega) hw), hdw⟩
  | W + 1, z0, w, hz0_cb, hw_fin, hw, hdw => by
    by_cases hge : W + 1 ≥ 2 ^ r
    · let v := hTop A r u (W + 1) w
      have hv_fin : HasFinSupp A v := hTop_finSupp hA r u (W + 1) hw_fin
      have hdv_fin : HasFinSupp A (dE1 A v) := dE1_finSupp hA hv_fin
      let w' := addE1 A w (dE1 A v)
      have hw'_fin : HasFinSupp A w' := by
        rcases hw_fin with ⟨hs1, L1, hL1⟩
        rcases hdv_fin with ⟨hs2, L2, hL2⟩
        refine ⟨fun l hns => by simp [w', addE1, hs1 l hns, hs2 l hns, hA.add_zero], L1 ++ L2, fun l hne => ?_⟩
        by_cases h1 : w l = A.zero
        · have h2 : dE1 A v l ≠ A.zero := by
            intro h0; simp [w', addE1, h1, h0, hA.add_zero] at hne
          exact List.mem_append_right L1 (hL2 l h2)
        · exact List.mem_append_left L2 (hL1 l h1)
      have hdw_w : WeightLe A r W (dE1 A w) := by
        rw [← hdw]
        exact weightLe_mono (by omega) ((weightLe_inCB_iff hA hz0_cb.1).mpr hz0_cb)
      have hw'_w : WeightLe A r W w' :=
        reduce_weight hA r u hu1 hu0 (W + 1) hge hw_fin.1 hw hdw_w
      have hdw' : z0 = dE1 A w' := by
        dsimp only [w']
        rw [dE1_add hA, dE1_sq_zero hA, ← hdw]
        funext l; exact (hA.add_zero (z0 l)).symm
      exact part3d_inj_aux hA r u hu1 hu0 W z0 w' hz0_cb hw'_fin hw'_w hdw'
    · exact ⟨w, (weightLe_inCB_iff hA hw_fin).mp (weightLe_mono (by omega) hw), hdw⟩

private theorem part3c_surj (A : F2AlgData) (r : Nat) (u : A.R)
    (hA : IsF2ComoduleAlg A) (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero)
    (z : E1 A) (hfin : HasFinSupp A z) (hdz : dE1 A z = fun _ => A.zero) :
    ∃ z0 w : E1 A,
      InCB A r z0 ∧
      dE1 A z0 = (fun _ => A.zero) ∧
      HasFinSupp A w ∧
      z = addE1 A z0 (dE1 A w) := by
  rcases hasFinSupp_weight_bound hA r hfin with ⟨W, hW⟩
  exact part3c_surj_aux hA r u hu1 hu0 W z hfin hW hdz

private theorem part3d_inj (A : F2AlgData) (r : Nat) (u : A.R)
    (hA : IsF2ComoduleAlg A) (hu1 : A.d (2 ^ r) u = A.one) (hu0 : ∀ j, j > 2 ^ r → A.d j u = A.zero)
    (z0 w : E1 A) (hz0 : InCB A r z0) (hw : HasFinSupp A w) (hdw : z0 = dE1 A w) :
    ∃ w0 : E1 A, InCB A r w0 ∧ z0 = dE1 A w0 := by
  rcases hasFinSupp_weight_bound hA r hw with ⟨W, hW⟩
  exact part3d_inj_aux hA r u hu1 hu0 W z0 w hz0 hw hW hdw

end OMA.P_mo_397814

theorem OMA.solution : type_of% @OMA.S_mo_397814.main := by
  refine ⟨⟨OMA.P_mo_397814.part1a_chernAlg,
           OMA.P_mo_397814.part1b_chern_cq,
           OMA.P_mo_397814.part1c_n4_counterexample⟩,
          ?_, ?_⟩
  · intro A r u hA hu1 hu0
    exact ⟨OMA.P_mo_397814.part2a_B_closed A r hA,
           OMA.P_mo_397814.part2b_existence A r u hA hu1 hu0,
           OMA.P_mo_397814.part2c_uniqueness A r u hA hu1 hu0⟩
  · intro A r u hA hu1 hu0
    exact ⟨fun f hf => ⟨OMA.P_mo_397814.dE1_finSupp hA hf, OMA.P_mo_397814.dE1_sq_zero hA f⟩,
           OMA.P_mo_397814.part3b_preserves_CB hA r,
           OMA.P_mo_397814.part3c_surj A r u hA hu1 hu0,
           OMA.P_mo_397814.part3d_inj A r u hA hu1 hu0⟩
