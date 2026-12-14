import OMAStatements.S_mo_484596

namespace OMA.P_mo_484596

/-!
# Constructive Proof of MathOverflow 484596:
# Moduli Spaces of Higher-Rank Vector Bundles on Graphs

Complete proof (zero `sorry`) of all four parts of `OMA.S_mo_484596.main`.
-/

/-! ## Section 1: Core Definitions and Basic `sumZ` / `sumN` / `ℚ` Helpers -/

private def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  Nat.rec 0 (fun k acc => acc + f k) n

private def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => acc + f k) n

private def lap (n : ℕ) (adj : ℕ → ℕ → ℕ) (f : ℕ → ℤ) (v : ℕ) : ℤ :=
  sumZ n (fun u => (adj v u : ℤ) * (f v - f u))

private def adjWalk (n : ℕ) (adj : ℕ → ℕ → ℕ) (u : ℕ) (w : List ℕ) (v : ℕ) : Prop :=
  List.rec (fun a => a < n ∧ a = v)
    (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u

private def adjKn (u v : ℕ) : ℕ := if u = v then 0 else 1

private def adjCn (n u v : ℕ) : ℕ :=
  if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0

private def mat2Mul (A B : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def mat2One : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 1)

private def mat2Det (A : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

private def mat2Tr (A : ℚ × ℚ × ℚ × ℚ) : ℚ := A.1 + A.2.2.2

private noncomputable def hol2 (A : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) (u : ℕ) (w : List ℕ) : ℚ × ℚ × ℚ × ℚ :=
  List.rec (fun _ => mat2One)
    (fun v _ ih cur => mat2Mul (A cur v) (ih v)) w u

private abbrev admissibleTheta (k a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0

/-! ### `sumZ` lemmas -/

private theorem sumZ_zero (f : ℕ → ℤ) : sumZ 0 f = 0 := rfl

private theorem sumZ_succ (n : ℕ) (f : ℕ → ℤ) : sumZ (n + 1) f = sumZ n f + f n := rfl

private theorem sumZ_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ k, k < n → f k = g k) :
    sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n)]

private theorem sumZ_eq_zero {n : ℕ} {f : ℕ → ℤ} (h : ∀ k, k < n → f k = 0) :
    sumZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n), Int.add_zero]

private theorem sumZ_add (n : ℕ) (f g : ℕ → ℤ) :
    sumZ n (fun k => f k + g k) = sumZ n f + sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, sumZ_succ, ih]
    omega

private theorem sumZ_sub (n : ℕ) (f g : ℕ → ℤ) :
    sumZ n (fun k => f k - g k) = sumZ n f - sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, sumZ_succ, ih]
    omega

private theorem sumZ_neg (n : ℕ) (f : ℕ → ℤ) :
    sumZ n (fun k => -(f k)) = -(sumZ n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih]
    omega

private theorem sumZ_const (n : ℕ) (c : ℤ) :
    sumZ n (fun _ => c) = (n : ℤ) * c := by
  induction n with
  | zero => simp [sumZ_zero]
  | succ n ih =>
    rw [sumZ_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem sumZ_mul_left (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    sumZ n (fun k => c * f k) = c * sumZ n f := by
  induction n with
  | zero => simp [sumZ_zero]
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih, Int.mul_add]

private theorem sumZ_swap (a b : ℕ) (f : ℕ → ℕ → ℤ) :
    sumZ a (fun i => sumZ b (fun j => f i j)) =
      sumZ b (fun j => sumZ a (fun i => f i j)) := by
  induction a with
  | zero =>
    rw [sumZ_zero]
    symm
    exact sumZ_eq_zero (fun _ _ => rfl)
  | succ a ih =>
    rw [sumZ_succ, ih, ← sumZ_add]
    exact sumZ_congr (fun j _ => (sumZ_succ a (fun i => f i j)).symm)

private theorem sumZ_single {n k0 : ℕ} (f : ℕ → ℤ) (hk0 : k0 < n)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = 0) : sumZ n f = f k0 := by
  induction n with
  | zero => exact absurd hk0 (Nat.not_lt_zero k0)
  | succ n ih =>
    rw [sumZ_succ]
    by_cases hkn : k0 = n
    · subst hkn
      have h1 : sumZ k0 f = 0 :=
        sumZ_eq_zero (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))
      rw [h1, Int.zero_add]
    · have h1 : sumZ n f = f k0 :=
        ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)
      have h2 : f n = 0 := hzero n (Nat.lt_succ_self n) (Ne.symm hkn)
      rw [h1, h2, Int.add_zero]

private theorem sumZ_two {n k1 k2 : ℕ} (f : ℕ → ℤ) (hk1 : k1 < n) (hk2 : k2 < n)
    (hne : k1 ≠ k2) (hzero : ∀ k, k < n → k ≠ k1 → k ≠ k2 → f k = 0) :
    sumZ n f = f k1 + f k2 := by
  let g1 : ℕ → ℤ := fun k => if k = k1 then f k1 else 0
  let g2 : ℕ → ℤ := fun k => if k = k2 then f k2 else 0
  have hfg : sumZ n f = sumZ n (fun k => g1 k + g2 k) := by
    apply sumZ_congr; intro k hk
    show f k = (if k = k1 then f k1 else 0) + (if k = k2 then f k2 else 0)
    by_cases h1 : k = k1
    · subst h1; rw [if_pos rfl, if_neg hne, Int.add_zero]
    · by_cases h2 : k = k2
      · subst h2; rw [if_neg h1, if_pos rfl, Int.zero_add]
      · rw [if_neg h1, if_neg h2, Int.add_zero]; exact hzero k hk h1 h2
  rw [hfg, sumZ_add]
  have h1 : sumZ n g1 = f k1 := by
    rw [sumZ_single g1 hk1 (fun k _ h => if_neg h)]
    exact if_pos rfl
  have h2 : sumZ n g2 = f k2 := by
    rw [sumZ_single g2 hk2 (fun k _ h => if_neg h)]
    exact if_pos rfl
  rw [h1, h2]

private theorem sumZ_succ_left (n : ℕ) (f : ℕ → ℤ) :
    sumZ (n + 1) f = f 0 + sumZ n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    rw [sumZ_succ, sumZ_zero, sumZ_zero, Int.zero_add, Int.add_zero]
  | succ n ih =>
    rw [sumZ_succ, ih, sumZ_succ, Int.add_assoc]

private theorem sumZ_nonneg {n : ℕ} {f : ℕ → ℤ} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumZ_succ]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumZ_eq_zero_of_nonneg {n : ℕ} {f : ℕ → ℤ}
    (hnonneg : ∀ k, k < n → 0 ≤ f k) (hsum : sumZ n f = 0) :
    ∀ k, k < n → f k = 0 := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [sumZ_succ] at hsum
    have h1 : 0 ≤ sumZ n f := sumZ_nonneg (fun k hk => hnonneg k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f n := hnonneg n (Nat.lt_succ_self n)
    have hfn : f n = 0 := by omega
    have hs : sumZ n f = 0 := by omega
    intro k hk
    by_cases hkn : k = n
    · subst hkn; exact hfn
    · exact ih (fun j hj => hnonneg j (Nat.lt_succ_of_lt hj)) hs k (by omega)

/-! ### `sumN` lemmas -/

private theorem sumN_zero (f : ℕ → ℕ) : sumN 0 f = 0 := rfl

private theorem sumN_succ (n : ℕ) (f : ℕ → ℕ) : sumN (n + 1) f = sumN n f + f n := rfl

private theorem sumN_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ k, k < n → f k = g k) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n)]

private theorem sumN_eq_zero {n : ℕ} {f : ℕ → ℕ} (h : ∀ k, k < n → f k = 0) :
    sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n), Nat.add_zero]

private theorem sumN_add (n : ℕ) (f g : ℕ → ℕ) :
    sumN n (fun k => f k + g k) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, sumN_succ, ih]
    omega

private theorem sumN_swap (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    sumN a (fun i => sumN b (fun j => f i j)) =
      sumN b (fun j => sumN a (fun i => f i j)) := by
  induction a with
  | zero =>
    rw [sumN_zero]
    symm
    exact sumN_eq_zero (fun _ _ => rfl)
  | succ a ih =>
    rw [sumN_succ, ih, ← sumN_add]
    exact sumN_congr (fun j _ => (sumN_succ a (fun i => f i j)).symm)

private theorem sumN_swap_inner (a b c : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    sumN a (fun i => sumN b (fun j => sumN c (fun k => f i j k))) =
      sumN a (fun i => sumN c (fun k => sumN b (fun j => f i j k))) :=
  sumN_congr (fun i _ => sumN_swap b c (f i))

private theorem sumN_single {n k0 : ℕ} (f : ℕ → ℕ) (hk0 : k0 < n)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = 0) : sumN n f = f k0 := by
  induction n with
  | zero => exact absurd hk0 (Nat.not_lt_zero k0)
  | succ n ih =>
    rw [sumN_succ]
    by_cases hkn : k0 = n
    · subst hkn
      have h1 : sumN k0 f = 0 :=
        sumN_eq_zero (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))
      rw [h1, Nat.zero_add]
    · have h1 : sumN n f = f k0 :=
        ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)
      have h2 : f n = 0 := hzero n (Nat.lt_succ_self n) (Ne.symm hkn)
      rw [h1, h2, Nat.add_zero]

/-! ## Section 2: Part 1 — Graph Laplacian and Sandpile / Jacobian Group -/

private theorem lap_deg_zero (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u) (f : ℕ → ℤ) :
    sumZ n (lap n adj f) = 0 := by
  let S := sumZ n (lap n adj f)
  have hneg : S = -S := by
    calc S
        = sumZ n (fun v => sumZ n (fun u => (adj v u : ℤ) * (f v - f u))) := rfl
      _ = sumZ n (fun u => sumZ n (fun v => (adj v u : ℤ) * (f v - f u))) := sumZ_swap n n _
      _ = sumZ n (fun u => sumZ n (fun v => -((adj u v : ℤ) * (f u - f v)))) := by
          apply sumZ_congr; intro u hu
          apply sumZ_congr; intro v hv
          rw [hsym v u hv hu]
          have hsub : f v - f u = -(f u - f v) := by omega
          rw [hsub, Int.mul_neg]
      _ = -sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (f u - f v))) := by
          rw [← sumZ_neg]
          exact sumZ_congr (fun u _ => sumZ_neg n _)
      _ = -S := rfl
  omega

private theorem lap_bilinear_dirichlet (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u) (f g : ℕ → ℤ) :
    2 * sumZ n (fun v => f v * lap n adj g v) =
      sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (f u - f v) * (g u - g v))) := by
  let S := sumZ n (fun v => f v * lap n adj g v)
  have h1 : S = sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * f u * (g u - g v))) := by
    show sumZ n (fun v => f v * sumZ n (fun u => (adj v u : ℤ) * (g v - g u))) = _
    apply sumZ_congr; intro u _
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro v _
    rw [← Int.mul_assoc, Int.mul_comm (f u) (adj u v : ℤ)]
  have h2 : S = sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (-f v) * (g u - g v))) := by
    rw [h1, sumZ_swap n n]
    apply sumZ_congr; intro u hu
    apply sumZ_congr; intro v hv
    rw [hsym v u hv hu]
    have hsub : g v - g u = -(g u - g v) := by omega
    rw [hsub, Int.mul_neg, Int.mul_neg, Int.neg_mul]
  have h2S : 2 * S = S + S := by omega
  rw [h2S]
  conv_lhs => rw [h1]
  conv_lhs => arg 2; rw [← h1, h2]
  rw [← sumZ_add]
  apply sumZ_congr; intro u _
  rw [← sumZ_add]
  apply sumZ_congr; intro v _
  have hring : (adj u v : ℤ) * f u * (g u - g v) + (adj u v : ℤ) * (-f v) * (g u - g v) =
      (adj u v : ℤ) * (f u - f v) * (g u - g v) := by
    rw [← Int.add_mul, ← Int.mul_add, ← Int.sub_eq_add_neg]
  exact hring

private theorem lap_symm (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u) (f g : ℕ → ℤ) :
    sumZ n (fun v => f v * lap n adj g v) = sumZ n (fun v => g v * lap n adj f v) := by
  have h1 := lap_bilinear_dirichlet n adj hsym f g
  have h2 := lap_bilinear_dirichlet n adj hsym g f
  have heq :
      sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (f u - f v) * (g u - g v))) =
      sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (g u - g v) * (f u - f v))) := by
    apply sumZ_congr; intro u _
    apply sumZ_congr; intro v _
    rw [Int.mul_assoc, Int.mul_comm (f u - f v) (g u - g v), ← Int.mul_assoc]
  omega

private theorem int_sq_nonneg (x : ℤ) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg h' h'

private theorem lap_dirichlet_nonneg (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u) (f : ℕ → ℤ) :
    0 ≤ sumZ n (fun v => f v * lap n adj f v) := by
  have h := lap_bilinear_dirichlet n adj hsym f f
  have hnn : 0 ≤ sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (f u - f v) * (f u - f v))) := by
    apply sumZ_nonneg; intro u _
    apply sumZ_nonneg; intro v _
    rw [Int.mul_assoc]
    have ha : (0 : ℤ) ≤ (adj u v : ℤ) := Int.natCast_nonneg _
    have hsq : 0 ≤ (f u - f v) * (f u - f v) := int_sq_nonneg _
    exact Int.mul_nonneg ha hsq
  omega

private theorem lap_connected_ker (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u)
    (hconn : ∀ u v, u < n → v < n → ∃ w : List ℕ, adjWalk n adj u w v)
    (f : ℕ → ℤ) (hker : ∀ v, v < n → lap n adj f v = 0) :
    ∀ u v, u < n → v < n → f u = f v := by
  have hE0 : sumZ n (fun v => f v * lap n adj f v) = 0 :=
    sumZ_eq_zero (fun v hv => by rw [hker v hv, Int.mul_zero])
  have hdir := lap_bilinear_dirichlet n adj hsym f f
  rw [hE0, Int.mul_zero] at hdir
  have hsum0 : sumZ n (fun u => sumZ n (fun v => (adj u v : ℤ) * (f u - f v) * (f u - f v))) = 0 :=
    hdir.symm
  have hedge : ∀ u v, u < n → v < n → 0 < adj u v → f u = f v := by
    intro u v hu hv hadj
    have hrow0 : sumZ n (fun v' => (adj u v' : ℤ) * (f u - f v') * (f u - f v')) = 0 :=
      sumZ_eq_zero_of_nonneg
        (fun u' _ => sumZ_nonneg (fun v' _ => by
          rw [Int.mul_assoc]
          exact Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _)))
        hsum0 u hu
    have hterm0 : (adj u v : ℤ) * (f u - f v) * (f u - f v) = 0 :=
      sumZ_eq_zero_of_nonneg
        (fun v' _ => by
          rw [Int.mul_assoc]
          exact Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _))
        hrow0 v hv
    rw [Int.mul_assoc] at hterm0
    have hadj_ne : (adj u v : ℤ) ≠ 0 := by omega
    have hsq0 : (f u - f v) * (f u - f v) = 0 := by
      rcases Int.mul_eq_zero.mp hterm0 with h | h
      · exact absurd h hadj_ne
      · exact h
    have hdiff0 : f u - f v = 0 := by
      rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
    omega
  have hwalk : ∀ (w : List ℕ) (u v : ℕ), adjWalk n adj u w v → f u = f v := by
    intro w
    induction w with
    | nil =>
      intro u v ⟨_, huv⟩
      rw [huv]
    | cons x rest ih =>
      intro u v ⟨hu, hadj, hrest⟩
      have hx : x < n := by
        cases rest with
        | nil => exact hrest.1
        | cons y ys => exact hrest.1
      rw [hedge u x hu hx hadj]
      exact ih x v hrest
  intro u v hu hv
  rcases hconn u v hu hv with ⟨w, hw⟩
  exact hwalk w u v hw

private theorem part1_Kn (n : ℕ) (_hn : 2 ≤ n) (D : ℕ → ℤ) (hD : sumZ n D = 0) :
    ∃ f : ℕ → ℤ, ∀ v, v < n → lap n adjKn f v = (n : ℤ) * D v := by
  refine ⟨D, fun v hv => ?_⟩
  unfold lap adjKn
  have hcongr : sumZ n (fun u => ((if v = u then 0 else 1 : ℕ) : ℤ) * (D v - D u)) =
      sumZ n (fun u => D v - D u) := by
    apply sumZ_congr; intro u _
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [if_neg hvu]; simp
  rw [hcongr, sumZ_sub, sumZ_const, hD, Int.sub_zero]

private theorem lap_Cn_formula (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℤ) (v : ℕ) (hv : v < n) :
    lap n (adjCn n) f v = 2 * f v - f ((v + 1) % n) - f ((v + n - 1) % n) := by
  unfold lap adjCn
  have hk1 : (v + 1) % n < n := Nat.mod_lt _ (by omega)
  have hk2 : (v + n - 1) % n < n := Nat.mod_lt _ (by omega)
  have hne : (v + 1) % n ≠ (v + n - 1) % n := by
    intro heq
    have h1 : (v + 1) % n = if v + 1 < n then v + 1 else 0 := by
      by_cases h : v + 1 < n
      · rw [if_pos h, Nat.mod_eq_of_lt h]
      · have hvn : v + 1 = n := by omega
        rw [if_neg h, hvn, Nat.mod_self]
    have h2 : (v + n - 1) % n = if v = 0 then n - 1 else v - 1 := by
      by_cases h : v = 0
      · subst h; rw [if_pos rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · have hvn : v + n - 1 = (v - 1) + n := by omega
        rw [if_neg h, hvn, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at heq
    split at heq <;> split at heq <;> omega
  have htwo := sumZ_two
    (fun u => ((if (v + 1) % n = u ∨ (u + 1) % n = v then 1 else 0 : ℕ) : ℤ) * (f v - f u))
    hk1 hk2 hne (fun u hu h1 h2 => by
      rw [if_neg]
      · simp
      · intro hdisj
        rcases hdisj with ha | hb
        · exact h1 ha.symm
        · apply h2
          have hu1 : (u + 1) % n = if u + 1 < n then u + 1 else 0 := by
            by_cases h : u + 1 < n
            · rw [if_pos h, Nat.mod_eq_of_lt h]
            · have : u + 1 = n := by omega
              rw [if_neg h, this, Nat.mod_self]
          have hv2 : (v + n - 1) % n = if v = 0 then n - 1 else v - 1 := by
            by_cases h : v = 0
            · subst h; rw [if_pos rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            · have : v + n - 1 = (v - 1) + n := by omega
              rw [if_neg h, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hu1] at hb
          rw [hv2]
          split at hb <;> split <;> omega)
  rw [htwo]
  have hcond1 : (v + 1) % n = (v + 1) % n ∨ ((v + 1) % n + 1) % n = v := Or.inl rfl
  have hcond2 : (v + 1) % n = (v + n - 1) % n ∨ ((v + n - 1) % n + 1) % n = v := by
    right
    have hv2 : (v + n - 1) % n = if v = 0 then n - 1 else v - 1 := by
      by_cases h : v = 0
      · subst h; rw [if_pos rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · have : v + n - 1 = (v - 1) + n := by omega
        rw [if_neg h, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hv2]
    by_cases h : v = 0
    · subst h; rw [if_pos rfl]; have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · rw [if_neg h]; have : v - 1 + 1 = v := by omega
      rw [this, Nat.mod_eq_of_lt hv]
  rw [if_pos hcond1, if_pos hcond2]
  simp only [Int.ofNat_one, Int.one_mul]
  omega

private theorem part1_Cn_inv_vanishes (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℤ) :
    sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) % (n : ℤ) = 0 := by
  have hform : sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) =
      (n : ℤ) * (f (n - 1) - f 0) := by
    have hcongr : sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) =
        sumZ n (fun i => 2 * ((i : ℤ) * f i) - (i : ℤ) * f ((i + 1) % n) -
          (i : ℤ) * f ((i + n - 1) % n)) := by
      apply sumZ_congr; intro i hi
      rw [lap_Cn_formula n hn f i hi]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm (i : ℤ) (2 * f i),
          Int.mul_assoc, Int.mul_comm (f i) (i : ℤ)]
    rw [hcongr, sumZ_sub, sumZ_sub, sumZ_mul_left]
    -- Compute S1 = ∑_{i < n} i * f((i+1)%n)
    have hS1 : sumZ n (fun i => (i : ℤ) * f ((i + 1) % n)) =
        sumZ (n - 1) (fun i => (i : ℤ) * f (i + 1)) + ((n - 1 : ℕ) : ℤ) * f 0 := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hn1]
      rw [sumZ_succ]
      have hlast : (n - 1 + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      rw [hlast]
      congr 1
      apply sumZ_congr; intro i hi
      rw [Nat.mod_eq_of_lt (by omega)]
    -- Compute S2 = ∑_{i < n} i * f((i+n-1)%n)
    have hS2 : sumZ n (fun i => (i : ℤ) * f ((i + n - 1) % n)) =
        sumZ (n - 1) (fun i => ((i + 1 : ℕ) : ℤ) * f i) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hn1]
      rw [sumZ_succ_left]
      simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add]
      apply sumZ_congr; intro i hi
      have hmod : (i + 1 + n - 1) % n = i := by
        have : i + 1 + n - 1 = i + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
    -- Express ∑_{i < n} i * f i in two ways
    have hM1 : sumZ n (fun i => (i : ℤ) * f i) =
        sumZ (n - 1) (fun i => ((i + 1 : ℕ) : ℤ) * f (i + 1)) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1]
      rw [sumZ_succ_left]
      simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add]
    have hM2 : sumZ n (fun i => (i : ℤ) * f i) =
        sumZ (n - 1) (fun i => (i : ℤ) * f i) + ((n - 1 : ℕ) : ℤ) * f (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1]
      rw [sumZ_succ]
    have hdiff1 : sumZ n (fun i => (i : ℤ) * f i) - sumZ (n - 1) (fun i => (i : ℤ) * f (i + 1)) =
        sumZ (n - 1) (fun i => f (i + 1)) := by
      rw [hM1, ← sumZ_sub]
      apply sumZ_congr; intro i _
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
    have hdiff2 : sumZ n (fun i => (i : ℤ) * f i) -
        sumZ (n - 1) (fun i => ((i + 1 : ℕ) : ℤ) * f i) =
        ((n - 1 : ℕ) : ℤ) * f (n - 1) - sumZ (n - 1) (fun i => f i) := by
      rw [hM2]
      have hsub : sumZ (n - 1) (fun i => (i : ℤ) * f i) -
          sumZ (n - 1) (fun i => ((i + 1 : ℕ) : ℤ) * f i) =
          -sumZ (n - 1) (fun i => f i) := by
        rw [← sumZ_sub, ← sumZ_neg]
        apply sumZ_congr; intro i _
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
        omega
      omega
    have hshift : sumZ (n - 1) (fun i => f (i + 1)) - sumZ (n - 1) (fun i => f i) =
        f (n - 1) - f 0 := by
      have hA : sumZ n f = f 0 + sumZ (n - 1) (fun i => f (i + 1)) := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1]
        exact sumZ_succ_left (n - 1) f
      have hB : sumZ n f = sumZ (n - 1) (fun i => f i) + f (n - 1) := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hn1]
        exact sumZ_succ (n - 1) f
      omega
    have hnm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hS1, hS2]
    have hcomb : 2 * sumZ n (fun i => (i : ℤ) * f i) -
        (sumZ (n - 1) (fun i => (i : ℤ) * f (i + 1)) + ((n - 1 : ℕ) : ℤ) * f 0) -
        sumZ (n - 1) (fun i => ((i + 1 : ℕ) : ℤ) * f i) =
        ((n - 1 : ℕ) : ℤ) * f (n - 1) + f (n - 1) - f 0 - ((n - 1 : ℕ) : ℤ) * f 0 := by
      omega
    rw [hcomb, hnm1, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub]
    omega
  rw [hform, Int.mul_emod_right]

private theorem part1_Cn_ker_eq_im (n : ℕ) (hn : 3 ≤ n) (D : ℕ → ℤ)
    (hD0 : sumZ n D = 0)
    (hinv : sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0) :
    ∃ f : ℕ → ℤ, ∀ v, v < n → lap n (adjCn n) f v = D v := by
  let q : ℤ := sumZ n (fun i => (i : ℤ) * D i) / (n : ℤ)
  have hq : (n : ℤ) * q = sumZ n (fun i => (i : ℤ) * D i) := by
    have hdm := Int.emod_def (sumZ n (fun i => (i : ℤ) * D i)) (n : ℤ)
    have hqdef : q = sumZ n (fun i => (i : ℤ) * D i) / (n : ℤ) := rfl
    rw [hinv, ← hqdef] at hdm
    omega
  let s : ℕ → ℤ := fun k => -q - sumZ (k + 1) D
  let f : ℕ → ℤ := fun k => sumZ k s
  have hfn : f n = 0 := by
    have hdouble : sumZ n (fun k => sumZ (k + 1) D) =
        sumZ n (fun j => ((n - j : ℕ) : ℤ) * D j) := by
      have htri : sumZ n (fun k => sumZ (k + 1) D) =
          sumZ n (fun k => sumZ n (fun j => if j ≤ k then D j else 0)) := by
        apply sumZ_congr; intro k hk
        have h1 : sumZ (k + 1) D = sumZ (k + 1) (fun j => if j ≤ k then D j else 0) :=
          sumZ_congr (fun j hj => by rw [if_pos (by omega)])
        rw [h1]
        have hlen : n = (k + 1) + (n - (k + 1)) := by omega
        have hsplit : ∀ (a b : ℕ) (g : ℕ → ℤ),
            sumZ (a + b) g = sumZ a g + sumZ b (fun t => g (a + t)) := by
          intro a b g
          induction b with
          | zero => rw [Nat.add_zero, sumZ_zero, Int.add_zero]
          | succ b ih => rw [Nat.add_succ, sumZ_succ, sumZ_succ, ih, Int.add_assoc]
        conv_rhs => arg 1; rw [hlen]
        rw [hsplit (k + 1) (n - (k + 1))]
        have h0 : sumZ (n - (k + 1)) (fun t => if k + 1 + t ≤ k then D (k + 1 + t) else 0) = 0 :=
          sumZ_eq_zero (fun t _ => by rw [if_neg (by omega)])
        rw [h0, Int.add_zero]
      rw [htri, sumZ_swap n n]
      apply sumZ_congr; intro j hj
      have hcnt : sumZ n (fun k => if j ≤ k then D j else 0) = ((n - j : ℕ) : ℤ) * D j := by
        have hsplit : ∀ (a b : ℕ) (g : ℕ → ℤ),
            sumZ (a + b) g = sumZ a g + sumZ b (fun t => g (a + t)) := by
          intro a b g
          induction b with
          | zero => rw [Nat.add_zero, sumZ_zero, Int.add_zero]
          | succ b ih => rw [Nat.add_succ, sumZ_succ, sumZ_succ, ih, Int.add_assoc]
        have hlen : n = j + (n - j) := by omega
        conv_lhs => arg 1; rw [hlen]
        rw [hsplit j (n - j)]
        have h0 : sumZ j (fun k => if j ≤ k then D j else 0) = 0 :=
          sumZ_eq_zero (fun k hk => by rw [if_neg (by omega)])
        have h1 : sumZ (n - j) (fun t => if j ≤ j + t then D j else 0) =
            sumZ (n - j) (fun _ => D j) :=
          sumZ_congr (fun t _ => by rw [if_pos (by omega)])
        rw [h0, Int.zero_add, h1, sumZ_const]
      exact hcnt
    show sumZ n (fun k => -q - sumZ (k + 1) D) = 0
    rw [sumZ_sub, sumZ_const, hdouble]
    have hsplit_nj : sumZ n (fun j => ((n - j : ℕ) : ℤ) * D j) =
        (n : ℤ) * sumZ n D - sumZ n (fun j => (j : ℤ) * D j) := by
      rw [← sumZ_mul_left, ← sumZ_sub]
      apply sumZ_congr; intro j hj
      have hsub : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
      rw [hsub, Int.sub_mul]
    rw [hsplit_nj, hD0, Int.mul_zero, Int.zero_sub, Int.mul_neg]
    omega
  have hf_ge1 : ∀ v, 1 ≤ v → v < n → lap n (adjCn n) f v = D v := by
    intro v hv1 hvn
    rw [lap_Cn_formula n hn f v hvn]
    have hprev : (v + n - 1) % n = v - 1 := by
      have : v + n - 1 = (v - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev]
    have hfv : f v = f (v - 1) + s (v - 1) := by
      have : v = (v - 1) + 1 := by omega
      conv_lhs => rw [this]
      rfl
    by_cases hlast : v + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      have hfv1 : f (v + 1) = f v + s v := rfl
      rw [hfv1]
      have hs : s (v - 1) - s v = D v := by
        show (-q - sumZ ((v - 1) + 1) D) - (-q - sumZ (v + 1) D) = D v
        have hvv : (v - 1) + 1 = v := by omega
        rw [hvv, sumZ_succ]
        omega
      omega
    · have hvn1 : v + 1 = n := by omega
      rw [hvn1, Nat.mod_self]
      have hf0 : f 0 = 0 := rfl
      have hfv1 : f n = f v + s v := by rw [← hvn1]; rfl
      rw [hf0]
      have hs : s (v - 1) - s v = D v := by
        show (-q - sumZ ((v - 1) + 1) D) - (-q - sumZ (v + 1) D) = D v
        have hvv : (v - 1) + 1 = v := by omega
        rw [hvv, sumZ_succ]
        omega
      omega
  refine ⟨f, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    have hsymCn : ∀ u w, u < n → w < n → adjCn n u w = adjCn n w u := by
      intro u w _ _
      unfold adjCn
      by_cases h : (u + 1) % n = w ∨ (w + 1) % n = u
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    have hL0 := lap_deg_zero n (adjCn n) hsymCn f
    have hn1 : n = (n - 1) + 1 := by omega
    have hL1 : sumZ n (lap n (adjCn n) f) =
        lap n (adjCn n) f 0 + sumZ (n - 1) (fun k => lap n (adjCn n) f (k + 1)) := by
      conv_lhs => arg 1; rw [hn1]
      exact sumZ_succ_left (n - 1) _
    have hD1 : sumZ n D = D 0 + sumZ (n - 1) (fun k => D (k + 1)) := by
      conv_lhs => arg 1; rw [hn1]
      exact sumZ_succ_left (n - 1) _
    have htail : sumZ (n - 1) (fun k => lap n (adjCn n) f (k + 1)) =
        sumZ (n - 1) (fun k => D (k + 1)) :=
      sumZ_congr (fun k hk => hf_ge1 (k + 1) (by omega) (by omega))
    omega
  · exact hf_ge1 v (by omega) hv

private theorem part1_Cn_inv_surj (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr : r < n) :
    ∃ D : ℕ → ℤ, sumZ n D = 0 ∧
      sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ) := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨fun _ => 0, sumZ_eq_zero (fun _ _ => rfl), ?_⟩
    rw [sumZ_eq_zero (fun _ _ => Int.mul_zero _)]
    rfl
  · let D : ℕ → ℤ := fun i => if i = r then 1 else if i = 0 then -1 else 0
    refine ⟨D, ?_, ?_⟩
    · have htwo := sumZ_two D hr (by omega : 0 < n) hr0 (fun k _ h1 h2 => by
        show (if k = r then 1 else if k = 0 then -1 else 0) = 0
        rw [if_neg h1, if_neg h2])
      rw [htwo]
      show (if r = r then (1 : ℤ) else if r = 0 then -1 else 0) +
           (if 0 = r then (1 : ℤ) else if 0 = 0 then -1 else 0) = 0
      rw [if_pos rfl, if_neg (Ne.symm hr0), if_pos rfl]
      omega
    · have hsingle := sumZ_single (fun i => (i : ℤ) * D i) hr (fun k _ hkr => by
        show (k : ℤ) * (if k = r then 1 else if k = 0 then -1 else 0) = 0
        rw [if_neg hkr]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [if_neg hk0, Int.mul_zero])
      rw [hsingle]
      show ((r : ℤ) * (if r = r then 1 else if r = 0 then -1 else 0)) % (n : ℤ) = (r : ℤ)
      rw [if_pos rfl, Int.mul_one]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)

/-! ## Section 3: Part 2 — Higher-Rank `H`-Bundles and Spanning-Tree Trivialization -/

private def treeGauge {H : Type} (one : H) (mul : H → H → H) (inv : H → H)
    (r : ℕ) (parent : ℕ → ℕ) (A : ℕ → ℕ → H) : ℕ → ℕ → H
  | 0, _ => one
  | fuel + 1, v =>
      if v = r then one
      else mul (treeGauge one mul inv r parent A fuel (parent v)) (inv (A v (parent v)))

private theorem part2_bundles
    (H : Type) (one : H) (mul : H → H → H) (inv : H → H)
    (hmul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone_mul : ∀ x, mul one x = x)
    (hmul_one : ∀ x, mul x one = x)
    (hinv_mul : ∀ x, mul (inv x) x = one)
    (hmul_inv : ∀ x, mul x (inv x) = one) :
    let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
      fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
    (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
    (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
      gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
        gaugeAct g1 (gaugeAct g2 A) u v) ∧
    (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
      (∀ u v, u < n → v < n → A v u = inv (A u v)) →
      (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
    (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
      (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
      (∀ A : ℕ → ℕ → H,
        ∃ g : ℕ → H, g r = one ∧
          (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
          (∀ g' : ℕ → H, g' r = one →
            (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
            ∀ v, v < n → g' v = g v)) ∧
      (∀ A1 A2 : ℕ → ℕ → H,
        (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
        (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
        ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
         (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
      ((∀ x y, mul x y = mul y x) →
        ∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∀ u v, u < n → v < n → A1 u v = A2 u v)))) := by
  intro gaugeAct
  have hinv_unique : ∀ x y : H, mul x y = one → y = inv x := by
    intro x y hxy
    calc y = mul one y := (hone_mul y).symm
      _ = mul (mul (inv x) x) y := by rw [hinv_mul x]
      _ = mul (inv x) (mul x y) := hmul_assoc _ _ _
      _ = mul (inv x) one := by rw [hxy]
      _ = inv x := hmul_one _
  have hinv_one : inv one = one := (hinv_unique one one (hmul_one one)).symm
  have hinv_mul_rev : ∀ x y : H, inv (mul x y) = mul (inv y) (inv x) := by
    intro x y
    symm
    apply hinv_unique
    calc mul (mul x y) (mul (inv y) (inv x))
        = mul x (mul y (mul (inv y) (inv x))) := hmul_assoc _ _ _
      _ = mul x (mul (mul y (inv y)) (inv x)) := by rw [hmul_assoc]
      _ = mul x (mul one (inv x)) := by rw [hmul_inv]
      _ = mul x (inv x) := by rw [hone_mul]
      _ = one := hmul_inv x
  have hinv_inv : ∀ x : H, inv (inv x) = x := by
    intro x
    symm
    exact hinv_unique (inv x) x (hinv_mul x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 2a(i): Identity gauge
    intro A u v
    show mul one (mul (A u v) (inv one)) = A u v
    rw [hone_mul, hinv_one, hmul_one]
  · -- 2a(ii): Composition of gauges
    intro g1 g2 A u v
    show mul (mul (g1 u) (g2 u)) (mul (A u v) (inv (mul (g1 v) (g2 v)))) =
      mul (g1 u) (mul (mul (g2 u) (mul (A u v) (inv (g2 v)))) (inv (g1 v)))
    rw [hinv_mul_rev, hmul_assoc, hmul_assoc, hmul_assoc]
  · -- 2a(iii): Cocycle symmetry preservation
    intro n g A hA u v hu hv
    show mul (g v) (mul (A v u) (inv (g u))) = inv (mul (g u) (mul (A u v) (inv (g v))))
    rw [hA u v hu hv, hinv_mul_rev, hinv_mul_rev, hinv_inv, hmul_assoc]
  · -- 2b, 2c, 2d: Spanning-tree trivialization & moduli identification
    intro n r parent depth htree
    -- Helper: strong induction on depth for vertices < n
    have hind : ∀ (P : ℕ → Prop),
        P r →
        (∀ v, v < n → v ≠ r → P (parent v) → P v) →
        ∀ v, v < n → P v := by
      intro P hPr hstep
      have haux : ∀ d v, v < n → depth v ≤ d → P v := by
        intro d
        induction d with
        | zero =>
          intro v hv hd
          by_cases hvr : v = r
          · rw [hvr]; exact hPr
          · have hlt := (htree v hv hvr).2
            omega
        | succ d ih =>
          intro v hv hd
          by_cases hvr : v = r
          · rw [hvr]; exact hPr
          · have ⟨hp_lt, hp_dep⟩ := htree v hv hvr
            exact hstep v hv hvr (ih (parent v) hp_lt (by omega))
      intro v hv
      exact haux (depth v) v hv (Nat.le_refl _)
    refine ⟨?_, ?_, ?_⟩
    · -- 2b: Existence and uniqueness of normalized spanning-tree trivialization
      intro A
      have hfuel_indep : ∀ d v f1 f2, v < n → depth v ≤ d → depth v < f1 → depth v < f2 →
          treeGauge one mul inv r parent A f1 v = treeGauge one mul inv r parent A f2 v := by
        intro d
        induction d with
        | zero =>
          intro v f1 f2 hv hd hf1 hf2
          cases f1 with
          | zero => omega
          | succ f1 =>
            cases f2 with
            | zero => omega
            | succ f2 =>
              unfold treeGauge
              by_cases hvr : v = r
              · rw [if_pos hvr, if_pos hvr]
              · have := (htree v hv hvr).2; omega
        | succ d ih =>
          intro v f1 f2 hv hd hf1 hf2
          cases f1 with
          | zero => omega
          | succ f1 =>
            cases f2 with
            | zero => omega
            | succ f2 =>
              unfold treeGauge
              by_cases hvr : v = r
              · rw [if_pos hvr, if_pos hvr]
              · rw [if_neg hvr, if_neg hvr]
                have ⟨hp_lt, hp_dep⟩ := htree v hv hvr
                rw [ih (parent v) f1 f2 hp_lt (by omega) (by omega) (by omega)]
      let g : ℕ → H := fun v => treeGauge one mul inv r parent A (depth v + 1) v
      have hgr : g r = one := by
        show treeGauge one mul inv r parent A (depth r + 1) r = one
        unfold treeGauge
        rw [if_pos rfl]
      have hgtriv : ∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one := by
        intro v hv hvr
        have ⟨hp_lt, hp_dep⟩ := htree v hv hvr
        have hgv : g v = mul (g (parent v)) (inv (A v (parent v))) := by
          show treeGauge one mul inv r parent A (depth v + 1) v = _
          unfold treeGauge
          rw [if_neg hvr]
          congr 1
          exact hfuel_indep (depth (parent v)) (parent v) (depth v) (depth (parent v) + 1)
            hp_lt (Nat.le_refl _) hp_dep (Nat.lt_succ_self _)
        show mul (g v) (mul (A v (parent v)) (inv (g (parent v)))) = one
        rw [hgv, hmul_assoc, ← hmul_assoc (inv (A v (parent v))),
            hinv_mul, hone_mul, hmul_inv]
      refine ⟨g, hgr, hgtriv, ?_⟩
      intro g' hg'r hg'triv
      apply hind (fun v => g' v = g v)
      · rw [hg'r, hgr]
      · intro v hv hvr ihp
        have h1 : mul (g' v) (mul (A v (parent v)) (inv (g' (parent v)))) = one :=
          hg'triv v hv hvr
        have h2 : mul (g v) (mul (A v (parent v)) (inv (g (parent v)))) = one :=
          hgtriv v hv hvr
        rw [ihp] at h1
        let M := mul (A v (parent v)) (inv (g (parent v)))
        have hcancel : ∀ x y : H, mul x M = one → mul y M = one → x = y := by
          intro x y hx hy
          calc x = mul x one := (hmul_one x).symm
            _ = mul x (mul M (inv M)) := by rw [hmul_inv]
            _ = mul (mul x M) (inv M) := (hmul_assoc _ _ _).symm
            _ = mul one (inv M) := by rw [hx]
            _ = mul (mul y M) (inv M) := by rw [hy]
            _ = mul y (mul M (inv M)) := hmul_assoc _ _ _
            _ = mul y one := by rw [hmul_inv]
            _ = y := hmul_one y
        exact hcancel (g' v) (g v) h1 h2
    · -- 2c: Moduli identification Bun_H(G) ≅ H^{E \ T} / Conj(H)
      intro A1 A2 hA1 hA2
      constructor
      · intro ⟨g, hg⟩
        have hconst : ∀ v, v < n → g v = g r := by
          apply hind (fun v => g v = g r) rfl
          intro v hv hvr ihp
          have ⟨hp_lt, _⟩ := htree v hv hvr
          have heq := hg v (parent v) hv hp_lt
          dsimp only [gaugeAct] at heq
          rw [hA1 v hv hvr, hA2 v hv hvr] at heq
          show g v = g r
          have h1 : mul (g v) (inv (g (parent v))) = one := by
            calc mul (g v) (inv (g (parent v)))
                = mul (g v) (mul one (inv (g (parent v)))) := by rw [hone_mul]
              _ = one := heq
          calc g v = mul (g v) one := (hmul_one _).symm
            _ = mul (g v) (mul (inv (g (parent v))) (g (parent v))) := by rw [hinv_mul]
            _ = mul (mul (g v) (inv (g (parent v)))) (g (parent v)) := (hmul_assoc _ _ _).symm
            _ = mul one (g (parent v)) := by rw [h1]
            _ = g (parent v) := hone_mul _
            _ = g r := ihp
        refine ⟨g r, fun u v hu hv => ?_⟩
        rw [← hg u v hu hv]
        show mul (g u) (mul (A1 u v) (inv (g v))) = mul (g r) (mul (A1 u v) (inv (g r)))
        rw [hconst u hu, hconst v hv]
      · intro ⟨h, hh⟩
        refine ⟨fun _ => h, fun u v hu hv => (hh u v hu hv).symm⟩
    · -- 2d: Abelian specialization
      intro hcomm A1 A2 hA1 hA2
      constructor
      · intro ⟨g, hg⟩
        have hconst : ∀ v, v < n → g v = g r := by
          apply hind (fun v => g v = g r) rfl
          intro v hv hvr ihp
          have ⟨hp_lt, _⟩ := htree v hv hvr
          have heq := hg v (parent v) hv hp_lt
          dsimp only [gaugeAct] at heq
          rw [hA1 v hv hvr, hA2 v hv hvr] at heq
          have h1 : mul (g v) (inv (g (parent v))) = one := by
            calc mul (g v) (inv (g (parent v)))
                = mul (g v) (mul one (inv (g (parent v)))) := by rw [hone_mul]
              _ = one := heq
          calc g v = mul (g v) one := (hmul_one _).symm
            _ = mul (g v) (mul (inv (g (parent v))) (g (parent v))) := by rw [hinv_mul]
            _ = mul (mul (g v) (inv (g (parent v)))) (g (parent v)) := (hmul_assoc _ _ _).symm
            _ = mul one (g (parent v)) := by rw [h1]
            _ = g (parent v) := hone_mul _
            _ = g r := ihp
        intro u v hu hv
        have heq := hg u v hu hv
        rw [← heq]
        show A1 u v = mul (g u) (mul (A1 u v) (inv (g v)))
        rw [hconst u hu, hconst v hv, hcomm (A1 u v) (inv (g r)),
            ← hmul_assoc, hmul_inv, hone_mul]
      · intro heq
        refine ⟨fun _ => one, fun u v hu hv => ?_⟩
        show mul one (mul (A1 u v) (inv one)) = A2 u v
        rw [hone_mul, hinv_one, hmul_one, heq u v hu hv]

/-! ## Section 4: Part 3 — Rank-2 `GL₂(ℚ)`-Bundles, Determinant & Wilson-Loop Traces -/

private theorem rat_add_left_comm (a b c : ℚ) : a + (b + c) = b + (a + c) := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]

private theorem rat_mul_left_comm (a b c : ℚ) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_sub_mul (a b c : ℚ) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : ℚ) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_neg_add (a b : ℚ) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [Rat.add_assoc, rat_add_left_comm b (-a) (-b), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add, Rat.add_neg_cancel]
  calc -(a + b) = -(a + b) + 0 := (Rat.add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (Rat.add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [Rat.neg_add_cancel]
    _ = -a + -b := Rat.zero_add _

private theorem rat_add4_rearr (a b c d : ℚ) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, rat_add_left_comm b c d, ← Rat.add_assoc]

private theorem mat2Mul_assoc (A B C : ℚ × ℚ × ℚ × ℚ) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  unfold mat2Mul
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · simp only [Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
    exact rat_add4_rearr _ _ _ _

private theorem mat2Mul_one_left (A : ℚ × ℚ × ℚ × ℚ) : mat2Mul mat2One A = A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  unfold mat2Mul mat2One
  simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]

private theorem mat2Mul_one_right (A : ℚ × ℚ × ℚ × ℚ) : mat2Mul A mat2One = A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  unfold mat2Mul mat2One
  simp only [Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.zero_add]

private theorem mat2Det_one : mat2Det mat2One = 1 := by
  unfold mat2Det mat2One
  simp only [Rat.mul_one, Rat.mul_zero]
  rw [Rat.sub_eq_add_neg]
  change (1 : ℚ) + 0 = 1
  exact Rat.add_zero 1

private theorem mat2Det_mul (A B : ℚ × ℚ × ℚ × ℚ) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  unfold mat2Det mat2Mul
  simp only [Rat.add_mul, Rat.mul_add, rat_sub_mul, rat_mul_sub]
  -- Cancel the two cross terms a*e*b*g and b*g*a*e, etc.
  have hL :
      ((a * e) * (c * f) + (b * g) * (c * f)) + ((a * e) * (d * h) + (b * g) * (d * h)) -
      (((a * f) * (c * e) + (b * h) * (c * e)) + ((a * f) * (d * g) + (b * h) * (d * g))) =
      ((a * d) * (e * h) - (b * c) * (e * h)) - ((a * d) * (f * g) - (b * c) * (f * g)) := by
    have t1 : (a * e) * (c * f) = (a * f) * (c * e) := by
      rw [Rat.mul_assoc, rat_mul_left_comm e c f, Rat.mul_comm e f,
          ← rat_mul_left_comm f c e, ← Rat.mul_assoc]
    have t2 : (b * g) * (d * h) = (b * h) * (d * g) := by
      rw [Rat.mul_assoc, rat_mul_left_comm g d h, Rat.mul_comm g h,
          ← rat_mul_left_comm h d g, ← Rat.mul_assoc]
    have t3 : (a * e) * (d * h) = (a * d) * (e * h) := by
      rw [Rat.mul_assoc, rat_mul_left_comm e d h, ← Rat.mul_assoc]
    have t4 : (b * g) * (c * f) = (b * c) * (f * g) := by
      rw [Rat.mul_assoc, rat_mul_left_comm g c f, Rat.mul_comm g f, ← Rat.mul_assoc]
    have t5 : (a * f) * (d * g) = (a * d) * (f * g) := by
      rw [Rat.mul_assoc, rat_mul_left_comm f d g, ← Rat.mul_assoc]
    have t6 : (b * h) * (c * e) = (b * c) * (e * h) := by
      rw [Rat.mul_assoc, rat_mul_left_comm h c e, Rat.mul_comm h e, ← Rat.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6]
    let X1 := (a * f) * (c * e)
    let X2 := (b * h) * (d * g)
    let P1 := (a * d) * (e * h)
    let P2 := (b * c) * (f * g)
    let N1 := (b * c) * (e * h)
    let N2 := (a * d) * (f * g)
    show ((X1 + P2) + (P1 + X2)) - ((X1 + N1) + (N2 + X2)) = (P1 - N1) - (N2 - P2)
    have hneg_neg : ∀ x : ℚ, -(-x) = x := by
      intro x
      calc -(-x) = -(-x) + 0 := (Rat.add_zero _).symm
        _ = -(-x) + (-x + x) := by rw [Rat.neg_add_cancel]
        _ = (-(-x) + -x) + x := (Rat.add_assoc _ _ _).symm
        _ = 0 + x := by rw [Rat.neg_add_cancel]
        _ = x := Rat.zero_add _
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        rat_neg_add, rat_neg_add, rat_neg_add, rat_neg_add, hneg_neg]
    -- Rearrange both sides to (P1 + -N2) + (-N1 + P2)
    have hkill : ((X1 + P2) + (P1 + X2)) + ((-X1 + -N1) + (-N2 + -X2)) =
        (P1 + -N1) + (-N2 + P2) := by
      calc ((X1 + P2) + (P1 + X2)) + ((-X1 + -N1) + (-N2 + -X2))
          = ((X1 + -X1) + (P2 + -N1)) + ((P1 + -N2) + (X2 + -X2)) := by
              rw [rat_add4_rearr (X1 + P2) (P1 + X2) (-X1 + -N1) (-N2 + -X2),
                  rat_add4_rearr X1 P2 (-X1) (-N1),
                  rat_add4_rearr P1 X2 (-N2) (-X2)]
        _ = (0 + (P2 + -N1)) + ((P1 + -N2) + 0) := by
              rw [Rat.add_neg_cancel, Rat.add_neg_cancel]
        _ = (P2 + -N1) + (P1 + -N2) := by rw [Rat.zero_add, Rat.add_zero]
        _ = (P1 + -N2) + (-N1 + P2) := by rw [Rat.add_comm (P2 + -N1), Rat.add_comm P2 (-N1)]
        _ = (P1 + -N1) + (-N2 + P2) := rat_add4_rearr P1 (-N2) (-N1) P2
    exact hkill
  exact hL

private theorem mat2Tr_mul_comm (A B : ℚ × ℚ × ℚ × ℚ) :
    mat2Tr (mat2Mul A B) = mat2Tr (mat2Mul B A) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  show (a * e + b * g) + (c * f + d * h) = (e * a + f * c) + (g * b + h * d)
  rw [Rat.mul_comm a e, Rat.mul_comm b g, Rat.mul_comm c f, Rat.mul_comm d h]
  exact rat_add4_rearr (e * a) (g * b) (f * c) (h * d)

private theorem part3_gl2_bundles
    (n : ℕ) (A : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) (g ginv : ℕ → ℚ × ℚ × ℚ × ℚ)
    (hA : ∀ u v, u < n → v < n → mat2Mul (A u v) (A v u) = mat2One)
    (hg : ∀ v, v < n → mat2Mul (g v) (ginv v) = mat2One ∧
                        mat2Mul (ginv v) (g v) = mat2One) :
    let A' : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ :=
      fun u v => mat2Mul (g u) (mat2Mul (A u v) (ginv v))
    (∀ u v, u < n → v < n →
      mat2Mul (A' u v) (A' v u) = mat2One ∧
      mat2Det (A' u v) = mat2Det (g u) * mat2Det (A u v) * mat2Det (ginv v) ∧
      mat2Det (g v) * mat2Det (ginv v) = 1) ∧
    (∀ (u0 : ℕ) (mid : List ℕ),
      u0 < n → (∀ v, v ∈ mid → v < n) →
      hol2 A' u0 (mid ++ [u0]) =
        mat2Mul (g u0) (mat2Mul (hol2 A u0 (mid ++ [u0])) (ginv u0)) ∧
      mat2Tr (hol2 A' u0 (mid ++ [u0])) = mat2Tr (hol2 A u0 (mid ++ [u0]))) := by
  intro A'
  constructor
  · intro u v hu hv
    refine ⟨?_, ?_, ?_⟩
    · show mat2Mul (mat2Mul (g u) (mat2Mul (A u v) (ginv v)))
                   (mat2Mul (g v) (mat2Mul (A v u) (ginv u))) = mat2One
      rw [mat2Mul_assoc (g u), mat2Mul_assoc (A u v), ← mat2Mul_assoc (ginv v) (g v),
          (hg v hv).2, mat2Mul_one_left, ← mat2Mul_assoc (A u v) (A v u),
          hA u v hu hv, mat2Mul_one_left, (hg u hu).1]
    · show mat2Det (mat2Mul (g u) (mat2Mul (A u v) (ginv v))) = _
      rw [mat2Det_mul, mat2Det_mul, Rat.mul_assoc]
    · rw [← mat2Det_mul, (hg v hv).1, mat2Det_one]
  · have hopen : ∀ (mid : List ℕ) (u0 u1 : ℕ),
        u0 < n → u1 < n → (∀ v, v ∈ mid → v < n) →
        hol2 A' u0 (mid ++ [u1]) =
          mat2Mul (g u0) (mat2Mul (hol2 A u0 (mid ++ [u1])) (ginv u1)) := by
      intro mid
      induction mid with
      | nil =>
        intro u0 u1 _ _ _
        show mat2Mul (A' u0 u1) mat2One =
          mat2Mul (g u0) (mat2Mul (mat2Mul (A u0 u1) mat2One) (ginv u1))
        rw [mat2Mul_one_right, mat2Mul_one_right]
      | cons w rest ih =>
        intro u0 u1 hu0 hu1 hmem
        have hw : w < n := hmem w (by simp)
        have hrest : ∀ v, v ∈ rest → v < n := fun v hv => hmem v (by simp [hv])
        show mat2Mul (A' u0 w) (hol2 A' w (rest ++ [u1])) =
          mat2Mul (g u0) (mat2Mul (mat2Mul (A u0 w) (hol2 A w (rest ++ [u1]))) (ginv u1))
        rw [ih w u1 hw hu1 hrest]
        show mat2Mul (mat2Mul (g u0) (mat2Mul (A u0 w) (ginv w)))
                     (mat2Mul (g w) (mat2Mul (hol2 A w (rest ++ [u1])) (ginv u1))) = _
        rw [mat2Mul_assoc (g u0), mat2Mul_assoc (A u0 w), ← mat2Mul_assoc (ginv w) (g w),
            (hg w hw).2, mat2Mul_one_left, mat2Mul_assoc (A u0 w)]
    intro u0 mid hu0 hmid
    have hconj := hopen mid u0 u0 hu0 hu0 hmid
    refine ⟨hconj, ?_⟩
    rw [hconj, mat2Tr_mul_comm, mat2Mul_assoc, (hg u0 hu0).2, mat2Mul_one_right]

/-! ## Section 5: Part 4 — Belmans-Galkin-Mukhopadhyay Theta-Graph Polytope & Verlinde Count -/

private theorem part4_bijection (k a b c : ℕ) :
    admissibleTheta k a b c ↔
      ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y := by
  unfold admissibleTheta
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    let s := (a + b + c) / 2
    have hs2 : 2 * s = a + b + c := by omega
    refine ⟨s - a, s - b, s - c, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro ⟨x, y, z, hle, ha, hb, hc⟩
    omega

private theorem sumN_simplex2 (m : ℕ) :
    sumN (m + 1) (fun y => m + 1 - y) = Nat.choose (m + 2) 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : sumN (m + 2) (fun y => m + 2 - y) =
        sumN (m + 1) (fun y => m + 1 - y) + (m + 2) := by
      rw [sumN_succ]
      have hlast : m + 2 - (m + 1) = 1 := by omega
      rw [hlast]
      have hcongr : sumN (m + 1) (fun y => m + 2 - y) =
          sumN (m + 1) (fun y => (m + 1 - y) + 1) :=
        sumN_congr (fun y hy => by omega)
      rw [hcongr, sumN_add (m + 1) (fun y => m + 1 - y) (fun _ => 1)]
      have hones : sumN (m + 1) (fun _ => 1) = m + 1 := by
        clear ih hcongr
        induction (m + 1) with
        | zero => rfl
        | succ t iht => rw [sumN_succ, iht]
      rw [hones]
      omega
    rw [hstep, ih]
    have hch : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 :=
      Nat.choose_succ_succ (m + 2) 1
    have hch1 : Nat.choose (m + 2) 1 = m + 2 := Nat.choose_one_right (m + 2)
    rw [hch, hch1, Nat.add_comm]

private theorem sumN_simplex3 (k : ℕ) :
    sumN (k + 1) (fun x => sumN (k + 1 - x) (fun y => k + 1 - x - y)) =
      Nat.choose (k + 3) 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hsplit : sumN (k + 2) (fun x => sumN (k + 2 - x) (fun y => k + 2 - x - y)) =
        sumN (k + 2) (fun y => k + 2 - y) +
          sumN (k + 1) (fun x => sumN (k + 1 - x) (fun y => k + 1 - x - y)) := by
      have hleft : ∀ (n : ℕ) (f : ℕ → ℕ), sumN (n + 1) f = f 0 + sumN n (fun i => f (i + 1)) := by
        intro n f
        induction n with
        | zero => rw [sumN_succ, sumN_zero, sumN_zero, Nat.zero_add, Nat.add_zero]
        | succ n ihn => rw [sumN_succ, ihn, sumN_succ, Nat.add_assoc]
      rw [hleft]
      congr 1
      apply sumN_congr; intro x _
      have h1 : k + 2 - (x + 1) = k + 1 - x := by omega
      rw [h1]
    rw [hsplit, sumN_simplex2 (k + 1), ih]
    have hch : Nat.choose (k + 4) 3 = Nat.choose (k + 3) 2 + Nat.choose (k + 3) 3 :=
      Nat.choose_succ_succ (k + 3) 2
    rw [hch]

private theorem part4_verlinde_count (k : ℕ) :
    sumN (k + 1) (fun a =>
      sumN (k + 1) (fun b =>
        sumN (k + 1) (fun c =>
          if admissibleTheta k a b c then 1 else 0))) =
      Nat.choose (k + 3) 3 := by
  -- Express each (a, b, c) term as a sum over (x, y, z) in the 3-simplex
  have hrewrite :
      sumN (k + 1) (fun a =>
        sumN (k + 1) (fun b =>
          sumN (k + 1) (fun c =>
            if admissibleTheta k a b c then 1 else 0))) =
      sumN (k + 1) (fun a =>
        sumN (k + 1) (fun b =>
          sumN (k + 1) (fun c =>
            sumN (k + 1) (fun x =>
              sumN (k + 1) (fun y =>
                sumN (k + 1) (fun z =>
                  if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0)))))) := by
    apply sumN_congr; intro a _
    apply sumN_congr; intro b _
    apply sumN_congr; intro c _
    by_cases hadm : admissibleTheta k a b c
    · rw [if_pos hadm]
      rcases (part4_bijection k a b c).mp hadm with ⟨x0, y0, z0, hle, ha, hb, hc⟩
      symm
      rw [sumN_single (k0 := x0) _ (by omega)]
      · rw [sumN_single (k0 := y0) _ (by omega)]
        · rw [sumN_single (k0 := z0) _ (by omega)]
          · rw [if_pos ⟨hle, ha, hb, hc⟩]
          · intro z _ hne; rw [if_neg (fun h => hne (by omega))]
        · intro y _ hne
          exact sumN_eq_zero (fun z _ => by rw [if_neg (fun h => hne (by omega))])
      · intro x _ hne
        apply sumN_eq_zero; intro y _
        exact sumN_eq_zero (fun z _ => by rw [if_neg (fun h => hne (by omega))])
    · rw [if_neg hadm]
      symm
      apply sumN_eq_zero; intro x _
      apply sumN_eq_zero; intro y _
      apply sumN_eq_zero; intro z _
      rw [if_neg]
      intro ⟨hle, ha, hb, hc⟩
      exact hadm ((part4_bijection k a b c).mpr ⟨x, y, z, hle, ha, hb, hc⟩)
  rw [hrewrite]
  -- Swap (x, y, z) outside (a, b, c)
  have hpull1 : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ),
      sumN (k + 1) (fun a => sumN (k + 1) (fun b => sumN (k + 1) (fun c => sumN (k + 1) (fun t => f a b c t)))) =
      sumN (k + 1) (fun t => sumN (k + 1) (fun a => sumN (k + 1) (fun b => sumN (k + 1) (fun c => f a b c t)))) := by
    intro f
    rw [sumN_congr (fun a _ => sumN_swap_inner (k + 1) (k + 1) (k + 1) (f a))]
    rw [sumN_swap_inner (k + 1) (k + 1) (k + 1), sumN_swap (k + 1) (k + 1)]
  rw [hpull1]
  have hpull2 :
      sumN (k + 1) (fun x =>
        sumN (k + 1) (fun a =>
          sumN (k + 1) (fun b =>
            sumN (k + 1) (fun c =>
              sumN (k + 1) (fun y =>
                sumN (k + 1) (fun z =>
                  if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0)))))) =
      sumN (k + 1) (fun x =>
        sumN (k + 1) (fun y =>
          sumN (k + 1) (fun z =>
            sumN (k + 1) (fun a =>
              sumN (k + 1) (fun b =>
                sumN (k + 1) (fun c =>
                  if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0)))))) := by
    apply sumN_congr; intro x _
    rw [hpull1]
    apply sumN_congr; intro y _
    exact hpull1 _
  rw [hpull2]
  -- Collapse the unique (a, b, c) = (y + z, x + z, x + y) for each (x, y, z)
  have hcollapse :
      sumN (k + 1) (fun x =>
        sumN (k + 1) (fun y =>
          sumN (k + 1) (fun z =>
            sumN (k + 1) (fun a =>
              sumN (k + 1) (fun b =>
                sumN (k + 1) (fun c =>
                  if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0)))))) =
      sumN (k + 1) (fun x =>
        sumN (k + 1 - x) (fun y => k + 1 - x - y)) := by
    apply sumN_congr; intro x hx
    have hinner : ∀ y, y < k + 1 →
        sumN (k + 1) (fun z =>
          sumN (k + 1) (fun a =>
            sumN (k + 1) (fun b =>
              sumN (k + 1) (fun c =>
                if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0)))) =
        if x + y ≤ k then k + 1 - x - y else 0 := by
      intro y hy
      have hz_eval : ∀ z, z < k + 1 →
          sumN (k + 1) (fun a =>
            sumN (k + 1) (fun b =>
              sumN (k + 1) (fun c =>
                if x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y then 1 else 0))) =
          if x + y + z ≤ k then 1 else 0 := by
        intro z hz
        by_cases hle : x + y + z ≤ k
        · rw [if_pos hle]
          rw [sumN_single (k0 := y + z) _ (by omega)]
          · rw [sumN_single (k0 := x + z) _ (by omega)]
            · rw [sumN_single (k0 := x + y) _ (by omega)]
              · rw [if_pos ⟨hle, rfl, rfl, rfl⟩]
              · intro c _ hne; rw [if_neg (fun h => hne h.2.2.2)]
            · intro b _ hne
              exact sumN_eq_zero (fun c _ => by rw [if_neg (fun h => hne h.2.2.1)])
          · intro a _ hne
            apply sumN_eq_zero; intro b _
            exact sumN_eq_zero (fun c _ => by rw [if_neg (fun h => hne h.2.1)])
        · rw [if_neg hle]
          apply sumN_eq_zero; intro a _
          apply sumN_eq_zero; intro b _
          apply sumN_eq_zero; intro c _
          rw [if_neg (fun h => hle h.1)]
      rw [sumN_congr hz_eval]
      by_cases hxy : x + y ≤ k
      · rw [if_pos hxy]
        have hcount : ∀ (N M : ℕ), M ≤ N →
            sumN N (fun z => if z < M then 1 else 0) = M := by
          intro N
          induction N with
          | zero =>
            intro M hMN
            have hM0 : M = 0 := by omega
            subst hM0; rfl
          | succ N ih =>
            intro M hMN
            rw [sumN_succ]
            by_cases hMN' : M = N + 1
            · subst hMN'
              rw [if_pos (Nat.lt_succ_self N)]
              have hcongr : sumN N (fun z => if z < N + 1 then 1 else 0) =
                  sumN N (fun z => if z < N then 1 else 0) :=
                sumN_congr (fun z hz => by rw [if_pos (by omega), if_pos hz])
              rw [hcongr, ih N (Nat.le_refl N)]
            · rw [if_neg (by omega), Nat.add_zero]
              exact ih M (by omega)
        have hcongr : sumN (k + 1) (fun z => if x + y + z ≤ k then 1 else 0) =
            sumN (k + 1) (fun z => if z < k + 1 - x - y then 1 else 0) :=
          sumN_congr (fun z _ => by
            by_cases h : x + y + z ≤ k
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)])
        rw [hcongr]
        exact hcount (k + 1) (k + 1 - x - y) (by omega)
      · rw [if_neg hxy]
        exact sumN_eq_zero (fun z _ => by rw [if_neg (by omega)])
    rw [sumN_congr hinner]
    have hsplit : ∀ (a b : ℕ) (g : ℕ → ℕ),
        sumN (a + b) g = sumN a g + sumN b (fun t => g (a + t)) := by
      intro a b g
      induction b with
      | zero => rw [Nat.add_zero, sumN_zero, Nat.add_zero]
      | succ b ih => rw [Nat.add_succ, sumN_succ, sumN_succ, ih, Nat.add_assoc]
    have hlen : k + 1 = (k + 1 - x) + x := by omega
    conv_lhs => arg 1; rw [hlen]
    rw [hsplit (k + 1 - x) x]
    have h0 : sumN x (fun t => if x + (k + 1 - x + t) ≤ k then k + 1 - x - (k + 1 - x + t) else 0) = 0 :=
      sumN_eq_zero (fun t _ => by rw [if_neg (by omega)])
    rw [h0, Nat.add_zero]
    exact sumN_congr (fun y hy => by rw [if_pos (by omega)])
  rw [hcollapse]
  exact sumN_simplex3 k

/-! ## Final Assembly of `OMA.S_mo_484596.main` -/

theorem main_proof :
    let sumZ : ℕ → (ℕ → ℤ) → ℤ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
    let sumN : ℕ → (ℕ → ℕ) → ℕ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
    let lap : ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) := fun n adj f v =>
      sumZ n (fun u => (adj v u : ℤ) * (f v - f u))
    let adjWalk : ℕ → (ℕ → ℕ → ℕ) → ℕ → List ℕ → ℕ → Prop :=
      fun n adj u w v =>
        List.rec (fun a => a < n ∧ a = v)
          (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u
    let adjKn : ℕ → ℕ → ℕ := fun u v => if u = v then 0 else 1
    let adjCn : ℕ → ℕ → ℕ → ℕ := fun n u v =>
      if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0
    let mat2Mul : (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) :=
      fun A B =>
        (A.1 * B.1 + A.2.1 * B.2.2.1,
         A.1 * B.2.1 + A.2.1 * B.2.2.2,
         A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
         A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)
    let mat2One : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 1)
    let mat2Det : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A =>
      A.1 * A.2.2.2 - A.2.1 * A.2.2.1
    let mat2Tr : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A => A.1 + A.2.2.2
    let hol2 : (ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) → ℕ → List ℕ → (ℚ × ℚ × ℚ × ℚ) :=
      fun A u w =>
        List.rec (fun _ => mat2One)
          (fun v _ ih cur => mat2Mul (A cur v) (ih v)) w u
    let admissibleTheta : ℕ → ℕ → ℕ → ℕ → Prop := fun k a b c =>
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
    ((∀ (n : ℕ) (adj : ℕ → ℕ → ℕ),
        (∀ u v, u < n → v < n → adj u v = adj v u) →
        (∀ f : ℕ → ℤ, sumZ n (lap n adj f) = 0) ∧
        (∀ f g : ℕ → ℤ,
          sumZ n (fun v => f v * lap n adj g v) =
            sumZ n (fun v => g v * lap n adj f v)) ∧
        (∀ f : ℕ → ℤ,
          2 * sumZ n (fun v => f v * lap n adj f v) =
            sumZ n (fun u => sumZ n (fun v =>
              (adj u v : ℤ) * (f u - f v) * (f u - f v))) ∧
          0 ≤ sumZ n (fun v => f v * lap n adj f v)) ∧
        ((∀ u v, u < n → v < n → ∃ w : List ℕ, adjWalk n adj u w v) →
          ∀ f : ℕ → ℤ, (∀ v, v < n → lap n adj f v = 0) →
            ∀ u v, u < n → v < n → f u = f v)) ∧
     (∀ n : ℕ, 2 ≤ n → ∀ D : ℕ → ℤ, sumZ n D = 0 →
        ∃ f : ℕ → ℤ, ∀ v, v < n → lap n adjKn f v = (n : ℤ) * D v) ∧
     (∀ n : ℕ, 3 ≤ n →
        (∀ f : ℕ → ℤ, sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) % (n : ℤ) = 0) ∧
        (∀ D : ℕ → ℤ, sumZ n D = 0 →
          sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0 →
          ∃ f : ℕ → ℤ, ∀ v, v < n → lap n (adjCn n) f v = D v) ∧
        (∀ r : ℕ, r < n →
          ∃ D : ℕ → ℤ, sumZ n D = 0 ∧
            sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ)))) ∧
    (∀ (H : Type) (one : H) (mul : H → H → H) (inv : H → H),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x, mul one x = x) →
      (∀ x, mul x one = x) →
      (∀ x, mul (inv x) x = one) →
      (∀ x, mul x (inv x) = one) →
      let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
        fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
          gaugeAct g1 (gaugeAct g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = inv (A u v)) →
        (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = one ∧
            (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
            (∀ g' : ℕ → H, g' r = one →
              (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
        ((∀ x y, mul x y = mul y x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v))))) ∧
    (∀ (n : ℕ) (A : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) (g ginv : ℕ → ℚ × ℚ × ℚ × ℚ),
      (∀ u v, u < n → v < n → mat2Mul (A u v) (A v u) = mat2One) →
      (∀ v, v < n → mat2Mul (g v) (ginv v) = mat2One ∧
                    mat2Mul (ginv v) (g v) = mat2One) →
      let A' : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ :=
        fun u v => mat2Mul (g u) (mat2Mul (A u v) (ginv v))
      (∀ u v, u < n → v < n →
        mat2Mul (A' u v) (A' v u) = mat2One ∧
        mat2Det (A' u v) = mat2Det (g u) * mat2Det (A u v) * mat2Det (ginv v) ∧
        mat2Det (g v) * mat2Det (ginv v) = 1) ∧
      (∀ (u0 : ℕ) (mid : List ℕ),
        u0 < n → (∀ v, v ∈ mid → v < n) →
        hol2 A' u0 (mid ++ [u0]) =
          mat2Mul (g u0) (mat2Mul (hol2 A u0 (mid ++ [u0])) (ginv u0)) ∧
        mat2Tr (hol2 A' u0 (mid ++ [u0])) = mat2Tr (hol2 A u0 (mid ++ [u0])))) ∧
    ((∀ k a b c : ℕ,
        admissibleTheta k a b c ↔
          ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y) ∧
     (∀ k : ℕ,
        sumN (k + 1) (fun a =>
          sumN (k + 1) (fun b =>
            sumN (k + 1) (fun c =>
              if admissibleTheta k a b c then 1 else 0))) =
          Nat.choose (k + 3) 3)) :=
  ⟨⟨fun n adj hsym =>
      ⟨lap_deg_zero n adj hsym,
       lap_symm n adj hsym,
       fun f => ⟨lap_bilinear_dirichlet n adj hsym f f, lap_dirichlet_nonneg n adj hsym f⟩,
       lap_connected_ker n adj hsym⟩,
    part1_Kn,
    fun n hn =>
      ⟨part1_Cn_inv_vanishes n hn, part1_Cn_ker_eq_im n hn, part1_Cn_inv_surj n hn⟩⟩,
   part2_bundles,
   part3_gl2_bundles,
   ⟨part4_bijection, part4_verlinde_count⟩⟩

end OMA.P_mo_484596

theorem OMA.solution : type_of% @OMA.S_mo_484596.main :=
  OMA.P_mo_484596.main_proof
