import OMAStatements.S_mo_370295

namespace OMA.P_mo_370295

open OMA.S_mo_370295

/-! ### Part 1: Universal 2D and 3D toric Jacobian discrepancy formulas -/

private theorem intPow_add (x : Int) : ∀ m n : Nat, intPow x (m + n) = intPow x m * intPow x n
  | 0, n => by
    dsimp [intPow]
    rw [Nat.zero_add, Int.one_mul]
  | m + 1, n => by
    rw [Nat.succ_add]
    dsimp [intPow]
    rw [intPow_add x m n, Int.mul_assoc]

private theorem dPow_mul_intPow (a b : Nat) (x : Int) (h : 1 ≤ a + b) :
    dPow a x * intPow x b = (a : Int) * intPow x (a + b - 1) := by
  cases a with
  | zero =>
    dsimp [dPow]
    rw [Int.zero_mul, Int.zero_mul]
  | succ k =>
    dsimp [dPow]
    rw [Int.mul_assoc, ← intPow_add]
    have heq : k + b = k + 1 + b - 1 := by omega
    rw [heq]

private theorem intPow_mul_dPow (a b : Nat) (x : Int) (h : 1 ≤ a + b) :
    intPow x a * dPow b x = (b : Int) * intPow x (a + b - 1) := by
  rw [Int.mul_comm, dPow_mul_intPow b a x (by omega), Nat.add_comm]

private theorem dPow_mul_intPow2 (a b c : Nat) (x : Int) (h : 1 ≤ a + b + c) :
    dPow a x * intPow x b * intPow x c = (a : Int) * intPow x (a + b + c - 1) := by
  rw [Int.mul_assoc, ← intPow_add, dPow_mul_intPow a (b + c) x (by omega), Nat.add_assoc]

private theorem intPow_mul_dPow_mul_intPow (a b c : Nat) (x : Int) (h : 1 ≤ a + b + c) :
    intPow x a * dPow b x * intPow x c = (b : Int) * intPow x (a + b + c - 1) := by
  rw [Int.mul_comm (intPow x a) (dPow b x), dPow_mul_intPow2 b a c x (by omega)]
  have heq : b + a + c - 1 = a + b + c - 1 := by omega
  rw [heq]

private theorem intPow2_mul_dPow (a b c : Nat) (x : Int) (h : 1 ≤ a + b + c) :
    intPow x a * intPow x b * dPow c x = (c : Int) * intPow x (a + b + c - 1) := by
  rw [Int.mul_comm (intPow x a * intPow x b) (dPow c x), ← Int.mul_assoc,
    dPow_mul_intPow2 c a b x (by omega)]
  have heq : c + a + b - 1 = a + b + c - 1 := by omega
  rw [heq]

private theorem jac2_eq (a b c d : Nat) (u v : Int)
    (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d) :
    jac2 a b c d u v =
      det2 a b c d * intPow u (a + b - 1) * intPow v (c + d - 1) := by
  unfold jac2 det2
  have ht1 : (dPow a u * intPow v c) * (intPow u b * dPow d v) =
      ((a : Int) * (d : Int)) * (intPow u (a + b - 1) * intPow v (c + d - 1)) := by
    have hreg : (dPow a u * intPow v c) * (intPow u b * dPow d v) =
        (dPow a u * intPow u b) * (intPow v c * dPow d v) := by ac_rfl
    rw [hreg, dPow_mul_intPow a b u hab, intPow_mul_dPow c d v hcd]
    ac_rfl
  have ht2 : (intPow u a * dPow c v) * (dPow b u * intPow v d) =
      ((b : Int) * (c : Int)) * (intPow u (a + b - 1) * intPow v (c + d - 1)) := by
    have hreg : (intPow u a * dPow c v) * (dPow b u * intPow v d) =
        (intPow u a * dPow b u) * (dPow c v * intPow v d) := by ac_rfl
    rw [hreg, intPow_mul_dPow a b u hab, dPow_mul_intPow c d v hcd]
    ac_rfl
  rw [ht1, ht2, ← Int.sub_mul, Int.mul_assoc]

private theorem regroup9 (x0 y0 z0 x1 y1 z1 x2 y2 z2 : Int) :
    (x0 * y0 * z0) * (x1 * y1 * z1) * (x2 * y2 * z2) =
      (x0 * x1 * x2) * (y0 * y1 * y2) * (z0 * z1 * z2) := by
  ac_rfl

private theorem regroup6 (a0 p0 a1 p1 a2 p2 : Int) :
    (a0 * p0) * (a1 * p1) * (a2 * p2) = (a0 * a1 * a2) * (p0 * p1 * p2) := by
  ac_rfl

private theorem perm_prod3 (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int)
    (h0 : 1 ≤ M 0 0 + M 1 0 + M 2 0)
    (h1 : 1 ≤ M 0 1 + M 1 1 + M 2 1)
    (h2 : 1 ≤ M 0 2 + M 1 2 + M 2 2)
    (i0 i1 i2 : Fin 3)
    (hi0 : M i0 0 + M i1 0 + M i2 0 = M 0 0 + M 1 0 + M 2 0)
    (hi1 : M i0 1 + M i1 1 + M i2 1 = M 0 1 + M 1 1 + M 2 1)
    (hi2 : M i0 2 + M i1 2 + M i2 2 = M 0 2 + M 1 2 + M 2 2) :
    partial3 M u i0 0 * partial3 M u i1 1 * partial3 M u i2 2 =
      ((M i0 0 : Int) * (M i1 1 : Int) * (M i2 2 : Int)) *
      (intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
       intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
       intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1)) := by
  change
    (dPow (M i0 0) (u 0) * intPow (u 1) (M i0 1) * intPow (u 2) (M i0 2)) *
    (intPow (u 0) (M i1 0) * dPow (M i1 1) (u 1) * intPow (u 2) (M i1 2)) *
    (intPow (u 0) (M i2 0) * intPow (u 1) (M i2 1) * dPow (M i2 2) (u 2)) = _
  rw [regroup9,
    dPow_mul_intPow2 _ _ _ _ (by omega),
    intPow_mul_dPow_mul_intPow _ _ _ _ (by omega),
    intPow2_mul_dPow _ _ _ _ (by omega),
    hi0, hi1, hi2, regroup6]

private theorem jac3_eq (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int)
    (h0 : 1 ≤ M 0 0 + M 1 0 + M 2 0)
    (h1 : 1 ≤ M 0 1 + M 1 1 + M 2 1)
    (h2 : 1 ≤ M 0 2 + M 1 2 + M 2 2) :
    jac3 M u =
      det3 M *
      intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
      intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
      intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1) := by
  let P :=
    intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
    intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
    intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1)
  have t012 := perm_prod3 M u h0 h1 h2 0 1 2 rfl rfl rfl
  have t021 := perm_prod3 M u h0 h1 h2 0 2 1 (by omega) (by omega) (by omega)
  have t102 := perm_prod3 M u h0 h1 h2 1 0 2 (by omega) (by omega) (by omega)
  have t201 := perm_prod3 M u h0 h1 h2 2 0 1 (by omega) (by omega) (by omega)
  have t120 := perm_prod3 M u h0 h1 h2 1 2 0 (by omega) (by omega) (by omega)
  have t210 := perm_prod3 M u h0 h1 h2 2 1 0 (by omega) (by omega) (by omega)
  have hRHS :
      det3 M *
        intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
        intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
        intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1) = det3 M * P := by
    dsimp [P]
    simp only [Int.mul_assoc]
  rw [hRHS]
  unfold jac3 det3
  dsimp only
  have s1 : partial3 M u 0 0 * (partial3 M u 1 1 * partial3 M u 2 2 - partial3 M u 1 2 * partial3 M u 2 1) =
      ((M 0 0 : Int) * ((M 1 1 : Int) * (M 2 2 : Int) - (M 1 2 : Int) * (M 2 1 : Int))) * P := by
    have hA : partial3 M u 0 0 * (partial3 M u 1 1 * partial3 M u 2 2) =
        ((M 0 0 : Int) * (M 1 1 : Int) * (M 2 2 : Int)) * P := by
      rw [← Int.mul_assoc]; exact t012
    have hB : partial3 M u 0 0 * (partial3 M u 1 2 * partial3 M u 2 1) =
        ((M 0 0 : Int) * (M 2 1 : Int) * (M 1 2 : Int)) * P := by
      rw [Int.mul_comm (partial3 M u 1 2) (partial3 M u 2 1), ← Int.mul_assoc]; exact t021
    rw [Int.mul_sub, hA, hB, ← Int.sub_mul]
    congr 1
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (M 2 1 : Int) (M 1 2 : Int)]
  have s2 : partial3 M u 0 1 * (partial3 M u 1 0 * partial3 M u 2 2 - partial3 M u 1 2 * partial3 M u 2 0) =
      ((M 0 1 : Int) * ((M 1 0 : Int) * (M 2 2 : Int) - (M 1 2 : Int) * (M 2 0 : Int))) * P := by
    have hA : partial3 M u 0 1 * (partial3 M u 1 0 * partial3 M u 2 2) =
        ((M 1 0 : Int) * (M 0 1 : Int) * (M 2 2 : Int)) * P := by
      rw [← Int.mul_assoc, Int.mul_comm (partial3 M u 0 1) (partial3 M u 1 0)]; exact t102
    have hB : partial3 M u 0 1 * (partial3 M u 1 2 * partial3 M u 2 0) =
        ((M 2 0 : Int) * (M 0 1 : Int) * (M 1 2 : Int)) * P := by
      rw [Int.mul_comm (partial3 M u 1 2) (partial3 M u 2 0), ← Int.mul_assoc,
        Int.mul_comm (partial3 M u 0 1) (partial3 M u 2 0)]; exact t201
    rw [Int.mul_sub, hA, hB, ← Int.sub_mul]
    congr 1
    rw [Int.mul_sub]
    have c1 : (M 1 0 : Int) * (M 0 1 : Int) * (M 2 2 : Int) = (M 0 1 : Int) * ((M 1 0 : Int) * (M 2 2 : Int)) := by ac_rfl
    have c2 : (M 2 0 : Int) * (M 0 1 : Int) * (M 1 2 : Int) = (M 0 1 : Int) * ((M 1 2 : Int) * (M 2 0 : Int)) := by ac_rfl
    rw [c1, c2]
  have s3 : partial3 M u 0 2 * (partial3 M u 1 0 * partial3 M u 2 1 - partial3 M u 1 1 * partial3 M u 2 0) =
      ((M 0 2 : Int) * ((M 1 0 : Int) * (M 2 1 : Int) - (M 1 1 : Int) * (M 2 0 : Int))) * P := by
    have hA : partial3 M u 0 2 * (partial3 M u 1 0 * partial3 M u 2 1) =
        ((M 1 0 : Int) * (M 2 1 : Int) * (M 0 2 : Int)) * P := by
      rw [Int.mul_comm (partial3 M u 0 2)]; exact t120
    have hB : partial3 M u 0 2 * (partial3 M u 1 1 * partial3 M u 2 0) =
        ((M 2 0 : Int) * (M 1 1 : Int) * (M 0 2 : Int)) * P := by
      rw [Int.mul_comm (partial3 M u 0 2), Int.mul_comm (partial3 M u 1 1) (partial3 M u 2 0)]; exact t210
    rw [Int.mul_sub, hA, hB, ← Int.sub_mul]
    congr 1
    rw [Int.mul_sub, Int.mul_comm ((M 1 0 : Int) * (M 2 1 : Int)) (M 0 2 : Int),
      Int.mul_comm ((M 2 0 : Int) * (M 1 1 : Int)) (M 0 2 : Int),
      Int.mul_comm (M 2 0 : Int) (M 1 1 : Int)]
  rw [s1, s2, s3, ← Int.sub_mul, ← Int.add_mul]

/-! ### Part 2: Deformation to the normal cone (`N = 1`) -/

private theorem vecSumNat_zero :
    ∀ (r : Nat) (v : Fin r → Nat), (∀ i, v i = 0) → vecSumNat r v = 0
  | 0, _, _ => rfl
  | r + 1, v, hv => by
    dsimp [vecSumNat]
    rw [hv 0, vecSumNat_zero r _ (fun i => hv ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem vecDotNat_zero_right :
    ∀ (r : Nat) (m v : Fin r → Nat), (∀ i, v i = 0) → vecDotNat r m v = 0
  | 0, _, _, _ => rfl
  | r + 1, m, v, hv => by
    dsimp [vecDotNat]
    rw [hv 0, Nat.mul_zero, vecDotNat_zero_right r _ _ (fun i => hv ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem vecSumNat_basisVec :
    ∀ (r : Nat) (k : Fin r), vecSumNat r (basisVec r k) = 1
  | 0, k => Fin.elim0 k
  | r + 1, ⟨0, _⟩ => by
    dsimp [vecSumNat, basisVec]
    rw [vecSumNat_zero r (fun _ => 0) (fun _ => rfl)]
  | r + 1, ⟨k + 1, hk⟩ => by
    dsimp [vecSumNat, basisVec]
    rw [Nat.zero_add]
    have hfun :
        (fun i : Fin r => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (r + 1)) = ⟨k + 1, hk⟩ then 1 else 0) =
          basisVec r ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
      funext i
      dsimp [basisVec]
      refine Decidable.byCases (p := i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (fun h => ?_) (fun h => ?_)
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (r + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro heq
          apply h
          apply Fin.ext
          have hv : i.val + 1 = k + 1 := congrArg Fin.val heq
          exact Nat.succ.inj hv
        rw [if_neg hne, if_neg h]
    rw [hfun, vecSumNat_basisVec r ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

private theorem vecDotNat_basisVec :
    ∀ (r : Nat) (m : Fin r → Nat) (k : Fin r), vecDotNat r m (basisVec r k) = m k
  | 0, _, k => Fin.elim0 k
  | r + 1, m, ⟨0, _⟩ => by
    dsimp [vecDotNat, basisVec]
    rw [Nat.mul_one, vecDotNat_zero_right r _ (fun _ => 0) (fun _ => rfl), Nat.add_zero]
  | r + 1, m, ⟨k + 1, hk⟩ => by
    dsimp [vecDotNat, basisVec]
    rw [Nat.zero_add]
    have hfun :
        (fun i : Fin r => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (r + 1)) = ⟨k + 1, hk⟩ then 1 else 0) =
          basisVec r ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
      funext i
      dsimp [basisVec]
      refine Decidable.byCases (p := i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (fun h => ?_) (fun h => ?_)
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (r + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro heq
          apply h
          apply Fin.ext
          have hv : i.val + 1 = k + 1 := congrArg Fin.val heq
          exact Nat.succ.inj hv
        rw [if_neg hne, if_neg h]
    rw [hfun, vecDotNat_basisVec r (fun i => m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

private theorem flagN1_ray (r : Nat) (m : Fin r → Nat) (k : Fin r) :
    vecDotNat r m (basisVec r k) = m k ∧
    flagSupportN1 r m (basisVec r k) (m k) = m k ∧
    (∀ d : Nat, d ∣ basisVec r k k → d ∣ m k → d = 1) ∧
    toricDiscrepancy r (basisVec r k) (m k) = (m k : Int) := by
  have hdot := vecDotNat_basisVec r m k
  have hsum := vecSumNat_basisVec r k
  refine ⟨hdot, ?_, ?_, ?_⟩
  · unfold flagSupportN1
    rw [hdot]
    exact Nat.min_self (m k)
  · intro d hd _
    dsimp [basisVec] at hd
    rw [if_pos rfl] at hd
    exact Nat.eq_one_of_dvd_one hd
  · unfold toricDiscrepancy
    rw [hsum]
    omega

private theorem flagN1_reduced (r : Nat) (k : Fin r) :
    toricDiscrepancy r (basisVec r k) 1 = 1 := by
  unfold toricDiscrepancy
  rw [vecSumNat_basisVec r k]
  rfl

private theorem flagN1_wall (r : Nat) (m v : Fin r → Nat) (vt : Nat)
    (h : vecDotNat r m v = vt) :
    flagSupportN1 r m v vt = vt ∧
    toricDiscrepancy r v vt = ((vecSumNat r v + vecDotNat r m v : Nat) : Int) - 1 := by
  refine ⟨?_, ?_⟩
  · unfold flagSupportN1
    rw [h]
    exact Nat.min_self vt
  · unfold toricDiscrepancy
    rw [h]

/-! ### Part 3: General `N ≥ 1`, `r = 1` Newton polygon edge rays -/

private theorem finMinNat_le :
    ∀ (N : Nat) (f : Fin (N + 1) → Nat) (i : Fin (N + 1)), finMinNat N f ≤ f i
  | 0, f, ⟨0, _⟩ => Nat.le_refl _
  | N + 1, f, ⟨0, _⟩ => by
    dsimp [finMinNat]
    exact Nat.min_le_left _ _
  | N + 1, f, ⟨i + 1, hi⟩ => by
    dsimp [finMinNat]
    exact Nat.le_trans (Nat.min_le_right _ _)
      (finMinNat_le N (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private theorem le_finMinNat :
    ∀ (N : Nat) (f : Fin (N + 1) → Nat) (c : Nat),
      (∀ i : Fin (N + 1), c ≤ f i) → c ≤ finMinNat N f
  | 0, f, c, h => h 0
  | N + 1, f, c, h => by
    dsimp [finMinNat]
    have h0 : c ≤ f 0 := h 0
    have htail : c ≤ finMinNat N (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
      le_finMinNat N (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) c
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    omega

private theorem gcd_div_gcd_eq_one (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    let g := Nat.gcd p q
    Nat.gcd (p / g) (q / g) = 1 ∧ 1 ≤ p / g ∧ 1 ≤ q / g := by
  intro g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hdvd_p : g ∣ p := Nat.gcd_dvd_left p q
  have hdvd_q : g ∣ q := Nat.gcd_dvd_right p q
  have hpg : g * (p / g) = p := Nat.mul_div_cancel' hdvd_p
  have hqg : g * (q / g) = q := Nat.mul_div_cancel' hdvd_q
  have hp1 : 1 ≤ p / g := by
    cases h : p / g with
    | zero => rw [h, Nat.mul_zero] at hpg; omega
    | succ k => omega
  have hq1 : 1 ≤ q / g := by
    cases h : q / g with
    | zero => rw [h, Nat.mul_zero] at hqg; omega
    | succ k => omega
  refine ⟨?_, hp1, hq1⟩
  let d := Nat.gcd (p / g) (q / g)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (q / g) (by omega)
  have hd_p : d ∣ p / g := Nat.gcd_dvd_left (p / g) (q / g)
  have hd_q : d ∣ q / g := Nat.gcd_dvd_right (p / g) (q / g)
  have hgd_p : g * d ∣ p := by
    rcases hd_p with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [Nat.mul_assoc, ← hk, hpg]
  have hgd_q : g * d ∣ q := by
    rcases hd_q with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [Nat.mul_assoc, ← hk, hqg]
  have hgd_g : g * d ∣ g := Nat.dvd_gcd hgd_p hgd_q
  have hle : g * d ≤ g := Nat.le_of_dvd hg hgd_g
  have hd_le1 : d ≤ 1 := by
    have hmul : g * d ≤ g * 1 := by rw [Nat.mul_one]; exact hle
    exact Nat.le_of_mul_le_mul_left hmul hg
  omega

private theorem newton_edge_ray (N : Nat) (m : Fin (N + 1) → Nat) (a b : Fin (N + 1))
    (hab : a.val < b.val) (hmb : m b < m a)
    (hhull : ∀ j : Fin (N + 1),
      (b.val - a.val) * m a + (m a - m b) * a.val ≤
        (b.val - a.val) * m j + (m a - m b) * j.val) :
    let g := Nat.gcd (b.val - a.val) (m a - m b)
    let vx := (b.val - a.val) / g
    let vt := (m a - m b) / g
    Nat.gcd vx vt = 1 ∧
    1 ≤ vx ∧ 1 ≤ vt ∧
    flagSupportR1 N m vx vt = m a * vx + a.val * vt ∧
    flagSupportR1 N m vx vt = m b * vx + b.val * vt ∧
    ((vx + vt : Nat) : Int) - 1 = (((b.val - a.val) + (m a - m b)) / g : Nat) - 1 := by
  intro g vx vt
  have hp : 0 < b.val - a.val := by omega
  have hq : 0 < m a - m b := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (m a - m b) hp
  have hgcd := gcd_div_gcd_eq_one (b.val - a.val) (m a - m b) hp hq
  have hpg : g * vx = b.val - a.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hqg : g * vt = m a - m b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hmin_all : ∀ j : Fin (N + 1), m a * vx + a.val * vt ≤ m j * vx + j.val * vt := by
    intro j
    have hj := hhull j
    have hmul : g * (m a * vx + a.val * vt) ≤ g * (m j * vx + j.val * vt) := by
      have hL : g * (m a * vx + a.val * vt) = (b.val - a.val) * m a + (m a - m b) * a.val := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm g (m a), Nat.mul_assoc, hpg, Nat.mul_comm (m a),
          ← Nat.mul_assoc, Nat.mul_comm g a.val, Nat.mul_assoc, hqg, Nat.mul_comm a.val]
      have hR : g * (m j * vx + j.val * vt) = (b.val - a.val) * m j + (m a - m b) * j.val := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm g (m j), Nat.mul_assoc, hpg, Nat.mul_comm (m j),
          ← Nat.mul_assoc, Nat.mul_comm g j.val, Nat.mul_assoc, hqg, Nat.mul_comm j.val]
      rw [hL, hR]
      exact hj
    exact Nat.le_of_mul_le_mul_left hmul hg
  have heq_ab : m a * vx + a.val * vt = m b * vx + b.val * vt := by
    have hmul : g * (m a * vx + a.val * vt) = g * (m b * vx + b.val * vt) := by
      have hL : g * (m a * vx + a.val * vt) = (b.val - a.val) * m a + (m a - m b) * a.val := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm g (m a), Nat.mul_assoc, hpg, Nat.mul_comm (m a),
          ← Nat.mul_assoc, Nat.mul_comm g a.val, Nat.mul_assoc, hqg, Nat.mul_comm a.val]
      have hR : g * (m b * vx + b.val * vt) = (b.val - a.val) * m b + (m a - m b) * b.val := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm g (m b), Nat.mul_assoc, hpg, Nat.mul_comm (m b),
          ← Nat.mul_assoc, Nat.mul_comm g b.val, Nat.mul_assoc, hqg, Nat.mul_comm b.val]
      rw [hL, hR]
      have ha1 : b.val = a.val + (b.val - a.val) := by omega
      have hm1 : m a = m b + (m a - m b) := by omega
      have hLHS : (b.val - a.val) * m a + (m a - m b) * a.val =
          (b.val - a.val) * m b + ((b.val - a.val) * (m a - m b) + (m a - m b) * a.val) := by
        calc
          (b.val - a.val) * m a + (m a - m b) * a.val
              = (b.val - a.val) * (m b + (m a - m b)) + (m a - m b) * a.val := by rw [← hm1]
          _ = (b.val - a.val) * m b + (b.val - a.val) * (m a - m b) + (m a - m b) * a.val := by
                rw [Nat.mul_add]
          _ = (b.val - a.val) * m b + ((b.val - a.val) * (m a - m b) + (m a - m b) * a.val) :=
                Nat.add_assoc _ _ _
      have hRHS : (b.val - a.val) * m b + (m a - m b) * b.val =
          (b.val - a.val) * m b + ((b.val - a.val) * (m a - m b) + (m a - m b) * a.val) := by
        calc
          (b.val - a.val) * m b + (m a - m b) * b.val
              = (b.val - a.val) * m b + (m a - m b) * (a.val + (b.val - a.val)) := by rw [← ha1]
          _ = (b.val - a.val) * m b + ((m a - m b) * a.val + (m a - m b) * (b.val - a.val)) := by
                rw [Nat.mul_add]
          _ = (b.val - a.val) * m b + ((b.val - a.val) * (m a - m b) + (m a - m b) * a.val) := by
                rw [Nat.mul_comm (m a - m b) (b.val - a.val), Nat.add_comm ((m a - m b) * a.val)]
      rw [hLHS, hRHS]
    exact Nat.eq_of_mul_eq_mul_left hg hmul
  have hsup_a : flagSupportR1 N m vx vt = m a * vx + a.val * vt := by
    unfold flagSupportR1
    exact Nat.le_antisymm
      (finMinNat_le N (fun j => m j * vx + j.val * vt) a)
      (le_finMinNat N (fun j => m j * vx + j.val * vt) (m a * vx + a.val * vt) hmin_all)
  have hsum_div : ((b.val - a.val) + (m a - m b)) / g = vx + vt := by
    have hadd : (b.val - a.val) + (m a - m b) = g * (vx + vt) := by
      rw [Nat.mul_add, hpg, hqg]
    rw [hadd, Nat.mul_div_right _ hg]
  refine ⟨hgcd.1, hgcd.2.1, hgcd.2.2, hsup_a, ?_, ?_⟩
  · rw [hsup_a, heq_ab]
  · rw [hsum_div]

/-! ### Part 4: Benchmark `I = (x, y t, t^2)` (`N = 2, r = 2`) -/

private theorem benchmark_rays :
    benchmarkSupport 1 0 1 = 1 ∧
    ((1 + 0 + 1 : Nat) : Int) - 1 = 1 ∧
    benchmarkSupport 2 1 1 = 2 ∧
    ((2 + 1 + 1 : Nat) : Int) - 1 = 3 ∧
    (∀ vx vy vt : Nat,
      vx = vy + vt → vy + vt = 2 * vt → vx = 2 * vt ∧ vy = vt) := by
  refine ⟨rfl, rfl, rfl, rfl, fun vx vy vt h1 h2 => by omega⟩

private theorem benchmark_chartR1 :
    det3 chartR1 = -1 ∧
    ∀ u : Fin 3 → Int,
      let x := u 0 * u 1 * intPow (u 2) 2
      let y := u 2
      let t := u 1 * u 2
      let gen := u 1 * intPow (u 2) 2
      x = u 0 * gen ∧ y * t = gen ∧ t * t = u 1 * gen ∧
      jac3 chartR1 u = - (u 1 * intPow (u 2) 3) := by
  refine ⟨rfl, fun u => ?_⟩
  dsimp only
  refine ⟨Int.mul_assoc _ _ _, ?_, ?_, ?_⟩
  · dsimp [intPow]
    rw [Int.mul_one, Int.mul_comm (u 2) (u 1 * u 2), Int.mul_assoc]
  · dsimp [intPow]
    rw [Int.mul_one, Int.mul_assoc, ← Int.mul_assoc (u 2) (u 1) (u 2),
      Int.mul_comm (u 2) (u 1), Int.mul_assoc (u 1) (u 2) (u 2), ← Int.mul_assoc]
  · rw [jac3_eq chartR1 u (by decide) (by decide) (by decide)]
    have hdet : det3 chartR1 = -1 := rfl
    have hc0 : chartR1 0 0 + chartR1 1 0 + chartR1 2 0 - 1 = 0 := rfl
    have hc1 : chartR1 0 1 + chartR1 1 1 + chartR1 2 1 - 1 = 1 := rfl
    have hc2 : chartR1 0 2 + chartR1 1 2 + chartR1 2 2 - 1 = 3 := rfl
    rw [hdet, hc0, hc1, hc2]
    dsimp [intPow]
    rw [Int.mul_one, Int.mul_one, Int.neg_mul, Int.one_mul, Int.neg_mul]

private theorem benchmark_chartR2 :
    det3 chartR2 = 1 ∧
    ∀ u : Fin 3 → Int,
      let x := u 0 * intPow (u 2) 2
      let y := u 1 * u 2
      let t := u 2
      let gen := intPow (u 2) 2
      x = u 0 * gen ∧ y * t = u 1 * gen ∧ t * t = gen ∧
      jac3 chartR2 u = intPow (u 2) 3 := by
  refine ⟨rfl, fun u => ?_⟩
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · dsimp [intPow]
    rw [Int.mul_one, Int.mul_assoc]
  · dsimp [intPow]
    rw [Int.mul_one]
  · rw [jac3_eq chartR2 u (by decide) (by decide) (by decide)]
    have hdet : det3 chartR2 = 1 := rfl
    have hc0 : chartR2 0 0 + chartR2 1 0 + chartR2 2 0 - 1 = 0 := rfl
    have hc1 : chartR2 0 1 + chartR2 1 1 + chartR2 2 1 - 1 = 0 := rfl
    have hc2 : chartR2 0 2 + chartR2 1 2 + chartR2 2 2 - 1 = 3 := rfl
    rw [hdet, hc0, hc1, hc2]
    dsimp [intPow]
    rw [Int.mul_one, Int.one_mul]

end OMA.P_mo_370295

open OMA.S_mo_370295 OMA.P_mo_370295 in
theorem OMA.solution : type_of% @OMA.S_mo_370295.main :=
  ⟨jac2_eq,
   jac3_eq,
   flagN1_ray,
   flagN1_reduced,
   flagN1_wall,
   newton_edge_ray,
   benchmark_rays,
   benchmark_chartR1,
   benchmark_chartR2⟩
