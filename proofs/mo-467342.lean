import OMAStatements.S_mo_467342

namespace OMA.S_mo_467342

private lemma D_zero (R : DiffRing) : R.D 0 = 0 := by
  have h := R.D_add 0 0
  rw [add_zero] at h
  have h' : R.D 0 + 0 = R.D 0 + R.D 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma D_neg (R : DiffRing) (a : R.carrier) : R.D (-a) = -R.D a := by
  have h : R.D a + R.D (-a) = 0 := by
    rw [← R.D_add, add_neg_cancel, D_zero]
  exact eq_neg_of_add_eq_zero_right h

private lemma D_neg_one_pow (R : DiffRing) (m : ℕ) (a : R.carrier) :
    R.D ((-1 : R.carrier) ^ m * a) = (-1 : R.carrier) ^ m * R.D a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_neg, mul_one, neg_mul, D_neg, ih, neg_mul]

private lemma D_sum (R : DiffRing) {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → R.carrier) :
    R.D (∑ x ∈ s, f x) = ∑ x ∈ s, R.D (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, R.D_add, ih]

private lemma iterD_zero (R : DiffRing) (k : ℕ) : iterD R k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.D (iterD R k 0) = 0
    rw [ih, D_zero]

private lemma iterD_add (R : DiffRing) (k : ℕ) (a b : R.carrier) :
    iterD R k (a + b) = iterD R k a + iterD R k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.D (iterD R k (a + b)) = R.D (iterD R k a) + R.D (iterD R k b)
    rw [ih, R.D_add]

private lemma iterD_D (R : DiffRing) (k : ℕ) (a : R.carrier) :
    iterD R k (R.D a) = iterD R (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.D (iterD R k (R.D a)) = R.D (iterD R (k + 1) a)
    rw [ih]

private lemma sum_telescope_ring {A : Type} [CommRing A] (T : ℕ → A) (n : ℕ) :
    ∑ k ∈ Finset.range n, (T (k + 1) - T k) = T n - T 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma first_variation_abstract (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier)
    (hord : HasOrderLe R r ω) :
    (∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0) ∧
    (∀ j : ℕ, ω j = sourceForm R (eulerLagrange R r ω) j +
      horizDiff R (boundaryCurrent R r ω) j) := by
  have hvan : ∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0 := by
    intro j hj
    unfold boundaryCurrent
    rw [if_neg (not_lt.mpr hj)]
  refine ⟨hvan, ?_⟩
  intro j
  cases j with
  | zero =>
    unfold sourceForm horizDiff eulerLagrange
    cases r with
    | zero =>
      simp [boundaryCurrent, D_zero, iterD]
    | succ r' =>
      have h0lt : 0 < r' + 1 := Nat.succ_pos r'
      unfold boundaryCurrent
      rw [if_pos h0lt, Nat.sub_zero, D_sum, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, iterD]
      have hDterm :
          ∑ m ∈ Finset.range (r' + 1), R.D ((-1 : R.carrier) ^ m * iterD R m (ω (0 + 1 + m))) =
          ∑ m ∈ Finset.range (r' + 1), (-1 : R.carrier) ^ m * R.D (iterD R m (ω (m + 1))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [D_neg_one_pow]
        have hidx : 0 + 1 + m = m + 1 := by omega
        rw [hidx]
      rw [hDterm]
      have hcancel :
          (∑ k ∈ Finset.range (r' + 1), (-1 : R.carrier) ^ (k + 1) * R.D (iterD R k (ω (k + 1)))) +
          (∑ m ∈ Finset.range (r' + 1), (-1 : R.carrier) ^ m * R.D (iterD R m (ω (m + 1)))) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [pow_succ]
        ring
      rw [add_right_comm, hcancel, zero_add]
  | succ j' =>
    dsimp only [sourceForm, horizDiff]
    rw [zero_add]
    by_cases hlt : j' + 1 < r
    · have hj'lt : j' < r := Nat.lt_of_succ_lt hlt
      unfold boundaryCurrent
      rw [if_pos hlt, if_pos hj'lt, D_sum]
      have hsub : r - j' = (r - (j' + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_zero, iterD]
      have hDterm :
          ∑ m ∈ Finset.range (r - (j' + 1)),
            R.D ((-1 : R.carrier) ^ m * iterD R m (ω (j' + 1 + 1 + m))) =
          ∑ m ∈ Finset.range (r - (j' + 1)),
            (-1 : R.carrier) ^ m * R.D (iterD R m (ω (j' + 1 + (m + 1)))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [D_neg_one_pow]
        have hidx : j' + 1 + 1 + m = j' + 1 + (m + 1) := by omega
        rw [hidx]
      rw [hDterm, ← add_assoc]
      have hcancel :
          (∑ m ∈ Finset.range (r - (j' + 1)),
            (-1 : R.carrier) ^ m * R.D (iterD R m (ω (j' + 1 + (m + 1))))) +
          (∑ m ∈ Finset.range (r - (j' + 1)),
            (-1 : R.carrier) ^ (m + 1) * R.D (iterD R m (ω (j' + 1 + (m + 1))))) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [pow_succ]
        ring
      rw [hcancel, zero_add]
    · by_cases heq : j' + 1 = r
      · have hj'lt : j' < r := by omega
        rw [hvan (j' + 1) (by omega), D_zero, zero_add]
        unfold boundaryCurrent
        rw [if_pos hj'lt]
        have hsub : r - j' = 1 := by omega
        rw [hsub]
        simp [iterD]
      · have hgt : r < j' + 1 := by omega
        rw [hvan (j' + 1) (by omega), hvan j' (by omega), D_zero, add_zero, hord (j' + 1) hgt]

lemma first_variation_semiconcrete (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier)
    (hord : HasOrderLe R r ω) :
    contractEvol R r Q ω =
      eulerLagrange R r ω * Q + R.D (contractEvol R r Q (boundaryCurrent R r ω)) := by
  have ⟨hvan, hdecomp⟩ := first_variation_abstract R r ω hord
  set e := eulerLagrange R r ω
  set Θ := boundaryCurrent R r ω
  have hΘr : Θ r = 0 := hvan r (le_refl r)
  have h1 : contractEvol R r Q ω =
      (∑ k ∈ Finset.range (r + 1), sourceForm R e k * iterD R k Q) +
      (∑ k ∈ Finset.range (r + 1), horizDiff R Θ k * iterD R k Q) := by
    unfold contractEvol
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdecomp k, add_mul]
  have hsrc : ∑ k ∈ Finset.range (r + 1), sourceForm R e k * iterD R k Q = e * Q := by
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range r, sourceForm R e (k + 1) * iterD R (k + 1) Q = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [sourceForm]
    rw [hrest, zero_add]
    rfl
  have hhor :
      ∑ k ∈ Finset.range (r + 1), horizDiff R Θ k * iterD R k Q =
      R.D (contractEvol R r Q Θ) := by
    unfold contractEvol
    rw [D_sum]
    have hDprod :
        ∑ k ∈ Finset.range (r + 1), R.D (Θ k * iterD R k Q) =
        (∑ k ∈ Finset.range (r + 1), R.D (Θ k) * iterD R k Q) +
        (∑ k ∈ Finset.range (r + 1), Θ k * iterD R (k + 1) Q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [R.D_mul]
      rfl
    rw [hDprod, Finset.sum_range_succ (fun k => Θ k * iterD R (k + 1) Q) r, hΘr, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => horizDiff R Θ k * iterD R k Q) r,
      Finset.sum_range_succ' (fun k => R.D (Θ k) * iterD R k Q) r]
    have hsplit :
        ∑ k ∈ Finset.range r, horizDiff R Θ (k + 1) * iterD R (k + 1) Q =
        (∑ k ∈ Finset.range r, R.D (Θ (k + 1)) * iterD R (k + 1) Q) +
        (∑ k ∈ Finset.range r, Θ k * iterD R (k + 1) Q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold horizDiff
      rw [add_mul]
    rw [hsplit]
    unfold horizDiff iterD
    ring
  rw [h1, hsrc, hhor]

lemma eulerLagrange_horizDiff_eq_zero (R : DiffRing) (r : ℕ) (η : ℕ → R.carrier)
    (hord : HasOrderLe R r η) :
    eulerLagrange R (r + 1) (horizDiff R η) = 0 := by
  unfold eulerLagrange
  rw [Finset.sum_range_succ']
  let T : ℕ → R.carrier := fun k => (-1 : R.carrier) ^ k * iterD R (k + 1) (η k)
  have h0 : (-1 : R.carrier) ^ 0 * iterD R 0 (horizDiff R η 0) = T 0 := by
    simp [T, horizDiff, iterD]
  have hstep :
      ∑ k ∈ Finset.range (r + 1), (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (horizDiff R η (k + 1)) =
      ∑ k ∈ Finset.range (r + 1), (T (k + 1) - T k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold horizDiff
    rw [iterD_add, iterD_D]
    dsimp only [T]
    rw [mul_add, pow_succ (-1 : R.carrier) k]
    ring
  rw [h0, hstep, sum_telescope_ring]
  have hTr1 : T (r + 1) = 0 := by
    dsimp only [T]
    rw [hord (r + 1) (Nat.lt_succ_self r), iterD_zero, mul_zero]
  rw [hTr1]
  ring

lemma uniqueness_1d (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier)
    (h1 : HasOrderLe R r Θ₁) (h2 : HasOrderLe R r Θ₂)
    (heq : ∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j =
      sourceForm R e₂ j + horizDiff R Θ₂ j) :
    e₁ = e₂ ∧ Θ₁ = Θ₂ := by
  let δΘ : ℕ → R.carrier := fun k => Θ₁ k - Θ₂ k
  have hδord : HasOrderLe R r δΘ := by
    intro k hk
    dsimp only [δΘ]
    rw [h1 k hk, h2 k hk, sub_self]
  have hrec : ∀ k : ℕ, δΘ k = -R.D (δΘ (k + 1)) := by
    intro k
    have hj := heq (k + 1)
    unfold sourceForm horizDiff at hj
    rw [zero_add, zero_add] at hj
    have hDsub : R.D (δΘ (k + 1)) = R.D (Θ₁ (k + 1)) - R.D (Θ₂ (k + 1)) := by
      dsimp only [δΘ]
      rw [sub_eq_add_neg, R.D_add, D_neg, ← sub_eq_add_neg]
    dsimp only [δΘ] at hDsub ⊢
    rw [hDsub]
    have hdiff : (R.D (Θ₁ (k + 1)) + Θ₁ k) - (R.D (Θ₂ (k + 1)) + Θ₂ k) = 0 := sub_eq_zero.mpr hj
    calc Θ₁ k - Θ₂ k
        = ((R.D (Θ₁ (k + 1)) + Θ₁ k) - (R.D (Θ₂ (k + 1)) + Θ₂ k)) -
            (R.D (Θ₁ (k + 1)) - R.D (Θ₂ (k + 1))) := by ring
      _ = 0 - (R.D (Θ₁ (k + 1)) - R.D (Θ₂ (k + 1))) := by rw [hdiff]
      _ = -(R.D (Θ₁ (k + 1)) - R.D (Θ₂ (k + 1))) := by ring
  have hdown : ∀ d : ℕ, δΘ (r + 1 - d) = 0 := by
    intro d
    induction d with
    | zero =>
      exact hδord (r + 1) (Nat.lt_succ_self r)
    | succ d ih =>
      by_cases hd : d + 1 ≤ r + 1
      · have hidx : (r + 1 - (d + 1)) + 1 = r + 1 - d := by omega
        rw [hrec, hidx, ih, D_zero, neg_zero]
      · have hz : r + 1 - (d + 1) = 0 := by omega
        have hz' : r + 1 - d = 0 := by omega
        rw [hz, ← hz']
        exact ih
  have hδΘ0 : ∀ k : ℕ, δΘ k = 0 := by
    intro k
    by_cases hk : k ≤ r + 1
    · have hidx : r + 1 - (r + 1 - k) = k := by omega
      rw [← hidx]
      exact hdown (r + 1 - k)
    · exact hδord k (by omega)
  have hΘ : Θ₁ = Θ₂ := by
    funext k
    exact sub_eq_zero.mp (hδΘ0 k)
  have he : e₁ = e₂ := by
    have h0 := heq 0
    unfold sourceForm horizDiff at h0
    rw [hΘ] at h0
    exact add_right_cancel h0
  exact ⟨he, hΘ⟩

private lemma D₁_zero (R : DiffRing2) : R.D₁ 0 = 0 := by
  have h := R.D₁_add 0 0
  rw [add_zero] at h
  have h' : R.D₁ 0 + 0 = R.D₁ 0 + R.D₁ 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma D₂_zero (R : DiffRing2) : R.D₂ 0 = 0 := by
  have h := R.D₂_add 0 0
  rw [add_zero] at h
  have h' : R.D₂ 0 + 0 = R.D₂ 0 + R.D₂ 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma D₂_neg (R : DiffRing2) (a : R.carrier) : R.D₂ (-a) = -R.D₂ a := by
  have h : R.D₂ a + R.D₂ (-a) = 0 := by
    rw [← R.D₂_add, add_neg_cancel, D₂_zero]
  exact eq_neg_of_add_eq_zero_right h

private lemma horizDiff_comm (R : DiffRing2) (Λ : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (horizDiff2 R Λ) j = horizDiff2 R (horizDiff1 R Λ) j := by
  cases j with
  | zero =>
    dsimp only [horizDiff1, horizDiff2]
    exact R.D_comm (Λ 0)
  | succ j' =>
    cases j' with
    | zero =>
      dsimp only [horizDiff1, horizDiff2]
      rw [R.D₁_add, R.D₂_add, R.D_comm]
      ring
    | succ k =>
      dsimp only [horizDiff1, horizDiff2]
      rw [R.D₁_add, R.D₂_add, R.D_comm]
      ring

lemma superpotential_invariance (R : DiffRing2) (Θ₁ Θ₂ Λ : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j +
      horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
    horizDiff1 R Θ₁ j + horizDiff2 R Θ₂ j := by
  have h1 : horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j =
      horizDiff1 R Θ₁ j + horizDiff1 R (horizDiff2 R Λ) j := by
    cases j with
    | zero =>
      dsimp only [horizDiff1]
      exact R.D₁_add _ _
    | succ k =>
      dsimp only [horizDiff1]
      rw [R.D₁_add]
      ring
  have h2 : horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
      horizDiff2 R Θ₂ j - horizDiff2 R (horizDiff1 R Λ) j := by
    cases j with
    | zero =>
      dsimp only [horizDiff2]
      rw [sub_eq_add_neg, R.D₂_add, D₂_neg, ← sub_eq_add_neg]
    | succ k =>
      dsimp only [horizDiff2]
      rw [sub_eq_add_neg (Θ₂ (k + 1)), R.D₂_add, D₂_neg]
      ring
  rw [h1, h2, horizDiff_comm R Λ j]
  ring

/-- Characteristic-2 dual numbers `F2[e]/(e^2)` as a concrete 2D differential ring
with `D₁ = 0` and `D₂ = d/de`. -/
private structure DualF2 where
  c : Bool
  b : Bool

private def dualF2Add (x y : DualF2) : DualF2 :=
  ⟨xor x.c y.c, xor x.b y.b⟩

private def dualF2Mul (x y : DualF2) : DualF2 :=
  ⟨x.c && y.c, xor (x.c && y.b) (x.b && y.c)⟩

private instance : CommRing DualF2 where
  zero := ⟨false, false⟩
  one := ⟨true, false⟩
  add := dualF2Add
  neg x := x
  mul := dualF2Mul
  nsmul n x := if n % 2 = 0 then ⟨false, false⟩ else x
  zsmul n x := if n % 2 = 0 then ⟨false, false⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    rcases x with ⟨xc, xb⟩
    change (if (n + 1) % 2 = 0 then ⟨false, false⟩ else ⟨xc, xb⟩) =
      dualF2Add (if n % 2 = 0 then ⟨false, false⟩ else ⟨xc, xb⟩) ⟨xc, xb⟩
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, dualF2Add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, dualF2Add]
  zsmul_zero' _ := rfl
  zsmul_succ' n x := by
    rcases x with ⟨xc, xb⟩
    change (if ((n : ℤ) + 1) % 2 = 0 then ⟨false, false⟩ else ⟨xc, xb⟩) =
      dualF2Add (if (n : ℤ) % 2 = 0 then ⟨false, false⟩ else ⟨xc, xb⟩) ⟨xc, xb⟩
    by_cases h : (n : ℤ) % 2 = 0
    · have h1 : ((n : ℤ) + 1) % 2 ≠ 0 := by omega
      simp [h, h1, dualF2Add]
    · have h1 : ((n : ℤ) + 1) % 2 = 0 := by omega
      simp [h, h1, dualF2Add]
  zsmul_neg' n x := by
    rcases x with ⟨xc, xb⟩
    change (if Int.negSucc n % 2 = 0 then DualF2.mk false false else DualF2.mk xc xb) =
      (if ((n : ℤ) + 1) % 2 = 0 then DualF2.mk false false else DualF2.mk xc xb)
    by_cases h : ((n : ℤ) + 1) % 2 = 0
    · have h1 : Int.negSucc n % 2 = 0 := by omega
      simp [h, h1]
    · have h1 : Int.negSucc n % 2 ≠ 0 := by omega
      simp [h, h1]
  add_assoc x y z := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩; rcases z with ⟨zc, zb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> cases zc <;> cases zb <;> rfl
  zero_add x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  add_zero x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  add_comm x y := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> rfl
  neg_add_cancel x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  mul_assoc x y z := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩; rcases z with ⟨zc, zb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> cases zc <;> cases zb <;> rfl
  one_mul x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  mul_one x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  mul_comm x y := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> rfl
  left_distrib x y z := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩; rcases z with ⟨zc, zb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> cases zc <;> cases zb <;> rfl
  right_distrib x y z := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩; rcases z with ⟨zc, zb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> cases zc <;> cases zb <;> rfl
  zero_mul x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl
  mul_zero x := by
    rcases x with ⟨xc, xb⟩
    cases xc <;> cases xb <;> rfl

private def dualF2DiffRing : DiffRing2 where
  carrier := DualF2
  commRing := inferInstance
  D₁ _ := 0
  D₂ x := ⟨x.b, false⟩
  D₁_add _ _ := by simp
  D₁_mul _ _ := by simp
  D₂_add x y := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> rfl
  D₂_mul x y := by
    rcases x with ⟨xc, xb⟩; rcases y with ⟨yc, yb⟩
    cases xc <;> cases xb <;> cases yc <;> cases yb <;> rfl
  D_comm _ := rfl

lemma superpotential_witness :
    ∃ (R : DiffRing2) (Λ : ℕ → R.carrier),
      (∃ j : ℕ, horizDiff2 R Λ j ≠ 0) ∧
      (∀ j : ℕ, horizDiff1 R (horizDiff2 R Λ) j - horizDiff2 R (horizDiff1 R Λ) j = 0) := by
  refine ⟨dualF2DiffRing, fun k => if k = 0 then ⟨false, true⟩ else 0, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    intro h0
    have hc := congrArg DualF2.c h0
    change true = false at hc
    exact Bool.noConfusion hc
  · intro j
    rw [horizDiff_comm]
    exact sub_self _

end OMA.S_mo_467342

theorem OMA.solution : type_of% @OMA.S_mo_467342.main :=
  ⟨OMA.S_mo_467342.first_variation_abstract,
   OMA.S_mo_467342.first_variation_semiconcrete,
   OMA.S_mo_467342.eulerLagrange_horizDiff_eq_zero,
   OMA.S_mo_467342.uniqueness_1d,
   OMA.S_mo_467342.superpotential_invariance,
   OMA.S_mo_467342.superpotential_witness⟩
