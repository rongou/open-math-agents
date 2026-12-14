import OMAStatements.S_oeis_a328537

namespace ProofOeisA328537

open OMA.S_oeis_a328537
open scoped BigOperators

/-! ### Basic ZMod 2 and PowerSeries helpers -/

lemma zmod2_natCast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
  have h : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [← h]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  interval_cases (n % 2) <;> decide

lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
  have h : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [← h]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  interval_cases (n % 2) <;> decide

lemma zmod2_eq_ite_one_zero (n : ℕ) (P : Prop) [Decidable P] :
    (n : ZMod 2) = (if P then 1 else 0) ↔ (n % 2 = 1 ↔ P) := by
  by_cases hP : P
  · simp [hP, zmod2_natCast_eq_one_iff]
  · simp only [hP, ↓reduceIte, iff_false]
    rw [zmod2_natCast_eq_zero_iff]
    omega

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

lemma zmod2_card_even_of_fixedPointFree_involution {α : Type*} [Fintype α]
    (f : α → α) (hf_inv : ∀ x, f (f x) = x) (hf_ne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have hcard : ∀ (S : Finset α), (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases hne : S.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hfx : f x ∈ S := hS x hx
        have hne_fx : f x ≠ x := hf_ne x
        let S' := (S.erase x).erase (f x)
        have hsub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          · intro heq
            have : x ∈ S' := heq ▸ hx
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
        have hS' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hS y hyS⟩⟩
          · intro h
            exact hy2 (by rw [← hf_inv y, h, hf_inv x])
          · intro h
            exact hy1 (by rw [← hf_inv y, h])
        have heven := ih S' hsub hS'
        have hcard_eq : S.card = S'.card + 2 := by
          have h1 : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_fx, hfx⟩
          have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
          have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
          omega
        rw [hcard_eq]
        exact heven.add even_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Even.zero
  exact hcard Finset.univ (fun x _ => Finset.mem_univ _)

lemma zmod2_card_eq_card_fixed_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf_inv : ∀ x, f (f x) = x) :
    (Fintype.card α : ZMod 2) =
      ((Finset.univ.filter (fun x : α => f x = x)).card : ZMod 2) := by
  classical
  let nonfix := Finset.univ.filter (fun x : α => f x ≠ x)
  let fix := Finset.univ.filter (fun x : α => f x = x)
  have hpart : Fintype.card α = nonfix.card + fix.card := by
    have hdisj : Disjoint nonfix fix := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact h1 h2
    have hunion : nonfix ∪ fix = Finset.univ := by
      ext x; simp only [nonfix, fix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have heven : Even nonfix.card := by
    have hmap : ∀ x : nonfix, f x.1 ∈ nonfix := by
      intro ⟨x, hx⟩
      simp only [nonfix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h
      rw [hf_inv] at h
      exact hx h.symm
    let g : nonfix → nonfix := fun x => ⟨f x.1, hmap x⟩
    have hg_inv : ∀ x, g (g x) = x := fun ⟨x, _⟩ => Subtype.ext (hf_inv x)
    have hg_ne : ∀ x, g x ≠ x := fun ⟨x, hx⟩ h => by
      simp only [nonfix, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx (congrArg Subtype.val h)
    have h := zmod2_card_even_of_fixedPointFree_involution g hg_inv hg_ne
    simpa [Fintype.card_coe] using h
  rw [hpart, Nat.cast_add]
  have h0 : (nonfix.card : ZMod 2) = 0 := by
    rw [zmod2_natCast_eq_zero_iff]
    exact Nat.even_iff.mp heven
  rw [h0, zero_add]

/-! ### Power series f_m and P -/

noncomputable def fSeries (m : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if IsSquare (m * k + 1) then 1 else 0

noncomputable def pSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (partitionCount n : ZMod 2)

lemma coeff_fSeries (m k : ℕ) :
    PowerSeries.coeff k (fSeries m) = if IsSquare (m * k + 1) then 1 else 0 := by
  simp [fSeries]

lemma coeff_pSeries (n : ℕ) :
    PowerSeries.coeff n pSeries = (partitionCount n : ZMod 2) := by
  simp [pSeries]

lemma coeff_fSeries_mul_pSeries (a n : ℕ) :
    PowerSeries.coeff n (fSeries a * pSeries) = (squareSum a n : ZMod 2) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (fSeries a) * PowerSeries.coeff j pSeries) n]
  simp only [coeff_fSeries, coeff_pSeries, squareSum, Nat.cast_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : IsSquare (a * k + 1) <;> simp [h]

lemma parityIdentity_iff_mul_eq (a b : ℕ) :
    ParityIdentity a b ↔ fSeries a * pSeries = fSeries b := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h n
    rw [coeff_fSeries_mul_pSeries, coeff_fSeries, zmod2_eq_ite_one_zero]
    exact h n
  · intro h n
    have hn := h n
    rw [coeff_fSeries_mul_pSeries, coeff_fSeries, zmod2_eq_ite_one_zero] at hn
    exact hn

/-! ### Infinite products in PowerSeries (ZMod 2) -/

noncomputable def prodFinPow (μ : ℕ → ℕ) (N : ℕ) : PowerSeries (ZMod 2) :=
  ∏ d ∈ Finset.Icc 1 N, (1 + PowerSeries.X ^ d) ^ μ d

lemma coeff_mul_one_add_X_pow_of_lt {d n : ℕ} (hd : n < d) (g : PowerSeries (ZMod 2)) :
    PowerSeries.coeff n (g * (1 + PowerSeries.X ^ d)) = PowerSeries.coeff n g := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hd]

lemma coeff_mul_one_add_X_pow_pow_of_lt {d n e : ℕ} (hd : n < d) (g : PowerSeries (ZMod 2)) :
    PowerSeries.coeff n (g * (1 + PowerSeries.X ^ d) ^ e) = PowerSeries.coeff n g := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_pow_of_lt hd, ih]

lemma coeff_prodFinPow_eq_of_le (μ : ℕ → ℕ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (prodFinPow μ N) = PowerSeries.coeff n (prodFinPow μ n) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    unfold prodFinPow
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have heq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, Finset.prod_insert hmem, mul_comm, coeff_mul_one_add_X_pow_pow_of_lt (by omega)]
    exact ih

noncomputable def prodInfPow (μ : ℕ → ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => PowerSeries.coeff n (prodFinPow μ n)

lemma coeff_prodInfPow (μ : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (prodInfPow μ) = PowerSeries.coeff n (prodFinPow μ n) := by
  simp [prodInfPow]

lemma coeff_prodInfPow_eq_prodFinPow (μ : ℕ → ℕ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (prodInfPow μ) = PowerSeries.coeff n (prodFinPow μ N) := by
  rw [coeff_prodInfPow, coeff_prodFinPow_eq_of_le μ h]

lemma prodInfPow_congr {μ₁ μ₂ : ℕ → ℕ} (h : ∀ d, 1 ≤ d → μ₁ d = μ₂ d) :
    prodInfPow μ₁ = prodInfPow μ₂ := by
  ext n
  simp only [coeff_prodInfPow, prodFinPow]
  congr 1
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [h d (Finset.mem_Icc.mp hd).1]

lemma constantCoeff_prodInfPow (μ : ℕ → ℕ) :
    PowerSeries.constantCoeff (prodInfPow μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_prodInfPow]
  simp [prodFinPow]

lemma isUnit_prodInfPow (μ : ℕ → ℕ) : IsUnit (prodInfPow μ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_prodInfPow]
  exact isUnit_one

lemma prodInfPow_mul (μ₁ μ₂ : ℕ → ℕ) :
    prodInfPow μ₁ * prodInfPow μ₂ = prodInfPow (fun d => μ₁ d + μ₂ d) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_prodInfPow,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (prodInfPow μ₁) * PowerSeries.coeff j (prodInfPow μ₂)) n]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (prodInfPow μ₁) * PowerSeries.coeff (n - k) (prodInfPow μ₂) =
      PowerSeries.coeff k (prodFinPow μ₁ n) * PowerSeries.coeff (n - k) (prodFinPow μ₂ n) := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_prodInfPow_eq_prodFinPow μ₁ hkle, coeff_prodInfPow_eq_prodFinPow μ₂ (N := n) (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (prodFinPow μ₁ n) * PowerSeries.coeff j (prodFinPow μ₂ n)) n,
      ← PowerSeries.coeff_mul]
  congr 1
  unfold prodFinPow
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => (pow_add _ _ _).symm

lemma two_eq_zero_powerSeries_zmod2 : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hc : PowerSeries.C (2 : ZMod 2) = (2 : PowerSeries (ZMod 2)) := map_ofNat PowerSeries.C 2
  rw [← hc, h2, map_zero]

lemma one_add_X_pow_sq (d : ℕ) :
    ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ 2 = 1 + PowerSeries.X ^ (2 * d) := by
  calc ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ 2
      = 1 + 2 * PowerSeries.X ^ d + (PowerSeries.X ^ d) ^ 2 := by ring
    _ = 1 + PowerSeries.X ^ (2 * d) := by
        rw [two_eq_zero_powerSeries_zmod2, zero_mul, add_zero, ← pow_mul, mul_comm d 2]

lemma prodInfPow_sq (μ : ℕ → ℕ) :
    (prodInfPow μ) ^ 2 = prodInfPow (fun d => if 2 ∣ d then μ (d / 2) else 0) := by
  ext n
  rw [sq, PowerSeries.coeff_mul, coeff_prodInfPow,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (prodInfPow μ) * PowerSeries.coeff j (prodInfPow μ)) n]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (prodInfPow μ) * PowerSeries.coeff (n - k) (prodInfPow μ) =
      PowerSeries.coeff k (prodFinPow μ n) * PowerSeries.coeff (n - k) (prodFinPow μ n) := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_prodInfPow_eq_prodFinPow μ hkle, coeff_prodInfPow_eq_prodFinPow μ (N := n) (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (prodFinPow μ n) * PowerSeries.coeff j (prodFinPow μ n)) n,
      ← PowerSeries.coeff_mul, ← sq]
  have hsq : (prodFinPow μ n) ^ 2 =
      ∏ d ∈ Finset.Icc 1 n, (1 + PowerSeries.X ^ (2 * d)) ^ μ d := by
    unfold prodFinPow
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [← pow_mul, mul_comm (μ d) 2, pow_mul, one_add_X_pow_sq]
  rw [hsq]
  rw [← coeff_prodFinPow_eq_of_le (fun d => if 2 ∣ d then μ (d / 2) else 0) (by omega : n ≤ 2 * n)]
  congr 1
  unfold prodFinPow
  have hbij : ∏ d ∈ Finset.Icc 1 (2 * n),
      ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ (if 2 ∣ d then μ (d / 2) else 0) =
      ∏ d ∈ (Finset.Icc 1 (2 * n)).filter (fun d => 2 ∣ d),
        ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ μ (d / 2) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [hbij]
  refine Finset.prod_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨d, rfl⟩⟩
  · intro d₁ _ d₂ _ h; omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hd
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · intro d _
    simp

lemma prodInfPow_eq_of_carry {μ₁ μ₂ c : ℕ → ℕ}
    (h : ∀ d, 1 ≤ d → μ₁ d + (if 2 ∣ d then c (d / 2) else 0) = μ₂ d + 2 * c d) :
    prodInfPow μ₁ = prodInfPow μ₂ := by
  have hu : IsUnit ((prodInfPow c) ^ 2) := (isUnit_prodInfPow c).pow 2
  apply hu.mul_right_cancel
  calc prodInfPow μ₁ * (prodInfPow c) ^ 2
      = prodInfPow (fun d => μ₁ d + if 2 ∣ d then c (d / 2) else 0) := by
        rw [prodInfPow_sq, prodInfPow_mul]
    _ = prodInfPow (fun d => μ₂ d + 2 * c d) := prodInfPow_congr h
    _ = prodInfPow (fun d => μ₂ d + (c d + c d)) :=
        prodInfPow_congr (fun d _ => by ring)
    _ = prodInfPow μ₂ * (prodInfPow c) ^ 2 := by
        rw [sq, prodInfPow_mul, prodInfPow_mul]

/-! ### Distinct partitions, Bressoud-Zeilberger involution, and Franklin's involution -/

abbrev DistinctPart (v : ℕ) :=
  { S : Finset ℕ // (∀ x ∈ S, 0 < x) ∧ S.sum id = v }

lemma distinctPart_subset_Icc {v : ℕ} (S : DistinctPart v) : S.1 ⊆ Finset.Icc 1 v := by
  intro x hx
  refine Finset.mem_Icc.mpr ⟨S.2.1 x hx, ?_⟩
  have hle : id x ≤ S.1.sum id := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  rw [S.2.2] at hle
  exact hle

instance (v : ℕ) : Fintype (DistinctPart v) :=
  Fintype.ofEquiv
    { S ∈ (Finset.Icc 1 v).powerset | S.sum id = v }
    { toFun := fun ⟨S, hS⟩ => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact ⟨S, fun x hx => (Finset.mem_Icc.mp (hS.1 hx)).1, hS.2⟩
      invFun := fun S => ⟨S.1, by
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨distinctPart_subset_Icc S, S.2.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_distinctPart_eq_coeff_prodInfPow (v : ℕ) :
    (Fintype.card (DistinctPart v) : ZMod 2) = PowerSeries.coeff v (prodInfPow (fun _ => 1)) := by
  rw [coeff_prodInfPow]
  unfold prodFinPow
  simp only [pow_one]
  have hexp : ∏ d ∈ Finset.Icc 1 v, ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) =
      ∑ S ∈ (Finset.Icc 1 v).powerset, PowerSeries.X ^ (S.sum id) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hexp, map_sum]
  have hsum : ∑ S ∈ (Finset.Icc 1 v).powerset,
      PowerSeries.coeff v (PowerSeries.X ^ S.sum id : PowerSeries (ZMod 2)) =
      (((Finset.Icc 1 v).powerset.filter (fun S => S.sum id = v)).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [PowerSeries.coeff_X_pow]
    by_cases h : S.sum id = v
    · have h' : v = S.sum id := h.symm
      rw [if_pos h', if_pos h, Nat.cast_one]
    · have h' : v ≠ S.sum id := Ne.symm h
      rw [if_neg h', if_neg h, Nat.cast_zero]
  rw [hsum]
  have hcard : Fintype.card (DistinctPart v) =
      ((Finset.Icc 1 v).powerset.filter (fun S => S.sum id = v)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (distinctPart_subset_Icc S), S.2.2⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          exact ⟨fun x hx => (Finset.mem_Icc.mp (hS.1 hx)).1, hS.2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard]

/-- Bressoud-Zeilberger largest-part swap involution on pairs (Nat.Partition (n - v), DistinctPart v). -/
def bzMaxPart (p : Multiset ℕ) : ℕ :=
  if h : p.toFinset.Nonempty then p.toFinset.max' h else 0

def bzMaxSet (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 0

lemma bzMaxPart_eq_zero_iff {p : Multiset ℕ} (hp : ∀ x ∈ p, 0 < x) :
    bzMaxPart p = 0 ↔ p = 0 := by
  unfold bzMaxPart
  split_ifs with h
  · constructor
    · intro h0
      have hmem : p.toFinset.max' h ∈ p := Multiset.mem_toFinset.mp (Finset.max'_mem _ h)
      have := hp _ hmem
      omega
    · intro h0; subst h0; simp at h
  · simp only [true_iff]
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact Multiset.toFinset_eq_empty.mp h

lemma bzMaxSet_eq_zero_iff {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    bzMaxSet S = 0 ↔ S = ∅ := by
  unfold bzMaxSet
  split_ifs with h
  · constructor
    · intro h0
      have := hS _ (Finset.max'_mem S h)
      omega
    · intro h0; subst h0; simp at h
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma bzMaxPart_mem {p : Multiset ℕ} (hne : p ≠ 0) :
    bzMaxPart p ∈ p := by
  have h : p.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (Multiset.toFinset_eq_empty.mp he)
  simp only [bzMaxPart, h, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ h)

lemma bzMaxPart_ge {p : Multiset ℕ} {x : ℕ} (hx : x ∈ p) : x ≤ bzMaxPart p := by
  have h : p.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  simp only [bzMaxPart, h, ↓reduceDIte]
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

lemma bzMaxSet_mem {S : Finset ℕ} (hne : S.Nonempty) : bzMaxSet S ∈ S := by
  simp only [bzMaxSet, hne, ↓reduceDIte]
  exact Finset.max'_mem S hne

lemma bzMaxSet_ge {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ≤ bzMaxSet S := by
  have h : S.Nonempty := ⟨x, hx⟩
  simp only [bzMaxSet, h, ↓reduceDIte]
  exact Finset.le_max' S x hx

lemma bzMaxPart_cons {p : Multiset ℕ} {m : ℕ} (hm : bzMaxPart p ≤ m) :
    bzMaxPart (m ::ₘ p) = m := by
  have hne : (m ::ₘ p).toFinset.Nonempty := ⟨m, Multiset.mem_toFinset.mpr (Multiset.mem_cons_self m p)⟩
  simp only [bzMaxPart, hne, ↓reduceDIte]
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hx) with rfl | hxp
    · exact le_rfl
    · exact (bzMaxPart_ge hxp).trans hm
  · exact Finset.le_max' _ m (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self m p))

lemma bzMaxSet_erase_lt {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) (hne : S.Nonempty) :
    bzMaxSet (S.erase (bzMaxSet S)) < bzMaxSet S := by
  by_cases h : (S.erase (bzMaxSet S)).Nonempty
  · have hmem := bzMaxSet_mem h
    have hne' := (Finset.mem_erase.mp hmem).1
    have hle := bzMaxSet_ge (Finset.mem_erase.mp hmem).2
    omega
  · have h0 : bzMaxSet (S.erase (bzMaxSet S)) = 0 := by
      change (if h' : (S.erase (bzMaxSet S)).Nonempty then _ else 0) = 0
      rw [dif_neg h]
    rw [h0]
    exact hS _ (bzMaxSet_mem hne)

lemma bzMaxPart_erase_le (p : Multiset ℕ) (m : ℕ) : bzMaxPart (p.erase m) ≤ bzMaxPart p := by
  by_cases h : (p.erase m).toFinset.Nonempty
  · have hmem : (p.erase m).toFinset.max' h ∈ p :=
      Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp (Finset.max'_mem _ h))
    simp only [bzMaxPart, h, ↓reduceDIte]
    exact bzMaxPart_ge hmem
  · simp [bzMaxPart, h]

lemma bzMaxSet_insert {S : Finset ℕ} {m : ℕ} (hm : bzMaxSet S ≤ m) :
    bzMaxSet (insert m S) = m := by
  have hne : (insert m S).Nonempty := Finset.insert_nonempty m S
  simp only [bzMaxSet, hne, ↓reduceDIte]
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact (bzMaxSet_ge hxS).trans hm
  · exact Finset.le_max' _ m (Finset.mem_insert_self m S)

abbrev BZPair (n : ℕ) :=
  { x : Multiset ℕ × Finset ℕ //
    (∀ a ∈ x.1, 0 < a) ∧ (∀ a ∈ x.2, 0 < a) ∧ x.1.sum + x.2.sum id = n }

def bzEquiv (n : ℕ) :
    BZPair n ≃ Σ v : Fin (n + 1), Nat.Partition (n - v.1) × DistinctPart v.1 where
  toFun x :=
    let v : Fin (n + 1) := ⟨x.1.2.sum id, by have := x.2.2.2; omega⟩
    let p : Nat.Partition (n - v.1) :=
      { parts := x.1.1
        parts_pos := fun ha => x.2.1 _ ha
        parts_sum := by have := x.2.2.2; dsimp [v]; omega }
    let S : DistinctPart v.1 := ⟨x.1.2, x.2.2.1, rfl⟩
    ⟨v, p, S⟩
  invFun y :=
    ⟨(y.2.1.parts, y.2.2.1), fun _ ha => y.2.1.parts_pos ha, y.2.2.2.1, by
      rw [y.2.1.parts_sum, y.2.2.2.2]; have := y.1.2; omega⟩
  left_inv x := Subtype.ext rfl
  right_inv y := by
    rcases y with ⟨⟨v, hv⟩, p, ⟨S, hSpos, hSsum⟩⟩
    dsimp only at p hSsum ⊢
    have hveq : (⟨S.sum id, by have := p.parts_sum; omega⟩ : Fin (n + 1)) = ⟨v, hv⟩ :=
      Fin.ext hSsum
    refine Sigma.ext hveq ?_
    cases hSsum
    rfl

noncomputable instance (n : ℕ) : Fintype (BZPair n) :=
  Fintype.ofEquiv _ (bzEquiv n).symm

lemma card_bzPair (n : ℕ) :
    Fintype.card (BZPair n) =
      ∑ v ∈ Finset.range (n + 1), partitionCount (n - v) * Fintype.card (DistinctPart v) := by
  rw [Fintype.card_congr (bzEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod, partitionCount]
  rw [Fin.sum_univ_eq_sum_range (fun v => Fintype.card (Nat.Partition (n - v)) * Fintype.card (DistinctPart v))]

def bzSwap {n : ℕ} (hn : 0 < n) (x : BZPair n) : BZPair n :=
  if hle : bzMaxPart x.1.1 ≤ bzMaxSet x.1.2 then
    let m := bzMaxSet x.1.2
    have hSne : x.1.2.Nonempty := by
      by_contra h
      have hS0 : x.1.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hm0 : m = 0 := (bzMaxSet_eq_zero_iff x.2.2.1).mpr hS0
      have hp0 : x.1.1 = 0 := (bzMaxPart_eq_zero_iff x.2.1).mp (by omega)
      have hsum := x.2.2.2
      rw [hp0, hS0] at hsum
      simp at hsum; omega
    have hm_mem : m ∈ x.1.2 := bzMaxSet_mem hSne
    ⟨(m ::ₘ x.1.1, x.1.2.erase m),
      fun a ha => by
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · exact x.2.2.1 m hm_mem
        · exact x.2.1 a ha',
      fun a ha => x.2.2.1 a (Finset.erase_subset m x.1.2 ha),
      by
        change (m ::ₘ x.1.1).sum + (x.1.2.erase m).sum id = n
        rw [Multiset.sum_cons]
        have h1 : m + (x.1.2.erase m).sum id = x.1.2.sum id := Finset.add_sum_erase x.1.2 id hm_mem
        have hsum := x.2.2.2
        omega⟩
  else
    let m := bzMaxPart x.1.1
    have hpne : x.1.1 ≠ 0 := by
      intro h0
      have : m = 0 := (bzMaxPart_eq_zero_iff x.2.1).mpr h0
      omega
    have hm_mem : m ∈ x.1.1 := bzMaxPart_mem hpne
    have hm_notmem : m ∉ x.1.2 := by
      intro hmem
      have := bzMaxSet_ge hmem
      omega
    ⟨(x.1.1.erase m, insert m x.1.2),
      fun a ha => x.2.1 a (Multiset.mem_of_mem_erase ha),
      fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact x.2.1 m hm_mem
        · exact x.2.2.1 a ha',
      by
        have h1 := Multiset.sum_erase hm_mem
        rw [Finset.sum_insert hm_notmem]
        have hsum := x.2.2.2
        have hle' : m ≤ x.1.1.sum := Multiset.le_sum_of_mem hm_mem
        change (x.1.1.erase m).sum + (m + x.1.2.sum id) = n
        omega⟩

lemma bzSwap_ne {n : ℕ} (hn : 0 < n) (x : BZPair n) : bzSwap hn x ≠ x := by
  intro heq
  have h1 := congrArg (fun y : BZPair n => y.1.1.card) heq
  unfold bzSwap at h1
  split_ifs at h1 with hle
  · simp at h1
  · have hpne : x.1.1 ≠ 0 := by
      intro h0
      have : bzMaxPart x.1.1 = 0 := (bzMaxPart_eq_zero_iff x.2.1).mpr h0
      omega
    have hm_mem : bzMaxPart x.1.1 ∈ x.1.1 := bzMaxPart_mem hpne
    have hcard : (x.1.1.erase (bzMaxPart x.1.1)).card + 1 = x.1.1.card := by
      rw [Multiset.card_erase_of_mem hm_mem]
      have hpos : 0 < x.1.1.card := Multiset.card_pos.mpr hpne
      exact Nat.sub_add_cancel hpos
    dsimp at h1; omega

lemma bzSwap_involutive {n : ℕ} (hn : 0 < n) (x : BZPair n) : bzSwap hn (bzSwap hn x) = x := by
  rcases x with ⟨⟨p, S⟩, hppos, hSpos, hsum⟩
  by_cases hle : bzMaxPart p ≤ bzMaxSet S
  · have hSne : S.Nonempty := by
      by_contra h
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hm0 : bzMaxSet S = 0 := (bzMaxSet_eq_zero_iff hSpos).mpr hS0
      have hbp0 : bzMaxPart p = 0 := by omega
      have hp0 : p = 0 := (bzMaxPart_eq_zero_iff hppos).mp hbp0
      rw [hp0, hS0] at hsum; simp at hsum; omega
    set m := bzMaxSet S
    have hm_mem : m ∈ S := bzMaxSet_mem hSne
    have hmax1 : bzMaxPart (m ::ₘ p) = m := bzMaxPart_cons hle
    have hmax2 : bzMaxSet (S.erase m) < m := bzMaxSet_erase_lt hSpos hSne
    have hnotle : ¬ bzMaxPart (m ::ₘ p) ≤ bzMaxSet (S.erase m) := by omega
    set y := bzSwap hn ⟨(p, S), hppos, hSpos, hsum⟩
    have hy : y.1 = (m ::ₘ p, S.erase m) := by
      change (bzSwap hn ⟨(p, S), hppos, hSpos, hsum⟩).1 = _
      unfold bzSwap; rw [dif_pos hle]
    have hnotle' : ¬ bzMaxPart y.1.1 ≤ bzMaxSet y.1.2 := by rw [hy]; exact hnotle
    apply Subtype.ext
    change (bzSwap hn y).1 = (p, S)
    have hstep2 : (bzSwap hn y).1 = (y.1.1.erase (bzMaxPart y.1.1), insert (bzMaxPart y.1.1) y.1.2) := by
      unfold bzSwap; rw [dif_neg hnotle']
    rw [hstep2, hy]
    dsimp only
    rw [hmax1]
    ext1
    · exact Multiset.erase_cons_head m p
    · exact Finset.insert_erase hm_mem
  · set m := bzMaxPart p
    have hpne : p ≠ 0 := by
      intro h0
      have : m = 0 := (bzMaxPart_eq_zero_iff hppos).mpr h0
      omega
    have hm_mem : m ∈ p := bzMaxPart_mem hpne
    have hm_notmem : m ∉ S := fun hmem => by have := bzMaxSet_ge hmem; omega
    have hmax1 : bzMaxSet (insert m S) = m := bzMaxSet_insert (by omega)
    have hmax2 : bzMaxPart (p.erase m) ≤ m := bzMaxPart_erase_le p m
    have hle2 : bzMaxPart (p.erase m) ≤ bzMaxSet (insert m S) := by omega
    set y := bzSwap hn ⟨(p, S), hppos, hSpos, hsum⟩
    have hy : y.1 = (p.erase m, insert m S) := by
      change (bzSwap hn ⟨(p, S), hppos, hSpos, hsum⟩).1 = _
      unfold bzSwap; rw [dif_neg hle]
    have hle2' : bzMaxPart y.1.1 ≤ bzMaxSet y.1.2 := by rw [hy]; exact hle2
    apply Subtype.ext
    change (bzSwap hn y).1 = (p, S)
    have hstep2 : (bzSwap hn y).1 = (bzMaxSet y.1.2 ::ₘ y.1.1, y.1.2.erase (bzMaxSet y.1.2)) := by
      unfold bzSwap; rw [dif_pos hle2']
    rw [hstep2, hy]
    dsimp only
    rw [hmax1]
    ext1
    · exact Multiset.cons_erase hm_mem
    · exact Finset.erase_insert hm_notmem

lemma pSeries_mul_prodInfPow_one : pSeries * prodInfPow (fun _ => 1) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i pSeries * PowerSeries.coeff j (prodInfPow (fun _ => 1))) n]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k pSeries * PowerSeries.coeff (n - k) (prodInfPow (fun _ => 1)) =
      ∑ v ∈ Finset.range (n + 1),
        (partitionCount (n - v) : ZMod 2) * (Fintype.card (DistinctPart v) : ZMod 2) := by
    rw [← Finset.sum_range_reflect (fun v =>
      (partitionCount (n - v) : ZMod 2) * (Fintype.card (DistinctPart v) : ZMod 2)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkle
    rw [hsub, hsub2, coeff_pSeries, ← card_distinctPart_eq_coeff_prodInfPow]
  rw [hsum]
  have hcast : ∑ v ∈ Finset.range (n + 1),
      (partitionCount (n - v) : ZMod 2) * (Fintype.card (DistinctPart v) : ZMod 2) =
      (Fintype.card (BZPair n) : ZMod 2) := by
    rw [card_bzPair, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [Nat.cast_mul]
  rw [hcast, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    have h1 : Fintype.card (BZPair 0) = 1 := by
      rw [card_bzPair]
      have hrange : ∑ v ∈ Finset.range 1, partitionCount (0 - v) * Fintype.card (DistinctPart v) =
          partitionCount 0 * Fintype.card (DistinctPart 0) := by simp
      rw [hrange, partitionCount]
      have h1a : Fintype.card (Nat.Partition 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, by simp, by simp⟩, fun p => ?_⟩
        ext : 1
        by_contra hne
        have hpne : p.parts ≠ 0 := hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hpne
        have hpos := p.parts_pos hx
        have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hle
        omega
      have h1b : Fintype.card (DistinctPart 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨∅, by simp, by simp⟩, fun ⟨S, hpos, hsum⟩ => ?_⟩
        apply Subtype.ext
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hxp : 0 < x := hpos x hx
        have hle : id x ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        rw [hsum] at hle; exact absurd hxp (by simp [id] at hle; omega)
      rw [h1a, h1b]
    simp [h1]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have heven := zmod2_card_even_of_fixedPointFree_involution (bzSwap hpos)
      (bzSwap_involutive hpos) (bzSwap_ne hpos)
    rw [zmod2_natCast_eq_zero_iff]
    exact Nat.even_iff.mp heven

/-! ### Franklin's involution on DistinctPart v -/

/-- Length of the maximal contiguous block {M - σ + 1, ..., M} contained in S. -/
def topRun (S : Finset ℕ) (M : ℕ) : ℕ :=
  Nat.find (⟨M + 1, Or.inl rfl⟩ : ∃ k, k = M + 1 ∨ M - k ∉ S)

lemma topRun_spec_mem {S : Finset ℕ} {M : ℕ} :
    ∀ i < topRun S M, M - i ∈ S := by
  intro i hi
  have hmin := Nat.find_min (⟨M + 1, Or.inl rfl⟩ : ∃ k, k = M + 1 ∨ M - k ∉ S) hi
  push Not at hmin
  exact hmin.2

lemma topRun_spec_not_mem {S : Finset ℕ} {M : ℕ} (hSpos : ∀ x ∈ S, 0 < x) :
    M - topRun S M ∉ S := by
  have hspec := Nat.find_spec (⟨M + 1, Or.inl rfl⟩ : ∃ k, k = M + 1 ∨ M - k ∉ S)
  change topRun S M = M + 1 ∨ M - topRun S M ∉ S at hspec
  rcases hspec with heq | hnotmem
  · rw [heq]
    have h0 : M - (M + 1) = 0 := by omega
    rw [h0]
    intro hmem
    have := hSpos 0 hmem
    omega
  · exact hnotmem

lemma topRun_eq_of {S : Finset ℕ} {M k : ℕ} (hSpos : ∀ x ∈ S, 0 < x)
    (hmem : ∀ i < k, M - i ∈ S) (hnot : M - k ∉ S) : topRun S M = k := by
  apply le_antisymm
  · exact Nat.find_min' _ (Or.inr hnot)
  · by_contra hlt
    push Not at hlt
    exact topRun_spec_not_mem hSpos (hmem _ hlt)

lemma topRun_pos {S : Finset ℕ} {M : ℕ} (hSpos : ∀ x ∈ S, 0 < x) (hM : M ∈ S) :
    0 < topRun S M := by
  by_contra h0
  have hzero : topRun S M = 0 := by omega
  have := topRun_spec_not_mem hSpos (M := M)
  rw [hzero, Nat.sub_zero] at this
  exact this hM

lemma topRun_le_max {S : Finset ℕ} {M : ℕ} (hSpos : ∀ x ∈ S, 0 < x) :
    topRun S M ≤ M := by
  by_contra hgt
  push Not at hgt
  have hmem := topRun_spec_mem (S := S) (M := M) M hgt
  rw [Nat.sub_self] at hmem
  have := hSpos 0 hmem
  omega

lemma topRun_Icc_subset {S : Finset ℕ} {M : ℕ} (hSpos : ∀ x ∈ S, 0 < x) :
    Finset.Icc (M - topRun S M + 1) M ⊆ S := by
  intro x hx
  simp only [Finset.mem_Icc] at hx
  have hle := topRun_le_max (M := M) hSpos
  have h1 : M - (M - x) = x := by omega
  rw [← h1]
  exact topRun_spec_mem (M - x) (by omega)

lemma min_le_sub_topRun_add_one {S : Finset ℕ} (hSpos : ∀ x ∈ S, 0 < x) (hne : S.Nonempty) :
    S.min' hne ≤ S.max' hne - topRun S (S.max' hne) + 1 := by
  set M := S.max' hne
  set σ := topRun S M
  have hpos : 0 < σ := topRun_pos hSpos (Finset.max'_mem S hne)
  have hle : σ ≤ M := topRun_le_max hSpos
  have hmem : M - σ + 1 ∈ S := topRun_Icc_subset hSpos (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact Finset.min'_le S _ hmem

def isFranklinFixed {v : ℕ} (x : DistinctPart v) : Prop :=
  x.1 = ∅ ∨
    ∃ hne : x.1.Nonempty,
      let M := x.1.max' hne
      let s := x.1.min' hne
      let σ := topRun x.1 M
      x.1.card = σ ∧ (s = σ ∨ s = σ + 1)

lemma eq_Icc_of_min_eq_topRun {S : Finset ℕ} (hSpos : ∀ x ∈ S, 0 < x) (hne : S.Nonempty)
    (h : S.min' hne = S.max' hne - topRun S (S.max' hne) + 1) :
    S.card = topRun S (S.max' hne) := by
  set M := S.max' hne
  set σ := topRun S M
  have hσle : σ ≤ M := topRun_le_max hSpos
  have hsub : Finset.Icc (M - σ + 1) M ⊆ S := topRun_Icc_subset hSpos
  have hsup : S ⊆ Finset.Icc (M - σ + 1) M := by
    intro y hy
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' _ y hy⟩
    have := Finset.min'_le _ y hy
    omega
  rw [Finset.Subset.antisymm hsup hsub, Nat.card_Icc]
  omega

noncomputable def franklinMap {v : ℕ} (x : DistinctPart v) : DistinctPart v :=
  if hne : x.1.Nonempty then
    if hle : x.1.min' hne ≤ topRun x.1 (x.1.max' hne) then
      if hfix : x.1.card = topRun x.1 (x.1.max' hne) ∧ x.1.min' hne = topRun x.1 (x.1.max' hne) then
        x
      else
        let M := x.1.max' hne
        let s := x.1.min' hne
        let σ := topRun x.1 M
        ⟨insert (M + 1) ((x.1.erase s).erase (M - s + 1)),
          fun a ha => by
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · omega
            · exact x.2.1 a (Finset.erase_subset _ _ (Finset.erase_subset _ _ ha')),
          by
            have hle' : s ≤ σ := hle
            have hσle : σ ≤ M := topRun_le_max x.2.1
            have hs_pos : 0 < s := x.2.1 s (Finset.min'_mem _ hne)
            have hs_mem : s ∈ x.1 := Finset.min'_mem _ hne
            have hms_mem : M - s + 1 ∈ x.1 := by
              have : M - (s - 1) = M - s + 1 := by omega
              rw [← this]
              exact topRun_spec_mem (s - 1) (by omega)
            have hne_ms : M - s + 1 ≠ s := by
              intro heq
              have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
              have hseq : s = σ := by omega
              have hmineq : s = M - σ + 1 := by omega
              exact hfix ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
            have hM1_not : M + 1 ∉ (x.1.erase s).erase (M - s + 1) := by
              intro hmem
              have h1 := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
              have := Finset.le_max' _ (M + 1) h1
              omega
            have h1 := Finset.sum_insert hM1_not (f := id)
            have hms_mem' : M - s + 1 ∈ x.1.erase s := Finset.mem_erase.mpr ⟨hne_ms, hms_mem⟩
            have h2 := Finset.add_sum_erase (x.1.erase s) id hms_mem'
            have h3 := Finset.add_sum_erase x.1 id hs_mem
            have hsum := x.2.2
            simp only [id] at h1 h2 h3 hsum ⊢
            omega⟩
    else
      if hfix : x.1.card = topRun x.1 (x.1.max' hne) ∧
          x.1.min' hne = topRun x.1 (x.1.max' hne) + 1 then
        x
      else
        let M := x.1.max' hne
        let s := x.1.min' hne
        let σ := topRun x.1 M
        ⟨insert σ (insert (M - σ) (x.1.erase M)),
          fun a ha => by
            have hle' : ¬ s ≤ σ := hle
            have hσpos : 0 < σ := topRun_pos x.2.1 (Finset.max'_mem _ hne)
            have hσle : σ ≤ M := topRun_le_max x.2.1
            have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · exact hσpos
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · omega
              · exact x.2.1 a (Finset.erase_subset _ _ ha2),
          by
            have hle' : ¬ s ≤ σ := hle
            have hσpos : 0 < σ := topRun_pos x.2.1 (Finset.max'_mem _ hne)
            have hσle : σ ≤ M := topRun_le_max x.2.1
            have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
            have hM_mem : M ∈ x.1 := Finset.max'_mem _ hne
            have hMσ_not : M - σ ∉ x.1.erase M := by
              intro hmem
              exact topRun_spec_not_mem x.2.1 (Finset.erase_subset _ _ hmem)
            have hσ_ne : σ ≠ M - σ := by
              intro heq
              have hseq : s = σ + 1 := by omega
              have hmineq : s = M - σ + 1 := by omega
              exact hfix ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
            have hσ_not : σ ∉ insert (M - σ) (x.1.erase M) := by
              intro hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hσ_ne h1
              · have := Finset.min'_le _ σ (Finset.erase_subset _ _ h2)
                omega
            have h1 := Finset.sum_insert hσ_not (f := id)
            have h2 := Finset.sum_insert hMσ_not (f := id)
            have h3 := Finset.add_sum_erase x.1 id hM_mem
            have hsum := x.2.2
            simp only [id] at h1 h2 h3 hsum ⊢
            omega⟩
  else x

lemma franklinMap_involutive {v : ℕ} (x : DistinctPart v) :
    franklinMap (franklinMap x) = x := by
  by_cases hne : x.1.Nonempty
  · set M := x.1.max' hne
    set s := x.1.min' hne
    set σ := topRun x.1 M
    have hσpos : 0 < σ := topRun_pos x.2.1 (Finset.max'_mem _ hne)
    have hσle : σ ≤ M := topRun_le_max x.2.1
    have hs_pos : 0 < s := x.2.1 s (Finset.min'_mem _ hne)
    have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
    by_cases hle : s ≤ σ
    · by_cases hfix : x.1.card = σ ∧ s = σ
      · have hx : franklinMap x = x := by
          unfold franklinMap; rw [dif_pos hne, dif_pos hle, dif_pos hfix]
        rw [hx, hx]
      · have hne_ms : M - s + 1 ≠ s := by
          intro heq
          have hseq : s = σ := by omega
          have hmineq : s = M - σ + 1 := by omega
          exact hfix ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
        have hs_lt_ms : s < M - s + 1 := by omega
        set y := franklinMap x
        have hy_val : y.1 = insert (M + 1) ((x.1.erase s).erase (M - s + 1)) := by
          change (franklinMap x).1 = _
          unfold franklinMap; rw [dif_pos hne, dif_pos hle, dif_neg hfix]
        have hy_ne : y.1.Nonempty := by rw [hy_val]; exact Finset.insert_nonempty _ _
        have hy_max : y.1.max' hy_ne = M + 1 := by
          apply le_antisymm
          · apply Finset.max'_le
            intro a ha
            rw [hy_val] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact le_rfl
            · have := Finset.le_max' _ a (Finset.erase_subset _ _ (Finset.erase_subset _ _ ha'))
              omega
          · exact Finset.le_max' _ (M + 1) (by rw [hy_val]; exact Finset.mem_insert_self _ _)
        have hy_topRun : topRun y.1 (M + 1) = s := by
          apply topRun_eq_of y.2.1
          · intro i hi
            rw [hy_val]
            by_cases hi0 : i = 0
            · subst hi0; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, ?_⟩⟩)
              have h1 : M + 1 - i = M - (i - 1) := by omega
              rw [h1]
              exact topRun_spec_mem (i - 1) (by omega)
          · rw [hy_val]
            have h1 : M + 1 - s = M - s + 1 := by omega
            rw [h1]
            intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · omega
            · exact (Finset.mem_erase.mp hmem').1 rfl
        have hy_min_gt : s < y.1.min' hy_ne := by
          set m_y := y.1.min' hy_ne
          have hmem : m_y ∈ y.1 := Finset.min'_mem _ hy_ne
          rw [hy_val] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · omega
          · have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hmem').2
            have h2 := Finset.min'_le _ _ h1.2
            omega
        have hy_notle : ¬ y.1.min' hy_ne ≤ topRun y.1 (y.1.max' hy_ne) := by
          rw [hy_max, hy_topRun]; omega
        have hy_notfix : ¬ (y.1.card = topRun y.1 (y.1.max' hy_ne) ∧
            y.1.min' hy_ne = topRun y.1 (y.1.max' hy_ne) + 1) := by
          rintro ⟨hcard, hmin_eq⟩
          rw [hy_max, hy_topRun] at hcard hmin_eq
          have hsub : Finset.Icc (M + 1 - s + 1) (M + 1) ⊆ y.1 := by
            have := topRun_Icc_subset y.2.1 (M := M + 1)
            rwa [hy_topRun] at this
          have heqy : Finset.Icc (M + 1 - s + 1) (M + 1) = y.1 := by
            apply Finset.eq_of_subset_of_card_le hsub
            rw [Nat.card_Icc]; omega
          set m_y := y.1.min' hy_ne
          have hmin_y : M + 1 - s + 1 ∈ y.1 := by
            rw [← heqy]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          have hmin_le_y : m_y ≤ M + 1 - s + 1 := Finset.min'_le _ _ hmin_y
          have hge_y : M + 1 - s + 1 ≤ m_y := by
            have hmem : m_y ∈ y.1 := Finset.min'_mem _ hy_ne
            rw [← heqy, Finset.mem_Icc] at hmem
            exact hmem.1
          omega
        apply Subtype.ext
        have hstep2 : (franklinMap y).1 =
            insert (topRun y.1 (y.1.max' hy_ne))
              (insert (y.1.max' hy_ne - topRun y.1 (y.1.max' hy_ne))
                (y.1.erase (y.1.max' hy_ne))) := by
          unfold franklinMap; rw [dif_pos hy_ne, dif_neg hy_notle, dif_neg hy_notfix]
        rw [hstep2, hy_max, hy_topRun, hy_val]
        have hM1_not : M + 1 ∉ (x.1.erase s).erase (M - s + 1) := by
          intro hmem
          have := Finset.le_max' _ (M + 1) (Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem))
          omega
        rw [Finset.erase_insert hM1_not]
        have hsub_eq : M + 1 - s = M - s + 1 := by omega
        rw [hsub_eq]
        have hms_mem : M - s + 1 ∈ x.1.erase s := by
          refine Finset.mem_erase.mpr ⟨hne_ms, ?_⟩
          have : M - (s - 1) = M - s + 1 := by omega
          rw [← this]
          exact topRun_spec_mem (s - 1) (by omega)
        rw [Finset.insert_erase hms_mem, Finset.insert_erase (Finset.min'_mem _ hne)]
    · by_cases hfix : x.1.card = σ ∧ s = σ + 1
      · have hx : franklinMap x = x := by
          unfold franklinMap; rw [dif_pos hne, dif_neg hle, dif_pos hfix]
        rw [hx, hx]
      · have hσ_lt_Mσ : σ < M - σ := by
          by_contra hge
          push Not at hge
          have hseq : s = σ + 1 := by omega
          have hmineq : s = M - σ + 1 := by omega
          exact hfix ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
        set y := franklinMap x
        have hy_val : y.1 = insert σ (insert (M - σ) (x.1.erase M)) := by
          change (franklinMap x).1 = _
          unfold franklinMap; rw [dif_pos hne, dif_neg hle, dif_neg hfix]
        have hy_ne : y.1.Nonempty := by rw [hy_val]; exact Finset.insert_nonempty _ _
        have hy_min : y.1.min' hy_ne = σ := by
          apply le_antisymm
          · exact Finset.min'_le _ σ (by rw [hy_val]; exact Finset.mem_insert_self _ _)
          · apply Finset.le_min'
            intro a ha
            rw [hy_val] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · exact le_rfl
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · omega
              · have := Finset.min'_le _ a (Finset.erase_subset _ _ ha2)
                omega
        have hy_max : y.1.max' hy_ne = M - 1 := by
          apply le_antisymm
          · apply Finset.max'_le
            intro a ha
            rw [hy_val] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · omega
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · omega
              · have h1 := Finset.mem_erase.mp ha2
                have h2 := Finset.le_max' _ a h1.2
                omega
          · apply Finset.le_max'
            rw [hy_val]
            by_cases hσ1 : σ = 1
            · rw [hσ1]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, ?_⟩))
              exact topRun_spec_mem 1 (by omega)
        have hy_topRun_ge : σ ≤ topRun y.1 (M - 1) := by
          by_contra hlt
          push Not at hlt
          set k := topRun y.1 (M - 1)
          have hnot : M - 1 - k ∉ y.1 := topRun_spec_not_mem y.2.1 (M := M - 1)
          apply hnot
          rw [hy_val]
          by_cases hk : k = σ - 1
          · have : M - 1 - k = M - σ := by omega
            rw [this]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, ?_⟩))
            have : M - 1 - k = M - (k + 1) := by omega
            rw [this]
            exact topRun_spec_mem (k + 1) (by omega)
        have hy_le : y.1.min' hy_ne ≤ topRun y.1 (y.1.max' hy_ne) := by
          rw [hy_min, hy_max]; exact hy_topRun_ge
        have hy_notfix : ¬ (y.1.card = topRun y.1 (y.1.max' hy_ne) ∧
            y.1.min' hy_ne = topRun y.1 (y.1.max' hy_ne)) := by
          rintro ⟨hcard, hmin_eq⟩
          rw [hy_max] at hcard hmin_eq
          rw [hy_min] at hmin_eq
          have hsub : Finset.Icc (M - 1 - topRun y.1 (M - 1) + 1) (M - 1) ⊆ y.1 :=
            topRun_Icc_subset y.2.1
          rw [← hmin_eq] at hsub hcard
          have heqy : Finset.Icc (M - 1 - σ + 1) (M - 1) = y.1 := by
            apply Finset.eq_of_subset_of_card_le hsub
            rw [Nat.card_Icc]; omega
          have hσ_in : σ ∈ y.1 := by rw [hy_val]; exact Finset.mem_insert_self _ _
          rw [← heqy, Finset.mem_Icc] at hσ_in
          omega
        apply Subtype.ext
        have hstep2 : (franklinMap y).1 =
            insert (y.1.max' hy_ne + 1)
              ((y.1.erase (y.1.min' hy_ne)).erase (y.1.max' hy_ne - y.1.min' hy_ne + 1)) := by
          unfold franklinMap; rw [dif_pos hy_ne, dif_pos hy_le, dif_neg hy_notfix]
        rw [hstep2, hy_max, hy_min, hy_val]
        have hM1 : M - 1 + 1 = M := by omega
        have hMσ : M - 1 - σ + 1 = M - σ := by omega
        rw [hM1, hMσ]
        have hσ_not : σ ∉ insert (M - σ) (x.1.erase M) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · omega
          · have := Finset.min'_le _ σ (Finset.erase_subset _ _ h2)
            omega
        have hMσ_not : M - σ ∉ x.1.erase M := by
          intro hmem
          exact topRun_spec_not_mem x.2.1 (Finset.erase_subset _ _ hmem)
        rw [Finset.erase_insert hσ_not, Finset.erase_insert hMσ_not,
            Finset.insert_erase (Finset.max'_mem _ hne)]
  · have hx : franklinMap x = x := by unfold franklinMap; rw [dif_neg hne]
    rw [hx, hx]

lemma franklinMap_fixed_iff {v : ℕ} (x : DistinctPart v) :
    franklinMap x = x ↔ isFranklinFixed x := by
  constructor
  · intro hfix_eq
    unfold isFranklinFixed
    by_cases hne : x.1.Nonempty
    · right
      refine ⟨hne, ?_⟩
      set M := x.1.max' hne
      set s := x.1.min' hne
      set σ := topRun x.1 M
      have hcard_eq := congrArg (fun y : DistinctPart v => y.1.card) hfix_eq
      by_cases hle : s ≤ σ
      · by_cases h1 : x.1.card = σ ∧ s = σ
        · exact ⟨h1.1, Or.inl h1.2⟩
        · exfalso
          have hval : (franklinMap x).1 = insert (M + 1) ((x.1.erase s).erase (M - s + 1)) := by
            unfold franklinMap; rw [dif_pos hne, dif_pos hle, dif_neg h1]
          rw [hval] at hcard_eq
          have hσle : σ ≤ M := topRun_le_max x.2.1
          have hs_pos : 0 < s := x.2.1 s (Finset.min'_mem _ hne)
          have hne_ms : M - s + 1 ≠ s := by
            intro heq
            have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
            have hseq : s = σ := by omega
            have hmineq : s = M - σ + 1 := by omega
            exact h1 ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
          have hms_mem : M - s + 1 ∈ x.1.erase s := by
            refine Finset.mem_erase.mpr ⟨hne_ms, ?_⟩
            have : M - (s - 1) = M - s + 1 := by omega
            rw [← this]; exact topRun_spec_mem (s - 1) (by omega)
          have hM1_not : M + 1 ∉ (x.1.erase s).erase (M - s + 1) := fun hmem => by
            have := Finset.le_max' _ (M + 1) (Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem))
            omega
          rw [Finset.card_insert_of_notMem hM1_not, Finset.card_erase_of_mem hms_mem,
              Finset.card_erase_of_mem (Finset.min'_mem _ hne)] at hcard_eq
          have hge2 : 2 ≤ x.1.card := by
            have := Finset.one_lt_card.mpr ⟨s, Finset.min'_mem _ hne, M - s + 1,
              Finset.erase_subset _ _ hms_mem, hne_ms.symm⟩
            omega
          omega
      · by_cases h2 : x.1.card = σ ∧ s = σ + 1
        · exact ⟨h2.1, Or.inr h2.2⟩
        · exfalso
          have hval : (franklinMap x).1 = insert σ (insert (M - σ) (x.1.erase M)) := by
            unfold franklinMap; rw [dif_pos hne, dif_neg hle, dif_neg h2]
          rw [hval] at hcard_eq
          have hσpos : 0 < σ := topRun_pos x.2.1 (Finset.max'_mem _ hne)
          have hσle : σ ≤ M := topRun_le_max x.2.1
          have hmin_le : s ≤ M - σ + 1 := min_le_sub_topRun_add_one x.2.1 hne
          have hMσ_not : M - σ ∉ x.1.erase M := fun hmem =>
            topRun_spec_not_mem x.2.1 (Finset.erase_subset _ _ hmem)
          have hσ_ne : σ ≠ M - σ := by
            intro heq
            have hseq : s = σ + 1 := by omega
            have hmineq : s = M - σ + 1 := by omega
            exact h2 ⟨eq_Icc_of_min_eq_topRun x.2.1 hne hmineq, hseq⟩
          have hσ_not : σ ∉ insert (M - σ) (x.1.erase M) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2'
            · exact hσ_ne h1
            · have := Finset.min'_le _ σ (Finset.erase_subset _ _ h2'); omega
          rw [Finset.card_insert_of_notMem hσ_not, Finset.card_insert_of_notMem hMσ_not,
              Finset.card_erase_of_mem (Finset.max'_mem _ hne)] at hcard_eq
          have hpos_card : 1 ≤ x.1.card := Finset.Nonempty.card_pos hne
          omega
    · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
  · intro hfix
    rcases hfix with hemp | ⟨hne, hcard, hs⟩
    · have hne : ¬ x.1.Nonempty := by simp [hemp]
      unfold franklinMap; rw [dif_neg hne]
    · rcases hs with hs1 | hs2
      · unfold franklinMap
        rw [dif_pos hne, dif_pos (by omega), dif_pos ⟨hcard, hs1⟩]
      · unfold franklinMap
        rw [dif_pos hne, dif_neg (by omega), dif_pos ⟨hcard, hs2⟩]

lemma sum_Icc_nat (a b : ℕ) (h : a ≤ b) :
    2 * (Finset.Icc a b).sum id = (b - a + 1) * (a + b) := by
  induction b, h using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]; ring
  | succ k hk ih =>
    have heq : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc a k := by simp
    rw [heq, Finset.sum_insert hnot, mul_add]
    simp only [id] at ih ⊢
    rw [ih]
    have h1 : k + 1 - a + 1 = (k - a + 1) + 1 := by omega
    rw [h1]
    zify [hk]
    ring

lemma card_franklin_fixed_eq_ite (v : ℕ) :
    (Finset.univ.filter (fun x : DistinctPart v => franklinMap x = x)).card =
      if IsSquare (24 * v + 1) then 1 else 0 := by
  have hchar : ∀ x : DistinctPart v, franklinMap x = x ↔
      (v = 0 ∧ x.1 = ∅) ∨
      (∃ r : ℕ, (x.1 = Finset.Icc (r + 1) (2 * r + 1) ∧ 2 * v = (r + 1) * (3 * r + 2)) ∨
                (x.1 = Finset.Icc (r + 2) (2 * r + 2) ∧ 2 * v = (r + 1) * (3 * r + 4))) := by
    intro x
    rw [franklinMap_fixed_iff]
    constructor
    · intro h
      rcases h with hemp | ⟨hne, hcard, hs⟩
      · left; exact ⟨by rw [← x.2.2, hemp]; simp, hemp⟩
      · right
        set M := x.1.max' hne
        set s := x.1.min' hne
        set k := topRun x.1 M
        have hk : 1 ≤ k := topRun_pos x.2.1 (Finset.max'_mem _ hne)
        have hkle : k ≤ M := topRun_le_max x.2.1
        have hsub : Finset.Icc (M - k + 1) M ⊆ x.1 := topRun_Icc_subset x.2.1
        have heqx : Finset.Icc (M - k + 1) M = x.1 := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Nat.card_Icc]; omega
        have hs_eq : s = M - k + 1 := by
          apply le_antisymm
          · exact min_le_sub_topRun_add_one x.2.1 hne
          · have hmem : s ∈ x.1 := Finset.min'_mem _ hne
            rw [← heqx, Finset.mem_Icc] at hmem; exact hmem.1
        obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        refine ⟨r, ?_⟩
        rcases hs with hs1 | hs2
        · left
          have hM : M = 2 * r + 1 := by omega
          have heq' : x.1 = Finset.Icc (r + 1) (2 * r + 1) := by
            rw [← heqx, hM, hr]; congr 1; omega
          refine ⟨heq', ?_⟩
          have hsum := sum_Icc_nat (r + 1) (2 * r + 1) (by omega)
          rw [← heq', x.2.2] at hsum
          have hsub' : 2 * r + 1 - (r + 1) = r := by omega
          rw [hsub'] at hsum
          linarith
        · right
          have hM : M = 2 * r + 2 := by omega
          have heq' : x.1 = Finset.Icc (r + 2) (2 * r + 2) := by
            rw [← heqx, hM, hr]; congr 1; omega
          refine ⟨heq', ?_⟩
          have hsum := sum_Icc_nat (r + 2) (2 * r + 2) (by omega)
          rw [← heq', x.2.2] at hsum
          have hsub' : 2 * r + 2 - (r + 2) = r := by omega
          rw [hsub'] at hsum
          linarith
    · intro h
      rcases h with ⟨_, hemp⟩ | ⟨r, ⟨heq, _⟩ | ⟨heq, _⟩⟩
      · exact Or.inl hemp
      · right
        have hne : x.1.Nonempty := by
          rw [heq]; exact ⟨r + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hmax : x.1.max' hne = 2 * r + 1 := by
          apply le_antisymm
          · apply Finset.max'_le; intro a ha; rw [heq, Finset.mem_Icc] at ha; exact ha.2
          · exact Finset.le_max' _ _ (by rw [heq]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hmin : x.1.min' hne = r + 1 := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [heq]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          · apply Finset.le_min'; intro a ha; rw [heq, Finset.mem_Icc] at ha; exact ha.1
        have hrun : topRun x.1 (2 * r + 1) = r + 1 := by
          apply topRun_eq_of x.2.1
          · intro i hi; rw [heq, Finset.mem_Icc]; omega
          · rw [heq, Finset.mem_Icc]; omega
        refine ⟨hne, ?_, Or.inl ?_⟩
        · rw [hmax, hrun, heq, Nat.card_Icc]; omega
        · rw [hmin, hmax, hrun]
      · right
        have hne : x.1.Nonempty := by
          rw [heq]; exact ⟨r + 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hmax : x.1.max' hne = 2 * r + 2 := by
          apply le_antisymm
          · apply Finset.max'_le; intro a ha; rw [heq, Finset.mem_Icc] at ha; exact ha.2
          · exact Finset.le_max' _ _ (by rw [heq]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hmin : x.1.min' hne = r + 2 := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [heq]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          · apply Finset.le_min'; intro a ha; rw [heq, Finset.mem_Icc] at ha; exact ha.1
        have hrun : topRun x.1 (2 * r + 2) = r + 1 := by
          apply topRun_eq_of x.2.1
          · intro i hi; rw [heq, Finset.mem_Icc]; omega
          · rw [heq, Finset.mem_Icc]; omega
        refine ⟨hne, ?_, Or.inr ?_⟩
        · rw [hmax, hrun, heq, Nat.card_Icc]; omega
        · rw [hmin, hmax, hrun]
  have huniq : ∀ x y : DistinctPart v, franklinMap x = x → franklinMap y = y → x = y := by
    intro x y hx hy
    have hsqx : ∀ r : ℕ,
        (2 * v = (r + 1) * (3 * r + 2) → 24 * v + 1 = (6 * r + 5) ^ 2) ∧
        (2 * v = (r + 1) * (3 * r + 4) → 24 * v + 1 = (6 * r + 7) ^ 2) := by
      intro r; constructor <;> intro h <;> nlinarith
    rw [hchar] at hx hy
    apply Subtype.ext
    rcases hx with ⟨hv0, hxe⟩ | ⟨r₁, ⟨hxe, hv₁⟩ | ⟨hxe, hv₁⟩⟩ <;>
    rcases hy with ⟨hv0', hye⟩ | ⟨r₂, ⟨hye, hv₂⟩ | ⟨hye, hv₂⟩⟩
    · rw [hxe, hye]
    · have := (hsqx r₂).1 hv₂; nlinarith
    · have := (hsqx r₂).2 hv₂; nlinarith
    · have := (hsqx r₁).1 hv₁; nlinarith
    · have h1 := (hsqx r₁).1 hv₁
      have h2 := (hsqx r₂).1 hv₂
      have heq : 6 * r₁ + 5 = 6 * r₂ + 5 := by nlinarith
      have : r₁ = r₂ := by omega
      rw [hxe, hye, this]
    · have h1 := (hsqx r₁).1 hv₁
      have h2 := (hsqx r₂).2 hv₂
      have heq : 6 * r₁ + 5 = 6 * r₂ + 7 := by nlinarith
      omega
    · have := (hsqx r₁).2 hv₁; nlinarith
    · have h1 := (hsqx r₁).2 hv₁
      have h2 := (hsqx r₂).1 hv₂
      have heq : 6 * r₁ + 7 = 6 * r₂ + 5 := by nlinarith
      omega
    · have h1 := (hsqx r₁).2 hv₁
      have h2 := (hsqx r₂).2 hv₂
      have heq : 6 * r₁ + 7 = 6 * r₂ + 7 := by nlinarith
      have : r₁ = r₂ := by omega
      rw [hxe, hye, this]
  split_ifs with hsq
  · rcases hsq with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; omega
    have hmod6 : m % 6 = 1 ∨ m % 6 = 5 := by
      have : (m * m) % 6 = 1 := by omega
      have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
      have hsqmod : ((m % 6) * (m % 6)) % 6 = 1 := by
        rw [← Nat.mul_mod]; exact this
      interval_cases (m % 6) <;> omega
    have hex : ∃ x : DistinctPart v, franklinMap x = x := by
      by_cases hm1 : m = 1
      · subst hm1
        have hv0 : v = 0 := by omega
        subst hv0
        refine ⟨⟨∅, by simp, by simp⟩, (hchar _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · rcases hmod6 with h1 | h5
        · set r := m / 6 - 1
          have hmr : m = 6 * r + 7 := by omega
          have hv_eq : 2 * v = (r + 1) * (3 * r + 4) := by nlinarith
          have hsum_eq : (Finset.Icc (r + 2) (2 * r + 2)).sum id = v := by
            have h1' := sum_Icc_nat (r + 2) (2 * r + 2) (by omega)
            have hsub' : 2 * r + 2 - (r + 2) = r := by omega
            rw [hsub'] at h1'
            linarith
          refine ⟨⟨Finset.Icc (r + 2) (2 * r + 2), fun a ha => by
            rw [Finset.mem_Icc] at ha; omega, hsum_eq⟩,
            (hchar _).mpr (Or.inr ⟨r, Or.inr ⟨rfl, hv_eq⟩⟩)⟩
        · set r := m / 6
          have hmr : m = 6 * r + 5 := by omega
          have hv_eq : 2 * v = (r + 1) * (3 * r + 2) := by nlinarith
          have hsum_eq : (Finset.Icc (r + 1) (2 * r + 1)).sum id = v := by
            have h1' := sum_Icc_nat (r + 1) (2 * r + 1) (by omega)
            have hsub' : 2 * r + 1 - (r + 1) = r := by omega
            rw [hsub'] at h1'
            linarith
          refine ⟨⟨Finset.Icc (r + 1) (2 * r + 1), fun a ha => by
            rw [Finset.mem_Icc] at ha; omega, hsum_eq⟩,
            (hchar _).mpr (Or.inr ⟨r, Or.inl ⟨rfl, hv_eq⟩⟩)⟩
    obtain ⟨x₀, hx₀⟩ := hex
    rw [Finset.card_eq_one]
    refine ⟨x₀, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => huniq x x₀ hx hx₀, fun h => h ▸ hx₀⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply hsq
    rw [hchar] at hx
    rcases hx with ⟨hv0, _⟩ | ⟨r, ⟨_, hv⟩ | ⟨_, hv⟩⟩
    · subst hv0; exact ⟨1, by norm_num⟩
    · exact ⟨6 * r + 5, by nlinarith⟩
    · exact ⟨6 * r + 7, by nlinarith⟩

lemma prodInfPow_one_eq_fSeries_24 : prodInfPow (fun _ => 1) = fSeries 24 := by
  ext v
  rw [← card_distinctPart_eq_coeff_prodInfPow, coeff_fSeries,
      zmod2_card_eq_card_fixed_of_involution franklinMap franklinMap_involutive,
      card_franklin_fixed_eq_ite]
  split_ifs <;> simp

lemma pSeries_mul_fSeries_24 : pSeries * fSeries 24 = 1 := by
  rw [← prodInfPow_one_eq_fSeries_24]
  exact pSeries_mul_prodInfPow_one

lemma parityIdentity_iff_fSeries_eq (a b : ℕ) :
    ParityIdentity a b ↔ fSeries a = fSeries b * fSeries 24 := by
  rw [parityIdentity_iff_mul_eq]
  constructor
  · intro h
    calc fSeries a = fSeries a * (pSeries * fSeries 24) := by rw [pSeries_mul_fSeries_24, mul_one]
      _ = (fSeries a * pSeries) * fSeries 24 := by rw [mul_assoc]
      _ = fSeries b * fSeries 24 := by rw [h]
  · intro h
    calc fSeries a * pSeries = fSeries b * (fSeries 24 * pSeries) := by rw [h, mul_assoc]
      _ = fSeries b * (pSeries * fSeries 24) := by rw [mul_comm (fSeries 24) pSeries]
      _ = fSeries b := by rw [pSeries_mul_fSeries_24, mul_one]

/-! ### Part 2: Converse direction (Hong-Zhang Proposition 2.1 and finite elimination) -/

lemma exists_prime_dvd_mod4_eq_three {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ p % 4 = 3 := by
  have hN0 : N ≠ 0 := by omega
  by_contra h
  push Not at h
  have hall : ∀ p ∈ N.primeFactorsList, p % 4 = 1 := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2; omega
    have hodd : p % 2 = 1 := by
      have := hprime.eq_two_or_odd
      omega
    have hne3 : p % 4 ≠ 3 := h p hprime hdvd
    omega
  have hprod : N.primeFactorsList.prod % 4 = 1 := by
    have hgen : ∀ l : List ℕ, (∀ p ∈ l, p % 4 = 1) → l.prod % 4 = 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons, Nat.mul_mod, hl x List.mem_cons_self,
            ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    exact hgen _ hall
  rw [Nat.prod_primeFactorsList hN0] at hprod
  omega

lemma exists_prime_dvd_mod8_eq_5_or_7 {N : ℕ} (hN : N % 8 = 7) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  have hN0 : N ≠ 0 := by omega
  by_contra h
  push Not at h
  have hall : ∀ p ∈ N.primeFactorsList, p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp
    have hne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hodd : p % 2 = 1 := by have := hprime.eq_two_or_odd; omega
    have hnot := h p hprime hdvd
    omega
  have hprod : N.primeFactorsList.prod % 8 = 1 ∨ N.primeFactorsList.prod % 8 = 3 := by
    have hgen : ∀ l : List ℕ, (∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) →
        l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
      intro l hl
      induction l with
      | nil => left; simp
      | cons x xs ih =>
        rw [List.prod_cons, Nat.mul_mod]
        have hx := hl x List.mem_cons_self
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        rcases hx with h1 | h3
        · rcases hxs with h1' | h3'
          · left; rw [h1, h1']
          · right; rw [h1, h3']
        · rcases hxs with h1' | h3'
          · right; rw [h3, h1']
          · left; rw [h3, h3']
    exact hgen _ hall
  rw [Nat.prod_primeFactorsList hN0] at hprod
  omega

lemma exists_nonsquare_unit_zmod_prime {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2) :
    ∃ u : ℕ, ¬ q ∣ u ∧ ¬ IsSquare (u : ZMod q) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hnotinj : ¬ Function.Injective (fun x : (ZMod q)ˣ => x ^ 2) := by
    intro hinj
    have h1 : (1 : (ZMod q)ˣ) ^ 2 = (-1 : (ZMod q)ˣ) ^ 2 := by simp
    have heq := hinj h1
    have hval : (1 : ZMod q) = (-1 : ZMod q) := congrArg Units.val heq
    have h2 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = (-1) + 1 := by rw [← hval]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ q := hq.two_le
    omega
  have hnotsurj : ¬ Function.Surjective (fun x : (ZMod q)ˣ => x ^ 2) := by
    rwa [Finite.injective_iff_surjective] at hnotinj
  unfold Function.Surjective at hnotsurj
  push Not at hnotsurj
  obtain ⟨y, hy⟩ := hnotsurj
  refine ⟨y.1.val, ?_, ?_⟩
  · intro hdvd
    have h0 : (y.1.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_zmod_val] at h0
    exact y.ne_zero h0
  · rintro ⟨x, hx⟩
    rw [ZMod.natCast_zmod_val] at hx
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    let xu : (ZMod q)ˣ := Units.mk0 x hx0
    apply hy xu
    exact Units.ext (by change x ^ 2 = y.1; rw [sq]; exact hx.symm)

lemma not_isSquare_of_jacobiSym_eq_neg_one {a : ℤ} {p : ℕ} (hp : Nat.Prime p)
    (h : jacobiSym a p = -1) : ¬ IsSquare (a : ZMod p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  intro hsq
  have h1 : legendreSym p a = 0 ∨ legendreSym p a = 1 := by
    by_cases ha : (a : ZMod p) = 0
    · left; exact (legendreSym.eq_zero_iff p a).mpr ha
    · right; exact (legendreSym.eq_one_iff p ha).mpr hsq
  omega

lemma exists_prime_nonresidue_neg (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ n ∧ ¬ IsSquare (-(n : ZMod p)) := by
  set e := n.factorization 2
  set m := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hn_eq
    exact Nat.ne_of_gt hn hn_eq
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (e + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ e) h2m
    have hle : e + 1 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
    omega
  by_cases hmsq : IsSquare m
  · rcases hmsq with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      subst this; simp at hr; omega
    by_cases he : Even e
    · rcases he with ⟨k, hk⟩
      set s := 2 ^ k * r
      have hns : n = s ^ 2 := by
        have h2e : 2 ^ e = (2 ^ k) ^ 2 := by rw [hk, ← two_mul, mul_comm, pow_mul]
        rw [hn_eq, hr, h2e]
        dsimp [s]; ring
      have hs_pos : 0 < s := by positivity
      set N := 4 * n - 1
      have hNmod : N % 4 = 3 := by omega
      obtain ⟨p, hp, hpN, hp4⟩ := exists_prime_dvd_mod4_eq_three hNmod
      have : Fact (Nat.Prime p) := ⟨hp⟩
      have hcop : Nat.Coprime N n := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd N n ∣ 4 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right N n) 4
        have hd2 : Nat.gcd N n ∣ N := Nat.gcd_dvd_left N n
        have hd3 : Nat.gcd N n ∣ 4 * n - N := Nat.dvd_sub hd1 hd2
        have hsub : 4 * n - N = 1 := by omega
        rw [hsub] at hd3
        exact Nat.dvd_one.mp hd3
      have hp_not_n : ¬ p ∣ n := by
        intro hpn
        have : p ∣ Nat.gcd N n := Nat.dvd_gcd hpN hpn
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      refine ⟨p, hp, hp_not_n, ?_⟩
      rintro ⟨x, hx⟩
      have hs_ne : (s : ZMod p) ≠ 0 := by
        intro h0
        have hps : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp h0
        exact hp_not_n (by rw [hns]; exact dvd_pow hps (by norm_num))
      have hneg1 : IsSquare (-1 : ZMod p) := by
        refine ⟨x * (s : ZMod p)⁻¹, ?_⟩
        have hsq' : x * x = -((s : ZMod p) * (s : ZMod p)) := by
          rw [← hx, hns, sq]; push_cast; ring
        calc (-1 : ZMod p)
            = -((s : ZMod p) * (s : ZMod p)) * ((s : ZMod p)⁻¹ * (s : ZMod p)⁻¹) := by
              field_simp [hs_ne]
          _ = (x * x) * ((s : ZMod p)⁻¹ * (s : ZMod p)⁻¹) := by rw [← hsq']
          _ = (x * (s : ZMod p)⁻¹) * (x * (s : ZMod p)⁻¹) := by ring
      have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hneg1
      exact this hp4
    · have hodd : Odd e := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨k, hk⟩
      set s := 2 ^ k * r
      have hns : n = 2 * s ^ 2 := by
        have h2e : 2 ^ e = 2 * (2 ^ k) ^ 2 := by
          rw [hk, pow_succ, mul_comm 2 k, pow_mul]; ring
        rw [hn_eq, hr, h2e]
        dsimp [s]; ring
      have hs_pos : 0 < s := by positivity
      set N := 8 * n - 1
      have hNmod : N % 8 = 7 := by omega
      obtain ⟨p, hp, hpN, hp8⟩ := exists_prime_dvd_mod8_eq_5_or_7 hNmod
      have : Fact (Nat.Prime p) := ⟨hp⟩
      have hcop : Nat.Coprime N n := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd N n ∣ 8 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right N n) 8
        have hd2 : Nat.gcd N n ∣ N := Nat.gcd_dvd_left N n
        have hd3 : Nat.gcd N n ∣ 8 * n - N := Nat.dvd_sub hd1 hd2
        have hsub : 8 * n - N = 1 := by omega
        rw [hsub] at hd3
        exact Nat.dvd_one.mp hd3
      have hp_not_n : ¬ p ∣ n := by
        intro hpn
        have : p ∣ Nat.gcd N n := Nat.dvd_gcd hpN hpn
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hp2 : p ≠ 2 := by omega
      refine ⟨p, hp, hp_not_n, ?_⟩
      rintro ⟨x, hx⟩
      have hs_ne : (s : ZMod p) ≠ 0 := by
        intro h0
        have hps : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp h0
        exact hp_not_n (by rw [hns]; exact dvd_mul_of_dvd_right (dvd_pow hps (by norm_num)) 2)
      have hneg2 : IsSquare (-2 : ZMod p) := by
        refine ⟨x * (s : ZMod p)⁻¹, ?_⟩
        have hsq' : x * x = -2 * ((s : ZMod p) * (s : ZMod p)) := by
          rw [← hx, hns, sq]; push_cast; ring
        calc (-2 : ZMod p)
            = (-2 * ((s : ZMod p) * (s : ZMod p))) * ((s : ZMod p)⁻¹ * (s : ZMod p)⁻¹) := by
              field_simp [hs_ne]
          _ = (x * x) * ((s : ZMod p)⁻¹ * (s : ZMod p)⁻¹) := by rw [← hsq']
          _ = (x * (s : ZMod p)⁻¹) * (x * (s : ZMod p)⁻¹) := by ring
      have := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hneg2
      omega
  · have hex_q : ∃ q : ℕ, Nat.Prime q ∧ Odd (m.factorization q) := by
      by_contra hall
      push Not at hall
      apply hmsq
      have heven : ∀ q ∈ m.factorization.support, Even (m.factorization q) := by
        intro q hq
        exact Nat.not_odd_iff_even.mp (hall q (Nat.prime_of_mem_primeFactors hq))
      refine ⟨∏ q ∈ m.factorization.support, q ^ (m.factorization q / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)]
      rw [Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqev := heven q hq
      rw [← pow_add]
      congr 1
      rcases hqev with ⟨t, ht⟩
      omega
    obtain ⟨q, hq, hv_odd⟩ := hex_q
    set v := m.factorization q
    have hv_pos : 0 < v := by rcases hv_odd with ⟨t, ht⟩; omega
    have hq_dvd_m : q ∣ m :=
      Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hv_pos))
    have hq2 : q ≠ 2 := by
      intro h2; subst h2
      rcases hm_odd with ⟨t, ht⟩
      rcases hq_dvd_m with ⟨s, hs⟩
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq2
    set m' := m / q ^ v
    have hqv_dvd : q ^ v ∣ m := Nat.ordProj_dvd m q
    have hm_eq : m = q ^ v * m' := (Nat.mul_div_cancel' hqv_dvd).symm
    have hm'_pos : 0 < m' := by
      by_contra h0
      have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm'0, mul_zero] at hm_eq
      exact Nat.ne_of_gt hm_pos hm_eq
    have hm'_odd : Odd m' := by
      rcases hm_odd with ⟨t, ht⟩
      rw [Nat.odd_iff]
      by_contra h
      have h2m' : 2 ∣ m' := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : 2 ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right h2m' _
      rcases h2m with ⟨s, hs⟩; omega
    have hq_not_m' : ¬ q ∣ m' := by
      intro hqm'
      have hpow : q ^ (v + 1) ∣ m := by
        rw [hm_eq, pow_succ]
        exact mul_dvd_mul_left (q ^ v) hqm'
      have hle : v + 1 ≤ m.factorization q :=
        (Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.ne_of_gt hm_pos)).mp hpow
      omega
    have hcop_qm' : Nat.Coprime q m' := hq.coprime_iff_not_dvd.mpr hq_not_m'
    have hcop_q8 : Nat.Coprime q 8 := by
      have h2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr (by
        intro hd; have hle := Nat.le_of_dvd (by omega) hd; have := hq.two_le; omega)
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_right 3
    have hcop_8m'_q : Nat.Coprime (8 * m') q := (hcop_q8.mul_right hcop_qm').symm
    obtain ⟨u, hq_not_u, hu_nonsq⟩ := exists_nonsquare_unit_zmod_prime hq hq2
    let crt := Nat.chineseRemainder hcop_8m'_q 1 u
    set M := crt.val + 8 * m' * q
    have hM_mod1 : M ≡ 1 [MOD 8 * m'] := by
      have h1 : crt.val ≡ 1 [MOD 8 * m'] := crt.property.1
      have h2 : 8 * m' * q ≡ 0 [MOD 8 * m'] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa [M] using h1.add h2
    have hM_modq : M ≡ u [MOD q] := by
      have h1 : crt.val ≡ u [MOD q] := crt.property.2
      have h2 : 8 * m' * q ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      simpa [M] using h1.add h2
    have hM_mod8 : M % 8 = 1 := by
      have h := hM_mod1.of_dvd (dvd_mul_right 8 m')
      simpa [Nat.ModEq] using h
    have hM_mod4 : M % 4 = 1 := by omega
    have hM_modm' : M ≡ 1 [MOD m'] := hM_mod1.of_dvd (dvd_mul_left m' 8)
    have hM_odd : Odd M := Nat.odd_iff.mpr (by omega)
    have hM_gt1 : 1 < M := by
      have hq2' : 2 ≤ q := hq.two_le
      have : 2 ≤ 8 * m' * q := by nlinarith
      dsimp [M]; omega
    have hcop_Mn : Nat.Coprime M n := by
      rw [hn_eq, hm_eq]
      have hM2 : Nat.Coprime M 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro h2; rcases h2 with ⟨t, ht⟩; omega) |>.symm
      have hMq : Nat.Coprime M q := (hq.coprime_iff_not_dvd.mpr (by
        intro hqM
        have hqM0 : M % q = 0 := Nat.mod_eq_zero_of_dvd hqM
        have hu0 : u % q = 0 := by rw [← hM_modq]; exact hqM0
        exact hq_not_u (Nat.dvd_of_mod_eq_zero hu0))).symm
      have hMm' : Nat.Coprime M m' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : M % m' = 1 % m' := hM_modm'
        rw [Nat.gcd_comm, Nat.gcd_rec, h1]
        by_cases hm'1 : m' = 1
        · rw [hm'1]; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < m')]; simp
      exact (hM2.pow_right e).mul_right ((hMq.pow_right v).mul_right hMm')
    have hjac_neg1 : jacobiSym (-1) M = 1 := by
      rw [jacobiSym.at_neg_one hM_odd]
      have hM4 : (M : ZMod 4) = 1 := by
        rw [← ZMod.natCast_mod, hM_mod4]; rfl
      rw [hM4]; rfl
    have hjac_2 : jacobiSym 2 M = 1 := by
      rw [jacobiSym.at_two hM_odd]
      have hM8 : (M : ZMod 8) = 1 := by
        rw [← ZMod.natCast_mod, hM_mod8]; rfl
      rw [hM8]; rfl
    have hjac_m' : jacobiSym (m' : ℤ) M = 1 := by
      rw [jacobiSym.quadratic_reciprocity hm'_odd hM_odd]
      have hMdiv2 : Even (M / 2) := by
        rw [Nat.even_iff]; omega
      have hpow1 : (-1 : ℤ) ^ (m' / 2 * (M / 2)) = 1 :=
        (hMdiv2.mul_left _).neg_one_pow
      rw [hpow1, one_mul]
      have hmod : ((M : ℤ) % (m' : ℤ)) = ((1 : ℤ) % (m' : ℤ)) := by
        exact_mod_cast hM_modm'
      rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
    have hjac_q : jacobiSym (q : ℤ) M = -1 := by
      rw [jacobiSym.quadratic_reciprocity hq_odd hM_odd]
      have hMdiv2 : Even (M / 2) := by rw [Nat.even_iff]; omega
      have hpow1 : (-1 : ℤ) ^ (q / 2 * (M / 2)) = 1 :=
        (hMdiv2.mul_left _).neg_one_pow
      rw [hpow1, one_mul]
      have hmod : ((M : ℤ) % (q : ℤ)) = ((u : ℤ) % (q : ℤ)) := by
        exact_mod_cast hM_modq
      rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left]
      have : Fact (Nat.Prime q) := ⟨hq⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact (legendreSym.eq_neg_one_iff q).mpr (by simpa using hu_nonsq)
    have hjac_total : jacobiSym (-(n : ℤ)) M = -1 := by
      have hne : -(n : ℤ) = (-1) * ((2 : ℤ) ^ e * ((q : ℤ) ^ v * (m' : ℤ))) := by
        rw [hn_eq, hm_eq]; push_cast; ring
      rw [hne, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
          jacobiSym.pow_left, jacobiSym.pow_left,
          hjac_neg1, hjac_2, hjac_q, hjac_m', one_pow, hv_odd.neg_one_pow]
      ring
    have hex_p : ∃ p ∈ M.primeFactorsList, jacobiSym (-(n : ℤ)) p = -1 := by
      have hprod : jacobiSym (-(n : ℤ)) M =
          (M.primeFactorsList.map (fun p => jacobiSym (-(n : ℤ)) p)).prod := by
        have hgen : ∀ l : List ℕ, (∀ p ∈ l, p ≠ 0) → jacobiSym (-(n : ℤ)) l.prod =
            (l.map (fun p => jacobiSym (-(n : ℤ)) p)).prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            have hx_ne : x ≠ 0 := hl x List.mem_cons_self
            have hxs_ne : xs.prod ≠ 0 := List.prod_ne_zero (fun h0 =>
              hl 0 (List.mem_cons_of_mem x h0) rfl)
            have : NeZero x := ⟨hx_ne⟩
            have : NeZero xs.prod := ⟨hxs_ne⟩
            rw [List.prod_cons, List.map_cons, List.prod_cons, jacobiSym.mul_right,
                ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
        rw [← hgen _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero),
            Nat.prod_primeFactorsList (by omega)]
      rw [hprod] at hjac_total
      by_contra hnone
      push Not at hnone
      have hall1 : ∀ p ∈ M.primeFactorsList, jacobiSym (-(n : ℤ)) p = 1 := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactorsList hp
        have hpM : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp
        have hpn : ¬ p ∣ n := by
          intro hdn
          have := Nat.dvd_gcd hpM hdn
          rw [hcop_Mn.gcd_eq_one] at this
          exact hprime.not_dvd_one this
        have hne0 : jacobiSym (-(n : ℤ)) p ≠ 0 := by
          have : Fact (Nat.Prime p) := ⟨hprime⟩
          rw [← jacobiSym.legendreSym.to_jacobiSym]
          intro h0
          have hz := (legendreSym.eq_zero_iff p (-(n : ℤ))).mp h0
          have hz' : (n : ZMod p) = 0 := by
            have : -(n : ZMod p) = 0 := by simpa using hz
            exact neg_eq_zero.mp this
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp hz')
        have htri := jacobiSym.trichotomy (-(n : ℤ)) p
        have hne1 := hnone p hp
        omega
      have hprod1 : (M.primeFactorsList.map (fun p => jacobiSym (-(n : ℤ)) p)).prod = 1 := by
        have hgen : ∀ l : List ℕ, (∀ p ∈ l, jacobiSym (-(n : ℤ)) p = 1) →
            (l.map (fun p => jacobiSym (-(n : ℤ)) p)).prod = 1 := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.map_cons, List.prod_cons, hl x List.mem_cons_self,
                ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), one_mul]
        exact hgen _ hall1
      omega
    obtain ⟨p, hp_mem, hp_jac⟩ := hex_p
    have hp := Nat.prime_of_mem_primeFactorsList hp_mem
    have hpM := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hpn : ¬ p ∣ n := by
      intro hdn
      have := Nat.dvd_gcd hpM hdn
      rw [hcop_Mn.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact ⟨p, hp, hpn, by simpa using not_isSquare_of_jacobiSym_eq_neg_one hp hp_jac⟩

/-- Solution set S(b, k₁) for Hong-Zhang Proposition 2.1. -/
def hzSet (b k₁ : ℕ) : Finset (ℕ × ℕ) :=
  let B := 24 * b * k₁ + b + 24 + 1
  (Finset.range B ×ˢ Finset.range B).filter (fun p =>
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ b ∣ (p.1 ^ 2 - 1) ∧ 24 ∣ (p.2 ^ 2 - 1) ∧
    b * p.2 ^ 2 + 24 * p.1 ^ 2 = 24 * b * k₁ + b + 24)

lemma card_hzSet_eq_coeff (b k₁ : ℕ) (hb : 0 < b) :
    ((hzSet b k₁).card : ZMod 2) = PowerSeries.coeff k₁ (fSeries b * fSeries 24) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (fSeries b) * PowerSeries.coeff j (fSeries 24)) k₁]
  simp only [coeff_fSeries]
  have hsum : ∑ u ∈ Finset.range (k₁ + 1),
      (if IsSquare (b * u + 1) then (1 : ZMod 2) else 0) *
      (if IsSquare (24 * (k₁ - u) + 1) then 1 else 0) =
      (((Finset.range (k₁ + 1)).filter
        (fun u => IsSquare (b * u + 1) ∧ IsSquare (24 * (k₁ - u) + 1))).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : IsSquare (b * u + 1) <;> by_cases h2 : IsSquare (24 * (k₁ - u) + 1) <;> simp [h1, h2]
  rw [hsum]
  congr 1
  symm
  refine Finset.card_bij (fun u _ => (Nat.sqrt (b * u + 1), Nat.sqrt (24 * (k₁ - u) + 1))) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rcases hu with ⟨hu_lt, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hy' : Nat.sqrt (b * u + 1) = y := by rw [hy]; exact Nat.sqrt_eq y
    have hz' : Nat.sqrt (24 * (k₁ - u) + 1) = z := by rw [hz]; exact Nat.sqrt_eq z
    rw [hy', hz']
    simp only [hzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hy_pos : 1 ≤ y := by nlinarith
    have hz_pos : 1 ≤ z := by nlinarith
    have hy2 : y ^ 2 = b * u + 1 := by rw [sq]; exact hy.symm
    have hz2 : z ^ 2 = 24 * (k₁ - u) + 1 := by rw [sq]; exact hz.symm
    have heq : b * z ^ 2 + 24 * y ^ 2 = 24 * b * k₁ + b + 24 := by
      rw [hy2, hz2]
      have hle : u ≤ k₁ := by omega
      zify [hle]; ring
    refine ⟨⟨?_, ?_⟩, hy_pos, hz_pos, ?_, ?_, heq⟩
    · nlinarith
    · nlinarith
    · exact ⟨u, by omega⟩
    · exact ⟨k₁ - u, by omega⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    rcases hu₁.2.1 with ⟨y₁, hy₁⟩
    rcases hu₂.2.1 with ⟨y₂, hy₂⟩
    have h1 : Nat.sqrt (b * u₁ + 1) = y₁ := by rw [hy₁]; exact Nat.sqrt_eq y₁
    have h2 : Nat.sqrt (b * u₂ + 1) = y₂ := by rw [hy₂]; exact Nat.sqrt_eq y₂
    have hy_eq : y₁ = y₂ := by
      have := congrArg Prod.fst heq
      dsimp at this; rw [h1, h2] at this; exact this
    nlinarith
  · intro p hp
    simp only [hzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨_, hy1, hz1, ⟨u, hu⟩, ⟨v, hv⟩, heq⟩
    have hy2 : b * u + 1 = p.1 ^ 2 := by
      have : 1 ≤ p.1 ^ 2 := by nlinarith
      omega
    have hz2 : 24 * v + 1 = p.2 ^ 2 := by
      have : 1 ≤ p.2 ^ 2 := by nlinarith
      omega
    have huv : u + v = k₁ := by
      have h1 : b * (24 * v + 1) + 24 * (b * u + 1) = 24 * b * k₁ + b + 24 := by
        rw [hz2, hy2]; exact heq
      have h2 : 24 * b * (u + v) = 24 * b * k₁ := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24 * b) h2
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨p.1, by rw [hy2, sq]⟩, ⟨p.2, by rw [show k₁ - u = v by omega, hz2, sq]⟩⟩
    · ext
      · dsimp; rw [hy2, sq, Nat.sqrt_eq]
      · dsimp; rw [show k₁ - u = v by omega, hz2, sq, Nat.sqrt_eq]

lemma prime_dvd_pair_of_dvd_quad {b p Y Z : ℕ} (hp : Nat.Prime p)
    (hp_not_24b : ¬ p ∣ 24 * b) (hnsq : ¬ IsSquare (-(24 * b : ZMod p)))
    (hdvd : p ∣ b * Z ^ 2 + 24 * Y ^ 2) : p ∣ Y ∧ p ∣ Z := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpb : ¬ p ∣ b := fun h => hp_not_24b (dvd_mul_of_dvd_right h 24)
  have hmod : ((b * Z ^ 2 + 24 * Y ^ 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hpY : p ∣ Y := by
    rw [← ZMod.natCast_eq_zero_iff]
    by_contra hY0
    apply hnsq
    refine ⟨(b : ZMod p) * (Z : ZMod p) * (Y : ZMod p)⁻¹, ?_⟩
    have h1 : (b : ZMod p) * (Z : ZMod p) ^ 2 + (24 : ZMod p) * (Y : ZMod p) ^ 2 = 0 := by
      simpa using hmod
    have h2 : ((b : ZMod p) * (Z : ZMod p)) ^ 2 = -(24 * b : ZMod p) * (Y : ZMod p) ^ 2 := by
      linear_combination (b : ZMod p) * h1
    field_simp [hY0]
    linear_combination -h2
  refine ⟨hpY, ?_⟩
  rcases hpY with ⟨y, rfl⟩
  have hZ2 : p ∣ b * Z ^ 2 := by
    have h1 : p ∣ 24 * (p * y) ^ 2 := ⟨24 * p * y ^ 2, by ring⟩
    exact (Nat.dvd_add_left h1).mp hdvd
  have hZ2' : p ∣ Z ^ 2 := (hp.dvd_mul.mp hZ2).resolve_left hpb
  exact hp.dvd_of_dvd_pow hZ2'

lemma prime_pow_dvd_pair_of_dvd_quad {b p Y Z : ℕ} (hp : Nat.Prime p)
    (hp_not_24b : ¬ p ∣ 24 * b) (hnsq : ¬ IsSquare (-(24 * b : ZMod p))) :
    ∀ m : ℕ, p ^ (2 * m) ∣ b * Z ^ 2 + 24 * Y ^ 2 → p ^ m ∣ Y ∧ p ^ m ∣ Z := by
  intro m
  induction m generalizing Y Z with
  | zero => intro _; simp
  | succ m ih =>
    intro hdvd
    have hp1 : p ∣ b * Z ^ 2 + 24 * Y ^ 2 := by
      exact dvd_trans (dvd_pow_self p (by omega)) hdvd
    obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ := prime_dvd_pair_of_dvd_quad hp hp_not_24b hnsq hp1
    have hdvd' : p ^ (2 * m) ∣ b * z ^ 2 + 24 * y ^ 2 := by
      have h1 : p ^ (2 * (m + 1)) = p ^ 2 * p ^ (2 * m) := by rw [← pow_add]; congr 1; omega
      have h2 : b * (p * z) ^ 2 + 24 * (p * y) ^ 2 = p ^ 2 * (b * z ^ 2 + 24 * y ^ 2) := by ring
      rw [h1, h2] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hdvd
    obtain ⟨⟨y', hy'⟩, ⟨z', hz'⟩⟩ := ih hdvd'
    exact ⟨⟨y', by rw [hy']; ring⟩, ⟨z', by rw [hz']; ring⟩⟩

lemma hzSet_scale_card {b p t d k₁ : ℕ} (hb : 0 < b) (hp : Nat.Prime p)
    (hp_not_24b : ¬ p ∣ 24 * b) (hnsq : ¬ IsSquare (-(24 * b : ZMod p)))
    (hd_eq : 24 * b * d = p ^ (2 * t) - 1) :
    (hzSet b k₁).card = (hzSet b (p ^ (2 * t) * k₁ + d * (b + 24))).card := by
  have hcop : Nat.Coprime p (24 * b) := hp.coprime_iff_not_dvd.mpr hp_not_24b
  have hp2t_ge : 1 ≤ p ^ (2 * t) := Nat.one_le_pow _ _ hp.pos
  have hdvd_p2t : 24 * b ∣ p ^ (2 * t) - 1 := ⟨d, hd_eq.symm⟩
  set k₁' := p ^ (2 * t) * k₁ + d * (b + 24)
  have hrhs_eq : 24 * b * k₁' + b + 24 = p ^ (2 * t) * (24 * b * k₁ + b + 24) := by
    have h1 : 24 * b * (d * (b + 24)) = (p ^ (2 * t) - 1) * (b + 24) := by
      rw [← mul_assoc, hd_eq]
    dsimp only [k₁']
    rw [mul_add, h1]
    have h2 : (p ^ (2 * t) - 1) * (b + 24) + (b + 24) = p ^ (2 * t) * (b + 24) := by
      calc (p ^ (2 * t) - 1) * (b + 24) + (b + 24)
          = (p ^ (2 * t) - 1 + 1) * (b + 24) := by ring
        _ = p ^ (2 * t) * (b + 24) := by rw [Nat.sub_add_cancel hp2t_ge]
    linarith
  have hpt2 : (p ^ t) ^ 2 = p ^ (2 * t) := by rw [← pow_mul, mul_comm]
  have hsub_mul : ∀ x : ℕ, 1 ≤ x →
      (p ^ t * x) ^ 2 - 1 = (p ^ (2 * t) - 1) * x ^ 2 + (x ^ 2 - 1) := by
    intro x hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hpx : (p ^ t * x) ^ 2 = p ^ (2 * t) * x ^ 2 := by rw [mul_pow, hpt2]
    rw [hpx]
    have hle : 1 ≤ p ^ (2 * t) * x ^ 2 := by nlinarith
    zify [hp2t_ge, hx2, hle]
    ring
  have hsub_mul' : ∀ x : ℕ, 1 ≤ x →
      (p ^ t * x) ^ 2 - 1 = p ^ (2 * t) * (x ^ 2 - 1) + (p ^ (2 * t) - 1) := by
    intro x hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hpx : (p ^ t * x) ^ 2 = p ^ (2 * t) * x ^ 2 := by rw [mul_pow, hpt2]
    rw [hpx]
    have hle : 1 ≤ p ^ (2 * t) * x ^ 2 := by nlinarith
    zify [hp2t_ge, hx2, hle]
    ring
  refine Finset.card_bij (fun q _ => (p ^ t * q.1, p ^ t * q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [hzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    rcases hq with ⟨_, hq1, hq2, hbd, h24d, heq⟩
    have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
    have hY1 : 1 ≤ p ^ t * q.1 := by nlinarith
    have hZ1 : 1 ≤ p ^ t * q.2 := by nlinarith
    have heq' : b * (p ^ t * q.2) ^ 2 + 24 * (p ^ t * q.1) ^ 2 = 24 * b * k₁' + b + 24 := by
      rw [hrhs_eq, ← heq]
      calc b * (p ^ t * q.2) ^ 2 + 24 * (p ^ t * q.1) ^ 2
          = (p ^ t) ^ 2 * (b * q.2 ^ 2 + 24 * q.1 ^ 2) := by ring
        _ = p ^ (2 * t) * (b * q.2 ^ 2 + 24 * q.1 ^ 2) := by rw [hpt2]
    have hbd' : b ∣ (p ^ t * q.1) ^ 2 - 1 := by
      rw [hsub_mul q.1 hq1]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left b 24) hdvd_p2t) _) hbd
    have h24d' : 24 ∣ (p ^ t * q.2) ^ 2 - 1 := by
      rw [hsub_mul q.2 hq2]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right 24 b) hdvd_p2t) _) h24d
    refine ⟨⟨?_, ?_⟩, hY1, hZ1, hbd', h24d', heq'⟩
    · nlinarith
    · nlinarith
  · intro q₁ _ q₂ _ heq
    have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
    ext
    · exact Nat.eq_of_mul_eq_mul_left hpt_pos (congrArg Prod.fst heq)
    · exact Nat.eq_of_mul_eq_mul_left hpt_pos (congrArg Prod.snd heq)
  · intro Q hQ
    simp only [hzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hQ
    rcases hQ with ⟨_, hQ1, hQ2, hbd', h24d', heq'⟩
    have hdvdQ : p ^ (2 * t) ∣ b * Q.2 ^ 2 + 24 * Q.1 ^ 2 := by
      rw [heq', hrhs_eq]; exact dvd_mul_right _ _
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := prime_pow_dvd_pair_of_dvd_quad hp hp_not_24b hnsq t hdvdQ
    have hy1 : 1 ≤ y := by
      by_contra h0
      have hy0 : y = 0 := by omega
      rw [hy0, mul_zero] at hy
      omega
    have hz1 : 1 ≤ z := by
      by_contra h0
      have hz0 : z = 0 := by omega
      rw [hz0, mul_zero] at hz
      omega
    have heq : b * z ^ 2 + 24 * y ^ 2 = 24 * b * k₁ + b + 24 := by
      have h1 : p ^ (2 * t) * (b * z ^ 2 + 24 * y ^ 2) =
          p ^ (2 * t) * (24 * b * k₁ + b + 24) := by
        rw [← hrhs_eq, ← heq', hy, hz]
        calc p ^ (2 * t) * (b * z ^ 2 + 24 * y ^ 2)
            = (p ^ t) ^ 2 * (b * z ^ 2 + 24 * y ^ 2) := by rw [hpt2]
          _ = b * (p ^ t * z) ^ 2 + 24 * (p ^ t * y) ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1
    have hcop_b : Nat.Coprime (p ^ (2 * t)) b :=
      (hcop.coprime_dvd_right (dvd_mul_left b 24)).pow_left _
    have hcop_24 : Nat.Coprime (p ^ (2 * t)) 24 :=
      (hcop.coprime_dvd_right (dvd_mul_right 24 b)).pow_left _
    have hbd : b ∣ y ^ 2 - 1 := by
      rw [hy, hsub_mul' y hy1] at hbd'
      have h2 : b ∣ p ^ (2 * t) * (y ^ 2 - 1) :=
        (Nat.dvd_add_left (dvd_trans (dvd_mul_left b 24) hdvd_p2t)).mp hbd'
      exact hcop_b.symm.dvd_of_dvd_mul_left h2
    have h24d : 24 ∣ z ^ 2 - 1 := by
      rw [hz, hsub_mul' z hz1] at h24d'
      have h2 : 24 ∣ p ^ (2 * t) * (z ^ 2 - 1) :=
        (Nat.dvd_add_left (dvd_trans (dvd_mul_right 24 b) hdvd_p2t)).mp h24d'
      exact hcop_24.symm.dvd_of_dvd_mul_left h2
    refine ⟨(y, z), ?_, by ext <;> simp [hy, hz]⟩
    simp only [hzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by nlinarith, by nlinarith⟩, hy1, hz1, hbd, h24d, heq⟩

lemma hong_zhang_prop_2_1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hfg : fSeries a = fSeries b * fSeries 24) :
    a * (b + 24) = 24 * b := by
  have h24b_pos : 0 < 24 * b := by omega
  obtain ⟨p, hp, hp_not_24b, hnsq⟩ := exists_prime_nonresidue_neg (24 * b) h24b_pos
  have hcop : Nat.Coprime p (24 * b) := hp.coprime_iff_not_dvd.mpr hp_not_24b
  set t := Nat.totient (24 * b)
  have ht_pos : 0 < t := Nat.totient_pos.mpr h24b_pos
  have hmod : p ^ t ≡ 1 [MOD 24 * b] := Nat.ModEq.pow_totient hcop
  have hmod2 : p ^ (2 * t) ≡ 1 [MOD 24 * b] := by
    rw [two_mul, pow_add]; simpa using hmod.mul hmod
  have hp2t_ge : 1 ≤ p ^ (2 * t) := Nat.one_le_pow _ _ hp.pos
  have hp2t_gt1 : 1 < p ^ (2 * t) := by
    have : 2 ≤ p := hp.two_le
    have : 2 ^ 2 ≤ p ^ (2 * t) := by
      calc 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ p ^ (2 * t) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hdvd_p2t : 24 * b ∣ p ^ (2 * t) - 1 := (Nat.modEq_iff_dvd' hp2t_ge).mp hmod2.symm
  set d := (p ^ (2 * t) - 1) / (24 * b)
  have hd_eq : 24 * b * d = p ^ (2 * t) - 1 := Nat.mul_div_cancel' hdvd_p2t
  have hscale : ∀ k₁ : ℕ,
      (hzSet b k₁).card = (hzSet b (p ^ (2 * t) * k₁ + d * (b + 24))).card :=
    fun k₁ => hzSet_scale_card hb hp hp_not_24b (by simpa [Nat.cast_mul] using hnsq) hd_eq
  -- For every k₁, square status is preserved under scaling
  have hsq_iff : ∀ k₁ : ℕ,
      IsSquare (a * k₁ + 1) ↔ IsSquare (a * (p ^ (2 * t) * k₁ + d * (b + 24)) + 1) := by
    intro k₁
    have hc1 := congrArg (PowerSeries.coeff k₁) hfg
    have hc2 := congrArg (PowerSeries.coeff (p ^ (2 * t) * k₁ + d * (b + 24))) hfg
    rw [coeff_fSeries, ← card_hzSet_eq_coeff b k₁ hb] at hc1
    rw [coeff_fSeries, ← card_hzSet_eq_coeff b _ hb] at hc2
    rw [hscale k₁] at hc1
    have heq : (if IsSquare (a * k₁ + 1) then (1 : ZMod 2) else 0) =
        (if IsSquare (a * (p ^ (2 * t) * k₁ + d * (b + 24)) + 1) then 1 else 0) :=
      hc1.trans hc2.symm
    by_cases h1 : IsSquare (a * k₁ + 1) <;>
    by_cases h2 : IsSquare (a * (p ^ (2 * t) * k₁ + d * (b + 24)) + 1) <;>
    simp [h1, h2] at heq ⊢
  -- Specialize to k₁(r) = a r^2 + 2 r for large r
  set Δ : ℤ := ((p ^ (2 * t) : ℤ) - 1) * ((a : ℤ) * ((b : ℤ) + 24) - 24 * (b : ℤ))
  set r : ℕ := Δ.natAbs + 1
  set k₁ := a * r ^ 2 + 2 * r
  have hk1_sq : IsSquare (a * k₁ + 1) := ⟨a * r + 1, by dsimp [k₁]; ring⟩
  have hk1'_sq : IsSquare (a * (p ^ (2 * t) * k₁ + d * (b + 24)) + 1) := (hsq_iff k₁).mp hk1_sq
  rcases hk1'_sq with ⟨w, hw⟩
  set M : ℕ := p ^ t * (a * r + 1)
  have hdiff : (24 * b : ℤ) * ((w : ℤ) ^ 2 - (M : ℤ) ^ 2) = Δ := by
    have hwz : (w : ℤ) ^ 2 = (a : ℤ) * ((p ^ (2 * t) : ℤ) * (k₁ : ℤ) + (d : ℤ) * ((b : ℤ) + 24)) + 1 := by
      have : w ^ 2 = a * (p ^ (2 * t) * k₁ + d * (b + 24)) + 1 := by rw [sq]; exact hw.symm
      exact_mod_cast this
    have hdz : (24 * b : ℤ) * (d : ℤ) = (p ^ (2 * t) : ℤ) - 1 := by
      have := hd_eq
      zify [hp2t_ge] at this
      exact this
    have hpt2 : ((p ^ t : ℕ) : ℤ) ^ 2 = (p ^ (2 * t) : ℤ) := by
      have : (p ^ t) ^ 2 = p ^ (2 * t) := by rw [← pow_mul, mul_comm]
      exact_mod_cast this
    have hMz : (M : ℤ) ^ 2 = (p ^ (2 * t) : ℤ) * ((a : ℤ) * (k₁ : ℤ) + 1) := by
      have hM : M ^ 2 = p ^ (2 * t) * (a * k₁ + 1) := by
        dsimp [M, k₁]
        have : (p ^ t) ^ 2 = p ^ (2 * t) := by rw [← pow_mul, mul_comm]
        calc (p ^ t * (a * r + 1)) ^ 2 = (p ^ t) ^ 2 * (a * r + 1) ^ 2 := by ring
          _ = p ^ (2 * t) * (a * (a * r ^ 2 + 2 * r) + 1) := by rw [this]; ring
      exact_mod_cast hM
    calc (24 * b : ℤ) * ((w : ℤ) ^ 2 - (M : ℤ) ^ 2)
        = (a : ℤ) * ((24 * b : ℤ) * (d : ℤ)) * ((b : ℤ) + 24) +
          (24 * b : ℤ) * (1 - (p ^ (2 * t) : ℤ)) := by
          rw [hwz, hMz]; ring
      _ = (a : ℤ) * ((p ^ (2 * t) : ℤ) - 1) * ((b : ℤ) + 24) +
          (24 * b : ℤ) * (1 - (p ^ (2 * t) : ℤ)) := by rw [hdz]
      _ = Δ := by dsimp [Δ]; ring
  have hwM : w = M := by
    by_contra hne
    have hbig : (Δ.natAbs : ℤ) < (24 * b : ℤ) * (M : ℤ) := by
      have h1 : (r : ℤ) ≤ (M : ℤ) := by
        have hpt : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
        have hrle : r ≤ M := by
          dsimp [M]
          calc r ≤ a * r + 1 := by nlinarith
            _ ≤ p ^ t * (a * r + 1) := Nat.le_mul_of_pos_left _ hpt
        exact_mod_cast hrle
      have h2 : (1 : ℤ) ≤ 24 * b := by omega
      have h3 : (Δ.natAbs : ℤ) < r := by dsimp [r]; omega
      nlinarith
    have hge : (24 * b : ℤ) * (M : ℤ) ≤ |(24 * b : ℤ) * ((w : ℤ) ^ 2 - (M : ℤ) ^ 2)| := by
      have hfac : (w : ℤ) ^ 2 - (M : ℤ) ^ 2 = ((w : ℤ) - (M : ℤ)) * ((w : ℤ) + (M : ℤ)) := by ring
      rw [hfac, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 24),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ (b : ℤ)),
          abs_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ (w : ℤ) + (M : ℤ))]
      have habs1 : (1 : ℤ) ≤ |(w : ℤ) - (M : ℤ)| := by
        rw [Int.abs_eq_natAbs]
        have hnat : ((w : ℤ) - (M : ℤ)).natAbs ≠ 0 := by omega
        omega
      have hsum_ge : (M : ℤ) ≤ (w : ℤ) + (M : ℤ) := by omega
      have hprod_ge : (M : ℤ) ≤ |(w : ℤ) - (M : ℤ)| * ((w : ℤ) + (M : ℤ)) := by nlinarith
      nlinarith
    rw [hdiff] at hge
    have : |Δ| = (Δ.natAbs : ℤ) := Int.abs_eq_natAbs Δ
    omega
  have hΔ0 : Δ = 0 := by rw [← hdiff, hwM, sub_self, mul_zero]
  have hfac0 : (a : ℤ) * ((b : ℤ) + 24) - 24 * (b : ℤ) = 0 := by
    have hp2t_z : (1 : ℤ) < (p ^ (2 * t) : ℤ) := by exact_mod_cast hp2t_gt1
    have hne0 : (p ^ (2 * t) : ℤ) - 1 ≠ 0 := by omega
    exact (mul_eq_zero.mp hΔ0).resolve_left hne0
  have heqZ : (a : ℤ) * ((b : ℤ) + 24) = 24 * (b : ℤ) := by linarith
  exact_mod_cast heqZ

lemma converse_seven_pairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hfg : fSeries a = fSeries b * fSeries 24) :
    (a, b) ∈ ({(6, 8), (8, 12), (12, 24), (15, 40), (16, 48), (20, 120), (21, 168)} :
      Finset (ℕ × ℕ)) := by
  have heq := hong_zhang_prop_2_1 ha hb hfg
  have ha_lt : a < 24 := by nlinarith
  have hcoeff1 : (if IsSquare (a + 1) then (1 : ZMod 2) else 0) =
      1 + (if IsSquare (b + 1) then (1 : ZMod 2) else 0) := by
    have h1 := congrArg (PowerSeries.coeff 1) hfg
    rw [coeff_fSeries, mul_one, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (fSeries b) * PowerSeries.coeff j (fSeries 24)) 1] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, coeff_fSeries, mul_zero, mul_one] at h1
    have hsq1 : IsSquare (1 : ℕ) := ⟨1, by norm_num⟩
    have hsq25 : IsSquare (25 : ℕ) := ⟨5, by norm_num⟩
    simpa [hsq1, hsq25] using h1
  have hnot_sq : ∀ n k : ℕ, k * k < n → n < (k + 1) * (k + 1) → ¬ IsSquare n := by
    rintro n k hlt hgt ⟨m, hm⟩
    have h1 : k < m := by nlinarith
    have h2 : m < k + 1 := by nlinarith
    omega
  interval_cases a
  all_goals
    try (exfalso; omega)
  · -- a = 6
    have hb8 : b = 8 := by omega
    subst hb8; decide
  · -- a = 8
    have hb12 : b = 12 := by omega
    subst hb12; decide
  · -- a = 12
    have hb24 : b = 24 := by omega
    subst hb24; decide
  · -- a = 15
    have hb40 : b = 40 := by omega
    subst hb40; decide
  · -- a = 16
    have hb48 : b = 48 := by omega
    subst hb48; decide
  · -- a = 18, b = 72
    have hb72 : b = 72 := by omega
    subst hb72
    have h1 : ¬ IsSquare 19 := hnot_sq 19 4 (by norm_num) (by norm_num)
    have h2 : ¬ IsSquare 73 := hnot_sq 73 8 (by norm_num) (by norm_num)
    simp [h1, h2] at hcoeff1
  · -- a = 20
    have hb120 : b = 120 := by omega
    subst hb120; decide
  · -- a = 21
    have hb168 : b = 168 := by omega
    subst hb168; decide
  · -- a = 22, b = 264
    have hb264 : b = 264 := by omega
    subst hb264
    have h1 : ¬ IsSquare 23 := hnot_sq 23 4 (by norm_num) (by norm_num)
    have h2 : ¬ IsSquare 265 := hnot_sq 265 16 (by norm_num) (by norm_num)
    simp [h1, h2] at hcoeff1
  · -- a = 23, b = 552
    have hb552 : b = 552 := by omega
    subst hb552
    have h1 : ¬ IsSquare 24 := hnot_sq 24 4 (by norm_num) (by norm_num)
    have h2 : ¬ IsSquare 553 := hnot_sq 553 23 (by norm_num) (by norm_num)
    simp [h1, h2] at hcoeff1

/-! ### Part 3A: Jacobi's Triple Product Identity modulo 2 -/

abbrev LaurentPS := ℤ → PowerSeries (ZMod 2)

noncomputable def mulPlus (d : ℕ) (a : LaurentPS) : LaurentPS :=
  fun k => a k + PowerSeries.X ^ d * a (k - 1)

noncomputable def mulMinus (d : ℕ) (a : LaurentPS) : LaurentPS :=
  fun k => a k + PowerSeries.X ^ d * a (k + 1)

noncomputable def delta0 : LaurentPS :=
  fun k => if k = 0 then 1 else 0

lemma mulPlus_comm (d₁ d₂ : ℕ) (a : LaurentPS) :
    mulPlus d₁ (mulPlus d₂ a) = mulPlus d₂ (mulPlus d₁ a) := by
  funext k; simp only [mulPlus]; ring

lemma mulMinus_comm (d₁ d₂ : ℕ) (a : LaurentPS) :
    mulMinus d₁ (mulMinus d₂ a) = mulMinus d₂ (mulMinus d₁ a) := by
  funext k; simp only [mulMinus]; ring

lemma mulPlus_mulMinus_comm (d₁ d₂ : ℕ) (a : LaurentPS) :
    mulPlus d₁ (mulMinus d₂ a) = mulMinus d₂ (mulPlus d₁ a) := by
  funext k
  simp only [mulPlus, mulMinus]
  have h1 : k - 1 + 1 = k := by ring
  have h2 : k + 1 - 1 = k := by ring
  rw [h1, h2]
  ring

noncomputable def cN : ℕ → LaurentPS
  | 0 => delta0
  | N + 1 => mulPlus (2 * N + 1) (mulMinus (2 * N + 1) (cN N))

noncomputable def aN : ℕ → LaurentPS
  | 0 => delta0
  | N + 1 => mulPlus (2 * N + 3) (mulMinus (2 * N + 1) (aN N))

noncomputable def bN : ℕ → LaurentPS
  | 0 => mulPlus 1 delta0
  | N + 1 => mulPlus (2 * N + 3) (mulMinus (2 * N + 3) (bN N))

lemma cN_succ_eq_aN (N : ℕ) :
    cN (N + 1) = mulPlus 1 (mulMinus (2 * N + 1) (aN N)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h2N : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
    change mulPlus (2 * (N + 1) + 1) (mulMinus (2 * (N + 1) + 1) (cN (N + 1))) =
      mulPlus 1 (mulMinus (2 * (N + 1) + 1) (mulPlus (2 * N + 3) (mulMinus (2 * N + 1) (aN N))))
    rw [ih, h2N, mulPlus_mulMinus_comm (2 * N + 3) (2 * N + 3),
        mulPlus_comm (2 * N + 3) 1, ← mulPlus_mulMinus_comm 1 (2 * N + 3)]

lemma cN_succ_eq_bN (N : ℕ) :
    cN (N + 1) = mulMinus 1 (bN N) := by
  induction N with
  | zero =>
    simp only [cN, bN, mulPlus_mulMinus_comm]
  | succ N ih =>
    have h2N : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
    change mulPlus (2 * (N + 1) + 1) (mulMinus (2 * (N + 1) + 1) (cN (N + 1))) =
      mulMinus 1 (mulPlus (2 * N + 3) (mulMinus (2 * N + 3) (bN N)))
    rw [ih, h2N, mulMinus_comm (2 * N + 3) 1, mulPlus_mulMinus_comm]

lemma cN_neg (N : ℕ) (k : ℤ) : cN N (-k) = cN N k := by
  induction N generalizing k with
  | zero =>
    simp [cN, delta0]
  | succ N ih =>
    simp only [cN]
    have h1 : mulPlus (2 * N + 1) (mulMinus (2 * N + 1) (cN N)) (-k) =
        mulMinus (2 * N + 1) (mulPlus (2 * N + 1) (cN N)) k := by
      simp only [mulPlus, mulMinus]
      have ha : -k + 1 = -(k - 1) := by ring
      have hb : -k - 1 = -(k + 1) := by ring
      have hc : -(k + 1) + 1 = -k := by ring
      have hd : k + 1 - 1 = k := by ring
      rw [ha, hb, hc, hd, ih k, ih (k - 1), ih (k + 1)]
    rw [h1, ← mulPlus_mulMinus_comm]

lemma mulPlus_val_bound {d : ℕ} (hd : 1 ≤ d) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0) :
    ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (mulPlus d a k) = 0 := by
  intro k j hj
  simp only [mulPlus, map_add, PowerSeries.coeff_X_pow_mul']
  rw [ha k j hj, zero_add]
  split_ifs with hdj
  · apply ha (k - 1) (j - d)
    have h1 : k.natAbs ≤ (k - 1).natAbs + 1 := by omega
    omega
  · rfl

lemma mulMinus_val_bound {d : ℕ} (hd : 1 ≤ d) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0) :
    ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (mulMinus d a k) = 0 := by
  intro k j hj
  simp only [mulMinus, map_add, PowerSeries.coeff_X_pow_mul']
  rw [ha k j hj, zero_add]
  split_ifs with hdj
  · apply ha (k + 1) (j - d)
    have h1 : k.natAbs ≤ (k + 1).natAbs + 1 := by omega
    omega
  · rfl

lemma cN_val_bound (N : ℕ) :
    ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (cN N k) = 0 := by
  induction N with
  | zero =>
    intro k j hj
    have hk : k ≠ 0 := by omega
    simp [cN, delta0, hk]
  | succ N ih =>
    exact mulPlus_val_bound (by omega) (mulMinus_val_bound (by omega) ih)

lemma cN_coeff_step (N : ℕ) (k : ℤ) {n : ℕ} (hn : n ≤ 2 * N) :
    PowerSeries.coeff n (cN (N + 1) k) = PowerSeries.coeff n (cN N k) := by
  simp only [cN, mulPlus, mulMinus, map_add, PowerSeries.coeff_X_pow_mul']
  have hlt : ¬ 2 * N + 1 ≤ n := by omega
  simp [hlt]

lemma cN_coeff_stable {n N : ℕ} (h : n ≤ N) (k : ℤ) :
    PowerSeries.coeff n (cN N k) = PowerSeries.coeff n (cN n k) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [cN_coeff_step m k (by omega), ih]

noncomputable def cInf (k : ℤ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => PowerSeries.coeff n (cN n k)

lemma coeff_cInf_eq_cN {n N : ℕ} (h : n ≤ N) (k : ℤ) :
    PowerSeries.coeff n (cInf k) = PowerSeries.coeff n (cN N k) := by
  simp only [cInf, PowerSeries.coeff_mk]
  exact (cN_coeff_stable h k).symm

lemma cInf_neg (k : ℤ) : cInf (-k) = cInf k := by
  ext n
  simp only [cInf, PowerSeries.coeff_mk, cN_neg]

lemma cInf_val_bound (k : ℤ) {j : ℕ} (hj : j < k.natAbs) :
    PowerSeries.coeff j (cInf k) = 0 := by
  rw [coeff_cInf_eq_cN (le_rfl)]
  exact cN_val_bound j k j hj

noncomputable def scaleM (M : ℕ) (a : LaurentPS) : LaurentPS :=
  fun k => PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat) * a k

noncomputable def tShift (a : LaurentPS) : LaurentPS :=
  fun k => PowerSeries.X * a (k - 1)

lemma scaleM_mulPlus (M d : ℕ) (a : LaurentPS) {k : ℤ} (hk : 1 ≤ k + (M : ℤ)) :
    scaleM M (mulPlus d a) k = mulPlus (d + 2) (scaleM M a) k := by
  simp only [scaleM, mulPlus, mul_add]
  congr 1
  have h1 : 2 * (k + (M : ℤ)).toNat + d = d + 2 + 2 * (k - 1 + (M : ℤ)).toNat := by omega
  calc PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat) * (PowerSeries.X ^ d * a (k - 1))
      = PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat + d) * a (k - 1) := by rw [← mul_assoc, ← pow_add]
    _ = PowerSeries.X ^ (d + 2 + 2 * (k - 1 + (M : ℤ)).toNat) * a (k - 1) := by rw [h1]
    _ = PowerSeries.X ^ (d + 2) * (PowerSeries.X ^ (2 * (k - 1 + (M : ℤ)).toNat) * a (k - 1)) := by
        rw [pow_add, mul_assoc]

lemma scaleM_mulMinus (M d : ℕ) (a : LaurentPS) {k : ℤ} (hk : 0 ≤ k + (M : ℤ)) :
    scaleM M (mulMinus (d + 2) a) k = mulMinus d (scaleM M a) k := by
  simp only [scaleM, mulMinus, mul_add]
  congr 1
  have h1 : 2 * (k + (M : ℤ)).toNat + (d + 2) = d + 2 * (k + 1 + (M : ℤ)).toNat := by omega
  calc PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat) * (PowerSeries.X ^ (d + 2) * a (k + 1))
      = PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat + (d + 2)) * a (k + 1) := by rw [← mul_assoc, ← pow_add]
    _ = PowerSeries.X ^ (d + 2 * (k + 1 + (M : ℤ)).toNat) * a (k + 1) := by rw [h1]
    _ = PowerSeries.X ^ d * (PowerSeries.X ^ (2 * (k + 1 + (M : ℤ)).toNat) * a (k + 1)) := by
        rw [pow_add, mul_assoc]

lemma tShift_scaleM_mulMinus_one (M : ℕ) (a : LaurentPS) {k : ℤ} (hk : 1 ≤ k + (M : ℤ)) :
    tShift (scaleM M (mulMinus 1 a)) k = mulPlus 1 (scaleM M a) k := by
  simp only [tShift, scaleM, mulMinus, mulPlus, pow_one, mul_add]
  have hk1 : k - 1 + 1 = k := by ring
  rw [hk1]
  have h1 : 1 + (2 * (k - 1 + (M : ℤ)).toNat + 1) = 2 * (k + (M : ℤ)).toNat := by omega
  have hterm : PowerSeries.X * (PowerSeries.X ^ (2 * (k - 1 + (M : ℤ)).toNat) * (PowerSeries.X * a k)) =
      PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat) * a k := by
    calc PowerSeries.X * (PowerSeries.X ^ (2 * (k - 1 + (M : ℤ)).toNat) * (PowerSeries.X * a k))
        = (PowerSeries.X ^ 1 * (PowerSeries.X ^ (2 * (k - 1 + (M : ℤ)).toNat) * PowerSeries.X ^ 1)) * a k := by
          simp only [pow_one]; ring
      _ = PowerSeries.X ^ (1 + (2 * (k - 1 + (M : ℤ)).toNat + 1)) * a k := by
          rw [← pow_add, ← pow_add]
      _ = PowerSeries.X ^ (2 * (k + (M : ℤ)).toNat) * a k := by rw [h1]
  rw [hterm, add_comm]

lemma scaleM_delta0 (M : ℕ) (k : ℤ) :
    scaleM M delta0 k = PowerSeries.X ^ (2 * M) * delta0 k := by
  simp only [scaleM, delta0]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

lemma scaleM_bN (M N : ℕ) :
    ∀ k : ℤ, (N : ℤ) + 1 ≤ k + (M : ℤ) →
      scaleM M (bN N) k = PowerSeries.X ^ (2 * M) * mulPlus (2 * N + 3) (aN N) k := by
  induction N with
  | zero =>
    intro k hk
    simp only [bN, aN]
    rw [scaleM_mulPlus M 1 delta0 (by omega)]
    simp only [mulPlus, scaleM_delta0]
    ring
  | succ N ih =>
    intro k hk
    simp only [bN, aN]
    rw [scaleM_mulPlus M (2 * N + 3) _ (by omega)]
    have hmul : ∀ j : ℤ, (N : ℤ) + 1 ≤ j + (M : ℤ) →
        scaleM M (mulMinus (2 * N + 3) (bN N)) j =
        PowerSeries.X ^ (2 * M) * mulMinus (2 * N + 1) (mulPlus (2 * N + 3) (aN N)) j := by
      intro j hj
      rw [scaleM_mulMinus M (2 * N + 1) (bN N) (by omega)]
      simp only [mulMinus]
      rw [ih j hj, ih (j + 1) (by omega)]
      ring
    simp only [mulPlus]
    rw [hmul k (by omega), hmul (k - 1) (by omega)]
    have hcomm := congrFun (mulPlus_mulMinus_comm (2 * N + 3) (2 * N + 1) (aN N))
    simp only [mulPlus, mulMinus] at hcomm ⊢
    rw [← hcomm k, ← hcomm (k - 1)]
    ring

lemma cN_telescope (N : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    cN (N + 1) k + PowerSeries.X ^ (2 * N + 3) * cN (N + 1) (k - 1) =
    PowerSeries.X ^ (2 * k - 1) * cN (N + 1) (k - 1) +
    PowerSeries.X ^ (2 * N + 2 + 2 * k) * cN (N + 1) k := by
  set M := N + 3
  have hLHS : mulMinus (2 * N + 1) (tShift (scaleM M (cN (N + 1)))) k =
      PowerSeries.X ^ (2 * M) *
        (PowerSeries.X ^ (2 * k - 1) * cN (N + 1) (k - 1) +
         PowerSeries.X ^ (2 * N + 2 + 2 * k) * cN (N + 1) k) := by
    simp only [mulMinus, tShift, scaleM]
    have hk1 : (k : ℤ) + 1 - 1 = k := by ring
    rw [hk1]
    have he1 : 1 + 2 * ((k : ℤ) - 1 + (M : ℤ)).toNat = 2 * M + (2 * k - 1) := by omega
    have he2 : (2 * N + 1) + (1 + 2 * ((k : ℤ) + (M : ℤ)).toNat) = 2 * M + (2 * N + 2 + 2 * k) := by omega
    have ht1 : PowerSeries.X * (PowerSeries.X ^ (2 * ((k : ℤ) - 1 + (M : ℤ)).toNat) * cN (N + 1) (k - 1)) =
        PowerSeries.X ^ (2 * M) * (PowerSeries.X ^ (2 * k - 1) * cN (N + 1) (k - 1)) := by
      calc PowerSeries.X * (PowerSeries.X ^ (2 * ((k : ℤ) - 1 + (M : ℤ)).toNat) * cN (N + 1) (k - 1))
          = (PowerSeries.X ^ 1 * PowerSeries.X ^ (2 * ((k : ℤ) - 1 + (M : ℤ)).toNat)) * cN (N + 1) (k - 1) := by
            simp only [pow_one]; ring
        _ = PowerSeries.X ^ (1 + 2 * ((k : ℤ) - 1 + (M : ℤ)).toNat) * cN (N + 1) (k - 1) := by rw [← pow_add]
        _ = PowerSeries.X ^ (2 * M + (2 * k - 1)) * cN (N + 1) (k - 1) := by rw [he1]
        _ = PowerSeries.X ^ (2 * M) * (PowerSeries.X ^ (2 * k - 1) * cN (N + 1) (k - 1)) := by
            rw [pow_add, mul_assoc]
    have ht2 : PowerSeries.X ^ (2 * N + 1) *
          (PowerSeries.X * (PowerSeries.X ^ (2 * ((k : ℤ) + (M : ℤ)).toNat) * cN (N + 1) k)) =
        PowerSeries.X ^ (2 * M) * (PowerSeries.X ^ (2 * N + 2 + 2 * k) * cN (N + 1) k) := by
      calc PowerSeries.X ^ (2 * N + 1) *
              (PowerSeries.X * (PowerSeries.X ^ (2 * ((k : ℤ) + (M : ℤ)).toNat) * cN (N + 1) k))
          = (PowerSeries.X ^ (2 * N + 1) * (PowerSeries.X ^ 1 * PowerSeries.X ^ (2 * ((k : ℤ) + (M : ℤ)).toNat))) *
              cN (N + 1) k := by simp only [pow_one]; ring
        _ = PowerSeries.X ^ ((2 * N + 1) + (1 + 2 * ((k : ℤ) + (M : ℤ)).toNat)) * cN (N + 1) k := by
            rw [← pow_add, ← pow_add]
        _ = PowerSeries.X ^ (2 * M + (2 * N + 2 + 2 * k)) * cN (N + 1) k := by rw [he2]
        _ = PowerSeries.X ^ (2 * M) * (PowerSeries.X ^ (2 * N + 2 + 2 * k) * cN (N + 1) k) := by
            rw [pow_add, mul_assoc]
    rw [ht1, ht2, ← mul_add]
  have hRHS : mulMinus (2 * N + 1) (tShift (scaleM M (cN (N + 1)))) k =
      PowerSeries.X ^ (2 * M) * (mulPlus (2 * N + 3) (cN (N + 1)) k) := by
    have hstep : ∀ j : ℤ, (N : ℤ) + 2 ≤ j + (M : ℤ) →
        tShift (scaleM M (cN (N + 1))) j =
        PowerSeries.X ^ (2 * M) * mulPlus 1 (mulPlus (2 * N + 3) (aN N)) j := by
      intro j hj
      rw [cN_succ_eq_bN N, tShift_scaleM_mulMinus_one M (bN N) (by omega)]
      change scaleM M (bN N) j + PowerSeries.X ^ 1 * scaleM M (bN N) (j - 1) =
        PowerSeries.X ^ (2 * M) * (mulPlus (2 * N + 3) (aN N) j +
          PowerSeries.X ^ 1 * mulPlus (2 * N + 3) (aN N) (j - 1))
      rw [scaleM_bN M N j (by omega), scaleM_bN M N (j - 1) (by omega)]
      ring
    simp only [mulMinus]
    rw [hstep k (by omega), hstep (k + 1) (by omega)]
    have hcomm : mulMinus (2 * N + 1) (mulPlus 1 (mulPlus (2 * N + 3) (aN N))) =
        mulPlus (2 * N + 3) (cN (N + 1)) := by
      rw [cN_succ_eq_aN N, ← mulPlus_mulMinus_comm, ← mulPlus_mulMinus_comm,
          mulPlus_comm 1 (2 * N + 3)]
    have hcommk := congrFun hcomm k
    simp only [mulMinus] at hcommk
    calc PowerSeries.X ^ (2 * M) * mulPlus 1 (mulPlus (2 * N + 3) (aN N)) k +
          PowerSeries.X ^ (2 * N + 1) * (PowerSeries.X ^ (2 * M) * mulPlus 1 (mulPlus (2 * N + 3) (aN N)) (k + 1))
        = PowerSeries.X ^ (2 * M) *
            (mulPlus 1 (mulPlus (2 * N + 3) (aN N)) k +
             PowerSeries.X ^ (2 * N + 1) * mulPlus 1 (mulPlus (2 * N + 3) (aN N)) (k + 1)) := by ring
      _ = PowerSeries.X ^ (2 * M) * mulPlus (2 * N + 3) (cN (N + 1)) k := by rw [hcommk]
  have hmul : PowerSeries.X ^ (2 * M) *
        (cN (N + 1) k + PowerSeries.X ^ (2 * N + 3) * cN (N + 1) (k - 1)) =
      PowerSeries.X ^ (2 * M) *
        (PowerSeries.X ^ (2 * k - 1) * cN (N + 1) (k - 1) +
         PowerSeries.X ^ (2 * N + 2 + 2 * k) * cN (N + 1) k) := by
    have := hRHS.symm.trans hLHS
    simpa only [mulPlus] using this
  ext n
  have hc := congrArg (PowerSeries.coeff (n + 2 * M)) hmul
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hc
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hc
  exact hc

lemma cInf_succ (k : ℕ) :
    cInf (k + 1 : ℕ) = PowerSeries.X ^ (2 * k + 1) * cInf k := by
  ext n
  have ht := congrArg (PowerSeries.coeff n) (cN_telescope n (k + 1) (by omega))
  simp only [map_add, PowerSeries.coeff_X_pow_mul'] at ht
  have h1 : ¬ 2 * n + 3 ≤ n := by omega
  have h2 : ¬ 2 * n + 2 + 2 * (k + 1) ≤ n := by omega
  simp only [h1, h2, ↓reduceIte, add_zero] at ht
  have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk1, h2k] at ht
  rw [coeff_cInf_eq_cN (N := n + 1) (by omega), ht]
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact (coeff_cInf_eq_cN (N := n + 1) (by omega) k).symm
  · rfl

lemma cInf_nat (k : ℕ) : cInf k = PowerSeries.X ^ (k ^ 2) * cInf 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cInf_succ k, ih, ← mul_assoc, ← pow_add]
    congr 2
    ring

lemma cInf_int (k : ℤ) : cInf k = PowerSeries.X ^ (k.natAbs ^ 2) * cInf 0 := by
  cases k with
  | ofNat m => simpa using cInf_nat m
  | negSucc m =>
    have h1 : (Int.negSucc m).natAbs = m + 1 := rfl
    have h2 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [h1, h2, cInf_neg, cInf_nat]

/-! ### Evaluation of LaurentPS at (X^A, X^B) and substPow -/

noncomputable def substPow (A : ℕ) (g : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if A ∣ n then PowerSeries.coeff (n / A) g else 0

lemma coeff_substPow (A : ℕ) (g : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (substPow A g) = if A ∣ n then PowerSeries.coeff (n / A) g else 0 := by
  simp [substPow]

lemma substPow_one (A : ℕ) (hA : 0 < A) : substPow A 1 = 1 := by
  ext n
  rw [coeff_substPow]
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : PowerSeries.coeff n (1 : PowerSeries (ZMod 2)) = 0 := by
      rw [PowerSeries.coeff_one, if_neg hn]
    rw [h1]
    split_ifs with hd
    · have hne : n / A ≠ 0 := by
        rcases hd with ⟨q, rfl⟩
        have hq : q ≠ 0 := by intro h0; subst h0; simp at hn
        rw [Nat.mul_div_cancel_left q hA]
        exact hq
      rw [PowerSeries.coeff_one, if_neg hne]
    · rfl

lemma substPow_mul (A : ℕ) (hA : 0 < A) (g₁ g₂ : PowerSeries (ZMod 2)) :
    substPow A (g₁ * g₂) = substPow A g₁ * substPow A g₂ := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_mul (φ := substPow A g₁),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (substPow A g₁) * PowerSeries.coeff j (substPow A g₂)) n]
  by_cases hd : A ∣ n
  · rw [if_pos hd]
    rcases hd with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hA, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i g₁ * PowerSeries.coeff j g₂) q]
    have hfilter : ∑ k ∈ Finset.range (A * q + 1),
        PowerSeries.coeff k (substPow A g₁) * PowerSeries.coeff (A * q - k) (substPow A g₂) =
        ∑ k ∈ (Finset.range (A * q + 1)).filter (fun k => A ∣ k),
          PowerSeries.coeff (k / A) g₁ * PowerSeries.coeff ((A * q - k) / A) g₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_substPow, coeff_substPow]
      by_cases hk : A ∣ k
      · have hk2 : A ∣ A * q - k := Nat.dvd_sub (dvd_mul_right A q) hk
        simp [hk, hk2]
      · simp [hk]
    rw [hfilter]
    refine Finset.sum_bij (fun i _ => A * i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by nlinarith, dvd_mul_right A i⟩
    · intro i₁ _ i₂ _ h; exact Nat.eq_of_mul_eq_mul_left hA h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_range.mpr (by nlinarith), rfl⟩
    · intro i hi
      have hile : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.mul_div_cancel_left i hA]
      have hsub : A * q - A * i = A * (q - i) := (Nat.mul_sub_left_distrib A q i).symm
      rw [hsub, Nat.mul_div_cancel_left (q - i) hA]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_substPow, coeff_substPow]
    by_cases h1 : A ∣ k
    · have h2 : ¬ A ∣ n - k := by
        intro h2
        apply hd
        have : n = k + (n - k) := by omega
        rw [this]; exact dvd_add h1 h2
      simp [h1, h2]
    · simp [h1]

lemma substPow_injective {A : ℕ} (hA : 0 < A) {g₁ g₂ : PowerSeries (ZMod 2)}
    (h : substPow A g₁ = substPow A g₂) : g₁ = g₂ := by
  ext n
  have hc := congrArg (PowerSeries.coeff (A * n)) h
  rw [coeff_substPow, coeff_substPow, if_pos (dvd_mul_right A n), if_pos (dvd_mul_right A n),
      Nat.mul_div_cancel_left n hA] at hc
  exact hc

lemma substPow_prodInfPow (A : ℕ) (hA : 0 < A) (μ : ℕ → ℕ) :
    substPow A (prodInfPow μ) = prodInfPow (fun d => if A ∣ d then μ (d / A) else 0) := by
  -- First prove for X^d, then finite products, then infinite products
  have hX : ∀ d : ℕ, substPow A (1 + PowerSeries.X ^ d) = 1 + PowerSeries.X ^ (A * d) := by
    intro d
    ext n
    rw [coeff_substPow, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_one,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    by_cases hAd : A ∣ n
    · rw [if_pos hAd]
      rcases hAd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q hA]
      have h0 : (A * q = 0) ↔ (q = 0) := by
        constructor
        · intro h; rcases mul_eq_zero.mp h with h1 | h2; omega; exact h2
        · intro h; simp [h]
      have hd' : (A * q = A * d) ↔ (q = d) :=
        ⟨fun h => Nat.eq_of_mul_eq_mul_left hA h, fun h => by rw [h]⟩
      have hA0 : A ≠ 0 := by omega
      by_cases hq0 : q = 0 <;> by_cases hqd : q = d <;> simp [h0, hd', hq0, hqd, hA0, eq_comm]
    · rw [if_neg hAd]
      have hn0 : n ≠ 0 := fun h => hAd (h ▸ dvd_zero A)
      have hnd : n ≠ A * d := fun h => hAd (h ▸ dvd_mul_right A d)
      simp [hn0, hnd]
  have hfin : ∀ N : ℕ, substPow A (prodFinPow μ N) =
      ∏ d ∈ Finset.Icc 1 N, (1 + PowerSeries.X ^ (A * d)) ^ μ d := by
    intro N
    unfold prodFinPow
    induction N with
    | zero => simp [substPow_one A hA]
    | succ k ih =>
      have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have heq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq, Finset.prod_insert hmem, Finset.prod_insert hmem, substPow_mul A hA, ih]
      congr 1
      have hpow : ∀ e : ℕ, substPow A ((1 + PowerSeries.X ^ (k + 1)) ^ e) =
          (1 + PowerSeries.X ^ (A * (k + 1))) ^ e := by
        intro e
        induction e with
        | zero => simp [substPow_one A hA]
        | succ e ihe => rw [pow_succ _ e, pow_succ _ e, substPow_mul A hA, ihe, hX]
      exact hpow (μ (k + 1))
  ext n
  rw [coeff_substPow]
  have h1 : PowerSeries.coeff n (substPow A (prodFinPow μ n)) =
      if A ∣ n then PowerSeries.coeff (n / A) (prodInfPow μ) else 0 := by
    rw [coeff_substPow]
    split_ifs with hAd
    · exact (coeff_prodInfPow_eq_prodFinPow μ (Nat.div_le_self n A)).symm
    · rfl
  rw [← h1, hfin n, coeff_prodInfPow]
  rw [← coeff_prodFinPow_eq_of_le (fun d => if A ∣ d then μ (d / A) else 0) (by nlinarith : n ≤ A * n)]
  congr 1
  unfold prodFinPow
  have hfilt : ∏ d ∈ Finset.Icc 1 (A * n),
      ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ (if A ∣ d then μ (d / A) else 0) =
      ∏ d ∈ (Finset.Icc 1 (A * n)).filter (fun d => A ∣ d),
        ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ μ (d / A) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun d _ => by split_ifs <;> simp
  rw [hfilt]
  refine Finset.prod_bij (fun d _ => A * d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right A d⟩
  · intro d₁ _ d₂ _ h; exact Nat.eq_of_mul_eq_mul_left hA h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · intro d _
    rw [Nat.mul_div_cancel_left d hA]

noncomputable def evalAB (A B : ℕ) (a : LaurentPS) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
        PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (a k)
      else 0

lemma evalAB_term_eq_zero_of_gt {A B n : ℕ} (hBA : B < A) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0)
    {k : ℤ} (hk : (n : ℤ) < |k|) :
    (if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
      PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (a k)
    else 0) = 0 := by
  split_ifs with hcond
  · apply ha k
    have h1 : ((n : ℤ) - (B : ℤ) * k).toNat / A < k.natAbs := by
      have hdiv : ((n : ℤ) - (B : ℤ) * k).toNat < A * k.natAbs := by
        have : (n : ℤ) - (B : ℤ) * k < (A : ℤ) * (k.natAbs : ℤ) := by
          have hbk : -(B : ℤ) * k ≤ (B : ℤ) * (k.natAbs : ℤ) := by
            cases k with
            | ofNat m =>
              have : (0 : ℤ) ≤ (B : ℤ) * (m : ℤ) := by positivity
              simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; linarith
            | negSucc m =>
              simp only [Int.natAbs_negSucc]
              have : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := rfl
              rw [this]; push_cast; linarith
          have hkn : (n : ℤ) < (k.natAbs : ℤ) := by
            rw [Int.natCast_natAbs]; exact hk
          have hAB : (1 : ℤ) + (B : ℤ) ≤ (A : ℤ) := by omega
          nlinarith
        omega
      exact Nat.div_lt_of_lt_mul (mul_comm A k.natAbs ▸ hdiv)
    exact h1
  · rfl

lemma coeff_evalAB_eq_sum_Icc {A B n M : ℕ} (hBA : B < A) (hnM : n ≤ M) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0) :
    PowerSeries.coeff n (evalAB A B a) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (a k)
        else 0 := by
  simp only [evalAB, PowerSeries.coeff_mk]
  refine Finset.sum_subset (fun k hk => by
    simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
  intro k hkM hkn
  simp only [Finset.mem_Icc] at hkM hkn
  have hgt : (n : ℤ) < |k| := by
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg hk0]; omega
    · rw [abs_of_neg (by omega)]; omega
  exact evalAB_term_eq_zero_of_gt hBA ha hgt

lemma evalAB_delta0 (A B : ℕ) (hA : 0 < A) : evalAB A B delta0 = 1 := by
  ext n
  simp only [evalAB, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp only [mul_zero, sub_zero, Nat.cast_nonneg, and_true, Int.toNat_natCast, delta0, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn; simp
    · split_ifs with hd
      · rcases hd with ⟨q, hq⟩
        have hq_nn : 0 ≤ q := by nlinarith
        have hqn : n = A * q.toNat := by
          have : (n : ℤ) = (A : ℤ) * (q.toNat : ℤ) := by rw [Int.toNat_of_nonneg hq_nn]; exact hq
          exact_mod_cast this
        have hq0 : q.toNat ≠ 0 := by intro h0; rw [h0, mul_zero] at hqn; exact hn hqn
        rw [hqn, Nat.mul_div_cancel_left _ hA, PowerSeries.coeff_one, if_neg hq0]
      · rfl
  · intro k _ hk0
    simp [delta0, hk0]
  · intro h; exact absurd h0mem h

lemma nat_div_sub_eq_sub_mul_div {x A d : ℕ} (hA : 0 < A) (hle : A * d ≤ x) :
    x / A - d = (x - A * d) / A := by
  have hx : x = (x - A * d) + A * d := (Nat.sub_add_cancel hle).symm
  conv_lhs => rw [hx]
  rw [Nat.add_mul_div_left _ _ hA, Nat.add_sub_cancel]

lemma evalAB_mulPlus {A B d : ℕ} (hBA : B < A) (hd : 1 ≤ d) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0) :
    evalAB A B (mulPlus d a) = (1 + PowerSeries.X ^ (A * d + B)) * evalAB A B a := by
  have ha' := mulPlus_val_bound hd ha
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
  rw [coeff_evalAB_eq_sum_Icc hBA (by omega : n ≤ n + 1) ha']
  have hsplit : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
      (if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
        PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (mulPlus d a k)
      else 0) =
      (∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (a k)
        else 0) +
      (∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (PowerSeries.X ^ d * a (k - 1))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mulPlus]
  rw [hsplit, ← coeff_evalAB_eq_sum_Icc hBA (by omega : n ≤ n + 1) ha]
  congr 1
  by_cases hle : A * d + B ≤ n
  · rw [if_pos hle, coeff_evalAB_eq_sum_Icc hBA (by omega : n - (A * d + B) ≤ n + 2) ha]
    have hshift : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        (if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (PowerSeries.X ^ d * a (k - 1))
        else 0) =
        ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
          if (A : ℤ) ∣ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)) ∧
             0 ≤ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)) then
            PowerSeries.coeff ((((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)).toNat / A) (a (k - 1))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiff : ((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1) =
          ((n : ℤ) - (B : ℤ) * k) - (A : ℤ) * (d : ℤ) := by
        zify [hle]; ring
      rw [hdiff]
      have hdvd_iff : (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ↔
          (A : ℤ) ∣ (((n : ℤ) - (B : ℤ) * k) - (A : ℤ) * (d : ℤ)) := by
        constructor
        · intro h; exact dvd_sub h (dvd_mul_right _ _)
        · intro h
          have : (n : ℤ) - (B : ℤ) * k = ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) + (A : ℤ) * (d : ℤ) := by ring
          rw [this]; exact dvd_add h (dvd_mul_right _ _)
      by_cases h1 : (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k
      · rw [if_pos h1, PowerSeries.coeff_X_pow_mul']
        have hApos : 0 < A := by omega
        by_cases h2 : d ≤ ((n : ℤ) - (B : ℤ) * k).toNat / A
        · have hmul : A * d ≤ ((n : ℤ) - (B : ℤ) * k).toNat :=
            (Nat.le_div_iff_mul_le hApos).mp h2 |> fun h => by rwa [mul_comm] at h
          have hge : 0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ) := by omega
          rw [if_pos h2, if_pos ⟨hdvd_iff.mp h1.1, hge⟩]
          congr 1
          have hsub : ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)).toNat =
              ((n : ℤ) - (B : ℤ) * k).toNat - A * d := by omega
          rw [hsub, nat_div_sub_eq_sub_mul_div hApos hmul]
        · have hlt : ¬ 0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ) := by
            intro hge
            apply h2
            have hle' : d * A ≤ ((n : ℤ) - (B : ℤ) * k).toNat := by
              have : (d : ℤ) * (A : ℤ) ≤ (n : ℤ) - (B : ℤ) * k := by linarith
              omega
            exact (Nat.le_div_iff_mul_le hApos).mpr hle'
          rw [if_neg h2, if_neg (fun h => hlt h.2)]
      · rw [if_neg h1]
        have h2 : ¬ ((A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) ∧
            0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) := by
          rintro ⟨hdv, hge⟩
          have hAd_nn : (0 : ℤ) ≤ (A : ℤ) * (d : ℤ) := by positivity
          exact h1 ⟨hdvd_iff.mpr hdv, by linarith⟩
        rw [if_neg h2]
    rw [hshift]
    have hreidx : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        (if (A : ℤ) ∣ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)) ∧
           0 ≤ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)) then
          PowerSeries.coeff ((((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * (k - 1)).toNat / A) (a (k - 1))
        else 0) =
        ∑ j ∈ Finset.Icc (-(n + 2 : ℕ) : ℤ) (n : ℤ),
          if (A : ℤ) ∣ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * j) ∧
             0 ≤ (((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * j) then
            PowerSeries.coeff ((((n - (A * d + B) : ℕ) : ℤ) - (B : ℤ) * j).toNat / A) (a j)
          else 0 := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; exact ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by ring⟩
      · intro k _; rfl
    rw [hreidx]
    refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega) ?_
    intro j hjM hjn
    simp only [Finset.mem_Icc] at hjM hjn
    exact evalAB_term_eq_zero_of_gt hBA ha (by
      have : (n : ℤ) < j := by omega
      have : ((n - (A * d + B) : ℕ) : ℤ) < |j| := by rw [abs_of_nonneg (by omega)]; omega
      exact this)
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1
    · rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with h2
      · apply ha (k - 1)
        have hApos : 0 < A := by omega
        have hmul : A * d ≤ ((n : ℤ) - (B : ℤ) * k).toNat :=
          (Nat.le_div_iff_mul_le hApos).mp h2 |> fun h => by rwa [mul_comm] at h
        have hmul_z : (A : ℤ) * (d : ℤ) ≤ (n : ℤ) - (B : ℤ) * k := by
          have : ((A * d : ℕ) : ℤ) ≤ (((n : ℤ) - (B : ℤ) * k).toNat : ℤ) := by exact_mod_cast hmul
          rw [Int.toNat_of_nonneg h1.2] at this
          push_cast at this; exact this
        have hk_le0 : k ≤ 0 := by
          by_contra hk1
          have : (1 : ℤ) ≤ k := by omega
          have : (A : ℤ) * (d : ℤ) + (B : ℤ) ≤ (n : ℤ) := by nlinarith
          omega
        have hkabs : ((k - 1).natAbs : ℤ) = 1 - k := by omega
        have hlt_num : ((n : ℤ) - (B : ℤ) * k).toNat - A * d < A * (k - 1).natAbs := by
          have hlt_z : ((((n : ℤ) - (B : ℤ) * k).toNat - A * d : ℕ) : ℤ) <
              ((A * (k - 1).natAbs : ℕ) : ℤ) := by
            zify [hmul]
            rw [Int.toNat_of_nonneg h1.2, abs_of_neg (by omega : k - 1 < 0)]
            have h1' : (n : ℤ) < (A : ℤ) * (d : ℤ) + (B : ℤ) := by omega
            have h2' : (B : ℤ) * (1 - k) < (A : ℤ) * (1 - k) := by nlinarith
            linarith
          exact_mod_cast hlt_z
        have hdiv_lt : (((n : ℤ) - (B : ℤ) * k).toNat - A * d) / A < (k - 1).natAbs :=
          Nat.div_lt_of_lt_mul (mul_comm A (k - 1).natAbs ▸ hlt_num)
        rw [nat_div_sub_eq_sub_mul_div hApos hmul]
        exact hdiv_lt
      · rfl
    · rfl

lemma evalAB_mulMinus {A B d : ℕ} (hBA : B < A) (hd : 1 ≤ d) {a : LaurentPS}
    (ha : ∀ k : ℤ, ∀ j < k.natAbs, PowerSeries.coeff j (a k) = 0) :
    evalAB A B (mulMinus d a) = (1 + PowerSeries.X ^ (A * d - B)) * evalAB A B a := by
  have ha' := mulMinus_val_bound hd ha
  have hBAd : B ≤ A * d := by nlinarith
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
  rw [coeff_evalAB_eq_sum_Icc hBA (by omega : n ≤ n + 1) ha']
  have hsplit : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
      (if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
        PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (mulMinus d a k)
      else 0) =
      (∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (a k)
        else 0) +
      (∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (PowerSeries.X ^ d * a (k + 1))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mulMinus]
  rw [hsplit, ← coeff_evalAB_eq_sum_Icc hBA (by omega : n ≤ n + 1) ha]
  congr 1
  by_cases hle : A * d - B ≤ n
  · rw [if_pos hle, coeff_evalAB_eq_sum_Icc hBA (by omega : n - (A * d - B) ≤ n + 2) ha]
    have hshift : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        (if (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k then
          PowerSeries.coeff (((n : ℤ) - (B : ℤ) * k).toNat / A) (PowerSeries.X ^ d * a (k + 1))
        else 0) =
        ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
          if (A : ℤ) ∣ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)) ∧
             0 ≤ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)) then
            PowerSeries.coeff ((((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)).toNat / A) (a (k + 1))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiff : ((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1) =
          ((n : ℤ) - (B : ℤ) * k) - (A : ℤ) * (d : ℤ) := by
        zify [hle, hBAd]; ring
      rw [hdiff]
      have hdvd_iff : (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ↔
          (A : ℤ) ∣ (((n : ℤ) - (B : ℤ) * k) - (A : ℤ) * (d : ℤ)) := by
        constructor
        · intro h; exact dvd_sub h (dvd_mul_right _ _)
        · intro h
          have : (n : ℤ) - (B : ℤ) * k = ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) + (A : ℤ) * (d : ℤ) := by ring
          rw [this]; exact dvd_add h (dvd_mul_right _ _)
      by_cases h1 : (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k
      · rw [if_pos h1, PowerSeries.coeff_X_pow_mul']
        have hApos : 0 < A := by omega
        by_cases h2 : d ≤ ((n : ℤ) - (B : ℤ) * k).toNat / A
        · have hmul : A * d ≤ ((n : ℤ) - (B : ℤ) * k).toNat :=
            (Nat.le_div_iff_mul_le hApos).mp h2 |> fun h => by rwa [mul_comm] at h
          have hge : 0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ) := by omega
          rw [if_pos h2, if_pos ⟨hdvd_iff.mp h1.1, hge⟩]
          congr 1
          have hsub : ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)).toNat =
              ((n : ℤ) - (B : ℤ) * k).toNat - A * d := by omega
          rw [hsub, nat_div_sub_eq_sub_mul_div hApos hmul]
        · have hlt : ¬ 0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ) := by
            intro hge
            apply h2
            have hle' : d * A ≤ ((n : ℤ) - (B : ℤ) * k).toNat := by
              have : (d : ℤ) * (A : ℤ) ≤ (n : ℤ) - (B : ℤ) * k := by linarith
              omega
            exact (Nat.le_div_iff_mul_le hApos).mpr hle'
          rw [if_neg h2, if_neg (fun h => hlt h.2)]
      · rw [if_neg h1]
        have h2 : ¬ ((A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) ∧
            0 ≤ (n : ℤ) - (B : ℤ) * k - (A : ℤ) * (d : ℤ)) := by
          rintro ⟨hdv, hge⟩
          have hAd_nn : (0 : ℤ) ≤ (A : ℤ) * (d : ℤ) := by positivity
          exact h1 ⟨hdvd_iff.mpr hdv, by linarith⟩
        rw [if_neg h2]
    rw [hshift]
    have hreidx : ∑ k ∈ Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
        (if (A : ℤ) ∣ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)) ∧
           0 ≤ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)) then
          PowerSeries.coeff ((((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * (k + 1)).toNat / A) (a (k + 1))
        else 0) =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n + 2 : ℕ),
          if (A : ℤ) ∣ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * j) ∧
             0 ≤ (((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * j) then
            PowerSeries.coeff ((((n - (A * d - B) : ℕ) : ℤ) - (B : ℤ) * j).toNat / A) (a j)
          else 0 := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; exact ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by ring⟩
      · intro k _; rfl
    rw [hreidx]
    refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega) ?_
    intro j hjM hjn
    simp only [Finset.mem_Icc] at hjM hjn
    exact evalAB_term_eq_zero_of_gt hBA ha (by
      have : j < -(n : ℤ) := by omega
      have : ((n - (A * d - B) : ℕ) : ℤ) < |j| := by rw [abs_of_neg (by omega)]; omega
      exact this)
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1
    · rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with h2
      · apply ha (k + 1)
        have hApos : 0 < A := by omega
        have hmul : A * d ≤ ((n : ℤ) - (B : ℤ) * k).toNat :=
          (Nat.le_div_iff_mul_le hApos).mp h2 |> fun h => by rwa [mul_comm] at h
        have hmul_z : (A : ℤ) * (d : ℤ) ≤ (n : ℤ) - (B : ℤ) * k := by
          have : ((A * d : ℕ) : ℤ) ≤ (((n : ℤ) - (B : ℤ) * k).toNat : ℤ) := by exact_mod_cast hmul
          rw [Int.toNat_of_nonneg h1.2] at this
          push_cast at this; exact this
        have hk_lt0 : k < 0 := by
          by_contra hk0
          have : (0 : ℤ) ≤ k := by omega
          have : (A : ℤ) * (d : ℤ) ≤ (n : ℤ) := by nlinarith
          omega
        have hk_le_neg2 : k ≤ -2 := by
          by_contra hge
          have hk1 : k = -1 := by omega
          subst hk1
          have : (n : ℤ) + (B : ℤ) < (A : ℤ) * (d : ℤ) := by omega
          linarith
        have hkabs : ((k + 1).natAbs : ℤ) = -(k + 1) := by omega
        have hlt_num : ((n : ℤ) - (B : ℤ) * k).toNat - A * d < A * (k + 1).natAbs := by
          have hlt_z : ((((n : ℤ) - (B : ℤ) * k).toNat - A * d : ℕ) : ℤ) <
              ((A * (k + 1).natAbs : ℕ) : ℤ) := by
            zify [hmul]
            rw [Int.toNat_of_nonneg h1.2, abs_of_neg (by omega : k + 1 < 0)]
            have h1' : (n : ℤ) + (B : ℤ) < (A : ℤ) * (d : ℤ) := by omega
            have h2' : (B : ℤ) * (-(k + 1)) < (A : ℤ) * (-(k + 1)) := by nlinarith
            linarith
          exact_mod_cast hlt_z
        have hdiv_lt : (((n : ℤ) - (B : ℤ) * k).toNat - A * d) / A < (k + 1).natAbs :=
          Nat.div_lt_of_lt_mul (mul_comm A (k + 1).natAbs ▸ hlt_num)
        rw [nat_div_sub_eq_sub_mul_div hApos hmul]
        exact hdiv_lt
      · rfl
    · rfl

lemma evalAB_cN {A B : ℕ} (hBA : B < A) (N : ℕ) :
    evalAB A B (cN N) =
      ∏ m ∈ Finset.range N,
        (1 + PowerSeries.X ^ ((2 * m + 1) * A + B)) *
        (1 + PowerSeries.X ^ ((2 * m + 1) * A - B)) := by
  induction N with
  | zero =>
    simp [cN, evalAB_delta0 A B (by omega)]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [cN]
    rw [evalAB_mulPlus hBA (by omega) (mulMinus_val_bound (by omega) (cN_val_bound N)),
        evalAB_mulMinus hBA (by omega) (cN_val_bound N)]
    have h1 : A * (2 * N + 1) = (2 * N + 1) * A := mul_comm _ _
    rw [h1]; ring

lemma sq_eq_substPow_two (g : PowerSeries (ZMod 2)) : g ^ 2 = substPow 2 g := by
  ext n
  rw [sq, PowerSeries.coeff_mul, coeff_substPow,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i g * PowerSeries.coeff j g) n]
  let S := Finset.range (n + 1)
  let pairSum (k : ℕ) : ZMod 2 := PowerSeries.coeff k g * PowerSeries.coeff (n - k) g
  have hsym : ∀ k ∈ S, pairSum (n - k) = pairSum k := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [pairSum]
    rw [Nat.sub_sub_self hkle, mul_comm]
  have hsplit : ∑ k ∈ S, pairSum k =
      (∑ k ∈ S.filter (fun k => 2 * k < n), pairSum k) +
      (∑ k ∈ S.filter (fun k => 2 * k > n), pairSum k) +
      (∑ k ∈ S.filter (fun k => 2 * k = n), pairSum k) := by
    have h1 : S = S.filter (fun k => 2 * k < n) ∪ S.filter (fun k => 2 * k > n) ∪
        S.filter (fun k => 2 * k = n) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hk; have := lt_trichotomy (2 * k) n; tauto
      · rintro ((h | h) | h) <;> exact h.1
    have hd1 : Disjoint (S.filter (fun k => 2 * k < n)) (S.filter (fun k => 2 * k > n)) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hd2 : Disjoint (S.filter (fun k => 2 * k < n) ∪ S.filter (fun k => 2 * k > n))
        (S.filter (fun k => 2 * k = n)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_filter] at hk1 hk2; omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hcancel : (∑ k ∈ S.filter (fun k => 2 * k < n), pairSum k) =
      ∑ k ∈ S.filter (fun k => 2 * k > n), pairSum k := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [S, Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨n - j, by simp only [S, Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro k hk
      exact (hsym k (Finset.mem_filter.mp hk).1).symm
  change ∑ k ∈ S, pairSum k = if 2 ∣ n then PowerSeries.coeff (n / 2) g else 0
  rw [hsplit, ← hcancel, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    rcases h2 with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m (by omega)]
    have hfilt : S.filter (fun k => 2 * k = 2 * m) = {m} := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton]
    dsimp [pairSum]
    have hsub : 2 * m - m = m := by omega
    rw [hsub, ← sq, zmod2_sq]
  · rw [if_neg h2]
    have hfilt : S.filter (fun k => 2 * k = n) = ∅ := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, heq⟩; exact h2 ⟨k, heq.symm⟩
    rw [hfilt, Finset.sum_empty]

lemma sq_injective_powerSeries_zmod2 {g₁ g₂ : PowerSeries (ZMod 2)} (h : g₁ ^ 2 = g₂ ^ 2) :
    g₁ = g₂ := by
  rw [sq_eq_substPow_two, sq_eq_substPow_two] at h
  exact substPow_injective (by omega) h

noncomputable def thetaAB (A B : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (A : ℤ) * k ^ 2 + (B : ℤ) * k = (n : ℤ) then 1 else 0

lemma evalAB_cInf_eq_mul_thetaAB {A B : ℕ} (hBA : B < A) :
    evalAB A B cInf = substPow A (cInf 0) * thetaAB A B := by
  ext n
  simp only [evalAB, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (substPow A (cInf 0)) * PowerSeries.coeff j (thetaAB A B)) n]
  have hswap : ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (substPow A (cInf 0)) * PowerSeries.coeff (n - m) (thetaAB A B) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m (substPow A (cInf 0)) *
            (if (A : ℤ) * k ^ 2 + (B : ℤ) * k = ((n - m : ℕ) : ℤ) then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [thetaAB, PowerSeries.coeff_mk, Finset.mul_sum]
    refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
    intro k hkI hknot
    simp only [Finset.mem_Icc] at hkI hknot
    have hgt : ((n - m : ℕ) : ℤ) < |k| := by
      by_cases hk0 : 0 ≤ k
      · rw [abs_of_nonneg hk0]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hne : (A : ℤ) * k ^ 2 + (B : ℤ) * k ≠ ((n - m : ℕ) : ℤ) := by
      have hge : |k| ≤ (A : ℤ) * k ^ 2 + (B : ℤ) * k := by
        have habs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
        have h1 : (1 : ℤ) ≤ |k| := by omega
        have hsq : |k| ≤ |k| ^ 2 := by nlinarith
        have h2 : -(B : ℤ) * |k| ≤ (B : ℤ) * k := by
          cases lt_or_ge k 0 with
          | inl hlt => rw [abs_of_neg hlt]; ring_nf; exact le_rfl
          | inr hge' => rw [abs_of_nonneg hge']; nlinarith
        have h3 : (B : ℤ) + 1 ≤ (A : ℤ) := by omega
        rw [habs]
        nlinarith
      omega
    simp [hne]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cInf_int k]
  have hquad_nn : 0 ≤ (A : ℤ) * k ^ 2 + (B : ℤ) * k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h1 : (1 : ℤ) ≤ |k| := by
        rw [Int.abs_eq_natAbs]
        have hpos : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
        exact_mod_cast hpos
      have hsq : |k| ≤ |k| ^ 2 := by nlinarith
      have habs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
      have h2 : -(B : ℤ) * |k| ≤ (B : ℤ) * k := by
        cases lt_or_ge k 0 with
        | inl hlt => rw [abs_of_neg hlt]; ring_nf; exact le_rfl
        | inr hge' => rw [abs_of_nonneg hge']; nlinarith
      have h3 : (B : ℤ) + 1 ≤ (A : ℤ) := by omega
      rw [habs]; nlinarith
  set q := ((A : ℤ) * k ^ 2 + (B : ℤ) * k).toNat
  have hqz : (q : ℤ) = (A : ℤ) * k ^ 2 + (B : ℤ) * k := Int.toNat_of_nonneg hquad_nn
  have hinner : ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (substPow A (cInf 0)) *
        (if (A : ℤ) * k ^ 2 + (B : ℤ) * k = ((n - m : ℕ) : ℤ) then 1 else 0) =
      if q ≤ n then PowerSeries.coeff (n - q) (substPow A (cInf 0)) else 0 := by
    by_cases hqn : q ≤ n
    · rw [if_pos hqn, Finset.sum_eq_single (n - q)]
      · have h1 : n - (n - q) = q := Nat.sub_sub_self hqn
        rw [h1, hqz]; simp
      · intro m hm hne
        have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hne' : (A : ℤ) * k ^ 2 + (B : ℤ) * k ≠ ((n - m : ℕ) : ℤ) := by
          rw [← hqz]; omega
        simp [hne']
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    · rw [if_neg hqn]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hne' : (A : ℤ) * k ^ 2 + (B : ℤ) * k ≠ ((n - m : ℕ) : ℤ) := by
        rw [← hqz]; omega
      simp [hne']
  rw [hinner]
  have hApos : 0 < A := by omega
  have hksq : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  by_cases h1 : (A : ℤ) ∣ ((n : ℤ) - (B : ℤ) * k) ∧ 0 ≤ (n : ℤ) - (B : ℤ) * k
  · rw [if_pos h1, PowerSeries.coeff_X_pow_mul']
    by_cases h2 : k.natAbs ^ 2 ≤ ((n : ℤ) - (B : ℤ) * k).toNat / A
    · have hmul : A * k.natAbs ^ 2 ≤ ((n : ℤ) - (B : ℤ) * k).toNat :=
        (Nat.le_div_iff_mul_le hApos).mp h2 |> fun h => by rwa [mul_comm] at h
      have hmul_z : (A : ℤ) * k ^ 2 ≤ (n : ℤ) - (B : ℤ) * k := by
        have h' : ((A * k.natAbs ^ 2 : ℕ) : ℤ) ≤ (((n : ℤ) - (B : ℤ) * k).toNat : ℤ) := by
          exact_mod_cast hmul
        rw [Int.toNat_of_nonneg h1.2, Nat.cast_mul, hksq] at h'
        exact h'
      have hqn : q ≤ n := by omega
      have hAd : A ∣ n - q := by
        have hdiff : ((n - q : ℕ) : ℤ) = ((n : ℤ) - (B : ℤ) * k) - (A : ℤ) * k ^ 2 := by
          zify [hqn]; rw [hqz]; ring
        have hdz : (A : ℤ) ∣ ((n - q : ℕ) : ℤ) := by
          rw [hdiff]; exact dvd_sub h1.1 (dvd_mul_right _ _)
        exact Int.ofNat_dvd.mp hdz
      rw [if_pos h2, if_pos hqn, coeff_substPow, if_pos hAd]
      congr 1
      have hsub : n - q = ((n : ℤ) - (B : ℤ) * k).toNat - A * k.natAbs ^ 2 := by
        have hsub_z : ((n - q : ℕ) : ℤ) = ((((n : ℤ) - (B : ℤ) * k).toNat - A * k.natAbs ^ 2 : ℕ) : ℤ) := by
          zify [hqn, hmul]
          rw [hqz, Int.toNat_of_nonneg h1.2, sq_abs]; ring
        exact_mod_cast hsub_z
      rw [hsub, nat_div_sub_eq_sub_mul_div hApos hmul]
    · rw [if_neg h2]
      by_cases hqn : q ≤ n
      · exfalso; apply h2
        have hmul_z : ((A * k.natAbs ^ 2 : ℕ) : ℤ) ≤ (((n : ℤ) - (B : ℤ) * k).toNat : ℤ) := by
          rw [Nat.cast_mul, hksq, Int.toNat_of_nonneg h1.2]
          linarith [hqz]
        have hmul : k.natAbs ^ 2 * A ≤ ((n : ℤ) - (B : ℤ) * k).toNat := by
          have : A * k.natAbs ^ 2 ≤ ((n : ℤ) - (B : ℤ) * k).toNat := by exact_mod_cast hmul_z
          rwa [mul_comm]
        exact (Nat.le_div_iff_mul_le hApos).mpr hmul
      · rw [if_neg hqn]
  · rw [if_neg h1]
    by_cases hqn : q ≤ n
    · rw [if_pos hqn, coeff_substPow]
      have hnotAd : ¬ A ∣ n - q := by
        intro hAd
        apply h1
        have hdiff : (n : ℤ) - (B : ℤ) * k = ((n - q : ℕ) : ℤ) + (A : ℤ) * k ^ 2 := by
          zify [hqn]; rw [hqz]; ring
        refine ⟨?_, ?_⟩
        · rw [hdiff]; exact dvd_add (Int.ofNat_dvd.mpr hAd) (dvd_mul_right _ _)
        · rw [hdiff]; positivity
      rw [if_neg hnotAd]
    · rw [if_neg hqn]

lemma evalAB_cInf_eq_prodInfPow {A B : ℕ} (hBA : B < A) :
    evalAB A B cInf =
      prodInfPow (fun d => (if d % (2 * A) = A + B then 1 else 0) +
                           (if d % (2 * A) = A - B then 1 else 0)) := by
  ext n
  have h1 : PowerSeries.coeff n (evalAB A B cInf) = PowerSeries.coeff n (evalAB A B (cN (n + 1))) := by
    simp only [evalAB, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs with hcond
    · have hdiv_le : ((n : ℤ) - (B : ℤ) * k).toNat / A ≤ n + 1 := by
        simp only [Finset.mem_Icc] at hk
        have hApos : 0 < A := by omega
        have h1' : ((n : ℤ) - (B : ℤ) * k).toNat < A * (n + 2) := by
          have hle1 : (n : ℤ) - (B : ℤ) * k ≤ (n : ℤ) + (B : ℤ) * (n : ℤ) := by nlinarith
          have hlt1 : (n : ℤ) + (B : ℤ) * (n : ℤ) < (A : ℤ) * ((n : ℤ) + 2) := by
            have hAB : (B : ℤ) + 1 ≤ (A : ℤ) := by omega
            nlinarith
          have hlt2 : (((n : ℤ) - (B : ℤ) * k).toNat : ℤ) < ((A * (n + 2) : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg hcond.2]; push_cast; linarith
          exact_mod_cast hlt2
        have hlt_div : ((n : ℤ) - (B : ℤ) * k).toNat / A < n + 2 :=
          Nat.div_lt_of_lt_mul (mul_comm A (n + 2) ▸ h1')
        omega
      exact coeff_cInf_eq_cN hdiv_le k
    · rfl
  rw [h1, evalAB_cN hBA (n + 1),
      coeff_prodInfPow_eq_prodFinPow _ (N := (2 * (n + 1)) * A) (by nlinarith)]
  congr 1
  unfold prodFinPow
  set μ : ℕ → ℕ := fun d => (if d % (2 * A) = A + B then 1 else 0) +
                            (if d % (2 * A) = A - B then 1 else 0)
  have hsplit : ∏ d ∈ Finset.Icc 1 (2 * (n + 1) * A),
      ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ μ d =
      (∏ d ∈ (Finset.Icc 1 (2 * (n + 1) * A)).filter (fun d => d % (2 * A) = A + B),
        (1 + PowerSeries.X ^ d)) *
      (∏ d ∈ (Finset.Icc 1 (2 * (n + 1) * A)).filter (fun d => d % (2 * A) = A - B),
        (1 + PowerSeries.X ^ d)) := by
    have h1' : ∀ d, ((1 : PowerSeries (ZMod 2)) + PowerSeries.X ^ d) ^ μ d =
        (if d % (2 * A) = A + B then 1 + PowerSeries.X ^ d else 1) *
        (if d % (2 * A) = A - B then 1 + PowerSeries.X ^ d else 1) := by
      intro d; dsimp only [μ]; rw [pow_add]; congr 1 <;> (split_ifs <;> simp)
    trans ∏ d ∈ Finset.Icc 1 (2 * (n + 1) * A),
        ((if d % (2 * A) = A + B then 1 + PowerSeries.X ^ d else 1) *
         (if d % (2 * A) = A - B then 1 + PowerSeries.X ^ d else 1))
    · exact Finset.prod_congr rfl fun d _ => h1' d
    · rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_bij (fun m _ => (2 * m + 1) * A + B) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have : (2 * m + 1) * A + B = 2 * A * m + (A + B) := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro m₁ _ m₂ _ h; nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨d / (2 * A), Finset.mem_range.mpr ?_, ?_⟩
      · have hdiv := Nat.div_add_mod d (2 * A)
        nlinarith
      · have hdiv := Nat.div_add_mod d (2 * A)
        rw [hd.2] at hdiv; linarith
    · intro m _; rfl
  · refine Finset.prod_bij (fun m _ => (2 * m + 1) * A - B) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have heq : (2 * m + 1) * A - B = 2 * A * m + (A - B) := by
        have hB : B ≤ (2 * m + 1) * A := by nlinarith
        zify [hB, hBA.le]; ring
      have hAB_le : A - B ≤ A := Nat.sub_le A B
      refine ⟨⟨by rw [heq]; omega, by rw [heq]; nlinarith⟩, ?_⟩
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro m₁ _ m₂ _ h
      have h1 : (2 * m₁ + 1) * A - B = 2 * A * m₁ + (A - B) := by
        zify [show B ≤ (2 * m₁ + 1) * A by nlinarith, hBA.le]; ring
      have h2 : (2 * m₂ + 1) * A - B = 2 * A * m₂ + (A - B) := by
        zify [show B ≤ (2 * m₂ + 1) * A by nlinarith, hBA.le]; ring
      rw [h1, h2] at h; nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      have hdiv := Nat.div_add_mod d (2 * A)
      rw [hd.2] at hdiv
      refine ⟨d / (2 * A), Finset.mem_range.mpr ?_, ?_⟩
      · have hAB : 1 ≤ A - B := by omega
        nlinarith
      · have hB : B ≤ (2 * (d / (2 * A)) + 1) * A := by
          have : 1 ≤ 2 * (d / (2 * A)) + 1 := by omega
          calc B ≤ A := hBA.le
            _ ≤ (2 * (d / (2 * A)) + 1) * A := Nat.le_mul_of_pos_left A (by omega)
        zify [hB, hBA.le] at hdiv ⊢; linarith
    · intro m _; rfl

lemma cInf_zero_mul_E2 :
    prodInfPow (fun d => if 2 ∣ d then 1 else 0) * cInf 0 = 1 := by
  have htheta : thetaAB 3 1 = prodInfPow (fun d => if 2 ∣ d then 1 else 0) := by
    rw [← prodInfPow_sq (fun _ => 1), prodInfPow_one_eq_fSeries_24, sq_eq_substPow_two]
    ext n
    rw [coeff_substPow, coeff_fSeries]
    simp only [thetaAB, PowerSeries.coeff_mk]
    have hiff : (∃ k : ℤ, 3 * k ^ 2 + k = (n : ℤ)) ↔ 2 ∣ n ∧ IsSquare (24 * (n / 2) + 1) := by
      constructor
      · rintro ⟨k, hk⟩
        have h2n : 2 ∣ n := by
          have : (2 : ℤ) ∣ 3 * k ^ 2 + k := by
            have : 3 * k ^ 2 + k = k * (k + 1) + 2 * k ^ 2 := by ring
            rw [this]
            exact dvd_add (Int.even_mul_succ_self k).two_dvd (dvd_mul_right 2 _)
          rw [hk] at this
          exact Int.ofNat_dvd.mp this
        refine ⟨h2n, ⟨(6 * k + 1).natAbs, ?_⟩⟩
        have hsq : ((6 * k + 1).natAbs : ℤ) ^ 2 = (6 * k + 1) ^ 2 := by
          rw [Int.natCast_natAbs, sq_abs]
        have hndiv : 2 * (n / 2) = n := Nat.mul_div_cancel' h2n
        have hZ : (24 * (n / 2) + 1 : ℤ) = ((6 * k + 1).natAbs : ℤ) * ((6 * k + 1).natAbs : ℤ) := by
          rw [← sq, hsq]
          have h1 : (2 * (n / 2) : ℤ) = (n : ℤ) := by exact_mod_cast hndiv
          nlinarith
        exact_mod_cast hZ
      · rintro ⟨h2n, ⟨m, hm⟩⟩
        have hndiv : 2 * (n / 2) = n := Nat.mul_div_cancel' h2n
        have hm2 : 12 * n + 1 = m * m := by nlinarith
        have hmod6 : m % 6 = 1 ∨ m % 6 = 5 := by
          have h1 : ((m % 6) * (m % 6)) % 6 = 1 := by
            rw [← Nat.mul_mod, ← hm2]; omega
          have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
          interval_cases (m % 6) <;> omega
        rcases hmod6 with h1 | h5
        · refine ⟨(m / 6 : ℕ), ?_⟩
          have hm_eq : (m : ℤ) = 6 * (m / 6 : ℕ) + 1 := by omega
          have hm2z : (12 * n + 1 : ℤ) = (m : ℤ) * (m : ℤ) := by exact_mod_cast hm2
          nlinarith
        · refine ⟨-((m / 6 + 1 : ℕ) : ℤ), ?_⟩
          have hm_eq : (m : ℤ) = 6 * ((m / 6 + 1 : ℕ) : ℤ) - 1 := by omega
          have hm2z : (12 * n + 1 : ℤ) = (m : ℤ) * (m : ℤ) := by exact_mod_cast hm2
          nlinarith
    have hunique : ∀ k₁ k₂ : ℤ, 3 * k₁ ^ 2 + k₁ = (n : ℤ) → 3 * k₂ ^ 2 + k₂ = (n : ℤ) → k₁ = k₂ := by
      intro k₁ k₂ h1 h2
      have h3 : (6 * k₁ + 1) ^ 2 = (6 * k₂ + 1) ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with heq | hneg <;> omega
    have hsimp_sum : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (if ((3 : ℕ) : ℤ) * k ^ 2 + ((1 : ℕ) : ℤ) * k = (n : ℤ) then (1 : ZMod 2) else 0) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if 3 * k ^ 2 + k = (n : ℤ) then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hsimp_sum]
    by_cases hex : ∃ k : ℤ, 3 * k ^ 2 + k = (n : ℤ)
    · obtain ⟨k₀, hk₀⟩ := hex
      have hcond := hiff.mp ⟨k₀, hk₀⟩
      rw [if_pos hcond.1, if_pos hcond.2]
      have hk₀_in : k₀ ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]
        constructor <;> nlinarith
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; simp [show 3 * k ^ 2 + k ≠ (n : ℤ) from fun h => hne (hunique k k₀ h hk₀)]
      · intro hnot; exact absurd hk₀_in hnot
    · have hnot : ¬ (2 ∣ n ∧ IsSquare (24 * (n / 2) + 1)) := mt hiff.mpr hex
      have hzero : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if 3 * k ^ 2 + k = (n : ℤ) then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : 3 * k ^ 2 + k ≠ (n : ℤ) := fun h => hex ⟨k, h⟩
        rw [if_neg hne]
      rw [hzero]
      by_cases h2 : 2 ∣ n
      · rw [if_pos h2, if_neg (fun h => hnot ⟨h2, h⟩)]
      · rw [if_neg h2]
  have hE6 : substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0)) * evalAB 3 1 cInf =
      prodInfPow (fun d => if 2 ∣ d then 1 else 0) := by
    rw [substPow_prodInfPow 3 (by omega), evalAB_cInf_eq_prodInfPow (by omega : 1 < 3),
        prodInfPow_mul]
    refine prodInfPow_congr fun d _ => ?_
    have h6 : (3 ∣ d ∧ 2 ∣ d / 3) ↔ d % 6 = 0 := by
      constructor
      · rintro ⟨⟨q, rfl⟩, ⟨r, hr⟩⟩
        rw [Nat.mul_div_cancel_left q (by omega)] at hr
        omega
      · intro h0
        refine ⟨⟨2 * (d / 6), by omega⟩, ⟨d / 6, by omega⟩⟩
    by_cases h3 : 3 ∣ d
    · by_cases h2 : 2 ∣ d / 3
      · have hd0 : d % 6 = 0 := h6.mp ⟨h3, h2⟩
        have h2d : 2 ∣ d := by omega
        simp [h3, h2, hd0, h2d]
      · have hd0 : d % 6 ≠ 0 := fun h => h2 (h6.mpr h).2
        have h2d : ¬ 2 ∣ d := by
          intro h2d; apply h2
          rcases h3 with ⟨q, rfl⟩; rw [Nat.mul_div_cancel_left q (by omega)]; omega
        have hd4 : d % 6 ≠ 4 := by omega
        have hd2 : d % 6 ≠ 2 := by omega
        simp [h3, h2, h2d, hd4, hd2]
    · have hdmod : d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
      rcases hdmod with h1 | h2 | h4 | h5
      · have h2d : ¬ 2 ∣ d := by omega
        simp [h3, h1, h2d]
      · have h2d : 2 ∣ d := by omega
        simp [h3, h2, h2d]
      · have h2d : 2 ∣ d := by omega
        simp [h3, h4, h2d]
      · have h2d : ¬ 2 ∣ d := by omega
        simp [h3, h5, h2d]
  have hmul : (substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0) * cInf 0)) *
      prodInfPow (fun d => if 2 ∣ d then 1 else 0) =
      1 * prodInfPow (fun d => if 2 ∣ d then 1 else 0) := by
    calc substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0) * cInf 0) *
          prodInfPow (fun d => if 2 ∣ d then 1 else 0)
        = substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0)) *
          (substPow 3 (cInf 0) * thetaAB 3 1) := by
            rw [substPow_mul 3 (by omega), mul_assoc, htheta]
      _ = substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0)) * evalAB 3 1 cInf := by
            rw [← evalAB_cInf_eq_mul_thetaAB (by omega : 1 < 3)]
      _ = 1 * prodInfPow (fun d => if 2 ∣ d then 1 else 0) := by rw [hE6, one_mul]
  have hsub1 : substPow 3 (prodInfPow (fun d => if 2 ∣ d then 1 else 0) * cInf 0) = substPow 3 1 := by
    rw [substPow_one 3 (by omega)]
    exact (isUnit_prodInfPow _).mul_right_cancel hmul
  exact substPow_injective (by omega) hsub1

def jacobiMu (u v : ℕ) (d : ℕ) : ℕ :=
  (if d % (u + v) = 0 then 1 else 0) +
  (if d % (u + v) = u % (u + v) then 1 else 0) +
  (if d % (u + v) = v % (u + v) then 1 else 0)

noncomputable def jacobiTheta (u v : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k = 2 * (n : ℤ) then 1 else 0

lemma jacobi_triple_product_even {A B : ℕ} (hBA : B < A) :
    prodInfPow (jacobiMu (A - B) (A + B)) = thetaAB A B := by
  have hE2A : prodInfPow (fun d => if 2 * A ∣ d then 1 else 0) =
      substPow A (prodInfPow (fun d => if 2 ∣ d then 1 else 0)) := by
    rw [substPow_prodInfPow A (by omega)]
    refine prodInfPow_congr fun d _ => ?_
    by_cases hA : A ∣ d
    · rcases hA with ⟨q, rfl⟩
      rw [if_pos (dvd_mul_right A q), Nat.mul_div_cancel_left q (by omega)]
      by_cases h2q : 2 ∣ q
      · rcases h2q with ⟨r, rfl⟩
        have : 2 * A ∣ A * (2 * r) := ⟨r, by ring⟩
        simp [this]
      · have : ¬ 2 * A ∣ A * q := by
          rintro ⟨r, hr⟩; apply h2q; refine ⟨r, ?_⟩
          have hApos : 0 < A := by omega
          nlinarith
        simp [h2q, this]
    · have : ¬ 2 * A ∣ d := fun h => hA (dvd_trans (dvd_mul_left A 2) h)
      simp [hA, this]
  have hprod : prodInfPow (jacobiMu (A - B) (A + B)) =
      prodInfPow (fun d => if 2 * A ∣ d then 1 else 0) * evalAB A B cInf := by
    rw [evalAB_cInf_eq_prodInfPow hBA, prodInfPow_mul]
    refine prodInfPow_congr fun d _ => ?_
    have hsum : A - B + (A + B) = 2 * A := by omega
    simp only [jacobiMu, hsum]
    rw [Nat.mod_eq_of_lt (by omega : A - B < 2 * A), Nat.mod_eq_of_lt (by omega : A + B < 2 * A)]
    have hdiv : 2 * A ∣ d ↔ d % (2 * A) = 0 := Nat.dvd_iff_mod_eq_zero
    by_cases h0 : d % (2 * A) = 0 <;> simp [hdiv, h0] <;> ring
  rw [hprod, hE2A, evalAB_cInf_eq_mul_thetaAB hBA, ← mul_assoc, ← substPow_mul A (by omega),
      cInf_zero_mul_E2, substPow_one A (by omega), one_mul]

lemma jacobi_triple_product_mod2 {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    prodInfPow (jacobiMu u v) = jacobiTheta u v := by
  apply sq_injective_powerSeries_zmod2
  have hLHS : (prodInfPow (jacobiMu u v)) ^ 2 = prodInfPow (jacobiMu (2 * u) (2 * v)) := by
    rw [prodInfPow_sq]
    refine prodInfPow_congr fun d _ => ?_
    have hs : 2 * u + 2 * v = 2 * (u + v) := by ring
    simp only [jacobiMu, hs]
    rw [Nat.mod_eq_of_lt (by omega : u < u + v), Nat.mod_eq_of_lt (by omega : v < u + v),
        Nat.mod_eq_of_lt (by omega : 2 * u < 2 * (u + v)),
        Nat.mod_eq_of_lt (by omega : 2 * v < 2 * (u + v))]
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨q, rfl⟩
      rw [if_pos (dvd_mul_right 2 q), Nat.mul_div_cancel_left q (by omega)]
      have hmod : (2 * q) % (2 * (u + v)) = 2 * (q % (u + v)) := Nat.mul_mod_mul_left 2 q (u + v)
      rw [hmod]
      have h0 : 2 * (q % (u + v)) = 0 ↔ q % (u + v) = 0 := by omega
      have h1 : 2 * (q % (u + v)) = 2 * u ↔ q % (u + v) = u := by omega
      have h2' : 2 * (q % (u + v)) = 2 * v ↔ q % (u + v) = v := by omega
      simp [h0, h1, h2']
    · rw [if_neg h2]
      have h0 : d % (2 * (u + v)) ≠ 0 := by
        intro h
        exact h2 (dvd_trans (dvd_mul_right 2 (u + v)) (Nat.dvd_of_mod_eq_zero h))
      have h1 : d % (2 * (u + v)) ≠ 2 * u := by
        intro h
        have hdiv := Nat.div_add_mod d (2 * (u + v))
        rw [h] at hdiv
        exact h2 ⟨(u + v) * (d / (2 * (u + v))) + u, by linarith⟩
      have h2' : d % (2 * (u + v)) ≠ 2 * v := by
        intro h
        have hdiv := Nat.div_add_mod d (2 * (u + v))
        rw [h] at hdiv
        exact h2 ⟨(u + v) * (d / (2 * (u + v))) + v, by linarith⟩
      simp [h0, h1, h2']
  have hRHS : (jacobiTheta u v) ^ 2 = thetaAB (u + v) (v - u) := by
    rw [sq_eq_substPow_two]
    ext n
    rw [coeff_substPow]
    simp only [jacobiTheta, thetaAB, PowerSeries.coeff_mk]
    have hvu : ((v - u : ℕ) : ℤ) = (v : ℤ) - (u : ℤ) := by omega
    rw [hvu]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      rcases h2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m (by omega)]
      have h2m : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
      rw [h2m]
      refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
      intro k hkI hknot
      simp only [Finset.mem_Icc] at hkI hknot
      have hgt : (m : ℤ) < |k| := by
        by_cases hk0 : 0 ≤ k
        · rw [abs_of_nonneg hk0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hne : ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k ≠ 2 * (m : ℤ) := by
        have habs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
        have h1 : (1 : ℤ) ≤ |k| := by omega
        have hsq : |k| ≤ |k| ^ 2 := by nlinarith
        have h2' : -((v : ℤ) - (u : ℤ)) * |k| ≤ ((v : ℤ) - (u : ℤ)) * k := by
          cases lt_or_ge k 0 with
          | inl hlt => rw [abs_of_neg hlt]; ring_nf; exact le_rfl
          | inr hge => rw [abs_of_nonneg hge]; nlinarith
        have hge : 2 * |k| ≤ ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k := by
          rw [habs]; push_cast; nlinarith
        omega
      rw [if_neg hne]
    · rw [if_neg h2]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have heven : (2 : ℤ) ∣ ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k := by
        have hrew : ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k =
            (v : ℤ) * (k * (k + 1)) + (u : ℤ) * (k * (k - 1)) := by push_cast; ring
        rw [hrew]
        have h1 : (2 : ℤ) ∣ k * (k + 1) := (Int.even_mul_succ_self k).two_dvd
        have h2' : (2 : ℤ) ∣ k * (k - 1) := by
          have : k * (k - 1) = (k - 1) * ((k - 1) + 1) := by ring
          rw [this]; exact (Int.even_mul_succ_self (k - 1)).two_dvd
        exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2' _)
      have hne : ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k ≠ (n : ℤ) := by
        intro heq; rw [heq] at heven; exact h2 (Int.ofNat_dvd.mp heven)
      rw [if_neg hne]
  have hBA : v - u < u + v := by omega
  have hu_eq : (u + v) - (v - u) = 2 * u := by omega
  have hv_eq : (u + v) + (v - u) = 2 * v := by omega
  rw [hLHS, hRHS, ← hu_eq, ← hv_eq]
  exact jacobi_triple_product_even hBA

/-! ### Part 3B: Watson's Quintuple Product Identity modulo 2 -/

def quintMu (A B : ℕ) (d : ℕ) : ℕ :=
  (if d % A = 0 then 1 else 0) +
  (if d % A = B then 1 else 0) +
  (if d % A = A - B then 1 else 0) +
  (if d % (2 * A) = A + 2 * B then 1 else 0) +
  (if d % (2 * A) = A - 2 * B then 1 else 0)

noncomputable def quintTheta (A B : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n =>
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ) then 1 else 0) +
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ) then 1 else 0)

lemma thetaAB_3A_A_eq_E2A {A : ℕ} (hA : 0 < A) :
    thetaAB (3 * A) A = prodInfPow (fun d => if 2 * A ∣ d then 1 else 0) := by
  have h1 : thetaAB (3 * A) A = substPow A (thetaAB 3 1) := by
    ext n
    rw [coeff_substPow]
    simp only [thetaAB, PowerSeries.coeff_mk]
    by_cases hAd : A ∣ n
    · rw [if_pos hAd]
      rcases hAd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q hA]
      have hsub : Finset.Icc (-(q : ℤ)) (q : ℤ) ⊆ Finset.Icc (-((A * q : ℕ) : ℤ)) ((A * q : ℕ) : ℤ) := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢
        have : (q : ℤ) ≤ ((A * q : ℕ) : ℤ) := by push_cast; nlinarith
        omega
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have heq : ((3 * A : ℕ) : ℤ) * k ^ 2 + (A : ℤ) * k = ((A * q : ℕ) : ℤ) ↔
            ((3 : ℕ) : ℤ) * k ^ 2 + ((1 : ℕ) : ℤ) * k = (q : ℤ) := by
          push_cast
          constructor <;> intro h <;> nlinarith
        by_cases h : ((3 : ℕ) : ℤ) * k ^ 2 + ((1 : ℕ) : ℤ) * k = (q : ℤ)
        · rw [if_pos h, if_pos (heq.mpr h)]
        · rw [if_neg h, if_neg (mt heq.mp h)]
      · intro k hkI hknot
        simp only [Finset.mem_Icc] at hkI hknot
        have hgt : (q : ℤ) < |k| := by
          by_cases hk0 : 0 ≤ k
          · rw [abs_of_nonneg hk0]; omega
          · rw [abs_of_neg (by omega)]; omega
        have h1' : (1 : ℤ) ≤ |k| := by omega
        have hsq : |k| ≤ |k| ^ 2 := by nlinarith
        have habs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
        have hne : ((3 * A : ℕ) : ℤ) * k ^ 2 + (A : ℤ) * k ≠ ((A * q : ℕ) : ℤ) := by
          have hge : 2 * |k| ≤ 3 * k ^ 2 + k := by
            rw [habs]
            have : -|k| ≤ k := neg_abs_le k
            nlinarith
          push_cast; nlinarith
        rw [if_neg hne]
    · rw [if_neg hAd]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : ((3 * A : ℕ) : ℤ) * k ^ 2 + (A : ℤ) * k ≠ (n : ℤ) := by
        intro heq
        apply hAd
        have hdz : (A : ℤ) ∣ (n : ℤ) := by
          rw [← heq]
          exact ⟨3 * k ^ 2 + k, by push_cast; ring⟩
        exact Int.ofNat_dvd.mp hdz
      rw [if_neg hne]
  have h2 : thetaAB 3 1 = prodInfPow (fun d => if 2 ∣ d then 1 else 0) := by
    have hE2 := jacobi_triple_product_even (A := 3) (B := 1) (by omega)
    rw [← hE2]
    -- Wait: jacobiMu 2 4 has d % 6 ∈ {0, 2, 4} ↔ 2 ∣ d!
    refine prodInfPow_congr fun d _ => ?_
    simp only [jacobiMu]
    have hd : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
    rcases hd with h | h | h | h | h | h <;> (have h2d : 2 ∣ d ↔ d % 2 = 0 := Nat.dvd_iff_mod_eq_zero; simp [h, h2d]; try omega)
  rw [h1, h2, substPow_prodInfPow A hA]
  refine prodInfPow_congr fun d _ => ?_
  by_cases hAd : A ∣ d
  · rcases hAd with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right A q), Nat.mul_div_cancel_left q hA]
    by_cases h2q : 2 ∣ q
    · rcases h2q with ⟨r, rfl⟩
      rw [if_pos (dvd_mul_right 2 r), if_pos ⟨r, by ring⟩]
    · have hnot : ¬ 2 * A ∣ A * q := by
        rintro ⟨r, hr⟩; exact h2q ⟨r, by nlinarith⟩
      rw [if_neg h2q, if_neg hnot]
  · have hnot : ¬ 2 * A ∣ d := fun h => hAd (dvd_trans (dvd_mul_left A 2) h)
    rw [if_neg hAd, if_neg hnot]

lemma watson_rhs_coeff {A B : ℕ} (n : ℕ)
    (hq0_bound : ∀ k : ℤ, 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k)
    (hq0_even : ∀ k : ℤ, (2 : ℤ) ∣ (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k)
    (hq1'_bound : ∀ k : ℤ, 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k))
    (hq1'_even : ∀ k : ℤ, (2 : ℤ) ∣ (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k))
    (hs_bound : ∀ s : ℤ, 2 * |s| ≤ 2 * (A : ℤ) * (3 * s ^ 2 + s)) :
    PowerSeries.coeff n (quintTheta A B * thetaAB (3 * A) A) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun p =>
          (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ))).card : ZMod 2) +
      (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun p =>
          (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ))).card : ZMod 2) := by
  let Box := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => PowerSeries.coeff i (quintTheta A B) * PowerSeries.coeff l (thetaAB (3 * A) A)) n]
  have hcoeff_s : ∀ l : ℕ, l ≤ n →
      PowerSeries.coeff l (thetaAB (3 * A) A) =
      ∑ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if 2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (l : ℤ) then (1 : ZMod 2) else 0 := by
    intro l hl
    simp only [thetaAB, PowerSeries.coeff_mk]
    have h1 : ∀ s : ℤ, ((3 * A : ℕ) : ℤ) * s ^ 2 + (A : ℤ) * s = (l : ℤ) ↔
        2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (l : ℤ) := by
      intro s; push_cast; constructor <;> intro h <;> linarith
    trans ∑ s ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        if 2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (l : ℤ) then (1 : ZMod 2) else 0
    · refine Finset.sum_congr rfl fun s _ => by
        by_cases h : 2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (l : ℤ)
        · rw [if_pos ((h1 s).mpr h), if_pos h]
        · rw [if_neg (mt (h1 s).mp h), if_neg h]
    · refine Finset.sum_subset (fun s hs => by simp only [Finset.mem_Icc] at hs ⊢; omega) ?_
      intro s _ hsnot
      simp only [Finset.mem_Icc] at hsnot
      have hgt : (l : ℤ) < |s| := by
        by_cases hs0 : 0 ≤ s
        · rw [abs_of_nonneg hs0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hb := hs_bound s
      rw [if_neg (by omega)]
  have hcoeff_q : ∀ i : ℕ, i ≤ n →
      PowerSeries.coeff i (quintTheta A B) =
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (i : ℤ) then (1 : ZMod 2) else 0) +
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (i : ℤ) then (1 : ZMod 2) else 0) := by
    intro i hi
    simp only [quintTheta, PowerSeries.coeff_mk]
    congr 1
    · refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
      intro k _ hknot; simp only [Finset.mem_Icc] at hknot
      have hgt : (i : ℤ) < |k| := by
        by_cases hk0 : 0 ≤ k
        · rw [abs_of_nonneg hk0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hb := hq0_bound k
      rw [if_neg (by omega)]
    · refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) ?_
      intro k _ hknot; simp only [Finset.mem_Icc] at hknot
      have hgt : (i : ℤ) < |k| := by
        by_cases hk0 : 0 ≤ k
        · rw [abs_of_nonneg hk0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hb := hq1'_bound k
      rw [if_neg (by omega)]
  have hrew : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (quintTheta A B) * PowerSeries.coeff (n - i) (thetaAB (3 * A) A) =
      (∑ i ∈ Finset.range (n + 1),
        ∑ p ∈ Box,
          (if (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 = 2 * (i : ℤ) then (1 : ZMod 2) else 0) *
          (if 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * ((n - i : ℕ) : ℤ) then (1 : ZMod 2) else 0)) +
      (∑ i ∈ Finset.range (n + 1),
        ∑ p ∈ Box,
          (if (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) = 2 * (i : ℤ) then (1 : ZMod 2) else 0) *
          (if 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * ((n - i : ℕ) : ℤ) then (1 : ZMod 2) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hcoeff_q i hile, hcoeff_s (n - i) (by omega), add_mul,
        Finset.sum_mul_sum, Finset.sum_mul_sum]
    congr 1
    · symm; exact Finset.sum_product (Finset.Icc (-(n : ℤ)) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) _
    · symm; exact Finset.sum_product (Finset.Icc (-(n : ℤ)) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) _
  rw [hrew, Finset.sum_comm, Finset.sum_comm (s := Finset.range (n + 1))]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heq : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ)
    · rw [if_pos heq, Nat.cast_one]
      rcases hq0_even p.1 with ⟨i₀, hi₀⟩
      have h1nn : 0 ≤ (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 := by
        linarith [hq0_bound p.1, abs_nonneg p.1]
      have h2nn : 0 ≤ 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) := by
        linarith [hs_bound p.2, abs_nonneg p.2]
      have hi₀_nn : 0 ≤ i₀ := by linarith
      set iN := i₀.toNat
      have hiN_eq : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 = 2 * (iN : ℤ) := by
        rw [hi₀, Int.toNat_of_nonneg hi₀_nn]
      have hiN_le : iN ≤ n := by omega
      have hsub_eq : 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * ((n - iN : ℕ) : ℤ) := by
        zify [hiN_le]; linarith
      rw [Finset.sum_eq_single iN]
      · rw [if_pos hiN_eq, if_pos hsub_eq, mul_one]
      · intro i _ hne
        rw [if_neg (by rw [hiN_eq]; omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg heq, Nat.cast_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 = 2 * (i : ℤ)
      · have h2 : 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) ≠ 2 * ((n - i : ℕ) : ℤ) := by
          intro h2; apply heq; zify [hile] at h2; linarith
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heq : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ)
    · rw [if_pos heq, Nat.cast_one]
      rcases hq1'_even p.1 with ⟨i₀, hi₀⟩
      have h1nn : 0 ≤ (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) := by
        linarith [hq1'_bound p.1, abs_nonneg p.1]
      have h2nn : 0 ≤ 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) := by
        linarith [hs_bound p.2, abs_nonneg p.2]
      have hi₀_nn : 0 ≤ i₀ := by linarith
      set iN := i₀.toNat
      have hiN_eq : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) = 2 * (iN : ℤ) := by
        rw [hi₀, Int.toNat_of_nonneg hi₀_nn]
      have hiN_le : iN ≤ n := by omega
      have hsub_eq : 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * ((n - iN : ℕ) : ℤ) := by
        zify [hiN_le]; linarith
      rw [Finset.sum_eq_single iN]
      · rw [if_pos hiN_eq, if_pos hsub_eq, mul_one]
      · intro i _ hne
        rw [if_neg (by rw [hiN_eq]; omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg heq, Nat.cast_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) = 2 * (i : ℤ)
      · have h2 : 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) ≠ 2 * ((n - i : ℕ) : ℤ) := by
          intro h2; apply heq; zify [hile] at h2; linarith
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

lemma watson_quintuple_product_mod2 {A B : ℕ} (hB : 0 < B) (hBA : 2 * B < A) :
    prodInfPow (quintMu A B) = quintTheta A B := by
  have hA : 0 < A := by omega
  set E2A := prodInfPow (fun d => if 2 * A ∣ d then 1 else 0)
  have hu : IsUnit E2A := isUnit_prodInfPow _
  apply hu.mul_right_cancel
  -- Step 1: express product via two Jacobi triple products
  have hprod : prodInfPow (quintMu A B) * E2A =
      jacobiTheta B (A - B) * jacobiTheta (A - 2 * B) (A + 2 * B) := by
    rw [← jacobi_triple_product_mod2 hB (by omega : B < A - B),
        ← jacobi_triple_product_mod2 (by omega : 0 < A - 2 * B) (by omega : A - 2 * B < A + 2 * B),
        prodInfPow_mul, prodInfPow_mul]
    refine prodInfPow_congr fun d _ => ?_
    have hs1 : B + (A - B) = A := by omega
    have hs2 : A - 2 * B + (A + 2 * B) = 2 * A := by omega
    simp only [quintMu, jacobiMu, hs1, hs2]
    rw [Nat.mod_eq_of_lt (by omega : B < A), Nat.mod_eq_of_lt (by omega : A - B < A),
        Nat.mod_eq_of_lt (by omega : A - 2 * B < 2 * A),
        Nat.mod_eq_of_lt (by omega : A + 2 * B < 2 * A)]
    have hdiv : 2 * A ∣ d ↔ d % (2 * A) = 0 := Nat.dvd_iff_mod_eq_zero
    by_cases h0 : d % (2 * A) = 0 <;> simp [hdiv, h0] <;> ring
  rw [hprod]
  dsimp only [E2A]
  rw [← thetaAB_3A_A_eq_E2A hA]
  ext n
  -- Useful quadratic lower bounds
  have hq1_bound : ∀ j : ℤ, 2 * |j| ≤ (A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j := by
    intro j
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    have hBz : (1 : ℤ) ≤ (B : ℤ) := by omega
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hpos : 0 < j
      · rw [abs_of_pos hpos]
        have h1 : 0 ≤ j * (j - 1) := by nlinarith
        have h2 : 0 ≤ (A : ℤ) * (j * (j - 1)) := mul_nonneg (by omega) h1
        nlinarith
      · have hneg : j ≤ -1 := by omega
        rw [abs_of_neg (by omega)]
        have h1 : 2 * (-j) ≤ j * (j - 1) := by nlinarith
        have h2 : (A : ℤ) * (2 * (-j)) ≤ (A : ℤ) * (j * (j - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by omega)
        have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
        nlinarith
  have hq1_even : ∀ j : ℤ, (2 : ℤ) ∣ (A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j := by
    intro j
    have h1 : (2 : ℤ) ∣ j * (j - 1) := by
      have : j * (j - 1) = (j - 1) * ((j - 1) + 1) := by ring
      rw [this]; exact (Int.even_mul_succ_self (j - 1)).two_dvd
    have : (A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j = (A : ℤ) * (j * (j - 1)) + 2 * ((B : ℤ) * j) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right 2 _)
  have hq2_bound : ∀ m : ℤ, 2 * |m| ≤ 2 * (A : ℤ) * m ^ 2 + 4 * (B : ℤ) * m := by
    intro m
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hpos : 0 < m
      · rw [abs_of_pos hpos]
        have h1 : m ≤ m ^ 2 := by nlinarith
        have h2 : (A : ℤ) * m ≤ (A : ℤ) * m ^ 2 := mul_le_mul_of_nonneg_left h1 (by omega)
        nlinarith
      · have hneg : m ≤ -1 := by omega
        rw [abs_of_neg (by omega)]
        have h1 : -m ≤ m ^ 2 := by nlinarith
        have h2 : (A : ℤ) * (-m) ≤ (A : ℤ) * m ^ 2 := mul_le_mul_of_nonneg_left h1 (by omega)
        have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
        nlinarith
  have hq2_even : ∀ m : ℤ, (2 : ℤ) ∣ 2 * (A : ℤ) * m ^ 2 + 4 * (B : ℤ) * m := by
    intro m
    exact ⟨(A : ℤ) * m ^ 2 + 2 * (B : ℤ) * m, by ring⟩
  have hΦ_def : ∀ j m : ℤ,
      ((A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j) + (2 * (A : ℤ) * m ^ 2 + 4 * (B : ℤ) * m) =
      (A : ℤ) * (j ^ 2 - j + 2 * m ^ 2) + 2 * (B : ℤ) * (j + 2 * m) := by
    intro j m; ring
  -- Express LHS coefficient as double sum over (j, m) ∈ Icc (-n) n ×ˢ Icc (-n) n
  let Φ (p : ℤ × ℤ) : ℤ :=
    (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 + (2 * (A : ℤ) * p.2 ^ 2 + 4 * (B : ℤ) * p.2)
  let Box := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hLHS : PowerSeries.coeff n (jacobiTheta B (A - B) * jacobiTheta (A - 2 * B) (A + 2 * B)) =
      ∑ p ∈ Box, if Φ p = 2 * (n : ℤ) then (1 : ZMod 2) else 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => PowerSeries.coeff i (jacobiTheta B (A - B)) *
                  PowerSeries.coeff l (jacobiTheta (A - 2 * B) (A + 2 * B))) n]
    have hcoeff1 : ∀ i : ℕ, i ≤ n →
        PowerSeries.coeff i (jacobiTheta B (A - B)) =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if (A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j = 2 * (i : ℤ) then (1 : ZMod 2) else 0 := by
      intro i hi
      simp only [jacobiTheta, PowerSeries.coeff_mk]
      have hs1 : B + (A - B) = A := by omega
      have hd1 : ((A - B : ℕ) : ℤ) - (B : ℤ) = (A : ℤ) - 2 * (B : ℤ) := by omega
      rw [hs1, hd1]
      -- Reindex k ↦ -j
      have hneg : ∑ k ∈ Finset.Icc (-(i : ℤ)) (i : ℤ),
          (if (A : ℤ) * k ^ 2 + ((A : ℤ) - 2 * (B : ℤ)) * k = 2 * (i : ℤ) then (1 : ZMod 2) else 0) =
          ∑ j ∈ Finset.Icc (-(i : ℤ)) (i : ℤ),
            if (A : ℤ) * j * (j - 1) + 2 * (B : ℤ) * j = 2 * (i : ℤ) then (1 : ZMod 2) else 0 := by
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by ring⟩
        · intro k _
          have : (A : ℤ) * k ^ 2 + ((A : ℤ) - 2 * (B : ℤ)) * k =
              (A : ℤ) * (-k) * (-k - 1) + 2 * (B : ℤ) * (-k) := by ring
          rw [this]
      rw [hneg]
      refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega) ?_
      intro j _ hjnot
      simp only [Finset.mem_Icc] at hjnot
      have hgt : (i : ℤ) < |j| := by
        by_cases hj0 : 0 ≤ j
        · rw [abs_of_nonneg hj0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hb := hq1_bound j
      rw [if_neg (by omega)]
    have hcoeff2 : ∀ l : ℕ, l ≤ n →
        PowerSeries.coeff l (jacobiTheta (A - 2 * B) (A + 2 * B)) =
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if 2 * (A : ℤ) * m ^ 2 + 4 * (B : ℤ) * m = 2 * (l : ℤ) then (1 : ZMod 2) else 0 := by
      intro l hl
      simp only [jacobiTheta, PowerSeries.coeff_mk]
      have hs2 : ((A - 2 * B + (A + 2 * B) : ℕ) : ℤ) = 2 * (A : ℤ) := by omega
      have hd2 : ((A + 2 * B : ℕ) : ℤ) - ((A - 2 * B : ℕ) : ℤ) = 4 * (B : ℤ) := by omega
      rw [hs2, hd2]
      refine Finset.sum_subset (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega) ?_
      intro m _ hmnot
      simp only [Finset.mem_Icc] at hmnot
      have hgt : (l : ℤ) < |m| := by
        by_cases hm0 : 0 ≤ m
        · rw [abs_of_nonneg hm0]; omega
        · rw [abs_of_neg (by omega)]; omega
      have hb := hq2_bound m
      rw [if_neg (by omega)]
    have hrew : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (jacobiTheta B (A - B)) *
        PowerSeries.coeff (n - i) (jacobiTheta (A - 2 * B) (A + 2 * B)) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ p ∈ Box,
            (if (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 = 2 * (i : ℤ) then (1 : ZMod 2) else 0) *
            (if 2 * (A : ℤ) * p.2 ^ 2 + 4 * (B : ℤ) * p.2 = 2 * ((n - i : ℕ) : ℤ) then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hcoeff1 i hile, hcoeff2 (n - i) (by omega), Finset.sum_mul_sum]
      symm
      exact Finset.sum_product (Finset.Icc (-(n : ℤ)) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) _
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hΦ : Φ p = 2 * (n : ℤ)
    · rw [if_pos hΦ]
      have h1nn : 0 ≤ (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 := by
        have := hq1_bound p.1; linarith [abs_nonneg p.1]
      have h2nn : 0 ≤ 2 * (A : ℤ) * p.2 ^ 2 + 4 * (B : ℤ) * p.2 := by
        have := hq2_bound p.2; linarith [abs_nonneg p.2]
      rcases hq1_even p.1 with ⟨i₀, hi₀⟩
      have hi₀_nn : 0 ≤ i₀ := by linarith
      set iN := i₀.toNat
      have hiN_eq : (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 = 2 * (iN : ℤ) := by
        rw [hi₀, Int.toNat_of_nonneg hi₀_nn]
      have hiN_le : iN ≤ n := by dsimp [Φ] at hΦ; omega
      have hsub_eq : 2 * (A : ℤ) * p.2 ^ 2 + 4 * (B : ℤ) * p.2 = 2 * ((n - iN : ℕ) : ℤ) := by
        dsimp [Φ] at hΦ; zify [hiN_le]; linarith
      rw [Finset.sum_eq_single iN]
      · rw [if_pos hiN_eq, if_pos hsub_eq, mul_one]
      · intro i _ hne
        have : (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 ≠ 2 * (i : ℤ) := by rw [hiN_eq]; omega
        rw [if_neg this, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hΦ]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : (A : ℤ) * p.1 * (p.1 - 1) + 2 * (B : ℤ) * p.1 = 2 * (i : ℤ)
      · have h2 : 2 * (A : ℤ) * p.2 ^ 2 + 4 * (B : ℤ) * p.2 ≠ 2 * ((n - i : ℕ) : ℤ) := by
          intro h2; apply hΦ; dsimp [Φ]; zify [hile] at h2; linarith
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  -- Split Box into 3 orbits mod 3 on (p.1 + 2 * p.2) % 3
  let S0 := (Box.filter (fun p => Φ p = 2 * (n : ℤ) ∧ (p.1 + 2 * p.2) % 3 = 0))
  let S1 := (Box.filter (fun p => Φ p = 2 * (n : ℤ) ∧ (p.1 + 2 * p.2) % 3 = 1))
  let S2 := (Box.filter (fun p => Φ p = 2 * (n : ℤ) ∧ (p.1 + 2 * p.2) % 3 = 2))
  have hsplit3 : (∑ p ∈ Box, if Φ p = 2 * (n : ℤ) then (1 : ZMod 2) else 0) =
      (S0.card : ZMod 2) + (S1.card : ZMod 2) + (S2.card : ZMod 2) := by
    have hfilt : (∑ p ∈ Box, if Φ p = 2 * (n : ℤ) then (1 : ZMod 2) else 0) =
        ((Box.filter (fun p => Φ p = 2 * (n : ℤ))).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [hfilt]
    have hunion : Box.filter (fun p => Φ p = 2 * (n : ℤ)) = S0 ∪ S1 ∪ S2 := by
      ext p; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hΦ⟩
        have hmod : (p.1 + 2 * p.2) % 3 = 0 ∨ (p.1 + 2 * p.2) % 3 = 1 ∨ (p.1 + 2 * p.2) % 3 = 2 := by omega
        rcases hmod with h | h | h
        · left; left; exact ⟨hp, hΦ, h⟩
        · left; right; exact ⟨hp, hΦ, h⟩
        · right; exact ⟨hp, hΦ, h⟩
      · rintro ((⟨hp, hΦ, _⟩ | ⟨hp, hΦ, _⟩) | ⟨hp, hΦ, _⟩) <;> exact ⟨hp, hΦ⟩
    have hd01 : Disjoint S0 S1 := by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at hp1 hp2; omega
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        Nat.cast_add, Nat.cast_add]
  -- Orbit 2 cancels to 0 via fixed-point-free involution!
  have hS2_zero : (S2.card : ZMod 2) = 0 := by
    let inv2 : S2 → S2 := fun ⟨p, hp⟩ =>
      let k := (p.1 + 2 * p.2 - 2) / 3
      ⟨(2 * p.2 - k, 2 * k + 1 - p.2), by
        simp only [S2, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hr : p.1 + 2 * p.2 = 3 * k + 2 := by omega
        have hp1 : p.1 = 3 * k + 2 - 2 * p.2 := by omega
        have hΦ' : Φ (2 * p.2 - k, 2 * k + 1 - p.2) = 2 * (n : ℤ) := by
          rw [← hp.2.1]; dsimp [Φ]; rw [hp1]; ring
        have h1b := hq1_bound (2 * p.2 - k)
        have h2b := hq2_bound (2 * k + 1 - p.2)
        have h1nn : 0 ≤ (A : ℤ) * (2 * p.2 - k) * ((2 * p.2 - k) - 1) + 2 * (B : ℤ) * (2 * p.2 - k) := by
          linarith [abs_nonneg (2 * p.2 - k)]
        have h2nn : 0 ≤ 2 * (A : ℤ) * (2 * k + 1 - p.2) ^ 2 + 4 * (B : ℤ) * (2 * k + 1 - p.2) := by
          linarith [abs_nonneg (2 * k + 1 - p.2)]
        have hb1 : |2 * p.2 - k| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith
        have hb2 : |2 * k + 1 - p.2| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith
        refine ⟨⟨⟨by linarith [neg_abs_le (2 * p.2 - k)], by linarith [le_abs_self (2 * p.2 - k)]⟩,
                 ⟨by linarith [neg_abs_le (2 * k + 1 - p.2)], by linarith [le_abs_self (2 * k + 1 - p.2)]⟩⟩,
                hΦ', by omega⟩⟩
    have hinv2_inv : ∀ x : S2, inv2 (inv2 x) = x := by
      rintro ⟨p, hp⟩
      simp only [S2, Finset.mem_filter] at hp
      apply Subtype.ext
      dsimp [inv2]
      have hk : (2 * p.2 - (p.1 + 2 * p.2 - 2) / 3 + 2 * (2 * ((p.1 + 2 * p.2 - 2) / 3) + 1 - p.2) - 2) / 3 =
          (p.1 + 2 * p.2 - 2) / 3 := by omega
      rw [hk]
      ext <;> omega
    have hinv2_ne : ∀ x : S2, inv2 x ≠ x := by
      rintro ⟨p, hp⟩ heq
      have h2 := congrArg (fun y : S2 => y.1.2) heq
      dsimp [inv2] at h2
      omega
    have heven := zmod2_card_even_of_fixedPointFree_involution inv2 hinv2_inv hinv2_ne
    rw [Fintype.card_coe] at heven
    rw [zmod2_natCast_eq_zero_iff]
    exact Nat.even_iff.mp heven
  -- Express RHS as (T0.card + T1.card : ZMod 2) and show S0 ≃ T0 and S1 ≃ T1!
  let T0 := Box.filter (fun p =>
    (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 6 * (B : ℤ) * p.1 + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ))
  let T1 := Box.filter (fun p =>
    (A : ℤ) * (3 * p.1 ^ 2 - p.1) + 2 * (B : ℤ) * (1 - 3 * p.1) + 2 * (A : ℤ) * (3 * p.2 ^ 2 + p.2) = 2 * (n : ℤ))
  have hq0_bound : ∀ k : ℤ, 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k := by
    intro k
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hpos : 0 < k
      · rw [abs_of_pos hpos]
        have h1 : 2 * k ≤ 3 * k ^ 2 - k := by nlinarith
        have h2 : (A : ℤ) * (2 * k) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
        nlinarith
      · have hneg : k ≤ -1 := by omega
        rw [abs_of_neg (by omega)]
        have h1 : 4 * (-k) ≤ 3 * k ^ 2 - k := by nlinarith
        have h2 : (A : ℤ) * (4 * (-k)) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
        have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
        nlinarith
  have hq0_even : ∀ k : ℤ, (2 : ℤ) ∣ (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k := by
    intro k
    have h1 : (2 : ℤ) ∣ 3 * k ^ 2 - k := by
      have : 3 * k ^ 2 - k = (k - 1) * ((k - 1) + 1) + 2 * (k ^ 2) := by ring
      rw [this]; exact dvd_add (Int.even_mul_succ_self (k - 1)).two_dvd (dvd_mul_right 2 _)
    exact dvd_add (dvd_mul_of_dvd_right h1 _) ⟨3 * (B : ℤ) * k, by ring⟩
  have hq1'_bound : ∀ k : ℤ, 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) := by
    intro k
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp; omega
      · by_cases hpos : 2 ≤ k
        · rw [abs_of_pos (by omega)]
          have h1 : 5 * k ≤ 3 * k ^ 2 - k := by nlinarith
          have h2 : (A : ℤ) * (5 * k) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
          have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
          nlinarith
        · have hneg : k ≤ -1 := by omega
          rw [abs_of_neg (by omega)]
          have h1 : 4 * (-k) ≤ 3 * k ^ 2 - k := by nlinarith
          have h2 : (A : ℤ) * (4 * (-k)) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
          nlinarith
  have hq1'_even : ∀ k : ℤ, (2 : ℤ) ∣ (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) := by
    intro k
    have h1 : (2 : ℤ) ∣ 3 * k ^ 2 - k := by
      have : 3 * k ^ 2 - k = (k - 1) * ((k - 1) + 1) + 2 * (k ^ 2) := by ring
      rw [this]; exact dvd_add (Int.even_mul_succ_self (k - 1)).two_dvd (dvd_mul_right 2 _)
    exact dvd_add (dvd_mul_of_dvd_right h1 _) ⟨(B : ℤ) * (1 - 3 * k), by ring⟩
  have hs_bound : ∀ s : ℤ, 2 * |s| ≤ 2 * (A : ℤ) * (3 * s ^ 2 + s) := by
    intro s
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    by_cases hs0 : s = 0
    · subst hs0; simp
    · by_cases hpos : 0 < s
      · rw [abs_of_pos hpos]
        have h1 : 4 * s ≤ 3 * s ^ 2 + s := by nlinarith
        have h2 : (A : ℤ) * (4 * s) ≤ (A : ℤ) * (3 * s ^ 2 + s) := mul_le_mul_of_nonneg_left h1 (by omega)
        nlinarith
      · have hneg : s ≤ -1 := by omega
        rw [abs_of_neg (by omega)]
        have h1 : 2 * (-s) ≤ 3 * s ^ 2 + s := by nlinarith
        have h2 : (A : ℤ) * (2 * (-s)) ≤ (A : ℤ) * (3 * s ^ 2 + s) := mul_le_mul_of_nonneg_left h1 (by omega)
        nlinarith
  have hS0_eq_T0 : S0.card = T0.card := by
    refine Finset.card_bij (fun p _ => ((p.1 + 2 * p.2) / 3, p.2 - (p.1 + 2 * p.2) / 3)) ?_ ?_ ?_
    · intro p hp
      simp only [S0, T0, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      set k := (p.1 + 2 * p.2) / 3
      set s := p.2 - k
      have hp1 : p.1 = k - 2 * s := by omega
      have hp2 : p.2 = k + s := by omega
      have heq : (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k + 2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (n : ℤ) := by
        rw [← hp.2.1]; dsimp [Φ]; rw [hp1, hp2]; ring
      have hb1 := hq0_bound k
      have hb2 := hs_bound s
      have hk_le : |k| ≤ (n : ℤ) := by linarith [abs_nonneg s]
      have hs_le : |s| ≤ (n : ℤ) := by linarith [abs_nonneg k]
      exact ⟨⟨⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩,
              ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩⟩, heq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S0, Finset.mem_filter] at hp₁ hp₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      ext <;> omega
    · intro q hq
      simp only [S0, T0, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      refine ⟨(q.1 - 2 * q.2, q.1 + q.2), ?_, by ext <;> omega⟩
      have hΦ' : Φ (q.1 - 2 * q.2, q.1 + q.2) = 2 * (n : ℤ) := by
        rw [← hq.2]; dsimp [Φ]; ring
      have hb1 := hq1_bound (q.1 - 2 * q.2)
      have hb2 := hq2_bound (q.1 + q.2)
      have hle1 : |q.1 - 2 * q.2| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith [abs_nonneg (q.1 + q.2)]
      have hle2 : |q.1 + q.2| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith [abs_nonneg (q.1 - 2 * q.2)]
      exact ⟨⟨⟨by linarith [neg_abs_le (q.1 - 2 * q.2)], by linarith [le_abs_self (q.1 - 2 * q.2)]⟩,
              ⟨by linarith [neg_abs_le (q.1 + q.2)], by linarith [le_abs_self (q.1 + q.2)]⟩⟩,
             hΦ', by omega⟩
  have hS1_eq_T1 : S1.card = T1.card := by
    refine Finset.card_bij (fun p _ => ((1 - (p.1 + 2 * p.2)) / 3, -p.2 - (1 - (p.1 + 2 * p.2)) / 3)) ?_ ?_ ?_
    · intro p hp
      simp only [S1, T1, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      set k := (1 - (p.1 + 2 * p.2)) / 3
      set s := -p.2 - k
      have hp1 : p.1 = 1 - k + 2 * s := by omega
      have hp2 : p.2 = -k - s := by omega
      have heq : (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) + 2 * (A : ℤ) * (3 * s ^ 2 + s) = 2 * (n : ℤ) := by
        rw [← hp.2.1]; dsimp [Φ]; rw [hp1, hp2]; ring
      have hb1 := hq1'_bound k
      have hb2 := hs_bound s
      have hk_le : |k| ≤ (n : ℤ) := by linarith [abs_nonneg s]
      have hs_le : |s| ≤ (n : ℤ) := by linarith [abs_nonneg k]
      exact ⟨⟨⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩,
              ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩⟩, heq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S1, Finset.mem_filter] at hp₁ hp₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      ext <;> omega
    · intro q hq
      simp only [S1, T1, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      refine ⟨(1 - q.1 + 2 * q.2, -q.1 - q.2), ?_, by ext <;> omega⟩
      have hΦ' : Φ (1 - q.1 + 2 * q.2, -q.1 - q.2) = 2 * (n : ℤ) := by
        rw [← hq.2]; dsimp [Φ]; ring
      have hb1 := hq1_bound (1 - q.1 + 2 * q.2)
      have hb2 := hq2_bound (-q.1 - q.2)
      have hle1 : |1 - q.1 + 2 * q.2| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith [abs_nonneg (-q.1 - q.2)]
      have hle2 : |-q.1 - q.2| ≤ (n : ℤ) := by dsimp [Φ] at hΦ'; linarith [abs_nonneg (1 - q.1 + 2 * q.2)]
      exact ⟨⟨⟨by linarith [neg_abs_le (1 - q.1 + 2 * q.2)], by linarith [le_abs_self (1 - q.1 + 2 * q.2)]⟩,
              ⟨by linarith [neg_abs_le (-q.1 - q.2)], by linarith [le_abs_self (-q.1 - q.2)]⟩⟩,
             hΦ', by omega⟩
  have hRHS : PowerSeries.coeff n (quintTheta A B * thetaAB (3 * A) A) =
      (T0.card : ZMod 2) + (T1.card : ZMod 2) :=
    watson_rhs_coeff n hq0_bound hq0_even hq1'_bound hq1'_even hs_bound
  rw [hLHS, hsplit3, hS2_zero, add_zero, hS0_eq_T0, hS1_eq_T1, hRHS]

/-! ### Part 3C: Identifying fSeries m with Jacobi and Quintuple products -/

lemma fSeries_eq_jacobiTheta_of {M u v c : ℕ} (hM : 1 < M) (hu : 0 < u) (huv : u < v) (hc : 3 ≤ c)
    (hrel : ∀ k : ℤ, ∀ n : ℕ,
      (((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k = 2 * (n : ℤ)) ↔
      (M : ℤ) * (n : ℤ) + 1 = ((c : ℤ) * k + 1) ^ 2)
    (hmod : ∀ m : ℕ, (m * m) % M = 1 → m % c = 1 ∨ m % c = c - 1) :
    fSeries M = jacobiTheta u v := by
  ext n
  rw [coeff_fSeries]
  simp only [jacobiTheta, PowerSeries.coeff_mk]
  have hunique : ∀ k₁ k₂ : ℤ,
      ((u + v : ℕ) : ℤ) * k₁ ^ 2 + ((v : ℤ) - (u : ℤ)) * k₁ = 2 * (n : ℤ) →
      ((u + v : ℕ) : ℤ) * k₂ ^ 2 + ((v : ℤ) - (u : ℤ)) * k₂ = 2 * (n : ℤ) → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    have hsq : ((c : ℤ) * k₁ + 1) ^ 2 = ((c : ℤ) * k₂ + 1) ^ 2 :=
      ((hrel k₁ n).mp h1).symm.trans ((hrel k₂ n).mp h2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact mul_left_cancel₀ (by omega : (c : ℤ) ≠ 0) (by linarith)
    · have hdvd : (c : ℤ) ∣ 2 := ⟨-(k₁ + k₂), by linarith⟩
      have hle : c ≤ 2 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hdvd)
      omega
  have hbound : ∀ k : ℤ,
      ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k = 2 * (n : ℤ) →
      k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro k hq
    simp only [Finset.mem_Icc]
    have hge : 2 * |k| ≤ ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have h1 : (1 : ℤ) ≤ |k| := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
        have hsq : |k| ≤ |k| ^ 2 := by nlinarith
        have habs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
        have h2 : -((v : ℤ) - (u : ℤ)) * |k| ≤ ((v : ℤ) - (u : ℤ)) * k := by
          cases lt_or_ge k 0 with
          | inl hlt => rw [abs_of_neg hlt]; ring_nf; exact le_rfl
          | inr hge' => rw [abs_of_nonneg hge']; nlinarith
        rw [habs]; push_cast; nlinarith
    have hle : |k| ≤ (n : ℤ) := by linarith
    exact ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩
  by_cases hsq : IsSquare (M * n + 1)
  · rw [if_pos hsq]
    rcases hsq with ⟨m, hm⟩
    have hm_mod : (m * m) % M = 1 := by
      rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
    have hmc := hmod m hm_mod
    have hdiv := Nat.div_add_mod m c
    have hex : ∃ k : ℤ, ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k = 2 * (n : ℤ) := by
      rcases hmc with h1 | h2
      · refine ⟨(m / c : ℕ), (hrel _ n).mpr ?_⟩
        rw [h1] at hdiv
        have hmeq : (m : ℤ) = (c : ℤ) * (m / c : ℕ) + 1 := by exact_mod_cast hdiv.symm
        have hmz : (M : ℤ) * (n : ℤ) + 1 = (m : ℤ) * (m : ℤ) := by exact_mod_cast hm
        nlinarith
      · refine ⟨-((m / c + 1 : ℕ) : ℤ), (hrel _ n).mpr ?_⟩
        rw [h2] at hdiv
        have hmeq : (m : ℤ) = (c : ℤ) * ((m / c + 1 : ℕ) : ℤ) - 1 := by
          have hc1 : 1 ≤ c := by omega
          zify [hc1] at hdiv
          push_cast; linarith
        have hmz : (M : ℤ) * (n : ℤ) + 1 = (m : ℤ) * (m : ℤ) := by exact_mod_cast hm
        nlinarith
    obtain ⟨k₀, hk₀⟩ := hex
    symm
    rw [Finset.sum_eq_single k₀]
    · rw [if_pos hk₀]
    · intro k _ hne; rw [if_neg (fun h => hne (hunique k k₀ h hk₀))]
    · intro hnot; exact absurd (hbound k₀ hk₀) hnot
  · rw [if_neg hsq]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ((u + v : ℕ) : ℤ) * k ^ 2 + ((v : ℤ) - (u : ℤ)) * k ≠ 2 * (n : ℤ) := by
      intro hq
      apply hsq
      have hsqz := (hrel k n).mp hq
      refine ⟨((c : ℤ) * k + 1).natAbs, ?_⟩
      have h1 : (((c : ℤ) * k + 1).natAbs : ℤ) ^ 2 = ((c : ℤ) * k + 1) ^ 2 := by
        rw [Int.natCast_natAbs, sq_abs]
      have hZ : (M : ℤ) * (n : ℤ) + 1 = (((c : ℤ) * k + 1).natAbs : ℤ) * (((c : ℤ) * k + 1).natAbs : ℤ) := by
        rw [← sq, h1]; exact hsqz
      exact_mod_cast hZ
    rw [if_neg hne]

lemma fSeries_eq_quintTheta_of {M A B c : ℕ} {r₁ r₂ : ℤ} (hM : 1 < M) (hB : 0 < B)
    (hBA : 2 * B < A) (hc : 0 < c)
    (hrel1 : ∀ k : ℤ, ∀ n : ℕ,
      ((A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ)) ↔
      (M : ℤ) * (n : ℤ) + 1 = ((c : ℤ) * k + r₁) ^ 2)
    (hrel2 : ∀ k : ℤ, ∀ n : ℕ,
      ((A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ)) ↔
      (M : ℤ) * (n : ℤ) + 1 = ((c : ℤ) * k + r₂) ^ 2)
    (hsep1 : ¬ (c : ℤ) ∣ 2 * r₁) (hsep2 : ¬ (c : ℤ) ∣ 2 * r₂)
    (hdisj1 : ¬ (c : ℤ) ∣ r₁ - r₂) (hdisj2 : ¬ (c : ℤ) ∣ r₁ + r₂)
    (hcover : ∀ m : ℕ, (m * m) % M = 1 →
      (∃ k : ℤ, (m : ℤ) = (c : ℤ) * k + r₁ ∨ -(m : ℤ) = (c : ℤ) * k + r₁) ∨
      (∃ k : ℤ, (m : ℤ) = (c : ℤ) * k + r₂ ∨ -(m : ℤ) = (c : ℤ) * k + r₂)) :
    fSeries M = quintTheta A B := by
  ext n
  rw [coeff_fSeries]
  simp only [quintTheta, PowerSeries.coeff_mk]
  have hunique1 : ∀ k₁ k₂ : ℤ,
      (A : ℤ) * (3 * k₁ ^ 2 - k₁) + 6 * (B : ℤ) * k₁ = 2 * (n : ℤ) →
      (A : ℤ) * (3 * k₂ ^ 2 - k₂) + 6 * (B : ℤ) * k₂ = 2 * (n : ℤ) → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    have hsq : ((c : ℤ) * k₁ + r₁) ^ 2 = ((c : ℤ) * k₂ + r₁) ^ 2 :=
      ((hrel1 k₁ n).mp h1).symm.trans ((hrel1 k₂ n).mp h2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact mul_left_cancel₀ (by omega : (c : ℤ) ≠ 0) (by linarith)
    · exfalso; exact hsep1 ⟨-(k₁ + k₂), by linarith⟩
  have hunique2 : ∀ k₁ k₂ : ℤ,
      (A : ℤ) * (3 * k₁ ^ 2 - k₁) + 2 * (B : ℤ) * (1 - 3 * k₁) = 2 * (n : ℤ) →
      (A : ℤ) * (3 * k₂ ^ 2 - k₂) + 2 * (B : ℤ) * (1 - 3 * k₂) = 2 * (n : ℤ) → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    have hsq : ((c : ℤ) * k₁ + r₂) ^ 2 = ((c : ℤ) * k₂ + r₂) ^ 2 :=
      ((hrel2 k₁ n).mp h1).symm.trans ((hrel2 k₂ n).mp h2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact mul_left_cancel₀ (by omega : (c : ℤ) ≠ 0) (by linarith)
    · exfalso; exact hsep2 ⟨-(k₁ + k₂), by linarith⟩
  have hdisj : ∀ k₁ k₂ : ℤ,
      (A : ℤ) * (3 * k₁ ^ 2 - k₁) + 6 * (B : ℤ) * k₁ = 2 * (n : ℤ) →
      (A : ℤ) * (3 * k₂ ^ 2 - k₂) + 2 * (B : ℤ) * (1 - 3 * k₂) = 2 * (n : ℤ) → False := by
    intro k₁ k₂ h1 h2
    have hsq : ((c : ℤ) * k₁ + r₁) ^ 2 = ((c : ℤ) * k₂ + r₂) ^ 2 :=
      ((hrel1 k₁ n).mp h1).symm.trans ((hrel2 k₂ n).mp h2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact hdisj1 ⟨k₂ - k₁, by linarith⟩
    · exact hdisj2 ⟨-(k₁ + k₂), by linarith⟩
  have hbound1 : ∀ k : ℤ,
      (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ) →
      k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro k hq
    simp only [Finset.mem_Icc]
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    have hge : 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hpos : 0 < k
        · rw [abs_of_pos hpos]
          have h1 : 2 * k ≤ 3 * k ^ 2 - k := by nlinarith
          have h2 : (A : ℤ) * (2 * k) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
          nlinarith
        · have hneg : k ≤ -1 := by omega
          rw [abs_of_neg (by omega)]
          have h1 : 4 * (-k) ≤ 3 * k ^ 2 - k := by nlinarith
          have h2 : (A : ℤ) * (4 * (-k)) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
          have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
          nlinarith
    have hle : |k| ≤ (n : ℤ) := by linarith
    exact ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩
  have hbound2 : ∀ k : ℤ,
      (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ) →
      k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro k hq
    simp only [Finset.mem_Icc]
    have hAz : (3 : ℤ) ≤ (A : ℤ) := by omega
    have hge : 2 * |k| ≤ (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp; omega
        · by_cases hpos : 2 ≤ k
          · rw [abs_of_pos (by omega)]
            have h1 : 5 * k ≤ 3 * k ^ 2 - k := by nlinarith
            have h2 : (A : ℤ) * (5 * k) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
            have hAB : 2 * (B : ℤ) + 1 ≤ (A : ℤ) := by omega
            nlinarith
          · have hneg : k ≤ -1 := by omega
            rw [abs_of_neg (by omega)]
            have h1 : 4 * (-k) ≤ 3 * k ^ 2 - k := by nlinarith
            have h2 : (A : ℤ) * (4 * (-k)) ≤ (A : ℤ) * (3 * k ^ 2 - k) := mul_le_mul_of_nonneg_left h1 (by omega)
            nlinarith
    have hle : |k| ≤ (n : ℤ) := by linarith
    exact ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩
  by_cases hsq : IsSquare (M * n + 1)
  · rw [if_pos hsq]
    rcases hsq with ⟨m, hm⟩
    have hm_mod : (m * m) % M = 1 := by
      rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
    have hmz : (M : ℤ) * (n : ℤ) + 1 = (m : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rcases hcover m hm_mod with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
    · have h1 : (A : ℤ) * (3 * k₀ ^ 2 - k₀) + 6 * (B : ℤ) * k₀ = 2 * (n : ℤ) := by
        refine (hrel1 k₀ n).mpr ?_
        rcases hk₀ with h | h <;> rw [hmz, ← sq] <;> nlinarith
      have hsum1 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · rw [if_pos h1]
        · intro k _ hne; rw [if_neg (fun h => hne (hunique1 k k₀ h h1))]
        · intro hnot; exact absurd (hbound1 k₀ h1) hnot
      have hsum2 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg (fun h2 => hdisj k₀ k h1 h2)]
      rw [hsum1, hsum2, add_zero]
    · have h2 : (A : ℤ) * (3 * k₀ ^ 2 - k₀) + 2 * (B : ℤ) * (1 - 3 * k₀) = 2 * (n : ℤ) := by
        refine (hrel2 k₀ n).mpr ?_
        rcases hk₀ with h | h <;> rw [hmz, ← sq] <;> nlinarith
      have hsum1 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg (fun h1 => hdisj k k₀ h1 h2)]
      have hsum2 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · rw [if_pos h2]
        · intro k _ hne; rw [if_neg (fun h => hne (hunique2 k k₀ h h2))]
        · intro hnot; exact absurd (hbound2 k₀ h2) hnot
      rw [hsum1, hsum2, zero_add]
  · rw [if_neg hsq]
    have hsum1 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (if (A : ℤ) * (3 * k ^ 2 - k) + 6 * (B : ℤ) * k = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg fun h1 => hsq ?_]
      have hsqz := (hrel1 k n).mp h1
      refine ⟨((c : ℤ) * k + r₁).natAbs, ?_⟩
      have hsq' : (((c : ℤ) * k + r₁).natAbs : ℤ) ^ 2 = ((c : ℤ) * k + r₁) ^ 2 := by
        rw [Int.natCast_natAbs, sq_abs]
      have hZ : (M : ℤ) * (n : ℤ) + 1 = (((c : ℤ) * k + r₁).natAbs : ℤ) * (((c : ℤ) * k + r₁).natAbs : ℤ) := by
        rw [← sq, hsq']; exact hsqz
      exact_mod_cast hZ
    have hsum2 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (if (A : ℤ) * (3 * k ^ 2 - k) + 2 * (B : ℤ) * (1 - 3 * k) = 2 * (n : ℤ) then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg fun h2 => hsq ?_]
      have hsqz := (hrel2 k n).mp h2
      refine ⟨((c : ℤ) * k + r₂).natAbs, ?_⟩
      have hsq' : (((c : ℤ) * k + r₂).natAbs : ℤ) ^ 2 = ((c : ℤ) * k + r₂) ^ 2 := by
        rw [Int.natCast_natAbs, sq_abs]
      have hZ : (M : ℤ) * (n : ℤ) + 1 = (((c : ℤ) * k + r₂).natAbs : ℤ) * (((c : ℤ) * k + r₂).natAbs : ℤ) := by
        rw [← sq, hsq']; exact hsqz
      exact_mod_cast hZ
    rw [hsum1, hsum2, add_zero]

/-! ### Exact product formulas for the 12 series -/

lemma fSeries_6_eq : fSeries 6 = prodInfPow (jacobiMu 4 8) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 6) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 6, (r * r) % 6 = 1 → r = 1 ∨ r = 5 := by decide
    exact hdec (m % 6) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)

lemma fSeries_8_eq : fSeries 8 = prodInfPow (jacobiMu 1 3) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 4) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 8, (r * r) % 8 = 1 → r % 4 = 1 ∨ r % 4 = 3 := by decide
    have h1 := hdec (m % 8) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    omega

lemma fSeries_12_eq : fSeries 12 = prodInfPow (jacobiMu 2 4) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 6) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 12, (r * r) % 12 = 1 → r % 6 = 1 ∨ r % 6 = 5 := by decide
    have h1 := hdec (m % 12) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    omega

lemma fSeries_16_eq : fSeries 16 = prodInfPow (jacobiMu 3 5) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 8) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 16, (r * r) % 16 = 1 → r % 8 = 1 ∨ r % 8 = 7 := by decide
    have h1 := hdec (m % 16) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    omega

lemma fSeries_20_eq : fSeries 20 = prodInfPow (jacobiMu 4 6) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 10) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 20, (r * r) % 20 = 1 → r % 10 = 1 ∨ r % 10 = 9 := by decide
    have h1 := hdec (m % 20) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    omega

lemma fSeries_40_eq : fSeries 40 = prodInfPow (jacobiMu 2 3) := by
  rw [jacobi_triple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_jacobiTheta_of (c := 10) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 40, (r * r) % 40 = 1 → r % 10 = 1 ∨ r % 10 = 9 := by decide
    have h1 := hdec (m % 40) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    omega

lemma fSeries_15_eq : fSeries 15 = prodInfPow (quintMu 10 1) := by
  rw [watson_quintuple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_quintTheta_of (c := 15) (r₁ := -1) (r₂ := -4)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 15, (r * r) % 15 = 1 → r = 1 ∨ r = 4 ∨ r = 11 ∨ r = 14 := by decide
    have hmod := hdec (m % 15) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    rcases hmod with h | h | h | h
    · left; exact ⟨-((m / 15 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨-((m / 15 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨((m / 15 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩
    · left; exact ⟨((m / 15 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩

lemma fSeries_21_eq : fSeries 21 = prodInfPow (quintMu 14 3) := by
  rw [watson_quintuple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_quintTheta_of (c := 21) (r₁ := 1) (r₂ := -8)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 21, (r * r) % 21 = 1 → r = 1 ∨ r = 8 ∨ r = 13 ∨ r = 20 := by decide
    have hmod := hdec (m % 21) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    rcases hmod with h | h | h | h
    · left; exact ⟨((m / 21 : ℕ) : ℤ), Or.inl (by omega)⟩
    · right; exact ⟨-((m / 21 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨((m / 21 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩
    · left; exact ⟨-((m / 21 + 1 : ℕ) : ℤ), Or.inr (by omega)⟩

lemma fSeries_48_eq : fSeries 48 = prodInfPow (quintMu 8 1) := by
  rw [watson_quintuple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_quintTheta_of (c := 24) (r₁ := -1) (r₂ := -7)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hdec : ∀ r < 48, (r * r) % 48 = 1 →
        r % 24 = 1 ∨ r % 24 = 7 ∨ r % 24 = 17 ∨ r % 24 = 23 := by decide
    have h1 := hdec (m % 48) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm)
    have hmod : m % 24 = 1 ∨ m % 24 = 7 ∨ m % 24 = 17 ∨ m % 24 = 23 := by omega
    rcases hmod with h | h | h | h
    · left; exact ⟨-((m / 24 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨-((m / 24 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨((m / 24 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩
    · left; exact ⟨((m / 24 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩

lemma mod_eq_mod_of_dvd {P k d : ℕ} (h : k ∣ P) : d % k = (d % P) % k :=
  (Nat.mod_mod_of_dvd d h).symm

lemma half_mod_eq_of_dvd {P k d : ℕ} (h : 2 * k ∣ P) : (d / 2) % k = ((d % P) / 2) % k := by
  rcases h with ⟨q, rfl⟩
  have hdiv : d = 2 * k * q * (d / (2 * k * q)) + d % (2 * k * q) := (Nat.div_add_mod d (2 * k * q)).symm
  have hmul : 2 * k * q * (d / (2 * k * q)) = 2 * (k * (q * (d / (2 * k * q)))) := by ring
  have h1 : d / 2 = k * (q * (d / (2 * k * q))) + (d % (2 * k * q)) / 2 := by
    conv_lhs => rw [hdiv, hmul]
    rw [Nat.mul_add_div (by omega)]
  rw [h1, Nat.mul_add_mod]

lemma jacobiMu_mod {u v P d : ℕ} (h : u + v ∣ P) : jacobiMu u v d = jacobiMu u v (d % P) := by
  simp only [jacobiMu]
  rw [mod_eq_mod_of_dvd h]

lemma quintMu_mod {A B P d : ℕ} (h : 2 * A ∣ P) : quintMu A B d = quintMu A B (d % P) := by
  have hA : A ∣ P := dvd_trans (dvd_mul_left A 2) h
  simp only [quintMu]
  rw [mod_eq_mod_of_dvd h, mod_eq_mod_of_dvd hA]

lemma fSeries_120_eq : fSeries 120 = prodInfPow (quintMu 5 1) := by
  rw [watson_quintuple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_quintTheta_of (c := 30) (r₁ := 1) (r₂ := -11)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hm2 : (m * m) % 2 = 1 := by rw [mod_eq_mod_of_dvd (P := 120) ⟨60, rfl⟩, hm]
    have hm3 : (m * m) % 3 = 1 := by rw [mod_eq_mod_of_dvd (P := 120) ⟨40, rfl⟩, hm]
    have hm5 : (m * m) % 5 = 1 := by rw [mod_eq_mod_of_dvd (P := 120) ⟨24, rfl⟩, hm]
    have h2 : m % 2 = 1 := by
      have hd : ∀ r < 2, (r * r) % 2 = 1 → r = 1 := by decide
      exact hd (m % 2) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm2)
    have h3 : m % 3 = 1 ∨ m % 3 = 2 := by
      have hd : ∀ r < 3, (r * r) % 3 = 1 → r = 1 ∨ r = 2 := by decide
      exact hd (m % 3) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm3)
    have h5 : m % 5 = 1 ∨ m % 5 = 4 := by
      have hd : ∀ r < 5, (r * r) % 5 = 1 → r = 1 ∨ r = 4 := by decide
      exact hd (m % 5) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm5)
    have hmod : m % 30 = 1 ∨ m % 30 = 11 ∨ m % 30 = 19 ∨ m % 30 = 29 := by omega
    rcases hmod with h | h | h | h
    · left; exact ⟨((m / 30 : ℕ) : ℤ), Or.inl (by omega)⟩
    · right; exact ⟨-((m / 30 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨((m / 30 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩
    · left; exact ⟨-((m / 30 + 1 : ℕ) : ℤ), Or.inr (by omega)⟩

lemma fSeries_168_eq : fSeries 168 = prodInfPow (quintMu 7 1) := by
  rw [watson_quintuple_product_mod2 (by omega) (by omega)]
  refine fSeries_eq_quintTheta_of (c := 42) (r₁ := -1) (r₂ := -13)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro k n; push_cast; constructor <;> intro h <;> nlinarith
  · intro m hm
    have hm2 : (m * m) % 2 = 1 := by rw [mod_eq_mod_of_dvd (P := 168) ⟨84, rfl⟩, hm]
    have hm3 : (m * m) % 3 = 1 := by rw [mod_eq_mod_of_dvd (P := 168) ⟨56, rfl⟩, hm]
    have hm7 : (m * m) % 7 = 1 := by rw [mod_eq_mod_of_dvd (P := 168) ⟨24, rfl⟩, hm]
    have h2 : m % 2 = 1 := by
      have hd : ∀ r < 2, (r * r) % 2 = 1 → r = 1 := by decide
      exact hd (m % 2) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm2)
    have h3 : m % 3 = 1 ∨ m % 3 = 2 := by
      have hd : ∀ r < 3, (r * r) % 3 = 1 → r = 1 ∨ r = 2 := by decide
      exact hd (m % 3) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm3)
    have h7 : m % 7 = 1 ∨ m % 7 = 6 := by
      have hd : ∀ r < 7, (r * r) % 7 = 1 → r = 1 ∨ r = 6 := by decide
      exact hd (m % 7) (Nat.mod_lt m (by omega)) (by rw [← Nat.mul_mod]; exact hm7)
    have hmod : m % 42 = 1 ∨ m % 42 = 13 ∨ m % 42 = 29 ∨ m % 42 = 41 := by omega
    rcases hmod with h | h | h | h
    · left; exact ⟨-((m / 42 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨-((m / 42 : ℕ) : ℤ), Or.inr (by omega)⟩
    · right; exact ⟨((m / 42 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩
    · left; exact ⟨((m / 42 + 1 : ℕ) : ℤ), Or.inl (by omega)⟩

/-! ### All 7 forward identities via the Frobenius carry lemma -/

lemma forward_6_8 : fSeries 6 = fSeries 8 * fSeries 24 := by
  rw [fSeries_6_eq, fSeries_8_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry (c := fun _ => 1) fun d _ => ?_
  have hdec : ∀ r < 12,
      jacobiMu 1 3 r + 1 + (if r % 2 = 0 then 1 else 0) = jacobiMu 4 8 r + 2 * 1 := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [jacobiMu_mod (u := 1) (v := 3) (P := 12) ⟨3, rfl⟩,
      jacobiMu_mod (u := 4) (v := 8) (P := 12) ⟨1, rfl⟩,
      mod_eq_mod_of_dvd (P := 12) (k := 2) ⟨6, rfl⟩]
  exact hdec (d % 12) (Nat.mod_lt d (by omega))

lemma forward_8_12 : fSeries 8 = fSeries 12 * fSeries 24 := by
  rw [fSeries_8_eq, fSeries_12_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry (c := fun d => if d % 2 = 0 then 1 else 0) fun d _ => ?_
  have hdec : ∀ r < 12,
      jacobiMu 2 4 r + 1 + (if r % 2 = 0 then (if (r / 2) % 2 = 0 then 1 else 0) else 0) =
      jacobiMu 1 3 r + 2 * (if r % 2 = 0 then 1 else 0) := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [jacobiMu_mod (u := 2) (v := 4) (P := 12) ⟨2, rfl⟩,
      jacobiMu_mod (u := 1) (v := 3) (P := 12) ⟨3, rfl⟩,
      half_mod_eq_of_dvd (P := 12) (k := 2) ⟨3, rfl⟩,
      mod_eq_mod_of_dvd (P := 12) (k := 2) ⟨6, rfl⟩]
  exact hdec (d % 12) (Nat.mod_lt d (by omega))

lemma forward_12_24 : fSeries 12 = fSeries 24 * fSeries 24 := by
  rw [fSeries_12_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry (c := fun _ => 1) fun d _ => ?_
  have hdec : ∀ r < 6,
      1 + 1 + (if r % 2 = 0 then 1 else 0) = jacobiMu 2 4 r + 2 * 1 := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [jacobiMu_mod (u := 2) (v := 4) (P := 6) ⟨1, rfl⟩,
      mod_eq_mod_of_dvd (P := 6) (k := 2) ⟨3, rfl⟩]
  exact hdec (d % 6) (Nat.mod_lt d (by omega))

lemma forward_15_40 : fSeries 15 = fSeries 40 * fSeries 24 := by
  rw [fSeries_15_eq, fSeries_40_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry
    (c := fun d => if d % 10 = 1 ∨ d % 10 = 9 then 0 else 1) fun d _ => ?_
  have hdec : ∀ r < 20,
      jacobiMu 2 3 r + 1 + (if r % 2 = 0 then (if (r / 2) % 10 = 1 ∨ (r / 2) % 10 = 9 then 0 else 1) else 0) =
      quintMu 10 1 r + 2 * (if r % 10 = 1 ∨ r % 10 = 9 then 0 else 1) := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [jacobiMu_mod (u := 2) (v := 3) (P := 20) ⟨4, rfl⟩,
      quintMu_mod (A := 10) (B := 1) (P := 20) ⟨1, rfl⟩,
      mod_eq_mod_of_dvd (P := 20) (k := 10) (d := d) ⟨2, rfl⟩,
      mod_eq_mod_of_dvd (P := 20) (k := 2) (d := d) ⟨10, rfl⟩,
      half_mod_eq_of_dvd (P := 20) (k := 10) (d := d) ⟨1, rfl⟩]
  exact hdec (d % 20) (Nat.mod_lt d (by omega))

lemma forward_16_48 : fSeries 16 = fSeries 48 * fSeries 24 := by
  rw [fSeries_16_eq, fSeries_48_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry
    (c := fun d => if d % 8 = 3 ∨ d % 8 = 5 then 0 else 1) fun d _ => ?_
  have hdec : ∀ r < 16,
      quintMu 8 1 r + 1 + (if r % 2 = 0 then (if (r / 2) % 8 = 3 ∨ (r / 2) % 8 = 5 then 0 else 1) else 0) =
      jacobiMu 3 5 r + 2 * (if r % 8 = 3 ∨ r % 8 = 5 then 0 else 1) := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [quintMu_mod (A := 8) (B := 1) (P := 16) ⟨1, rfl⟩,
      jacobiMu_mod (u := 3) (v := 5) (P := 16) ⟨2, rfl⟩,
      mod_eq_mod_of_dvd (P := 16) (k := 8) (d := d) ⟨2, rfl⟩,
      mod_eq_mod_of_dvd (P := 16) (k := 2) (d := d) ⟨8, rfl⟩,
      half_mod_eq_of_dvd (P := 16) (k := 8) (d := d) ⟨1, rfl⟩]
  exact hdec (d % 16) (Nat.mod_lt d (by omega))

lemma forward_20_120 : fSeries 20 = fSeries 120 * fSeries 24 := by
  rw [fSeries_20_eq, fSeries_120_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry (c := fun _ => 1) fun d _ => ?_
  have hdec : ∀ r < 10,
      quintMu 5 1 r + 1 + (if r % 2 = 0 then 1 else 0) = jacobiMu 4 6 r + 2 * 1 := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [quintMu_mod (A := 5) (B := 1) (P := 10) ⟨1, rfl⟩,
      jacobiMu_mod (u := 4) (v := 6) (P := 10) ⟨1, rfl⟩,
      mod_eq_mod_of_dvd (P := 10) (k := 2) (d := d) ⟨5, rfl⟩]
  exact hdec (d % 10) (Nat.mod_lt d (by omega))

lemma forward_21_168 : fSeries 21 = fSeries 168 * fSeries 24 := by
  rw [fSeries_21_eq, fSeries_168_eq, ← prodInfPow_one_eq_fSeries_24, prodInfPow_mul]
  symm
  refine prodInfPow_eq_of_carry
    (c := fun d => if d % 14 = 3 ∨ d % 14 = 11 then 0 else 1) fun d _ => ?_
  have hdec : ∀ r < 28,
      quintMu 7 1 r + 1 + (if r % 2 = 0 then (if (r / 2) % 14 = 3 ∨ (r / 2) % 14 = 11 then 0 else 1) else 0) =
      quintMu 14 3 r + 2 * (if r % 14 = 3 ∨ r % 14 = 11 then 0 else 1) := by decide
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [quintMu_mod (A := 7) (B := 1) (P := 28) ⟨2, rfl⟩,
      quintMu_mod (A := 14) (B := 3) (P := 28) ⟨1, rfl⟩,
      mod_eq_mod_of_dvd (P := 28) (k := 14) (d := d) ⟨2, rfl⟩,
      mod_eq_mod_of_dvd (P := 28) (k := 2) (d := d) ⟨14, rfl⟩,
      half_mod_eq_of_dvd (P := 28) (k := 14) (d := d) ⟨1, rfl⟩]
  exact hdec (d % 28) (Nat.mod_lt d (by omega))

theorem main_proof :
    ∀ a b : ℕ, 0 < a → 0 < b →
      (ParityIdentity a b ↔
        (a, b) ∈ ({(6, 8), (8, 12), (12, 24), (15, 40), (16, 48), (20, 120), (21, 168)} :
          Finset (ℕ × ℕ))) := by
  intro a b ha hb
  rw [parityIdentity_iff_fSeries_eq]
  constructor
  · exact converse_seven_pairs ha hb
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact forward_6_8
    · exact forward_8_12
    · exact forward_12_24
    · exact forward_15_40
    · exact forward_16_48
    · exact forward_20_120
    · exact forward_21_168

end ProofOeisA328537

theorem OMA.solution : type_of% @OMA.S_oeis_a328537.main :=
  ProofOeisA328537.main_proof
