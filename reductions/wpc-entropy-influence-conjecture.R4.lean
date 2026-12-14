import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: super-quadratic tail and balanced-collapse reduction (R4)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to two components:
* `H1`: Unconditional super-quadratic surprisal tail bound
  `∑_{S ≠ ∅} f̂(S)² max(0, log₂(1 / f̂(S)²) - 6 |S|²) ≤ C₁ · I(f)`
  (which we prove unconditionally in `R4.H1` via pure `(6, 2)` Bonami decoupling and dyadic
  pooling, simultaneously establishing Level-2 `L_{3/2}` and Level-2 FEI).
* `H2`: Quadratic-band entropy bound restricted to **balanced** Boolean functions (`f̂(∅) = 0`)
  with total influence `I(f) ≤ 5/2`:
  `∑_{S ≠ ∅} f̂(S)² min(log₂(1 / f̂(S)²), 6 |S|²) ≤ C₂`.

## Proof outline
1. Combining `H1` and `H2` on any balanced Boolean function `F` (`F̂(∅) = 0`) with `I(F) ≤ 5/2`
   gives `H(F) ≤ (5/2) · max(0, C₁) + max(0, C₂) =: C₀`, via the exact pointwise identity
   `max 0 (a - b) + min a b = a`.
2. **Balanced Collapse Lemma (`I(g) ≥ 1`):** Replacing `g` by `!g` if necessary so `0 ≤ ĝ(∅)`,
   choosing `k ≥ 1` with `I(g) ≤ 2^k ≤ 2 · I(g)`, gating `g` on `k` extra bits (`gate k g`),
   and XORing with one fresh bit `x₀` (`balance (gate k g)`) produces a Boolean function `F`
   satisfying:
   - `F̂(∅) = 0` (exact balance),
   - `I(F) = 1 + 2^{-k} I(g) + (k / 2^k)(1 - ĝ(∅)) ≤ 5/2`,
   - `H(F) ≥ 2^{-k} (H(g) - 1)`.
   Hence `H(g) ≤ 2^k C₀ + 1 ≤ (2 C₀ + 1) · I(g)`.
3. **Tensor-doubling (`0 < I(g) < 1`):** Iterating `xorDouble g (x, y) = xor (g x) (g y)` multiplies
   both `H` and `I` by `2^r` until `2^r I(g) ≥ 1`, extending `H(g) ≤ (2 C₀ + 1) · I(g)` to all
   nonconstant `g` (while `I(g) = 0` gives `H(g) = 0` by Parseval).
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R4

open OMA.S_wpc_entropy_influence_conjecture

/-- Super-quadratic surprisal tail bound: the Fourier entropy beyond `6 |S|²` is bounded linearly
by total influence `I(f)` for every Boolean function `f`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S : Finset (Fin n),
      (if S = ∅ then (0 : ℝ)
       else fourier f S ^ 2 *
         max 0 (Real.logb 2 (1 / fourier f S ^ 2) - 6 * (S.card : ℝ) ^ 2))
    ≤ C₁ * totalInfluence f

/-- Balanced low-influence quadratic-band bound: every balanced Boolean function (`f̂(∅) = 0`)
with total influence `I(f) ≤ 5/2` has its quadratic-band spectral entropy bounded by a universal
constant `C₂`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    fourier f ∅ = 0 → totalInfluence f ≤ (5 / 2 : ℝ) →
    ∑ S : Finset (Fin n),
      (if S = ∅ then (0 : ℝ)
       else fourier f S ^ 2 *
         min (Real.logb 2 (1 / fourier f S ^ 2)) (6 * (S.card : ℝ) ^ 2))
    ≤ C₂

section Helpers

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

private lemma sgn_false : sgn false = 1 := rfl

private lemma sum_prod_sgn {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, ∏ i ∈ S, sgn (x i)) = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  have hprod :
      (∑ x : Fin n → Bool, ∏ i ∈ S, sgn (x i)) =
      ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then sgn b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i
    simp
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [if_neg hS]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀, sgn]

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have h1 :
      ∑ S : Finset (Fin n), fourier f S ^ 2 =
      (1 / (2 : ℝ) ^ n) ^ 2 *
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          sgn (f x) * sgn (f y) * ∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    simp_rw [OMA.S_wpc_entropy_influence_conjecture.fourier, mul_pow, ← Finset.mul_sum]
    congr 1
    have hsq : ∀ S : Finset (Fin n),
        (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) ^ 2 =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          sgn (f x) * sgn (f y) * ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
      intro S
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [h1]
  have hinner : ∀ x y : Fin n → Bool,
      (∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i))) =
      if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    have hfact :
        (∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i))) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_const_one, mul_one]
    rw [hfact]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      simp_rw [sgn_sq]
      norm_num
    · rw [if_neg hxy]
      have hne : ∃ i, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
  simp_rw [hinner]
  have hdiag :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * (if x = y then (2 : ℝ) ^ n else 0)) =
      ((2 : ℝ) ^ n) ^ 2 := by
    have hstep : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, sgn (f x) * sgn (f y) * (if x = y then (2 : ℝ) ^ n else 0)) =
        (2 : ℝ) ^ n := by
      intro x
      have : ∀ y : Fin n → Bool,
          sgn (f x) * sgn (f y) * (if x = y then (2 : ℝ) ^ n else 0) =
          if y = x then (2 : ℝ) ^ n else 0 := by
        intro y
        by_cases hyx : y = x
        · subst hyx
          simp [sgn_sq]
        · have hxy : x ≠ y := Ne.symm hyx
          simp [hyx, hxy]
      simp_rw [this]
      simp
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, sq]
    push_cast
    rfl
  rw [hdiag]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

private lemma fourier_sq_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S ^ 2 ≤ 1 := by
  calc fourier f S ^ 2
      ≤ ∑ T : Finset (Fin n), fourier f T ^ 2 :=
        Finset.single_le_sum (fun T _ => sq_nonneg _) (Finset.mem_univ S)
    _ = 1 := parseval f

private lemma entropy_term_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * Real.logb 2 (1 / p) := by
  by_cases h0 : p = 0
  · simp [h0]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have h1 : 1 ≤ 1 / p := (one_le_div hpos).mpr hp1
    exact mul_nonneg hp0 (Real.logb_nonneg (by norm_num) h1)

private lemma entropy_term_le_one {p : ℝ} (hp0 : 0 ≤ p) :
    p * Real.logb 2 (1 / p) ≤ 1 := by
  by_cases h0 : p = 0
  · simp [h0]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hsqpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
    have hlog : Real.log (1 / p) ≤ 2 * (1 / Real.sqrt p - 1) := by
      have h1 : 1 / p = (1 / Real.sqrt p) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hp0]
      rw [h1, Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsqpos)
      push_cast
      linarith
    have hmul : p * Real.log (1 / p) ≤ 1 / 2 := by
      have h3 : p * Real.log (1 / p) ≤ p * (2 * (1 / Real.sqrt p - 1)) :=
        mul_le_mul_of_nonneg_left hlog hp0
      have h4 : p * (2 * (1 / Real.sqrt p - 1)) = 2 * Real.sqrt p * (1 - Real.sqrt p) := by
        have hsq : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
        field_simp [ne_of_gt hsqpos]
        nlinarith [hsq]
      have h5 : 2 * Real.sqrt p * (1 - Real.sqrt p) ≤ 1 / 2 := by
        nlinarith [sq_nonneg (2 * Real.sqrt p - 1)]
      linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [Real.logb, ← mul_div_assoc]
    rw [div_le_one (by linarith)]
    linarith

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma spectralEntropy_eq_zero_of_totalInfluence_eq_zero {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hI : totalInfluence f = 0) :
    spectralEntropy f = 0 := by
  have hall : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
    intro S hS
    have hterm : (S.card : ℝ) * fourier f S ^ 2 = 0 := by
      have hle : (S.card : ℝ) * fourier f S ^ 2 ≤ totalInfluence f :=
        Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (Finset.mem_univ S)
      have hge : 0 ≤ (S.card : ℝ) * fourier f S ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    have hcard : (S.card : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    have hsq : fourier f S ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hcard
    exact sq_eq_zero_iff.mp hsq
  have h0sq : fourier f ∅ ^ 2 = 1 := by
    have hp := parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
    have hrest : ∑ S ∈ Finset.univ.erase ∅, fourier f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [hall S (Finset.ne_of_mem_erase hS)]
      norm_num
    linarith
  unfold spectralEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hrest : ∑ S ∈ Finset.univ.erase ∅,
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hall S (Finset.ne_of_mem_erase hS)]
    simp
  rw [h0sq, hrest]
  simp

/-! ### Negation preserves Fourier squares, entropy, and total influence -/

private lemma fourier_not {n : ℕ} (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier (fun x => !(g x)) S = -fourier g S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  simp_rw [sgn_not, neg_mul, Finset.sum_neg_distrib, mul_neg]

private lemma spectralEntropy_not {n : ℕ} (g : (Fin n → Bool) → Bool) :
    spectralEntropy (fun x => !(g x)) = spectralEntropy g := by
  unfold spectralEntropy
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_not, neg_sq]

private lemma totalInfluence_not {n : ℕ} (g : (Fin n → Bool) → Bool) :
    totalInfluence (fun x => !(g x)) = totalInfluence g := by
  unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_not, neg_sq]

/-! ### Coordinate splitting `Fin (k + n)` ≃ `Fin k ⊕ Fin n` -/

private def splitFun {k n : ℕ} :
    (Fin (k + n) → Bool) ≃ ((Fin k → Bool) × (Fin n → Bool)) where
  toFun z := (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd k j))
  invFun p := Fin.addCases p.1 p.2
  left_inv z := by
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp
    · simp
  right_inv p := by
    ext i <;> simp

private noncomputable def splitSet {k n : ℕ} :
    (Finset (Fin k) × Finset (Fin n)) ≃ Finset (Fin (k + n)) where
  toFun p := p.1.map (Fin.castAddEmb n) ∪ p.2.map (Fin.natAddEmb k)
  invFun S :=
    (S.preimage (Fin.castAddEmb n) (Fin.castAddEmb n).injective.injOn,
     S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
  left_inv p := by
    rcases p with ⟨A, B⟩
    ext i
    · simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
        Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · have : a = i := Fin.castAdd_injective k n h
          rwa [← this]
        · exfalso
          have h1 := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
          omega
      · intro hi
        exact Or.inl ⟨i, hi, rfl⟩
    · simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
        Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · exfalso
          have h1 := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
          omega
        · have : b = i := Fin.natAdd_injective n k h
          rwa [← this]
      · intro hi
        exact Or.inr ⟨i, hi, rfl⟩
  right_inv S := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, Fin.castAddEmb_apply,
        Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · have : a = i := Fin.castAdd_injective k n h
          rwa [← this]
        · exfalso
          have h1 := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
          omega
      · intro hi
        exact Or.inl ⟨i, hi, rfl⟩
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, Fin.castAddEmb_apply,
        Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · exfalso
          have h1 := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
          omega
        · have : b = j := Fin.natAdd_injective n k h
          rwa [← this]
      · intro hj
        exact Or.inr ⟨j, hj, rfl⟩

private lemma splitSet_disjoint {k n : ℕ} (A : Finset (Fin k)) (B : Finset (Fin n)) :
    Disjoint (A.map (Fin.castAddEmb n)) (B.map (Fin.natAddEmb k)) := by
  rw [Finset.disjoint_left]
  intro idx hA hB
  rcases Finset.mem_map.mp hA with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hB with ⟨b, _, h⟩
  have h1 := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at h1
  omega

private lemma splitSet_card {k n : ℕ} (A : Finset (Fin k)) (B : Finset (Fin n)) :
    (splitSet (A, B)).card = A.card + B.card := by
  simp [splitSet, Finset.card_union_of_disjoint (splitSet_disjoint A B)]

private lemma prod_splitSet {k n : ℕ} (A : Finset (Fin k)) (B : Finset (Fin n))
    (x : Fin k → Bool) (y : Fin n → Bool) :
    (∏ idx ∈ splitSet (A, B), sgn (Fin.addCases x y idx)) =
    (∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)) := by
  change (∏ idx ∈ A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k), sgn (Fin.addCases x y idx)) = _
  rw [Finset.prod_union (splitSet_disjoint A B), Finset.prod_map, Finset.prod_map]
  simp [Fin.castAddEmb_apply, Fin.natAddEmb_apply]

/-! ### Balanced bit-flip `balance f (x₀, y) = xor x₀ (f y)` -/

private def balance {m : ℕ} (f : (Fin m → Bool) → Bool) : (Fin (1 + m) → Bool) → Bool :=
  fun z => xor (z (Fin.castAdd m 0)) (f (fun j => z (Fin.natAdd 1 j)))

private lemma fourier_balance {m : ℕ} (f : (Fin m → Bool) → Bool)
    (A : Finset (Fin 1)) (B : Finset (Fin m)) :
    fourier (balance f) (splitSet (A, B)) =
    if A = {0} then fourier f B else 0 := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [← Equiv.sum_comp splitFun.symm]
  simp_rw [splitFun, Equiv.coe_fn_symm_mk]
  have hterm : ∀ p : (Fin 1 → Bool) × (Fin m → Bool),
      sgn (balance f (Fin.addCases p.1 p.2)) *
        (∏ idx ∈ splitSet (A, B), sgn (Fin.addCases p.1 p.2 idx)) =
      (sgn (p.1 0) * ∏ i ∈ A, sgn (p.1 i)) * (sgn (f p.2) * ∏ j ∈ B, sgn (p.2 j)) := by
    intro ⟨x, y⟩
    have hbal : balance f (Fin.addCases x y) = xor (x 0) (f y) := by
      simp [balance]
    rw [hbal, sgn_xor, prod_splitSet]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hA : (∑ x : Fin 1 → Bool, sgn (x 0) * ∏ i ∈ A, sgn (x i)) =
      if A = {0} then 2 else 0 := by
    have h0 : A = ∅ ∨ A = {0} := by
      by_cases hmem : (0 : Fin 1) ∈ A
      · right
        ext i
        rw [Fin.eq_zero i]
        simp [hmem]
      · left
        ext i
        rw [Fin.eq_zero i]
        simp [hmem]
    rcases h0 with rfl | rfl
    · have hne : (∅ : Finset (Fin 1)) ≠ {0} := by simp
      rw [if_neg hne]
      have : ∑ x : Fin 1 → Bool, sgn (x 0) * 1 = ∑ b : Bool, sgn b := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
        simp
      simpa [sgn] using this
    · rw [if_pos rfl]
      have : ∑ x : Fin 1 → Bool, sgn (x 0) * sgn (x 0) = ∑ _ : Bool, (1 : ℝ) := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
        simp [sgn_sq]
      simpa using this
  rw [hA]
  split_ifs with hA0
  · rw [pow_add, pow_one]
    ring
  · ring

private lemma fourier_balance_empty {m : ℕ} (f : (Fin m → Bool) → Bool) :
    fourier (balance f) ∅ = 0 := by
  have hempty : (∅ : Finset (Fin (1 + m))) = splitSet (∅, ∅) := by
    simp [splitSet]
  rw [hempty, fourier_balance]
  simp

private lemma spectralEntropy_balance {m : ℕ} (f : (Fin m → Bool) → Bool) :
    spectralEntropy (balance f) = spectralEntropy f := by
  conv_lhs => unfold spectralEntropy
  rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type]
  have hsum : ∀ A : Finset (Fin 1),
      (∑ B : Finset (Fin m),
        fourier (balance f) (splitSet (A, B)) ^ 2 *
          Real.logb 2 (1 / fourier (balance f) (splitSet (A, B)) ^ 2)) =
      if A = {0} then spectralEntropy f else 0 := by
    intro A
    simp_rw [fourier_balance]
    split_ifs with hA
    · rfl
    · simp
  simp_rw [hsum]
  simp

private lemma totalInfluence_balance {m : ℕ} (f : (Fin m → Bool) → Bool) :
    totalInfluence (balance f) = 1 + totalInfluence f := by
  conv_lhs => unfold totalInfluence
  rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type]
  have hsum : ∀ A : Finset (Fin 1),
      (∑ B : Finset (Fin m),
        ((splitSet (A, B)).card : ℝ) * fourier (balance f) (splitSet (A, B)) ^ 2) =
      if A = {0} then 1 + totalInfluence f else 0 := by
    intro A
    simp_rw [fourier_balance, splitSet_card]
    split_ifs with hA
    · subst hA
      simp only [Finset.card_singleton, Nat.cast_add, Nat.cast_one]
      simp_rw [add_mul, one_mul]
      rw [Finset.sum_add_distrib, parseval f]
      rfl
    · simp
  simp_rw [hsum]
  simp

/-! ### `k`-bit gating `gate k g` -/

private def gate (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool) : (Fin (k + n) → Bool) → Bool :=
  fun z => if ∀ i : Fin k, z (Fin.castAdd n i) = false then g (fun j => z (Fin.natAdd k j)) else false

private lemma sgn_gate (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool)
    (x : Fin k → Bool) (y : Fin n → Bool) :
    sgn (gate k g (Fin.addCases x y)) =
    1 + (if x = fun _ => false then sgn (g y) - 1 else 0) := by
  unfold gate
  have hx : (∀ i : Fin k, Fin.addCases x y (Fin.castAdd n i) = false) ↔ x = fun _ => false := by
    simp [funext_iff]
  have hy : (fun j => Fin.addCases x y (Fin.natAdd k j)) = y := by
    funext j; simp
  split_ifs with h1 h2 h3
  · rw [hy]; ring
  · exact absurd (hx.mp h1) h2
  · exact absurd (hx.mpr h3) h1
  · simp [sgn]

private lemma fourier_gate (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool)
    (A : Finset (Fin k)) (B : Finset (Fin n)) :
    fourier (gate k g) (splitSet (A, B)) =
    (if A = ∅ ∧ B = ∅ then 1 else 0) +
      (1 / (2 : ℝ) ^ k) * (fourier g B - if B = ∅ then 1 else 0) := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [← Equiv.sum_comp splitFun.symm]
  simp_rw [splitFun, Equiv.coe_fn_symm_mk, sgn_gate, prod_splitSet]
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ x : Fin k → Bool, ∑ y : Fin n → Bool,
        (1 + if x = fun _ => false then sgn (g y) - 1 else 0) *
          ((∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)))) =
      (∑ x : Fin k → Bool, ∏ i ∈ A, sgn (x i)) * (∑ y : Fin n → Bool, ∏ j ∈ B, sgn (y j)) +
      (∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j)) := by
    have h1 : ∀ x : Fin k → Bool,
        (∑ y : Fin n → Bool,
          (1 + if x = fun _ => false then sgn (g y) - 1 else 0) *
            ((∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)))) =
        (∏ i ∈ A, sgn (x i)) * (∑ y : Fin n → Bool, ∏ j ∈ B, sgn (y j)) +
        (if x = fun _ => false then
          ∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j) else 0) := by
      intro x
      split_ifs with hx
      · subst hx
        have hpA : (∏ i ∈ A, sgn false) = 1 := by simp [sgn]
        rw [hpA, one_mul]
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      · simp_rw [add_zero, one_mul, Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rw [hsplit, sum_prod_sgn A, sum_prod_sgn B]
  have hsub :
      (∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j)) =
      (∑ y : Fin n → Bool, sgn (g y) * ∏ j ∈ B, sgn (y j)) -
        (if B = ∅ then (2 : ℝ) ^ n else 0) := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sum_prod_sgn B]
  rw [hsub]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hA, hB, pow_add] <;> field_simp [h2k, h2n]

private lemma sum_card_powerset (k : ℕ) :
    (∑ A : Finset (Fin k), (A.card : ℝ)) = (k : ℝ) * (2 : ℝ) ^ k / 2 := by
  have hpair :
      2 * (∑ A : Finset (Fin k), (A.card : ℝ)) =
      ∑ A : Finset (Fin k), ((A.card : ℝ) + ((Finset.univ \ A).card : ℝ)) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    let complEquiv : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := fun A => Finset.univ \ A
        invFun := fun A => Finset.univ \ A
        left_inv := fun A => by ext i; simp
        right_inv := fun A => by ext i; simp }
    refine Fintype.sum_equiv complEquiv _ _ fun A => ?_
    have hinv : Finset.univ \ complEquiv A = A := complEquiv.left_inv A
    rw [hinv]
  have hconst : ∀ A : Finset (Fin k), (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = (k : ℝ) := by
    intro A
    have hdisj : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
    have hunion : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hcard : A.card + (Finset.univ \ A).card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  simp_rw [hconst] at hpair
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hpair
  push_cast at hpair
  linarith

private lemma totalInfluence_gate (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool) :
    totalInfluence (gate k g) =
    (1 / (2 : ℝ) ^ k) * totalInfluence g + ((k : ℝ) / (2 : ℝ) ^ k) * (1 - fourier g ∅) := by
  conv_lhs => unfold totalInfluence
  rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hB0 :
      (∑ A : Finset (Fin k),
        ((splitSet (A, (∅ : Finset (Fin n)))).card : ℝ) *
          fourier (gate k g) (splitSet (A, (∅ : Finset (Fin n)))) ^ 2) =
      ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * (1 - fourier g ∅) ^ 2 := by
    have hterm : ∀ A : Finset (Fin k),
        ((splitSet (A, (∅ : Finset (Fin n)))).card : ℝ) *
          fourier (gate k g) (splitSet (A, (∅ : Finset (Fin n)))) ^ 2 =
        (A.card : ℝ) * ((1 / (2 : ℝ) ^ k) ^ 2 * (1 - fourier g ∅) ^ 2) := by
      intro A
      rw [splitSet_card, Finset.card_empty, add_zero, fourier_gate]
      by_cases hA : A = ∅
      · subst hA; simp
      · simp only [hA, false_and, ↓reduceIte, zero_add]
        ring
    simp_rw [hterm, ← Finset.sum_mul, sum_card_powerset, pow_succ]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
  have hBne :
      (∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), ∑ A : Finset (Fin k),
        ((splitSet (A, B)).card : ℝ) * fourier (gate k g) (splitSet (A, B)) ^ 2) =
      (1 / (2 : ℝ) ^ k) * totalInfluence g +
        ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * (1 - fourier g ∅ ^ 2) := by
    have hinner : ∀ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (∑ A : Finset (Fin k),
          ((splitSet (A, B)).card : ℝ) * fourier (gate k g) (splitSet (A, B)) ^ 2) =
        (1 / (2 : ℝ) ^ k) * ((B.card : ℝ) * fourier g B ^ 2) +
          ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * fourier g B ^ 2 := by
      intro B hB
      have hBne0 : B ≠ ∅ := Finset.ne_of_mem_erase hB
      have hterm : ∀ A : Finset (Fin k),
          ((splitSet (A, B)).card : ℝ) * fourier (gate k g) (splitSet (A, B)) ^ 2 =
          ((A.card : ℝ) + (B.card : ℝ)) * ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) := by
        intro A
        rw [splitSet_card, Nat.cast_add, fourier_gate]
        simp only [hBne0, and_false, ↓reduceIte, zero_add, sub_zero]
        ring
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, sum_card_powerset,
        Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        pow_succ]
      push_cast
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hI : ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), (B.card : ℝ) * fourier g B ^ 2 =
        totalInfluence g := by
      unfold totalInfluence
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      simp
    have hVar : ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier g B ^ 2 =
        1 - fourier g ∅ ^ 2 := by
      have hp := parseval g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
      linarith
    rw [hI, hVar]
  rw [hB0, hBne, pow_succ]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]
  ring

private lemma spectralEntropy_gate_ge (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool) :
    (1 / (2 : ℝ) ^ k) * (spectralEntropy g - 1) ≤ spectralEntropy (gate k g) := by
  unfold spectralEntropy
  conv_rhs =>
    rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hB0_nn : 0 ≤ ∑ A : Finset (Fin k),
      fourier (gate k g) (splitSet (A, ∅)) ^ 2 *
        Real.logb 2 (1 / fourier (gate k g) (splitSet (A, ∅)) ^ 2) :=
    Finset.sum_nonneg fun A _ =>
      entropy_term_nonneg (sq_nonneg _) (fourier_sq_le_one (gate k g) _)
  have hBne_ge :
      (1 / (2 : ℝ) ^ k) * (∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) ≤
      ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), ∑ A : Finset (Fin k),
        fourier (gate k g) (splitSet (A, B)) ^ 2 *
          Real.logb 2 (1 / fourier (gate k g) (splitSet (A, B)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B hB => ?_
    have hBne0 : B ≠ ∅ := Finset.ne_of_mem_erase hB
    have hterm : ∀ A : Finset (Fin k),
        fourier (gate k g) (splitSet (A, B)) ^ 2 *
          Real.logb 2 (1 / fourier (gate k g) (splitSet (A, B)) ^ 2) =
        ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) *
          Real.logb 2 (1 / ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2)) := by
      intro A
      rw [fourier_gate]
      simp only [hBne0, and_false, ↓reduceIte, zero_add, sub_zero, mul_pow]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    by_cases hg0 : fourier g B = 0
    · simp [hg0]
    · have hpos : 0 < fourier g B ^ 2 := sq_pos_of_ne_zero hg0
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlog : Real.logb 2 (1 / fourier g B ^ 2) ≤
          Real.logb 2 (1 / ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2)) := by
        refine Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hpos) ?_
        have hle : (1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2 ≤ fourier g B ^ 2 := by
          have h1 : (1 / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have : 1 / (2 : ℝ) ^ k ≤ 1 := (div_le_one h2k).mpr this
            nlinarith [div_nonneg zero_le_one (le_of_lt h2k)]
          nlinarith
        exact one_div_le_one_div_of_le (by positivity) hle
      have hcoeff : (2 : ℝ) ^ k * ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) =
          (1 / (2 : ℝ) ^ k) * fourier g B ^ 2 := by
        field_simp [ne_of_gt h2k]
      rw [← mul_assoc, ← mul_assoc, hcoeff]
      exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (by positivity) (sq_nonneg _))
  have hrem :
      (∑ B : Finset (Fin n), fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) - 1 ≤
      ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have h0le := entropy_term_le_one (sq_nonneg (fourier g ∅))
    linarith
  have hmul : (1 / (2 : ℝ) ^ k) *
      ((∑ B : Finset (Fin n), fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) - 1) ≤
      (1 / (2 : ℝ) ^ k) * ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2) :=
    mul_le_mul_of_nonneg_left hrem (by positivity)
  linarith

private lemma nat_le_half_pow_two {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) / (2 : ℝ) ^ k ≤ 1 / 2 := by
  have hnat : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [pow_succ']
      omega
  have hreal : (2 : ℝ) * k ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_div_iff₀ h2k (by norm_num)]
  linarith

private lemma exists_pow_two_bracket {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ x ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero] at hm
    linarith
  | succ m ih =>
    by_cases hx2 : x ≤ 2
    · exact ⟨1, le_rfl, by norm_num; linarith, by norm_num; linarith⟩
    · have hhalf : 1 ≤ x / 2 := by linarith
      have hlt : x / 2 < (m : ℝ) := by
        have hm' : x < (m : ℝ) + 1 := by exact_mod_cast hm
        linarith
      obtain ⟨k, hk1, hlo, hhi⟩ := ih hhalf hlt
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]; linarith
      · rw [pow_succ]; linarith

/-! ### Tensor-doubling `xorDouble g (x, y) = xor (g x) (g y)` -/

private def xorDouble {n : ℕ} (g : (Fin n → Bool) → Bool) : (Fin (n + n) → Bool) → Bool :=
  fun z => xor (g (fun i => z (Fin.castAdd n i))) (g (fun j => z (Fin.natAdd n j)))

private lemma fourier_xorDouble {n : ℕ} (g : (Fin n → Bool) → Bool)
    (A B : Finset (Fin n)) :
    fourier (xorDouble g) (splitSet (A, B)) = fourier g A * fourier g B := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [← Equiv.sum_comp splitFun.symm]
  simp_rw [splitFun, Equiv.coe_fn_symm_mk]
  have hterm : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      sgn (xorDouble g (Fin.addCases p.1 p.2)) *
        (∏ idx ∈ splitSet (A, B), sgn (Fin.addCases p.1 p.2 idx)) =
      (sgn (g p.1) * ∏ i ∈ A, sgn (p.1 i)) * (sgn (g p.2) * ∏ j ∈ B, sgn (p.2 j)) := by
    intro ⟨x, y⟩
    have hx : xorDouble g (Fin.addCases x y) = xor (g x) (g y) := by
      dsimp [xorDouble]
      simp_rw [Fin.addCases_left, Fin.addCases_right]
    rw [hx, sgn_xor, prod_splitSet]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, pow_add]
  ring

private lemma totalInfluence_xorDouble {n : ℕ} (g : (Fin n → Bool) → Bool) :
    totalInfluence (xorDouble g) = 2 * totalInfluence g := by
  conv_lhs => unfold totalInfluence
  rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type]
  simp_rw [splitSet_card, Nat.cast_add, fourier_xorDouble, mul_pow, add_mul,
    Finset.sum_add_distrib]
  have h1 :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n), (A.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
      totalInfluence g := by
    have : ∀ A : Finset (Fin n),
        (∑ B : Finset (Fin n), (A.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
        (A.card : ℝ) * fourier g A ^ 2 := by
      intro A
      simp_rw [← mul_assoc, ← Finset.mul_sum, parseval g, mul_one]
    simp_rw [this]
    rfl
  have h2 :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n), (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
      totalInfluence g := by
    rw [Finset.sum_comm]
    have : ∀ B : Finset (Fin n),
        (∑ A : Finset (Fin n), (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
        (B.card : ℝ) * fourier g B ^ 2 := by
      intro B
      have hrew : ∀ A : Finset (Fin n),
          (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2) =
          fourier g A ^ 2 * ((B.card : ℝ) * fourier g B ^ 2) := fun A => by ring
      simp_rw [hrew, ← Finset.sum_mul, parseval g, one_mul]
    simp_rw [this]
    rfl
  rw [h1, h2]
  ring

private lemma spectralEntropy_xorDouble {n : ℕ} (g : (Fin n → Bool) → Bool) :
    spectralEntropy (xorDouble g) = 2 * spectralEntropy g := by
  conv_lhs => unfold spectralEntropy
  rw [← Equiv.sum_comp splitSet, Fintype.sum_prod_type]
  have hterm : ∀ A B : Finset (Fin n),
      fourier (xorDouble g) (splitSet (A, B)) ^ 2 *
        Real.logb 2 (1 / fourier (xorDouble g) (splitSet (A, B)) ^ 2) =
      (fourier g A ^ 2 * Real.logb 2 (1 / fourier g A ^ 2)) * fourier g B ^ 2 +
      fourier g A ^ 2 * (fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) := by
    intro A B
    rw [fourier_xorDouble, mul_pow]
    by_cases hA : fourier g A = 0
    · simp [hA]
    · by_cases hB : fourier g B = 0
      · simp [hB]
      · have hAp : 0 < fourier g A ^ 2 := sq_pos_of_ne_zero hA
        have hBp : 0 < fourier g B ^ 2 := sq_pos_of_ne_zero hB
        have hdiv : 1 / (fourier g A ^ 2 * fourier g B ^ 2) =
            (1 / fourier g A ^ 2) * (1 / fourier g B ^ 2) := by
          field_simp [ne_of_gt hAp, ne_of_gt hBp]
        rw [hdiv, Real.logb_mul (ne_of_gt (one_div_pos.mpr hAp)) (ne_of_gt (one_div_pos.mpr hBp))]
        ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (fourier g A ^ 2 * Real.logb 2 (1 / fourier g A ^ 2)) * fourier g B ^ 2) =
      spectralEntropy g := by
    simp_rw [← Finset.mul_sum, parseval g, mul_one]
    rfl
  have h2 :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        fourier g A ^ 2 * (fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2))) =
      spectralEntropy g := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, parseval g, one_mul]
    rfl
  rw [h1, h2]
  ring

private lemma fei_from_ge_one {C : ℝ}
    (hge : ∀ (n : ℕ) (g : (Fin n → Bool) → Bool), 1 ≤ totalInfluence g →
      spectralEntropy g ≤ C * totalInfluence g) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → Bool), spectralEntropy g ≤ C * totalInfluence g := by
  have hstep : ∀ (r : ℕ) (n : ℕ) (g : (Fin n → Bool) → Bool),
      1 ≤ (2 : ℝ) ^ r * totalInfluence g → spectralEntropy g ≤ C * totalInfluence g := by
    intro r
    induction r with
    | zero =>
      intro n g hg
      simpa using hge n g (by simpa using hg)
    | succ r ih =>
      intro n g hg
      have h2r : 1 ≤ (2 : ℝ) ^ r * totalInfluence (xorDouble g) := by
        rw [totalInfluence_xorDouble]
        rw [pow_succ] at hg
        linarith
      have hres := ih (n + n) (xorDouble g) h2r
      rw [spectralEntropy_xorDouble, totalInfluence_xorDouble] at hres
      linarith
  intro n g
  have hInn := totalInfluence_nonneg g
  by_cases hI0 : totalInfluence g = 0
  · rw [spectralEntropy_eq_zero_of_totalInfluence_eq_zero g hI0, hI0, mul_zero]
  · have hIpos : 0 < totalInfluence g := lt_of_le_of_ne hInn (Ne.symm hI0)
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / totalInfluence g)
    have hpow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      have : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have h1 : 1 ≤ (2 : ℝ) ^ r * totalInfluence g := by
      have : 1 / totalInfluence g < (2 : ℝ) ^ r := lt_of_lt_of_le hr hpow
      have := (div_lt_iff₀ hIpos).mp this
      linarith
    exact hstep r n g h1

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  rintro ⟨C₁, hTail⟩ ⟨C₂, hBand⟩
  let C₀ : ℝ := (5 / 2 : ℝ) * max 0 C₁ + max 0 C₂
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hBal : ∀ (m : ℕ) (F : (Fin m → Bool) → Bool),
      fourier F ∅ = 0 → totalInfluence F ≤ (5 / 2 : ℝ) → spectralEntropy F ≤ C₀ := by
    intro m F hF0 hFI
    have h1 := hTail m F
    have h2 := hBand m F hF0 hFI
    have hsum : spectralEntropy F =
        (∑ S : Finset (Fin m),
          if S = ∅ then (0 : ℝ)
          else fourier F S ^ 2 *
            max 0 (Real.logb 2 (1 / fourier F S ^ 2) - 6 * (S.card : ℝ) ^ 2)) +
        (∑ S : Finset (Fin m),
          if S = ∅ then (0 : ℝ)
          else fourier F S ^ 2 *
            min (Real.logb 2 (1 / fourier F S ^ 2)) (6 * (S.card : ℝ) ^ 2)) := by
      unfold spectralEntropy
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S = ∅
      · subst hS
        simp [hF0]
      · simp only [hS, ↓reduceIte]
        have hdecomp : ∀ a b : ℝ, max 0 (a - b) + min a b = a := by
          intro a b
          by_cases hab : a ≤ b
          · rw [min_eq_left hab, max_eq_left (by linarith)]
            ring
          · push Not at hab
            rw [min_eq_right (le_of_lt hab), max_eq_right (by linarith)]
            ring
        rw [← mul_add, hdecomp]
    have h1' : C₁ * totalInfluence F ≤ (5 / 2 : ℝ) * max 0 C₁ := by
      calc C₁ * totalInfluence F
          ≤ max 0 C₁ * totalInfluence F :=
            mul_le_mul_of_nonneg_right (le_max_right 0 C₁) (totalInfluence_nonneg F)
        _ ≤ max 0 C₁ * (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hFI (le_max_left 0 C₁)
        _ = (5 / 2 : ℝ) * max 0 C₁ := mul_comm _ _
    have h2' : C₂ ≤ max 0 C₂ := le_max_right 0 C₂
    dsimp [C₀]
    linarith
  refine ⟨2 * C₀ + 1, fei_from_ge_one ?_⟩
  intro n g hIg
  have hWLOG : ∀ h : (Fin n → Bool) → Bool,
      0 ≤ fourier h ∅ → 1 ≤ totalInfluence h →
      spectralEntropy h ≤ (2 * C₀ + 1) * totalInfluence h := by
    intro h hh0 hIh
    obtain ⟨k, hk1, hlo, hhi⟩ := exists_pow_two_bracket hIh
    let F := balance (gate k h)
    have hF0 : fourier F ∅ = 0 := fourier_balance_empty (gate k h)
    have hFI : totalInfluence F ≤ (5 / 2 : ℝ) := by
      dsimp [F]
      rw [totalInfluence_balance, totalInfluence_gate]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hterm1 : (1 / (2 : ℝ) ^ k) * totalInfluence h ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ h2k, mul_one]
        exact hlo
      have hterm2 : ((k : ℝ) / (2 : ℝ) ^ k) * (1 - fourier h ∅) ≤ 1 / 2 := by
        have hk2 := nat_le_half_pow_two hk1
        have h1m : 1 - fourier h ∅ ≤ 1 := by linarith
        have hkn : 0 ≤ (k : ℝ) / (2 : ℝ) ^ k := by positivity
        nlinarith
      linarith
    have hFC : spectralEntropy F ≤ C₀ := hBal (1 + (k + n)) F hF0 hFI
    have hFge : (1 / (2 : ℝ) ^ k) * (spectralEntropy h - 1) ≤ spectralEntropy F := by
      dsimp [F]
      rw [spectralEntropy_balance]
      exact spectralEntropy_gate_ge k h
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hHg : spectralEntropy h - 1 ≤ (2 : ℝ) ^ k * C₀ := by
      have hle : (1 / (2 : ℝ) ^ k) * (spectralEntropy h - 1) ≤ C₀ := le_trans hFge hFC
      rw [one_div, inv_mul_le_iff₀ h2k] at hle
      linarith
    nlinarith
  by_cases hg0 : 0 ≤ fourier g ∅
  · exact hWLOG g hg0 hIg
  · push Not at hg0
    have hnot0 : 0 ≤ fourier (fun x => !(g x)) ∅ := by
      rw [fourier_not]
      linarith
    have hnotI : 1 ≤ totalInfluence (fun x => !(g x)) := by
      rwa [totalInfluence_not]
    have hres := hWLOG (fun x => !(g x)) hnot0 hnotI
    rwa [spectralEntropy_not, totalInfluence_not] at hres

end OMA.R_wpc_entropy_influence_conjecture_R4
