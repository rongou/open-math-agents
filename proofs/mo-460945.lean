import OMAStatements.S_mo_460945

namespace OMA.P_mo_460945

open OMA.S_mo_460945

universe u

/-! ## Section 1: Elementary arithmetic and Witt addition stabilization -/

private lemma prime_not_dvd_factorial {p n : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    ¬ p ∣ Nat.factorial n := by
  induction n with
  | zero =>
    simpa using hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (not_le_of_gt hn)
    · exact ih (Nat.lt_of_succ_lt hn) h2

private lemma prime_dvd_choose_self {p i : ℕ} (hp : Nat.Prime p) (hi0 : 0 < i) (hip : i < p) :
    p ∣ Nat.choose p i := by
  have hfact : Nat.choose p i * (Nat.factorial i * Nat.factorial (p - i)) = Nat.factorial p := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hip)
    linarith
  have hdvd : p ∣ Nat.choose p i * (Nat.factorial i * Nat.factorial (p - i)) := by
    rw [hfact]
    exact Nat.dvd_factorial hp.pos (le_refl p)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact h1
  · exfalso
    rcases hp.dvd_mul.mp h2 with h3 | h4
    · exact prime_not_dvd_factorial hp hip h3
    · exact prime_not_dvd_factorial hp (Nat.sub_lt hp.pos hi0) h4

private lemma factorial_mul_choose_div_prime {p i : ℕ} (hp : Nat.Prime p)
    (hi0 : 0 < i) (hip : i < p) :
    Nat.factorial i * Nat.factorial (p - i) * (Nat.choose p i / p) = Nat.factorial (p - 1) := by
  have hmul : p * (Nat.factorial i * Nat.factorial (p - i) * (Nat.choose p i / p)) =
      p * Nat.factorial (p - 1) := by
    have hd := Nat.mul_div_cancel' (prime_dvd_choose_self hp hi0 hip)
    have hfact := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hip)
    have hp_fact : p * Nat.factorial (p - 1) = Nat.factorial p := by
      cases p with
      | zero => exact absurd hp (Nat.not_prime_zero)
      | succ q => simp [Nat.factorial_succ]
    calc
      p * (Nat.factorial i * Nat.factorial (p - i) * (Nat.choose p i / p))
          = (p * (Nat.choose p i / p)) * Nat.factorial i * Nat.factorial (p - i) := by ring
      _ = Nat.choose p i * Nat.factorial i * Nat.factorial (p - i) := by rw [hd]
      _ = Nat.factorial p := hfact
      _ = p * Nat.factorial (p - 1) := hp_fact.symm
  exact Nat.eq_of_mul_eq_mul_left hp.pos hmul

private lemma choose_add_prime_mod {p t : ℕ} (hp : Nat.Prime p) (ht : t < p)
    {k : Type*} [Field k] [CharP k p] :
    ((Nat.choose (p + t) p : ℕ) : k) = 1 := by
  have h1 : Nat.choose (p + t) p * Nat.factorial p * Nat.factorial t = Nat.factorial (p + t) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p t)
    simpa [Nat.add_sub_cancel_left] using h
  have hprod : ∀ m : ℕ, (∏ j ∈ Finset.range m, (p + 1 + j)) * Nat.factorial p =
      Nat.factorial (p + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← Nat.add_assoc, Nat.factorial_succ]
      calc
        (∏ j ∈ Finset.range m, (p + 1 + j)) * (p + 1 + m) * Nat.factorial p
            = (p + m + 1) * ((∏ j ∈ Finset.range m, (p + 1 + j)) * Nat.factorial p) := by ring
        _ = (p + m + 1) * Nat.factorial (p + m) := by rw [ih]
  have h2 : Nat.choose (p + t) p * Nat.factorial t = ∏ j ∈ Finset.range t, (p + 1 + j) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
    calc
      Nat.choose (p + t) p * Nat.factorial t * Nat.factorial p
          = Nat.choose (p + t) p * Nat.factorial p * Nat.factorial t := by ring
      _ = Nat.factorial (p + t) := h1
      _ = (∏ j ∈ Finset.range t, (p + 1 + j)) * Nat.factorial p := (hprod t).symm
  have hcast : ((Nat.choose (p + t) p : ℕ) : k) * ((Nat.factorial t : ℕ) : k) =
      ((Nat.factorial t : ℕ) : k) := by
    have h2k := congrArg (fun n : ℕ => (n : k)) h2
    push_cast at h2k
    have hprod_k : (∏ j ∈ Finset.range t, ((p : k) + 1 + (j : k))) =
        ((Nat.factorial t : ℕ) : k) := by
      have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
      simp only [hp0, zero_add]
      clear h1 h2 h2k hprod ht
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    rw [h2k, hprod_k]
  have htf_ne : ((Nat.factorial t : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hp ht ((CharP.cast_eq_zero_iff k p _).mp h0)
  exact mul_right_cancel₀ htf_ne (by simpa using hcast)

/-- Universal index type for proving `wittAdd` stabilization at `m = 1` for
principal `p`-nilpotent covectors. -/
private abbrev UnivIdx := Fin 2 ⊕ (Fin 2 × ℕ)

private abbrev UnivPoly := MvPolynomial UnivIdx ℤ

private def InJ (p : ℕ) (P : UnivPoly) : Prop :=
  ∀ d : UnivIdx →₀ ℕ, d (Sum.inl 0) < p → d (Sum.inl 1) < p → MvPolynomial.coeff d P = 0

private def uvDeg (d : UnivIdx →₀ ℕ) : ℕ :=
  d (Sum.inl 0) + d (Sum.inl 1)

private def HasUVDeg (k : ℕ) (P : UnivPoly) : Prop :=
  ∀ d : UnivIdx →₀ ℕ, MvPolynomial.coeff d P ≠ 0 → k ≤ uvDeg d

private lemma InJ_zero (p : ℕ) : InJ p 0 := by
  intro d _ _; simp

private lemma InJ_add {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) (hQ : InJ p Q) :
    InJ p (P + Q) := by
  intro d h0 h1
  rw [MvPolynomial.coeff_add, hP d h0 h1, hQ d h0 h1, add_zero]

private lemma InJ_neg {p : ℕ} {P : UnivPoly} (hP : InJ p P) : InJ p (-P) := by
  intro d h0 h1
  rw [MvPolynomial.coeff_neg, hP d h0 h1, neg_zero]

private lemma InJ_sub {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) (hQ : InJ p Q) :
    InJ p (P - Q) := by
  rw [sub_eq_add_neg]
  exact InJ_add hP (InJ_neg hQ)

private lemma InJ_mul_right {p : ℕ} {P Q : UnivPoly} (hQ : InJ p Q) : InJ p (P * Q) := by
  intro d h0 h1
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have hx0 : x.2 (Sum.inl 0) < p := by
    have hle : x.2 (Sum.inl 0) ≤ d (Sum.inl 0) := by
      rw [← hx, Finsupp.coe_add, Pi.add_apply]
      exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hle h0
  have hx1 : x.2 (Sum.inl 1) < p := by
    have hle : x.2 (Sum.inl 1) ≤ d (Sum.inl 1) := by
      rw [← hx, Finsupp.coe_add, Pi.add_apply]
      exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hle h1
  rw [hQ x.2 hx0 hx1, mul_zero]

private lemma InJ_mul_left {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) : InJ p (P * Q) := by
  rw [mul_comm]
  exact InJ_mul_right hP

private lemma InJ_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → UnivPoly)
    (hf : ∀ i ∈ s, InJ p (f i)) : InJ p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using InJ_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InJ_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma InJ_of_hasUVDeg {p : ℕ} {P : UnivPoly} (hP : HasUVDeg (2 * p - 1) P) :
    InJ p P := by
  intro d h0 h1
  by_contra hne
  have hdeg := hP d hne
  unfold uvDeg at hdeg
  omega

private lemma hasUVDeg_of_InJ {p : ℕ} {P : UnivPoly} (hP : InJ p P) : HasUVDeg p P := by
  intro d hne
  by_contra hlt
  have h0 : d (Sum.inl 0) < p := by unfold uvDeg at hlt; omega
  have h1 : d (Sum.inl 1) < p := by unfold uvDeg at hlt; omega
  exact hne (hP d h0 h1)

private lemma InJ_of_pow_prime_mul {p m : ℕ} (hp : Nat.Prime p) {P : UnivPoly}
    (h : InJ p ((p : UnivPoly) ^ m * P)) : InJ p P := by
  intro d h0 h1
  have hd := h d h0 h1
  have hcast : (p : UnivPoly) ^ m = MvPolynomial.C ((p : ℤ) ^ m) := by
    simp
  rw [hcast, MvPolynomial.coeff_C_mul] at hd
  have hne : ((p : ℤ) ^ m) ≠ 0 := pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)
  exact (mul_eq_zero.mp hd).resolve_left hne

private lemma InJ_X_inl_pow (p : ℕ) (i : Fin 2) :
    InJ p ((MvPolynomial.X (Sum.inl i) : UnivPoly) ^ p) := by
  intro d h0 h1
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso
    have hi : d (Sum.inl i) = p := by
      rw [← heq, Finsupp.single_eq_same]
    fin_cases i <;> simp at hi <;> omega
  · rfl

private lemma hasUVDeg_zero (k : ℕ) : HasUVDeg k 0 := by
  intro d hne
  simp at hne

private lemma hasUVDeg_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {P : UnivPoly}
    (hP : HasUVDeg k₂ P) : HasUVDeg k₁ P :=
  fun d hne => le_trans hk (hP d hne)

private lemma hasUVDeg_add {k : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k P) (hQ : HasUVDeg k Q) : HasUVDeg k (P + Q) := by
  intro d hne
  rw [MvPolynomial.coeff_add] at hne
  by_cases h1 : MvPolynomial.coeff d P = 0
  · rw [h1, zero_add] at hne
    exact hQ d hne
  · exact hP d h1

private lemma hasUVDeg_neg {k : ℕ} {P : UnivPoly} (hP : HasUVDeg k P) : HasUVDeg k (-P) := by
  intro d hne
  rw [MvPolynomial.coeff_neg] at hne
  exact hP d (neg_ne_zero.mp hne)

private lemma hasUVDeg_sub {k : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k P) (hQ : HasUVDeg k Q) : HasUVDeg k (P - Q) := by
  rw [sub_eq_add_neg]
  exact hasUVDeg_add hP (hasUVDeg_neg hQ)

private lemma hasUVDeg_mul {k₁ k₂ : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k₁ P) (hQ : HasUVDeg k₂ Q) : HasUVDeg (k₁ + k₂) (P * Q) := by
  intro d hne
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hx
  have h1 : MvPolynomial.coeff x.1 P ≠ 0 := left_ne_zero_of_mul hterm
  have h2 : MvPolynomial.coeff x.2 Q ≠ 0 := right_ne_zero_of_mul hterm
  have hd1 := hP x.1 h1
  have hd2 := hQ x.2 h2
  have hadd : uvDeg d = uvDeg x.1 + uvDeg x.2 := by
    unfold uvDeg
    rw [← hx, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]
    omega
  omega

private lemma hasUVDeg_pow {k : ℕ} {P : UnivPoly} (hP : HasUVDeg k P) (n : ℕ) :
    HasUVDeg (n * k) (P ^ n) := by
  induction n with
  | zero =>
    intro d _
    simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasUVDeg_mul ih hP

private lemma hasUVDeg_C_mul {k : ℕ} (c : ℤ) {P : UnivPoly} (hP : HasUVDeg k P) :
    HasUVDeg k (MvPolynomial.C c * P) := by
  intro d hne
  rw [MvPolynomial.coeff_C_mul] at hne
  exact hP d (right_ne_zero_of_mul hne)

private lemma hasUVDeg_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → UnivPoly)
    (hf : ∀ i ∈ s, HasUVDeg k (f i)) : HasUVDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasUVDeg_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasUVDeg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private noncomputable def univSub (v : Fin 2 × ℕ) : UnivPoly :=
  MvPolynomial.X (Sum.inr v) * MvPolynomial.X (Sum.inl v.1)

private lemma hasUVDeg_univSub (v : Fin 2 × ℕ) : HasUVDeg 1 (univSub v) := by
  intro d hne
  unfold univSub at hne
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · unfold uvDeg
    rw [← heq]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rcases v with ⟨i, j⟩
    fin_cases i <;> simp
  · exact absurd rfl hne

private noncomputable def evalUniv : MvPolynomial (Fin 2 × ℕ) ℤ →+* UnivPoly :=
  MvPolynomial.eval₂Hom (MvPolynomial.C) univSub

private lemma hasUVDeg_evalUniv_of_constantCoeff_zero (Q : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 0) : HasUVDeg 1 (evalUniv Q) := by
  rw [evalUniv, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply hasUVDeg_sum
  intro d hd
  have hd_ne : d ≠ 0 := by
    intro h0
    subst h0
    have hc : MvPolynomial.coeff 0 Q = 0 := by
      simpa [MvPolynomial.constantCoeff_eq] using hQ
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd_ne (Finsupp.ext hall)
  have hprod : HasUVDeg 1 (∏ i ∈ d.support, univSub i ^ d i) := by
    have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr hv
    rw [← Finset.mul_prod_erase _ _ hv_mem]
    have h1 : HasUVDeg (d v * 1) (univSub v ^ d v) := hasUVDeg_pow (hasUVDeg_univSub v) (d v)
    have h1' : HasUVDeg 1 (univSub v ^ d v) := by
      apply hasUVDeg_mono _ h1
      omega
    have h2 : HasUVDeg 0 (∏ x ∈ d.support.erase v, univSub x ^ d x) := fun _ _ => Nat.zero_le _
    simpa using hasUVDeg_mul h1' h2
  exact hasUVDeg_C_mul (MvPolynomial.coeff d Q) (by simpa [Finsupp.prod] using hprod)

private lemma evalUniv_InJ_eval_zero' {p : ℕ} (hp : 0 < p) {R : Type*} [CommRing R]
    (P : UnivPoly) (hP : InJ p P) (φ : UnivIdx → R)
    (h0 : φ (Sum.inl 0) ^ p = 0) (h1 : φ (Sum.inl 1) ^ p = 0) :
    MvPolynomial.eval₂ (Int.castRingHom R) φ P = 0 := by
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have hcoeff : MvPolynomial.coeff d P ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hge : p ≤ d (Sum.inl 0) ∨ p ≤ d (Sum.inl 1) := by
    by_contra hlt
    push Not at hlt
    exact hcoeff (hP d hlt.1 hlt.2)
  have hprod0 : (∏ i ∈ d.support, φ i ^ d i) = 0 := by
    rcases hge with hge0 | hge1
    · have hmem : Sum.inl 0 ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      apply Finset.prod_eq_zero hmem
      rw [← Nat.add_sub_of_le hge0, pow_add, h0, zero_mul]
    · have hmem : Sum.inl 1 ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      apply Finset.prod_eq_zero hmem
      rw [← Nat.add_sub_of_le hge1, pow_add, h1, zero_mul]
  change (Int.castRingHom R) (MvPolynomial.coeff d P) * (∏ i ∈ d.support, φ i ^ d i) = 0
  rw [hprod0, mul_zero]

private lemma wittAdd_univ_identity (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∀ m : ℕ, 1 ≤ m →
      InJ p (evalUniv (WittVector.wittAdd p m) -
        (univSub (0, m) + univSub (1, m) -
          ∑ i ∈ Finset.Ioo 0 p,
            ((Nat.choose p i / p : ℕ) : UnivPoly) *
              univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i))) := by
  have hprime : Nat.Prime p := hp.out
  have hp2 : 2 ≤ p := hprime.two_le
  -- Prove by strong induction on m that `evalUniv (wittAdd p m) - (univSub (0, m) + univSub (1, m))`
  -- has `HasUVDeg p`, and for `1 ≤ m` the `InJ p` congruence holds.
  suffices hmain : ∀ m : ℕ,
      HasUVDeg p (evalUniv (WittVector.wittAdd p m) - (univSub (0, m) + univSub (1, m))) ∧
      (1 ≤ m →
        InJ p (evalUniv (WittVector.wittAdd p m) -
          (univSub (0, m) + univSub (1, m) -
            ∑ i ∈ Finset.Ioo 0 p,
              ((Nat.choose p i / p : ℕ) : UnivPoly) *
                univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i)))) by
    exact fun m hm => (hmain m).2 hm
  intro m
  induction m with
  | zero =>
    constructor
    · have h0 : evalUniv (WittVector.wittAdd p 0) = univSub (0, 0) + univSub (1, 0) := by
        rw [WittVector.wittAdd_zero, map_add]
        simp [evalUniv]
      rw [h0, sub_self]
      exact hasUVDeg_zero p
    · intro hm; omega
  | succ k ih =>
    -- Let `m = k + 1`. Apply `wittStructureInt_prop p (X 0 + X 1) (k + 1)`.
    have hprop := wittStructureInt_prop p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) (k + 1)
    have hmap := congrArg evalUniv hprop
    -- Compute LHS and RHS after applying `evalUniv`.
    have hlhs : evalUniv ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ (k + 1))) =
        ∑ j ∈ Finset.range (k + 2),
          (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, map_mul, map_pow]
      simp [WittVector.wittAdd, evalUniv]
    have hrhs : evalUniv ((MvPolynomial.bind₁ fun i : Fin 2 =>
        (MvPolynomial.rename (Prod.mk i)) (wittPolynomial p ℤ (k + 1)))
          (MvPolynomial.X 0 + MvPolynomial.X 1)) =
        ∑ j ∈ Finset.range (k + 2),
          (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
            univSub (1, j) ^ (p ^ (k + 1 - j))) := by
      rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right,
        wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_add, map_sum, map_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul, map_pow, MvPolynomial.rename_X, evalUniv,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_natCast]
      ring
    have heq : ∑ j ∈ Finset.range (k + 2),
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) =
      ∑ j ∈ Finset.range (k + 2),
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j))) := by
      rw [← hlhs, ← hrhs]
      exact hmap
    -- Split both sums into `j ∈ range k`, `j = k`, and `j = k + 1`.
    have hsplit_lhs : ∑ j ∈ Finset.range (k + 2),
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) =
      (∑ j ∈ Finset.range k,
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j))) +
      (p : UnivPoly) ^ k * (evalUniv (WittVector.wittAdd p k)) ^ p +
      (p : UnivPoly) ^ (k + 1) * evalUniv (WittVector.wittAdd p (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    have hsplit_rhs : ∑ j ∈ Finset.range (k + 2),
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j))) =
      (∑ j ∈ Finset.range k,
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j)))) +
      (p : UnivPoly) ^ k * (univSub (0, k) ^ p + univSub (1, k) ^ p) +
      (p : UnivPoly) ^ (k + 1) * (univSub (0, k + 1) + univSub (1, k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    -- 1. Terms with `j < k` are in `InJ p` because `p ^ (k + 1 - j) ≥ p ^ 2 ≥ 2 * p - 1`.
    have hpow_ge : ∀ j ∈ Finset.range k, 2 * p - 1 ≤ p ^ (k + 1 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2le : 2 ≤ k + 1 - j := by omega
      have h1 : p ^ 2 ≤ p ^ (k + 1 - j) := Nat.pow_le_pow_right hprime.pos h2le
      have h2 : 2 * p - 1 ≤ p ^ 2 := by
        rw [sq]
        have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
        omega
      exact le_trans h2 h1
    have htail_lhs : InJ p (∑ j ∈ Finset.range k,
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j))) := by
      apply InJ_sum
      intro j hj
      apply InJ_mul_right
      apply InJ_of_hasUVDeg
      have hdeg1 := hasUVDeg_evalUniv_of_constantCoeff_zero (WittVector.wittAdd p j)
        (WittVector.constantCoeff_wittAdd p j)
      have hdegp : HasUVDeg (p ^ (k + 1 - j)) (evalUniv (WittVector.wittAdd p j) ^ p ^ (k + 1 - j)) := by
        simpa using hasUVDeg_pow hdeg1 (p ^ (k + 1 - j))
      exact hasUVDeg_mono (hpow_ge j hj) hdegp
    have htail_rhs : InJ p (∑ j ∈ Finset.range k,
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j)))) := by
      apply InJ_sum
      intro j hj
      apply InJ_mul_right
      apply InJ_add
      · apply InJ_of_hasUVDeg
        have hdegp : HasUVDeg (p ^ (k + 1 - j)) (univSub (0, j) ^ p ^ (k + 1 - j)) := by
          simpa using hasUVDeg_pow (hasUVDeg_univSub (0, j)) (p ^ (k + 1 - j))
        exact hasUVDeg_mono (hpow_ge j hj) hdegp
      · apply InJ_of_hasUVDeg
        have hdegp : HasUVDeg (p ^ (k + 1 - j)) (univSub (1, j) ^ p ^ (k + 1 - j)) := by
          simpa using hasUVDeg_pow (hasUVDeg_univSub (1, j)) (p ^ (k + 1 - j))
        exact hasUVDeg_mono (hpow_ge j hj) hdegp
    -- 2. At `j = k`: write `evalUniv (wittAdd p k) = A₁ + T` with `HasUVDeg 1 A₁` and `HasUVDeg p T`.
    set A₁ : UnivPoly := univSub (0, k) + univSub (1, k)
    set T : UnivPoly := evalUniv (WittVector.wittAdd p k) - A₁
    have hA₁_deg : HasUVDeg 1 A₁ := hasUVDeg_add (hasUVDeg_univSub (0, k)) (hasUVDeg_univSub (1, k))
    have hT_deg : HasUVDeg p T := ih.1
    have heval_k : evalUniv (WittVector.wittAdd p k) = A₁ + T := by ring
    have hpow_AT' : InJ p ((A₁ + T) ^ p - A₁ ^ p) := by
      rw [add_comm A₁ T, add_pow, Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, one_mul,
        Nat.sub_zero, Nat.cast_one, mul_one, add_sub_cancel_right]
      apply InJ_sum
      intro r hr
      rw [Finset.mem_range] at hr
      apply InJ_of_hasUVDeg
      have hdeg_T : HasUVDeg ((r + 1) * p) (T ^ (r + 1)) := hasUVDeg_pow hT_deg (r + 1)
      have hdeg_A : HasUVDeg (p - (r + 1)) (A₁ ^ (p - (r + 1))) := by
        simpa using hasUVDeg_pow hA₁_deg (p - (r + 1))
      have hdeg_mul : HasUVDeg ((r + 1) * p + (p - (r + 1))) (T ^ (r + 1) * A₁ ^ (p - (r + 1))) :=
        hasUVDeg_mul hdeg_T hdeg_A
      have hbound : 2 * p - 1 ≤ (r + 1) * p + (p - (r + 1)) := by
        have hstep : (r + 1) * p = r * p + p := Nat.succ_mul r p
        have hge : r ≤ r * p := Nat.le_mul_of_pos_right r hprime.pos
        omega
      have hcast : ((p.choose (r + 1) : ℕ) : UnivPoly) = MvPolynomial.C (p.choose (r + 1) : ℤ) := by
        simp
      rw [mul_comm _ ((p.choose (r + 1) : ℕ) : UnivPoly), hcast]
      exact hasUVDeg_C_mul _ (hasUVDeg_mono hbound hdeg_mul)
    -- Expand `A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p)`:
    set Hk : UnivPoly := ∑ i ∈ Finset.Ioo 0 p,
      ((Nat.choose p i / p : ℕ) : UnivPoly) * univSub (0, k) ^ i * univSub (1, k) ^ (p - i)
    have hA₁_pow : A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p) = (p : UnivPoly) * Hk := by
      have hexp : A₁ ^ p = univSub (0, k) ^ p + univSub (1, k) ^ p +
          ∑ i ∈ Finset.Ioo 0 p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((Nat.choose p i : ℕ) : UnivPoly) := by
        change (univSub (0, k) + univSub (1, k)) ^ p = _
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
          Nat.cast_one, mul_one]
        have hsplit0 : ∑ i ∈ Finset.range p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((Nat.choose p i : ℕ) : UnivPoly) =
          univSub (1, k) ^ p +
          ∑ i ∈ Finset.Ioo 0 p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((Nat.choose p i : ℕ) : UnivPoly) := by
          have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hprime.pos
          rw [← Finset.add_sum_erase _ _ h0mem]
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          congr 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]
          omega
        rw [hsplit0]
        ring
      rw [hexp, add_sub_cancel_left]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Ioo] at hi
      have hdvd := Nat.mul_div_cancel' (prime_dvd_choose_self hprime hi.1 hi.2)
      have hcast : ((Nat.choose p i : ℕ) : UnivPoly) =
          (p : UnivPoly) * ((Nat.choose p i / p : ℕ) : UnivPoly) := by
        exact_mod_cast hdvd.symm
      rw [hcast]
      ring
    -- Combine everything to show `(p ^ (k + 1)) * (evalUniv (wittAdd p (k + 1)) - (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) ∈ InJ p`.
    have hmul_inJ : InJ p ((p : UnivPoly) ^ (k + 1) *
        (evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1) - Hk))) := by
      have hid : (p : UnivPoly) ^ (k + 1) *
          (evalUniv (WittVector.wittAdd p (k + 1)) -
            (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) =
        ((∑ j ∈ Finset.range k,
            (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
              univSub (1, j) ^ (p ^ (k + 1 - j)))) -
          (∑ j ∈ Finset.range k,
            (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)))) -
        (p : UnivPoly) ^ k * ((A₁ + T) ^ p - A₁ ^ p) := by
        have hstep : (p : UnivPoly) ^ (k + 1) * Hk =
            (p : UnivPoly) ^ k * (A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p)) := by
          rw [hA₁_pow, pow_succ]
          ring
        rw [hsplit_lhs, hsplit_rhs, heval_k] at heq
        linear_combination heq + hstep
      rw [hid]
      exact InJ_sub (InJ_sub htail_rhs htail_lhs) (InJ_mul_right hpow_AT')
    have hInJ_res : InJ p (evalUniv (WittVector.wittAdd p (k + 1)) -
        (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) :=
      InJ_of_pow_prime_mul hprime hmul_inJ
    have hHk_deg : HasUVDeg p Hk := by
      apply hasUVDeg_sum
      intro i hi
      rw [Finset.mem_Ioo] at hi
      have h1 : HasUVDeg i (univSub (0, k) ^ i) := by
        simpa using hasUVDeg_pow (hasUVDeg_univSub (0, k)) i
      have h2 : HasUVDeg (p - i) (univSub (1, k) ^ (p - i)) := by
        simpa using hasUVDeg_pow (hasUVDeg_univSub (1, k)) (p - i)
      have h12 : HasUVDeg p (univSub (0, k) ^ i * univSub (1, k) ^ (p - i)) := by
        have hsum : i + (p - i) = p := Nat.add_sub_of_le (Nat.le_of_lt hi.2)
        have h12' := hasUVDeg_mul h1 h2
        rwa [hsum] at h12'
      have hcast : ((Nat.choose p i / p : ℕ) : UnivPoly) =
          MvPolynomial.C ((Nat.choose p i / p : ℕ) : ℤ) :=
        (map_natCast MvPolynomial.C (Nat.choose p i / p)).symm
      rw [mul_assoc, hcast]
      exact hasUVDeg_C_mul _ h12
    constructor
    · have hrew : evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1)) =
        (evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) - Hk := by ring
      rw [hrew]
      exact hasUVDeg_sub (hasUVDeg_of_InJ hInJ_res) hHk_deg
    · intro _
      simpa [Hk] using hInJ_res

/-- **Pillar 1**: Exact stabilization of `WittVector.wittAdd p m` at `m = 1` for
principal `p`-nilpotent covectors. -/
private theorem peval_wittAdd_of_principal_p_nilpotent
    (p : ℕ) [hp : Fact (Nat.Prime p)] {R : Type*} [CommRing R]
    (a b α β : ℕ → R) (x y : R)
    (hx : x ^ p = 0) (hy : y ^ p = 0)
    (ha : ∀ n, a n = α n * x) (hb : ∀ n, b n = β n * y)
    (n m : ℕ) (hm : 1 ≤ m) :
    WittVector.peval (WittVector.wittAdd p m)
      ![fun j => a (n + m - j), fun j => b (n + m - j)] =
    a n + b n - ∑ i ∈ Finset.Ioo 0 p,
      ((Nat.choose p i / p : ℕ) : R) * a (n + 1) ^ i * b (n + 1) ^ (p - i) := by
  let φ : UnivIdx → R := fun v =>
    match v with
    | Sum.inl 0 => x
    | Sum.inl 1 => y
    | Sum.inr (0, j) => α (n + m - j)
    | Sum.inr (1, j) => β (n + m - j)
  have hInJ := wittAdd_univ_identity p m hm
  have h0 := evalUniv_InJ_eval_zero' hp.out.pos _ hInJ φ hx hy
  have hcomp : ∀ Q : MvPolynomial (Fin 2 × ℕ) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom R) φ (evalUniv Q) =
      WittVector.peval Q ![fun j => a (n + m - j), fun j => b (n + m - j)] := by
    intro Q
    rw [WittVector.peval, evalUniv, MvPolynomial.coe_eval₂Hom]
    have hcomp_eval : MvPolynomial.eval₂ (Int.castRingHom R) φ (MvPolynomial.eval₂ MvPolynomial.C univSub Q) =
        MvPolynomial.eval₂ ((MvPolynomial.eval₂Hom (Int.castRingHom R) φ).comp MvPolynomial.C)
          (fun v => MvPolynomial.eval₂ (Int.castRingHom R) φ (univSub v)) Q := by
      rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    rw [hcomp_eval]
    have hring : (MvPolynomial.eval₂Hom (Int.castRingHom R) φ).comp MvPolynomial.C =
        Int.castRingHom R := by
      ext z
      simp
    rw [hring]
    congr 1
    funext ⟨i, j⟩
    fin_cases i
    · simp [univSub, φ, ha]
    · simp [univSub, φ, hb]
  have heval_sub : ∀ i j, MvPolynomial.eval₂ (Int.castRingHom R) φ (univSub (i, j)) =
      ![fun j => a (n + m - j), fun j => b (n + m - j)] i j := by
    intro i j
    fin_cases i
    · simp [univSub, φ, ha]
    · simp [univSub, φ, hb]
  rw [MvPolynomial.eval₂_sub, hcomp, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    heval_sub 0 m, heval_sub 1 m, MvPolynomial.eval₂_sum] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel] at h0
  have hsum_eq :
      (∑ i ∈ Finset.Ioo 0 p, MvPolynomial.eval₂ (Int.castRingHom R) φ
        (((Nat.choose p i / p : ℕ) : UnivPoly) *
          univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i))) =
      ∑ i ∈ Finset.Ioo 0 p,
        ((Nat.choose p i / p : ℕ) : R) * a (n + 1) ^ i * b (n + 1) ^ (p - i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_pow, heval_sub 0 (m - 1), heval_sub 1 (m - 1)]
    have hm1 : n + m - (m - 1) = n + 1 := by omega
    simp [hm1]
  rw [hsum_eq] at h0
  exact sub_eq_zero.mp h0

/-- If `a j = 0` and `b j = 0` for all `j < m`, then `wittAdd p m` evaluates to `a m + b m`. -/
private lemma peval_wittAdd_of_prefix_zero (p : ℕ) [hp : Fact (Nat.Prime p)]
    {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ)
    (ha : ∀ j < m, a j = 0) (hb : ∀ j < m, b j = 0) :
    WittVector.peval (WittVector.wittAdd p m) ![a, b] = a m + b m := by
  -- Evaluate `wittAdd p m` at `(X 0, X 1)` in `MvPolynomial (Fin 2) ℤ` by sending `(i, j)` to `0` for `j < m` and `X i` for `j = m`.
  let ψ : Fin 2 × ℕ → MvPolynomial (Fin 2) ℤ := fun ⟨i, j⟩ =>
    if j = m then MvPolynomial.X i else 0
  have hzero : ∀ j < m, MvPolynomial.eval₂ MvPolynomial.C ψ (WittVector.wittAdd p j) = 0 := by
    intro j hj
    -- All variables in `wittAdd p j` have index `≤ j < m`, so `ψ` maps them all to `0`.
    have hvars : ∀ v ∈ (WittVector.wittAdd p j).vars, ψ v = 0 := by
      intro ⟨i, l⟩ hv
      have hv' := WittVector.wittAdd_vars p j hv
      have hl : l < j + 1 := by simpa using hv'
      have hne : l ≠ m := by omega
      simp [ψ, hne]
    rw [MvPolynomial.eval₂_eq]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0
      have hc : MvPolynomial.coeff 0 (WittVector.wittAdd p j) = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, WittVector.constantCoeff_wittAdd]
      rw [hc, map_zero, zero_mul]
    · obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd0 (Finsupp.ext hall)
      have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr hv
      have hv_vars : v ∈ (WittVector.wittAdd p j).vars :=
        (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv_mem⟩
      have hprod0 : (∏ i ∈ d.support, ψ i ^ d i) = 0 := by
        apply Finset.prod_eq_zero hv_mem
        rw [hvars v hv_vars, zero_pow hv]
      change MvPolynomial.C (MvPolynomial.coeff d (WittVector.wittAdd p j)) *
        (∏ i ∈ d.support, ψ i ^ d i) = 0
      rw [hprod0, mul_zero]
  have hprop := wittStructureInt_prop p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) m
  have hmap := congrArg (MvPolynomial.eval₂Hom MvPolynomial.C ψ) hprop
  have hlhs : MvPolynomial.eval₂Hom MvPolynomial.C ψ
      ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ m)) =
      (p : MvPolynomial (Fin 2) ℤ) ^ m *
        MvPolynomial.eval₂ MvPolynomial.C ψ (WittVector.wittAdd p m) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range m,
        MvPolynomial.eval₂Hom MvPolynomial.C ψ
          ((MvPolynomial.bind₁ (WittVector.wittAdd p))
            (MvPolynomial.C ((p : ℤ) ^ j) * MvPolynomial.X j ^ p ^ (m - j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [map_mul, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.coe_eval₂Hom]
      rw [hzero j hj, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    rw [hsum0, zero_add]
    simp only [Nat.sub_self, pow_zero, pow_one, map_mul, map_pow,
      MvPolynomial.bind₁_X_right, MvPolynomial.coe_eval₂Hom, map_natCast]
  have hrhs : MvPolynomial.eval₂Hom MvPolynomial.C ψ
      ((MvPolynomial.bind₁ fun i : Fin 2 =>
        (MvPolynomial.rename (Prod.mk i)) (wittPolynomial p ℤ m))
          (MvPolynomial.X 0 + MvPolynomial.X 1)) =
      (p : MvPolynomial (Fin 2) ℤ) ^ m * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right,
      wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_add, map_sum, map_sum,
      ← Finset.sum_add_distrib, Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range m,
        (MvPolynomial.eval₂Hom MvPolynomial.C ψ
          ((MvPolynomial.rename (Prod.mk 0)) (MvPolynomial.C ((p : ℤ) ^ j) * MvPolynomial.X j ^ p ^ (m - j))) +
         MvPolynomial.eval₂Hom MvPolynomial.C ψ
          ((MvPolynomial.rename (Prod.mk 1)) (MvPolynomial.C ((p : ℤ) ^ j) * MvPolynomial.X j ^ p ^ (m - j)))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have hne : j ≠ m := ne_of_lt hj
      simp [ψ, hne, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    rw [hsum0, zero_add]
    simp only [Nat.sub_self, pow_zero, pow_one, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, ψ, ↓reduceIte]
    have hC : (MvPolynomial.C ((p : ℤ) ^ m) : MvPolynomial (Fin 2) ℤ) =
        (p : MvPolynomial (Fin 2) ℤ) ^ m := by simp
    rw [hC]
    ring
  change MvPolynomial.eval₂Hom MvPolynomial.C ψ
      ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ m)) = _ at hmap
  rw [hlhs, hrhs] at hmap
  have hpoly : MvPolynomial.eval₂ MvPolynomial.C ψ (WittVector.wittAdd p m) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    have hne : ((p : MvPolynomial (Fin 2) ℤ) ^ m) ≠ 0 := by
      have hC : (p : MvPolynomial (Fin 2) ℤ) ^ m = MvPolynomial.C ((p : ℤ) ^ m) := by simp
      rw [hC, ne_eq, MvPolynomial.C_eq_zero]
      exact pow_ne_zero m (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact mul_left_cancel₀ hne hmap
  -- Evaluate `hpoly` at `![a m, b m] : Fin 2 → R`.
  have hev := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a m, b m]) hpoly
  have hlhs_ev : MvPolynomial.eval₂Hom (Int.castRingHom R) ![a m, b m]
      (MvPolynomial.eval₂ MvPolynomial.C ψ (WittVector.wittAdd p m)) =
      WittVector.peval (WittVector.wittAdd p m) ![a, b] := by
    rw [WittVector.peval, MvPolynomial.hom_eval₂]
    have hring : (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a m, b m]).comp MvPolynomial.C =
        Int.castRingHom R := by
      ext z; simp
    rw [hring]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro d hd
    have hcoeff : (Int.castRingHom R) (MvPolynomial.coeff d (WittVector.wittAdd p m)) =
        (algebraMap ℤ R) (MvPolynomial.coeff d (WittVector.wittAdd p m)) := rfl
    rw [hcoeff]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    have hv_vars : v ∈ (WittVector.wittAdd p m).vars :=
      (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩
    rcases v with ⟨i, j⟩
    have hv' := WittVector.wittAdd_vars p m hv_vars
    have hj : j ≤ m := by
      have : j < m + 1 := by simpa using hv'
      omega
    congr 1
    by_cases hjm : j = m
    · subst hjm
      fin_cases i <;> simp [ψ]
    · have hlt : j < m := lt_of_le_of_ne hj hjm
      fin_cases i
      · simp [ψ, hjm, ha j hlt]
      · simp [ψ, hjm, hb j hlt]
  rw [hlhs_ev] at hev
  simpa using hev

/-! ## Section 2: Wilson's theorem, truncated log/exp, and Pillar 2 -/

private lemma wilsons_theorem_field (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type*) [Field k] [CharP k p] :
    ((Nat.factorial (p - 1) : ℕ) : k) = -1 := by
  have hprime : Nat.Prime p := hp.out
  -- Prove in `ZMod p` via `X^(p-1) - 1 = ∏_{a ≠ 0} (X - C a)` and transport via `ZMod.castHom`.
  have hz : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      simp
    · have hp_odd : Odd p := hprime.odd_of_ne_two hp2
      let S : Finset (ZMod p) := Finset.univ.erase 0
      have hcard : S.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      -- Define `P = X^(p - 1) - 1` and `Q = ∏ a ∈ S, (X - C a)` in `Polynomial (ZMod p)`.
      let P : Polynomial (ZMod p) := Polynomial.X ^ (p - 1) - 1
      let Q : Polynomial (ZMod p) := ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
      have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
      have hQ_deg : Q.natDegree = p - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
        simp [hcard]
      have hP_monic : P.Monic := by
        have hpos : 0 < p - 1 := by have := hprime.two_le; omega
        exact Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hpos)
      have hP_deg : P.natDegree = p - 1 := by
        have hpos : 0 < p - 1 := by have := hprime.two_le; omega
        exact Polynomial.natDegree_X_pow_sub_C
      have hdvd : Q ∣ P := by
        apply Finset.prod_dvd_of_coprime
        · intro a ha b hb hab
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
        · intro a ha
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
          rw [ZMod.pow_card_sub_one_eq_one ha0, sub_self]
      have hPQ : P = Q := by
        obtain ⟨R, hR⟩ := hdvd
        have hP0 : P ≠ 0 := hP_monic.ne_zero
        have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
        have hR0 : R ≠ 0 := by
          intro hr0; rw [hr0, mul_zero] at hR; exact hP0 hR
        have hdegR : R.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hR
          rw [Polynomial.natDegree_mul hQ0 hR0, hP_deg, hQ_deg] at this
          omega
        have hR_lc : R.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hR
          rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hR1 : R = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdegR]
          have : R.coeff 0 = 1 := by
            rw [← hdegR]; exact hR_lc
          rw [this, map_one]
        rw [hR, hR1, mul_one]
      have heval0 := congrArg (Polynomial.eval 0) hPQ
      simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C, zero_sub] at heval0
      have hpos : p - 1 ≠ 0 := by have := hprime.two_le; omega
      rw [zero_pow hpos, zero_sub] at heval0
      have hneg : (∏ a ∈ S, (-a)) = (-1 : ZMod p) ^ S.card * (∏ a ∈ S, a) := by
        rw [Finset.prod_neg]
      rw [hneg, hcard] at heval0
      have heven : Even (p - 1) := by
        rcases hp_odd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rw [Even.neg_one_pow heven, one_mul] at heval0
      -- Now show `∏ a ∈ S, a = ((p - 1).factorial : ZMod p)`.
      have hprod_fact : (∏ a ∈ S, a) = ((Nat.factorial (p - 1) : ℕ) : ZMod p) := by
        have hbij : (∏ a ∈ S, a) = ∏ j ∈ Finset.Ico 1 p, (j : ZMod p) := by
          symm
          refine Finset.prod_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro h0
            have hd := (ZMod.natCast_eq_zero_iff j p).mp h0
            exact absurd (Nat.le_of_dvd hj.1 hd) (not_le_of_gt hj.2)
          · intro j₁ hj₁ j₂ hj₂ heq
            rw [Finset.mem_Ico] at hj₁ hj₂
            have h1 := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at h1
            exact h1
          · intro a ha
            rw [Finset.mem_erase] at ha
            refine ⟨a.val, Finset.mem_Ico.mpr ⟨?_, a.val_lt⟩, ZMod.natCast_zmod_val a⟩
            exact Nat.pos_of_ne_zero (fun h0 => ha.1 ((ZMod.val_eq_zero a).mp h0))
          · intro _ _; rfl
        rw [hbij]
        have hIco : ∀ n : ℕ, ∏ j ∈ Finset.Ico 1 (n + 1), (j : ZMod p) = ((Nat.factorial n : ℕ) : ZMod p) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih,
              Nat.factorial_succ]
            push_cast
            ring
        have hset : Finset.Ico 1 p = Finset.Ico 1 (p - 1 + 1) := by
          congr 1
          exact (Nat.sub_add_cancel hprime.pos).symm
        rw [hset, hIco (p - 1)]
      rw [← hprod_fact, ← heval0]
  have hhom := congrArg (ZMod.castHom (dvd_refl p) k) hz
  simpa using hhom

private lemma choose_div_prime_cast (p i : ℕ) [hp : Fact (Nat.Prime p)]
    (hi0 : 0 < i) (hip : i < p) (k : Type*) [Field k] [CharP k p] :
    ((Nat.choose p i / p : ℕ) : k) = -(((Nat.factorial i : k)⁻¹) * ((Nat.factorial (p - i) : k)⁻¹)) := by
  have hprime := hp.out
  have hnat := factorial_mul_choose_div_prime hprime hi0 hip
  have hcast := congrArg (fun n : ℕ => (n : k)) hnat
  push_cast at hcast
  rw [wilsons_theorem_field p k] at hcast
  have hi_ne : ((Nat.factorial i : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hprime hip ((CharP.cast_eq_zero_iff k p _).mp h0)
  have hpi_ne : ((Nat.factorial (p - i) : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hprime (Nat.sub_lt hprime.pos hi0)
      ((CharP.cast_eq_zero_iff k p _).mp h0)
  have hmul_ne : ((Nat.factorial i : ℕ) : k) * ((Nat.factorial (p - i) : ℕ) : k) ≠ 0 :=
    mul_ne_zero hi_ne hpi_ne
  apply mul_left_cancel₀ hmul_ne
  rw [hcast]
  field_simp [hi_ne, hpi_ne]

private noncomputable def expPoly (p : ℕ) (k : Type u) [Field k] : Polynomial k :=
  ∑ j ∈ Finset.range p, Polynomial.C ((Nat.factorial j : k)⁻¹) * Polynomial.X ^ j

private noncomputable def logPoly (p : ℕ) (k : Type u) [Field k] : Polynomial k :=
  ∑ j ∈ Finset.Ico 1 p, Polynomial.C ((-1 : k) ^ (j - 1) * (j : k)⁻¹) * Polynomial.X ^ j

private lemma aeval_expPoly (p : ℕ) {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (a : R) : Polynomial.aeval a (expPoly p k) = truncExp p (k := k) a := by
  simp [expPoly, truncExp, map_sum, Algebra.smul_def]

private lemma aeval_logPoly (p : ℕ) {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x : R) : Polynomial.aeval (x - 1) (logPoly p k) = truncLog p (k := k) x := by
  simp [logPoly, truncLog, map_sum, Algebra.smul_def]

private lemma coeff_expPoly (p : ℕ) (k : Type u) [Field k] (j : ℕ) :
    (expPoly p k).coeff j = if j < p then (Nat.factorial j : k)⁻¹ else 0 := by
  simp [expPoly]

private lemma coeff_logPoly (p : ℕ) (k : Type u) [Field k] (j : ℕ) :
    (logPoly p k).coeff j = if 1 ≤ j ∧ j < p then (-1 : k) ^ (j - 1) * (j : k)⁻¹ else 0 := by
  rw [logPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Ico]

private lemma derivative_expPoly (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type u) [Field k] [CharP k p] :
    Polynomial.derivative (expPoly p k) =
      expPoly p k - Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * Polynomial.X ^ (p - 1) := by
  ext j
  rw [Polynomial.coeff_derivative, coeff_expPoly, Polynomial.coeff_sub, coeff_expPoly,
    Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j + 1 < p
  · have hj_lt : j < p := Nat.lt_of_succ_lt hj
    have hj_ne : j ≠ p - 1 := by omega
    simp only [hj, hj_lt, hj_ne, ↓reduceIte, sub_zero]
    have hne : ((j + 1 : ℕ) : k) ≠ 0 := by
      intro h0
      have hd := (CharP.cast_eq_zero_iff k p (j + 1)).mp h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hd) (not_le_of_gt hj)
    have hne' : (j : k) + 1 ≠ 0 := by exact_mod_cast hne
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hne']
  · by_cases hjeq : j = p - 1
    · subst hjeq
      have hj_lt : p - 1 < p := by have := hp.out.pos; omega
      simp [hj, hj_lt]
    · have hj_nlt : ¬ j < p := by omega
      simp [hj, hj_nlt, hjeq]

private lemma one_add_X_mul_derivative_logPoly (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] :
    (1 + Polynomial.X) * Polynomial.derivative (logPoly p k) =
      1 - Polynomial.C ((-1 : k) ^ (p - 1)) * Polynomial.X ^ (p - 1) := by
  have hderiv : Polynomial.derivative (logPoly p k) =
      ∑ j ∈ Finset.range (p - 1), Polynomial.C ((-1 : k) ^ j) * Polynomial.X ^ j := by
    ext j
    rw [Polynomial.coeff_derivative, coeff_logPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hj : j < p - 1
    · have hj1 : 1 ≤ j + 1 ∧ j + 1 < p := ⟨Nat.succ_pos j, by omega⟩
      simp only [hj1, and_self, ↓reduceIte, Finset.mem_range.mpr hj, Nat.add_sub_cancel]
      have hne : ((j + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (j + 1)).mp h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hd) (not_le_of_gt hj1.2)
      have hne' : ((j + 1 : ℕ) : k) ≠ 0 := hne
      rw [← Nat.cast_add_one, mul_assoc, inv_mul_cancel₀ hne', mul_one]
    · have hnot : ¬ j + 1 < p := by omega
      simp [hj, hnot]
  rw [hderiv, add_mul, one_mul]
  ext j
  cases j with
  | zero =>
    have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
    have hne : 0 ≠ p - 1 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_sub,
      Polynomial.coeff_one_zero, Polynomial.coeff_C_mul_X_pow, if_neg hne, sub_zero,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hpos]
  | succ m =>
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_sub,
      Polynomial.coeff_one, if_neg (Nat.succ_ne_zero m), zero_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hm : m + 1 < p - 1
    · have hm0 : m < p - 1 := Nat.lt_of_succ_lt hm
      have hne : m + 1 ≠ p - 1 := ne_of_lt hm
      simp [Finset.mem_range.mpr hm, Finset.mem_range.mpr hm0, hne, pow_succ]
    · by_cases hmeq : m + 1 = p - 1
      · have hm0 : m < p - 1 := by omega
        rw [if_neg (by simp [hm]), if_pos (Finset.mem_range.mpr hm0), if_pos hmeq, zero_add,
          ← hmeq, pow_succ]
        ring
      · have hm0 : ¬ m < p - 1 := by omega
        simp [hm, hm0, hmeq]

private lemma coeff_eq_zero_of_X_pow_dvd {k : Type u} [Field k] {P : Polynomial k} {n j : ℕ}
    (h : Polynomial.X ^ n ∣ P) (hj : j < n) : P.coeff j = 0 := by
  rcases h with ⟨Q, rfl⟩
  rw [Polynomial.coeff_X_pow_mul']
  simp [not_le_of_gt hj]

private lemma X_dvd_of_coeff_zero {k : Type u} [Field k] {P : Polynomial k}
    (h : P.coeff 0 = 0) : Polynomial.X ∣ P := by
  rw [Polynomial.X_dvd_iff]
  exact h

private lemma X_pow_dvd_pow_of_coeff_zero {k : Type u} [Field k] {P : Polynomial k} (n : ℕ)
    (h : P.coeff 0 = 0) : Polynomial.X ^ n ∣ P ^ n :=
  pow_dvd_pow_of_dvd (X_dvd_of_coeff_zero h) n

private lemma coeff_expPoly_comp_logPoly (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (j : ℕ) (hj : j < p) :
    ((expPoly p k).comp (logPoly p k)).coeff j = (1 + Polynomial.X : Polynomial k).coeff j := by
  set P := (expPoly p k).comp (logPoly p k)
  have hlog0 : (logPoly p k).coeff 0 = 0 := by simp [coeff_logPoly]
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hlog0,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_expPoly]
    simp [hp.out.pos]
  -- Show `(1 + X) * P.derivative - P` is divisible by `X ^ (p - 1)`.
  have hdvd : Polynomial.X ^ (p - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative P - P := by
    have hchain : Polynomial.derivative P =
        Polynomial.derivative (logPoly p k) * (Polynomial.derivative (expPoly p k)).comp (logPoly p k) :=
      Polynomial.derivative_comp _ _
    rw [hchain, derivative_expPoly, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_pow_comp, ← mul_assoc,
      one_add_X_mul_derivative_logPoly]
    have hrew :
        (1 - Polynomial.C ((-1 : k) ^ (p - 1)) * Polynomial.X ^ (p - 1)) *
          (P - Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1)) - P =
        -(Polynomial.C ((-1 : k) ^ (p - 1)) * Polynomial.X ^ (p - 1) *
            (P - Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1))) -
          Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1) := by ring
    rw [hrew]
    apply dvd_sub
    · apply dvd_neg.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_of_dvd_right (X_pow_dvd_pow_of_coeff_zero (p - 1) hlog0) _
  -- Induction on `j < p`:
  induction j with
  | zero =>
    rw [hP0]
    simp
  | succ m ih =>
    have hm_lt : m < p - 1 := by omega
    have hcoeff0 := coeff_eq_zero_of_X_pow_dvd hdvd hm_lt
    rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_derivative] at hcoeff0
    have hm_eq := ih (Nat.lt_of_succ_lt hj)
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at hcoeff0
      simp only [Nat.cast_zero, zero_add, mul_one, hP0, add_zero] at hcoeff0
      have h1 : P.coeff 1 = 1 := sub_eq_zero.mp hcoeff0
      rw [h1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
    | succ r =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hcoeff0
      have hr_val : P.coeff (r + 1) = (1 + Polynomial.X : Polynomial k).coeff (r + 1) := hm_eq
      have hr_cases : ((r + 1 : ℕ) : k) * P.coeff (r + 1) - P.coeff (r + 1) = 0 := by
        cases r with
        | zero =>
          simp only [zero_add, Nat.cast_one, one_mul, sub_self]
        | succ q =>
          have h0 : P.coeff (q + 2) = 0 := by
            rw [hr_val, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
            simp
          rw [h0, mul_zero, sub_zero]
      have hterm : P.coeff (r + 1 + 1) * ((r + 1 + 1 : ℕ) : k) = 0 := by
        have h1 : P.coeff (r + 1 + 1) * ((r + 1 + 1 : ℕ) : k) +
            (P.coeff (r + 1) * ((r + 1 : ℕ) : k) - P.coeff (r + 1)) = 0 := by
          push_cast at hcoeff0 ⊢
          linear_combination hcoeff0
        rw [mul_comm (P.coeff (r + 1)) _, hr_cases, add_zero] at h1
        exact h1
      have hne : ((r + 1 + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (r + 1 + 1)).mp h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (not_le_of_gt hj)
      have hzero := (mul_eq_zero.mp hterm).resolve_right hne
      rw [hzero, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp

private lemma coeff_logPoly_comp_expPoly_sub_one (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (j : ℕ) (hj : j < p) :
    ((logPoly p k).comp (expPoly p k - 1)).coeff j = (Polynomial.X : Polynomial k).coeff j := by
  set E := expPoly p k
  set Q := (logPoly p k).comp (E - 1)
  have hE0 : E.coeff 0 = 1 := by simp [E, coeff_expPoly, hp.out.pos]
  have hEm1_0 : (E - 1).coeff 0 = 0 := by simp [hE0]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hEm1_0,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_logPoly]
    simp
  -- Show `X ^ (p - 1) ∣ E * (Q.derivative - 1)`.
  have hdvd : Polynomial.X ^ (p - 1) ∣ E * (Polynomial.derivative Q - 1) := by
    have hchain : Polynomial.derivative Q =
        Polynomial.derivative (E - 1) * (Polynomial.derivative (logPoly p k)).comp (E - 1) :=
      Polynomial.derivative_comp _ _
    have hE_eq : E = (1 + Polynomial.X).comp (E - 1) := by
      simp [Polynomial.add_comp]
    have hprod : E * (Polynomial.derivative (logPoly p k)).comp (E - 1) =
        ((1 + Polynomial.X) * Polynomial.derivative (logPoly p k)).comp (E - 1) := by
      rw [Polynomial.mul_comp, ← hE_eq]
    have hderiv_sub : Polynomial.derivative (E - 1) = Polynomial.derivative E := by
      simp
    have hrew : E * (Polynomial.derivative Q - 1) =
        ((1 + Polynomial.X) * Polynomial.derivative (logPoly p k)).comp (E - 1) *
          Polynomial.derivative E - E := by
      rw [hchain, hderiv_sub, mul_sub, mul_one, ← hprod]
      ring
    rw [hrew, one_add_X_mul_derivative_logPoly, derivative_expPoly, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    have hrew2 :
        (1 - Polynomial.C ((-1 : k) ^ (p - 1)) * (E - 1) ^ (p - 1)) *
          (E - Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * Polynomial.X ^ (p - 1)) - E =
        -(Polynomial.C ((-1 : k) ^ (p - 1)) * (E - 1) ^ (p - 1) *
            (E - Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * Polynomial.X ^ (p - 1))) -
          Polynomial.C ((Nat.factorial (p - 1) : k)⁻¹) * Polynomial.X ^ (p - 1) := by ring
    rw [hrew2]
    apply dvd_sub
    · apply dvd_neg.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (X_pow_dvd_pow_of_coeff_zero (p - 1) hEm1_0) _) _
    · exact dvd_mul_left _ _
  -- Deduce `(Q.derivative - 1).coeff m = 0` for all `m < p - 1` by strong induction.
  have hQderiv : ∀ m < p - 1, (Polynomial.derivative Q - 1).coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hc := coeff_eq_zero_of_X_pow_dvd hdvd hm
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
      rw [Finset.sum_range_succ'] at hc
      have hrest : ∑ i ∈ Finset.range m,
          E.coeff (i + 1) * (Polynomial.derivative Q - 1).coeff (m - (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih (m - (i + 1)) (by omega) (by omega), mul_zero]
      rw [hrest, zero_add, hE0, one_mul, Nat.sub_zero] at hc
      exact hc
  cases j with
  | zero =>
    rw [hQ0]; simp
  | succ m =>
    have hm : m < p - 1 := by omega
    have hdm := hQderiv m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_one] at hdm
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_zero, mul_one, ↓reduceIte] at hdm
      rw [sub_eq_zero.mp hdm]
      simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hdm
      have hne : ((r + 1 + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (r + 1 + 1)).mp h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (not_le_of_gt hj)
      have hne' : ((r + 1 : ℕ) : k) + 1 ≠ 0 := by exact_mod_cast hne
      have hzero := (mul_eq_zero.mp hdm).resolve_right hne'
      rw [hzero, Polynomial.coeff_X]
      simp

private lemma aeval_eq_of_coeff_eq_lt {p : ℕ} {k : Type u} [Field k]
    {R : Type u} [CommRing R] [Algebra k R] {P Q : Polynomial k} {a : R}
    (ha : a ^ p = 0) (hcoeff : ∀ j < p, P.coeff j = Q.coeff j) :
    Polynomial.aeval a P = Polynomial.aeval a Q := by
  have hdvd : Polynomial.X ^ p ∣ P - Q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.coeff_sub, hcoeff j hj, sub_self]
  rcases hdvd with ⟨S, hS⟩
  have h0 : Polynomial.aeval a (P - Q) = 0 := by
    rw [hS, map_mul, map_pow, Polynomial.aeval_X, ha, zero_mul]
  exact sub_eq_zero.mp (by simpa [map_sub] using h0)

private lemma sub_one_pow_prime_eq_zero (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) : (x - 1) ^ p = 0 := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  rw [sub_pow_char, hx, one_pow, sub_self]

private lemma truncLog_pow_prime_eq_zero (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) : truncLog p (k := k) x ^ p = 0 := by
  have hlog0 : (logPoly p k).coeff 0 = 0 := by simp [coeff_logPoly]
  obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero hlog0
  rw [← aeval_logPoly, hS, map_mul, Polynomial.aeval_X, mul_pow,
    sub_one_pow_prime_eq_zero p (k := k) hx, zero_mul]

private lemma truncExp_pow_prime_eq_one (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a : R} (ha : a ^ p = 0) : truncExp p (k := k) a ^ p = 1 := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hEm1 : (expPoly p k - 1).coeff 0 = 0 := by simp [coeff_expPoly, hp.out.pos]
  obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero hEm1
  have h0 : (truncExp p (k := k) a - 1) ^ p = 0 := by
    have h1 : truncExp p (k := k) a - 1 = Polynomial.aeval a (expPoly p k - 1) := by
      simp [aeval_expPoly]
    rw [h1, hS, map_mul, Polynomial.aeval_X, mul_pow, ha, zero_mul]
  rw [sub_pow_char, one_pow] at h0
  exact sub_eq_zero.mp h0

private lemma truncExp_truncLog (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) :
    truncExp p (k := k) (truncLog p (k := k) x) = x := by
  rw [← aeval_logPoly, ← aeval_expPoly, ← Polynomial.aeval_comp]
  have h := aeval_eq_of_coeff_eq_lt (sub_one_pow_prime_eq_zero p (k := k) hx)
    (coeff_expPoly_comp_logPoly p k)
  rw [h]
  simp

private lemma truncLog_truncExp (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a : R} (ha : a ^ p = 0) :
    truncLog p (k := k) (truncExp p (k := k) a) = a := by
  rw [← aeval_logPoly, ← aeval_expPoly]
  have hsub : Polynomial.aeval a (expPoly p k) - 1 = Polynomial.aeval a (expPoly p k - 1) := by
    simp
  rw [hsub, ← Polynomial.aeval_comp]
  have h := aeval_eq_of_coeff_eq_lt ha (coeff_logPoly_comp_expPoly_sub_one p k)
  rw [h]
  simp

/-- The Witt cross term `H_p(a, b) = ∑_{i=1}^{p-1} (choose p i / p) * a^i * b^(p - i)`. -/
private def wittCross (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  ∑ i ∈ Finset.Ioo 0 p, ((Nat.choose p i / p : ℕ) : R) * a ^ i * b ^ (p - i)

private lemma wittCross_eq_neg_sum (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R] (a b : R) :
    -wittCross p a b =
      ∑ i ∈ Finset.Ioo 0 p,
        (((Nat.factorial i : k)⁻¹ * (Nat.factorial (p - i) : k)⁻¹) • (a ^ i * b ^ (p - i))) := by
  unfold wittCross
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Ioo] at hi
  have hc := choose_div_prime_cast p i hi.1 hi.2 k
  have hmap : ((Nat.choose p i / p : ℕ) : R) = algebraMap k R ((Nat.choose p i / p : ℕ) : k) := by
    simp
  rw [hmap, hc, map_neg, neg_mul, neg_mul, neg_neg, mul_assoc, Algebra.smul_def]

private lemma wittCross_sq_eq_zero (p : ℕ) {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ p = 0) (hb : b ^ p = 0) :
    wittCross p a b ^ 2 = 0 := by
  rw [sq, wittCross, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ioo] at hj
  have hdeg : p ≤ i + j ∨ p ≤ (p - i) + (p - j) := by omega
  have hrew : ((Nat.choose p i / p : ℕ) : R) * a ^ i * b ^ (p - i) *
      (((Nat.choose p j / p : ℕ) : R) * a ^ j * b ^ (p - j)) =
      ((Nat.choose p i / p : ℕ) : R) * ((Nat.choose p j / p : ℕ) : R) *
        (a ^ (i + j) * b ^ ((p - i) + (p - j))) := by
    rw [pow_add, pow_add]; ring
  rw [hrew]
  rcases hdeg with h1 | h2
  · have ha0 : a ^ (i + j) = 0 := by rw [← Nat.add_sub_of_le h1, pow_add, ha, zero_mul]
    rw [ha0, zero_mul, mul_zero]
  · have hb0 : b ^ ((p - i) + (p - j)) = 0 := by rw [← Nat.add_sub_of_le h2, pow_add, hb, zero_mul]
    rw [hb0, mul_zero, mul_zero]

private lemma add_pow_sub_one_mul_wittCross_eq_zero (p : ℕ) {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ p = 0) (hb : b ^ p = 0) :
    (a + b) ^ (p - 1) * wittCross p a b = 0 := by
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [wittCross, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ioo] at hi
  have hdeg : p ≤ r + i ∨ p ≤ (p - 1 - r) + (p - i) := by omega
  have hrew : a ^ r * b ^ (p - 1 - r) * ↑((p - 1).choose r) *
      (↑(p.choose i / p) * a ^ i * b ^ (p - i)) =
      ↑((p - 1).choose r) * ↑(p.choose i / p) *
        (a ^ (r + i) * b ^ ((p - 1 - r) + (p - i))) := by
    rw [pow_add, pow_add]; ring
  rw [hrew]
  rcases hdeg with h1 | h2
  · have ha0 : a ^ (r + i) = 0 := by rw [← Nat.add_sub_of_le h1, pow_add, ha, zero_mul]
    rw [ha0, zero_mul, mul_zero]
  · have hb0 : b ^ ((p - 1 - r) + (p - i)) = 0 := by rw [← Nat.add_sub_of_le h2, pow_add, hb, zero_mul]
    rw [hb0, mul_zero, mul_zero]

/-- Functional equation of `truncExp` with the Witt cross term:
`exp_p(a + b - H_p(a, b)) = exp_p(a) * exp_p(b)` whenever `a^p = b^p = 0`. -/
private lemma truncExp_add_sub_wittCross (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a b : R} (ha : a ^ p = 0) (hb : b ^ p = 0) :
    truncExp p (k := k) (a + b - wittCross p a b) =
      truncExp p (k := k) a * truncExp p (k := k) b := by
  have hprime := hp.out
  set u : R := a + b
  set H : R := wittCross p a b
  have hH2 : H ^ 2 = 0 := wittCross_sq_eq_zero p ha hb
  -- Step 1: `(u - H)^j = u^j - j * u^(j - 1) * H` for `j ≥ 1`.
  have hsub_pow : ∀ j : ℕ, (u - H) ^ j =
      u ^ j - (if j = 0 then 0 else (j : R) * u ^ (j - 1) * H) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hHmul : H * H = 0 := by simpa [sq] using hH2
        calc
          (u ^ (r + 1) - (↑(r + 1) : R) * u ^ r * H) * (u - H)
              = u ^ (r + 1) * u - ((↑(r + 1) : R) + 1) * u ^ (r + 1) * H +
                  (↑(r + 1) : R) * u ^ r * (H * H) := by rw [pow_succ]; ring
          _ = u ^ (r + 2) - (↑(r + 2) : R) * u ^ (r + 1) * H := by
                rw [hHmul, mul_zero, add_zero, pow_succ]; push_cast; ring
  -- Step 2: `truncExp p (u - H) = truncExp p u + (-H) * truncExp p u`.
  have hstep2 : truncExp p (k := k) (u - H) =
      truncExp p (k := k) u + (-H) * truncExp p (k := k) u := by
    unfold truncExp
    simp_rw [hsub_pow, smul_sub]
    rw [Finset.sum_sub_distrib, neg_mul, sub_eq_add_neg]
    congr 1
    rw [neg_inj]
    -- Show `∑ j ∈ range p, (j!)⁻¹ • (if j = 0 then 0 else j * u^(j-1) * H) = H * ∑ t ∈ range p, (t!)⁻¹ • u^t`.
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hprime.pos; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert (by simp)]
    simp only [↓reduceIte, smul_zero, zero_add]
    rw [Finset.mul_sum]
    have hlast : H * (((Nat.factorial (p - 1) : k)⁻¹) • u ^ (p - 1)) = 0 := by
      rw [mul_smul_comm, mul_comm H, add_pow_sub_one_mul_wittCross_eq_zero p ha hb, smul_zero]
    have hrange_eq : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; have := hprime.pos; omega
    rw [hrange_eq, Finset.sum_insert (by simp), hlast, zero_add]
    symm
    apply Finset.sum_bij (fun t _ => t + 1)
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · intro t₁ _ t₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have ht1_lt : t + 1 < p := by omega
      have ht1_ne : ((t + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (t + 1)).mp h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos t) hd) (not_le_of_gt ht1_lt)
      have hfac : ((Nat.factorial (t + 1) : k)⁻¹) * ((t + 1 : ℕ) : k) =
          ((Nat.factorial t : k)⁻¹) := by
        rw [Nat.factorial_succ]
        push_cast
        rw [mul_inv, mul_comm ((t : k) + 1)⁻¹ _, mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast ht1_ne), mul_one]
      rw [Algebra.smul_def, Algebra.smul_def]
      have hcast : ((t + 1 : ℕ) : R) = algebraMap k R ((t + 1 : ℕ) : k) := by simp
      rw [hcast]
      calc
        H * (algebraMap k R (↑t.factorial)⁻¹ * u ^ t)
            = algebraMap k R (↑t.factorial)⁻¹ * u ^ t * H := by ring
        _ = algebraMap k R ((↑(t + 1).factorial)⁻¹ * ↑(t + 1)) * u ^ t * H := by rw [hfac]
        _ = algebraMap k R (↑(t + 1).factorial)⁻¹ * (algebraMap k R ↑(t + 1) * u ^ t * H) := by
              rw [map_mul]; ring
  rw [hstep2]
  -- Step 3: Expand `truncExp p a * truncExp p b` by total degree `n = r + s`.
  -- Group `Finset.range p ×ˢ Finset.range p` into `n < p` (which equals `truncExp p u`)
  -- and `n = p + t` with `0 ≤ t < p - 1` (which equals `(-H) * truncExp p u`).
  have hprod_expand :
      truncExp p (k := k) a * truncExp p (k := k) b =
      ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p,
        (((Nat.factorial r : k)⁻¹ * (Nat.factorial s : k)⁻¹) • (a ^ r * b ^ s)) := by
    unfold truncExp
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  -- Helper: `truncExp p u = ∑ n ∈ range p, ∑ r ∈ range (n + 1), (r!⁻¹ * (n - r)!⁻¹) • (a^r * b^(n - r))`.
  have hlow : truncExp p (k := k) u =
      ∑ n ∈ Finset.range p, ∑ rs ∈ Finset.antidiagonal n,
        (((Nat.factorial rs.1 : k)⁻¹ * (Nat.factorial rs.2 : k)⁻¹) • (a ^ rs.1 * b ^ rs.2)) := by
    unfold truncExp
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    change ((Nat.factorial n : k)⁻¹) • (a + b) ^ n = _
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hrle : r ≤ n := Nat.le_of_lt_succ hr
    have hcoeff : ((Nat.factorial n : k)⁻¹) * ((Nat.choose n r : ℕ) : k) =
        ((Nat.factorial r : k)⁻¹) * ((Nat.factorial (n - r) : k)⁻¹) := by
      have hfact := Nat.choose_mul_factorial_mul_factorial hrle
      have hcast := congrArg (fun m : ℕ => (m : k)) hfact
      push_cast at hcast
      have hn_ne : ((Nat.factorial n : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime hn ((CharP.cast_eq_zero_iff k p _).mp h0)
      have hr_ne : ((Nat.factorial r : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt hrle hn)
          ((CharP.cast_eq_zero_iff k p _).mp h0)
      have hnr_ne : ((Nat.factorial (n - r) : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt (Nat.sub_le n r) hn)
          ((CharP.cast_eq_zero_iff k p _).mp h0)
      field_simp [hn_ne, hr_ne, hnr_ne]
      linear_combination hcast
    rw [Algebra.smul_def, Algebra.smul_def]
    have hch : ((Nat.choose n r : ℕ) : R) = algebraMap k R ((Nat.choose n r : ℕ) : k) := by simp
    rw [hch]
    calc
      algebraMap k R (↑n.factorial)⁻¹ * (a ^ r * b ^ (n - r) * algebraMap k R ↑(n.choose r))
          = algebraMap k R ((↑n.factorial)⁻¹ * ↑(n.choose r)) * (a ^ r * b ^ (n - r)) := by
              rw [map_mul]; ring
      _ = algebraMap k R ((↑r.factorial)⁻¹ * (↑(n - r).factorial)⁻¹) * (a ^ r * b ^ (n - r)) := by
            rw [hcoeff]
  -- Helper: `(-H) * truncExp p u = ∑ t ∈ range (p - 1), ∑ rs ∈ (antidiagonal (p + t)).filter (·.1 < p ∧ ·.2 < p), ...`
  have hhigh : (-H) * truncExp p (k := k) u =
      ∑ t ∈ Finset.range (p - 1),
        ∑ rs ∈ (Finset.antidiagonal (p + t)).filter (fun rs => rs.1 < p ∧ rs.2 < p),
          (((Nat.factorial rs.1 : k)⁻¹ * (Nat.factorial rs.2 : k)⁻¹) • (a ^ rs.1 * b ^ rs.2)) := by
    have hrange_eq : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; have := hprime.pos; omega
    have hkill : (-H) * (((Nat.factorial (p - 1) : k)⁻¹) • u ^ (p - 1)) = 0 := by
      rw [neg_mul, mul_smul_comm, mul_comm H, add_pow_sub_one_mul_wittCross_eq_zero p ha hb,
        smul_zero, neg_zero]
    rw [truncExp, Finset.mul_sum, hrange_eq, Finset.sum_insert (by simp), hkill, zero_add]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have ht_lt : t < p := by omega
    -- Expand `((t!)⁻¹ • (a + b)^t)` via `antidiagonal t`.
    have hu_t : ((Nat.factorial t : k)⁻¹) • u ^ t =
        ∑ uv ∈ Finset.antidiagonal t,
          (((Nat.factorial uv.1 : k)⁻¹ * (Nat.factorial uv.2 : k)⁻¹) • (a ^ uv.1 * b ^ uv.2)) := by
      change ((Nat.factorial t : k)⁻¹) • (a + b) ^ t = _
      rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hrle : r ≤ t := Nat.le_of_lt_succ hr
      have hcoeff : ((Nat.factorial t : k)⁻¹) * ((Nat.choose t r : ℕ) : k) =
          ((Nat.factorial r : k)⁻¹) * ((Nat.factorial (t - r) : k)⁻¹) := by
        have hfact := Nat.choose_mul_factorial_mul_factorial hrle
        have hcast := congrArg (fun m : ℕ => (m : k)) hfact
        push_cast at hcast
        have ht_ne : ((Nat.factorial t : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime ht_lt ((CharP.cast_eq_zero_iff k p _).mp h0)
        have hr_ne : ((Nat.factorial r : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt hrle ht_lt)
            ((CharP.cast_eq_zero_iff k p _).mp h0)
        have htr_ne : ((Nat.factorial (t - r) : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt (Nat.sub_le t r) ht_lt)
            ((CharP.cast_eq_zero_iff k p _).mp h0)
        field_simp [ht_ne, hr_ne, htr_ne]
        linear_combination hcast
      rw [Algebra.smul_def, Algebra.smul_def]
      have hch : ((Nat.choose t r : ℕ) : R) = algebraMap k R ((Nat.choose t r : ℕ) : k) := by simp
      rw [hch]
      calc
        algebraMap k R (↑t.factorial)⁻¹ * (a ^ r * b ^ (t - r) * algebraMap k R ↑(t.choose r))
            = algebraMap k R ((↑t.factorial)⁻¹ * ↑(t.choose r)) * (a ^ r * b ^ (t - r)) := by
                rw [map_mul]; ring
        _ = algebraMap k R ((↑r.factorial)⁻¹ * (↑(t - r).factorial)⁻¹) * (a ^ r * b ^ (t - r)) := by
              rw [hcoeff]
    rw [wittCross_eq_neg_sum p (k := k) a b, hu_t, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    -- Group pairs `(i, (u1, v1))` by `(r, s) = (i + u1, (p - i) + v1)`.
    -- First rewrite each term as `((i!⁻¹ * (p - i)!⁻¹ * u1!⁻¹ * v1!⁻¹) • (a^(i + u1) * b^((p - i) + v1)))`.
    have hterm_rew : ∀ i ∈ Finset.Ioo 0 p, ∀ uv ∈ Finset.antidiagonal t,
        (((Nat.factorial i : k)⁻¹ * (Nat.factorial (p - i) : k)⁻¹) • (a ^ i * b ^ (p - i))) *
          (((Nat.factorial uv.1 : k)⁻¹ * (Nat.factorial uv.2 : k)⁻¹) • (a ^ uv.1 * b ^ uv.2)) =
        (((Nat.factorial i : k)⁻¹ * (Nat.factorial (p - i) : k)⁻¹ *
          (Nat.factorial uv.1 : k)⁻¹ * (Nat.factorial uv.2 : k)⁻¹) •
            (a ^ (i + uv.1) * b ^ ((p - i) + uv.2))) := by
      intro i _ uv _
      simp only [Algebra.smul_def, pow_add, map_mul]
      ring
    -- Use `Finset.sum_fiberwise_of_maps_to` on `Finset.Ioo 0 p ×ˢ Finset.antidiagonal t` -> `Finset.antidiagonal (p + t)`.
    rw [← Finset.sum_product']
    have hsum_eq :
        ∑ x ∈ Finset.Ioo 0 p ×ˢ Finset.antidiagonal t,
          (((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹) • (a ^ x.1 * b ^ (p - x.1))) *
            (((Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹) • (a ^ x.2.1 * b ^ x.2.2)) =
        ∑ x ∈ Finset.Ioo 0 p ×ˢ Finset.antidiagonal t,
          (((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹ *
            (Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹) •
              (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_product] at hx
      exact hterm_rew x.1 hx.1 x.2 hx.2
    rw [hsum_eq]
    let g : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun x => (x.1 + x.2.1, (p - x.1) + x.2.2)
    have hmaps : ∀ x ∈ Finset.Ioo 0 p ×ˢ Finset.antidiagonal t, g x ∈ Finset.antidiagonal (p + t) := by
      intro x hx
      rw [Finset.mem_product, Finset.mem_Ioo, Finset.mem_antidiagonal] at hx
      rw [Finset.mem_antidiagonal]
      dsimp [g]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    -- Discard `rs` with `rs.1 ≥ p` or `rs.2 ≥ p` because `a^rs.1 * b^rs.2 = 0`.
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun rs : ℕ × ℕ => rs.1 < p ∧ rs.2 < p)]
    have hzero_high : ∑ rs ∈ (Finset.antidiagonal (p + t)).filter (fun rs => ¬ (rs.1 < p ∧ rs.2 < p)),
        ∑ x ∈ (Finset.Ioo 0 p ×ˢ Finset.antidiagonal t).filter (fun x => g x = rs),
          (((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹ *
            (Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹) •
              (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) = 0 := by
      apply Finset.sum_eq_zero
      intro rs hrs
      rw [Finset.mem_filter] at hrs
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
      have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
      rw [hg1, hg2]
      have hor : p ≤ rs.1 ∨ p ≤ rs.2 := by omega
      rcases hor with h1 | h2
      · rw [← Nat.add_sub_of_le h1, pow_add, ha, zero_mul, zero_mul, smul_zero]
      · rw [← Nat.add_sub_of_le h2, pow_add, hb, zero_mul, mul_zero, smul_zero]
    rw [hzero_high, add_zero]
    -- Now for each `rs` with `rs.1 + rs.2 = p + t` and `rs.1 < p`, `rs.2 < p`, compute the fiber sum via Vandermonde!
    apply Finset.sum_congr rfl
    intro rs hrs
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hrs
    rcases hrs with ⟨hrsum, hrs1, hrs2⟩
    have hfiber : ∑ x ∈ (Finset.Ioo 0 p ×ˢ Finset.antidiagonal t).filter (fun x => g x = rs),
        (((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹ *
          (Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹) •
            (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) =
        (∑ x ∈ (Finset.Ioo 0 p ×ˢ Finset.antidiagonal t).filter (fun x => g x = rs),
          ((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹ *
            (Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹)) •
          (a ^ rs.1 * b ^ rs.2) := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [show x.1 + x.2.1 = rs.1 from congrArg Prod.fst hx.2,
        show (p - x.1) + x.2.2 = rs.2 from congrArg Prod.snd hx.2]
    rw [hfiber]
    congr 1
    -- Show the scalar sum equals `(rs.1!⁻¹ * rs.2!⁻¹)`.
    have hcoeff_eq :
        (∑ x ∈ (Finset.Ioo 0 p ×ˢ Finset.antidiagonal t).filter (fun x => g x = rs),
          ((Nat.factorial x.1 : k)⁻¹ * (Nat.factorial (p - x.1) : k)⁻¹ *
            (Nat.factorial x.2.1 : k)⁻¹ * (Nat.factorial x.2.2 : k)⁻¹)) =
        ((Nat.factorial rs.1 : k)⁻¹ * (Nat.factorial rs.2 : k)⁻¹) *
          ((∑ ij ∈ Finset.antidiagonal p, Nat.choose rs.1 ij.1 * Nat.choose rs.2 ij.2 : ℕ) : k) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      -- Restrict `antidiagonal p` to terms with `ij.1 ≤ rs.1` and `ij.2 ≤ rs.2` (others have `choose = 0`).
      have hzero_out : ∑ ij ∈ (Finset.antidiagonal p).filter (fun ij => ¬ (ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2)),
          ((Nat.factorial rs.1 : k)⁻¹ * (Nat.factorial rs.2 : k)⁻¹) *
            ((Nat.choose rs.1 ij.1 * Nat.choose rs.2 ij.2 : ℕ) : k) = 0 := by
        apply Finset.sum_eq_zero
        intro ij hij
        rw [Finset.mem_filter] at hij
        have hor : rs.1 < ij.1 ∨ rs.2 < ij.2 := by omega
        rcases hor with h1 | h2
        · rw [Nat.choose_eq_zero_of_lt h1]; simp
        · rw [Nat.choose_eq_zero_of_lt h2]; simp
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun ij : ℕ × ℕ => ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2),
        hzero_out, add_zero]
      refine Finset.sum_bij (fun x _ => (x.1, p - x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_antidiagonal] at hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
        have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
        refine ⟨by omega, by omega, by omega⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have hx1 : x₁.1 = x₂.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) heq
        have hg11 : x₁.1 + x₁.2.1 = rs.1 := congrArg Prod.fst hx₁.2
        have hg12 : (p - x₁.1) + x₁.2.2 = rs.2 := congrArg Prod.snd hx₁.2
        have hg21 : x₂.1 + x₂.2.1 = rs.1 := congrArg Prod.fst hx₂.2
        have hg22 : (p - x₂.1) + x₂.2.2 = rs.2 := congrArg Prod.snd hx₂.2
        ext <;> omega
      · intro ij hij
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        refine ⟨(ij.1, (rs.1 - ij.1, rs.2 - ij.2)), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_antidiagonal]
          dsimp
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
          dsimp [g]
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        · exact Prod.ext rfl (by dsimp; omega)
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_antidiagonal] at hx
        have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
        have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
        have hch1 : ((Nat.factorial rs.1 : k)⁻¹) * ((Nat.choose rs.1 x.1 : ℕ) : k) =
            ((Nat.factorial x.1 : k)⁻¹) * ((Nat.factorial x.2.1 : k)⁻¹) := by
          have hf := Nat.choose_mul_factorial_mul_factorial (show x.1 ≤ rs.1 by omega)
          have hsub : rs.1 - x.1 = x.2.1 := by omega
          rw [hsub] at hf
          have hcast := congrArg (fun m : ℕ => (m : k)) hf
          push_cast at hcast
          have hne1 : ((Nat.factorial rs.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime hrs1 ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne2 : ((Nat.factorial x.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne3 : ((Nat.factorial x.2.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          field_simp [hne1, hne2, hne3]
          linear_combination hcast
        have hch2 : ((Nat.factorial rs.2 : k)⁻¹) * ((Nat.choose rs.2 (p - x.1) : ℕ) : k) =
            ((Nat.factorial (p - x.1) : k)⁻¹) * ((Nat.factorial x.2.2 : k)⁻¹) := by
          have hf := Nat.choose_mul_factorial_mul_factorial (show p - x.1 ≤ rs.2 by omega)
          have hsub : rs.2 - (p - x.1) = x.2.2 := by omega
          rw [hsub] at hf
          have hcast := congrArg (fun m : ℕ => (m : k)) hf
          push_cast at hcast
          have hne1 : ((Nat.factorial rs.2 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime hrs2 ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne2 : ((Nat.factorial (p - x.1) : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne3 : ((Nat.factorial x.2.2 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          field_simp [hne1, hne2, hne3]
          linear_combination hcast
        push_cast
        calc
          ((Nat.factorial x.1 : k)⁻¹) * ((Nat.factorial (p - x.1) : k)⁻¹) *
              ((Nat.factorial x.2.1 : k)⁻¹) * ((Nat.factorial x.2.2 : k)⁻¹)
              = (((Nat.factorial x.1 : k)⁻¹) * ((Nat.factorial x.2.1 : k)⁻¹)) *
                (((Nat.factorial (p - x.1) : k)⁻¹) * ((Nat.factorial x.2.2 : k)⁻¹)) := by ring
          _ = (((Nat.factorial rs.1 : k)⁻¹) * ((Nat.choose rs.1 x.1 : ℕ) : k)) *
                (((Nat.factorial rs.2 : k)⁻¹) * ((Nat.choose rs.2 (p - x.1) : ℕ) : k)) := by
                  rw [← hch1, ← hch2]
          _ = ((Nat.factorial rs.1 : k)⁻¹) * ((Nat.factorial rs.2 : k)⁻¹) *
                (((Nat.choose rs.1 x.1 : ℕ) : k) * ((Nat.choose rs.2 (p - x.1) : ℕ) : k)) := by ring
    rw [hcoeff_eq, ← Nat.add_choose_eq, hrsum, choose_add_prime_mod hprime ht_lt, mul_one]
  -- Step 4: Combine `hlow + hhigh = hprod_expand` by fiberwise sum over `r + s ∈ range (2 * p - 1)`.
  rw [hhigh, hlow, hprod_expand, ← Finset.sum_product']
  have hmaps_all : ∀ rs ∈ Finset.range p ×ˢ Finset.range p, rs.1 + rs.2 ∈ Finset.range (2 * p - 1) := by
    intro rs hrs
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_all]
  have hrange_split : 2 * p - 1 = p + (p - 1) := by have := hprime.pos; omega
  rw [hrange_split, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext rs
    simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext rs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range]
    omega

private lemma truncLog_mul (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x y : R} (hx : x ^ p = 1) (hy : y ^ p = 1) :
    truncLog p (k := k) (x * y) =
      truncLog p (k := k) x + truncLog p (k := k) y -
        wittCross p (truncLog p (k := k) x) (truncLog p (k := k) y) := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  set a := truncLog p (k := k) x
  set b := truncLog p (k := k) y
  have ha : a ^ p = 0 := truncLog_pow_prime_eq_zero p (k := k) hx
  have hb : b ^ p = 0 := truncLog_pow_prime_eq_zero p (k := k) hy
  have hH_pow : wittCross p a b ^ p = 0 := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hsplit : wittCross p a b ^ p = wittCross p a b ^ 2 * wittCross p a b ^ (p - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hp2]
    rw [hsplit, wittCross_sq_eq_zero p ha hb, zero_mul]
  have habH_pow : (a + b - wittCross p a b) ^ p = 0 := by
    rw [sub_pow_char, add_pow_char, ha, hb, hH_pow, add_zero, sub_zero]
  have hexp : truncExp p (k := k) (a + b - wittCross p a b) = x * y := by
    rw [truncExp_add_sub_wittCross p ha hb, truncExp_truncLog p hx, truncExp_truncLog p hy]
  rw [← hexp, truncLog_truncExp p habH_pow]

/-! ## Section 3: Universal test algebras, classification, and Dieudonné module structure -/

private lemma existsUnique_isPthRootSeq (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] (c : k) :
    ∃! r : ℕ → k, IsPthRootSeq p c r := by
  have : ExpChar k p := ExpChar.prime hp.out
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have hbij : Function.Bijective (fun x : k => x ^ p) := PerfectRing.bijective_frobenius
  let invF : k → k := Function.surjInv hbij.2
  have hinvF : ∀ a : k, (invF a) ^ p = a := fun a => Function.surjInv_eq hbij.2 a
  let r : ℕ → k := Nat.rec c (fun _ prev => invF prev)
  refine ⟨r, ⟨rfl, fun n => hinvF (r n)⟩, ?_⟩
  intro r' ⟨hr0, hrsucc⟩
  funext n
  induction n with
  | zero => exact hr0
  | succ m ih =>
    apply hbij.1
    calc
      r' (m + 1) ^ p = r' m := hrsucc m
      _ = r m := ih
      _ = r (m + 1) ^ p := (hinvF (r m)).symm

private lemma isWittCovector_of_principal_p_nilpotent (p : ℕ) {R : Type*} [CommRing R]
    (a : ℕ → R) (α : ℕ → R) (x : R) (hx : x ^ p = 0) (ha : ∀ n, a n = α n * x) :
    IsWittCovector a := by
  refine ⟨0, p, ?_⟩
  have hle : Ideal.span { z : R | ∃ n : ℕ, 0 ≤ n ∧ z = a n } ≤ Ideal.span {x} := by
    rw [Ideal.span_le]
    intro z hz
    rcases hz with ⟨n, _, rfl⟩
    change a n ∈ Ideal.span {x}
    rw [Ideal.mem_span_singleton, ha n]
    exact dvd_mul_left x (α n)
  have hpow : Ideal.span { z : R | ∃ n : ℕ, 0 ≤ n ∧ z = a n } ^ p ≤ (Ideal.span {x}) ^ p :=
    Ideal.pow_right_mono hle p
  have hbot : (Ideal.span {x}) ^ p = ⊥ := by
    rw [Ideal.span_singleton_pow, hx, Ideal.span_singleton_eq_bot]
  exact le_bot_iff.mp (hpow.trans_eq hbot)

private lemma isCWAdd_scaled_truncLog (p : ℕ) [hp : Fact (Nat.Prime p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    (r : ℕ → k) (hr : ∀ n, r (n + 1) ^ p = r n) (x y : MuP p R) :
    IsCWAdd p
      (fun n => r n • truncLog p (k := k) x.1)
      (fun n => r n • truncLog p (k := k) y.1)
      (fun n => r n • truncLog p (k := k) (MuP.mul x y).1) := by
  intro n
  refine ⟨1, fun m hm => ?_⟩
  have hx := truncLog_pow_prime_eq_zero p (k := k) x.2
  have hy := truncLog_pow_prime_eq_zero p (k := k) y.2
  rw [peval_wittAdd_of_principal_p_nilpotent p _ _
    (fun j => algebraMap k R (r j)) (fun j => algebraMap k R (r j))
    (truncLog p (k := k) x.1) (truncLog p (k := k) y.1)
    hx hy (fun j => Algebra.smul_def _ _) (fun j => Algebra.smul_def _ _) n m hm]
  change r n • truncLog p (k := k) (x.1 * y.1) = _
  rw [truncLog_mul p x.2 y.2, smul_sub, smul_add, wittCross, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [smul_pow, smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hpow : algebraMap k R (r (n + 1) ^ i) * algebraMap k R (r (n + 1) ^ (p - i)) =
      algebraMap k R (r n) := by
    rw [← map_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi.2), hr n]
  calc
    algebraMap k R (r n) * (↑(p.choose i / p) * truncLog p (k := k) x.1 ^ i *
        truncLog p (k := k) y.1 ^ (p - i))
        = ↑(p.choose i / p) * (algebraMap k R (r n) *
            (truncLog p (k := k) x.1 ^ i * truncLog p (k := k) y.1 ^ (p - i))) := by ring
    _ = ↑(p.choose i / p) *
          (algebraMap k R (r (n + 1) ^ i) * truncLog p (k := k) x.1 ^ i) *
          (algebraMap k R (r (n + 1) ^ (p - i)) * truncLog p (k := k) y.1 ^ (p - i)) := by
            rw [← hpow]; ring

private lemma truncLog_natural (p : ℕ) {k : Type u} [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : R) :
    f (truncLog p (k := k) x) = truncLog p (k := k) (f x) := by
  simp [truncLog, map_sum, map_smul, map_pow, map_sub, map_one]

private lemma truncExp_natural (p : ℕ) {k : Type u} [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (a : R) :
    f (truncExp p (k := k) a) = truncExp p (k := k) (f a) := by
  simp [truncExp, map_sum, map_smul, map_pow]

/-- Construction of `φ_c : MuPToCW p k` from a `p`-power root sequence `r`. -/
private def mkMuPToCW (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type u) [Field k] [CharP k p]
    (r : ℕ → k) (hr : ∀ n, r (n + 1) ^ p = r n) : MuPToCW p k where
  toFun := fun x n => r n • truncLog p (k := k) x.1
  is_covector := fun x =>
    isWittCovector_of_principal_p_nilpotent p _ (fun j => algebraMap k _ (r j))
      (truncLog p (k := k) x.1) (truncLog_pow_prime_eq_zero p x.2)
      (fun j => Algebra.smul_def _ _)
  map_mul := fun x y => isCWAdd_scaled_truncLog p r hr x y
  natural := fun f x n => by
    rw [map_smul, truncLog_natural]
    rfl

/-- Test algebra `R₁ = k[T] / (T^p)`. -/
private abbrev TestAlg1 (p : ℕ) (k : Type u) [Field k] : Type u :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p}

private lemma testAlg1_coeff_eq_of_mk_eq {p : ℕ} {k : Type u} [Field k]
    {P Q : Polynomial k}
    (h : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ p}) P : TestAlg1 p k) =
         Ideal.Quotient.mk _ Q)
    {j : ℕ} (hj : j < p) : P.coeff j = Q.coeff j := by
  have hsub : P - Q ∈ Ideal.span {(Polynomial.X : Polynomial k) ^ p} :=
    Ideal.Quotient.eq.mp h
  rw [Ideal.mem_span_singleton] at hsub
  have hc := coeff_eq_zero_of_X_pow_dvd hsub hj
  rw [Polynomial.coeff_sub] at hc
  exact sub_eq_zero.mp hc

/-- Test algebra `R₂ = k[Z₁, Z₂] / (Z₁^p, Z₂^p)`. -/
private abbrev TestAlg2 (p : ℕ) (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}

private lemma testAlg2_coeff_eq_zero_of_mem_span' {p : ℕ} {k : Type u} [Field k]
    {P : MvPolynomial (Fin 2) k}
    (hP : P ∈ Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}) :
    ∀ d : Fin 2 →₀ ℕ, d 0 < p → d 1 < p → MvPolynomial.coeff d P = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · intro g hg d h0 h1
    rcases hg with rfl | rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have : d 0 = p := by rw [← heq, Finsupp.single_eq_same]
        omega
      · rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have : d 1 = p := by rw [← heq, Finsupp.single_eq_same]
        omega
      · rfl
  · intro d _ _; simp
  · intro x y _ _ hx hy d h0 h1
    rw [MvPolynomial.coeff_add, hx d h0 h1, hy d h0 h1, add_zero]
  · intro a x _ hx d h0 h1
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro xy hxy
    rw [Finset.mem_antidiagonal] at hxy
    have hxy0 : xy.2 0 < p := by
      have hle : xy.2 0 ≤ d 0 := by rw [← hxy, Finsupp.coe_add, Pi.add_apply]; omega
      exact lt_of_le_of_lt hle h0
    have hxy1 : xy.2 1 < p := by
      have hle : xy.2 1 ≤ d 1 := by rw [← hxy, Finsupp.coe_add, Pi.add_apply]; omega
      exact lt_of_le_of_lt hle h1
    rw [hx xy.2 hxy0 hxy1, mul_zero]

private lemma testAlg2_coeff_eq_of_mk_eq {p : ℕ} {k : Type u} [Field k]
    {P Q : MvPolynomial (Fin 2) k}
    (h : (Ideal.Quotient.mk _ P : TestAlg2 p k) = Ideal.Quotient.mk _ Q)
    {d : Fin 2 →₀ ℕ} (h0 : d 0 < p) (h1 : d 1 < p) :
    MvPolynomial.coeff d P = MvPolynomial.coeff d Q := by
  have hsub := Ideal.Quotient.eq.mp h
  have hc := testAlg2_coeff_eq_zero_of_mem_span' hsub d h0 h1
  rw [MvPolynomial.coeff_sub] at hc
  exact sub_eq_zero.mp hc

/-- Every `φ : MuPToCW p k` vanishes on `1 ∈ μ_p(k)`. -/
private lemma map_one_eq_zero (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type u) [Field k]
    (φ : MuPToCW p k) :
    ∀ n : ℕ, φ.toFun (⟨1, one_pow p⟩ : MuP p k) n = 0 := by
  let oneMu : MuP p k := ⟨1, one_pow p⟩
  let y : ℕ → k := φ.toFun oneMu
  -- Since `y` is a Witt covector in a field `k`, there is `r` such that `y n = 0` for all `n ≥ r`.
  obtain ⟨r, ⟨N, hN⟩⟩ := φ.is_covector oneMu
  have htail : ∀ n, r ≤ n → y n = 0 := by
    intro n hn
    have hmem : y n ∈ Ideal.span { z : k | ∃ m : ℕ, r ≤ m ∧ z = y m } :=
      Ideal.subset_span ⟨n, hn, rfl⟩
    have hpow : (y n) ^ N ∈ (Ideal.span { z : k | ∃ m : ℕ, r ≤ m ∧ z = y m }) ^ N :=
      Ideal.pow_mem_pow hmem N
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
    exact eq_zero_of_pow_eq_zero hpow
  -- Downward induction from `r` shows `y n = 0` for all `n`.
  have hmul_eq : MuP.mul oneMu oneMu = oneMu :=
    Subtype.ext (mul_one 1)
  have hadd : IsCWAdd p y y y := by
    have h := φ.map_mul oneMu oneMu
    rwa [hmul_eq] at h
  suffices hdown : ∀ d : ℕ, ∀ n : ℕ, r ≤ n + d → y n = 0 by
    intro n
    exact hdown r n (Nat.le_add_left r n)
  intro d
  induction d with
  | zero =>
    intro n hn
    exact htail n (by simpa using hn)
  | succ d ih =>
    intro n hn
    obtain ⟨M, hM⟩ := hadd n
    let m := max M 1
    have hm1 : 1 ≤ m := le_max_right M 1
    have heq := hM m (le_max_left M 1)
    have hpref : ∀ j < m, y (n + m - j) = 0 := by
      intro j hj
      apply ih (n + m - j)
      omega
    rw [peval_wittAdd_of_prefix_zero p _ _ m hpref hpref] at heq
    simp only [Nat.add_sub_cancel] at heq
    have h0 : y n = y n + y n := heq
    exact left_eq_add.mp h0

/-- Exhaustiveness and uniqueness: every `φ : MuPToCW p k` is uniquely of the form
`x ↦ (n ↦ r n • truncLog p x.1)` for a unique `c ∈ k` and its `p`-power root sequence `r`. -/
private theorem classify_muPToCW (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] (φ : MuPToCW p k) :
    ∃! c : k, ∃ r : ℕ → k, IsPthRootSeq p c r ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (x : MuP p R) (n : ℕ),
        φ.toFun x n = r n • truncLog p (k := k) x.1 := by
  have hprime := hp.out
  -- Step 1: Evaluate `φ` on `R₁ = k[T]/(T^p)` at `eT = exp_p(T)`.
  let I₁ : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ p}
  let mk₁ : Polynomial k →ₐ[k] TestAlg1 p k := Ideal.Quotient.mkₐ k I₁
  let T : TestAlg1 p k := mk₁ Polynomial.X
  have hTp : T ^ p = 0 := by
    change (Ideal.Quotient.mk I₁ Polynomial.X) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let eT : MuP p (TestAlg1 p k) := ⟨truncExp p (k := k) T, truncExp_pow_prime_eq_one p hTp⟩
  -- For each `n`, pick a polynomial lift `P_n` of `φ.toFun eT n` and truncate to degree `< p`.
  have hex_Q : ∀ n : ℕ, ∃ Q : Polynomial k,
      (∀ j, p ≤ j → Q.coeff j = 0) ∧ mk₁ Q = φ.toFun eT n := by
    intro n
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (φ.toFun eT n)
    let Q : Polynomial k := ∑ j ∈ Finset.range p, Polynomial.C (P.coeff j) * Polynomial.X ^ j
    refine ⟨Q, ?_, ?_⟩
    · intro j hj
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [show j ≠ i by omega]
    · have hsub : P - Q ∈ I₁ := by
        rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
        intro j hj
        rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hj), sub_self]
      have hmk : mk₁ Q = mk₁ P := (Ideal.Quotient.eq.mpr hsub).symm
      rw [hmk]
      exact hP
  choose Q hQ_deg hQ_mk using hex_Q
  -- Step 2: Naturality gives `φ.toFun x n = aeval (truncLog p x.1) (Q n)` for all `R, x, n`.
  have hQ_nat : ∀ {R : Type u} [CommRing R] [Algebra k R] (x : MuP p R) (n : ℕ),
      φ.toFun x n = Polynomial.aeval (truncLog p (k := k) x.1) (Q n) := by
    intro R _ _ x n
    let a := truncLog p (k := k) x.1
    have ha : a ^ p = 0 := truncLog_pow_prime_eq_zero p x.2
    let ev : TestAlg1 p k →ₐ[k] R :=
      Ideal.Quotient.liftₐ I₁ (Polynomial.aeval a) (fun P hP => by
        rw [Ideal.mem_span_singleton] at hP
        rcases hP with ⟨S, rfl⟩
        simp [ha])
    have hev_T : ev T = a := by
      change Polynomial.aeval a Polynomial.X = a
      simp
    have hmap_eT : MuP.map ev eT = x := by
      apply Subtype.ext
      change ev (truncExp p (k := k) T) = x.1
      rw [truncExp_natural, hev_T, truncExp_truncLog p x.2]
    have hnat := φ.natural ev eT n
    rw [hmap_eT, ← hQ_mk n] at hnat
    exact hnat.symm
  -- Step 3: Constant term `Q n` is `0` by `map_one_eq_zero`.
  have hQ0 : ∀ n : ℕ, (Q n).coeff 0 = 0 := by
    intro n
    have h1 := hQ_nat (⟨1, one_pow p⟩ : MuP p k) n
    rw [map_one_eq_zero p k φ n] at h1
    have hlog1 : truncLog p (k := k) (1 : k) = 0 := by
      simp [truncLog]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [zero_pow (by omega), mul_zero]
    rw [hlog1] at h1
    have hev0 : Polynomial.aeval (0 : k) (Q n) = (Q n).coeff 0 := by
      simpa using (Polynomial.coeff_zero_eq_eval_zero (Q n)).symm
    rw [hev0] at h1
    exact h1.symm
  -- Step 4: Evaluate on `R₂ = k[Z₁, Z₂]/(Z₁^p, Z₂^p)` to force `Q n = C (c n) * X` and `c (n+1)^p = c n`.
  let I₂ : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}
  let mk₂ : MvPolynomial (Fin 2) k →ₐ[k] TestAlg2 p k := Ideal.Quotient.mkₐ k I₂
  let Z₁ : TestAlg2 p k := mk₂ (MvPolynomial.X 0)
  let Z₂ : TestAlg2 p k := mk₂ (MvPolynomial.X 1)
  have hZ₁p : Z₁ ^ p = 0 := by
    change (Ideal.Quotient.mk I₂ (MvPolynomial.X 0)) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hZ₂p : Z₂ ^ p = 0 := by
    change (Ideal.Quotient.mk I₂ (MvPolynomial.X 1)) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let u : MuP p (TestAlg2 p k) := ⟨truncExp p (k := k) Z₁, truncExp_pow_prime_eq_one p hZ₁p⟩
  let v : MuP p (TestAlg2 p k) := ⟨truncExp p (k := k) Z₂, truncExp_pow_prime_eq_one p hZ₂p⟩
  -- Compute `φ.toFun u`, `φ.toFun v`, `φ.toFun (MuP.mul u v)` in terms of `Q`.
  have hlog_u : truncLog p (k := k) u.1 = Z₁ := truncLog_truncExp p hZ₁p
  have hlog_v : truncLog p (k := k) v.1 = Z₂ := truncLog_truncExp p hZ₂p
  have hlog_uv : truncLog p (k := k) (MuP.mul u v).1 = Z₁ + Z₂ - wittCross p Z₁ Z₂ := by
    change truncLog p (k := k) (u.1 * v.1) = _
    rw [truncLog_mul p u.2 v.2, hlog_u, hlog_v]
  -- Each `Q n` is divisible by `X`, so `aeval Z₁ (Q n)` is a multiple of `Z₁`, etc.
  have hQ_dvd : ∀ n, ∃ S : Polynomial k, Q n = S * Polynomial.X := by
    intro n
    obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero (hQ0 n)
    exact ⟨S, by rw [mul_comm]; exact hS⟩
  choose Sq hSq using hQ_dvd
  -- Key functional equation in `R₂`:
  have hfunc_R2 : ∀ n : ℕ,
      Polynomial.aeval (Z₁ + Z₂ - wittCross p Z₁ Z₂) (Q n) =
        Polynomial.aeval Z₁ (Q n) + Polynomial.aeval Z₂ (Q n) -
          wittCross p (Polynomial.aeval Z₁ (Q (n + 1))) (Polynomial.aeval Z₂ (Q (n + 1))) := by
    intro n
    obtain ⟨M, hM⟩ := φ.map_mul u v n
    let m := max M 1
    have heq := hM m (le_max_left M 1)
    have ha : ∀ j, φ.toFun u j = Polynomial.aeval Z₁ (Sq j) * Z₁ := by
      intro j
      rw [hQ_nat u j, hlog_u, hSq j, map_mul, Polynomial.aeval_X]
    have hb : ∀ j, φ.toFun v j = Polynomial.aeval Z₂ (Sq j) * Z₂ := by
      intro j
      rw [hQ_nat v j, hlog_v, hSq j, map_mul, Polynomial.aeval_X]
    rw [peval_wittAdd_of_principal_p_nilpotent p _ _ _ _ Z₁ Z₂ hZ₁p hZ₂p ha hb n m
      (le_max_right M 1)] at heq
    rw [hQ_nat (MuP.mul u v) n, hlog_uv, hQ_nat u n, hlog_u, hQ_nat v n, hlog_v,
      hQ_nat u (n + 1), hlog_u, hQ_nat v (n + 1), hlog_v] at heq
    exact heq
  -- Lift the identity in `R₂` to `MvPolynomial (Fin 2) k`!
  let X0 : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let HX : MvPolynomial (Fin 2) k := wittCross p X0 X1
  have hmk₂_aeval : ∀ (P : Polynomial k) (A : MvPolynomial (Fin 2) k),
      mk₂ (Polynomial.aeval A P) = Polynomial.aeval (mk₂ A) P := by
    intro P A
    rw [Polynomial.aeval_algHom_apply]
  have hmk₂_HX : mk₂ HX = wittCross p Z₁ Z₂ := by
    simp [HX, wittCross, map_sum, map_mul, map_pow, Z₁, Z₂, X0, X1]
  -- Extract coefficients of `X0 ^ 1 * X1 ^ (d - 1)` for `2 ≤ d < p` to prove `(Q n).coeff d = 0`.
  have hQ_lin : ∀ n d, 2 ≤ d → d < p → (Q n).coeff d = 0 := by
    intro n d hd2 hdp
    let LHS : MvPolynomial (Fin 2) k := Polynomial.aeval (X0 + X1 - HX) (Q n)
    let RHS : MvPolynomial (Fin 2) k :=
      Polynomial.aeval X0 (Q n) + Polynomial.aeval X1 (Q n) -
        wittCross p (Polynomial.aeval X0 (Q (n + 1))) (Polynomial.aeval X1 (Q (n + 1)))
    have hmk_eq : mk₂ LHS = mk₂ RHS := by
      have hL : mk₂ LHS = Polynomial.aeval (Z₁ + Z₂ - wittCross p Z₁ Z₂) (Q n) := by
        rw [hmk₂_aeval, map_sub, map_add, hmk₂_HX]
      have hR : mk₂ RHS = Polynomial.aeval Z₁ (Q n) + Polynomial.aeval Z₂ (Q n) -
          wittCross p (Polynomial.aeval Z₁ (Q (n + 1))) (Polynomial.aeval Z₂ (Q (n + 1))) := by
        simp only [RHS, map_sub, map_add, hmk₂_aeval, wittCross, map_sum, map_mul, map_pow,
          map_natCast]
        rfl
      rw [hL, hR]
      exact hfunc_R2 n
    -- Target exponent `e = Finsupp.single 0 1 + Finsupp.single 1 (d - 1)`.
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (d - 1)
    have he0 : e 0 = 1 := by simp [e]
    have he1 : e 1 = d - 1 := by simp [e]
    have hce := testAlg2_coeff_eq_of_mk_eq hmk_eq (d := e) (by omega) (by omega)
    -- Helper: any polynomial in `MvPolynomial (Fin 2) k` whose monomials all have total degree `≥ p`
    -- has `coeff e = 0` (since `e 0 + e 1 = d < p`).
    have hdeg_zero : ∀ M : MvPolynomial (Fin 2) k,
        (∀ f : Fin 2 →₀ ℕ, MvPolynomial.coeff f M ≠ 0 → p ≤ f 0 + f 1) →
        MvPolynomial.coeff e M = 0 := by
      intro M hM
      by_contra hne
      have := hM e hne
      omega
    -- Show `coeff e RHS = 0`:
    have hRHS0 : MvPolynomial.coeff e RHS = 0 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add]
      have hX0_0 : MvPolynomial.coeff e (Polynomial.aeval X0 (Q n)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
        have hpow : MvPolynomial.coeff e (X0 ^ j) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            have : e 1 = 0 := by rw [← heq]; simp
            omega
          · rfl
        rw [hpow, mul_zero]
      have hX1_0 : MvPolynomial.coeff e (Polynomial.aeval X1 (Q n)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
        have hpow : MvPolynomial.coeff e (X1 ^ j) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            have : e 0 = 0 := by rw [← heq]; simp
            omega
          · rfl
        rw [hpow, mul_zero]
      have hcross0 : MvPolynomial.coeff e
          (wittCross p (Polynomial.aeval X0 (Q (n + 1))) (Polynomial.aeval X1 (Q (n + 1)))) = 0 := by
        rw [wittCross, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Ioo] at hi
        rw [hSq (n + 1), map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X,
          mul_pow, mul_pow]
        have hrew : ↑(p.choose i / p) * (Polynomial.aeval X0 (Sq (n + 1)) ^ i * X0 ^ i) *
            (Polynomial.aeval X1 (Sq (n + 1)) ^ (p - i) * X1 ^ (p - i)) =
            (↑(p.choose i / p) * Polynomial.aeval X0 (Sq (n + 1)) ^ i *
              Polynomial.aeval X1 (Sq (n + 1)) ^ (p - i)) * (X0 ^ i * X1 ^ (p - i)) := by ring
        rw [hrew, MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro xy hxy
        rw [Finset.mem_antidiagonal] at hxy
        have hm : MvPolynomial.coeff xy.2 (X0 ^ i * X1 ^ (p - i)) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            have hsum : xy.2 0 + xy.2 1 = p := by
              rw [← heq]
              simp
              omega
            have hle : xy.2 0 + xy.2 1 ≤ e 0 + e 1 := by
              have h0' : xy.2 0 ≤ e 0 := by
                rw [← hxy, Finsupp.coe_add, Pi.add_apply]; exact Nat.le_add_left _ _
              have h1' : xy.2 1 ≤ e 1 := by
                rw [← hxy, Finsupp.coe_add, Pi.add_apply]; exact Nat.le_add_left _ _
              omega
            omega
          · rfl
        rw [hm, mul_zero]
      rw [hX0_0, hX1_0, hcross0, add_zero, sub_zero]
    -- Show `coeff e LHS = (d : k) * (Q n).coeff d`:
    have hHX_deg : ∀ f : Fin 2 →₀ ℕ, MvPolynomial.coeff f HX ≠ 0 → p ≤ f 0 + f 1 := by
      intro f hf
      dsimp only [HX] at hf
      rw [wittCross, MvPolynomial.coeff_sum] at hf
      obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
      rw [Finset.mem_Ioo] at hi
      rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul] at hterm
      have hcast : ((Nat.choose p i / p : ℕ) : MvPolynomial (Fin 2) k) =
          MvPolynomial.C ((Nat.choose p i / p : ℕ) : k) := by simp
      rw [hcast, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial] at hterm
      split_ifs at hterm with heq
      · rw [← heq]
        simp
        omega
      · simp at hterm
    have hmul_HX_deg : ∀ (A : MvPolynomial (Fin 2) k) (f : Fin 2 →₀ ℕ),
        MvPolynomial.coeff f (A * HX) ≠ 0 → p ≤ f 0 + f 1 := by
      intro A f hf
      rw [MvPolynomial.coeff_mul] at hf
      obtain ⟨xy, hxy, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
      rw [Finset.mem_antidiagonal] at hxy
      have h2 := hHX_deg xy.2 (right_ne_zero_of_mul hterm)
      have hle : xy.2 0 + xy.2 1 ≤ f 0 + f 1 := by
        rw [← hxy, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]; omega
      omega
    have hpow_HX : ∀ j : ℕ, MvPolynomial.coeff e ((X0 + X1 - HX) ^ j) =
        MvPolynomial.coeff e ((X0 + X1) ^ j) := by
      intro j
      have hsub_dvd : HX ∣ (X0 + X1 - HX) ^ j - (X0 + X1) ^ j := by
        have h := sub_dvd_pow_sub_pow (X0 + X1 - HX) (X0 + X1) j
        have h1 : X0 + X1 - HX - (X0 + X1) = -HX := by ring
        rw [h1, neg_dvd] at h
        exact h
      rcases hsub_dvd with ⟨A, hA⟩
      have h0 : MvPolynomial.coeff e ((X0 + X1 - HX) ^ j - (X0 + X1) ^ j) = 0 := by
        rw [hA, mul_comm]
        exact hdeg_zero _ (hmul_HX_deg A)
      rw [MvPolynomial.coeff_sub] at h0
      exact sub_eq_zero.mp h0
    have hpow_add_e : ∀ j : ℕ, MvPolynomial.coeff e ((X0 + X1) ^ j) =
        if j = d then (d : k) else 0 := by
      intro j
      rw [add_pow, MvPolynomial.coeff_sum]
      have hterm : ∀ r ∈ Finset.range (j + 1),
          MvPolynomial.coeff e (X0 ^ r * X1 ^ (j - r) * ((j.choose r : ℕ) : MvPolynomial (Fin 2) k)) =
          if r = 1 ∧ j - r = d - 1 then ((j.choose r : ℕ) : k) else 0 := by
        intro r _
        have hcast : ((j.choose r : ℕ) : MvPolynomial (Fin 2) k) =
            MvPolynomial.C ((j.choose r : ℕ) : k) := (map_natCast MvPolynomial.C _).symm
        rw [mul_comm _ ((j.choose r : ℕ) : MvPolynomial (Fin 2) k), hcast,
          MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
        have heq_iff : Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) (j - r) = e ↔
            r = 1 ∧ j - r = d - 1 := by
          constructor
          · intro h
            have h0' := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
            have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
            simp [e] at h0' h1'
            exact ⟨h0', h1'⟩
          · rintro ⟨rfl, h2⟩
            ext i; fin_cases i <;> simp [e, h2]
        by_cases hcond : r = 1 ∧ j - r = d - 1
        · rw [if_pos (heq_iff.mpr hcond), if_pos hcond]; simp
        · rw [if_neg (mt heq_iff.mp hcond), if_neg hcond]; simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hjd : j = d
      · subst hjd
        have h1mem : 1 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 1]
        · simp [Nat.choose_one_right]
        · intro r _ hr1; simp [hr1]
        · intro h; exact absurd h1mem h
      · rw [if_neg hjd]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        split_ifs with hcond
        · exfalso; omega
        · rfl
    have hLHS_e : MvPolynomial.coeff e LHS = (d : k) * (Q n).coeff d := by
      have hQ_sum : Q n = ∑ j ∈ Finset.range p, Polynomial.C ((Q n).coeff j) * Polynomial.X ^ j := by
        ext j
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        by_cases hj : j < p
        · simp [Finset.mem_range.mpr hj]
        · simp [hj, hQ_deg n j (not_lt.mp hj)]
      have hLHS_sum : LHS = ∑ j ∈ Finset.range p,
          MvPolynomial.C ((Q n).coeff j) * (X0 + X1 - HX) ^ j := by
        dsimp [LHS]
        conv_lhs => rw [hQ_sum]
        simp [map_sum, map_mul, map_pow]
      rw [hLHS_sum, MvPolynomial.coeff_sum]
      have hd_mem : d ∈ Finset.range p := Finset.mem_range.mpr hdp
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.coeff_C_mul, hpow_HX d, hpow_add_e d, if_pos rfl, mul_comm]
      · intro j _ hjd
        rw [MvPolynomial.coeff_C_mul, hpow_HX j, hpow_add_e j, if_neg hjd, mul_zero]
      · intro h; exact absurd hd_mem h
    rw [hLHS_e, hRHS0] at hce
    have hd_ne : (d : k) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff k p d).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hdp)
    exact (mul_eq_zero.mp hce).resolve_left hd_ne
  -- Therefore `Q n = C (r n) * X` where `r n = (Q n).coeff 1`!
  let r : ℕ → k := fun n => (Q n).coeff 1
  have hQ_eq : ∀ n, Q n = Polynomial.C (r n) * Polynomial.X := by
    intro n
    ext j
    rw [Polynomial.coeff_C_mul_X]
    cases j with
    | zero =>
      rw [if_neg (by decide)]
      exact hQ0 n
    | succ m =>
      cases m with
      | zero =>
        rw [if_pos rfl]
      | succ t =>
        rw [if_neg (by omega)]
        by_cases hlt : t + 2 < p
        · exact hQ_lin n (t + 2) (by omega) hlt
        · exact hQ_deg n (t + 2) (not_lt.mp hlt)

  -- Step 5: Prove `r (n + 1) ^ p = r n` by looking at the `X0 ^ 1 * X1 ^ (p - 1)` coefficient!
  have hr_frob : ∀ n, r (n + 1) ^ p = r n := by
    intro n
    have hR2 := hfunc_R2 n
    rw [hQ_eq n, hQ_eq (n + 1)] at hR2
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def] at hR2
    -- Simplify `wittCross p (r (n + 1) • Z₁) (r (n + 1) • Z₂) = r (n + 1) ^ p • wittCross p Z₁ Z₂`.
    have hcross_scale : wittCross p (r (n + 1) • Z₁) (r (n + 1) • Z₂) =
        r (n + 1) ^ p • wittCross p Z₁ Z₂ := by
      unfold wittCross
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Ioo] at hi
      rw [smul_pow, smul_pow, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
        ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi.2)]
    rw [hcross_scale, smul_sub, smul_add] at hR2
    have hdiff : (r (n + 1) ^ p - r n) • wittCross p Z₁ Z₂ = 0 := by
      rw [sub_smul]
      linear_combination hR2
    -- Lift to `MvPolynomial (Fin 2) k` and extract coefficient of `X0 ^ 1 * X1 ^ (p - 1)`.
    have hmk_zero : mk₂ (MvPolynomial.C (r (n + 1) ^ p - r n) * HX) = mk₂ 0 := by
      rw [map_mul, map_zero, hmk₂_HX]
      have hc : mk₂ (MvPolynomial.C (r (n + 1) ^ p - r n)) =
          algebraMap k (TestAlg2 p k) (r (n + 1) ^ p - r n) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [hc, ← Algebra.smul_def]
      exact hdiff
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (p - 1)
    have hce := testAlg2_coeff_eq_of_mk_eq hmk_zero (d := e)
      (by simp [e, hprime.one_lt]) (by simp [e]; have := hprime.pos; omega)
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul] at hce
    have hHX_e : MvPolynomial.coeff e HX = 1 := by
      dsimp only [HX]
      rw [wittCross, MvPolynomial.coeff_sum]
      have h1mem : 1 ∈ Finset.Ioo 0 p := Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hprime.one_lt⟩
      rw [Finset.sum_eq_single 1]
      · have hch1 : Nat.choose p 1 / p = 1 := by
          rw [Nat.choose_one_right, Nat.div_self hprime.pos]
        rw [hch1, Nat.cast_one, one_mul, pow_one]
        dsimp only [X0, X1]
        rw [MvPolynomial.X_pow_eq_monomial]
        change MvPolynomial.coeff e
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : k) *
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (p - 1)) (1 : k)) = 1
        rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
        simp [e]
      · intro i hi hi1
        rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul]
        have hcast : ((Nat.choose p i / p : ℕ) : MvPolynomial (Fin 2) k) =
            MvPolynomial.C ((Nat.choose p i / p : ℕ) : k) := by simp
        rw [hcast, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp [e] at this
          exact hi1 this
        · simp
      · intro h; exact absurd h1mem h
    rw [hHX_e, mul_one] at hce
    exact sub_eq_zero.mp hce
  -- Step 6: Package existence and uniqueness of `c = r 0`.
  refine ⟨r 0, ⟨r, ⟨rfl, hr_frob⟩, ?_⟩, ?_⟩
  · intro R _ _ x n
    rw [hQ_nat x n, hQ_eq n, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def]
  · intro c' ⟨r', ⟨hr'0, _⟩, hrep'⟩
    have h1 := hrep' eT 0
    have h2 : φ.toFun eT 0 = r 0 • T := by
      rw [hQ_nat eT 0, hQ_eq 0, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, truncLog_truncExp p hTp]
    rw [truncLog_truncExp p hTp] at h1
    have hT_eq : r' 0 • T = r 0 • T := h1.symm.trans h2
    have hmk_eq : mk₁ (Polynomial.C (r' 0) * Polynomial.X) =
        mk₁ (Polynomial.C (r 0) * Polynomial.X) := by
      rw [map_mul, map_mul]
      have h1' : mk₁ (Polynomial.C (r' 0)) = algebraMap k (TestAlg1 p k) (r' 0) := by
        rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
      have h2' : mk₁ (Polynomial.C (r 0)) = algebraMap k (TestAlg1 p k) (r 0) := by
        rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
      rw [h1', h2', ← Algebra.smul_def, ← Algebra.smul_def]
      exact hT_eq
    have hc1 := testAlg1_coeff_eq_of_mk_eq hmk_eq (j := 1) hprime.one_lt
    simp only [Polynomial.coeff_C_mul_X, ↓reduceIte] at hc1
    rw [← hr'0, hc1]

end OMA.P_mo_460945

/-! ## Section 4: Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_460945.main := by
  intro p hp k _ _ _
  open OMA.S_mo_460945 OMA.P_mo_460945 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Explicit isomorphism `μ_p(R) ≃ A[p](R)` via `truncLog` and `truncExp`.
    intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨⟨fun _ => rfl, truncLog_pow_prime_eq_zero p x.2⟩, ?_, truncExp_truncLog p x.2⟩
      exact isWittCovector_of_principal_p_nilpotent p _ (fun _ => 1) (truncLog p (k := k) x.1)
        (truncLog_pow_prime_eq_zero p x.2) (fun _ => (one_mul _).symm)
    · intro a ⟨hconst, ha0⟩
      refine ⟨truncExp_pow_prime_eq_one p ha0, ?_⟩
      intro n
      have han : a n = a 0 := by
        induction n with
        | zero => rfl
        | succ m ih => exact (hconst m).symm.trans ih
      rw [han, truncLog_truncExp p ha0]
    · intro x y
      have h := isCWAdd_scaled_truncLog p (k := k) (R := R) (fun _ => (1 : k))
        (fun _ => one_pow p) x y
      simpa using h
  · -- Part 2: Existence and uniqueness of `p`-power root sequences in `k`.
    intro c
    exact existsUnique_isPthRootSeq p k c
  · -- Part 3: Construction of `φ_c : μ_p → CW_p` for every `c ∈ k`.
    intro c r hr
    exact ⟨mkMuPToCW p k r hr.2, fun _ _ => rfl⟩
  · -- Part 4: Exhaustiveness and uniqueness of the classification `Hom(μ_p, CW_p) ≃ k`.
    intro φ
    exact classify_muPToCW p k φ
  · -- Part 5: Dieudonné module structure (`+`, `F = 0`, `V = σ⁻¹`).
    intro c₁ c₂ r₁ r₂ r₁₂ hr₁ hr₂ hr₁₂ R _ _ x
    have hsum_seq : IsPthRootSeq p (c₁ + c₂) (fun n => r₁ n + r₂ n) := by
      refine ⟨by dsimp only; rw [hr₁.1, hr₂.1], fun n => ?_⟩
      rw [add_pow_char, hr₁.2 n, hr₂.2 n]
    have hr_eq : r₁₂ = fun n => r₁ n + r₂ n :=
      (existsUnique_isPthRootSeq p k (c₁ + c₂)).unique hr₁₂ hsum_seq
    refine ⟨?_, ?_, rfl⟩
    · intro n
      refine ⟨1, fun m hm => ?_⟩
      have hx := truncLog_pow_prime_eq_zero p (k := k) x.2
      rw [peval_wittAdd_of_principal_p_nilpotent p _ _
        (fun j => algebraMap k R (r₁ j)) (fun j => algebraMap k R (r₂ j))
        (truncLog p (k := k) x.1) (truncLog p (k := k) x.1)
        hx hx (fun j => Algebra.smul_def _ _) (fun j => Algebra.smul_def _ _) n m hm]
      have hcross0 : ∑ i ∈ Finset.Ioo 0 p,
          ((Nat.choose p i / p : ℕ) : R) * (r₁ (n + 1) • truncLog p (k := k) x.1) ^ i *
            (r₂ (n + 1) • truncLog p (k := k) x.1) ^ (p - i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Ioo] at hi
        rw [smul_pow, smul_pow, Algebra.smul_def, Algebra.smul_def]
        have hrew : ((Nat.choose p i / p : ℕ) : R) *
            (algebraMap k R (r₁ (n + 1) ^ i) * truncLog p (k := k) x.1 ^ i) *
            (algebraMap k R (r₂ (n + 1) ^ (p - i)) * truncLog p (k := k) x.1 ^ (p - i)) =
            ((Nat.choose p i / p : ℕ) : R) * algebraMap k R (r₁ (n + 1) ^ i) *
              algebraMap k R (r₂ (n + 1) ^ (p - i)) *
              (truncLog p (k := k) x.1 ^ (i + (p - i))) := by
          rw [pow_add]; ring
        rw [hrew, Nat.add_sub_of_le (Nat.le_of_lt hi.2), hx, mul_zero]
      rw [hcross0, sub_zero, hr_eq]
      exact add_smul (r₁ n) (r₂ n) (truncLog p (k := k) x.1)
    · funext n
      change (r₁ n • truncLog p (k := k) x.1) ^ p = 0
      rw [smul_pow, truncLog_pow_prime_eq_zero p x.2, smul_zero]
