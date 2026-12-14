import OMAStatements.S_mo_404515
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

open OMA.S_mo_404515

-- ============================================================
-- Section 1: Monomial & coordinate projection helpers on S2 = Q[X, Y]
-- ============================================================

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private theorem mon_apply_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

@[simp] private theorem mon_apply_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private theorem fin2_eq_mon (m : Fin 2 →₀ ℕ) : m = mon (m 0) (m 1) := by
  ext i
  fin_cases i <;> simp [mon]

private theorem mon_add (a1 b1 a2 b2 : ℕ) :
    mon a1 b1 + mon a2 b2 = mon (a1 + a2) (b1 + b2) := by
  ext i
  fin_cases i <;> simp [mon]

private theorem polyX_eq_monomial :
    polyX = MvPolynomial.monomial (mon 1 0) (1 : ℚ) := by
  have : mon 1 0 = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp [mon]
  rw [this]; rfl

private theorem polyY_eq_monomial :
    polyY = MvPolynomial.monomial (mon 0 1) (1 : ℚ) := by
  have : mon 0 1 = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [mon]
  rw [this]; rfl

private theorem polyX_pow_eq (n : ℕ) :
    polyX ^ n = MvPolynomial.monomial (mon n 0) (1 : ℚ) := by
  have : mon n 0 = Finsupp.single 0 n := by
    ext i; fin_cases i <;> simp [mon]
  rw [this, MvPolynomial.X_pow_eq_monomial]

private theorem polyY_pow_eq (n : ℕ) :
    polyY ^ n = MvPolynomial.monomial (mon 0 n) (1 : ℚ) := by
  have : mon 0 n = Finsupp.single 1 n := by
    ext i; fin_cases i <;> simp [mon]
  rw [this, MvPolynomial.X_pow_eq_monomial]

private theorem monomial_mul_monomial (a1 b1 a2 b2 : ℕ) (c1 c2 : ℚ) :
    MvPolynomial.monomial (mon a1 b1) c1 * MvPolynomial.monomial (mon a2 b2) c2 =
      MvPolynomial.monomial (mon (a1 + a2) (b1 + b2)) (c1 * c2) := by
  rw [MvPolynomial.monomial_mul, mon_add]

private theorem monomial_mem_veroneseBase (a b : ℕ) (c : ℚ) (ha : 3 ∣ a) (hb : 3 ∣ b) :
    MvPolynomial.monomial (mon a b) c ∈ veroneseBase := by
  intro m hm
  have hsub := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton.mp hsub]
  simpa [mon_apply_zero, mon_apply_one] using ⟨ha, hb⟩

private theorem monomial_mem_veroneseRing (a b : ℕ) (c : ℚ) (h : (a + b) % 3 = 0) :
    MvPolynomial.monomial (mon a b) c ∈ veroneseRing := by
  intro m hm
  have hsub := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton.mp hsub]
  simpa [mon_apply_zero, mon_apply_one] using h

private theorem monomial_mem_canonicalMod (a b : ℕ) (c : ℚ) (h : (a + b) % 3 = 1) :
    MvPolynomial.monomial (mon a b) c ∈ canonicalMod := by
  intro m hm
  have hsub := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton.mp hsub]
  simpa [mon_apply_zero, mon_apply_one] using h

private theorem coeff_mul_monomial_left (a b : ℕ) (c : ℚ) (f : S2) (k : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff k (MvPolynomial.monomial (mon a b) c * f) =
      if a ≤ k 0 ∧ b ≤ k 1 then c * MvPolynomial.coeff (mon (k 0 - a) (k 1 - b)) f else 0 := by
  rw [MvPolynomial.coeff_mul]
  split_ifs with h
  · rcases h with ⟨ha, hb⟩
    let k0 : Fin 2 →₀ ℕ := mon (k 0 - a) (k 1 - b)
    have hsum : mon a b + k0 = k := by
      ext i; fin_cases i <;> simp [k0, mon] <;> omega
    rw [Finset.sum_eq_single (mon a b, k0)]
    · simp [k0, MvPolynomial.coeff_monomial]
    · intro p hp hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exfalso
        apply hne
        have hp1 : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        have hp2 : p.1 = mon a b := h2.symm
        have hp1' : p.2 = k0 := by
          rw [hp2] at hp1
          ext i
          have hpi := congr_arg (fun g : Fin 2 →₀ ℕ => g i) hp1
          have hsi := congr_arg (fun g : Fin 2 →₀ ℕ => g i) hsum
          fin_cases i <;> dsimp only at hpi hsi ⊢ <;> simp [k0] at hpi hsi ⊢ <;> omega
        exact Prod.ext hp2 hp1'
      · simp
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr hsum)
  · apply Finset.sum_eq_zero
    intro p hp
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h2
    · exfalso
      have hp1 : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) hp1
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) hp1
      rw [← h2] at h0 h1
      simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one] at h0 h1
      exact h ⟨by omega, by omega⟩
    · simp

private theorem coeff_mul_monomial_right (f : S2) (a b : ℕ) (c : ℚ) (k : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff k (f * MvPolynomial.monomial (mon a b) c) =
      if a ≤ k 0 ∧ b ≤ k 1 then MvPolynomial.coeff (mon (k 0 - a) (k 1 - b)) f * c else 0 := by
  rw [mul_comm, coeff_mul_monomial_left]
  split_ifs <;> ring

/-- Coordinate projection of f in S2 onto the (a, b) mod 3 congruence class, shifted into A = Q[X^3, Y^3]. -/
private noncomputable def coordA (a b : ℕ) (f : S2) : S2 :=
  ∑ m ∈ f.support.filter (fun m => m 0 % 3 = a ∧ m 1 % 3 = b),
    MvPolynomial.monomial (mon (m 0 - a) (m 1 - b)) (MvPolynomial.coeff m f)

private theorem coeff_coordA {a b : ℕ} (ha : a < 3) (hb : b < 3) (f : S2) (k : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff k (coordA a b f) =
      if 3 ∣ k 0 ∧ 3 ∣ k 1 then MvPolynomial.coeff (k + mon a b) f else 0 := by
  unfold coordA
  rw [MvPolynomial.coeff_sum]
  split_ifs with hk
  · rcases hk with ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
    by_cases hmem : k + mon a b ∈ f.support
    · rw [Finset.sum_eq_single (k + mon a b)]
      · rw [MvPolynomial.coeff_monomial, if_pos]
        ext i; fin_cases i <;> simp [mon]
      · intro m hm hne
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          have hmf := (Finset.mem_filter.mp hm).2
          have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
          have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
          simp only [mon_apply_zero, mon_apply_one] at h0 h1
          ext i; fin_cases i
          · change m 0 = (k + mon a b) 0; simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero]; omega
          · change m 1 = (k + mon a b) 1; simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_one]; omega
        · rfl
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨hmem, ?_, ?_⟩
        · simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero]; omega
        · simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_one]; omega
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro m hm
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hmem
        have hmf := Finset.mem_filter.mp hm
        have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
        have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
        simp only [mon_apply_zero, mon_apply_one] at h0 h1
        have hmeq : m = k + mon a b := by
          ext i; fin_cases i
          · change m 0 = (k + mon a b) 0; simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero]; omega
          · change m 1 = (k + mon a b) 1; simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_one]; omega
        exact hmeq ▸ hmf.1
      · rfl
  · apply Finset.sum_eq_zero
    intro m hm
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hk
      have hmf := (Finset.mem_filter.mp hm).2
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
      simp only [mon_apply_zero, mon_apply_one] at h0 h1
      exact ⟨⟨(m 0 - a) / 3, by omega⟩, ⟨(m 1 - b) / 3, by omega⟩⟩
    · rfl

private theorem coordA_mem_veroneseBase {a b : ℕ} (ha : a < 3) (hb : b < 3) (f : S2) :
    coordA a b f ∈ veroneseBase := by
  intro k hk
  rw [MvPolynomial.mem_support_iff, coeff_coordA ha hb] at hk
  by_contra hnot
  rw [if_neg hnot] at hk
  exact hk rfl

private theorem coordA_zero {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    coordA a b 0 = 0 := by
  ext k
  rw [coeff_coordA ha hb]
  simp

private theorem coordA_add {a b : ℕ} (ha : a < 3) (hb : b < 3) (f g : S2) :
    coordA a b (f + g) = coordA a b f + coordA a b g := by
  ext k
  rw [MvPolynomial.coeff_add, coeff_coordA ha hb, coeff_coordA ha hb, coeff_coordA ha hb,
      MvPolynomial.coeff_add]
  split_ifs <;> simp

private theorem coordA_sum {a b : ℕ} (ha : a < 3) (hb : b < 3) {ι : Type*}
    (s : Finset ι) (F : ι → S2) :
    coordA a b (∑ i ∈ s, F i) = ∑ i ∈ s, coordA a b (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordA_zero ha hb]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coordA_add ha hb, ih]

private theorem coordA_mul_monomial_base {a b u v : ℕ} (ha : a < 3) (hb : b < 3)
    (hu : 3 ∣ u) (hv : 3 ∣ v) (c : ℚ) (f : S2) :
    coordA a b (MvPolynomial.monomial (mon u v) c * f) =
      MvPolynomial.monomial (mon u v) c * coordA a b f := by
  ext k
  rw [coeff_coordA ha hb, coeff_mul_monomial_left, coeff_mul_monomial_left]
  rcases hu with ⟨qu, rfl⟩
  rcases hv with ⟨qv, rfl⟩
  split_ifs with h1 h2 h3 h4
  · rw [coeff_coordA ha hb, if_pos]
    · congr 2
      ext i; fin_cases i <;> simp [mon] <;> omega
    · rcases h1 with ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
      exact ⟨⟨k0 - qu, by simp [mon]; omega⟩, ⟨k1 - qv, by simp [mon]; omega⟩⟩
  · exfalso
    rcases h1 with ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
    apply h3
    simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one] at h2
    exact ⟨by omega, by omega⟩
  · exfalso
    apply h2
    simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one]
    exact ⟨by omega, by omega⟩
  · rfl
  · rw [coeff_coordA ha hb, if_neg]
    · simp
    · intro hdiv
      apply h1
      rcases hdiv with ⟨⟨d0, hd0⟩, ⟨d1, hd1⟩⟩
      simp only [mon_apply_zero, mon_apply_one] at hd0 hd1
      exact ⟨⟨qu + d0, by omega⟩, ⟨qv + d1, by omega⟩⟩
  · rfl

private theorem coordA_mul_base {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (g : veroneseBase) (f : S2) :
    coordA a b (g.1 * f) = g.1 * coordA a b f := by
  have hsum : g.1 = ∑ m ∈ g.1.support, MvPolynomial.monomial m (MvPolynomial.coeff m g.1) :=
    MvPolynomial.as_sum g.1
  conv_lhs => rw [hsum, Finset.sum_mul]
  rw [coordA_sum ha hb]
  conv_rhs => rw [hsum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hdiv := g.2 m hm
  have hm' : MvPolynomial.monomial m (MvPolynomial.coeff m g.1) =
      MvPolynomial.monomial (mon (m 0) (m 1)) (MvPolynomial.coeff m g.1) := by
    rw [← fin2_eq_mon m]
  rw [hm']
  exact coordA_mul_monomial_base ha hb hdiv.1 hdiv.2 (MvPolynomial.coeff m g.1) f

-- ============================================================
-- Section 2: Part 1(a) - A = Q[X^3, Y^3] is isomorphic to Q[X, Y]
-- ============================================================

private noncomputable def veroneseBaseX3 : veroneseBase :=
  ⟨polyX ^ 3, by
    rw [polyX_pow_eq]
    exact monomial_mem_veroneseBase 3 0 1 (dvd_refl 3) (dvd_zero 3)⟩

private noncomputable def veroneseBaseY3 : veroneseBase :=
  ⟨polyY ^ 3, by
    rw [polyY_pow_eq]
    exact monomial_mem_veroneseBase 0 3 1 (dvd_zero 3) (dvd_refl 3)⟩

private noncomputable def baseFwd : S2 →ₐ[ℚ] veroneseBase :=
  MvPolynomial.aeval ![veroneseBaseX3, veroneseBaseY3]

private theorem baseFwd_val_monomial (a b : ℕ) (c : ℚ) :
    (baseFwd (MvPolynomial.monomial (mon a b) c)).1 =
      MvPolynomial.monomial (mon (3 * a) (3 * b)) c := by
  have hmon : MvPolynomial.monomial (mon a b) c =
      MvPolynomial.C c * polyX ^ a * polyY ^ b := by
    rw [polyX_pow_eq, polyY_pow_eq, MvPolynomial.C_eq_smul_one,
        show (1 : S2) = MvPolynomial.monomial (mon 0 0) (1 : ℚ) by
          have : mon 0 0 = 0 := by ext i; fin_cases i <;> simp [mon]
          rw [this, MvPolynomial.monomial_zero', map_one],
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        monomial_mul_monomial, monomial_mul_monomial]
    simp
  rw [hmon]
  have hx : (baseFwd polyX).1 = polyX ^ 3 := by
    simp [baseFwd, polyX, veroneseBaseX3]
  have hy : (baseFwd polyY).1 = polyY ^ 3 := by
    simp [baseFwd, polyY, veroneseBaseY3]
  have hc : (baseFwd (MvPolynomial.C c)).1 = MvPolynomial.C c := by
    change (baseFwd (algebraMap ℚ S2 c)).1 = MvPolynomial.C c
    rw [AlgHom.commutes]
    rfl
  simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, hx, hy, hc]
  rw [← pow_mul, ← pow_mul, polyX_pow_eq, polyY_pow_eq, MvPolynomial.C_eq_smul_one,
      show (1 : S2) = MvPolynomial.monomial (mon 0 0) (1 : ℚ) by
        have : mon 0 0 = 0 := by ext i; fin_cases i <;> simp [mon]
        rw [this, MvPolynomial.monomial_zero', map_one],
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      monomial_mul_monomial, monomial_mul_monomial]
  simp [Nat.mul_comm]

private noncomputable def baseInvFun (f : veroneseBase) : S2 :=
  ∑ m ∈ f.1.support,
    MvPolynomial.monomial (mon (m 0 / 3) (m 1 / 3)) (MvPolynomial.coeff m f.1)

private theorem baseInv_left (p : S2) : baseInvFun (baseFwd p) = p := by
  have hsum : p = ∑ m ∈ p.support, MvPolynomial.monomial m (MvPolynomial.coeff m p) :=
    MvPolynomial.as_sum p
  have hfwd : (baseFwd p).1 =
      ∑ m ∈ p.support, MvPolynomial.monomial (mon (3 * m 0) (3 * m 1)) (MvPolynomial.coeff m p) := by
    conv_lhs => rw [hsum]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    apply Finset.sum_congr rfl
    intro m _
    rw [show MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.monomial (mon (m 0) (m 1)) (MvPolynomial.coeff m p) by rw [← fin2_eq_mon m]]
    exact baseFwd_val_monomial (m 0) (m 1) (MvPolynomial.coeff m p)
  ext k
  unfold baseInvFun
  rw [MvPolynomial.coeff_sum]
  have hk_coeff : MvPolynomial.coeff (mon (3 * k 0) (3 * k 1)) (baseFwd p).1 =
      MvPolynomial.coeff k p := by
    rw [hfwd, MvPolynomial.coeff_sum]
    by_cases hmem : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro m _ hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne
        have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
        have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
        simp only [mon_apply_zero, mon_apply_one] at h0 h1
        ext i; fin_cases i
        · change m 0 = k 0; omega
        · change m 1 = k 1; omega
      · intro hnot; exact (hnot hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro m hm
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hmem
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
      simp only [mon_apply_zero, mon_apply_one] at h0 h1
      have : m = k := by
        ext i; fin_cases i
        · change m 0 = k 0; omega
        · change m 1 = k 1; omega
      rwa [← this]
  by_cases hmem : mon (3 * k 0) (3 * k 1) ∈ (baseFwd p).1.support
  · rw [Finset.sum_eq_single (mon (3 * k 0) (3 * k 1))]
    · rw [MvPolynomial.coeff_monomial, if_pos]
      · exact hk_coeff
      · ext i; fin_cases i <;> simp [mon]
    · intro m hm hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      have hdiv := (baseFwd p).2 m hm
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
      simp only [mon_apply_zero, mon_apply_one] at h0 h1
      rcases hdiv with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      ext i; fin_cases i
      · change m 0 = (mon (3 * k 0) (3 * k 1)) 0; simp only [mon_apply_zero]; omega
      · change m 1 = (mon (3 * k 0) (3 * k 1)) 1; simp only [mon_apply_one]; omega
    · intro hnot; exact (hnot hmem).elim
  · have hzero : MvPolynomial.coeff k p = 0 := by
      rw [← hk_coeff]
      exact MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero]
    apply Finset.sum_eq_zero
    intro m hm
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hmem
    have hdiv := (baseFwd p).2 m hm
    have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
    have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
    simp only [mon_apply_zero, mon_apply_one] at h0 h1
    rcases hdiv with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have : m = mon (3 * k 0) (3 * k 1) := by
      ext i; fin_cases i
      · change m 0 = (mon (3 * k 0) (3 * k 1)) 0; simp only [mon_apply_zero]; omega
      · change m 1 = (mon (3 * k 0) (3 * k 1)) 1; simp only [mon_apply_one]; omega
    rwa [← this]

private theorem baseInv_right (f : veroneseBase) : baseFwd (baseInvFun f) = f := by
  apply Subtype.ext
  unfold baseInvFun
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  conv_rhs => rw [MvPolynomial.as_sum f.1]
  apply Finset.sum_congr rfl
  intro m hm
  rw [baseFwd_val_monomial]
  rcases f.2 m hm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff m f.1)) ?_
  ext i; fin_cases i
  · change (mon (3 * (m 0 / 3)) (3 * (m 1 / 3))) 0 = m 0; simp only [mon_apply_zero]; omega
  · change (mon (3 * (m 0 / 3)) (3 * (m 1 / 3))) 1 = m 1; simp only [mon_apply_one]; omega

private theorem part1a_base_iso :
    ∃ e : S2 ≃ₐ[ℚ] veroneseBase, (e polyX).1 = polyX ^ 3 ∧ (e polyY).1 = polyY ^ 3 := by
  refine ⟨AlgEquiv.ofBijective baseFwd ⟨Function.LeftInverse.injective baseInv_left,
    Function.RightInverse.surjective baseInv_right⟩, ?_, ?_⟩
  · simp [baseFwd, polyX, veroneseBaseX3]
  · simp [baseFwd, polyY, veroneseBaseY3]

-- ============================================================
-- Section 3: Part 1(b) - R is integrally closed (normal)
-- ============================================================

private noncomputable def degMod (r : ℕ) (f : S2) : S2 :=
  ∑ m ∈ f.support.filter (fun m => (m 0 + m 1) % 3 = r),
    MvPolynomial.monomial m (MvPolynomial.coeff m f)

private theorem coeff_degMod (r : ℕ) (f : S2) (k : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff k (degMod r f) =
      if (k 0 + k 1) % 3 = r then MvPolynomial.coeff k f else 0 := by
  unfold degMod
  rw [MvPolynomial.coeff_sum]
  split_ifs with hr
  · by_cases hmem : k ∈ f.support
    · rw [Finset.sum_eq_single k]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro m _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hr⟩)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro m hm
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact (hmem (Finset.mem_filter.mp hm).1).elim
      · rfl
  · apply Finset.sum_eq_zero
    intro m hm
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · subst heq; exact (hr (Finset.mem_filter.mp hm).2).elim
    · rfl

private theorem degMod_decomp (f : S2) :
    f = degMod 0 f + degMod 1 f + degMod 2 f := by
  ext k
  simp only [MvPolynomial.coeff_add, coeff_degMod]
  have hlt : (k 0 + k 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ((k 0 + k 1) % 3) <;> simp

private theorem degMod_mul_mem (r : ℕ) (q : veroneseRing) (f : S2) :
    ∀ m ∈ (q.1 * degMod r f).support, (m 0 + m 1) % 3 = r % 3 := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul q.1 (degMod r f) hm) with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1 := q.2 m1 hm1
  have h2 : (m2 0 + m2 1) % 3 = r := by
    rw [MvPolynomial.mem_support_iff, coeff_degMod] at hm2
    by_contra hne
    rw [if_neg hne] at hm2
    exact hm2 rfl
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

private theorem mem_veroneseRing_of_mul_mem (q : veroneseRing) (hq : q ≠ 0) (s : S2)
    (hqs : q.1 * s ∈ veroneseRing) : s ∈ veroneseRing := by
  have hq1 : q.1 ≠ 0 := fun h => hq (Subtype.ext h)
  have hmul : q.1 * s = q.1 * degMod 0 s + q.1 * degMod 1 s + q.1 * degMod 2 s := by
    conv_lhs => rw [degMod_decomp s]
    ring
  have h1zero : q.1 * degMod 1 s = 0 := by
    ext k
    by_cases hk : (k 0 + k 1) % 3 = 1
    · have hqs0 : MvPolynomial.coeff k (q.1 * s) = 0 := by
        by_contra hne
        have hmem : k ∈ (q.1 * s).support := MvPolynomial.mem_support_iff.mpr hne
        have := hqs k hmem
        omega
      have h0z : MvPolynomial.coeff k (q.1 * degMod 0 s) = 0 := by
        by_contra hne
        have := degMod_mul_mem 0 q s k (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have h2z : MvPolynomial.coeff k (q.1 * degMod 2 s) = 0 := by
        by_contra hne
        have := degMod_mul_mem 2 q s k (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [hmul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h0z, h2z] at hqs0
      simpa using hqs0
    · by_contra hne
      have := degMod_mul_mem 1 q s k (MvPolynomial.mem_support_iff.mpr hne)
      exact hk (by simpa using this)
  have h2zero : q.1 * degMod 2 s = 0 := by
    ext k
    by_cases hk : (k 0 + k 1) % 3 = 2
    · have hqs0 : MvPolynomial.coeff k (q.1 * s) = 0 := by
        by_contra hne
        have hmem : k ∈ (q.1 * s).support := MvPolynomial.mem_support_iff.mpr hne
        have := hqs k hmem
        omega
      have h0z : MvPolynomial.coeff k (q.1 * degMod 0 s) = 0 := by
        by_contra hne
        have := degMod_mul_mem 0 q s k (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have h1z : MvPolynomial.coeff k (q.1 * degMod 1 s) = 0 := by
        by_contra hne
        have := degMod_mul_mem 1 q s k (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [hmul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h0z, h1z] at hqs0
      simpa using hqs0
    · by_contra hne
      have := degMod_mul_mem 2 q s k (MvPolynomial.mem_support_iff.mpr hne)
      exact hk (by simpa using this)
  have hs1 : degMod 1 s = 0 := (mul_eq_zero.mp h1zero).resolve_left hq1
  have hs2 : degMod 2 s = 0 := (mul_eq_zero.mp h2zero).resolve_left hq1
  have hs0 : s = degMod 0 s := by
    conv_lhs => rw [degMod_decomp s, hs1, hs2, add_zero, add_zero]
  intro m hm
  rw [hs0, MvPolynomial.mem_support_iff, coeff_degMod] at hm
  by_contra hne
  rw [if_neg hne] at hm
  exact hm rfl

private theorem part1b_normal : IsIntegrallyClosed veroneseRing := by
  rw [isIntegrallyClosed_iff (FractionRing veroneseRing)]
  intro x hx
  -- Lift the injective inclusion R -> S2 to FractionRing R -> FractionRing S2
  let g : veroneseRing →+* FractionRing S2 :=
    (algebraMap S2 (FractionRing S2)).comp veroneseRing.val.toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective S2 (FractionRing S2)).comp Subtype.val_injective
  let f : FractionRing veroneseRing →+* FractionRing S2 := IsFractionRing.lift hg
  have hf_alg : ∀ r : veroneseRing,
      f (algebraMap veroneseRing (FractionRing veroneseRing) r) =
      algebraMap S2 (FractionRing S2) r.1 := fun r =>
    IsFractionRing.lift_algebraMap hg r
  have hf_int : IsIntegral S2 (f x) := by
    rcases hx with ⟨P, hPmonic, hPeval⟩
    refine ⟨P.map veroneseRing.val.toRingHom, hPmonic.map _, ?_⟩
    have hcomp : (algebraMap S2 (FractionRing S2)).comp veroneseRing.val.toRingHom =
        f.comp (algebraMap veroneseRing (FractionRing veroneseRing)) :=
      RingHom.ext fun r => (hf_alg r).symm
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hPeval, map_zero]
  have hS2_ic : IsIntegrallyClosed S2 := UniqueFactorizationMonoid.instIsIntegrallyClosed
  rcases (isIntegrallyClosed_iff (FractionRing S2)).mp hS2_ic hf_int with ⟨s, hs⟩
  -- Write x = p / q in FractionRing R
  rcases IsLocalization.mk'_surjective (nonZeroDivisors veroneseRing) x with ⟨⟨p, q⟩, rfl⟩
  have hq0 : (q : veroneseRing) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
  have hqS : algebraMap S2 (FractionRing S2) (q : veroneseRing).1 *
      f (IsLocalization.mk' (FractionRing veroneseRing) p q) =
      algebraMap S2 (FractionRing S2) p.1 := by
    have hmk : algebraMap veroneseRing (FractionRing veroneseRing) q *
        IsLocalization.mk' (FractionRing veroneseRing) p q =
        algebraMap veroneseRing (FractionRing veroneseRing) p :=
      IsLocalization.mk'_spec' (FractionRing veroneseRing) p q
    have hmap := congr_arg f hmk
    rw [map_mul, hf_alg q, hf_alg p] at hmap
    exact hmap
  rw [← hs, ← map_mul] at hqS
  have hqs : (q : veroneseRing).1 * s = p.1 :=
    IsFractionRing.injective S2 (FractionRing S2) hqS
  have hs_mem : s ∈ veroneseRing :=
    mem_veroneseRing_of_mul_mem q hq0 s (hqs ▸ p.2)
  refine ⟨⟨s, hs_mem⟩, ?_⟩
  apply IsFractionRing.injective veroneseRing (FractionRing veroneseRing) |> fun _ => ?_
  have hmul_eq : algebraMap veroneseRing (FractionRing veroneseRing) q *
      algebraMap veroneseRing (FractionRing veroneseRing) ⟨s, hs_mem⟩ =
      algebraMap veroneseRing (FractionRing veroneseRing) q *
      IsLocalization.mk' (FractionRing veroneseRing) p q := by
    rw [← map_mul, IsLocalization.mk'_spec']
    congr 1
    exact Subtype.ext hqs
  have hq_nz : algebraMap veroneseRing (FractionRing veroneseRing) (q : veroneseRing) ≠ 0 := by
    intro h
    exact hq0 (IsFractionRing.injective veroneseRing (FractionRing veroneseRing) (by rw [map_zero]; exact h))
  exact mul_left_cancel₀ hq_nz hmul_eq

-- ============================================================
-- Section 4: Part 1(c) & 2(b) - Explicit A-bases of R and M_1
-- ============================================================

private theorem veroneseRing_decomp (f : veroneseRing) :
    f.1 = coordA 0 0 f.1 * 1 +
          coordA 2 1 f.1 * (polyX ^ 2 * polyY) +
          coordA 1 2 f.1 * (polyX * polyY ^ 2) := by
  have hx2y : polyX ^ 2 * polyY = MvPolynomial.monomial (mon 2 1) (1 : ℚ) := by
    rw [polyX_pow_eq, polyY_eq_monomial, monomial_mul_monomial]; simp
  have hxy2 : polyX * polyY ^ 2 = MvPolynomial.monomial (mon 1 2) (1 : ℚ) := by
    rw [polyX_eq_monomial, polyY_pow_eq, monomial_mul_monomial]; simp
  rw [mul_one, hx2y, hxy2]
  ext k
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_coordA (by decide) (by decide),
      coeff_mul_monomial_right, coeff_mul_monomial_right]
  by_cases hmem : k ∈ f.1.support
  · have hmod := f.2 k hmem
    have h0 : k 0 % 3 < 3 := Nat.mod_lt _ (by decide)
    have h1 : k 1 % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcase : (k 0 % 3 = 0 ∧ k 1 % 3 = 0) ∨ (k 0 % 3 = 2 ∧ k 1 % 3 = 1) ∨
        (k 0 % 3 = 1 ∧ k 1 % 3 = 2) := by omega
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hd0 : 3 ∣ k 0 := Nat.dvd_of_mod_eq_zero ha
      have hd1 : 3 ∣ k 1 := Nat.dvd_of_mod_eq_zero hb
      have hk0 : k + mon 0 0 = k := by ext i; fin_cases i <;> simp [mon]
      rw [if_pos ⟨hd0, hd1⟩, hk0]
      have h21 : (if 2 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 1)) (coordA 2 1 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      have h12 : (if 1 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 2)) (coordA 1 2 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h21, h12, add_zero, add_zero]
    · have hnd : ¬ (3 ∣ k 0 ∧ 3 ∣ k 1) := by intro h; rcases h.1 with ⟨q, hq⟩; omega
      rw [if_neg hnd, if_pos ⟨by omega, by omega⟩,
          coeff_coordA (by decide) (by decide), if_pos ⟨⟨(k 0 - 2) / 3, by simp [mon]; omega⟩,
          ⟨(k 1 - 1) / 3, by simp [mon]; omega⟩⟩]
      have hkeq : mon (k 0 - 2) (k 1 - 1) + mon 2 1 = k := by
        ext i; fin_cases i <;> simp [mon] <;> omega
      rw [hkeq, mul_one, zero_add]
      have h12 : (if 1 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 2)) (coordA 1 2 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h12, add_zero]
    · have hnd : ¬ (3 ∣ k 0 ∧ 3 ∣ k 1) := by intro h; rcases h.1 with ⟨q, hq⟩; omega
      rw [if_neg hnd]
      have h21 : (if 2 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 1)) (coordA 2 1 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h21, zero_add, if_pos ⟨by omega, by omega⟩,
          coeff_coordA (by decide) (by decide), if_pos ⟨⟨(k 0 - 1) / 3, by simp [mon]; omega⟩,
          ⟨(k 1 - 2) / 3, by simp [mon]; omega⟩⟩]
      have hkeq : mon (k 0 - 1) (k 1 - 2) + mon 1 2 = k := by
        ext i; fin_cases i <;> simp [mon] <;> omega
      rw [hkeq, mul_one, zero_add]
  · have hz : MvPolynomial.coeff k f.1 = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hz]
    have h00 : (if 3 ∣ k 0 ∧ 3 ∣ k 1 then MvPolynomial.coeff (k + mon 0 0) f.1 else 0) = 0 := by
      split_ifs
      · have hk0 : k + mon 0 0 = k := by ext i; fin_cases i <;> simp [mon]
        rw [hk0, hz]
      · rfl
    have h21 : (if 2 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 1)) (coordA 2 1 f.1) * 1 else 0) = 0 := by
      split_ifs with hle
      · rw [coeff_coordA (by decide) (by decide)]
        split_ifs
        · have hkeq : mon (k 0 - 2) (k 1 - 1) + mon 2 1 = k := by
            ext i; fin_cases i <;> simp [mon] <;> omega
          rw [hkeq, hz, zero_mul]
        · simp
      · rfl
    have h12 : (if 1 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 2)) (coordA 1 2 f.1) * 1 else 0) = 0 := by
      split_ifs with hle
      · rw [coeff_coordA (by decide) (by decide)]
        split_ifs
        · have hkeq : mon (k 0 - 1) (k 1 - 2) + mon 1 2 = k := by
            ext i; fin_cases i <;> simp [mon] <;> omega
          rw [hkeq, hz, zero_mul]
        · simp
      · rfl
    rw [h00, h21, h12, add_zero, add_zero]

private theorem canonicalMod_decomp (f : canonicalMod) :
    f.1 = coordA 1 0 f.1 * polyX +
          coordA 0 1 f.1 * polyY +
          coordA 2 2 f.1 * (polyX ^ 2 * polyY ^ 2) := by
  have hx2y2 : polyX ^ 2 * polyY ^ 2 = MvPolynomial.monomial (mon 2 2) (1 : ℚ) := by
    rw [polyX_pow_eq, polyY_pow_eq, monomial_mul_monomial]; simp
  rw [hx2y2, polyX_eq_monomial, polyY_eq_monomial]
  ext k
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_mul_monomial_right, coeff_mul_monomial_right, coeff_mul_monomial_right]
  by_cases hmem : k ∈ f.1.support
  · have hmod := f.2 k hmem
    have hcase : (k 0 % 3 = 1 ∧ k 1 % 3 = 0) ∨ (k 0 % 3 = 0 ∧ k 1 % 3 = 1) ∨
        (k 0 % 3 = 2 ∧ k 1 % 3 = 2) := by omega
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [if_pos ⟨by omega, by omega⟩, coeff_coordA (by decide) (by decide),
          if_pos ⟨⟨(k 0 - 1) / 3, by simp [mon]; omega⟩, ⟨k 1 / 3, by simp [mon]; omega⟩⟩]
      have hkeq : mon (k 0 - 1) (k 1 - 0) + mon 1 0 = k := by
        ext i; fin_cases i <;> simp [mon]; omega
      rw [hkeq, mul_one]
      have h01 : (if 0 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 0) (k 1 - 1)) (coordA 0 1 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      have h22 : (if 2 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 2)) (coordA 2 2 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h01, h22, add_zero, add_zero]
    · have h10 : (if 1 ≤ k 0 ∧ 0 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 0)) (coordA 1 0 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h10, zero_add, if_pos ⟨by omega, by omega⟩, coeff_coordA (by decide) (by decide),
          if_pos ⟨⟨k 0 / 3, by simp [mon]; omega⟩, ⟨(k 1 - 1) / 3, by simp [mon]; omega⟩⟩]
      have hkeq : mon (k 0 - 0) (k 1 - 1) + mon 0 1 = k := by
        ext i; fin_cases i <;> simp [mon]; omega
      rw [hkeq, mul_one]
      have h22 : (if 2 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 2)) (coordA 2 2 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h22, add_zero]
    · have h10 : (if 1 ≤ k 0 ∧ 0 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 0)) (coordA 1 0 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      have h01 : (if 0 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 0) (k 1 - 1)) (coordA 0 1 f.1) * 1 else 0) = 0 := by
        split_ifs with hle
        · rw [coeff_coordA (by decide) (by decide), if_neg]
          · simp
          · intro hdiv; rcases hdiv with ⟨⟨q0, hq0⟩, _⟩; simp [mon] at hq0; omega
        · rfl
      rw [h10, h01, zero_add, zero_add, if_pos ⟨by omega, by omega⟩,
          coeff_coordA (by decide) (by decide),
          if_pos ⟨⟨(k 0 - 2) / 3, by simp [mon]; omega⟩, ⟨(k 1 - 2) / 3, by simp [mon]; omega⟩⟩]
      have hkeq : mon (k 0 - 2) (k 1 - 2) + mon 2 2 = k := by
        ext i; fin_cases i <;> simp [mon] <;> omega
      rw [hkeq, mul_one]
  · have hz : MvPolynomial.coeff k f.1 = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hz]
    have h10 : (if 1 ≤ k 0 ∧ 0 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 1) (k 1 - 0)) (coordA 1 0 f.1) * 1 else 0) = 0 := by
      split_ifs with hle
      · rw [coeff_coordA (by decide) (by decide)]
        split_ifs
        · have hkeq : mon (k 0 - 1) (k 1 - 0) + mon 1 0 = k := by
            ext i; fin_cases i <;> simp [mon]; omega
          rw [hkeq, hz, zero_mul]
        · simp
      · rfl
    have h01 : (if 0 ≤ k 0 ∧ 1 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 0) (k 1 - 1)) (coordA 0 1 f.1) * 1 else 0) = 0 := by
      split_ifs with hle
      · rw [coeff_coordA (by decide) (by decide)]
        split_ifs
        · have hkeq : mon (k 0 - 0) (k 1 - 1) + mon 0 1 = k := by
            ext i; fin_cases i <;> simp [mon]; omega
          rw [hkeq, hz, zero_mul]
        · simp
      · rfl
    have h22 : (if 2 ≤ k 0 ∧ 2 ≤ k 1 then MvPolynomial.coeff (mon (k 0 - 2) (k 1 - 2)) (coordA 2 2 f.1) * 1 else 0) = 0 := by
      split_ifs with hle
      · rw [coeff_coordA (by decide) (by decide)]
        split_ifs
        · have hkeq : mon (k 0 - 2) (k 1 - 2) + mon 2 2 = k := by
            ext i; fin_cases i <;> simp [mon] <;> omega
          rw [hkeq, hz, zero_mul]
        · simp
      · rfl
    rw [h10, h01, h22, add_zero, add_zero]

private theorem coordA_of_base_mul_mon {a b c d : ℕ} (ha : a < 3) (hb : b < 3)
    (hc : c < 3) (hd : d < 3) (g : veroneseBase) :
    coordA a b (g.1 * MvPolynomial.monomial (mon c d) (1 : ℚ)) =
      if a = c ∧ b = d then g.1 else 0 := by
  rw [coordA_mul_base ha hb]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩
    have h1 : coordA a b (MvPolynomial.monomial (mon a b) (1 : ℚ)) = 1 := by
      ext k
      rw [coeff_coordA ha hb, MvPolynomial.coeff_one]
      split_ifs with hk h0 h0
      · subst h0
        rw [zero_add, MvPolynomial.coeff_monomial, if_pos rfl]
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro h
        apply h0
        have h0' := congr_arg (fun u : Fin 2 →₀ ℕ => u 0) h
        have h1' := congr_arg (fun u : Fin 2 →₀ ℕ => u 1) h
        simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one] at h0' h1'
        ext i; fin_cases i <;> simp <;> omega
      · exfalso; subst h0; exact hk ⟨dvd_zero 3, dvd_zero 3⟩
      · rfl
    rw [h1, mul_one]
  · have h0 : coordA a b (MvPolynomial.monomial (mon c d) (1 : ℚ)) = 0 := by
      ext k
      rw [coeff_coordA ha hb, MvPolynomial.coeff_zero]
      split_ifs with hk
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro h
        apply heq
        have h0' := congr_arg (fun u : Fin 2 →₀ ℕ => u 0) h
        have h1' := congr_arg (fun u : Fin 2 →₀ ℕ => u 1) h
        simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one] at h0' h1'
        rcases hk with ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
        exact ⟨by omega, by omega⟩
      · rfl
    rw [h0, mul_zero]

private noncomputable def elemX2Y : veroneseRing :=
  ⟨polyX ^ 2 * polyY, by
    rw [polyX_pow_eq, polyY_eq_monomial, monomial_mul_monomial]
    exact monomial_mem_veroneseRing 2 1 (1 * 1) (by decide)⟩

private noncomputable def elemXY2 : veroneseRing :=
  ⟨polyX * polyY ^ 2, by
    rw [polyX_eq_monomial, polyY_pow_eq, monomial_mul_monomial]
    exact monomial_mem_veroneseRing 1 2 (1 * 1) (by decide)⟩

private noncomputable def elemX2Y2 : canonicalMod :=
  ⟨polyX ^ 2 * polyY ^ 2, by
    rw [polyX_pow_eq, polyY_pow_eq, monomial_mul_monomial]
    exact monomial_mem_canonicalMod 2 2 (1 * 1) (by decide)⟩

private theorem part1c_ring_basis :
    ∃ b : Module.Basis (Fin 3) veroneseBase veroneseRing,
      (b 0).1 = 1 ∧ (b 1).1 = polyX ^ 2 * polyY ∧ (b 2).1 = polyX * polyY ^ 2 := by
  let e : veroneseRing ≃ₗ[veroneseBase] (Fin 3 → veroneseBase) :=
    { toFun := fun f i => match i with
        | ⟨0, _⟩ => ⟨coordA 0 0 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
        | ⟨1, _⟩ => ⟨coordA 2 1 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
        | ⟨2, _⟩ => ⟨coordA 1 2 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
      map_add' := fun f g => by
        funext i; fin_cases i <;> apply Subtype.ext
        · exact coordA_add (by decide) (by decide) f.1 g.1
        · exact coordA_add (by decide) (by decide) f.1 g.1
        · exact coordA_add (by decide) (by decide) f.1 g.1
      map_smul' := fun a f => by
        funext i; fin_cases i <;> apply Subtype.ext
        · exact coordA_mul_base (by decide) (by decide) a f.1
        · exact coordA_mul_base (by decide) (by decide) a f.1
        · exact coordA_mul_base (by decide) (by decide) a f.1
      invFun := fun v => v 0 • (1 : veroneseRing) + v 1 • elemX2Y + v 2 • elemXY2
      left_inv := fun f => by
        apply Subtype.ext
        change coordA 0 0 f.1 * 1 + coordA 2 1 f.1 * (polyX ^ 2 * polyY) +
          coordA 1 2 f.1 * (polyX * polyY ^ 2) = f.1
        exact (veroneseRing_decomp f).symm
      right_inv := fun v => by
        have h1 : (1 : S2) = MvPolynomial.monomial (mon 0 0) (1 : ℚ) := by
          have : mon 0 0 = 0 := by ext i; fin_cases i <;> simp [mon]
          rw [this, MvPolynomial.monomial_zero', map_one]
        have hx2y : polyX ^ 2 * polyY = MvPolynomial.monomial (mon 2 1) (1 : ℚ) := by
          rw [polyX_pow_eq, polyY_eq_monomial, monomial_mul_monomial]; simp
        have hxy2 : polyX * polyY ^ 2 = MvPolynomial.monomial (mon 1 2) (1 : ℚ) := by
          rw [polyX_eq_monomial, polyY_pow_eq, monomial_mul_monomial]; simp
        funext i; fin_cases i <;> apply Subtype.ext
        · change coordA 0 0 ((v 0).1 * 1 + (v 1).1 * (polyX ^ 2 * polyY) +
            (v 2).1 * (polyX * polyY ^ 2)) = (v 0).1
          rw [h1, hx2y, hxy2, coordA_add (by decide) (by decide),
              coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp
        · change coordA 2 1 ((v 0).1 * 1 + (v 1).1 * (polyX ^ 2 * polyY) +
            (v 2).1 * (polyX * polyY ^ 2)) = (v 1).1
          rw [h1, hx2y, hxy2, coordA_add (by decide) (by decide),
              coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp
        · change coordA 1 2 ((v 0).1 * 1 + (v 1).1 * (polyX ^ 2 * polyY) +
            (v 2).1 * (polyX * polyY ^ 2)) = (v 2).1
          rw [h1, hx2y, hxy2, coordA_add (by decide) (by decide),
              coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp }
  let b := Module.Basis.ofEquivFun e
  have hb : ∀ i, b i = e.symm (Pi.single i 1) := fun i => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Module.Basis.ofEquivFun_repr_apply e (b i) j, Module.Basis.repr_self]
    by_cases h : j = i <;> simp [h]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb 0]; change ((1 : veroneseBase).1 * 1 + (0 : veroneseBase).1 * (polyX ^ 2 * polyY) +
      (0 : veroneseBase).1 * (polyX * polyY ^ 2)) = 1; simp
  · rw [hb 1]; change ((0 : veroneseBase).1 * 1 + (1 : veroneseBase).1 * (polyX ^ 2 * polyY) +
      (0 : veroneseBase).1 * (polyX * polyY ^ 2)) = polyX ^ 2 * polyY; simp
  · rw [hb 2]; change ((0 : veroneseBase).1 * 1 + (0 : veroneseBase).1 * (polyX ^ 2 * polyY) +
      (1 : veroneseBase).1 * (polyX * polyY ^ 2)) = polyX * polyY ^ 2; simp

private theorem part2b_mod_basis :
    ∃ b : Module.Basis (Fin 3) veroneseBase canonicalMod,
      (b 0).1 = polyX ∧ (b 1).1 = polyY ∧ (b 2).1 = polyX ^ 2 * polyY ^ 2 := by
  let e : canonicalMod ≃ₗ[veroneseBase] (Fin 3 → veroneseBase) :=
    { toFun := fun f i => match i with
        | ⟨0, _⟩ => ⟨coordA 1 0 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
        | ⟨1, _⟩ => ⟨coordA 0 1 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
        | ⟨2, _⟩ => ⟨coordA 2 2 f.1, coordA_mem_veroneseBase (by decide) (by decide) f.1⟩
      map_add' := fun f g => by
        funext i; fin_cases i <;> apply Subtype.ext
        · exact coordA_add (by decide) (by decide) f.1 g.1
        · exact coordA_add (by decide) (by decide) f.1 g.1
        · exact coordA_add (by decide) (by decide) f.1 g.1
      map_smul' := fun a f => by
        funext i; fin_cases i <;> apply Subtype.ext
        · exact coordA_mul_base (by decide) (by decide) a f.1
        · exact coordA_mul_base (by decide) (by decide) a f.1
        · exact coordA_mul_base (by decide) (by decide) a f.1
      invFun := fun v => v 0 • elemX + v 1 • elemY + v 2 • elemX2Y2
      left_inv := fun f => by
        apply Subtype.ext
        change coordA 1 0 f.1 * polyX + coordA 0 1 f.1 * polyY +
          coordA 2 2 f.1 * (polyX ^ 2 * polyY ^ 2) = f.1
        exact (canonicalMod_decomp f).symm
      right_inv := fun v => by
        have hx2y2 : polyX ^ 2 * polyY ^ 2 = MvPolynomial.monomial (mon 2 2) (1 : ℚ) := by
          rw [polyX_pow_eq, polyY_pow_eq, monomial_mul_monomial]; simp
        funext i; fin_cases i <;> apply Subtype.ext
        · change coordA 1 0 ((v 0).1 * polyX + (v 1).1 * polyY +
            (v 2).1 * (polyX ^ 2 * polyY ^ 2)) = (v 0).1
          rw [hx2y2, polyX_eq_monomial, polyY_eq_monomial,
              coordA_add (by decide) (by decide), coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp
        · change coordA 0 1 ((v 0).1 * polyX + (v 1).1 * polyY +
            (v 2).1 * (polyX ^ 2 * polyY ^ 2)) = (v 1).1
          rw [hx2y2, polyX_eq_monomial, polyY_eq_monomial,
              coordA_add (by decide) (by decide), coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp
        · change coordA 2 2 ((v 0).1 * polyX + (v 1).1 * polyY +
            (v 2).1 * (polyX ^ 2 * polyY ^ 2)) = (v 2).1
          rw [hx2y2, polyX_eq_monomial, polyY_eq_monomial,
              coordA_add (by decide) (by decide), coordA_add (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
              coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
          simp }
  let b := Module.Basis.ofEquivFun e
  have hb : ∀ i, b i = e.symm (Pi.single i 1) := fun i => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Module.Basis.ofEquivFun_repr_apply e (b i) j, Module.Basis.repr_self]
    by_cases h : j = i <;> simp [h]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb 0]; change ((1 : veroneseBase).1 * polyX + (0 : veroneseBase).1 * polyY +
      (0 : veroneseBase).1 * (polyX ^ 2 * polyY ^ 2)) = polyX; simp
  · rw [hb 1]; change ((0 : veroneseBase).1 * polyX + (1 : veroneseBase).1 * polyY +
      (0 : veroneseBase).1 * (polyX ^ 2 * polyY ^ 2)) = polyY; simp
  · rw [hb 2]; change ((0 : veroneseBase).1 * polyX + (0 : veroneseBase).1 * polyY +
      (1 : veroneseBase).1 * (polyX ^ 2 * polyY ^ 2)) = polyX ^ 2 * polyY ^ 2; simp

-- ============================================================
-- Section 5: Part 1(d) - Isolated singularity: m^2 <= (X^3, Y^3)
-- ============================================================

private theorem part1d_radical :
    ∀ r ∈ maxIdeal, r ^ 2 ∈ Ideal.span ({veroneseX3, veroneseY3} : Set veroneseRing) := by
  intro r hr
  have hconst : MvPolynomial.constantCoeff r.1 = 0 := hr
  have hdeg_r : ∀ m ∈ r.1.support, 3 ≤ m 0 + m 1 := by
    intro m hm
    have hmod := r.2 m hm
    have hne : m ≠ 0 := by
      intro h0
      subst h0
      rw [MvPolynomial.mem_support_iff] at hm
      exact hm (by simpa [MvPolynomial.constantCoeff_eq] using hconst)
    have hpos : 0 < m 0 + m 1 := by
      by_contra hle
      apply hne
      ext i; fin_cases i <;> simp <;> omega
    omega
  have hdeg_r2 : ∀ m ∈ (r.1 ^ 2).support, 6 ≤ m 0 + m 1 := by
    intro m hm
    rw [sq] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul r.1 r.1 hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    have h1 := hdeg_r m1 hm1
    have h2 := hdeg_r m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  have hsum : r ^ 2 = ∑ m ∈ (r.1 ^ 2).support.attach,
      (⟨MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 (r.1 ^ 2)), by
        have hmod := (r ^ 2).2 m.1 m.2
        rw [fin2_eq_mon m.1]
        exact monomial_mem_veroneseRing (m.1 0) (m.1 1) _ hmod⟩ : veroneseRing) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change r.1 ^ 2 = _
    conv_lhs => rw [MvPolynomial.as_sum (r.1 ^ 2)]
    exact (Finset.sum_attach (r.1 ^ 2).support
      (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m (r.1 ^ 2)))).symm
  rw [hsum]
  apply Submodule.sum_mem
  intro m _
  have h6 := hdeg_r2 m.1 m.2
  have hmod := (r ^ 2).2 m.1 m.2
  by_cases ha : 3 ≤ m.1 0
  · let q : veroneseRing :=
      ⟨MvPolynomial.monomial (mon (m.1 0 - 3) (m.1 1)) (MvPolynomial.coeff m.1 (r.1 ^ 2)),
        monomial_mem_veroneseRing (m.1 0 - 3) (m.1 1) _ (by omega)⟩
    have heq : (⟨MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 (r.1 ^ 2)), by
        rw [fin2_eq_mon m.1]
        exact monomial_mem_veroneseRing (m.1 0) (m.1 1) _ hmod⟩ : veroneseRing) =
        q * veroneseX3 := by
      apply Subtype.ext
      change MvPolynomial.monomial m.1 _ =
        MvPolynomial.monomial (mon (m.1 0 - 3) (m.1 1)) _ * polyX ^ 3
      rw [polyX_pow_eq, monomial_mul_monomial, mul_one]
      refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff m.1 (r.1 ^ 2))) ?_
      ext i; fin_cases i
      · change m.1 0 = (mon (m.1 0 - 3 + 3) (m.1 1 + 0)) 0; simp only [mon_apply_zero]; omega
      · change m.1 1 = (mon (m.1 0 - 3 + 3) (m.1 1 + 0)) 1; simp only [mon_apply_one]; omega
    rw [heq]
    exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert veroneseX3 _))
  · have hb : 3 ≤ m.1 1 := by omega
    let q : veroneseRing :=
      ⟨MvPolynomial.monomial (mon (m.1 0) (m.1 1 - 3)) (MvPolynomial.coeff m.1 (r.1 ^ 2)),
        monomial_mem_veroneseRing (m.1 0) (m.1 1 - 3) _ (by omega)⟩
    have heq : (⟨MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 (r.1 ^ 2)), by
        rw [fin2_eq_mon m.1]
        exact monomial_mem_veroneseRing (m.1 0) (m.1 1) _ hmod⟩ : veroneseRing) =
        q * veroneseY3 := by
      apply Subtype.ext
      change MvPolynomial.monomial m.1 _ =
        MvPolynomial.monomial (mon (m.1 0) (m.1 1 - 3)) _ * polyY ^ 3
      rw [polyY_pow_eq, monomial_mul_monomial, mul_one]
      refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff m.1 (r.1 ^ 2))) ?_
      ext i; fin_cases i
      · change m.1 0 = (mon (m.1 0 + 0) (m.1 1 - 3 + 3)) 0; simp only [mon_apply_zero]; omega
      · change m.1 1 = (mon (m.1 0 + 0) (m.1 1 - 3 + 3)) 1; simp only [mon_apply_one]; omega
    rw [heq]
    exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

-- ============================================================
-- Section 6: Part 2(a) - Grothendieck duality M_1 ~= Hom_A(R, A)
-- ============================================================

private theorem coordA22_mul_elemXY2 (f : canonicalMod) :
    coordA 2 2 (f.1 * (polyX * polyY ^ 2)) = coordA 1 0 f.1 := by
  have hxy2 : polyX * polyY ^ 2 = MvPolynomial.monomial (mon 1 2) (1 : ℚ) := by
    rw [polyX_eq_monomial, polyY_pow_eq, monomial_mul_monomial]; simp
  rw [hxy2]
  ext k
  rw [coeff_coordA (by decide) (by decide), coeff_coordA (by decide) (by decide)]
  split_ifs with hk
  · rw [coeff_mul_monomial_right, if_pos]
    · rw [mul_one]
      congr 1
      ext i; fin_cases i <;> simp [mon]
    · simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one]; omega
  · rfl

private theorem coordA22_mul_elemX2Y (f : canonicalMod) :
    coordA 2 2 (f.1 * (polyX ^ 2 * polyY)) = coordA 0 1 f.1 := by
  have hx2y : polyX ^ 2 * polyY = MvPolynomial.monomial (mon 2 1) (1 : ℚ) := by
    rw [polyX_pow_eq, polyY_eq_monomial, monomial_mul_monomial]; simp
  rw [hx2y]
  ext k
  rw [coeff_coordA (by decide) (by decide), coeff_coordA (by decide) (by decide)]
  split_ifs with hk
  · rw [coeff_mul_monomial_right, if_pos]
    · rw [mul_one]
      congr 1
      ext i; fin_cases i <;> simp [mon]
    · simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one]; omega
  · rfl

private theorem part2a_grothendieck_duality :
    ∃ phi : canonicalMod ≃ₗ[veroneseBase] (veroneseRing →ₗ[veroneseBase] veroneseBase),
      ∀ (r : veroneseRing) (m : canonicalMod) (x : veroneseRing),
        phi (r • m) x = phi m (r * x) := by
  let toFun : canonicalMod → (veroneseRing →ₗ[veroneseBase] veroneseBase) := fun m =>
    { toFun := fun x => ⟨coordA 2 2 (m.1 * x.1), coordA_mem_veroneseBase (by decide) (by decide) _⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change coordA 2 2 (m.1 * (x.1 + y.1)) = coordA 2 2 (m.1 * x.1) + coordA 2 2 (m.1 * y.1)
        rw [mul_add, coordA_add (by decide) (by decide)]
      map_smul' := fun a x => by
        apply Subtype.ext
        change coordA 2 2 (m.1 * (a.1 * x.1)) = a.1 * coordA 2 2 (m.1 * x.1)
        rw [mul_left_comm, coordA_mul_base (by decide) (by decide)] }
  let invFun : (veroneseRing →ₗ[veroneseBase] veroneseBase) → canonicalMod := fun L =>
    L elemXY2 • elemX + L elemX2Y • elemY + L 1 • elemX2Y2
  have hleft : Function.LeftInverse invFun toFun := fun m => by
    apply Subtype.ext
    change coordA 2 2 (m.1 * (polyX * polyY ^ 2)) * polyX +
      coordA 2 2 (m.1 * (polyX ^ 2 * polyY)) * polyY +
      coordA 2 2 (m.1 * 1) * (polyX ^ 2 * polyY ^ 2) = m.1
    rw [coordA22_mul_elemXY2 m, coordA22_mul_elemX2Y m, mul_one]
    exact (canonicalMod_decomp m).symm
  have hright : Function.RightInverse invFun toFun := fun L => by
    ext x
    -- Decompose x over A = Q[X^3, Y^3] using veroneseRing_decomp
    have hx : x = (⟨coordA 0 0 x.1, coordA_mem_veroneseBase (by decide) (by decide) x.1⟩ : veroneseBase) • (1 : veroneseRing) +
        (⟨coordA 2 1 x.1, coordA_mem_veroneseBase (by decide) (by decide) x.1⟩ : veroneseBase) • elemX2Y +
        (⟨coordA 1 2 x.1, coordA_mem_veroneseBase (by decide) (by decide) x.1⟩ : veroneseBase) • elemXY2 := by
      apply Subtype.ext
      change x.1 = coordA 0 0 x.1 * 1 + coordA 2 1 x.1 * (polyX ^ 2 * polyY) +
        coordA 1 2 x.1 * (polyX * polyY ^ 2)
      exact veroneseRing_decomp x
    have h1 : toFun (invFun L) 1 = L 1 := by
      apply Subtype.ext
      change coordA 2 2 (((L elemXY2).1 * polyX + (L elemX2Y).1 * polyY +
        (L 1).1 * (polyX ^ 2 * polyY ^ 2)) * 1) = (L 1).1
      have hx2y2 : polyX ^ 2 * polyY ^ 2 = MvPolynomial.monomial (mon 2 2) (1 : ℚ) := by
        rw [polyX_pow_eq, polyY_pow_eq, monomial_mul_monomial]; simp
      rw [mul_one, hx2y2, polyX_eq_monomial, polyY_eq_monomial,
          coordA_add (by decide) (by decide), coordA_add (by decide) (by decide),
          coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
          coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide),
          coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]
      simp
    have h2 : toFun (invFun L) elemX2Y = L elemX2Y := by
      apply Subtype.ext
      change coordA 2 2 (((L elemXY2).1 * polyX + (L elemX2Y).1 * polyY +
        (L 1).1 * (polyX ^ 2 * polyY ^ 2)) * (polyX ^ 2 * polyY)) = (L elemX2Y).1
      have hm1 : polyX * (polyX ^ 2 * polyY) = veroneseBaseX3.1 * MvPolynomial.monomial (mon 0 1) (1 : ℚ) := by
        change polyX * (polyX ^ 2 * polyY) = polyX ^ 3 * MvPolynomial.monomial (mon 0 1) (1 : ℚ)
        rw [← polyY_eq_monomial]; ring
      have hm2 : polyY * (polyX ^ 2 * polyY) = MvPolynomial.monomial (mon 2 2) (1 : ℚ) := by
        rw [polyX_pow_eq, polyY_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]; simp
      have hm3 : (polyX ^ 2 * polyY ^ 2) * (polyX ^ 2 * polyY) =
          (veroneseBaseX3 * veroneseBaseY3).1 * MvPolynomial.monomial (mon 1 0) (1 : ℚ) := by
        change (polyX ^ 2 * polyY ^ 2) * (polyX ^ 2 * polyY) =
          (polyX ^ 3 * polyY ^ 3) * MvPolynomial.monomial (mon 1 0) (1 : ℚ)
        rw [← polyX_eq_monomial]; ring
      rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hm1, hm2, hm3,
          ← mul_assoc, ← mul_assoc,
          coordA_add (by decide) (by decide), coordA_add (by decide) (by decide)]
      have hterm1 : coordA 2 2 (((L elemXY2) * veroneseBaseX3).1 * MvPolynomial.monomial (mon 0 1) 1) = 0 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      have hterm2 : coordA 2 2 ((L elemX2Y).1 * MvPolynomial.monomial (mon 2 2) 1) = (L elemX2Y).1 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      have hterm3 : coordA 2 2 (((L 1) * (veroneseBaseX3 * veroneseBaseY3)).1 * MvPolynomial.monomial (mon 1 0) 1) = 0 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      change coordA 2 2 (((L elemXY2) * veroneseBaseX3).1 * MvPolynomial.monomial (mon 0 1) 1) +
        coordA 2 2 ((L elemX2Y).1 * MvPolynomial.monomial (mon 2 2) 1) +
        coordA 2 2 (((L 1) * (veroneseBaseX3 * veroneseBaseY3)).1 * MvPolynomial.monomial (mon 1 0) 1) = (L elemX2Y).1
      rw [hterm1, hterm2, hterm3, zero_add, add_zero]
    have h3 : toFun (invFun L) elemXY2 = L elemXY2 := by
      apply Subtype.ext
      change coordA 2 2 (((L elemXY2).1 * polyX + (L elemX2Y).1 * polyY +
        (L 1).1 * (polyX ^ 2 * polyY ^ 2)) * (polyX * polyY ^ 2)) = (L elemXY2).1
      have hm1 : polyX * (polyX * polyY ^ 2) = MvPolynomial.monomial (mon 2 2) (1 : ℚ) := by
        rw [polyX_eq_monomial, polyY_pow_eq, monomial_mul_monomial, monomial_mul_monomial]; simp
      have hm2 : polyY * (polyX * polyY ^ 2) = veroneseBaseY3.1 * MvPolynomial.monomial (mon 1 0) (1 : ℚ) := by
        change polyY * (polyX * polyY ^ 2) = polyY ^ 3 * MvPolynomial.monomial (mon 1 0) (1 : ℚ)
        rw [← polyX_eq_monomial]; ring
      have hm3 : (polyX ^ 2 * polyY ^ 2) * (polyX * polyY ^ 2) =
          (veroneseBaseX3 * veroneseBaseY3).1 * MvPolynomial.monomial (mon 0 1) (1 : ℚ) := by
        change (polyX ^ 2 * polyY ^ 2) * (polyX * polyY ^ 2) =
          (polyX ^ 3 * polyY ^ 3) * MvPolynomial.monomial (mon 0 1) (1 : ℚ)
        rw [← polyY_eq_monomial]; ring
      rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hm1, hm2, hm3,
          ← mul_assoc, ← mul_assoc,
          coordA_add (by decide) (by decide), coordA_add (by decide) (by decide)]
      have hterm1 : coordA 2 2 ((L elemXY2).1 * MvPolynomial.monomial (mon 2 2) 1) = (L elemXY2).1 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      have hterm2 : coordA 2 2 (((L elemX2Y) * veroneseBaseY3).1 * MvPolynomial.monomial (mon 1 0) 1) = 0 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      have hterm3 : coordA 2 2 (((L 1) * (veroneseBaseX3 * veroneseBaseY3)).1 * MvPolynomial.monomial (mon 0 1) 1) = 0 := by
        rw [coordA_of_base_mul_mon (by decide) (by decide) (by decide) (by decide)]; simp
      change coordA 2 2 ((L elemXY2).1 * MvPolynomial.monomial (mon 2 2) 1) +
        coordA 2 2 (((L elemX2Y) * veroneseBaseY3).1 * MvPolynomial.monomial (mon 1 0) 1) +
        coordA 2 2 (((L 1) * (veroneseBaseX3 * veroneseBaseY3)).1 * MvPolynomial.monomial (mon 0 1) 1) = (L elemXY2).1
      rw [hterm1, hterm2, hterm3, add_zero, add_zero]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_add, map_smul, h1, h2, h3]
  refine ⟨{
    toFun := toFun
    map_add' := fun m1 m2 => by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change coordA 2 2 ((m1.1 + m2.1) * x.1) = coordA 2 2 (m1.1 * x.1) + coordA 2 2 (m2.1 * x.1)
      rw [add_mul, coordA_add (by decide) (by decide)]
    map_smul' := fun a m => by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change coordA 2 2 ((a.1 * m.1) * x.1) = a.1 * coordA 2 2 (m.1 * x.1)
      rw [mul_assoc, coordA_mul_base (by decide) (by decide)]
    invFun := invFun
    left_inv := hleft
    right_inv := hright }, ?_⟩
  intro r m x
  apply Subtype.ext
  change coordA 2 2 ((r.1 * m.1) * x.1) = coordA 2 2 (m.1 * (r.1 * x.1))
  congr 1
  ring

-- ============================================================
-- Section 7: Part 2(c, d) - Non-Gorenstein & Q-Gorenstein index 3
-- ============================================================

private theorem coeff_deg1_smul (r : veroneseRing) (f : canonicalMod) (a b : ℕ) (hab : a + b = 1) :
    MvPolynomial.coeff (mon a b) (r.1 * f.1) =
      MvPolynomial.constantCoeff r.1 * MvPolynomial.coeff (mon a b) f.1 := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, mon a b)]
  · rw [MvPolynomial.constantCoeff_eq]
  · intro p hp hne
    by_cases hp1 : p.1 ∈ r.1.support
    · have hp1z : p.1 = 0 := by
        have hmod := r.2 p.1 hp1
        have hadd := Finset.mem_antidiagonal.mp hp
        have h0 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) hadd
        have h1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) hadd
        simp only [Finsupp.coe_add, Pi.add_apply, mon_apply_zero, mon_apply_one] at h0 h1
        have hle : p.1 0 + p.1 1 ≤ 1 := by omega
        ext i; fin_cases i <;> simp <;> omega
      exfalso
      apply hne
      have hadd := Finset.mem_antidiagonal.mp hp
      rw [hp1z, zero_add] at hadd
      exact Prod.ext hp1z hadd
    · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr (zero_add _))

private theorem part2c_not_gorenstein :
    ¬ Nonempty (canonicalMod ≃ₗ[veroneseRing] veroneseRing) := by
  rintro ⟨e⟩
  let f : canonicalMod := e.symm 1
  have hgen : ∀ g : canonicalMod, ∃ r : veroneseRing, r • f = g := fun g =>
    ⟨e g, by
      have : e (e g • f) = e g := by
        rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      exact e.injective this⟩
  rcases hgen elemX with ⟨r1, hr1⟩
  rcases hgen elemY with ⟨r2, hr2⟩
  have hx1 : MvPolynomial.coeff (mon 1 0) (r1.1 * f.1) = 1 := by
    have : r1.1 * f.1 = polyX := congr_arg Subtype.val hr1
    rw [this, polyX_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
  have hy1 : MvPolynomial.coeff (mon 0 1) (r1.1 * f.1) = 0 := by
    have : r1.1 * f.1 = polyX := congr_arg Subtype.val hr1
    rw [this, polyX_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
    intro h
    have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h
    simp [mon] at this
  have hy2 : MvPolynomial.coeff (mon 0 1) (r2.1 * f.1) = 1 := by
    have : r2.1 * f.1 = polyY := congr_arg Subtype.val hr2
    rw [this, polyY_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
  rw [coeff_deg1_smul r1 f 1 0 rfl] at hx1
  rw [coeff_deg1_smul r1 f 0 1 rfl] at hy1
  rw [coeff_deg1_smul r2 f 0 1 rfl] at hy2
  have hc1 : MvPolynomial.constantCoeff r1.1 ≠ 0 := by
    intro h; rw [h, zero_mul] at hx1; exact zero_ne_one hx1
  have hfy : MvPolynomial.coeff (mon 0 1) f.1 = 0 := (mul_eq_zero.mp hy1).resolve_left hc1
  rw [hfy, mul_zero] at hy2
  exact zero_ne_one hy2

private theorem part2d_q_gorenstein_index3 :
    ∀ f g h : canonicalMod, f.1 * g.1 * h.1 ∈ veroneseRing := by
  intro f g h m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul (f.1 * g.1) h.1 hm) with ⟨m12, hm12, m3, hm3, rfl⟩
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f.1 g.1 hm12) with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1 := f.2 m1 hm1
  have h2 := g.2 m2 hm2
  have h3 := h.2 m3 hm3
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

-- ============================================================
-- Section 8: Part 3 - M_1 (x)_R M_1 has nonzero m-torsion (depth 0)
-- ============================================================

private theorem part3a_t_nonzero :
    TensorProduct.tmul veroneseRing elemX elemY +
      TensorProduct.tmul veroneseRing (-elemY) elemX ≠ 0 := by
  -- Equip Q with the R-module structure via constantCoeff : R ->+* Q
  let : Module veroneseRing ℚ :=
    Module.compHom ℚ (MvPolynomial.constantCoeff.comp veroneseRing.val.toRingHom)
  let beta : canonicalMod →ₗ[veroneseRing] canonicalMod →ₗ[veroneseRing] ℚ :=
    { toFun := fun f =>
        { toFun := fun g =>
            MvPolynomial.coeff (mon 1 0) f.1 * MvPolynomial.coeff (mon 0 1) g.1
          map_add' := fun g1 g2 => by
            change MvPolynomial.coeff (mon 1 0) f.1 * MvPolynomial.coeff (mon 0 1) (g1.1 + g2.1) = _
            rw [MvPolynomial.coeff_add, mul_add]
          map_smul' := fun r g => by
            change MvPolynomial.coeff (mon 1 0) f.1 * MvPolynomial.coeff (mon 0 1) (r.1 * g.1) =
              MvPolynomial.constantCoeff r.1 *
                (MvPolynomial.coeff (mon 1 0) f.1 * MvPolynomial.coeff (mon 0 1) g.1)
            rw [coeff_deg1_smul r g 0 1 rfl]
            ring }
      map_add' := fun f1 f2 => by
        ext g
        change MvPolynomial.coeff (mon 1 0) (f1.1 + f2.1) * MvPolynomial.coeff (mon 0 1) g.1 =
          MvPolynomial.coeff (mon 1 0) f1.1 * MvPolynomial.coeff (mon 0 1) g.1 +
          MvPolynomial.coeff (mon 1 0) f2.1 * MvPolynomial.coeff (mon 0 1) g.1
        rw [MvPolynomial.coeff_add, add_mul]
      map_smul' := fun r f => by
        ext g
        change MvPolynomial.coeff (mon 1 0) (r.1 * f.1) * MvPolynomial.coeff (mon 0 1) g.1 =
          MvPolynomial.constantCoeff r.1 *
            (MvPolynomial.coeff (mon 1 0) f.1 * MvPolynomial.coeff (mon 0 1) g.1)
        rw [coeff_deg1_smul r f 1 0 rfl]
        ring }
  intro hzero
  have heval := congr_arg (TensorProduct.lift beta) hzero
  rw [map_add, map_zero, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at heval
  have h1 : beta elemX elemY = 1 := by
    change MvPolynomial.coeff (mon 1 0) polyX * MvPolynomial.coeff (mon 0 1) polyY = 1
    rw [polyX_eq_monomial, polyY_eq_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, if_pos rfl, if_pos rfl, mul_one]
  have h2 : beta (-elemY) elemX = 0 := by
    change MvPolynomial.coeff (mon 1 0) (-polyY) * MvPolynomial.coeff (mon 0 1) polyX = 0
    rw [MvPolynomial.coeff_neg, polyY_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
    · simp
    · intro h
      have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h
      simp [mon] at this
  rw [h1, h2, add_zero] at heval
  exact one_ne_zero heval

private theorem smul_t_eq_zero_monomial (a b : ℕ) (c : ℚ) (hmod : (a + b) % 3 = 0)
    (hpos : 0 < a + b) :
    (⟨MvPolynomial.monomial (mon a b) c, monomial_mem_veroneseRing a b c hmod⟩ : veroneseRing) •
      (TensorProduct.tmul veroneseRing elemX elemY +
        TensorProduct.tmul veroneseRing (-elemY) elemX) = 0 := by
  let r : veroneseRing := ⟨MvPolynomial.monomial (mon a b) c, monomial_mem_veroneseRing a b c hmod⟩
  by_cases ha : 1 ≤ a
  · let u : veroneseRing :=
      ⟨MvPolynomial.monomial (mon (a - 1) (b + 1)) c,
        monomial_mem_veroneseRing (a - 1) (b + 1) c (by omega)⟩
    have hry : r • elemY = u • elemX := by
      apply Subtype.ext
      change MvPolynomial.monomial (mon a b) c * polyY =
        MvPolynomial.monomial (mon (a - 1) (b + 1)) c * polyX
      rw [polyY_eq_monomial, polyX_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]
      refine congr_arg (fun e => MvPolynomial.monomial e (c * 1)) ?_
      ext i; fin_cases i
      · change (mon (a + 0) (b + 1)) 0 = (mon (a - 1 + 1) (b + 1 + 0)) 0; simp only [mon_apply_zero]; omega
      · change (mon (a + 0) (b + 1)) 1 = (mon (a - 1 + 1) (b + 1 + 0)) 1; simp only [mon_apply_one]
    calc r • (TensorProduct.tmul veroneseRing elemX elemY +
              TensorProduct.tmul veroneseRing (-elemY) elemX)
        = r • TensorProduct.tmul veroneseRing elemX elemY +
          r • TensorProduct.tmul veroneseRing (-elemY) elemX := smul_add _ _ _
      _ = TensorProduct.tmul veroneseRing elemX (r • elemY) +
          TensorProduct.tmul veroneseRing (-(r • elemY)) elemX := by
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul',
              show r • (-elemY) = -(r • elemY) from smul_neg r elemY]
      _ = TensorProduct.tmul veroneseRing elemX (u • elemX) +
          TensorProduct.tmul veroneseRing (-(u • elemX)) elemX := by rw [hry]
      _ = u • TensorProduct.tmul veroneseRing elemX elemX +
          u • TensorProduct.tmul veroneseRing (-elemX) elemX := by
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul',
              show -(u • elemX) = u • (-elemX) from (smul_neg u elemX).symm,
              ← TensorProduct.smul_tmul']
      _ = u • (TensorProduct.tmul veroneseRing elemX elemX +
               TensorProduct.tmul veroneseRing (-elemX) elemX) := (smul_add _ _ _).symm
      _ = u • TensorProduct.tmul veroneseRing (elemX + -elemX) elemX := by
          rw [TensorProduct.add_tmul]
      _ = 0 := by
          rw [show elemX + -elemX = 0 from add_neg_cancel elemX,
              TensorProduct.zero_tmul, smul_zero]
  · have hb : 1 ≤ b := by omega
    let u : veroneseRing :=
      ⟨MvPolynomial.monomial (mon (a + 1) (b - 1)) c,
        monomial_mem_veroneseRing (a + 1) (b - 1) c (by omega)⟩
    have hrx : r • elemX = u • elemY := by
      apply Subtype.ext
      change MvPolynomial.monomial (mon a b) c * polyX =
        MvPolynomial.monomial (mon (a + 1) (b - 1)) c * polyY
      rw [polyX_eq_monomial, polyY_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]
      refine congr_arg (fun e => MvPolynomial.monomial e (c * 1)) ?_
      ext i; fin_cases i
      · change (mon (a + 1) (b + 0)) 0 = (mon (a + 1 + 0) (b - 1 + 1)) 0; simp only [mon_apply_zero]
      · change (mon (a + 1) (b + 0)) 1 = (mon (a + 1 + 0) (b - 1 + 1)) 1; simp only [mon_apply_one]; omega
    calc r • (TensorProduct.tmul veroneseRing elemX elemY +
              TensorProduct.tmul veroneseRing (-elemY) elemX)
        = r • TensorProduct.tmul veroneseRing elemX elemY +
          r • TensorProduct.tmul veroneseRing (-elemY) elemX := smul_add _ _ _
      _ = TensorProduct.tmul veroneseRing (r • elemX) elemY +
          TensorProduct.tmul veroneseRing (-elemY) (r • elemX) := by
          have h1 : r • TensorProduct.tmul veroneseRing elemX elemY =
              TensorProduct.tmul veroneseRing (r • elemX) elemY :=
            TensorProduct.smul_tmul' r elemX elemY
          have h2 : r • TensorProduct.tmul veroneseRing (-elemY) elemX =
              TensorProduct.tmul veroneseRing (-elemY) (r • elemX) := by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
          rw [h1, h2]
      _ = TensorProduct.tmul veroneseRing (u • elemY) elemY +
          TensorProduct.tmul veroneseRing (-elemY) (u • elemY) := by rw [hrx]
      _ = u • TensorProduct.tmul veroneseRing elemY elemY +
          u • TensorProduct.tmul veroneseRing (-elemY) elemY := by
          rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
      _ = u • (TensorProduct.tmul veroneseRing elemY elemY +
               TensorProduct.tmul veroneseRing (-elemY) elemY) := (smul_add _ _ _).symm
      _ = u • TensorProduct.tmul veroneseRing (elemY + -elemY) elemY := by
          rw [TensorProduct.add_tmul]
      _ = 0 := by
          rw [show elemY + -elemY = 0 from add_neg_cancel elemY,
              TensorProduct.zero_tmul, smul_zero]

private theorem part3b_annihilated_by_maxIdeal :
    ∀ r ∈ maxIdeal,
      r • (TensorProduct.tmul veroneseRing elemX elemY +
        TensorProduct.tmul veroneseRing (-elemY) elemX) = 0 := by
  intro r hr
  have hconst : MvPolynomial.constantCoeff r.1 = 0 := hr
  let t := TensorProduct.tmul veroneseRing elemX elemY +
    TensorProduct.tmul veroneseRing (-elemY) elemX
  have hr_sum : r = ∑ m ∈ r.1.support.attach,
      (⟨MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 r.1), by
        rw [fin2_eq_mon m.1]
        exact monomial_mem_veroneseRing (m.1 0) (m.1 1) _ (r.2 m.1 m.2)⟩ : veroneseRing) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [MvPolynomial.as_sum r.1]
    exact (Finset.sum_attach r.1.support (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m r.1))).symm
  rw [hr_sum, Finset.sum_smul]
  apply Finset.sum_eq_zero
  intro m _
  have hpos : 0 < m.1 0 + m.1 1 := by
    by_contra hle
    have h0 : m.1 = 0 := by ext i; fin_cases i <;> simp <;> omega
    have hm := m.2
    rw [h0, MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
    exact hm hconst
  have hterm :
      (⟨MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 r.1), by
        rw [fin2_eq_mon m.1]
        exact monomial_mem_veroneseRing (m.1 0) (m.1 1) _ (r.2 m.1 m.2)⟩ : veroneseRing) =
      ⟨MvPolynomial.monomial (mon (m.1 0) (m.1 1)) (MvPolynomial.coeff m.1 r.1),
        monomial_mem_veroneseRing (m.1 0) (m.1 1) _ (r.2 m.1 m.2)⟩ := by
    apply Subtype.ext
    change MvPolynomial.monomial m.1 _ = MvPolynomial.monomial (mon (m.1 0) (m.1 1)) _
    rw [← fin2_eq_mon m.1]
  rw [hterm]
  exact smul_t_eq_zero_monomial (m.1 0) (m.1 1) (MvPolynomial.coeff m.1 r.1) (r.2 m.1 m.2) hpos

private theorem part3c_not_torsion :
    (∀ k : ℕ, veroneseX3 ^ k • TensorProduct.tmul veroneseRing elemX elemX ≠ 0) ∧
    (∀ k : ℕ, veroneseY3 ^ k • TensorProduct.tmul veroneseRing elemY elemY ≠ 0) := by
  let mulMap : canonicalMod →ₗ[veroneseRing] canonicalMod →ₗ[veroneseRing] S2 :=
    { toFun := fun f =>
        { toFun := fun g => f.1 * g.1
          map_add' := fun g1 g2 => mul_add f.1 g1.1 g2.1
          map_smul' := fun r g => by
            change f.1 * (r.1 * g.1) = r.1 * (f.1 * g.1)
            ring }
      map_add' := fun f1 f2 => by
        apply LinearMap.ext; intro g
        exact add_mul f1.1 f2.1 g.1
      map_smul' := fun r f => by
        apply LinearMap.ext; intro g
        change (r.1 * f.1) * g.1 = r.1 * (f.1 * g.1)
        ring }
  constructor
  · intro k hzero
    have heval := congr_arg (TensorProduct.lift mulMap) hzero
    rw [map_smul, map_zero, TensorProduct.lift.tmul] at heval
    have hval : (veroneseX3 ^ k).1 * (polyX * polyX) = 0 := heval
    have hpow : (veroneseX3 ^ k).1 * (polyX * polyX) =
        MvPolynomial.monomial (mon (3 * k + 2) 0) (1 : ℚ) := by
      change (polyX ^ 3) ^ k * (polyX * polyX) = _
      rw [← pow_mul, polyX_pow_eq, polyX_eq_monomial, monomial_mul_monomial,
          monomial_mul_monomial]
      simp
    rw [hpow] at hval
    have h1 := congr_arg (MvPolynomial.coeff (mon (3 * k + 2) 0)) hval
    rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at h1
    exact one_ne_zero h1
  · intro k hzero
    have heval := congr_arg (TensorProduct.lift mulMap) hzero
    rw [map_smul, map_zero, TensorProduct.lift.tmul] at heval
    have hval : (veroneseY3 ^ k).1 * (polyY * polyY) = 0 := heval
    have hpow : (veroneseY3 ^ k).1 * (polyY * polyY) =
        MvPolynomial.monomial (mon 0 (3 * k + 2)) (1 : ℚ) := by
      change (polyY ^ 3) ^ k * (polyY * polyY) = _
      rw [← pow_mul, polyY_pow_eq, polyY_eq_monomial, monomial_mul_monomial,
          monomial_mul_monomial]
      simp
    rw [hpow] at hval
    have h1 := congr_arg (MvPolynomial.coeff (mon 0 (3 * k + 2))) hval
    rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at h1
    exact one_ne_zero h1

-- ============================================================
-- Section 9: Main theorem assembly
-- ============================================================

theorem OMA.solution : type_of% @OMA.S_mo_404515.main := by
  refine ⟨part1a_base_iso, part1b_normal, part1c_ring_basis, part1d_radical,
    part2a_grothendieck_duality, part2b_mod_basis, part2c_not_gorenstein,
    part2d_q_gorenstein_index3, part3a_t_nonzero, part3b_annihilated_by_maxIdeal,
    part3c_not_torsion.1, part3c_not_torsion.2⟩
