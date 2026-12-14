import OMAStatements.S_mo_139958

/-!
# Irreducibility of trinomials over number fields

Normalize the trinomial by substituting `X = a Y`. For non-torsion `b = a⁻¹` a
contracting place forces a power of the constant term of each monic factor close to one.
The constant terms are units outside a fixed finite set and their logarithmic heights
grow at most linearly in the degree. Separation of S-units forces these powers to equal
one. An expanding place then excludes a factorization into two positive-degree factors.

The two hypotheses are weak forms of the archimedean and nonarchimedean logarithmic
forms estimates in Evertse and Győry, *Unit Equations in Diophantine Number Theory*,
Theorem 4.2.1. See also Győry, *Bounds for the solutions of S-unit equations and
decomposable form equations II*, Proposition 5, with its sign correction.
https://publi.math.unideb.hu/paper/2308/download/
https://publi.math.unideb.hu/load_doc.php?p=2418&t=abs

The root-of-unity case uses Selmer's irreducibility of `X ^ (3 * k + 1) + X + 1`
for positive `k`, proved here with Thomas Browning's unit-trinomial results in Mathlib.
https://www.mscand.dk/article/viewFile/10478/8499
-/

open Polynomial

namespace OMA.R_mo_139958_R1

open scoped NumberField
open Filter Topology

/-- Archimedean separation of S-units, in logarithmic height. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) (v : NumberField.InfinitePlace K),
    ∃ A : ℕ, ∀ x : K, x ≠ 0 → x ≠ 1 →
      (∀ w : NumberField.FinitePlace K, w ∉ S → w x = 1) →
      (2 + Height.logHeight₁ x)⁻¹ ^ A ≤ v (x - 1)

/-- Nonarchimedean separation of S-units, in logarithmic height. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) (v : NumberField.FinitePlace K),
    ∃ A : ℕ, ∀ x : K, x ≠ 0 → x ≠ 1 →
      (∀ w : NumberField.FinitePlace K, w ∉ S → w x = 1) →
      (2 + Height.logHeight₁ x)⁻¹ ^ A ≤ v (x - 1)

section

private theorem selmer_plus {k : ℕ} (hk : 0 < k) :
    Irreducible (X ^ (3 * k + 1) + X + 1 : ℚ[X]) := by
  let n := 3 * k + 1
  have hn : 1 < n := by dsimp [n]; omega
  have heq : (X ^ n + X + 1 : ℤ[X]) = trinomial 0 1 n 1 1 1 := by
    simp [trinomial]
    ring
  have hm : (X ^ n + X + 1 : ℤ[X]).Monic :=
    heq ▸ trinomial_monic zero_lt_one hn
  have hi : Irreducible (X ^ n + X + 1 : ℤ[X]) := by
    rw [heq]
    apply IsUnitTrinomial.irreducible_of_coprime' ⟨0, 1, n, zero_lt_one, hn, 1, 1, 1, rfl⟩
    rintro z ⟨hz, hr⟩
    rw [trinomial_mirror zero_lt_one hn (1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at hr
    simp [trinomial] at hz hr
    have hmul := congrArg (z * ·) hr
    have hquad : z ^ 2 + z + 1 = 0 := by
      simp only [mul_add, mul_one, mul_zero, ← pow_succ', Nat.sub_add_cancel hn.le] at hmul
      linear_combination (z + 1) * hz - hmul
    have hcube : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
    have hzn : z ^ n = z := by simp [n, pow_succ, pow_mul, hcube]
    rw [hzn] at hz
    have : (3 : ℂ) = 0 := by linear_combination 4 * hquad - (2 * z + 1) * hz
    norm_num at this
  have hrat := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  simpa [n] using hrat

private theorem irreducible_map_coprime (K : Type) [Field K] [NumberField K]
    {p : ℚ[X]} (hp : p.Monic) (hi : Irreducible p)
    (hc : p.natDegree.Coprime (Module.finrank ℚ K)) :
    Irreducible (p.map (algebraMap ℚ K)) := by
  let f := p.map (algebraMap ℚ K)
  have hf : f.Monic := hp.map _
  have hd : f.natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨q, hq, hqi, hdiv⟩ := f.exists_monic_irreducible_factor (by
    intro hu
    exact hi.natDegree_pos.ne' (hd ▸ natDegree_eq_zero_of_isUnit hu))
  let : Fact (Irreducible q) := ⟨hqi⟩
  let L := AdjoinRoot q
  let x : L := AdjoinRoot.root q
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  have hfin : Module.finrank K L = q.natDegree :=
    (AdjoinRoot.powerBasis hqi.ne_zero).finrank
  have hpx : aeval x p = 0 := by
    rw [← aeval_map_algebraMap K x]
    change aeval (AdjoinRoot.root q) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  have hmin := minpoly.eq_of_irreducible_of_monic hi hpx hp
  have hn : p.natDegree ∣ Module.finrank ℚ L := by
    rw [hmin]
    exact minpoly.degree_dvd (show IsIntegral ℚ x from ⟨p, hp, hpx⟩)
  rw [← Module.finrank_mul_finrank ℚ K L, hfin] at hn
  have hle := Nat.le_of_dvd hqi.natDegree_pos (hc.dvd_of_dvd_mul_left hn)
  have hqf := eq_of_monic_of_dvd_of_natDegree_le hq hf hdiv (hd.trans_le hle)
  change Irreducible f
  rwa [hqf]

/-- A root-of-unity parameter always admits an irreducible trinomial. -/
theorem exists_irreducible_of_pow_eq_one {K : Type} [Field K] [NumberField K] {a : K}
    (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) (ham : a ^ m = 1) :
    ∃ n : ℕ, 1 < n ∧ Irreducible ((X : K[X]) ^ n + X + C (a ^ n)) := by
  let d := Module.finrank ℚ K
  let n := 3 * (m * d) + 1
  have hd : 0 < d := Module.finrank_pos
  have hmd := Nat.mul_pos hm hd
  have hn : 1 < n := by dsimp [n]; omega
  let p : ℚ[X] := X ^ n + X + 1
  have hlow : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
  have hdeg : p.natDegree = n := by
    change (X ^ n + X + 1 : ℚ[X]).natDegree = n
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [hlow, natDegree_X_pow] using hn
  have hmon : p.Monic := by
    change (X ^ n + X + 1 : ℚ[X]).Monic
    rw [add_assoc]
    apply Monic.add_of_left (monic_X_pow _)
    apply degree_lt_degree
    simpa only [hlow, natDegree_X_pow] using hn
  have hc : p.natDegree.Coprime d := by
    rw [hdeg, show n = 1 + (3 * m) * d by dsimp [n]; ring]
    simp
  have hK := irreducible_map_coprime K hmon (selmer_plus hmd) hc
  have hpoly : Irreducible (X ^ n + X + 1 : K[X]) := by simpa [p] using hK
  have han : a ^ n = a := by
    rw [show n = m * (3 * d) + 1 by dsimp [n]; ring, pow_succ, pow_mul, ham, one_pow, one_mul]
  let : Invertible a := invertibleOfNonzero ha
  refine ⟨n, hn, (MulEquiv.irreducible_iff (algEquivCMulXAddC a 0).toMulEquiv).mp ?_⟩
  have he : algEquivCMulXAddC a 0 (X ^ n + X + C (a ^ n)) = (X ^ n + X + 1) * C a := by
    simp [algEquivCMulXAddC_apply, mul_pow, ← C_pow, han]
    ring
  change Irreducible (algEquivCMulXAddC a 0 (X ^ n + X + C (a ^ n)))
  rw [he, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))]
  exact hpoly

private theorem root_norm_le {u v z : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (k : ℕ) (hz : u ^ (k + 2) + v ^ (k + 1) * z + z ^ (k + 2) = 0) :
    ‖z‖ ≤ 2 * R := by
  by_contra! hlarge
  have hR := (norm_nonneg u).trans hu
  have hzt : 0 < ‖z‖ := by linarith
  have hRz : R ≤ ‖z‖ := by linarith
  have heq : z ^ (k + 2) = -(u ^ (k + 2) + v ^ (k + 1) * z) := by linear_combination hz
  have habs : ‖z‖ ^ (k + 2) ≤ ‖u‖ ^ (k + 2) + ‖v‖ ^ (k + 1) * ‖z‖ := by
    simpa only [← norm_pow, heq, norm_neg, ← norm_mul] using
      norm_add_le (u ^ (k + 2)) (v ^ (k + 1) * z)
  have hsmall : R * R + R * ‖z‖ < ‖z‖ * ‖z‖ := by
    calc
      R * R + R * ‖z‖ ≤ R * ‖z‖ + R * ‖z‖ := by gcongr
      _ = (2 * R) * ‖z‖ := by ring
      _ < ‖z‖ * ‖z‖ := mul_lt_mul_of_pos_right hlarge hzt
  have hbad : ‖z‖ ^ k * (‖z‖ * ‖z‖) < ‖z‖ ^ k * (‖z‖ * ‖z‖) := calc
    _ = ‖z‖ ^ (k + 2) := by ring
    _ ≤ _ := habs
    _ = ‖u‖ ^ k * (‖u‖ * ‖u‖) + ‖v‖ ^ k * ‖v‖ * ‖z‖ := by ring
    _ ≤ ‖z‖ ^ k * (R * R) + ‖z‖ ^ k * R * ‖z‖ := by
      gcongr <;> first | exact hu | exact hv | exact hu.trans hRz | exact hv.trans hRz
    _ = ‖z‖ ^ k * (R * R + R * ‖z‖) := by ring
    _ < _ := mul_lt_mul_of_pos_left hsmall (pow_pos hzt _)
  exact (lt_irrefl _) hbad


private theorem mul_close {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x y : F} {A B : ℝ} (hx : v (x - 1) ≤ A) (hy : v (y - 1) ≤ B) :
    v (x * y - 1) ≤ (1 + A) * (1 + B) - 1 := by
  calc
    _ = v ((x - 1) * (y - 1) + (x - 1) + (y - 1)) := by congr 1; ring
    _ ≤ (v ((x - 1) * (y - 1)) + v (x - 1)) + v (y - 1) :=
      (v.add_le _ _).trans (add_le_add (v.add_le _ _) le_rfl)
    _ ≤ A * B + A + B := by
      have hA := (v.nonneg _).trans hx
      rw [map_mul]
      gcongr
    _ = _ := by ring

private theorem prod_close {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (s : Multiset F)
    (n : ℕ) {ε : ℝ} (he : ∀ z ∈ s, v (-(z ^ n) - 1) ≤ ε) :
    v (s.prod ^ (2 * n) - 1) ≤ (1 + ε) ^ (2 * s.card) - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := he z (Multiset.mem_cons_self ..)
    have hz' : v (z ^ (2 * n) - 1) ≤ (1 + ε) ^ 2 - 1 := by
      simpa only [two_mul, pow_add, neg_mul_neg, sq] using mul_close v hz hz
    have hs := ih (fun x hx ↦ he x (Multiset.mem_cons_of_mem hx))
    have h := mul_close v hz' hs
    simpa [mul_pow, Nat.mul_add, Nat.add_mul, pow_add, mul_comm, add_comm] using h

/-- At a contracting place, every root has bounded size and its negative nth power is close to one. -/
private theorem small_place_bound {F : Type*} [Field F] [IsAlgClosed F]
    (v : AbsoluteValue F ℝ) {b : F} (hb : v b ≤ 1) (k : ℕ) {q : F[X]}
    (hq : q.Monic) (hdiv : q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1)
    (hd : q.natDegree ≤ k + 2) :
    v ((q.coeff 0) ^ (2 * (k + 2)) - 1) ≤
      (1 + 2 * (v b) ^ (k + 1)) ^ (2 * (k + 2)) - 1 := by
  have hroot (z : F) (hz : z ∈ q.roots) : v (-(z ^ (k + 2)) - 1) ≤ 2 * (v b) ^ (k + 1) := by
    have he := ((mem_roots hq.ne_zero).mp hz).dvd hdiv
    have h : z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0 := by simpa [IsRoot] using he
    have hvz : v z ≤ 2 := by
      by_contra! hg
      have hzpow : v z ^ (k + 2) ≤ v z + 1 := calc
        _ = v (-(b ^ (k + 1) * z + 1)) := by rw [← map_pow]; congr 1; linear_combination h
        _ ≤ v (b ^ (k + 1) * z) + v (1 : F) := by rw [map_neg_eq_map]; exact v.add_le _ _
        _ ≤ _ := by
          simp only [map_mul, map_pow, map_one]
          exact add_le_add (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hb)) le_rfl
      have hlow : v z ^ 2 ≤ v z ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [hlow.trans hzpow, mul_pos (show 0 < v z - 2 by linarith) (show 0 < v z by linarith)]
    rw [show -(z ^ (k + 2)) - 1 = b ^ (k + 1) * z by linear_combination -h,
      map_mul, map_pow, mul_comm]
    gcongr
  have hs := prod_close v q.roots (k + 2) hroot
  have hsign : ((-1 : F) ^ q.natDegree) ^ (2 * (k + 2)) = 1 := by
    rw [← pow_mul, show q.natDegree * (2 * (k + 2)) = 2 * (q.natDegree * (k + 2)) by ring,
      pow_mul]
    simp
  rw [(IsAlgClosed.splits q).coeff_zero_eq_prod_roots_of_monic hq, mul_pow, hsign, one_mul]
  apply hs.trans
  have he : 1 ≤ 1 + 2 * (v b) ^ (k + 1) :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg (v.nonneg _) _))
  have hcard : q.roots.card ≤ k + 2 := (IsAlgClosed.splits q).natDegree_eq_card_roots ▸ hd
  exact sub_le_sub (pow_le_pow_right₀ he (Nat.mul_le_mul_left 2 hcard)) le_rfl

private theorem pow_lipschitz {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ n * v (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = v (x ^ n * (x - y) + (x ^ n - y ^ n) * y) := by congr 1; ring
      _ ≤ v (x ^ n * (x - y)) + v ((x ^ n - y ^ n) * y) := v.add_le _ _
      _ ≤ v (x - y) + n * v (x - y) := by
        rw [map_mul, map_mul, map_pow]
        apply add_le_add
        · exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hx)
        · exact (mul_le_of_le_one_right (v.nonneg _) hy).trans ih
      _ = _ := by push_cast; ring

private theorem small_root_of_unit_constant {F : Type*} [Field F] [IsAlgClosed F]
    (v : AbsoluteValue F ℝ) {q : F[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (hc : v (q.coeff 0) = 1) : ∃ z : F, q.IsRoot z ∧ v z ≤ 1 := by
  classical
  by_contra! hn
  have hprod : ∀ s : Multiset F, s ≠ 0 → (∀ z ∈ s, 1 < v z) → 1 < v s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro _ hs
      have hz := hs z (Multiset.mem_cons_self ..)
      by_cases he : s = 0
      · simpa [he] using hz
      have ht := ih he (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
      simpa using one_lt_mul_of_lt_of_le hz ht.le
  have hs := IsAlgClosed.splits q
  have hne : q.roots ≠ 0 := by
    intro he
    rw [hs.natDegree_eq_card_roots, he, Multiset.card_zero] at hd
    omega
  have hgt := hprod _ hne (fun z hz ↦ hn z ((mem_roots hq.ne_zero).mp hz))
  rw [hs.coeff_zero_eq_prod_roots_of_monic hq, map_mul, map_pow] at hc
  simp at hc
  linarith

/-- At the expanding place there is at most one root in the closed unit ball, counted with multiplicity. -/
private theorem large_place_obstruction {F : Type*} [Field F] [IsAlgClosed F]
    (v : AbsoluteValue F ℝ) {b : F} (k : ℕ)
    (hlarge : (k + 2 : ℕ) < (v b) ^ (k + 1))
    {q r : F[X]} (hq : q.Monic) (hr : r.Monic)
    (hqd : 0 < q.natDegree) (hrd : 0 < r.natDegree)
    (hfac : q * r = X ^ (k + 2) + C (b ^ (k + 1)) * X + 1)
    (hcq : v (q.coeff 0) = 1) (hcr : v (r.coeff 0) = 1) : False := by
  obtain ⟨x, hx, hvx⟩ := small_root_of_unit_constant v hq hqd hcq
  obtain ⟨y, hy, hvy⟩ := small_root_of_unit_constant v hr hrd hcr
  by_cases hxy : x = y
  · subst y
    have hder := congrArg (fun f : F[X] ↦ (derivative f).eval x) hfac
    simp only [IsRoot] at hx hy
    simp [derivative_mul, hx, hy] at hder
    simp only [← C_pow, derivative_C, eval_zero, zero_mul, zero_add] at hder
    have hb : b ^ (k + 1) = -((k + 2 : ℕ) : F) * x ^ (k + 1) := by
      push_cast at hder ⊢
      linear_combination -hder
    have hcast (m : ℕ) : v (m : F) ≤ (m : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih => simpa using (v.add_le (m : F) 1).trans (add_le_add ih (le_of_eq v.map_one))
    apply hlarge.not_ge
    rw [← map_pow, hb, map_mul, map_neg_eq_map, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hvx)).trans (hcast _)
  · have ex := hx.dvd (show q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1 from ⟨r, hfac.symm⟩)
    have ey := hy.dvd (show r ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1 from ⟨q, hfac.symm.trans (mul_comm ..)⟩)
    simp [IsRoot] at ex ey
    have he : x ^ (k + 2) - y ^ (k + 2) = -(b ^ (k + 1) * (x - y)) := by
      linear_combination ex - ey
    have h := pow_lipschitz v hvx hvy (k + 2)
    rw [he, map_neg_eq_map, map_mul, map_pow] at h
    exact hlarge.not_ge ((le_of_mul_le_mul_right h (v.pos (sub_ne_zero.mpr hxy))))

private theorem normalized_eq {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    X ^ (k + 2) + C (b ^ (k + 1)) * X + 1 =
      trinomial 0 1 (k + 2) 1 (b ^ (k + 1)) 1 := by
  simp [trinomial]
  ring

private theorem scale_normalized {K : Type} [Field K] (b s : K) (k : ℕ) :
    (X ^ (k + 2) + C (b ^ (k + 1)) * X + 1).scaleRoots s =
      trinomial 0 1 (k + 2) (s ^ (k + 2)) ((b * s) ^ (k + 1)) 1 := by
  have hd : (X ^ (k + 2) + C (b ^ (k + 1)) * X + 1).natDegree = k + 2 := by
    rw [normalized_eq]
    exact trinomial_natDegree zero_lt_one (by omega) one_ne_zero
  ext i
  simp only [coeff_scaleRoots, hd, trinomial, pow_zero, mul_one, pow_one, C_1, one_mul,
    coeff_add, coeff_C, coeff_X_pow, coeff_X, coeff_C_mul, coeff_one, mul_pow]
  split_ifs <;> try subst i
  all_goals simp_all [pow_succ]

/-- Scaling roots clears denominators in the constant term of every monic factor. -/
private theorem factor_integral {K : Type} [Field K] [NumberField K] (b : K)
    (u s : 𝓞 K) (hbs : b * (s : K) = (u : K)) (k : ℕ) {q : K[X]}
    (hm : q.Monic) (hd : q.natDegree ≤ k + 2)
    (hdiv : q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1) :
    IsIntegral ℤ ((s : K) ^ (k + 2) * q.coeff 0) := by
  let P := trinomial 0 1 (k + 2) (s ^ (k + 2)) (u ^ (k + 1)) 1
  have hP : P.Monic := trinomial_monic zero_lt_one (by omega)
  have hdvd : q.scaleRoots (s : K) ∣ P.map (algebraMap (𝓞 K) K) := by
    obtain ⟨g, hg⟩ := hdiv
    refine ⟨g.scaleRoots (s : K), ?_⟩
    rw [← mul_scaleRoots_of_noZeroDivisors, ← hg, scale_normalized, hbs]
    simp [P, trinomial]
  have h := isIntegral_trans (R := ℤ) _
    (isIntegral_coeff_of_dvd P _ hP ((monic_scaleRoots_iff _).2 hm) hdvd 0)
  rw [coeff_scaleRoots, Nat.sub_zero] at h
  have hsint : IsIntegral ℤ (s : K) := s.property
  have hi := h.mul (hsint.pow (k + 2 - q.natDegree))
  rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hd, mul_comm] at hi

private theorem factor_conjugates {K : Type} [Field K] [NumberField K] (b : K)
    (k : ℕ) {q : K[X]} (hm : q.Monic) (hd : q.natDegree ≤ k + 2)
    (hdiv : q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1) (σ : K →+* ℂ) :
    ‖σ (q.coeff 0)‖ ≤ (2 * max 1 (NumberField.house b)) ^ (k + 2) := by
  let R := max 1 (NumberField.house b)
  have hu : ‖(1 : ℂ)‖ ≤ R := by simp [R]
  have hb := (NumberField.norm_embedding_le_house b σ).trans (le_max_right 1 _)
  have hz (z : ℂ) (hmz : z ∈ (q.map σ).roots) : ‖z‖ ≤ 2 * R := by
    apply root_norm_le hu hb k
    have he := ((mem_roots (hm.map σ).ne_zero).mp hmz).dvd (Polynomial.map_dvd σ hdiv)
    simp [IsRoot] at he
    simpa [add_comm, add_left_comm, add_assoc] using he
  have h := coeff_le_of_roots_le 0 hm (IsAlgClosed.splits _) hz
  simp only [coeff_map, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  apply h.trans
  apply pow_le_pow_right₀ _ hd
  have hR : 1 ≤ R := le_max_left _ _
  linarith

private theorem linear_geometric_limit {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) * t ^ k) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |t| < 1 by rwa [abs_of_nonneg ht])
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht').const_mul (2 : ℝ)
  simpa [add_mul, pow_one] using h.add hg

private theorem small_product_eventually {t r : ℝ} (ht : 0 ≤ t) (htr : t < r) (hr : r < 1) :
    ∀ᶠ k : ℕ in atTop, (1 + 2 * t ^ (k + 1)) ^ (2 * (k + 2)) - 1 ≤ r ^ (k + 2) := by
  have hrp := ht.trans_lt htr
  have h1 := (linear_geometric_limit ht (htr.trans hr)).const_mul (4 * t)
  have h2 := (linear_geometric_limit (div_nonneg ht hrp.le) ((div_lt_one hrp).2 htr)).const_mul (8 * t)
  simp only [mul_zero] at h1 h2
  filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    h2.eventually_le_const (show 0 < r ^ 2 by positivity)] with k hk hk'
  let x := 2 * t ^ (k + 1)
  let m := 2 * (k + 2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hm : (m : ℝ) * x = (4 * t) * (((k : ℝ) + 2) * t ^ k) := by
    dsimp [x, m]; push_cast; ring
  have hmx : 0 ≤ (m : ℝ) * x := by positivity
  have hexp := Real.abs_exp_sub_one_le (x := m * x) (by rwa [abs_of_nonneg hmx, hm])
  calc
    (1 + x) ^ m - 1 ≤ (Real.exp x) ^ m - 1 := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp x
    _ = Real.exp (m * x) - 1 := by rw [Real.exp_nat_mul]
    _ ≤ 2 * ((m : ℝ) * x) := (le_abs_self _).trans (by simpa [abs_of_nonneg hmx] using hexp)
    _ = ((8 * t) * (((k : ℝ) + 2) * (t / r) ^ k)) * r ^ k := by
      rw [hm, div_pow]
      field_simp
      ring
    _ ≤ r ^ 2 * r ^ k := mul_le_mul_of_nonneg_right hk' (pow_nonneg hrp.le _)
    _ = _ := by ring

private theorem large_eventually {B : ℝ} (hB : 1 < B) :
    ∀ᶠ k : ℕ in atTop, ((k + 2 : ℕ) : ℝ) < B ^ (k + 1) := by
  have hBp : 0 < B := zero_lt_one.trans hB
  have h := linear_geometric_limit (inv_nonneg.mpr hBp.le) ((inv_lt_one₀ hBp).2 hB)
  filter_upwards [h.eventually_lt_const hBp] with k hk
  simp only [inv_pow, ← div_eq_mul_inv] at hk
  simpa [pow_succ, mul_comm] using (div_lt_iff₀ (pow_pos hBp k)).mp hk

section

open NumberField Real

/-- Northcott finiteness gives an expanding place by bounding the heights of all powers. -/
private theorem expanding_base {K : Type} [Field K] [NumberField K] {b : K}
    (hb : b ≠ 0) (ht : ∀ m : ℕ, 0 < m → b ^ m ≠ 1) :
    ∃ v : AbsoluteValue K ℝ, (IsInfinitePlace v ∨ IsFinitePlace v) ∧ 1 < v b := by
  classical
  by_contra! h
  have hi (v : InfinitePlace K) : max (v b) 1 = 1 := max_eq_right (h v.val (Or.inl v.isInfinitePlace))
  have hf (v : FinitePlace K) : max (v b) 1 = 1 := max_eq_right (h v.val (Or.inr v.isFinitePlace))
  have hheight : Height.mulHeight₁ b = 1 := by simp [NumberField.mulHeight₁_eq, hi, hf]
  have hfin := Northcott.finite_le (h := Height.mulHeight₁ (K := K)) 1
  let u : Kˣ := Units.mk0 b hb
  have hu : ¬ IsOfFinOrder u := by
    intro hh
    obtain ⟨m, hm, he⟩ := hh.exists_pow_eq_one
    exact ht m hm (congrArg Units.val he)
  have hinj : Function.Injective (fun k : ℕ ↦ b ^ k) :=
    Units.val_injective.comp (injective_pow_iff_not_isOfFinOrder.mpr hu)
  apply (Set.infinite_range_of_injective hinj)
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  simp [Height.mulHeight₁_pow, hheight]

private theorem extend_expanding {K : Type} [Field K] [NumberField K]
    {v : AbsoluteValue K ℝ} (hv : IsInfinitePlace v ∨ IsFinitePlace v)
    {b : K} (hbig : 1 < v b) :
    ∃ w : AbsoluteValue (AlgebraicClosure K) ℝ, ∀ x : K,
      w (algebraMap K (AlgebraicClosure K) x) = v x := by
  classical
  rcases hv with ⟨σ, rfl⟩ | ⟨p, rfl⟩
  · let : Algebra K ℂ := σ.toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
    refine ⟨place φ.toRingHom, fun x ↦ ?_⟩
    change ‖φ (algebraMap K (AlgebraicClosure K) x)‖ = ‖σ x‖
    rw [φ.commutes]
    rfl
  · let F := p.adicCompletion K
    let σ : K →+* F := FinitePlace.embedding p
    let : NontriviallyNormedField F := { (inferInstance : NormedField F) with
      non_trivial := ⟨σ b, hbig⟩ }
    let L := AlgebraicClosure F
    let : NormedField L := spectralNorm.normedField F L
    let ψ : K →+* L := (algebraMap F L).comp σ
    let : Algebra K L := ψ.toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
    refine ⟨place φ.toRingHom, fun x ↦ ?_⟩
    change ‖φ (algebraMap K (AlgebraicClosure K) x)‖ = ‖σ x‖
    rw [φ.commutes]
    exact spectralNorm_extends (L := L) (σ x)

private theorem straddling_places {K : Type} [Field K] [NumberField K] {b : K}
    (hb : b ≠ 0) (ht : ∀ m : ℕ, 0 < m → b ^ m ≠ 1) :
    ∃ v : AbsoluteValue K ℝ, (IsInfinitePlace v ∨ IsFinitePlace v) ∧ v b < 1 ∧
      ∃ w W : AbsoluteValue (AlgebraicClosure K) ℝ,
        (∀ x : K, w (algebraMap K (AlgebraicClosure K) x) = v x) ∧
        1 < W (algebraMap K (AlgebraicClosure K) b) := by
  have ht' (m : ℕ) (hm : 0 < m) : (b⁻¹) ^ m ≠ 1 := by simpa using ht m hm
  obtain ⟨v, hv, hvb⟩ := expanding_base (inv_ne_zero hb) ht'
  obtain ⟨v', hv', hvb'⟩ := expanding_base hb ht
  obtain ⟨w, hw⟩ := extend_expanding hv hvb
  obtain ⟨W, hW⟩ := extend_expanding hv' hvb'
  refine ⟨v, hv, ?_, w, W, hw, (hW b).trans_gt hvb'⟩
  rwa [map_inv₀, one_lt_inv₀ (v.pos hb)] at hvb

/-- A common denominator for a constant term and its inverse fixes its allowed primes and bounds its height. -/
private theorem height_data {K : Type} [Field K] [NumberField K] (s : 𝓞 K) (hs : s ≠ 0)
    (M : ℝ) :
    ∃ (S : Finset (FinitePlace K)) (C : ℝ), 0 ≤ C ∧
      ∀ (n : ℕ) (c : K), c ≠ 0 → IsIntegral ℤ ((s : K) ^ n * c) →
        IsIntegral ℤ ((s : K) ^ n * c⁻¹) → (∀ σ : K →+* ℂ, ‖σ c‖ ≤ M ^ n) →
        (∀ w : FinitePlace K, w ∉ S → w c = 1) ∧ Height.logHeight₁ c ≤ n * C := by
  classical
  have hsK : (s : K) ≠ 0 := by exact_mod_cast hs
  have hS : {w : FinitePlace K | w (s : K) ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hsK
  let S := hS.toFinset
  let C := (∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ M) + ∑ w ∈ S, log⁺ (w (s : K))⁻¹
  refine ⟨S, C, ?_, ?_⟩
  · dsimp [C]
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _
    · exact mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
    · exact posLog_nonneg
  intro n c hc hi hi' harch
  have hv (w : FinitePlace K) {x : K} (hx : IsIntegral ℤ ((s : K) ^ n * x)) :
      w x ≤ (w (s : K))⁻¹ ^ n := by
    let z : 𝓞 K := ⟨(s : K) ^ n * x, hx⟩
    have h : w (z : K) ≤ 1 :=
      (w.norm_embedding_eq z) ▸ FinitePlace.norm_le_one K w.maximalIdeal z
    change w ((s : K) ^ n * x) ≤ 1 at h
    rw [map_mul, map_pow] at h
    have hpos : 0 < w (s : K) ^ n := pow_pos (w.val.pos hsK) n
    simpa only [inv_pow, mul_one] using (le_inv_mul_iff₀ hpos).mpr h
  have hunit (w : FinitePlace K) (hw : w ∉ S) : w c = 1 := by
    have hsw : w (s : K) = 1 := by simpa [S] using hw
    have hle := hv w hi
    have hge := hv w hi'
    simp only [hsw, inv_one, one_pow, map_inv₀] at hle hge
    have hpos : 0 < w c := w.val.pos hc
    exact le_antisymm hle ((inv_le_one₀ hpos).mp hge)
  refine ⟨hunit, ?_⟩
  have hsup : Function.support (fun w : FinitePlace K ↦ log⁺ (w c)) ⊆ (S : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    exact hw (by simp [hunit w hn])
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ hsup]
  calc
    _ ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * ((n : ℝ) * log⁺ M)) +
        ∑ w ∈ S, (n : ℝ) * log⁺ (w (s : K))⁻¹ := by
      apply add_le_add <;> apply Finset.sum_le_sum
      · intro v _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← posLog_pow]
        exact posLog_le_posLog (v.val.nonneg _) ((v.norm_embedding_eq _).symm.trans_le (harch _))
      · intro w _
        rw [← posLog_pow]
        exact posLog_le_posLog (w.val.nonneg _) (hv w hi)
    _ = _ := by
      dsimp [C]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      ring

private theorem polynomial_times_geometric {r C : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hC : 0 ≤ C) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, r ^ n * (2 + C * (n : ℝ) ^ 2) ^ A < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * A)
    (show |r| < 1 by rwa [abs_of_pos hr])).const_mul ((2 + C) ^ A)
  simp only [mul_zero] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop 1] with n hn hn'
  have hx : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn')
  calc
    _ ≤ r ^ n * ((2 + C) * (n : ℝ) ^ 2) ^ A := by
      gcongr
      linarith
    _ = (2 + C) ^ A * ((n : ℝ) ^ (2 * A) * r ^ n) := by rw [mul_pow, pow_mul]; ring
    _ < _ := hn

/-- A polynomial lower bound in height eventually exceeds the exponential upper bound from the roots. -/
private theorem separation_of_height (h1 : H1) (h2 : H2)
    (K : Type) [Field K] [NumberField K] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (s : 𝓞 K) (hs : s ≠ 0)
    (M r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ c : K, c ≠ 0 →
      IsIntegral ℤ ((s : K) ^ n * c) → IsIntegral ℤ ((s : K) ^ n * c⁻¹) →
      (∀ σ : K →+* ℂ, ‖σ c‖ ≤ M ^ n) →
      v (c ^ (2 * n) - 1) ≤ r ^ n → c ^ (2 * n) = 1 := by
  obtain ⟨S, C, hC, hdata⟩ := height_data s hs M
  have hlower : ∃ A : ℕ, ∀ x : K, x ≠ 0 → x ≠ 1 →
      (∀ w : FinitePlace K, w ∉ S → w x = 1) →
      (2 + Height.logHeight₁ x)⁻¹ ^ A ≤ v (x - 1) := by
    rcases hv with hi | hf
    · exact h1 K S ⟨v, hi⟩
    · exact h2 K S ⟨v, hf⟩
  obtain ⟨A, hA⟩ := hlower
  filter_upwards [polynomial_times_geometric hr hr' (show 0 ≤ 2 * C by positivity) A] with n hn
  intro c hc hi hi' harch hnear
  by_contra hx
  obtain ⟨hunit, hheight⟩ := hdata n c hc hi hi' harch
  let x := c ^ (2 * n)
  have hht : Height.logHeight₁ x ≤ (2 * C) * (n : ℝ) ^ 2 := by
    dsimp [x]
    rw [Height.logHeight₁_pow]
    push_cast
    calc
      _ ≤ 2 * (n : ℝ) * ((n : ℝ) * C) :=
        mul_le_mul_of_nonneg_left hheight (by positivity)
      _ = _ := by ring
  have low := hA x (pow_ne_zero _ hc) hx (fun w hw ↦ by simp [x, hunit w hw])
  have hp : 0 < 2 + Height.logHeight₁ x := by positivity
  have hle : 1 ≤ r ^ n * (2 + Height.logHeight₁ x) ^ A :=
    (div_le_iff₀ (pow_pos hp A)).mp (by simpa only [one_div, inv_pow] using low.trans hnear)
  apply hn.not_ge
  apply hle.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith only [hht]) A)
    (pow_nonneg hr.le n)

end

/-- For a non-torsion parameter every sufficiently large normalized trinomial is irreducible. -/
theorem eventually_irreducible_normalized (h1 : H1) (h2 : H2)
    {K : Type} [Field K] [NumberField K] {b : K} (hb : b ≠ 0)
    (ht : ∀ m : ℕ, 0 < m → b ^ m ≠ 1) :
    ∀ᶠ k : ℕ in atTop, Irreducible (X ^ (k + 2) + C (b ^ (k + 1)) * X + 1) := by
  classical
  obtain ⟨v, hv, hvb, w, W, hw, hW⟩ := straddling_places hb ht
  let e := algebraMap K (AlgebraicClosure K)
  obtain ⟨u, s, hs, hbs⟩ := IsFractionRing.div_surjective (𝓞 K) b
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hsK : (s : K) ≠ 0 := by exact_mod_cast hs0
  have hmul : b * (s : K) = (u : K) := (eq_div_iff hsK).mp hbs.symm
  let M := 2 * max 1 (NumberField.house b)
  let R := (v b + 1) / 2
  have hvR : v b < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (separation_of_height h1 h2 K v hv s hs0 M R ((v.nonneg b).trans_lt hvR) hR)
  filter_upwards [eventually_ge_atTop N, small_product_eventually (v.nonneg b) hvR hR,
    large_eventually hW] with k hk hsmall hlarge
  let f : K[X] := X ^ (k + 2) + C (b ^ (k + 1)) * X + 1
  have hf : f.Monic := by dsimp [f]; rw [normalized_eq]; exact trinomial_monic zero_lt_one (by omega)
  have hdeg : f.natDegree = k + 2 := by
    dsimp [f]; rw [normalized_eq]; exact trinomial_natDegree zero_lt_one (by omega) one_ne_zero
  change Irreducible f
  apply hf.irreducible_iff_natDegree.mpr
  refine ⟨fun he ↦ ?_, ?_⟩
  · rw [he, natDegree_one] at hdeg
    omega
  intro q g hq hg hfac
  by_contra! hnon
  have hdq : q ∣ f := ⟨g, hfac.symm⟩
  have hdg : g ∣ f := ⟨q, hfac.symm.trans (mul_comm ..)⟩
  have dq := (natDegree_le_of_dvd hdq hf.ne_zero).trans_eq hdeg
  have dg := (natDegree_le_of_dvd hdg hf.ne_zero).trans_eq hdeg
  have hcg : q.coeff 0 * g.coeff 0 = 1 := by
    simpa [f, coeff_mul, coeff_X_pow, coeff_X] using congrArg (fun p : K[X] ↦ p.coeff 0) hfac
  have hc : q.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hcg
  have hinv : (q.coeff 0)⁻¹ = g.coeff 0 := by
    apply mul_left_cancel₀ hc
    rw [mul_inv_cancel₀ hc, hcg]
  have hmap : q.map e * g.map e =
      X ^ (k + 2) + C ((e b) ^ (k + 1)) * X + 1 := by
    simpa [f] using congrArg (Polynomial.map e) hfac
  have hnear := small_place_bound w (b := e b) (by dsimp [e]; rw [hw]; exact hvb.le)
    k (hq.map e) ⟨g.map e, hmap.symm⟩ (by simpa using dq)
  have hlocal : v ((q.coeff 0) ^ (2 * (k + 2)) - 1) ≤ R ^ (k + 2) := by
    have hne : w ((q.map e).coeff 0 ^ (2 * (k + 2)) - 1) =
        v ((q.coeff 0) ^ (2 * (k + 2)) - 1) := by
      simpa [e] using hw ((q.coeff 0) ^ (2 * (k + 2)) - 1)
    rw [hne, show w (e b) = v b from hw b] at hnear
    exact hnear.trans hsmall
  have hpow := hN (k + 2) (by omega) (q.coeff 0) hc
    (factor_integral b u s hmul k hq dq hdq)
    (hinv.symm ▸ factor_integral b u s hmul k hg dg hdg)
    (factor_conjugates b k hq dq hdq) hlocal
  have hunit : W (e (q.coeff 0)) = 1 := by
    apply (pow_eq_one_iff_of_nonneg (W.nonneg _) (show 2 * (k + 2) ≠ 0 by omega)).mp
    simpa only [map_pow, map_one] using congrArg (fun c : K ↦ W (e c)) hpow
  apply large_place_obstruction W k hlarge (hq.map e) (hg.map e)
    (by simpa using Nat.pos_of_ne_zero hnon.1) (by simpa using Nat.pos_of_ne_zero hnon.2) hmap
  · simpa only [coeff_map] using hunit
  · rw [coeff_map, ← hinv, map_inv₀, map_inv₀, hunit, inv_one]

private theorem irreducible_of_normalized {K : Type} [Field K] {a : K} (ha : a ≠ 0)
    (k : ℕ) (hk : Irreducible (X ^ (k + 2) + C ((a⁻¹) ^ (k + 1)) * X + 1)) :
    Irreducible ((X : K[X]) ^ (k + 2) + X + C (a ^ (k + 2))) := by
  let : Invertible a := invertibleOfNonzero ha
  apply (MulEquiv.irreducible_iff (algEquivCMulXAddC a 0).toMulEquiv).mp
  change Irreducible (algEquivCMulXAddC a 0 (X ^ (k + 2) + X + C (a ^ (k + 2))))
  have hc : C ((a⁻¹) ^ (k + 1)) * C (a ^ (k + 2)) = C a := by
    rw [← C_mul, pow_succ a (k + 1), ← mul_assoc]
    simp [ha]
  have he : algEquivCMulXAddC a 0 (X ^ (k + 2) + X + C (a ^ (k + 2))) =
      (X ^ (k + 2) + C ((a⁻¹) ^ (k + 1)) * X + 1) * C (a ^ (k + 2)) := by
    simp only [algEquivCMulXAddC_apply, C_0, add_zero, map_add, map_pow, aeval_X, aeval_C,
      Polynomial.algebraMap_eq, mul_pow]
    simp only [map_pow] at hc
    linear_combination -X * hc
  rw [he, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)))]
  exact hk

/-- For a parameter of infinite multiplicative order, every sufficiently large exponent works. -/
theorem eventually_irreducible_of_no_pow_eq_one (h1 : H1) (h2 : H2)
    {K : Type} [Field K] [NumberField K] {a : K} (ha : a ≠ 0)
    (ht : ∀ m : ℕ, 0 < m → a ^ m ≠ 1) :
    ∀ᶠ n : ℕ in atTop, Irreducible ((X : K[X]) ^ n + X + C (a ^ n)) := by
  have ht' (m : ℕ) (hm : 0 < m) : (a⁻¹) ^ m ≠ 1 := by simpa using ht m hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_irreducible_normalized h1 h2 (inv_ne_zero ha) ht')
  filter_upwards [eventually_ge_atTop (N + 2)] with n hn
  have he : n - 2 + 2 = n := by omega
  simpa only [he] using irreducible_of_normalized ha (n - 2) (hN _ (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_mo_139958.main := by
  intro h1 h2 K _ _ a ha
  by_cases ht : ∃ m : ℕ, 0 < m ∧ a ^ m = 1
  · obtain ⟨m, hm, ham⟩ := ht
    exact exists_irreducible_of_pow_eq_one ha hm ham
  have hi := eventually_irreducible_of_no_pow_eq_one h1 h2 ha (fun m hm he ↦ ht ⟨m, hm, he⟩)
  exact ((eventually_gt_atTop 1).and hi).exists

end

end OMA.R_mo_139958_R1
