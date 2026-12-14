import OMAReductions.R_oeis_a046932_R1

/-!
# A full orbit and a character sum for the lower period bound
-- Credit: @Eloitor

Write q = 2^m and r = a(k). In the extension of degree r over the field
with q elements, choose y whose Frobenius annihilator is X^k + X + 1.
Then x = y^(q-1) has full orbit. Every translate of x by a base field
element is a quotient of two nonzero vectors killed by the trinomial
in Frobenius. This lets us use the affine line estimate of Katz (H1)
when q > (r-1)^2, as suggested by team note 143933.

Theorem period_bounds is unconditional. For N = (q^k-1)/(q-1) it gives
a(N) > N(N-1), a(N) ≥ choose(r-1+q, q), and a(N) does not divide
q^s-1 for 0 < s < r. These tests restrict the primes needing witnesses
in H2. The quadratic bound alone settles k = 2.
-/

namespace OMA.R_oeis_a046932_R1_H2_R2

open Polynomial FiniteField OMA.S_oeis_a046932

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a046932.R1.H2.R1.H1.R1.lean#L89-L93 (via LTS Wiki)
private theorem trinomial_degree (index : ℕ) (large : 2 ≤ index) :
    (X ^ index + X + 1 : (ZMod 2)[X]).natDegree = index := by
  have linear : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ZMod 2)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [linear, natDegree_X_pow]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a046932.R1.H2.R1.H1.R1.lean#L118-L124 (via LTS Wiki)
private theorem plus_one_iff {algebra : Type*} [CommRing algebra] [Algebra (ZMod 2) algebra]
    (value : algebra) : value + 1 = 0 ↔ value = 1 := by
  have zero : (2 : algebra) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) algebra) (show (2 : ZMod 2) = 0 by decide)
  constructor
  · intro sum; linear_combination sum - zero
  · rintro rfl; linear_combination zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a046932.R1.H2.R1.H1.R1.lean#L126-L129 (via LTS Wiki)
private theorem root_test (index depth : ℕ) : (X ^ index + X + 1 : (ZMod 2)[X]) ∣ X ^ depth + 1 ↔
    AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X]) ^ depth = 1 := by
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one, plus_one_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a046932.R1.H2.R1.H1.R1.lean#L131-L143 (via LTS Wiki)
private theorem period_order (index : ℕ) : a index = orderOf (AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X])) := by
  classical
  let root := AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X])
  unfold a; simp_rw [root_test, ← orderOf_dvd_iff_pow_eq_one]
  change sInf {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} = orderOf root
  by_cases zero : orderOf root = 0
  · have empty : {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} = ∅ := by
      ext depth; simp [zero]; omega
    rw [empty, Nat.sInf_empty, zero]
  · have member : orderOf root ∈ {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} :=
      ⟨Nat.pos_of_ne_zero zero, dvd_refl _⟩
    have least := Nat.sInf_mem ⟨_, member⟩
    exact le_antisymm (Nat.sInf_le member) (Nat.le_of_dvd least.1 least.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a046932.R1.H2.R1.H1.R1.lean#L152-L170 (via LTS Wiki)
theorem positive_period (index : ℕ) (large : 2 ≤ index) : 0 < a index := by
  classical
  let trinomial : (ZMod 2)[X] := X ^ index + X + 1
  let root := AdjoinRoot.root trinomial
  have nonzero : trinomial ≠ 0 := by
    intro zero; have deg := trinomial_degree index large
    change trinomial.natDegree = index at deg; rw [zero, natDegree_zero] at deg; omega
  let basis := (AdjoinRoot.powerBasisAux nonzero).equivFun
  let : Finite (AdjoinRoot trinomial) := Finite.of_injective basis basis.injective
  have equation : root ^ index + root + 1 = 0 := by
    calc
      _ = AdjoinRoot.mk trinomial (X ^ index + X + 1) := by simp [root]
      _ = 0 := AdjoinRoot.mk_self
  have inverse : root * (root ^ (index - 1) + 1) = 1 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
    exact (plus_one_iff _).mp equation
  obtain ⟨unit, represents⟩ := isUnit_iff_exists_inv.mpr ⟨_, inverse⟩
  rw [period_order]; change 0 < orderOf root
  rw [← represents, orderOf_units]; exact orderOf_pos unit

section
variable (K L : Type) [Field K] [Field L] [Fintype K] [Finite L] [Algebra K L]

-- Use the annihilator argument of Mathlib.FieldTheory.Galois.NormalBasis.
open Module Submodule LinearMap in
lemma cyclic_vector :
    ∃ v : L, ∀ g : K[X], aeval (frobeniusAlgHom K L).toLinearMap g v = 0 ↔
      X ^ Module.finrank K L - 1 ∣ g := by
  let T := (frobeniusAlgHom K L).toLinearMap
  obtain ⟨x, hx⟩ := exists_ker_toSpanSingleton_eq_annihilator K[X] (AEval' T)
  obtain ⟨v, rfl⟩ := (AEval'.of T).surjective x
  rw [← span_minpoly_eq_annihilator, minpoly_frobeniusAlgHom] at hx
  refine ⟨v, fun g => ?_⟩
  rw [← Ideal.mem_span_singleton, ← hx, LinearMap.mem_ker, toSpanSingleton_apply]
  exact ((AEval'.of T).map_eq_zero_iff (x := (aeval T g) v)).symm

/-- If the minimal polynomial of Frobenius is f*h, apply h to a cyclic
vector. Cancellation shows the resulting annihilator is exactly (f). -/
lemma prescribed_annihilator (f : K[X]) (hf : f ∣ X ^ Module.finrank K L - 1) :
    ∃ y : L, ∀ g : K[X], aeval (frobeniusAlgHom K L).toLinearMap g y = 0 ↔ f ∣ g := by
  obtain ⟨v, hv⟩ := cyclic_vector K L
  obtain ⟨h, hh⟩ := hf
  have hn : h ≠ 0 := by
    intro he
    rw [he, mul_zero] at hh
    exact X_pow_sub_C_ne_zero (show 0 < Module.finrank K L from Module.finrank_pos) (1 : K) (by simpa using hh)
  refine ⟨aeval (frobeniusAlgHom K L).toLinearMap h v, fun g => ?_⟩
  rw [← Module.End.mul_apply, ← _root_.map_mul, hv, hh, mul_dvd_mul_iff_right hn]

end

lemma frob_pow (K L : Type) [Field K] [Field L] [Fintype K] [Algebra K L] (s : ℕ) (y : L) :
    ((frobeniusAlgHom K L).toLinearMap ^ s) y = y ^ (Fintype.card K ^ s) := by
  rw [Module.End.coe_pow]
  exact congrFun (pow_iterate (Fintype.card K) s) y

lemma fixed_scalar (K L : Type) [Field K] [Field L] [Fintype K] [Finite L] [Algebra K L]
    (x : L) (hx : x ^ Fintype.card K = x) : ∃ c : K, algebraMap K L c = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
  intro σ
  obtain ⟨i, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow K L).surjective σ
  rw [AlgEquiv.coe_pow]
  exact Function.iterate_fixed (show frobeniusAlgEquivOfAlgebraic K L x = x from hx) i.val

lemma trinom_degree (K : Type) [Field K] (k : ℕ) (hk : 2 ≤ k) :
    (X ^ k + X + 1 : K[X]).natDegree = k := by
  have h : (X + 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : K)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [h, natDegree_X_pow]
  omega

/-- The trinomial has binary coefficients, so a scalar remainder of X^s
is fixed by squaring. A nonzero such remainder is therefore one. -/
lemma scalar_one {K : Type} [Field K] [CharP K 2] {k s : ℕ} (hk : 2 ≤ k) (c : K)
    (hc : c ≠ 0) (hd : (X ^ k + X + 1 : K[X]) ∣ X ^ s - C c) : c = 1 := by
  have hsq := Polynomial.map_dvd (frobenius K 2) hd
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_sub, Polynomial.map_C, frobenius_def] at hsq
  have hdiff := dvd_sub hd hsq
  rw [sub_sub_sub_cancel_left, ← _root_.map_sub] at hdiff
  have he : c ^ 2 - c = 0 := by
    by_contra hn
    have h := natDegree_le_of_dvd hdiff (C_ne_zero.mpr hn)
    rw [trinom_degree K k hk, natDegree_C] at h
    omega
  apply mul_left_cancel₀ hc
  rw [← sq, mul_one, sub_eq_zero.mp he]

lemma period_dvd (k : ℕ) :
    (X ^ k + X + 1 : (ZMod 2)[X]) ∣ X ^ a k + 1 := by
  rw [root_test, period_order]
  exact pow_orderOf_eq_one _

lemma short_le (k : ℕ) (hk : 2 ≤ k) : k ≤ a k := by
  have hn := positive_period k hk
  have h : (X ^ a k + 1 : (ZMod 2)[X]).natDegree = a k := by
    simpa using (natDegree_X_pow_add_C (n := a k) (r := (1 : ZMod 2)))
  have hz : (X ^ a k + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at h
    omega
  simpa only [trinomial_degree k hk, h] using natDegree_le_of_dvd (period_dvd k) hz

/-- If an early iterate fixes y^(q-1), it scales y by a base field scalar.
The previous lemma then forces an early period of the short trinomial. -/
lemma projective_orbit (K L : Type) [Field K] [Field L] [Fintype K] [Finite L]
    [Algebra K L] [CharP K 2] [CharP L 2] (k : ℕ) (hk : 2 ≤ k)
    (hr : Module.finrank K L = a k) :
    let q := Fintype.card K
    ∃ y : L, y ≠ 0 ∧ y ^ (q ^ k) = y ^ q + y ∧
      ∀ s : ℕ, 0 < s → s < a k → (y ^ (q-1)) ^ (q ^ s) ≠ y ^ (q-1) := by
  let q := Fintype.card K
  let T := (frobeniusAlgHom K L).toLinearMap
  let f : K[X] := X ^ k + X + 1
  let ι := ZMod.castHom (by decide : 2 ∣ 2) K
  have hd : f ∣ X ^ Module.finrank K L - 1 := by
    rw [hr, CharTwo.sub_eq_add]
    simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      using Polynomial.map_dvd ι (period_dvd k)
  obtain ⟨y, hy⟩ := prescribed_annihilator K L f hd
  have hy0 : y ≠ 0 := by
    intro he
    have hu := (hy 1).mp (by rw [he, _root_.map_zero])
    have h := natDegree_le_of_dvd hu one_ne_zero
    rw [show f.natDegree = k from trinom_degree K k hk, natDegree_one] at h
    omega
  refine ⟨y, hy0, ?_, ?_⟩
  · have h := (hy f).mpr dvd_rfl
    simp only [f, _root_.map_add, _root_.map_pow, aeval_X, _root_.map_one,
      LinearMap.add_apply, Module.End.one_apply, frob_pow] at h
    change y ^ (q ^ k) + y ^ q + y = 0 at h
    rwa [add_assoc, ← CharTwo.sub_eq_add, sub_eq_zero] at h
  · intro s hs hlt he
    let z := y ^ (q ^ s) / y
    have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ hy0) hy0
    have hz1 : z ^ (q-1) = 1 := by
      unfold z
      rw [div_pow, ← pow_mul, Nat.mul_comm, pow_mul, he, div_self (pow_ne_zero _ hy0)]
    have hzq : z ^ q = z := by
      have hq : 1 ≤ q := Fintype.card_pos
      calc
        z ^ q = z ^ (q - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hq]
        _ = z := by rw [hz1, one_mul]
    obtain ⟨c, hc⟩ := fixed_scalar K L z hzq
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, _root_.map_zero] at hc
      exact hz hc.symm
    have hdiv : f ∣ X ^ s - C c := by
      apply (hy _).mp
      rw [_root_.map_sub, _root_.map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
        frob_pow, Module.algebraMap_end_apply, Algebra.smul_def, hc, div_mul_cancel₀ _ hy0, sub_self]
    rw [scalar_one hk c hc0 hdiv, C_1, CharTwo.sub_eq_add] at hdiv
    have hs' : (X ^ k + X + 1 : (ZMod 2)[X]) ∣ X ^ s + 1 := by
      apply (Polynomial.map_dvd_map' ι).mp
      simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
        using hdiv
    exact (not_le_of_gt hlt) (Nat.sInf_le (s := {n : ℕ | 0 < n ∧
      (X ^ k + X + 1 : (ZMod 2)[X]) ∣ X ^ n + 1}) ⟨hs, hs'⟩)

/-- The squared form of the finite field case of Katz, An estimate for character
sums (1989), Theorem 1, https://web.math.princeton.edu/~nmk/old/estcharsums.pdf.
The orbit condition says that x generates L over K. -/
def H1 : Prop := ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [CharP K 2] [CharP L 2], 2 ≤ Module.finrank K L →
    ∀ x : L, (∀ s : ℕ, 0 < s → s < Module.finrank K L → x ^ (Fintype.card K ^ s) ≠ x) →
    ∀ χ : MulChar L ℂ, χ ≠ 1 →
    ‖∑ t : K, χ (x + algebraMap K L t)‖ ^ 2 ≤
      ((↑(Module.finrank K L - 1) : ℝ) ^ 2) * Fintype.card K

lemma line_order (h : H1) (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [CharP K 2] [CharP L 2] (hr : 2 ≤ Module.finrank K L)
    (hq : (Module.finrank K L - 1) ^ 2 < Fintype.card K) (x : L)
    (hx : ∀ s : ℕ, 0 < s → s < Module.finrank K L → x ^ (Fintype.card K ^ s) ≠ x)
    (e : ℕ) (he : ∀ t : K, (x + algebraMap K L t) ^ e = 1) :
    Fintype.card L - 1 ∣ e := by
  by_contra hn
  have he0 : e ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hc : Fintype.card L - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt Fintype.one_lt_card)
  obtain ⟨ψ, hψ⟩ := MulChar.exists_mulChar_orderOf L (dvd_refl _)
    (Complex.isPrimitiveRoot_exp _ hc)
  have hne : ψ ^ e ≠ 1 := by
    intro heq
    exact hn (hψ ▸ orderOf_dvd_of_pow_eq_one heq)
  have hone (t : K) : (ψ ^ e) (x + algebraMap K L t) = 1 := by
    rw [MulChar.pow_apply' _ he0, ← _root_.map_pow, he, _root_.map_one]
  have hb := h K L hr x hx _ hne
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Complex.norm_natCast] at hb
  have hlt : ((↑(Module.finrank K L - 1) : ℝ) ^ 2) < Fintype.card K := by
    exact_mod_cast hq
  rw [sq] at hb
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hlt (by positivity))

lemma kernel_period {L : Type} [Field L] [CharP L 2] (q k : ℕ) (hq : 2 ≤ q)
    (w : L) (hw : w ≠ 0) (hker : w ^ (q ^ k) = w ^ q + w) :
    w ^ ((q-1) * a ((q^k-1)/(q-1))) = 1 := by
  let N := (q^k-1)/(q-1)
  have he : (q-1)*N+1 = q^k := by
    unfold N
    rw [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q k)]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  let x := w ^ (q-1)
  have hx : x ^ N + x + 1 = 0 := by
    apply mul_right_cancel₀ hw
    unfold x
    rw [zero_mul, add_mul, add_mul, one_mul, ← pow_mul, ← pow_succ, he,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), hker, add_assoc,
      CharTwo.add_self_eq_zero]
  let ι := ZMod.castHom (by decide : 2 ∣ 2) L
  have hd := Polynomial.eval₂_dvd ι x (period_dvd N)
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hx, zero_dvd_iff] at hd
  rw [← CharTwo.sub_eq_add, sub_eq_zero] at hd
  rw [pow_mul]
  exact hd

lemma line_kernel (K L : Type) [Field K] [Field L] [Fintype K] [Algebra K L]
    (k : ℕ) (y : L) (hy : y ^ (Fintype.card K ^ k) = y ^ Fintype.card K + y)
    (t : K) :
    let q := Fintype.card K
    let w := y ^ q + algebraMap K L t * y
    w ^ (q ^ k) = w ^ q + w := by
  let F := frobeniusAlgHom K L
  have he (z : L) : (F ^ k) z = z ^ (Fintype.card K ^ k) := by
    rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]
  have hc : (y ^ Fintype.card K) ^ (Fintype.card K ^ k) =
      (y ^ (Fintype.card K ^ k)) ^ Fintype.card K := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  dsimp only
  rw [← he, _root_.map_add, _root_.map_mul, AlgHom.commutes, he, he, hc, hy]
  change F (F y + y) + algebraMap K L t * (F y + y) =
    F (F y + algebraMap K L t * y) + (F y + algebraMap K L t * y)
  rw [_root_.map_add, _root_.map_add, _root_.map_mul, AlgHom.commutes]
  ring

/- The projective orbit separates all polynomials of degree below r. -/
open IntermediateField in
lemma full_degree (K L : Type) [Field K] [Field L] [Fintype K] [Finite L]
    [Algebra K L] (r : ℕ) (x : L)
    (hx : ∀ s : ℕ, 0 < s → s < r → x ^ (Fintype.card K ^ s) ≠ x) :
    r ≤ (minpoly K x).natDegree := by
  let E := K⟮x⟯
  let z : E := ⟨x, mem_adjoin_simple_self K x⟩
  let : Fintype E := Fintype.ofFinite E
  have he : x ^ Fintype.card E = x := by
    have h := congrArg E.val (FiniteField.pow_card z)
    rw [_root_.map_pow] at h
    exact h
  rw [Module.card_eq_pow_finrank (K := K)] at he
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  by_contra! h
  exact hx _ Module.finrank_pos h he

lemma same_factors (K L : Type) [Field K] [Field L] [Fintype K] [Finite L]
    [Algebra K L] (x : L) (u v : Multiset K)
    (hu : u.card < (minpoly K x).natDegree) (hv : v.card < (minpoly K x).natDegree)
    (h : (aeval x (u.map fun t => X - C t).prod) ^ (Fintype.card K - 1) =
      (aeval x (v.map fun t => X - C t).prod) ^ (Fintype.card K - 1)) :
    u = v := by
  let P := (u.map fun t => X - C t).prod
  let Q := (v.map fun t => X - C t).prod
  have hP : P.natDegree = u.card := natDegree_multiset_prod_X_sub_C_eq_card _
  have hQ : Q.natDegree = v.card := natDegree_multiset_prod_X_sub_C_eq_card _
  have hmin (g : K[X]) (hg : g.natDegree < (minpoly K x).natDegree)
      (hz : aeval x g = 0) : g = 0 := by
    by_contra hn
    exact hg.not_ge (natDegree_le_of_dvd (minpoly.dvd K x hz) hn)
  have hp0 : aeval x P ≠ 0 := fun he =>
    (monic_multisetProd_X_sub_C u).ne_zero (hmin P (by rwa [hP]) he)
  have hq0 : aeval x Q ≠ 0 := fun he =>
    (monic_multisetProd_X_sub_C v).ne_zero (hmin Q (by rwa [hQ]) he)
  let a := aeval x P / aeval x Q
  have ha : a ^ (Fintype.card K - 1) = 1 := by
    dsimp only [a, P, Q]
    rw [div_pow, h, div_self (pow_ne_zero _ hq0)]
  have he : a ^ Fintype.card K = a := by
    calc
      _ = a ^ (Fintype.card K - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
      _ = a := by rw [ha, one_mul]
  obtain ⟨c, hc⟩ := fixed_scalar K L a he
  have hc0 : c ≠ 0 := by
    intro heq
    rw [heq, _root_.map_zero] at hc
    exact div_ne_zero hp0 hq0 hc.symm
  have hg : P - C c * Q = 0 := by
    refine hmin _ ((natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)) ?_
    · rwa [hP]
    · rw [natDegree_C_mul hc0, hQ]; exact hv
    · rw [_root_.map_sub, _root_.map_mul, aeval_C, hc, div_mul_cancel₀ _ hq0, sub_self]
  have hroots := congrArg Polynomial.roots (sub_eq_zero.mp hg)
  simpa only [P, Q, roots_C_mul _ hc0, roots_multiset_prod_X_sub_C] using hroots

/-- Count multisets of at most r-1 translates. Their products remain distinct
after taking the (q-1)-st power by same_factors. Each is a d-th root of unity. -/
lemma product_bound (K L : Type) [Field K] [Field L] [Fintype K] [Finite L]
    [Algebra K L] [CharP L 2] (x : L) (r d : ℕ) (hr : 0 < r) (hd : 0 < d)
    (hx : ∀ s : ℕ, 0 < s → s < r → x ^ (Fintype.card K ^ s) ≠ x)
    (he : ∀ t : K, (x + algebraMap K L t) ^ ((Fintype.card K - 1)*d) = 1) :
    (r - 1 + Fintype.card K).choose (Fintype.card K) ≤ d := by
  classical
  let q := Fintype.card K
  let I := Σ i : Fin r, Sym K i.val
  let S : I → Multiset K := fun z => z.2
  let P (u : Multiset K) : K[X] := (u.map fun t => X - C t).prod
  let f : I → L := fun z => (aeval x (P (S z))) ^ (q-1)
  have hc : Fintype.card I = (r - 1 + q).choose q := by
    unfold I
    rw [Fintype.card_sigma]
    simp only [Sym.card_sym_eq_multichoose]
    rw [Finset.sum_fin_eq_sum_range, ← Nat.sum_range_multichoose, Nat.sub_add_cancel hr]
    exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)
  have hdeg (z : I) : (S z).card < (minpoly K x).natDegree := by
    have hcard : (S z).card = z.1.val := Sym.card_coe
    rw [hcard]
    exact z.1.isLt.trans_le (full_degree K L r x hx)
  have hi : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ heq
    have huv := same_factors K L x _ _ (hdeg ⟨i,u⟩) (hdeg ⟨j,v⟩) heq
    change (u : Multiset K) = (v : Multiset K) at huv
    have hij := congrArg Multiset.card huv
    rw [Sym.card_coe, Sym.card_coe] at hij
    obtain rfl := Fin.ext hij
    rw [Sym.ext huv]
  have hp (u : Multiset K) : (aeval x (P u)) ^ ((q-1)*d) = 1 := by
    induction u using Multiset.induction_on with
    | empty => simp [P]
    | cons t u ih =>
      have hpu : P (t ::ₘ u) = (X - C t) * P u := by simp [P]
      rw [hpu, _root_.map_mul, _root_.map_sub, aeval_X, aeval_C, CharTwo.sub_eq_add,
        mul_pow, he, ih, one_mul]
  have hroots : (Finset.univ.image f).val ⊆ (X ^ d - C 1 : L[X]).roots := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_roots (X_pow_sub_C_ne_zero hd 1), IsRoot, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero]
    exact (pow_mul _ _ _).symm.trans (hp (S i))
  have h := card_le_degree_of_subset_roots hroots
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hc, natDegree_X_pow_sub_C] at h
  exact h

/-- For each t in the base field, y*(x+t) = y^q + t*y is in the same
Frobenius kernel as y. Their quotient inherits the common exponent. -/
lemma line_witness (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [CharP K 2] [CharP L 2] (k : ℕ) (hk : 2 ≤ k)
    (hr : Module.finrank K L = a k) :
    let q := Fintype.card K
    let N := (q^k-1)/(q-1)
    ∃ x : L, (∀ s : ℕ, 0 < s → s < a k → x ^ (q ^ s) ≠ x) ∧ x ^ a N = 1 ∧
      ∀ t : K, (x + algebraMap K L t) ^ ((q-1)*a N) = 1 := by
  let q := Fintype.card K
  let N := (q^k-1)/(q-1)
  let e := (q-1)*a N
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr2 := hk.trans (short_le k hk)
  obtain ⟨y, hy, hv, hx⟩ := projective_orbit K L k hk hr
  let x := y ^ (q-1)
  have he (t : K) : (x + algebraMap K L t) ^ e = 1 := by
    have hn : x + algebraMap K L t ≠ 0 := by
      intro hz
      have ht : x = algebraMap K L t := by
        rwa [← CharTwo.sub_eq_add, sub_eq_zero] at hz
      apply hx 1 (by decide) hr2
      change x ^ (q ^ 1) = x
      rw [pow_one, ht, ← _root_.map_pow, FiniteField.pow_card]
    have hw := mul_ne_zero hn hy
    have hw' : (x + algebraMap K L t) * y = y ^ q + algebraMap K L t * y := by
      unfold x
      rw [add_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hl := line_kernel K L k y hv t
    have hb := kernel_period q k hq _ hw (by rw [hw']; exact hl)
    rw [mul_pow, kernel_period q k hq y hy hv, mul_one] at hb
    exact hb
  have hyper := kernel_period q k hq y hy hv
  rw [pow_mul] at hyper
  exact ⟨x, hx, hyper, he⟩

lemma large_field (h : H1) (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [CharP K 2] [CharP L 2] (k : ℕ) (hk : 2 ≤ k)
    (hr : Module.finrank K L = a k) (hlarge : (a k - 1)^2 < Fintype.card K) :
    let q := Fintype.card K
    (q ^ a k - 1) / (q - 1) ∣ a ((q ^ k - 1) / (q - 1)) := by
  let q := Fintype.card K
  let N := (q^k-1)/(q-1)
  let e := (q-1)*a N
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr2 := hk.trans (short_le k hk)
  obtain ⟨x, hx, _, he⟩ := line_witness K L k hk hr
  have hd := line_order h K L (by rw [hr]; exact hr2) (by rwa [hr]) x (by rw [hr]; exact hx) e he
  rw [Module.card_eq_pow_finrank (K := K), hr] at hd
  change q ^ a k - 1 ∣ (q-1) * a N at hd
  exact (mul_dvd_mul_iff_left (by omega : q-1 ≠ 0)).mp
    (by rw [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q (a k))]; exact hd)

/-- The elementary degree obstruction. For a period d = n*i+j with 0 < j < n,
the relation X^n = X+1 gives (X+1)^(i+1) = X^(n-j) modulo the trinomial.
Both sides have degree below n when d ≤ n*(n-1). -/
lemma quadratic_bound (n : ℕ) (hn : 2 ≤ n) : n * (n-1) < a n := by
  let f : (ZMod 2)[X] := X ^ n + X + 1
  let r := AdjoinRoot.root f
  have hr : r ^ n = r + 1 := by
    have h : r ^ n + r + 1 = 0 := by
      simpa only [f, _root_.map_add, _root_.map_pow, AdjoinRoot.mk_X, _root_.map_one]
        using (show AdjoinRoot.mk f (X ^ n + X + 1) = 0 from AdjoinRoot.mk_self)
    have h2 : (1 : AdjoinRoot f) + 1 = 0 := (plus_one_iff _).mpr rfl
    have hrr : r + r = 0 := by rw [← mul_one r, ← mul_add, h2, mul_zero]
    linear_combination h - hrr - h2
  have hh : r ^ a n = 1 := (root_test n _).mp (period_dvd n)
  have impossible (p : (ZMod 2)[X]) (hp : AdjoinRoot.mk f p = 0)
      (hne : p ≠ 0) (hdeg : p.natDegree < n) : False := by
    have h := natDegree_le_of_dvd ((AdjoinRoot.mk_eq_zero (f := f)).mp hp) hne
    rw [show f.natDegree = n from trinomial_degree n hn] at h
    exact hdeg.not_ge h
  have hlin : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa using natDegree_X_add_C (1 : ZMod 2)
  by_contra! hsmall
  let i := a n / n
  let j := a n % n
  have hj : j < n := Nat.mod_lt _ (by omega)
  have hd : n * i + j = a n := Nat.div_add_mod _ _
  have hi : i ≤ n-1 := Nat.le_of_mul_le_mul_left (by omega : n*i ≤ n*(n-1)) (by omega)
  have hi0 := positive_period n hn
  by_cases hj0 : j = 0
  · have hip : i ≠ 0 := by intro h; rw [h, mul_zero] at hd; omega
    apply impossible ((X + 1)^i - 1)
    · rw [_root_.map_sub, _root_.map_pow, _root_.map_add, _root_.map_one, AdjoinRoot.mk_X]
      change (r + 1) ^ i - 1 = 0
      rw [← hr, ← pow_mul, show n*i = a n by omega, hh, sub_self]
    · intro he
      have := congrArg (Polynomial.eval (1 : ZMod 2)) he
      simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, CharTwo.add_self_eq_zero,
        zero_pow hip, eval_zero, zero_sub, neg_eq_zero, one_ne_zero] at this
    · refine (natDegree_sub_le ..).trans_lt ?_
      rw [natDegree_pow, hlin, natDegree_one]
      omega
  · have hi' : i < n-1 := by
      apply Nat.lt_of_mul_lt_mul_left (show n*i < n*(n-1) by omega)
    apply impossible ((X + 1)^(i+1) - X^(n-j))
    · rw [_root_.map_sub, _root_.map_pow, _root_.map_pow, _root_.map_add,
        _root_.map_one, AdjoinRoot.mk_X]
      change (r + 1) ^ (i+1) - r ^ (n-j) = 0
      rw [← hr, ← pow_mul, Nat.mul_succ, show n*i+n = a n + (n-j) by omega,
        pow_add, hh, one_mul, sub_self]
    · intro he
      have := congrArg (Polynomial.eval (0 : ZMod 2)) he
      simp [zero_pow (by omega : n-j ≠ 0)] at this
    · refine (natDegree_sub_le ..).trans_lt ?_
      rw [natDegree_pow, hlin, natDegree_X_pow]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a046932.R1.H1.lean#L53-L119 (via LTS Wiki)
private theorem transfer_period (k m : ℕ) (hm : 1 ≤ m) :
    a (((2^m)^k-1)/(2^m-1)) ∣ ((2^m)^a k-1)/(2^m-1) := by
  let trinomial := fun j : ℕ => (X ^ j + X + 1 : (ZMod 2)[X])
  have hshort : trinomial k ∣ X ^ a k + 1 := period_dvd k
  have hq : 2 ≤ (2 : ℕ) ^ m := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm)
  have geom (j : ℕ) :
      (∑ i ∈ Finset.range j, ((2 : ℕ) ^ m) ^ i) = ((2 ^ m)^j - 1) / (2 ^ m - 1) :=
    by rw [Nat.geomSum_eq hq]
  let n := ((2 ^ m)^k - 1) / (2 ^ m - 1)
  let s := ((2 ^ m)^a k - 1) / (2 ^ m - 1)
  let f := trinomial n
  let r := AdjoinRoot.root f
  rw [period_order, orderOf_dvd_iff_pow_eq_one]
  change r ^ s = 1
  let R := AdjoinRoot f
  by_cases hn : Nontrivial R
  · let _ : Nontrivial R := hn
    let _ : CharP R 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) R) 2 (by decide)
    let T : Module.End (ZMod 2) R :=
      (((AddMonoidHom.mulLeft r).comp (iterateFrobenius R 2 m).toAddMonoidHom)).toZModLinearMap 2
    have hT (x : R) : T x = r * x ^ ((2 : ℕ) ^ m) := rfl
    have hpower (j : ℕ) :
        (T ^ j) 1 = r ^ ∑ i ∈ Finset.range j, ((2 : ℕ) ^ m) ^ i := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, hT, ih, ← pow_mul]
        have hsum : (∑ i ∈ Finset.range (j + 1), ((2 : ℕ) ^ m) ^ i) =
            1 + (∑ i ∈ Finset.range j, ((2 : ℕ) ^ m) ^ i) * 2 ^ m := by
          rw [Finset.sum_range_succ', Finset.sum_mul]
          simp only [pow_zero, pow_succ]
          omega
        rw [hsum, pow_add, pow_one]
    let E : (ZMod 2)[X] →ₐ[ZMod 2] Module.End (ZMod 2) R := Polynomial.aeval T
    have hX : E X = T := Polynomial.aeval_X T
    have hmk : r ^ n + r + 1 = 0 := by
      change (AdjoinRoot.mk f X) ^ n + AdjoinRoot.mk f X + 1 = 0
      simpa only [trinomial, _root_.map_add, _root_.map_pow, _root_.map_one] using
        (show AdjoinRoot.mk f (trinomial n) = 0 from AdjoinRoot.mk_self)
    have hf : E (trinomial k) 1 = 0 := by
      simp only [trinomial, _root_.map_add, _root_.map_pow, _root_.map_one, hX, LinearMap.add_apply, Module.End.one_apply]
      rw [hpower, geom, hT, one_pow, mul_one]
      exact hmk
    obtain ⟨g, hg⟩ := hshort
    have hperiod : E (X ^ a k + 1) 1 = 0 := by
      rw [hg, mul_comm (trinomial k) g, _root_.map_mul, Module.End.mul_apply, hf, _root_.map_zero]
    simp only [_root_.map_add, _root_.map_pow, _root_.map_one, hX, LinearMap.add_apply, Module.End.one_apply] at hperiod
    rw [hpower, geom] at hperiod
    exact (plus_one_iff _).mp hperiod
  · exact (not_nontrivial_iff_subsingleton.mp hn).elim _ _

/-- The quadratic bound is sharp on this whole row. -/
lemma second_row (m : ℕ) (hm : 1 ≤ m) :
    ((2 ^ m) ^ a 2 - 1) / (2 ^ m - 1) ∣ a (((2 ^ m) ^ 2 - 1) / (2 ^ m - 1)) := by
  have ha : a 2 = 3 := by
    have hu : a 2 ≤ 3 := by
      apply Nat.sInf_le
      refine ⟨by decide, X + 1, ?_⟩
      have he : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      linear_combination -(X^2+X) * he
    have hl := quadratic_bound 2 (by decide)
    omega
  let q := 2 ^ m
  have hq : 2 ≤ q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hu := transfer_period 2 m hm
  have hN : (q^2-1)/(q-1) = q+1 := by
    rw [← Nat.geomSum_eq hq]
    simp [Finset.sum_range_succ, Nat.add_comm]
  have hD : (q^3-1)/(q-1) = (q+1)*q+1 := by
    rw [← Nat.geomSum_eq hq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  change a ((q^2-1)/(q-1)) ∣ (q^a 2-1)/(q-1) at hu
  change (q^a 2-1)/(q-1) ∣ a ((q^2-1)/(q-1))
  rw [ha, hD, hN] at hu ⊢
  have hl := quadratic_bound (q+1) (by omega)
  rw [Nat.add_sub_cancel] at hl
  exact dvd_of_eq (Nat.le_antisymm hl (Nat.le_of_dvd (by positivity) hu))
lemma repunit_large (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) :
    2 ≤ (q^k-1)/(q-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q-1)).mpr
  have he := Nat.pow_le_pow_right (by omega : 0 < q) hk
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q),
    Nat.sub_add_cancel (Nat.one_le_pow k q (by omega))]

lemma prime_obstruction {n D : ℕ} (hn : 2 ≤ n) (hD : 0 < D) (hu : a n ∣ D) (hl : ¬ D ∣ a n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D ∧ a n ∣ D / p ∧ n * (n-1) < D / p := by
  obtain ⟨u, hu⟩ := hu
  have h1 : u ≠ 1 := by
    rintro rfl
    simp [hu] at hl
  obtain ⟨p, hp, v, hv⟩ := Nat.exists_prime_and_dvd h1
  have he : D = (a n * v) * p := by rw [hu, hv]; ring
  have hd : D/p = a n * v := by rw [he, Nat.mul_div_cancel _ hp.pos]
  have hv0 : v ≠ 0 := by
    intro hz
    rw [he, hz, mul_zero, zero_mul] at hD
    exact Nat.lt_irrefl _ hD
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · rw [he]
    exact dvd_mul_left _ _
  · rw [hd]; exact dvd_mul_right _ _
  · rw [hd]
    exact (quadratic_bound n hn).trans_le (Nat.le_mul_of_pos_right _ (by omega))

lemma orbit_filter (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [CharP K 2] [CharP L 2] (k : ℕ) (hk : 2 ≤ k)
    (hr : Module.finrank K L = a k) :
    let q := Fintype.card K
    let N := (q^k-1)/(q-1)
    (a k - 1 + q).choose q ≤ a N ∧
      ∀ s : ℕ, 0 < s → s < a k → ¬ a N ∣ q^s - 1 := by
  intro q N
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨x, hx, he, ht⟩ := line_witness K L k hk hr
  refine ⟨product_bound K L x (a k) (a N) (positive_period k hk)
    (positive_period N (repunit_large q k hq hk)) hx ht, ?_⟩
  intro s hs hlt hd
  apply hx s hs hlt
  have hpow := (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one he).trans hd))
  change x ^ (q^s) = x
  calc
    _ = x ^ (q ^ s - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega : 0 < q))]
    _ = _ := by rw [hpow, one_mul]

lemma with_extension (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) {P : Prop}
    (h : ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L]
      [Algebra K L] [CharP K 2] [CharP L 2],
      Fintype.card K = 2 ^ m → Module.finrank K L = a k → P) : P := by
  let K := GaloisField 2 m
  let L := GaloisField 2 (m * a k)
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have hmn : m ≠ 0 := by omega
  have hnr := mul_ne_zero hmn (positive_period k hk).ne'
  have hK : Fintype.card K = 2 ^ m := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 m hmn
  obtain ⟨i⟩ : Nonempty (K →ₐ[ZMod 2] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 hmn, GaloisField.finrank 2 hnr]
      exact dvd_mul_right _ _)
  let : Algebra K L := i.toRingHom.toAlgebra
  have hr : Module.finrank K L = a k := by
    apply Nat.pow_right_injective (by simpa [hK] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) hm) : 2 ≤ Fintype.card K)
    change Fintype.card K ^ Module.finrank K L = Fintype.card K ^ a k
    rw [← Module.card_eq_pow_finrank, hK, ← pow_mul, Fintype.card_eq_nat_card]
    exact GaloisField.card 2 (m * a k) hnr
  exact h K L hK hr

/-- Two unconditional lower bounds and a restriction on the multiplicative
order of q modulo the period. -/
theorem period_bounds (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    let q := 2 ^ m
    let N := (q^k-1)/(q-1)
    N * (N-1) < a N ∧ (a k - 1 + q).choose q ≤ a N ∧
      ∀ s : ℕ, 0 < s → s < a k → ¬ a N ∣ q^s - 1 := by
  intro q N
  have hq : 2 ≤ q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  refine ⟨quadratic_bound N (repunit_large q k hq hk), ?_⟩
  apply with_extension k m hk hm
  intro K L _ _ _ _ _ _ _ hK hr
  simpa only [hK] using orbit_filter K L k hk hr

/-- In the complementary range only check prime deletions which survive
the quadratic bound, the product count and the orbit test. Each prime
may use its own vector in a field of degree m*a(k) over the binary field. -/
def H2 : Prop := ∀ k m : ℕ, 3 ≤ k → 1 ≤ m → 2 ^ m ≤ (a k - 1) ^ 2 →
    let q := 2 ^ m
    let N := (q ^ k - 1) / (q - 1)
    let D := (q ^ a k - 1) / (q - 1)
    ∀ p : ℕ, p.Prime → p ∣ D → N * (N-1) < D / p →
      (a k - 1 + q).choose q ≤ D / p →
      (∀ s : ℕ, 0 < s → s < a k → ¬ D / p ∣ q ^ s - 1) →
      ∃ w : GaloisField 2 (m * a k), w ≠ 0 ∧ w ^ (q ^ k) = w ^ q + w ∧
        (w ^ (q-1)) ^ (D / p) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a046932_R1.H2 := by
  intro h1 h2 k m hk hm
  rw [Nat.mul_comm (a k) m, Nat.mul_comm k m, pow_mul, pow_mul]
  by_cases hk2 : k = 2
  · subst k; exact second_row m hm
  have hk3 : 3 ≤ k := by omega
  rcases lt_or_ge ((a k - 1)^2) (2^m) with hlarge | hsmall
  · apply with_extension k m hk hm
    intro K L _ _ _ _ _ _ _ hK hr
    simpa only [hK] using large_field h1 K L k hk hr (by rwa [hK])
  let q := 2 ^ m
  let N := (q ^ k - 1) / (q - 1)
  let D := (q ^ a k - 1) / (q - 1)
  have hq : 2 ≤ q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hn : 2 ≤ N := repunit_large q k hq hk
  have hd : 2 ≤ D := repunit_large q (a k) hq (hk.trans (short_le k hk))
  change D ∣ a N
  by_contra hf
  obtain ⟨p, hp, hpd, hdiv, hb⟩ :=
    prime_obstruction hn (by omega : 0 < D) (transfer_period k m hm) hf
  have hfilter := (period_bounds k m hk hm).2
  obtain ⟨w, hw, hv, hne⟩ := h2 k m hk3 hm hsmall p hp hpd hb
    (hfilter.1.trans (Nat.le_of_dvd (by omega : 0 < D / p) hdiv))
    (fun s hs hlt hbad => hfilter.2 s hs hlt (hdiv.trans hbad))
  have he := kernel_period q k hq w hw hv
  rw [pow_mul] at he
  exact hne (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one he).trans hdiv))

end OMA.R_oeis_a046932_R1_H2_R2
