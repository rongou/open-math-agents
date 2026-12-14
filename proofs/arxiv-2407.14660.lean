import OMAStatements.S_arxiv_2407_14660

-- Subspace-polynomial identities: Carlet–Hou, arXiv:2407.14660.
-- The coefficient distribution and its Fourier recursion follow Cheng, arXiv:2610.06445.

open Polynomial
open scoped BigOperators

namespace InverseSum

noncomputable section
open Classical
variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

local instance : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2

lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma add_self_binary (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]

lemma neg_binary (x : K) : -x = x := neg_eq_of_add_eq_zero_left (add_self_binary x)

variable [Fintype K]

def carrier (V : Submodule (ZMod 2) K) : Finset K := Finset.univ.filter (· ∈ V)

@[simp] lemma mem_carrier {V : Submodule (ZMod 2) K} {x : K} : x ∈ carrier V ↔ x ∈ V := by
  simp [carrier]

lemma carrier_card (V : Submodule (ZMod 2) K) : (carrier V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have e : (carrier V : Type _) ≃ V :=
    Equiv.subtypeEquivRight (fun _ => mem_carrier)
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card] at h
  exact h

def subpoly (V : Submodule (ZMod 2) K) : K[X] := ∏ x ∈ carrier V, (X - C x)

lemma subpoly_monic (V : Submodule (ZMod 2) K) : (subpoly V).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

@[simp] lemma subpoly_degree (V : Submodule (ZMod 2) K) : (subpoly V).natDegree = 2 ^ Module.finrank (ZMod 2) V := by
  rw [subpoly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [carrier_card]

@[simp] lemma subpoly_eval_zero_iff {V : Submodule (ZMod 2) K} {x : K} :
    (subpoly V).eval x = 0 ↔ x ∈ V := by
  simp [subpoly, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := x)]

lemma subpoly_unique {V : Submodule (ZMod 2) K} {p : K[X]} (hm : p.Monic)
    (hd : p.natDegree ≤ 2 ^ Module.finrank (ZMod 2) V) (hr : ∀ x ∈ V, p.eval x = 0) :
    p = subpoly V := by
  apply eq_of_monic_of_dvd_of_natDegree_le (subpoly_monic V) hm _ (by simpa)
  change ((carrier V).val.map fun a => X - C a).prod ∣ p
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero _).2
  apply Multiset.le_iff_subset (carrier V).nodup |>.2
  intro x hx
  exact (mem_roots hm.ne_zero).2 (hr x (mem_carrier.1 hx))

def linpoly (b : ℕ → K) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range d, C (b i) * X ^ (2 ^ i)

lemma eval_linpoly_add (b : ℕ → K) (d : ℕ) (x y : K) :
    (linpoly b d).eval (x + y) = (linpoly b d).eval x + (linpoly b d).eval y := by
  simp only [linpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    add_pow_char_pow, mul_add, Finset.sum_add_distrib]

lemma coeff_linpoly (b : ℕ → K) {d i : ℕ} (hi : i < d) :
    (linpoly b d).coeff (2 ^ i) = b i := by
  classical
  simp only [linpoly, finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji, (Nat.pow_right_injective (a := 2) le_rfl).eq_iff]
  · simp [hi]

lemma linpoly_step (b : ℕ → K) (d : ℕ) (a : K) :
    (linpoly b d)^2 + C a * linpoly b d =
      linpoly (fun i => (if i = 0 then 0 else b (i - 1)^2) +
        (if i < d then a * b i else 0)) (d + 1) := by
  classical
  rw [linpoly, sum_pow_char, Finset.mul_sum]
  have hsq : ∀ i : ℕ, (C (b i) * X ^ (2 ^ i)) ^ 2 =
      C (b i ^ 2) * X ^ (2 ^ (i + 1)) := by
    intro i
    rw [mul_pow, ← map_pow, ← pow_mul, pow_succ (2 : ℕ) i]
  simp_rw [hsq, ← mul_assoc, ← map_mul]
  unfold linpoly
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp
  · rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, map_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]

lemma subpoly_linearized (V : Submodule (ZMod 2) K) : ∃ b : ℕ → K, subpoly V = linpoly b (Module.finrank (ZMod 2) V + 1) := by
  have e : Submodule.span (ZMod 2) (↑(carrier V) : Set K) = V := by
    have hs : (↑(carrier V) : Set K) = V := Set.ext fun _ => mem_carrier
    rw [hs, Submodule.span_eq]
  rw [← e]
  generalize carrier V = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty, finrank_bot, zero_add]
    have hc : carrier (⊥ : Submodule (ZMod 2) K) = {0} := by ext x; simp
    exact ⟨fun _ => 1, by simp [subpoly, hc, linpoly]⟩
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm]
    let W : Submodule (ZMod 2) K := Submodule.span _ (↑s : Set K)
    change ∃ b, subpoly (W ⊔ Submodule.span _ {a}) =
      linpoly b (Module.finrank (ZMod 2) (W ⊔ Submodule.span _ {a} : Submodule (ZMod 2) K) + 1)
    by_cases h : a ∈ W
    · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem a W).2 h)]
      exact ih
    · rw [Submodule.finrank_sup_span_singleton h]
      obtain ⟨b, hb⟩ := ih
      change subpoly W = linpoly b (Module.finrank (ZMod 2) W + 1) at hb
      let p := subpoly W
      have hd : p.natDegree = 2 ^ Module.finrank (ZMod 2) W := subpoly_degree W
      have hm : p.Monic := subpoly_monic W
      have hpos : 0 < p.natDegree := by rw [hd]; positivity
      have hdeg₂ : (p ^ 2).natDegree = 2 ^ (Module.finrank (ZMod 2) W + 1) := by
        rw [natDegree_pow, hd, pow_succ, mul_comm]
      have hdeg₁ : (C (p.eval a) * p).natDegree < (p ^ 2).natDegree := by
        rw [natDegree_pow, natDegree_C_mul (mt subpoly_eval_zero_iff.1 h)]
        omega
      have hp : p ^ 2 + C (p.eval a) * p = subpoly (W ⊔ Submodule.span _ {a}) := by
        refine subpoly_unique (Monic.add_of_left (hm.pow 2) (degree_lt_degree hdeg₁))
          (by rw [natDegree_add_eq_left_of_natDegree_lt hdeg₁, hdeg₂, Submodule.finrank_sup_span_singleton h]) ?_
        intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        have hy' : p.eval y = 0 := subpoly_eval_zero_iff.2 hy
        have had (x y : K) : p.eval (x + y) = p.eval x + p.eval y := by
          simpa only [p, hb] using eval_linpoly_add b (Module.finrank (ZMod 2) W + 1) x y
        rcases zmod_two_cases c with rfl | rfl
        · simp [hy']
        · simp [had, hy', pow_two, add_self_binary]
      rw [← hp, show p = linpoly b (Module.finrank (ZMod 2) W + 1) from hb, linpoly_step]
      exact ⟨_, rfl⟩

def submap (V : Submodule (ZMod 2) K) : K →ₗ[ZMod 2] K where
  toFun x := (subpoly V).eval x
  map_add' x y := by
    obtain ⟨b, hb⟩ := subpoly_linearized V
    rw [hb, eval_linpoly_add]
  map_smul' c x := by
    rcases zmod_two_cases c with rfl | rfl
    · simp
    · simp

@[simp] lemma submap_apply (V : Submodule (ZMod 2) K) (x : K) : submap V x = (subpoly V).eval x := rfl

@[simp] lemma submap_ker (V : Submodule (ZMod 2) K) : LinearMap.ker (submap V) = V := by
  ext x
  simp

-- The coefficient of X in the product over the nonzero points gives the sum of inverses.
lemma prod_coeff_one (s : Finset K) (hs : 0 ∉ s) :
    (∏ x ∈ s, (X - C x)).coeff 1 =
      (∏ x ∈ s, (X - C x)).coeff 0 * ∑ x ∈ s, x⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have ha₀ : a ≠ 0 := by
      intro e
      subst a
      simp at hs
    have hs₀ : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_coeff_one, mul_coeff_zero, ih hs₀]
    have hneg : (X - C a : K[X]).coeff 0 = a := by simp [neg_binary]
    rw [hneg]
    have hone : (X - C a : K[X]).coeff 1 = 1 := by simp
    rw [hone, one_mul]
    field_simp
    ring

lemma subpoly_factor (V : Submodule (ZMod 2) K) :
    subpoly V = X * ∏ x ∈ (carrier V).erase 0, (X - C x) := by
  have hz : 0 ∈ carrier V := mem_carrier.2 V.zero_mem
  rw [subpoly, ← Finset.mul_prod_erase _ _ hz]
  simp

lemma subpoly_coeff_one_ne (V : Submodule (ZMod 2) K) : (subpoly V).coeff 1 ≠ 0 := by
  rw [subpoly_factor, show (1 : ℕ) = 0 + 1 by rfl, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun x hx => by
    simpa using Finset.ne_of_mem_erase hx

lemma coeff_two_subpoly (V : Submodule (ZMod 2) K) :
    (subpoly V).coeff 2 = (subpoly V).coeff 1 * ∑ᶠ x ∈ (V : Set K), x⁻¹ := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (V : Set K))]
  have he : (Set.toFinite (V : Set K)).toFinset = carrier V := by ext x; simp
  rw [he, subpoly_factor, show (2 : ℕ) = 1 + 1 by rfl, coeff_X_mul,
    show (1 : ℕ) = 0 + 1 by rfl, coeff_X_mul, prod_coeff_one _ (Finset.notMem_erase _ _)]
  congr 1
  rw [Finset.sum_erase_eq_sub (f := fun x : K => x⁻¹) (mem_carrier.2 V.zero_mem)]
  simp

lemma inverse_zero_iff (V : Submodule (ZMod 2) K) :
    (∑ᶠ x ∈ (V : Set K), x⁻¹) = 0 ↔ (subpoly V).coeff 2 = 0 := by
  rw [coeff_two_subpoly, mul_eq_zero]
  exact (or_iff_right (subpoly_coeff_one_ne V)).symm

lemma subpoly_coeff_zero (V : Submodule (ZMod 2) K) : (subpoly V).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact subpoly_eval_zero_iff.2 V.zero_mem

lemma comp_linpoly (b : ℕ → K) (d : ℕ) (p : K[X]) :
    (linpoly b d).comp p = ∑ i ∈ Finset.range d, C (b i) * p ^ (2 ^ i) := by
  rw [linpoly, Polynomial.sum_comp]
  simp [mul_comp, pow_comp]

lemma coeff_small_pow {p : K[X]} (hp : p.coeff 0 = 0) {m r : ℕ} (h : r < m) :
    (p ^ m).coeff r = 0 := by
  have hd := pow_dvd_pow_of_dvd (X_dvd_iff.2 hp) m
  obtain ⟨q, hq⟩ := hd
  simp [hq, coeff_X_pow_mul', not_le_of_gt h]

lemma coeff_two_square {p : K[X]} (hp : p.coeff 0 = 0) :
    (p ^ 2).coeff 2 = p.coeff 1 ^ 2 := by
  rw [pow_two, pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change p.coeff 0 * p.coeff 2 + p.coeff 1 * p.coeff 1 + p.coeff 2 * p.coeff 0 = _
  simp [hp]

lemma comp_coeff_two {V W : Submodule (ZMod 2) K}
    (hW : 1 ≤ Module.finrank (ZMod 2) W) :
    ((subpoly W).comp (subpoly V)).coeff 2 =
      (subpoly W).coeff 1 * (subpoly V).coeff 2 +
        (subpoly W).coeff 2 * (subpoly V).coeff 1 ^ 2 := by
  obtain ⟨b, hb⟩ := subpoly_linearized W
  have h₀ : (subpoly W).coeff 1 = b 0 := by
    rw [hb]
    exact coeff_linpoly b (i := 0) (by omega)
  have h₁ : (subpoly W).coeff 2 = b 1 := by
    rw [hb]
    exact coeff_linpoly b (i := 1) (by omega)
  rw [h₀, h₁, hb, comp_linpoly, finsetSum_coeff]
  simp only [coeff_C_mul]
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank (ZMod 2) W ≠ 0 by omega)
  rw [hd, Finset.sum_range_succ', Finset.sum_range_succ']
  have he : ∀ i : ℕ, ((subpoly V) ^ (2 ^ (i + 1 + 1))).coeff 2 = 0 := by
    intro i
    apply coeff_small_pow (subpoly_coeff_zero V)
    have hpos : 0 < (2 : ℕ) ^ i := by positivity
    simp only [pow_succ]
    omega
  simp [he, ← Nat.succ_eq_add_one, coeff_two_square (subpoly_coeff_zero V), add_comm]

lemma subpoly_range_comp (V : Submodule (ZMod 2) K) :
    (subpoly (LinearMap.range (submap V))).comp (subpoly V) = X ^ Fintype.card K - X := by
  let W := LinearMap.range (submap V)
  have hr := (submap V).finrank_range_add_finrank_ker
  rw [submap_ker] at hr
  change Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) V = _ at hr
  have hc : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card, ZMod.card]
  have hm : (X ^ Fintype.card K - X : K[X]).Monic := by
    apply (monic_X_pow _).sub_of_left
    rw [degree_X, degree_X_pow]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)
  have hd : (subpoly V).natDegree ≠ 0 := by simp
  have htop : (X ^ Fintype.card K - X : K[X]) = subpoly (⊤ : Submodule (ZMod 2) K) := by
    apply subpoly_unique hm
    · rw [FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card, finrank_top, hc]
    · intro x hx
      simp [FiniteField.pow_card x]
  rw [htop]
  apply subpoly_unique ((subpoly_monic W).comp (subpoly_monic V) hd)
  · rw [natDegree_comp, subpoly_degree, subpoly_degree, ← pow_add, hr, finrank_top]
  · intro x _
    rw [eval_comp, subpoly_eval_zero_iff, ← submap_apply]
    exact LinearMap.mem_range_self _ _

lemma inverse_zero_complement {V : Submodule (ZMod 2) K}
    (hV : Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) K)
    (hK : 2 < Module.finrank (ZMod 2) K)
    (hz : (∑ᶠ x ∈ (V : Set K), x⁻¹) = 0) :
    ∃ W : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) V ∧
        (∑ᶠ x ∈ (W : Set K), x⁻¹) = 0 := by
  let W := LinearMap.range (submap V)
  have hr := (submap V).finrank_range_add_finrank_ker
  rw [submap_ker] at hr
  change Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) V = _ at hr
  refine ⟨W, by omega, (inverse_zero_iff W).2 ?_⟩
  have hc : 2 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card, ZMod.card]
    exact (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)) (show 1 < Module.finrank (ZMod 2) K by omega)
  have he := congrArg (fun p : K[X] => p.coeff 2) (subpoly_range_comp V)
  change ((subpoly W).comp (subpoly V)).coeff 2 = _ at he
  rw [comp_coeff_two (by omega), (inverse_zero_iff V).1 hz] at he
  have hx : (X : K[X]).coeff 2 = 0 := by simp [coeff_X]
  simp [coeff_X_pow, hc.ne, hx] at he
  exact he.resolve_right (subpoly_coeff_one_ne V)

end

end InverseSum

namespace InverseSum

noncomputable section
open Classical Finset
variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
local instance : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2

private lemma zmod_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma char_two_add (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]

private lemma char_two_sub (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (char_two_add y)]

def tr : K →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) K

lemma tr_surj : Function.Surjective (tr (K := K)) := by
  have hn := (traceForm_nondegenerate (ZMod 2) K).1 (1 : K)
  have h : ∃ x : K, tr x ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hn (by simpa [Algebra.traceForm_apply, tr] using h))
  obtain ⟨x, hx⟩ := h
  have hx' : tr x = 1 := (zmod_cases (tr x)).resolve_left hx
  intro y
  rcases zmod_cases y with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨x, hx'⟩

lemma tr_frob (x : K) (i : ℕ) : tr (x ^ (2 ^ i)) = tr x := by
  apply (algebraMap (ZMod 2) K).injective
  unfold tr
  have h : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  conv_lhs => rw [FiniteField.algebraMap_trace_eq_sum_pow, h]
  conv_rhs => rw [← ZMod.pow_card_pow (n := i) (Algebra.trace (ZMod 2) K x), map_pow,
    FiniteField.algebraMap_trace_eq_sum_pow, h]
  rw [sum_pow_char_pow]
  exact sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]

def binaryChar : AddChar (ZMod 2) ℝ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := if_pos rfl
  map_add_eq_mul' a b := by
    rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl
    all_goals simp [show (1 : ZMod 2) + 1 = 0 by decide]

def chi : AddChar K ℝ := binaryChar.compAddMonoidHom tr.toAddMonoidHom

lemma chi_eq (a : K) : chi a = if tr a = 0 then 1 else -1 := rfl

lemma chi_frob (a : K) (i : ℕ) : chi (a ^ (2 ^ i)) = chi a := by
  simp only [chi_eq, tr_frob]

@[simp] lemma chi_abs (a : K) : |chi a| = 1 := by rw [chi_eq]; split <;> norm_num

@[simp] lemma chi_sq (a : K) : chi a ^ 2 = 1 := by rw [← sq_abs, chi_abs, one_pow]


def tau (U : Submodule (ZMod 2) K) : K :=
  (subpoly U).coeff (2 ^ (Module.finrank (ZMod 2) U - 1))

lemma subpoly_top_coef (U : Submodule (ZMod 2) K) :
    (subpoly U).coeff (2 ^ Module.finrank (ZMod 2) U) = 1 := by
  rw [← subpoly_degree, coeff_natDegree, subpoly_monic U]

-- The Frobenius-twisted reversal is the adjoint after making a Frobenius change of variables.
-- Cheng, arXiv:2610.06445, Lemma 2.2.
lemma inverse_zero_of_tau {U : Submodule (ZMod 2) K}
    (hd : 1 ≤ Module.finrank (ZMod 2) U) (ht : tau U = 0) :
    ∃ V : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) U ∧
        (∑ᶠ x ∈ (V : Set K), x⁻¹) = 0 := by
  let d := Module.finrank (ZMod 2) U
  let B := Algebra.traceForm (ZMod 2) K
  let V := B.orthogonal (LinearMap.range (submap U))
  have hV : Module.finrank (ZMod 2) V = d := by
    have hr := (submap U).finrank_range_add_finrank_ker
    rw [submap_ker] at hr
    dsimp [V, B]
    rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate _ _)]
    omega
  obtain ⟨b, hb⟩ := subpoly_linearized U
  have hb' : subpoly U = linpoly b (d+1) := hb
  have hb₀ : b 0 ≠ 0 := by
    have hc : (subpoly U).coeff 1 = b 0 := by
      rw [hb']
      exact coeff_linpoly b (i := 0) (by omega)
    rw [← hc]
    exact subpoly_coeff_one_ne U
  let r : ℕ → K := fun i => (b (d-i)) ^ (2^i)
  let p := linpoly r (d+1)
  have hr : r d ≠ 0 := by simp [r, hb₀]
  have hpcoeff : p.coeff (2^d) = r d := coeff_linpoly r (Nat.lt_succ_self d)
  have hpd : p.natDegree = 2^d := by
    apply le_antisymm
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      apply (natDegree_C_mul_X_pow_le _ _).trans
      exact Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    · exact le_natDegree_of_ne_zero (hpcoeff ▸ hr)
  let q := C (r d)⁻¹ * p
  have hqd : q.natDegree = 2^d := by
    rw [show q = C (r d)⁻¹ * p from rfl, natDegree_C_mul (inv_ne_zero hr), hpd]
  have hqm : q.Monic := by
    change q.leadingCoeff = 1
    rw [← coeff_natDegree, hqd]
    simp [q, hpcoeff, hr]
  have htrace (x y : K) : tr (p.eval y * x ^ (2^d)) = tr ((submap U x) * y) := by
    rw [submap_apply, hb']
    simp only [p, linpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_mul, map_sum]
    rw [← Finset.sum_range_reflect (fun j => tr (r j * y ^ (2 ^ j) * x ^ (2 ^ d)))]
    apply Finset.sum_congr rfl
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi' : d-(d-i) = i := by omega
    have hi'' : i + (d-i) = d := by omega
    change tr (r (d-i) * y ^ (2^(d-i)) * x ^ (2^d)) = _
    rw [show r (d-i) = b i ^ (2^(d-i)) by simp [r, hi']]
    have he : (x ^ (2^i)) ^ (2^(d-i)) = x ^ (2^d) := by
      rw [← pow_mul, ← pow_add, hi'']
    calc
      _ = tr ((b i * x ^ (2^i) * y) ^ (2^(d-i))) := by
        congr 1
        simp only [mul_pow, he]
        ring
      _ = _ := tr_frob _ _
  have hqeq : q = subpoly V := by
    refine subpoly_unique hqm (by rw [hqd, hV]) ?_
    intro y hy
    have hz (t : K) : tr (p.eval y * t) = 0 := by
      obtain ⟨x, hx⟩ := (iterateFrobeniusEquiv K 2 d).surjective t
      change x ^ (2^d) = t at hx
      rw [← hx, htrace]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hy) _ (LinearMap.mem_range_self _ _)
    have hpz : p.eval y = 0 :=
      (traceForm_nondegenerate (ZMod 2) K).1 (p.eval y) hz
    simp [q, hpz]
  refine ⟨V, hV, (inverse_zero_iff V).2 ?_⟩
  rw [← hqeq, coeff_C_mul]
  have h₁ : p.coeff 2 = r 1 := coeff_linpoly r (i := 1) (by omega)
  have ht' : b (d-1) = 0 := by
    rw [tau, hb'] at ht
    rwa [coeff_linpoly b (by omega : d-1 < d+1)] at ht
  simp [h₁, r, ht']

def oneLine : Submodule (ZMod 2) K := Submodule.span _ {1}

lemma carrier_oneLine : carrier (oneLine (K := K)) = {0, 1} := by
  ext x
  rw [mem_carrier, oneLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod_two_cases a with rfl | rfl <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

lemma oneLine_finrank : Module.finrank (ZMod 2) (oneLine (K := K)) = 1 :=
  finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)

lemma subpoly_oneLine : subpoly (oneLine (K := K)) = X^2 + X := by
  simp [subpoly, carrier_oneLine, sub_eq_add_neg, ← map_neg, neg_binary]
  ring

lemma tau_oneLine : tau (oneLine (K := K)) = 1 := by
  rw [tau, oneLine_finrank, subpoly_oneLine]
  simp [coeff_X_pow]

def phi : K →ₗ[ZMod 2] K := submap oneLine

lemma phi_apply (x : K) : phi x = x^2 + x := by simp [phi, subpoly_oneLine]

lemma phi_ker : LinearMap.ker (phi (K := K)) = oneLine := submap_ker _

lemma phi_range : LinearMap.range (phi (K := K)) = LinearMap.ker (tr (K := K)) := by
  have hr := (phi (K := K)).finrank_range_add_finrank_ker
  have ht := (tr (K := K)).finrank_range_add_finrank_ker
  rw [phi_ker, oneLine_finrank] at hr
  rw [LinearMap.range_eq_top.2 tr_surj, finrank_top, Module.finrank_self] at ht
  apply Submodule.eq_of_le_of_finrank_le _ (by omega : _)
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, phi_apply, map_add, show tr (x^2) = tr x from tr_frob x 1]
  rcases zmod_two_cases (tr x) with h | h <;> rw [h] <;> decide

lemma phi_map_dim (H : Submodule (ZMod 2) K) (hH : oneLine ≤ H) :
    Module.finrank (ZMod 2) (H.map phi) + 1 = Module.finrank (ZMod 2) H := by
  have h := (phi.comp H.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, phi_ker,
    (Submodule.comapSubtypeEquivOfLe hH).finrank_eq, oneLine_finrank] at h
  exact h

lemma comp_binary_linpoly (b : ℕ → K) (d : ℕ) :
    (linpoly b d).comp (X^2 + X) =
      linpoly (fun i => (if i = 0 then 0 else b (i - 1)) +
        (if i < d then b i else 0)) (d + 1) := by
  rw [comp_linpoly]
  simp_rw [add_pow_char_pow, ← pow_mul, ← pow_succ' (2 : ℕ), mul_add, Finset.sum_add_distrib]
  unfold linpoly
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp
  · rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, map_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]

lemma tau_phi_map (H : Submodule (ZMod 2) K) (hH : oneLine ≤ H)
    (hd : 1 ≤ Module.finrank (ZMod 2) (H.map phi)) :
    tau H = tau (H.map phi) + 1 := by
  let V := H.map phi
  let d := Module.finrank (ZMod 2) V
  have hdim := phi_map_dim H hH
  change d + 1 = Module.finrank (ZMod 2) H at hdim
  have hcomp : (subpoly V).comp (subpoly oneLine) = subpoly H := by
    apply subpoly_unique ((subpoly_monic V).comp (subpoly_monic oneLine) (by simp))
    · rw [natDegree_comp, subpoly_degree, subpoly_degree, ← pow_add, oneLine_finrank, hdim]
    · intro x hx
      rw [eval_comp, subpoly_eval_zero_iff]
      exact Submodule.mem_map_of_mem hx
  obtain ⟨b, hb⟩ := subpoly_linearized V
  have h₁ : b d = 1 := by
    have hc := subpoly_top_coef V
    rwa [hb, coeff_linpoly b (Nat.lt_succ_self d)] at hc
  have h₂ : tau V = b (d-1) := by
    unfold tau
    rw [hb, coeff_linpoly b (by change d-1 < d+1; omega)]
  change tau H = tau V + 1
  rw [h₂, tau, ← hdim, Nat.add_sub_cancel, ← hcomp, subpoly_oneLine, hb, comp_binary_linpoly,
    coeff_linpoly _ (by omega : d < d+1+1)]
  simp [h₁, show d ≠ 0 by exact Nat.ne_of_gt hd, show d < Module.finrank (ZMod 2) V + 1 by exact Nat.lt_succ_self d]

def scaleLinear (a : K) (ha : a ≠ 0) : K ≃ₗ[ZMod 2] K :=
  LinearEquiv.ofBijective ((Algebra.lmul (ZMod 2) K) a) (Equiv.mulLeft₀ a ha).bijective

lemma scaleLinear_apply (a : K) (ha : a ≠ 0) (x : K) : scaleLinear a ha x = a*x := rfl

lemma tau_scale (a : K) (ha : a ≠ 0) (V : Submodule (ZMod 2) K)
    (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    tau (V.map (scaleLinear a ha).toLinearMap) = a ^ (2 ^ (Module.finrank (ZMod 2) V - 1)) * tau V := by
  let e := scaleLinear a ha
  let d := Module.finrank (ZMod 2) V
  let W := V.map e.toLinearMap
  have hW : Module.finrank (ZMod 2) W = d := e.finrank_map_eq _
  let p := C (a ^ (2^d)) * (subpoly V).comp (C a⁻¹ * X)
  have hpd : p.natDegree = 2^d := by
    dsimp [p]
    rw [natDegree_C_mul (pow_ne_zero _ ha), natDegree_comp, subpoly_degree,
      natDegree_C_mul_X _ (inv_ne_zero ha), mul_one]
  have hpm : p.Monic := by
    change p.leadingCoeff = 1
    rw [← coeff_natDegree, hpd]
    simp only [p, coeff_C_mul, comp_C_mul_X_coeff]
    have hc : (subpoly V).coeff (2^d) = 1 := subpoly_top_coef V
    rw [hc, one_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha)]
  have hp : p = subpoly W := by
    refine subpoly_unique hpm (by rw [hpd, hW]) ?_
    rintro x ⟨y, hy, rfl⟩
    change p.eval (a*y) = 0
    simp only [p, eval_mul, eval_C, eval_comp, eval_X, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    rw [subpoly_eval_zero_iff.2 hy, mul_zero]
  change tau W = _ * tau V
  unfold tau
  rw [← hp, hW]
  simp only [p, coeff_C_mul, comp_C_mul_X_coeff, inv_pow]
  have he : (2:ℕ)^d = 2^(d-1) + 2^(d-1) := by
    calc
      _ = 2^(d-1+1) := congrArg (fun i : ℕ => (2:ℕ)^i) (Nat.sub_add_cancel (show 1 ≤ d from hd)).symm
      _ = _ := by rw [pow_succ, mul_two]
  rw [he, pow_add]
  field_simp
  ring

end
end InverseSum

namespace InverseSum
noncomputable section
open Classical Finset
variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]

def size (K : Type*) [Fintype K] : ℝ := Fintype.card K

def nonzero (K : Type*) [Zero K] [Fintype K] : Finset K := univ.erase 0

@[simp] lemma mem_nonzero {x : K} : x ∈ nonzero K ↔ x ≠ 0 := by simp [nonzero]

lemma sum_except {A R : Type*} [Fintype A] [AddCommGroup R] (a : A) (f : A → R) :
    ∑ x ∈ univ.erase a, f x = (∑ x, f x) - f a :=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ a))

lemma nonzero_card : ((nonzero K).card : ℝ) = size K - 1 := by
  simpa [size, nonzero] using sum_except (0 : K) (fun _ => (1 : ℝ))

lemma sum_nonzero_equiv {R : Type*} [AddCommMonoid R] (e : K ≃ K) (he : e 0 = 0) (f : K → R) :
    ∑ v ∈ nonzero K, f (e v) = ∑ v ∈ nonzero K, f v := by
  apply sum_bij' (fun v _ => e v) (fun v _ => e.symm v)
  · intro v hv
    simp only [mem_nonzero] at hv ⊢
    exact fun h => hv (e.injective (h.trans he.symm))
  · intro v hv
    simp only [mem_nonzero] at hv ⊢
    exact fun h => hv (by rw [← e.apply_symm_apply v, h, he])
  · simp
  · simp
  · simp

lemma sum_character {A : Type*} [AddGroup A] [Fintype A] (g : A →+ K) :
    ∑ x : A, chi (g x) = if ∀ x, tr (g x) = 0 then (Fintype.card A : ℝ) else 0 := by
  split_ifs with h
  · simp [chi_eq, h]
  · push Not at h
    obtain ⟨x,hx⟩ := h
    change ∑ x, (chi.compAddMonoidHom g) x = 0
    apply AddChar.sum_eq_zero_iff_ne_zero.2
    intro he
    have hval := DFunLike.congr_fun he x
    change chi (g x) = 1 at hval
    norm_num [chi_eq, hx] at hval

lemma chi_sum_mul (a : K) : ∑ x : K, chi (x*a) = if a = 0 then size K else 0 := by
  by_cases ha : a = 0
  · simp [ha, size]
  rw [if_neg ha]
  calc
    _ = ∑ x : K, chi x := Equiv.sum_comp (Equiv.mulRight₀ a ha) chi
    _ = 0 := by
      have h : ¬ ∀ x : K, tr x = 0 := by
        obtain ⟨x, hx⟩ := tr_surj (K := K) 1
        exact fun h => one_ne_zero (hx.symm.trans (h x))
      simpa [h] using sum_character (AddMonoidHom.id K)

lemma chi_sum_nonzero_mul {a : K} (ha : a ≠ 0) :
    ∑ x ∈ nonzero K, chi (x*a) = -1 := by
  rw [nonzero, sum_except, chi_sum_mul, if_neg ha]
  simp

lemma sum_carrier_chi (U : Submodule (ZMod 2) K) :
    ∑ v ∈ carrier U, chi v =
      if U ≤ LinearMap.ker (tr (K := K)) then (2:ℝ)^Module.finrank (ZMod 2) U else 0 := by
  rw [Finset.sum_subtype (p := (· ∈ U)) (carrier U) (fun _ => mem_carrier) chi]
  have hcard : (Fintype.card U : ℝ) = (2:ℝ)^Module.finrank (ZMod 2) U := by
    have h := Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_carrier) : ↑(carrier U) ≃ U)
    rw [Fintype.card_coe, carrier_card] at h
    exact_mod_cast h.symm
  change ∑ v : U, chi (U.subtype.toAddMonoidHom v) = _
  rw [sum_character, hcard]
  have hh : (∀ x : U, tr (U.subtype.toAddMonoidHom x) = 0) ↔ U ≤ LinearMap.ker tr :=
    ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.property⟩
  simp only [hh]

def family (d : ℕ) (x : K) : Finset (Submodule (ZMod 2) K) :=
  univ.filter (fun U => Module.finrank (ZMod 2) U = d ∧ tau U = x)

@[simp] lemma mem_family {d : ℕ} {x : K} {U : Submodule (ZMod 2) K} :
    U ∈ family d x ↔ Module.finrank (ZMod 2) U = d ∧ tau U = x := by
  simp [family]

def inc (d : ℕ) (x v : K) : ℝ := ∑ U ∈ family d x, if v ∈ U then 1 else 0

def count (d : ℕ) (x : K) : ℝ := inc d x 1

def mass (d : ℕ) (x : K) : ℝ := (family d x).card

def traceCount (d : ℕ) (x : K) : ℝ :=
  ∑ U ∈ family d x, if U ≤ LinearMap.ker (tr (K := K)) then 1 else 0

lemma inc_zero (d : ℕ) (x : K) : inc d x 0 = mass d x := by simp [inc, mass]

lemma fiber_count (d : ℕ) (hd : 1 ≤ d) (b : K) :
    count (d+1) b = traceCount d (b+1) := by
  unfold count inc traceCount
  simp only [← sum_filter]
  have hmem (U : Submodule (ZMod 2) K) : oneLine ≤ U ↔ 1 ∈ U := by
    simp [oneLine, Submodule.span_le, Set.singleton_subset_iff]
  have hle (U : Submodule (ZMod 2) K) : oneLine ≤ U.comap phi := by
    rw [← phi_ker]
    intro x hx
    change phi x ∈ U
    rw [LinearMap.mem_ker.1 hx]
    exact U.zero_mem
  have hr (U : Submodule (ZMod 2) K)
      (hU : U ≤ LinearMap.ker (tr (K := K))) : (U.comap phi).map phi = U := by
    rw [Submodule.map_comap_eq, phi_range, inf_eq_right.2 hU]
  refine sum_bij' (fun U _ => U.map phi) (fun U _ => U.comap phi) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_filter, mem_family, ← hmem] at hU ⊢
    obtain ⟨⟨hdu,hb⟩,hU⟩ := hU
    have h := phi_map_dim U hU
    have hm : Module.finrank (ZMod 2) (U.map phi) = d := by omega
    have ht := tau_phi_map U hU (by simpa only [hm] using hd)
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · rw [hb] at ht
      rw [ht, add_assoc, add_self_binary, add_zero]
    · rw [← phi_range]
      rintro y ⟨v, hv, rfl⟩
      exact LinearMap.mem_range_self _ _
  · intro U hU
    simp only [mem_filter, mem_family, ← hmem] at hU ⊢
    obtain ⟨⟨hdu,hb⟩,hU⟩ := hU
    have h := phi_map_dim (U.comap phi) (hle U)
    rw [hr U hU, hdu] at h
    have ht := tau_phi_map (U.comap phi) (hle U) (by rwa [hr U hU, hdu])
    exact ⟨⟨h.symm, by rw [ht, hr U hU, hb, add_assoc, add_self_binary, add_zero]⟩, hle U⟩
  · intro U hU
    apply Submodule.comap_map_eq_self
    rw [phi_ker]
    exact (hmem U).2 (mem_filter.1 hU).2
  · intro U hU
    exact hr U (mem_filter.1 hU).2
  · simp

lemma inc_scaled (d : ℕ) (hd : 1 ≤ d) (x : K) {v : K} (hv : v ≠ 0) :
    inc d x v = count d (x / v ^ (2^(d-1))) := by
  let e := scaleLinear v hv
  let E := (Submodule.orderIsoMapComap e).toEquiv
  have em (U : Submodule (ZMod 2) K) : E U = U.map e.toLinearMap := rfl
  have hτ (U : Submodule (ZMod 2) K) (h : Module.finrank (ZMod 2) U = d) :
      tau (E U) = v ^ (2^(d-1)) * tau U := by
    rw [em, tau_scale _ _ _ (h.symm ▸ hd), h]
  have hvp : v ^ (2^(d-1)) ≠ 0 := pow_ne_zero _ hv
  have hv1 : e (1:K) = v := by simp [e, scaleLinear_apply]
  unfold count inc
  simp only [← sum_filter]
  symm
  apply sum_bij' (fun U _ => E U) (fun U _ => E.symm U)
  · intro U hU
    simp only [mem_filter, mem_family] at hU ⊢
    exact ⟨⟨(e.finrank_map_eq U).trans hU.1.1, by
      rw [hτ U hU.1.1, hU.1.2, mul_comm, div_mul_cancel₀ _ hvp]⟩,
      hv1 ▸ Submodule.mem_map_of_mem hU.2⟩
  · intro U hU
    simp only [mem_filter, mem_family] at hU ⊢
    have hE : E (E.symm U) = U := E.apply_symm_apply U
    have hr : Module.finrank (ZMod 2) (E.symm U) = d := by
      rw [← e.finrank_map_eq, ← em, hE, hU.1.1]
    have h := hτ _ hr
    rw [hE, hU.1.2] at h
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · exact (eq_div_iff hvp).2 (by simpa only [mul_comm] using h.symm)
    · have hv' : e 1 ∈ (E.symm U).map e.toLinearMap := by rw [hv1, ← em, hE]; exact hU.2
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.1 hv'
      simpa only [e.injective he] using hy
  · simp
  · simp
  · simp

lemma weighted_inc (d : ℕ) (x : K) (w : K → ℝ) :
    ∑ v ∈ nonzero K, w v * inc d x v =
      ∑ U ∈ family d x, ((∑ v ∈ carrier U, w v) - w 0) := by
  simp only [inc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [← sum_erase_add (carrier U) w (mem_carrier.2 U.zero_mem), add_sub_cancel_right]
  congr 1
  ext v
  simp [nonzero, and_comm]

lemma weighted_scaled (d : ℕ) (hd : 1 ≤ d) (x : K) (w : K → ℝ)
    (hw : ∀ v, w (v ^ (2^(d-1))) = w v) :
    ∑ v ∈ nonzero K, w v * inc d x v = ∑ v ∈ nonzero K, w v * count d (x / v) := by
  let : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let e := iterateFrobeniusEquiv K 2 (d-1)
  have he (v : K) : e v = v ^ (2^(d-1)) := by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [← sum_nonzero_equiv e.toEquiv (e.map_zero) (fun v => w v * count d (x / v))]
  exact sum_congr rfl fun v hv => by
    rw [inc_scaled d hd x (mem_nonzero.1 hv)]
    change _ = w (e v) * count d (x / e v)
    rw [he, hw]

lemma inc_total (d : ℕ) (x : K) :
    ∑ v ∈ nonzero K, inc d x v = ((2:ℝ)^d - 1) * mass d x := by
  rw [show (∑ v ∈ nonzero K, inc d x v) = ∑ v ∈ nonzero K, 1 * inc d x v by simp, weighted_inc]
  calc
    _ = ∑ U ∈ family d x, ((2:ℝ)^d-1) := by
      apply sum_congr rfl
      intro U hU
      rw [sum_const, nsmul_eq_mul, mul_one, carrier_card, Nat.cast_pow, Nat.cast_ofNat, (mem_family.1 hU).1]
    _ = _ := by (simp [mass, nsmul_eq_mul, mul_comm]; ring)

lemma inc_chi_total (d : ℕ) (x : K) :
    ∑ v ∈ nonzero K, chi v * inc d x v = (2:ℝ)^d * traceCount d x - mass d x := by
  have hm : mass d x = ∑ _ ∈ family d x, (1:ℝ) := by simp [mass]
  rw [weighted_inc, traceCount, hm, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun U hU => by
    rw [sum_carrier_chi, (mem_family.1 hU).1, chi.map_zero_eq_one]
    simp [mul_ite]

def fourier (f : K → ℝ) (x : K) : ℝ := ∑ v ∈ nonzero K, chi (x / v) * f v

lemma div_reindex (x : K) (hx : x ≠ 0) (w f : K → ℝ) :
    ∑ v ∈ nonzero K, w v * f (x/v) = ∑ v ∈ nonzero K, w (x/v) * f v := by
  rw [← sum_nonzero_equiv (Equiv.divLeft₀ x hx) (by simp) (fun v => w (x/v) * f v)]
  apply sum_congr rfl
  intro v hv
  change _ = w (x/(x/v)) * f (x/v)
  rw [show x/(x/v) = v by field_simp [hx, mem_nonzero.1 hv]]

lemma fourier_sum (f : K → ℝ) :
    ∑ x ∈ nonzero K, fourier f x = -(∑ v ∈ nonzero K, f v) := by
  simp only [fourier]
  rw [sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun v hv => by
    rw [← sum_mul, show (∑ x ∈ nonzero K, chi (x / v)) = -1 by
      simpa only [div_eq_mul_inv] using chi_sum_nonzero_mul (inv_ne_zero (mem_nonzero.1 hv)), neg_one_mul]

def transfer (s : ℝ) (f : K → ℝ) (b : K) : ℝ :=
  if b = 1 then f 0 else ((∑ v ∈ nonzero K, f v) + (s-1)*fourier f (b+1))/(size K-s)

lemma transfer_one (s : ℝ) (f : K → ℝ) : transfer s f 1 = f 0 := by simp [transfer]

lemma transfer_shift (s : ℝ) (f : K → ℝ) {x : K} (hx : x ≠ 0) :
    transfer s f (x+1) = ((∑ v ∈ nonzero K, f v) + (s-1)*fourier f x)/(size K-s) := by
  have h : x + 1 ≠ 1 := by simpa
  simp [transfer, h, add_assoc, add_self_binary]

lemma sum_shift {R : Type*} [AddCommMonoid R] (f : K → R) : ∑ x, f (x+1) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight (1:K)) f

lemma sum_transfer (s : ℝ) (hs : s < size K) (f : K → ℝ) :
    ∑ b, transfer s f b = ∑ b, f b := by
  rw [← sum_shift (transfer s f), ← sum_erase_add univ _ (mem_univ (0:K))]
  simp only [zero_add, transfer_one]
  rw [show univ.erase 0 = nonzero K from rfl]
  have h : ∑ x ∈ nonzero K, transfer s f (x+1) =
      ∑ x ∈ nonzero K, ((∑ v ∈ nonzero K, f v) + (s-1)*fourier f x)/(size K-s) :=
    sum_congr rfl fun x hx => transfer_shift s f (mem_nonzero.1 hx)
  rw [h, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, nonzero_card, ← mul_sum, fourier_sum]
  have h := sum_except (0:K) f
  change ∑ x ∈ nonzero K, f x = _ at h
  rw [h]
  field_simp [ne_of_gt (sub_pos.2 hs)]
  ring

lemma count_succ (d : ℕ) (hd : 1 ≤ d) (hs : (2:ℝ)^d < size K) (b : K) :
    (2:ℝ)^d * ((2:ℝ)^d-1) * count (d+1) b =
      (size K-(2:ℝ)^d) * transfer ((2:ℝ)^d) (count d) b := by
  let x := b+1
  have hwt := inc_total d x
  have hwc := inc_chi_total d x
  rw [← fiber_count d hd b] at hwc
  have wt := weighted_scaled d hd x (fun _ => 1) (fun _ => rfl)
  simp only [one_mul] at wt
  rw [wt] at hwt
  rw [weighted_scaled d hd x chi (fun v => chi_frob v _)] at hwc
  by_cases hb : b = 1
  · subst b
    simp only [x, add_self_binary, zero_div, sum_const, nsmul_eq_mul, nonzero_card] at hwt
    simp_rw [x, add_self_binary, zero_div, ← sum_mul,
      show (∑ v ∈ nonzero K, chi v) = -1 by
        simpa only [mul_one] using chi_sum_nonzero_mul (one_ne_zero : (1:K) ≠ 0),
      neg_one_mul] at hwc
    rw [transfer_one]
    nlinarith only [hwt, congrArg (((2:ℝ)^d - 1) * ·) hwc]
  · have hx : x ≠ 0 := by
      intro h
      have hh := congrArg (· + 1) h
      exact hb (by simpa only [x, add_assoc, add_self_binary, add_zero, zero_add] using hh)
    have hsum := div_reindex x hx (fun _ => 1) (count d)
    simp only [one_mul] at hsum
    rw [hsum] at hwt
    rw [div_reindex x hx] at hwc
    change fourier (count d) x = _ at hwc
    rw [transfer, if_neg hb, mul_div_cancel₀ _ (ne_of_gt (sub_pos.2 hs))]
    nlinarith only [hwt, congrArg (((2:ℝ)^d - 1) * ·) hwc]

def weight (K : Type*) [Fintype K] : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | d+2 => weight K (d+1) * ((2:ℝ)^(d+1) * ((2:ℝ)^(d+1)-1)/(size K-(2:ℝ)^(d+1)))

def dist (d : ℕ) (b : K) : ℝ := weight K d * count d b

lemma transfer_smul (s c : ℝ) (f : K → ℝ) (b : K) :
    transfer s (fun x => c * f x) b = c * transfer s f b := by
  unfold transfer fourier
  split_ifs
  · rfl
  · simp_rw [mul_left_comm (_ : ℝ) c, ← mul_sum]
    ring

lemma dist_succ {d : ℕ} (hd : 1 ≤ d) (hs : (2:ℝ)^d < size K) :
    dist (d+1) = transfer ((2:ℝ)^d) (dist (K := K) d) := by
  funext b
  let s := (2:ℝ)^d
  have hw : weight K (d+1) = weight K d * (s * (s-1)/(size K-s)) := by
    cases d with
    | zero => omega
    | succ j => rfl
  have hn : size K - s ≠ 0 := ne_of_gt (sub_pos.2 hs)
  change dist (d+1) b = transfer s (fun x => weight K d * count d x) b
  rw [dist, hw, transfer_smul]
  calc
    _ = weight K d * (s * (s-1) * count (d+1) b / (size K-s)) := by ring
    _ = _ := by
      rw [count_succ d hd hs]
      dsimp only [s] at hn ⊢
      rw [mul_comm (size K - (2:ℝ)^d), mul_div_cancel_right₀ _ hn]

def delta (a x : K) : ℝ := if x = a then 1 else 0

lemma dist_one (b : K) : dist 1 b = delta 1 b := by
  simp only [dist, weight, one_mul, count, inc, ← sum_filter]
  have hline (U : Submodule (ZMod 2) K) : 1 ∈ U → Module.finrank (ZMod 2) U = 1 → U = oneLine := by
    intro hu hr
    have hle : oneLine ≤ U := Submodule.span_le.2 (by simpa using hu)
    exact (Submodule.eq_of_le_of_finrank_le hle (by rw [oneLine_finrank, hr])).symm
  have hset : (family 1 b).filter (fun U => 1 ∈ U) =
      if b = 1 then {oneLine (K := K)} else ∅ := by
    ext U
    split_ifs with hb
    · subst b
      simp only [mem_filter, mem_family, mem_singleton]
      constructor
      · exact fun h => hline U h.2 h.1.1
      · rintro rfl
        exact ⟨⟨oneLine_finrank, tau_oneLine⟩, Submodule.subset_span (Set.mem_singleton 1)⟩
    · simp only [mem_filter, mem_family, notMem_empty, iff_false]
      exact fun h => hb (h.1.2.symm.trans ((hline U h.2 h.1.1).symm ▸ tau_oneLine))
  rw [hset, delta]
  split_ifs <;> simp

lemma exists_tau {d : ℕ} (h : dist d (0 : K) ≠ 0) :
    ∃ U : Submodule (ZMod 2) K, Module.finrank (ZMod 2) U = d ∧ tau U = 0 := by
  by_contra he
  have hfamily : family d (0:K) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun U hU => he ⟨U, mem_family.1 hU⟩
  exact h (by simp [dist, count, inc, hfamily])

-- Plancherel and a coordinate bound for the transfer (Cheng, arXiv:2610.06445, Section 4).
def energy (f : K → ℝ) : ℝ := ∑ x, f x ^ 2

lemma energy_nonneg (f : K → ℝ) : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_energy (f : K → ℝ) (x : K) : f x ^ 2 ≤ energy f :=
  single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)

lemma orthog (v w : K) :
    ∑ x : K, chi (x/v) * chi (x/w) = if v = w then size K else 0 := by
  simp_rw [← chi.map_add_eq_mul, div_eq_mul_inv, ← mul_add, chi_sum_mul]
  rw [add_eq_zero_iff_eq_neg, neg_binary, inv_inj]

lemma fourier_energy (f : K → ℝ) :
    ∑ x : K, fourier f x ^ 2 = size K * ∑ v ∈ nonzero K, f v ^ 2 := by
  calc
    _ = ∑ v ∈ nonzero K, ∑ w ∈ nonzero K, (f v * f w) *
        ∑ x : K, chi (x/v) * chi (x/w) := by
      simp only [fourier, pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [sum_eq_single v]
      · rw [orthog, if_pos rfl]
        ring
      · intro w hw hn
        rw [orthog, if_neg (Ne.symm hn), mul_zero]
      · exact fun h => (h hv).elim

def alpha (q s : ℝ) : ℝ := q*(s-1)^2/(q-s)^2

def beta (q s : ℝ) : ℝ := q*(q-s^2)/(q-s)^2

lemma alpha_nonneg {q : ℝ} (hq : 0 ≤ q) (s : ℝ) : 0 ≤ alpha q s := by
  unfold alpha
  positivity

lemma beta_le_one {q s : ℝ} (hq : 1 ≤ q) (h₂ : 2 ≤ s) (hs : s < q) : beta q s ≤ 1 := by
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.2 hs))).2
  have h : 0 ≤ q*s*(s-2) := by positivity
  nlinarith only [h, sq_nonneg s]

lemma sum_nonzero_of_zero {f : K → ℝ} (hf : ∑ x, f x = 0) :
    ∑ x ∈ nonzero K, f x = -f 0 := by rw [nonzero, sum_except, hf, zero_sub]

lemma energy_step {s : ℝ} (hs : s < size K) {f : K → ℝ} (hf : ∑ x, f x = 0) :
    energy (transfer s f) = alpha (size K) s * energy f + beta (size K) s * f 0 ^ 2 := by
  have hz := sum_nonzero_of_zero hf
  have hzero : fourier f 0 = -f 0 := by simp [fourier, hz]
  have hsum : ∑ x ∈ nonzero K, fourier f x = f 0 := by
    rw [fourier_sum, hz, neg_neg]
  have hsq : ∑ x ∈ nonzero K, fourier f x ^ 2 =
      size K * (energy f - f 0^2) - f 0^2 := by
    simp only [nonzero, sum_except, fourier_energy, hzero, neg_sq, energy]
  have hExpand : ∑ x ∈ nonzero K, (-f 0 + (s-1)*fourier f x)^2 =
      (size K-1)*f 0^2 - 2*f 0*(s-1)*f 0 +
        (s-1)^2*(size K * (energy f - f 0^2) - f 0^2) := by
    calc
      _ = ∑ x ∈ nonzero K, (f 0^2 - (2*f 0*(s-1))*fourier f x +
          (s-1)^2*fourier f x^2) := sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, nonzero_card, hsum, hsq]
  change (∑ x, transfer s f x ^ 2) = _
  conv_lhs =>
    rw [← sum_shift (fun x => transfer s f x ^ 2), ← sum_erase_add univ _ (mem_univ (0 : K))]
  simp only [zero_add, transfer_one]
  rw [show univ.erase (0:K) = nonzero K from rfl]
  have he : ∑ x ∈ nonzero K, (transfer s f (x+1))^2 =
      (∑ x ∈ nonzero K, (-f 0 + (s-1)*fourier f x)^2)/(size K-s)^2 := by
    rw [sum_div]
    exact sum_congr rfl fun x hx => by rw [transfer_shift _ _ (mem_nonzero.1 hx), hz, div_pow]
  rw [he, hExpand]
  unfold alpha beta
  field_simp [ne_of_gt (sub_pos.2 hs)]
  ring

lemma energy_off_one {s : ℝ} (hq : 1 ≤ size K) (h₂ : 2 ≤ s) (hs : s < size K)
    {f : K → ℝ} (hf : ∑ x, f x = 0) :
    ∑ x ∈ univ.erase (1:K), transfer s f x ^ 2 ≤ alpha (size K) s * energy f := by
  rw [sum_except, ← energy, energy_step hs hf, transfer_one]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (beta_le_one hq h₂ hs)) (sq_nonneg (f 0))]

lemma transfer_contract {s : ℝ} (hq : 1 < size K) (hs : s < size K) (hsq : s^2 ≤ size K)
    {f : K → ℝ} (hf : ∑ x, f x = 0) : energy (transfer s f) ≤ energy f := by
  have hc := sum_mul_sq_le_sq_mul_sq (nonzero K) (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, nonzero_card, sum_nonzero_of_zero hf,
    neg_sq] at hc
  rw [nonzero, sum_except, ← energy] at hc
  have h0 : f 0 ^ 2 ≤ (size K-1)/size K * energy f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < size K)]
    nlinarith only [hc]
  have hb : 0 ≤ beta (size K) s := by
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 hsq)) (sq_nonneg _)
  rw [energy_step hs hf]
  calc
    _ ≤ alpha (size K) s * energy f + beta (size K) s * ((size K-1)/size K * energy f) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h0 hb) _
    _ = _ := by
      unfold alpha beta
      field_simp [ne_of_gt (by linarith : 0 < size K), ne_of_gt (sub_pos.2 hs)]
      ring

def rowCoeff (s : ℝ) (x v : K) : ℝ := if v = 0 then -1 else (s-1)*chi (x/v)

def row (s : ℝ) (x : K) (S : Finset K) (f : K → ℝ) : ℝ :=
  (∑ v ∈ S, rowCoeff s x v * f v)/(size K-s)

lemma row_bound (s : ℝ) (h₂ : 2 ≤ s) (_hs : s < size K) (x : K) (S : Finset K) (f : K → ℝ) :
    row s x S f ^ 2 ≤ alpha (size K) s * ∑ v ∈ S, f v ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq S (rowCoeff s x) f
  have hcoeff : ∑ v ∈ S, rowCoeff s x v ^ 2 ≤ size K * (s-1)^2 := by
    calc
      _ ≤ ∑ v ∈ S, (s-1)^2 := sum_le_sum fun v _ => by
        unfold rowCoeff
        split_ifs
        · have h : 1 ≤ (s-1)^2 := one_le_pow₀ (by linarith)
          simpa only [neg_sq, one_pow] using h
        · simp [mul_pow]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (S.card_le_univ)) (sq_nonneg _)
  rw [row, div_pow, alpha, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)

lemma transfer_row {s : ℝ} {f : K → ℝ} (hf : ∑ x, f x = 0) {b : K} (hb : b ≠ 1) :
    transfer s f b = row s (b+1) univ f := by
  rw [transfer, if_neg hb, row, ← sum_erase_add univ _ (mem_univ (0:K)),
    show univ.erase (0:K) = nonzero K from rfl, sum_nonzero_of_zero hf]
  rw [show rowCoeff s (b+1) 0 = -1 by simp [rowCoeff], neg_one_mul]
  congr 1
  rw [add_comm]
  congr 1
  unfold fourier
  rw [mul_sum]
  exact sum_congr rfl fun v hv => by rw [rowCoeff, if_neg (mem_nonzero.1 hv), mul_assoc]

lemma transfer_coord {s : ℝ} (h₂ : 2 ≤ s) (hs : s < size K) {f : K → ℝ}
    (hf : ∑ x, f x = 0) {b : K} (hb : b ≠ 1) :
    (transfer s f b)^2 ≤ alpha (size K) s * energy f := by
  rw [transfer_row hf hb]
  exact row_bound s h₂ hs _ _ _

lemma abs_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : |a| ≤ b := by
  rw [← sq_abs a] at h
  exact (sq_le_sq₀ (abs_nonneg a) hb).1 h

-- Delete the exceptional coordinate exactly, then apply Cauchy–Schwarz to the other coordinates.
lemma two_steps {s t A : ℝ} (hq : 1 ≤ size K) (hs₂ : 2 ≤ s) (hs : s < size K) (ht₂ : 2 ≤ t)
    (ht : t < size K) {f : K → ℝ} (hf : ∑ x, f x = 0) (hA : 0 ≤ A)
    (hbound : alpha (size K) t * (alpha (size K) s * energy f) ≤ A^2) :
    |transfer t (transfer s f) 0| ≤ (t-1)/(size K-t)*|f 0| + A := by
  let g := transfer s f
  have hg : ∑ x, g x = 0 := (sum_transfer s hs f).trans hf
  have hsplit : row t (1:K) univ g = row t 1 (univ.erase 1) g +
      rowCoeff t (1:K) 1 * g 1 / (size K-t) := by
    unfold row
    conv_lhs => rw [← sum_erase_add univ _ (mem_univ (1:K))]
    rw [add_div]
  have hrest : |row t (1:K) (univ.erase 1) g| ≤ A :=
    abs_of_sq_le hA ((row_bound t ht₂ ht _ _ _).trans
      ((mul_le_mul_of_nonneg_left (energy_off_one hq hs₂ hs hf)
        (alpha_nonneg (by linarith) t)).trans hbound))
  have hlast : |rowCoeff t (1:K) 1 * g 1 / (size K-t)| =
      (t-1)/(size K-t)*|f 0| := by
    rw [rowCoeff, if_neg one_ne_zero, abs_div, abs_mul, abs_mul, chi_abs, mul_one,
      abs_of_nonneg (by linarith : 0 ≤ t-1), abs_of_pos (sub_pos.2 ht)]
    change _ * |transfer s f 1| / _ = _
    rw [transfer_one]
    ring
  change |transfer t g 0| ≤ _
  rw [transfer_row hg zero_ne_one, zero_add, hsplit]
  exact (abs_add_le ..).trans (by linarith)

def uniform (K : Type*) [Fintype K] : ℝ := 1 / size K

def error (d : ℕ) (x : K) : ℝ := dist d x - uniform K

lemma size_pos (K : Type*) [Field K] [Fintype K] : 0 < size K := Nat.cast_pos.2 Fintype.card_pos

lemma uniform_pos (K : Type*) [Field K] [Fintype K] : 0 < uniform K :=
  one_div_pos.2 (size_pos K)

lemma uniform_le {c : ℝ} (hc : 0 < c) (hq : c ≤ size K) : uniform K ≤ 1/c :=
  one_div_le_one_div_of_le hc hq

lemma error_one (x : K) : error 1 x = delta 1 x - uniform K := by rw [error, dist_one]

lemma transfer_const (s c : ℝ) (hs : s < size K) :
    transfer s (fun _ : K => c) = fun _ => c := by
  funext b
  by_cases hb : b = 1
  · rw [hb, transfer_one]
  have hz : b+1 ≠ 0 := by
    simpa only [ne_eq, add_eq_zero_iff_eq_neg, neg_binary] using hb
  have h := div_reindex (b+1) hz chi (fun _ => 1)
  simp only [mul_one] at h
  have hchi : ∑ v ∈ nonzero K, chi v = -1 := by
    simpa only [mul_one] using chi_sum_nonzero_mul (one_ne_zero : (1:K) ≠ 0)
  rw [transfer, if_neg hb, fourier, ← sum_mul, ← h, hchi, sum_const, nsmul_eq_mul, nonzero_card]
  field_simp [ne_of_gt (sub_pos.2 hs)]
  ring

lemma transfer_sub (s : ℝ) (f g : K → ℝ) (b : K) :
    transfer s (fun x => f x-g x) b = transfer s f b - transfer s g b := by
  unfold transfer fourier
  split_ifs
  · rfl
  · simp only [mul_sub, sum_sub_distrib]
    ring

lemma error_succ {d : ℕ} (hd : 1 ≤ d) (hs : (2:ℝ)^d < size K) :
    error (d+1) = transfer ((2:ℝ)^d) (error (K := K) d) := by
  funext b
  change dist (d+1) b - uniform K =
    transfer ((2:ℝ)^d) (fun x => dist d x - uniform K) b
  rw [dist_succ hd hs, transfer_sub, transfer_const _ _ hs]

lemma error_sum_one : ∑ x : K, error 1 x = 0 := by
  simp only [error_one, sum_sub_distrib, delta, sum_ite_eq', mem_univ, if_true,
    sum_const, nsmul_eq_mul]
  change 1 - size K * (1/size K) = 0
  rw [mul_one_div_cancel (size_pos K).ne', sub_self]

lemma error_sum {d : ℕ} (hd : 1 ≤ d) (hs : (2:ℝ)^d ≤ size K) :
    ∑ x : K, error d x = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d
      exact error_sum_one
    have hlt : (2:ℝ)^d < size K :=
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self d)).trans_le hs
    rw [error_succ (by omega : 1 ≤ d) hlt, sum_transfer _ hlt]
    exact ih (by omega) hlt.le

lemma energy_error_one : energy (error (K := K) 1) = 1-uniform K := by
  unfold energy
  rw [← sum_erase_add univ _ (mem_univ (1:K))]
  have h : ∑ x ∈ univ.erase (1:K), error 1 x ^ 2 =
      ∑ _ ∈ univ.erase (1:K), (uniform K)^2 := by
    refine sum_congr rfl fun x hx => ?_
    simp [error_one, delta, ne_of_mem_erase hx]
  rw [h, sum_except (1:K), sum_const, nsmul_eq_mul]
  simp only [error_one, delta]
  change size K*(uniform K)^2-(uniform K)^2+(1-uniform K)^2 = _
  unfold uniform
  field_simp [(size_pos K).ne']
  ring

lemma small_steps (hq : 512 ≤ size K) :
    error 2 = transfer 2 (error (K := K) 1) ∧
    error 3 = transfer 4 (error (K := K) 2) ∧
    error 4 = transfer 8 (error (K := K) 3) ∧
    error 5 = transfer 16 (error (K := K) 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using error_succ (d := 1) (by omega) (by norm_num; linarith)
  · have h := error_succ (K := K) (d := 2) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  · have h := error_succ (K := K) (d := 3) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  · have h := error_succ (K := K) (d := 4) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h

lemma small_error_sum (hq : 512 ≤ size K) {d : ℕ} (hd : 1 ≤ d) (h₄ : d ≤ 4) :
    ∑ x : K, error d x = 0 :=
  error_sum hd (((pow_right_mono₀ (by norm_num : (1:ℝ) ≤ 2)) h₄).trans (by norm_num; linarith))

lemma alpha_upper {q s r c : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hd : r*q ≤ q-s) (hc : 0 ≤ c) (hn : (s-1)^2 ≤ c*r^2) :
    alpha q s ≤ c*(1/q) := by
  have hd' := (mul_pos hr hq).trans_le hd
  have hs := (sq_le_sq₀ (mul_nonneg hr.le hq.le) hd'.le).2 hd
  rw [alpha, mul_one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd') hq).2
  calc
    _ = q^2*(s-1)^2 := by ring
    _ ≤ q^2*(c*r^2) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
    _ = c*(r*q)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hc

lemma gain_upper {q t r c : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hd : r*q ≤ q-t) (hc : 0 ≤ c) (hn : t-1 ≤ c*r) :
    (t-1)/(q-t) ≤ c*(1/q) := by
  rw [mul_one_div, div_le_div_iff₀ ((mul_pos hr hq).trans_le hd) hq]
  calc
    _ ≤ (c*r)*q := mul_le_mul_of_nonneg_right hn hq.le
    _ = c*(r*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hc

lemma small_constants {q : ℝ} (hq : 512 ≤ q) :
    alpha q 4 ≤ (19/2)*(1/q) ∧ alpha q 8 ≤ 51*(1/q) ∧ alpha q 16 ≤ 240*(1/q) ∧
    (8-1)/(q-8) ≤ 8*(1/q) ∧ (16-1)/(q-16) ≤ 16*(1/q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply alpha_upper (r := 63/64) <;> norm_num <;> linarith
  · apply alpha_upper (r := 63/64) <;> norm_num <;> linarith
  · apply alpha_upper (r := 31/32) <;> norm_num <;> linarith
  · exact gain_upper (t := 8) (r := 63/64) (c := 8) (by linarith) (by norm_num) (by linarith)
      (by norm_num) (by norm_num)
  · exact gain_upper (t := 16) (r := 31/32) (c := 16) (by linarith) (by norm_num) (by linarith)
      (by norm_num) (by norm_num)

lemma energy_upper {s : ℝ} (hq : 1 ≤ size K) (h₂ : 2 ≤ s) (hs : s < size K)
    {f : K → ℝ} (hf : ∑ x, f x = 0) :
    energy (transfer s f) ≤ alpha (size K) s * energy f + (f 0)^2 := by
  rw [energy_step hs hf]
  exact add_le_add_right
    ((mul_le_mul_of_nonneg_right (beta_le_one hq h₂ hs) (sq_nonneg (f 0))).trans_eq (one_mul _)) _

lemma error_two_bounds (hq : 512 ≤ size K) :
    energy (error (K := K) 2) ≤ (101/100)*uniform K ∧
    |error 2 (0:K)| ≤ (101/100)*uniform K := by
  let q := size K
  have hp : 0 < q := size_pos K
  have hs : 2 < q := by linarith
  have hn : q-2 ≠ 0 := ne_of_gt (sub_pos.2 hs)
  have he : energy (error (K := K) 2) = ((q+2)/(q-2))*uniform K := by
    rw [(small_steps hq).1, energy_step hs error_sum_one, energy_error_one, error_one, delta, if_neg zero_ne_one]
    change alpha q 2 * (1-1/q) + beta q 2 * (0-1/q)^2 = _
    unfold alpha beta uniform
    change _ = _ * (1/q)
    field_simp [hp.ne', hn]
    ring
  have hd : dist 2 (0:K) = (1+chi (1:K))/(q-2) := by
    have h : dist 2 = transfer 2 (dist (K := K) 1) := by
      simpa using dist_succ (d := 1) (by omega) (by simpa using hs)
    rw [h, show dist 1 = delta (1:K) by exact funext dist_one, transfer, if_neg zero_ne_one, fourier]
    norm_num [delta, mul_ite, nonzero, q]
  have he0 : error 2 (0:K) = (chi (1:K)+2*uniform K)/(q-2) := by
    rw [error, hd]
    change _ - (1/q) = (_+2*(1/q)) / _
    field_simp [hp.ne', hn]
    ring
  have hratio : (q+2)/(q-2) ≤ 101/100 := (div_le_iff₀ (sub_pos.2 hs)).2 (by linarith)
  have habs : |error 2 (0:K)| ≤ ((q+2)/(q-2))*uniform K := by
    rw [he0, abs_div, abs_of_pos (sub_pos.2 hs)]
    calc
      _ ≤ (1+2*uniform K)/(q-2) := div_le_div_of_nonneg_right
        (by simpa [chi_abs, abs_of_nonneg (uniform_pos K).le] using
          abs_add_le (chi (1:K)) (2*uniform K)) (sub_pos.2 hs).le
      _ = _ := by
        change (1+2*(1/q))/(q-2) = _ * (1/q)
        field_simp [hp.ne', hn]
  exact ⟨he.le.trans (mul_le_mul_of_nonneg_right hratio (uniform_pos K).le),
    habs.trans (mul_le_mul_of_nonneg_right hratio (uniform_pos K).le)⟩

lemma error_three_energy (hq : 512 ≤ size K) :
    energy (error (K := K) 3) ≤ 11*(uniform K)^2 := by
  have hu := uniform_pos K
  have ⟨hE, h0⟩ := error_two_bounds hq
  have hc : (error 2 (0:K))^2 ≤ ((101/100)*uniform K)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h0
  have hA := (small_constants hq).1
  rw [(small_steps hq).2.1]
  apply (energy_upper (by linarith) (by norm_num) (by linarith)
    (small_error_sum hq (d := 2) (by omega) (by omega))).trans
  calc
    _ ≤ ((19/2)*uniform K)*((101/100)*uniform K) + ((101/100)*uniform K)^2 :=
      add_le_add (mul_le_mul hA hE (energy_nonneg _) (by positivity)) hc
    _ ≤ _ := by nlinarith only [sq_nonneg (uniform K)]

lemma error_four_energy (hq : 512 ≤ size K) :
    energy (error (K := K) 4) ≤ 12*(uniform K)^2 := by
  have hu := uniform_pos K
  have ⟨hA,hB,_,_,_⟩ := small_constants hq
  have h2 := (error_two_bounds hq).1
  have h3 := error_three_energy hq
  have h0 : (error 3 (0:K))^2 ≤ alpha (size K) 4 * energy (error (K := K) 2) := by
    rw [(small_steps hq).2.1]
    exact transfer_coord (by norm_num) (by linarith)
      (small_error_sum hq (d := 2) (by omega) (by omega)) zero_ne_one
  rw [(small_steps hq).2.2.1]
  apply (energy_upper (by linarith) (by norm_num) (by linarith)
    (small_error_sum hq (d := 3) (by omega) (by omega))).trans
  calc
    _ ≤ (51*uniform K)*(11*(uniform K)^2) +
        ((19/2)*uniform K)*((101/100)*uniform K) :=
      add_le_add (mul_le_mul hB h3 (energy_nonneg _) (by positivity))
        (h0.trans (mul_le_mul hA h2 (energy_nonneg _) (by positivity)))
    _ ≤ _ := by
      have hlim := mul_le_mul_of_nonneg_right (uniform_le (by norm_num) hq) (sq_nonneg (uniform K))
      nlinarith only [sq_nonneg (uniform K), hlim]

lemma error_four_coord (hq : 512 ≤ size K) : |error 4 (0:K)| < uniform K := by
  have hu := uniform_pos K
  have ⟨hA,hB,_,hG,_⟩ := small_constants hq
  have ⟨h2,h0⟩ := error_two_bounds hq
  have hα := alpha_nonneg (size_pos K).le 4
  have hU := uniform_le (by norm_num) hq
  have h : alpha (size K) 8 * (alpha (size K) 4 * energy (error (K := K) 2)) ≤
      ((49/50)*uniform K)^2 := by
    calc
      _ ≤ (51*uniform K)*(((19/2)*uniform K)*((101/100)*uniform K)) :=
        mul_le_mul hB (mul_le_mul hA h2 (energy_nonneg _) (by positivity))
          (mul_nonneg hα (energy_nonneg _)) (by positivity)
      _ ≤ _ := by
        have hlim := mul_le_mul_of_nonneg_right hU (sq_nonneg (uniform K))
        nlinarith only [sq_nonneg (uniform K), hlim]
  have hstep := two_steps (by linarith) (by norm_num) (by linarith) (by norm_num) (by linarith)
    (small_error_sum hq (d := 2) (by omega) (by omega)) (by positivity) h
  rw [← (small_steps hq).2.1, ← (small_steps hq).2.2.1] at hstep
  have hG' : (8-1)/(size K-8) * |error 2 (0:K)| ≤ (1/60)*uniform K := by
    calc
      _ ≤ (8*uniform K)*((101/100)*uniform K) := mul_le_mul hG h0
        (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [hu, mul_le_mul_of_nonneg_right hU hu.le]
  exact hstep.trans_lt (by linarith only [hu,hG'])

lemma error_five_coord (hq : 2048 ≤ size K) : |error 5 (0:K)| < uniform K := by
  have hq' : 512 ≤ size K := by linarith
  have hu := uniform_pos K
  have ⟨_,hA,hB,_,hG⟩ := small_constants hq'
  have h3 := error_three_energy hq'
  have h0 : |error 3 (0:K)| ≤ 4*uniform K := by
    apply abs_of_sq_le (by positivity)
    exact (sq_le_energy _ _).trans (h3.trans (by nlinarith only [sq_nonneg (uniform K)]))
  have hα := alpha_nonneg (size_pos K).le 8
  have hU := uniform_le (by norm_num) hq
  have h : alpha (size K) 16 * (alpha (size K) 8 * energy (error (K := K) 3)) ≤
      ((1/4)*uniform K)^2 := by
    calc
      _ ≤ (240*uniform K)*((51*uniform K)*(11*(uniform K)^2)) :=
        mul_le_mul hB (mul_le_mul hA h3 (energy_nonneg _) (by positivity))
          (mul_nonneg hα (energy_nonneg _)) (by positivity)
      _ ≤ _ := by
        have hv : (uniform K)^2 ≤ (1/2048:ℝ)^2 :=
          (sq_le_sq₀ hu.le (by norm_num)).2 hU
        nlinarith only [sq_nonneg (uniform K), mul_le_mul_of_nonneg_right hv (sq_nonneg (uniform K))]
  have hstep := two_steps (by linarith) (by norm_num) (by linarith) (by norm_num) (by linarith)
    (small_error_sum hq' (d := 3) (by omega) (by omega)) (by positivity) h
  rw [← (small_steps hq').2.2.1, ← (small_steps hq').2.2.2] at hstep
  have hG' : (16-1)/(size K-16) * |error 3 (0:K)| ≤ (1/4)*uniform K := by
    calc
      _ ≤ (16*uniform K)*(4*uniform K) := mul_le_mul hG h0
        (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [hu, mul_le_mul_of_nonneg_right hU hu.le]
  exact hstep.trans_lt (by linarith only [hu,hG'])

lemma error_five_energy (hq : 8192 ≤ size K) :
    energy (error (K := K) 5) < (uniform K)^2 := by
  have hq' : 512 ≤ size K := by linarith
  have hu := uniform_pos K
  have ⟨_,hA,hB,_,_⟩ := small_constants hq'
  have h3 := error_three_energy hq'
  have h4 := error_four_energy hq'
  have h0 : (error 4 (0:K))^2 ≤ alpha (size K) 8 * energy (error (K := K) 3) := by
    rw [(small_steps hq').2.2.1]
    exact transfer_coord (by norm_num) (by linarith)
      (small_error_sum hq' (d := 3) (by omega) (by omega)) zero_ne_one
  rw [(small_steps hq').2.2.2]
  apply (energy_upper (by linarith) (by norm_num) (by linarith)
    (small_error_sum hq' (d := 4) (by omega) (by omega))).trans_lt
  calc
    _ ≤ (240*uniform K)*(12*(uniform K)^2)+(51*uniform K)*(11*(uniform K)^2) :=
      add_le_add (mul_le_mul hB h4 (energy_nonneg _) (by positivity))
        (h0.trans (mul_le_mul hA h3 (energy_nonneg _) (by positivity)))
    _ < _ := by
      have hu' : 0 < (uniform K)^2 := sq_pos_of_pos hu
      nlinarith only [hu', mul_le_mul_of_nonneg_right
        (uniform_le (by norm_num) hq) hu'.le]

lemma error_high_energy (hq : 8192 ≤ size K) {d : ℕ} (hd : 5 ≤ d)
    (hp : (2:ℝ)^(d*2) ≤ size K) : energy (error (K := K) d) < (uniform K)^2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hd with h | h
    · rw [← h]
      exact error_five_energy hq
    have h₅ : 5 ≤ d := by omega
    have hp' : (2:ℝ)^(d*2) ≤ size K :=
      ((pow_right_mono₀ (by norm_num : (1:ℝ) ≤ 2)) (by omega : d*2 ≤ (d+1)*2)).trans hp
    have hlt : (2:ℝ)^d < size K :=
      (pow_lt_pow_right₀ (by norm_num) (by omega : d < d*2)).trans_le hp'
    rw [error_succ (by omega : 1 ≤ d) hlt]
    exact (transfer_contract (by linarith) hlt (by rwa [← pow_mul])
      (error_sum (by omega : 1 ≤ d) hlt.le)).trans_lt (ih h₅ hp')

lemma dist_nonzero_mid {n d : ℕ} (hcard : size K = (2:ℝ)^n) (hd : 4 ≤ d)
    (hnd : d*2 < n) : dist d (0:K) ≠ 0 := by
  have hp {i : ℕ} (hi : i ≤ n) : (2:ℝ)^i ≤ size K := hcard.symm ▸
    (pow_right_mono₀ (by norm_num : (1:ℝ) ≤ 2)) hi
  suffices ht : |error d (0:K)| < uniform K by
    intro hz
    rw [error, hz, zero_sub, abs_neg, abs_of_pos (uniform_pos K)] at ht
    exact (lt_irrefl _) ht
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    exact error_four_coord (by have hh := hp (i := 9) (by omega); norm_num at hh; exact hh)
  rcases eq_or_lt_of_le (show 5 ≤ d by omega) with h' | h'
  · subst d
    exact error_five_coord (by have hh := hp (i := 11) (by omega); norm_num at hh; exact hh)
  have hq : 8192 ≤ size K := by have hh := hp (i := 13) (by omega); norm_num at hh; exact hh
  apply (sq_lt_sq₀ (abs_nonneg _) (uniform_pos K).le).1
  rw [sq_abs]
  exact (sq_le_energy _ _).trans_lt (error_high_energy hq (by omega) (hp hnd.le))

end
end InverseSum

-- Problem: arxiv-2407.14660
-- Credit: @apullin
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_14660.main := by
  intro n k hk hkn hcop
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  have hn : n ≠ 0 := by omega
  have hf : Module.finrank (ZMod 2) K = n := GaloisField.finrank 2 hn
  have hc : InverseSum.size K = (2:ℝ)^n := by
    unfold InverseSum.size
    exact_mod_cast (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 n hn))
  have hmid : n ≠ k+k := by
    intro he
    have hd : k ∣ n := by rw [he]; exact dvd_add (dvd_refl k) (dvd_refl k)
    have hg := Nat.dvd_gcd (dvd_refl k) hd
    rw [hcop.gcd_eq_one] at hg
    have := Nat.dvd_one.mp hg
    omega
  let d := min k (n-k)
  have hdk : d ≤ k := min_le_left _ _
  have hdn : d ≤ n-k := min_le_right _ _
  have hd : 4 ≤ d := le_min hk (by omega)
  have hhalf : d*2 < n := by omega
  obtain ⟨U, hU, hτ⟩ := InverseSum.exists_tau (InverseSum.dist_nonzero_mid hc hd hhalf)
  obtain ⟨V, hV, hz⟩ := InverseSum.inverse_zero_of_tau (by omega) hτ
  by_cases h : k ≤ n-k
  · have he : d = k := min_eq_left h
    exact ⟨V, hV.trans (hU.trans he), hz⟩
  · obtain ⟨W, hW, hw⟩ := InverseSum.inverse_zero_complement (V := V) (by omega) (by omega) hz
    have he : d = n-k := min_eq_right (by omega)
    refine ⟨W, ?_, hw⟩
    change Module.finrank (ZMod 2) W = k
    rw [hW, hf, hV, hU, he]
    omega
