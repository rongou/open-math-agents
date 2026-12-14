import OMAReductions.R_erdos_558_R1
import Mathlib

-- Step erdos-558.R1.H4: assembled from merged reduction erdos-558.R2 and its accepted proofs R2.H1 and R2.H4.
-- All credit for the mathematics goes to the original authors.

section R2Def

/-!
The multicolor bipartite Ramsey problem splits into a uniform upper bound, the two sharp
asymptotics, and the lower bound in the factorial range. The first part proves finiteness as
well as the polynomial upper bound for every fixed pair of positive part sizes; the lower
bound no longer asks for a two-sided Θ estimate.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_558_R2

open Filter Asymptotics OMA.S_erdos_558

/-- Finite bipartite Ramsey and the polynomial upper bound, without a factorial restriction. -/
def H1 : Prop :=
  (∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)) ∧
  (∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
    (fun k : ℕ => (R k s t : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ t))

/-- The sharp asymptotic for `K₂,₂`. -/
def H2 : Prop :=
  (fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)

/-- The sharp asymptotic for `K₃,₃`. -/
def H3 : Prop :=
  (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)

/-- The lower bound in the factorial range. -/
def H4 : Prop :=
  ∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (k : ℝ) ^ t) =O[atTop] (fun k : ℕ => (R k s t : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_558.main := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, h2, h3, ?_⟩
  intro s t ht hs
  exact ⟨h1.2 s t (by omega) ht, h4 s t ht hs⟩

end OMA.R_erdos_558_R2

end R2Def

section R2H1

/-!
Step erdos-558.R2.H1: finiteness of the multicolour Ramsey number R_k(K_{s,t}) and the
upper bound R_k(K_{s,t}) = O(k^t) for fixed s, t (Kovari-Sos-Turan counting).

In a k-colouring of K_m without a monochromatic K_{s,t}, every t-set T lies in the
colour-i neighbourhood of at most s - 1 vertices, so the sum over vertices v and colours i
of C(d_i(v), t) is at most k (s - 1) C(m, t). Since the colour degrees at v add up to m - 1,
the bound (d + 1 - t)^t <= t! C(d, t) and the power-mean inequality over the m k pairs give
(m - 1 - k (t - 1))^t <= (s - 1) k^t m^(t - 1), impossible for
m >= 2 k t + 2^t s k^t. Hence R_k(K_{s,t}) <= (2 t + 2^t s) k^t.
-/

namespace OMA.Erdos558R2H1

open Finset OMA.S_erdos_558

theorem few_common {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t)
    (i : Fin k) (T : Finset (Fin m)) (hT : T.card = t) :
    (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
      ≤ s - 1 := by
  classical
  by_contra h
  rw [not_le] at h
  set A := (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i)
    with hA
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
  have hSA : ∀ v ∈ S, T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i := by
    intro v hv
    have := hS hv
    rw [hA, mem_filter] at this
    exact this.2
  apply hno
  refine ⟨i, S, T, ?_, hcard, hT, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvT
    have := hSA v hv hvT
    simp at this
  · intro u hu w hw
    have := hSA u hu hw
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.2

theorem upper {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t) :
    ∑ v : Fin m, ∑ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      ≤ k * (m.choose t * (s - 1)) := by
  classical
  have h1 : ∀ v : Fin m, ∀ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      = ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
          if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0 := by
    intro v i
    rw [← card_powersetCard, sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin k, ∑ v : Fin m, ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
      (if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0)
      ≤ m.choose t * (s - 1) := by
    intro i
    rw [sum_comm]
    calc _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powersetCard t, (s - 1) := by
          apply sum_le_sum
          intro T hT
          rw [sum_boole]
          simp only [Nat.cast_id]
          exact few_common c hno i T (mem_powersetCard.mp hT).2
      _ = m.choose t * (s - 1) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  calc _ ≤ ∑ i : Fin k, m.choose t * (s - 1) := sum_le_sum fun i _ => h2 i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem degsum {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (v : Fin m) :
    ∑ i : Fin k, (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card = m - 1 := by
  classical
  have h := card_eq_sum_card_fiberwise (f := fun u => c s(v, u))
    (s := univ.filter fun u : Fin m => u ≠ v) (t := (univ : Finset (Fin k)))
    (fun x _ => mem_univ _)
  rw [filter_ne' univ v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  congr 1
  ext u
  simp

theorem forces_of (k s n m : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hm : 2 * k * (n + 1) + 2 ^ (n + 1) * s * k ^ (n + 1) ≤ m) :
    Forces k s (n + 1) m := by
  classical
  intro c
  by_contra hno
  set d : Fin m → Fin k → ℕ := fun v i => (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
    with hd
  have hU : ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1)
      ≤ k * (m.choose (n + 1) * (s - 1)) := upper c hno
  have hdeg : ∀ v, ∑ i : Fin k, d v i = m - 1 := fun v => degsum c v
  -- pointwise lower bound for binomials
  have hpt : ∀ v i, (d v i - n) ^ (n + 1) ≤ (n + 1).factorial * (d v i).choose (n + 1) := by
    intro v i
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.pow_sub_le_descFactorial (d v i) (n + 1)
    simpa [Nat.add_sub_add_right] using this
  set X := ∑ v : Fin m, ∑ i : Fin k, (d v i - n) with hX
  -- the sum of the shifted degrees
  have hXlow : m * (m - 1) ≤ X + m * (k * n) := by
    have hv : ∀ v : Fin m, m - 1 ≤ ∑ i : Fin k, (d v i - n) + k * n := by
      intro v
      rw [← hdeg v]
      calc ∑ i : Fin k, d v i ≤ ∑ i : Fin k, (d v i - n + n) :=
            sum_le_sum fun i _ => by omega
        _ = ∑ i : Fin k, (d v i - n) + k * n := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc m * (m - 1) = ∑ v : Fin m, (m - 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin m, (∑ i : Fin k, (d v i - n) + k * n) := sum_le_sum fun v _ => hv v
      _ = X + m * (k * n) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  -- power mean over all pairs
  have hpm : X ^ (n + 1) ≤ (m * k) ^ n * ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin m × Fin k)))
      (f := fun p => d p.1 p.2 - n) (fun _ _ => Nat.zero_le _) n
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    simp only [← Finset.univ_product_univ, Finset.sum_product] at h
    exact h
  have hsum : ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1)
      ≤ (n + 1).factorial * (k * (m.choose (n + 1) * (s - 1))) := by
    calc _ ≤ ∑ v : Fin m, ∑ i : Fin k, (n + 1).factorial * (d v i).choose (n + 1) :=
          sum_le_sum fun v _ => sum_le_sum fun i _ => hpt v i
      _ = (n + 1).factorial * ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1) := by
          rw [mul_sum]; simp_rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hU
  have hfac : (n + 1).factorial * m.choose (n + 1) ≤ m ^ (n + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m (n + 1)
  have hXup : X ^ (n + 1) ≤ (m * k) ^ n * (k * (m ^ (n + 1) * (s - 1))) := by
    calc X ^ (n + 1) ≤ (m * k) ^ n * ((n + 1).factorial * (k * (m.choose (n + 1) * (s - 1)))) :=
          hpm.trans (Nat.mul_le_mul_left _ hsum)
      _ = (m * k) ^ n * (k * (((n + 1).factorial * m.choose (n + 1)) * (s - 1))) := by ring
      _ ≤ _ := by gcongr
  -- size of m
  have hm2 : 2 * k * (n + 1) ≤ m := by omega
  have hmpos : 0 < m := by
    have : 0 < 2 * k * (n + 1) := by positivity
    omega
  have h2X : m * m ≤ 2 * X := by
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [hq, show q + 1 - 1 = q by omega] at hXlow
    rw [hq] at hm2 ⊢
    nlinarith
  have hbig : m * (m ^ n * m ^ (n + 1)) ≤ (2 ^ (n + 1) * k ^ (n + 1) * (s - 1)) * (m ^ n * m ^ (n + 1)) := by
    calc m * (m ^ n * m ^ (n + 1)) = (m * m) ^ (n + 1) := by ring
      _ ≤ (2 * X) ^ (n + 1) := Nat.pow_le_pow_left h2X _
      _ = 2 ^ (n + 1) * X ^ (n + 1) := by ring
      _ ≤ 2 ^ (n + 1) * ((m * k) ^ n * (k * (m ^ (n + 1) * (s - 1)))) :=
          Nat.mul_le_mul_left _ hXup
      _ = _ := by ring
  have hle := Nat.le_of_mul_le_mul_right hbig (by positivity)
  have hkpos : 0 < 2 ^ (n + 1) * k ^ (n + 1) := by positivity
  have : 2 ^ (n + 1) * s * k ^ (n + 1) = 2 ^ (n + 1) * k ^ (n + 1) * (s - 1) + 2 ^ (n + 1) * k ^ (n + 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem forces_bound (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Forces k s t (2 * k * t + 2 ^ t * s * k ^ t) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact forces_of k s n _ hk hs le_rfl

theorem R_le (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    R k s t ≤ (2 * t + 2 ^ t * s) * k ^ t := by
  have h1 : R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := Nat.sInf_le (forces_bound k s t hk hs ht)
  have h2 : k ≤ k ^ t := Nat.le_self_pow (by omega) k
  calc R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := h1
    _ ≤ 2 * k ^ t * t + 2 ^ t * s * k ^ t := by gcongr
    _ = (2 * t + 2 ^ t * s) * k ^ t := by ring

end OMA.Erdos558R2H1

open OMA.Erdos558R2H1

private theorem e558_r2_h1 : OMA.R_erdos_558_R2.H1 := by
  refine ⟨fun k s t hk hs ht => ?_, ?_⟩
  · exact Nat.sInf_mem (s := {m : ℕ | OMA.S_erdos_558.Forces k s t m})
      ⟨_, forces_bound k s t hk hs ht⟩
  intro s t hs ht
  refine Asymptotics.IsBigO.of_bound ((2 * t + 2 ^ t * s : ℕ) : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast R_le k s t hk hs ht

end R2H1

section R2H4

open scoped BigOperators Pointwise
open Filter Asymptotics OMA.S_erdos_558

namespace OMA.Erdos558H4

open MvPolynomial

/-- Each row must have a factor of valuation less than one if one variable has
valuation greater than one. Distinct rows would require distinct such variables. -/
private theorem mem_valuationSubring_of_products {F L : Type*} [Field F] [Field L]
    {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j))
    (c : F →+* L) (V : ValuationSubring L) (hc : ∀ v, c v ∈ V)
    (x : Fin n → L) (hx : ∀ i, (∏ j, (x j - c (a i j))) ∈ V) :
    ∀ j, x j ∈ V := by
  classical
  by_contra! h
  obtain ⟨j₀, hj₀⟩ := h
  have hlarge (i : Fin n) : 1 < V.valuation (x j₀ - c (a i j₀)) := by
    refine lt_of_not_ge (fun h => hj₀ ?_)
    have hm := (V.valuation_le_one_iff _).mp h
    simpa using V.add_mem _ _ hm (hc (a i j₀))
  have hsmall (i : Fin n) : ∃ j, (x j - c (a i j)) ∈ V.nonunits := by
    by_contra! h
    have hh : ∀ j, 1 ≤ V.valuation (x j - c (a i j)) :=
      fun j => le_of_not_gt (h j)
    have hprod := Finset.prod_lt_prod (f := fun _ : Fin n => (1 : V.ValueGroup))
      (fun _ _ => zero_lt_one) (fun j (_ : j ∈ Finset.univ) => hh j)
      ⟨j₀, Finset.mem_univ _, hlarge i⟩
    rw [Finset.prod_const_one, ← map_prod] at hprod
    exact hprod.not_ge ((V.valuation_le_one_iff _).mpr (hx i))
  choose j hj using hsmall
  have hinj : Function.Injective j := by
    intro i i' he
    by_contra hne
    have hcoeff : a i' (j i) - a i (j i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne ((ha _ h).symm))
    have hm := V.nonunits.sub_mem (hj i) (show x (j i) - c (a i' (j i)) ∈ V.nonunits by
      rw [he]; exact hj i')
    have hmem : c (a i' (j i) - a i (j i)) ∈ V.nonunits := by
      rw [map_sub]
      rwa [sub_sub_sub_cancel_left] at hm
    rw [V.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀] at hmem
    exact hmem.elim hcoeff (fun h => h (hc _))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) j₀
  have hnot := hlarge i
  have hlt := V.mem_nonunits_iff.mp (hj i)
  rw [hi] at hlt
  exact hlt.not_ge hnot.le

private noncomputable def rowPolynomial {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ j, (X j - C (a i j))

/-- The subalgebra generated by the row polynomials makes every variable integral. -/
private theorem rowIntegral {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Algebra.IsIntegral (Algebra.adjoin F (Set.range (rowPolynomial a))) (MvPolynomial (Fin n) F) := by
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let L := FractionRing A
  let m := algebraMap A L
  let c : F →+* L := m.comp C
  have hX (j : Fin n) : IsIntegral B (X j : A) := by
    apply RingHom.IsIntegralElem.of_map (g := m) (IsFractionRing.injective A L)
    rw [← IsScalarTower.algebraMap_eq B A L]
    change m (X j) ∈ (integralClosure B L).toSubring
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure B L).toSubring),
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hB (r : B) : algebraMap B L r ∈ V :=
      hV (show algebraMap B L r ∈ (integralClosure B L).toSubring from isIntegral_algebraMap)
    refine mem_valuationSubring_of_products a ha c V (fun r => ?_) (fun j => m (X j))
      (fun i => ?_) j
    · exact hB (algebraMap F B r)
    · have h := hB ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      rw [IsScalarTower.algebraMap_apply B A L] at h
      change m (rowPolynomial a i) ∈ V at h
      simpa only [c, rowPolynomial, map_prod, map_sub, RingHom.comp_apply] using h
  refine ⟨fun p => ?_⟩
  change p ∈ integralClosure B A
  induction p using MvPolynomial.induction_on with
  | C r => exact isIntegral_algebraMap (R := B) (A := A) (x := algebraMap F B r)
  | add p q hp hq => exact (integralClosure B A).add_mem hp hq
  | mul_X p j hp => exact (integralClosure B A).mul_mem hp (hX j)

private theorem eval_sub_mul_mem {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)} (g : MvPolynomial (Fin n) F)
    (z : Fin n → F) (hx : ∀ j, (X j - C (z j)) * g ∈ I)
    (p : MvPolynomial (Fin n) F) : (p - C (eval z p)) * g ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert I.add_mem hp hq using 1
    simp only [map_add]
    ring
  | mul_X p j hp =>
    convert I.add_mem (I.mul_mem_left (X j) hp) (I.mul_mem_left (C (eval z p)) (hx j)) using 1
    simp only [map_mul, eval_X]
    ring

/-- The zero fiber is spanned by the products obtained by omitting one factor in
each row according to a permutation. -/
private theorem rowSpans {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    let A := MvPolynomial (Fin n) F
    let B := Algebra.adjoin F (Set.range (rowPolynomial a))
    let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    ∃ g : Equiv.Perm (Fin n) → A,
      (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
        Ideal.span (Set.range f) • (⊤ : Submodule B A) := by
  classical
  dsimp only
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let l (i j : Fin n) : A := X j - C (a i j)
  let g (σ : Equiv.Perm (Fin n)) : A :=
    ∏ i, ∏ j ∈ Finset.univ.erase (σ i), l i j
  refine ⟨g, ?_⟩
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔ Ideal.span (Set.range f) • ⊤
  rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp]
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
    (Ideal.span (Set.range (rowPolynomial a))).restrictScalars B
  let I : Ideal A := Ideal.span (Set.range (rowPolynomial a))
  let N := Submodule.span B (Set.range g)
  have hspan : I ⊔ Ideal.span (Set.range g) = ⊤ := by
    by_contra ht
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ ht
    have : P.IsPrime := hP.isPrime
    have hrow (i : Fin n) : ∃ j, l i j ∈ P := by
      have h := (le_sup_left.trans hle) (Ideal.subset_span (Set.mem_range_self i))
      obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp
        (show (∏ j, l i j) ∈ P from h)
      exact ⟨j, hj⟩
    have hcol {i i' j : Fin n} (hi : l i j ∈ P) (hi' : l i' j ∈ P) : i = i' := by
      by_contra hne
      have hm := P.sub_mem hi hi'
      have hu : IsUnit (C (a i' j - a i j) : A) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (ha j h).symm))).map C
      have hm' : C (a i' j - a i j) ∈ P := by
        simpa only [l, sub_sub_sub_cancel_left, map_sub] using hm
      exact hP.ne_top (P.eq_top_of_isUnit_mem hm' hu)
    choose σ hσ using hrow
    have hσi : Function.Injective σ := by
      intro i i' he
      exact hcol (hσ i) (he ▸ hσ i')
    let e := Equiv.ofBijective σ ⟨hσi, Finite.injective_iff_surjective.mp hσi⟩
    have hg : g e ∈ P := (le_sup_right.trans hle) (Ideal.subset_span (Set.mem_range_self e))
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (show
      (∏ i, ∏ j ∈ Finset.univ.erase (e i), l i j) ∈ P from hg)
    obtain ⟨j, hj, hjP⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    obtain ⟨i', rfl⟩ := e.surjective j
    have h : i = i' := hcol hjP (hσ i')
    exact (Finset.mem_erase.mp hj).1 (congrArg e h.symm)
  have hmul (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      (X j - C (a (σ.symm j) j)) * g σ ∈ I := by
    apply I.mem_of_dvd _ (Ideal.subset_span (Set.mem_range_self (σ.symm j)))
    have hd := Finset.dvd_prod_of_mem
      (fun i => ∏ l' ∈ Finset.univ.erase (σ i), l i l') (Finset.mem_univ (σ.symm j))
    have he : rowPolynomial a (σ.symm j) =
        l (σ.symm j) j * ∏ l' ∈ Finset.univ.erase (σ (σ.symm j)), l (σ.symm j) l' := by
      rw [σ.apply_symm_apply]
      exact (Finset.mul_prod_erase Finset.univ (l (σ.symm j)) (Finset.mem_univ j)).symm
    rw [he]
    exact mul_dvd_mul_left _ hd
  change (⊤ : Submodule B A) ≤ N ⊔ I.restrictScalars B
  intro p _
  have hp : p ∈ Ideal.span (Set.range (rowPolynomial a) ∪ Set.range g) := by
    rw [Ideal.span_union]
    change p ∈ I ⊔ Ideal.span (Set.range g)
    rw [hspan]
    trivial
  have hmem : ∀ q : A, q * p ∈ N ⊔ I.restrictScalars B := by
    refine Submodule.span_induction (R := A) (p := fun v _ => ∀ q : A,
      q * v ∈ N ⊔ I.restrictScalars B) ?_ ?_ ?_ ?_ hp
    · rintro _ (⟨i, rfl⟩ | ⟨σ, rfl⟩) q
      · have hi : q * rowPolynomial a i ∈ I.restrictScalars B :=
          I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
        exact (le_sup_right : I.restrictScalars B ≤ N ⊔ I.restrictScalars B) hi
      · have hq := eval_sub_mul_mem (I := I) (g σ) (fun j => a (σ.symm j) j) (hmul σ) q
        let b : B := algebraMap F B (eval (fun j => a (σ.symm j) j) q)
        have hb : b • g σ ∈ N := N.smul_mem _ (Submodule.subset_span ⟨σ, rfl⟩)
        refine Submodule.mem_sup.mpr ⟨_, hb, _, hq, ?_⟩
        change C (eval (fun j => a (σ.symm j) j) q) * g σ +
          (q - C (eval (fun j => a (σ.symm j) j) q)) * g σ = q * g σ
        ring
    · simp
    · intro v w _ _ hv hw q
      rw [mul_add]
      exact Submodule.add_mem _ (hv q) (hw q)
    · intro d v _ hv q
      exact (mul_assoc q d v) ▸ hv (q * d)
  simpa using hmem 1

private theorem degree_le_of_scaled_span {B A γ : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [CommRing A] [IsDomain A] [Algebra B A] [Module.IsTorsionFree B A]
    [Fintype γ] (g : γ → A) {x : A} (hx : IsIntegral B x) {r : B}
    (hr : algebraMap B A r ≠ 0)
    (hspan : r • (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g)) :
    (minpoly B x).natDegree ≤ Fintype.card γ := by
  let J := Algebra.adjoin B ({x} : Set A)
  let pb : PowerBasis B J := Algebra.adjoin.powerBasis' hx
  let mult : A →ₗ[B] A := LinearMap.lsmul B A r
  let incl : J →ₗ[B] A := J.val.toLinearMap
  have hmult : Function.Injective mult := by
    intro a b hab
    simp only [mult, LinearMap.lsmul_apply, Algebra.smul_def] at hab
    exact mul_left_cancel₀ hr hab
  have hincl : Function.Injective incl := Subtype.val_injective
  have hli : LinearIndependent B (fun i : Fin pb.dim => mult (incl (pb.basis i))) :=
    pb.basis.linearIndependent.map' (mult.comp incl)
      (LinearMap.ker_eq_bot.mpr (hmult.comp hincl))
  have hle : Set.range (fun i => mult (incl (pb.basis i))) ≤
      Submodule.span B (Set.range g) := by
    rintro _ ⟨i, rfl⟩
    apply hspan
    exact Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top
  let : Fintype (Set.range g) := Fintype.ofFinite _
  have hcard := linearIndependent_le_span' _ hli (Set.range g) hle
  have hc : pb.dim ≤ Fintype.card (Set.range g) := by simpa using hcard
  exact hc.trans (Fintype.card_range_le g)

/-- Kollár, Rónyai and Szabó's product equations have at most factorially many
solutions with distinct values of a fixed coordinate. -/
private theorem card_product_solutions {F : Type*} [Field F] {n : ℕ}
    {ι : Type*} [Fintype ι] (a : Fin n → Fin n → F) (b : Fin n → F)
    (ha : ∀ j, Function.Injective (fun i => a i j))
    (u : ι → Fin n → F) (j : Fin n) (hu : Function.Injective (fun i => u i j))
    (he : ∀ v i, ∏ l, (u v l - a i l) = b i) :
    Fintype.card ι ≤ n.factorial := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let A := MvPolynomial (Fin n) F
    let B := Algebra.adjoin F (Set.range (rowPolynomial a))
    let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hInt : Algebra.IsIntegral B A := rowIntegral a ha
    have hF : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType F B A
    have hFin : Module.Finite B A := Algebra.IsIntegral.finite
    have hind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F
      (rowPolynomial a) (by simp)).1
    have hNormal : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
    obtain ⟨g, hg⟩ := rowSpans a ha
    let m : Ideal B := Ideal.span (Set.range f)
    obtain ⟨r, hr, hspan⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl (show (⊤ : Submodule B A) ≤
        Submodule.span B (Set.range g) ⊔ m • ⊤ from hg)
    let ev0 : B →+* F := (eval (fun i => a i i)).comp (algebraMap B A)
    have hm : m ≤ RingHom.ker ev0 := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change eval (fun j => a j j) (rowPolynomial a i) = 0
      simp only [rowPolynomial, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hr0 : r ≠ 0 := by
      intro hz
      have he : ev0 (r - 1) = 0 := hm hr
      simp [hz] at he
    let x : A := X j
    have hx : IsIntegral B x := hInt.1 _
    have hdegree : (minpoly B x).natDegree ≤ n.factorial := by
      have hr' : algebraMap B A r ≠ 0 := fun h => hr0 (Subtype.ext h)
      simpa only [Fintype.card_perm, Fintype.card_fin] using degree_le_of_scaled_span g hx hr' hspan
    let v₀ : ι := Classical.choice h
    let d : B →+* F := (eval (u v₀)).comp (algebraMap B A)
    have hev (v : ι) : (eval (u v)).comp (algebraMap B A) = d := by
      apply RingHom.ext
      intro z
      change eval (u v) z.1 = eval (u v₀) z.1
      refine Algebra.adjoin_induction (s := Set.range (rowPolynomial a)) ?_ ?_ ?_ ?_ z.2
      · rintro _ ⟨i, rfl⟩
        simpa only [rowPolynomial, map_prod, map_sub, eval_X, eval_C] using
          (he v i).trans (he v₀ i).symm
      · intro r
        simp
      · intro p q _ _ hp hq
        simp only [map_add, hp, hq]
      · intro p q _ _ hp hq
        simp only [map_mul, hp, hq]
    let P := (minpoly B x).map d
    have hp : P.Monic := (minpoly.monic hx).map d
    have hroot (v : ι) : u v j ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp.ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      have hv := congrArg (eval (u v)) (minpoly.aeval B x)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, hev v] at hv
      simpa only [x, eval_X] using hv
    let v' (v : ι) : P.roots.toFinset := ⟨u v j, hroot v⟩
    calc
      Fintype.card ι ≤ P.roots.toFinset.card := by
        simpa using Fintype.card_le_of_injective v' (fun _ _ h => hu (congrArg Subtype.val h))
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ ≤ n.factorial := (Polynomial.natDegree_map_le).trans hdegree

private theorem ramsey_forces {k s t : ℕ} (hk : 0 < k) : Forces k s t (R k s t) := by
  classical
  change sInf {m : ℕ | Forces k s t m} ∈ {m : ℕ | Forces k s t m}
  apply Nat.sInf_mem
  let l := k * s
  let r := k ^ l * t
  refine ⟨l + r, ?_⟩
  intro c
  let L : Fin l ↪ Fin (l + r) := ⟨Fin.castAdd r, Fin.castAdd_injective l r⟩
  let U : Fin r ↪ Fin (l + r) := ⟨Fin.natAdd l, Fin.natAdd_injective r l⟩
  let prof (j : Fin r) (i : Fin l) := c s(L i, U j)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨f, hf⟩ := Fintype.exists_le_card_fiber_of_mul_le_card prof
    (n := t) (by simp [r])
  obtain ⟨d, hd⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (n := s) (by simp [l])
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hd
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hf
  refine ⟨d, S.map L, T.map U, Finset.disjoint_left.mpr ?_, by simpa, by simpa, ?_⟩
  · intro z hz h'z
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h'z
    have hj' : l + j.val = i.val := congrArg Fin.val hj
    omega
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    have hj' : prof j = f := (Finset.mem_filter.mp (hT hj)).2
    exact (congrFun hj' i).trans (Finset.mem_filter.mp (hS hi)).2

private theorem ramsey_lower {A B : Type*} [Fintype A] [Fintype B] {k s t : ℕ}
    (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hB : Fintype.card B ≤ k) (col : A → A → B)
    (hsymm : ∀ a b, col a b = col b a)
    (hfree : ∀ (u : Fin s ↪ A) (v : Fin t ↪ A) (i : B),
      (∀ a b, col (u a) (v b) = i) → False) :
    Fintype.card A < R k s t := by
  classical
  by_contra! h
  let e : Fin (R k s t) ↪ A :=
    (Fin.castLEEmb h).trans (Fintype.equivFin A).symm.toEmbedding
  let d : B ↪ Fin k :=
    (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hB)
  let c : Sym2 (Fin (R k s t)) → Fin k :=
    Sym2.lift ⟨fun x y => d (col (e x) (e y)), fun x y => congrArg d (hsymm _ _)⟩
  obtain ⟨i, S, T, _, hS, hT, hc⟩ := ramsey_forces (s := s) (t := t) hk c
  let S' : Fin s ≃ S := S.equivFinOfCardEq hS |>.symm
  let T' : Fin t ≃ T := T.equivFinOfCardEq hT |>.symm
  let u := S'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  let v := T'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  let a₀ : Fin s := ⟨0, hs⟩
  let b₀ : Fin t := ⟨0, ht⟩
  apply hfree u v (col (u a₀) (v b₀))
  intro a b
  apply d.injective
  exact (hc _ (S' a).property _ (T' b).property).trans
    (hc _ (S' a₀).property _ (T' b₀).property).symm

private theorem star_lower {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) : k < R k s 1 := by
  simpa using (ramsey_lower (A := Fin k) (B := Fin k) (s := s) (t := 1) hk (by omega) (by omega)
    (by simp) (· + ·) add_comm (fun u v c h => by
      have h' := (h ⟨0, by omega⟩ 0).trans (h ⟨1, by omega⟩ 0).symm
      have he := u.injective (add_right_cancel h')
      exact zero_ne_one (congrArg Fin.val he)))

/-- The projective norm coloring of Alon, Rónyai and Szabó, with a second
palette for pairs whose first coordinates sum to zero. -/
private theorem norm_lower {p n k s : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : 2 * p ≤ k)
    (hs : n.factorial + 1 ≤ s) :
    p ^ n * (p - 1) < R k s (n + 1) := by
  classical
  let F := ZMod p
  let L := GaloisField p n
  let : Fintype L := Fintype.ofFinite L
  let V := L × Fˣ
  let N := Algebra.norm F (S := L)
  let w (a : V) : F := a.2
  have hw (a : V) : w a ≠ 0 := Units.ne_zero _
  let col (a b : V) : F ⊕ F :=
    if a.1 + b.1 = 0 then Sum.inl (w a + w b) else Sum.inr (N (a.1 + b.1) / (w a * w b))
  have hL : Fintype.card L = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hcard : Fintype.card V = p ^ n * (p - 1) := by
    exact (Fintype.card_prod L Fˣ).trans (congrArg₂ (· * ·) hL (ZMod.card_units p))
  rw [← hcard]
  have hp := (Fact.out : p.Prime).two_le
  have hs₂ : 2 ≤ s := by have := Nat.factorial_pos n; omega
  refine ramsey_lower (by omega) (by omega) (by omega) ?_ col ?_ ?_
  · have hF : Fintype.card F = p := ZMod.card p
    rw [Fintype.card_sum, hF]
    omega
  · intro a b
    unfold col
    rw [add_comm a.1 b.1, add_comm (w a) (w b), mul_comm (w a) (w b)]
  · intro u v d hc
    let i₀ : Fin s := ⟨0, by omega⟩
    let j₀ : Fin (n + 1) := 0
    cases d with
    | inl d =>
      have he (i : Fin s) : (u i).1 + (v j₀).1 = 0 ∧ w (u i) + w (v j₀) = d := by
        have h := hc i j₀
        by_cases hz : (u i).1 + (v j₀).1 = 0
        · exact ⟨hz, by simpa only [col, if_pos hz, Sum.inl.injEq] using h⟩
        · simp [col, hz] at h
      let i₁ : Fin s := ⟨1, by omega⟩
      have hfirst := add_right_cancel ((he i₀).1.trans (he i₁).1.symm)
      have hsecond := add_right_cancel ((he i₀).2.trans (he i₁).2.symm)
      have hi := u.injective (Prod.ext hfirst (Units.ext hsecond))
      exact zero_ne_one (congrArg Fin.val hi)
    | inr d =>
      have he (i : Fin s) (j : Fin (n + 1)) :
          (u i).1 + (v j).1 ≠ 0 ∧ N ((u i).1 + (v j).1) = d * (w (u i) * w (v j)) := by
        have h := hc i j
        by_cases hz : (u i).1 + (v j).1 = 0
        · simp [col, hz] at h
        · refine ⟨hz, (div_eq_iff (mul_ne_zero (hw _) (hw _))).mp ?_⟩
          simpa only [col, if_neg hz, Sum.inr.injEq] using h
      have hd : d ≠ 0 := by
        intro hz
        have h := (he i₀ j₀).2
        rw [hz, zero_mul, Algebra.norm_eq_zero_iff] at h
        exact (he i₀ j₀).1 h
      have hu : Function.Injective (fun i => (u i).1) := by
        intro i i' h
        change (u i).1 = (u i').1 at h
        apply u.injective
        refine Prod.ext h (Units.ext ?_)
        have heq : d * (w (u i) * w (v j₀)) = d * (w (u i') * w (v j₀)) := by
          rw [← (he i j₀).2, ← (he i' j₀).2, h]
        exact mul_right_cancel₀ (hw _) (mul_left_cancel₀ hd heq)
      have hv : Function.Injective (fun j => (v j).1) := by
        intro j j' h
        change (v j).1 = (v j').1 at h
        apply v.injective
        refine Prod.ext h (Units.ext ?_)
        have heq : d * (w (u i₀) * w (v j)) = d * (w (u i₀) * w (v j')) := by
          rw [← (he i₀ j).2, ← (he i₀ j').2, h]
        exact mul_left_cancel₀ (hw _) (mul_left_cancel₀ hd heq)
      let y (i : Fin s) : L := ((u i).1 + (v j₀).1)⁻¹
      let D (j : Fin n) : L := (v j.succ).1 - (v j₀).1
      let a (j : Fin n) : L := (D j)⁻¹
      let b (j : Fin n) : F := w (v j.succ) / (w (v j₀) * N (D j))
      have hD (j : Fin n) : D j ≠ 0 := sub_ne_zero.mpr fun h =>
        Fin.succ_ne_zero j (hv h)
      have hnorm (i : Fin s) (j : Fin n) : N (y i + a j) = b j := by
        have hcalc : (y i + a j) * ((u i).1 + (v j₀).1) * D j = (u i).1 + (v j.succ).1 := by
          let z : L := (u i).1 + (v j₀).1
          have hz : z ≠ 0 := (he i j₀).1
          calc
            (y i + a j) * z * D j = (z⁻¹ * z) * D j + ((D j)⁻¹ * D j) * z := by
              change (z⁻¹ + (D j)⁻¹) * z * D j = _
              ring
            _ = D j + z := by simp only [inv_mul_cancel₀ hz, inv_mul_cancel₀ (hD j), one_mul]
            _ = (u i).1 + (v j.succ).1 := by dsimp only [D, z]; ring
        have hcalc' := congrArg N hcalc
        simp only [map_mul, (he i j₀).2, (he i j.succ).2] at hcalc'
        have hND : N (D j) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hD j)
        change N (y i + a j) = w (v j.succ) / _
        apply (eq_div_iff (mul_ne_zero (hw _) hND)).mpr
        apply mul_right_cancel₀ (mul_ne_zero hd (hw (u i)))
        calc
          N (y i + a j) * (w (v j₀) * N (D j)) * (d * w (u i)) =
              N (y i + a j) * (d * (w (u i) * w (v j₀))) * N (D j) := by ac_rfl
          _ = d * (w (u i) * w (v j.succ)) := hcalc'
          _ = w (v j.succ) * (d * w (u i)) := by ac_rfl
      let φ (j : Fin n) : L →+* L := iterateFrobenius L p j.val
      have hN (z : L) : algebraMap F L (N z) = ∏ j : Fin n, φ j z := by
        change algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) z) = _
        rw [FiniteField.algebraMap_norm_eq_prod_pow, GaloisField.finrank p hn.ne',
          Nat.card_zmod, Finset.prod_range]
        rfl
      let coeff (i j : Fin n) : L := -φ j (a i)
      let sol (i : Fin s) (j : Fin n) : L := φ j (y i)
      have hcoeff (j : Fin n) : Function.Injective (fun i => coeff i j) := by
        intro i i' h
        have h' := inv_injective ((φ j).injective (neg_inj.mp h))
        exact Fin.succ_injective _ (hv (by simpa [D] using h'))
      let j' : Fin n := ⟨0, hn⟩
      have hsol : Function.Injective (fun i => sol i j') := by
        intro i i' h
        have h' := inv_injective ((φ j').injective h)
        exact hu (by simpa [y] using h')
      have hsys (i : Fin s) (l : Fin n) :
          (∏ j, (sol i j - coeff l j)) = algebraMap F L (b l) := by
        calc
          _ = ∏ j : Fin n, φ j (y i + a l) := by simp [sol, coeff, map_add]
          _ = _ := by rw [← hN, hnorm]
      have hle := card_product_solutions coeff (fun l => algebraMap F L (b l))
        hcoeff sol j' hsol hsys
      rw [Fintype.card_fin] at hle
      omega

end OMA.Erdos558H4

open OMA.Erdos558H4 in
private theorem e558_r2_h4 : OMA.R_erdos_558_R2.H4 := by
  intro s t ht hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hs ⊢
  cases n with
  | zero =>
    apply IsBigO.of_bound (1 : ℝ)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have h := star_lower (k := k) (s := s) (by omega) (by simpa using hs)
    have h' : (k : ℝ) ≤ (R k s 1 : ℝ) := by exact_mod_cast h.le
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h'
  | succ n =>
    apply IsBigO.of_bound ((4 : ℝ) ^ (n + 1 + 1) * 2)
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with k hk
    obtain ⟨p, hp, hkp, hpk⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (k / 4) (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hR := norm_lower (p := p) (n := n + 1) (k := k) (s := s)
      (by omega) (by omega) hs
    have hkp' : k ≤ 4 * p := by omega
    have hp' : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    have h : k ^ (n + 1 + 1) ≤ (4 ^ (n + 1 + 1) * 2) * R k s (n + 1 + 1) := by
      calc
        k ^ (n + 1 + 1) ≤ (4 * p) ^ (n + 1 + 1) := Nat.pow_le_pow_left hkp' _
        _ = 4 ^ (n + 1 + 1) * (p ^ (n + 1) * p) := by rw [mul_pow, pow_succ p]
        _ ≤ 4 ^ (n + 1 + 1) * (p ^ (n + 1) * (2 * (p - 1))) := by gcongr
        _ = (4 ^ (n + 1 + 1) * 2) * (p ^ (n + 1) * (p - 1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hR.le
    have h' : (k : ℝ) ^ (n + 1 + 1) ≤
        (4 ^ (n + 1 + 1) * 2 : ℝ) * (R k s (n + 1 + 1) : ℝ) := by exact_mod_cast h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)] using h'

end R2H4

theorem OMA.solution : OMA.R_erdos_558_R1.H4 :=
  fun s t ht hs => ⟨e558_r2_h1.2 s t (by omega) ht, e558_r2_h4 s t ht hs⟩
