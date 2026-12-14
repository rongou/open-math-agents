import OMAReductions.R_arxiv_2605_20131_R1
import Mathlib

/-!
# Proof of `arxiv-2605.20131.R1.H2`

We prove that for every `n : ℕ` and every partition `shape : Nat.Partition n`, there exist
universal integer weights `weights : Nat.Partition n →₀ ℤ` such that for all `A : ℕ`,
`MvPolynomial.msymm (Fin A) ℤ shape =
  weights.sum (fun part c => MvPolynomial.C c * MvPolynomial.hsymmPart (Fin A) ℤ part)`.

The proof has four self-contained parts:
1. **Homogeneity**: `msymm`, `esymm`, `hsymm`, `esymmPart`, and `hsymmPart` are homogeneous of
   their natural degrees.
2. **Elementary-to-homogeneous transition**: Via the power-series identity
   `(∏ j, (1 - X_j T)) * (∏ j, ∑ m, X_j^m T^m) = 1`, we derive
   `∑_{i=0}^k (-1)^i e_i h_{k-i} = 0` (`k ≥ 1`), whence by induction every `esymm` and every
   `esymmPart` lies in the `ℤ`-span of `hsymmPart` of the same degree.
3. **Monomial-to-homogeneous at `A = n`**: Applying Mathlib's fundamental theorem of symmetric
   polynomials (`MvPolynomial.esymmAlgEquiv`) at `A = n` and extracting the degree-`n` homogeneous
   component expresses `msymm (Fin n) ℤ shape` as a `ℤ`-linear combination of `esymmPart`, hence of
   `hsymmPart`.
4. **Stability in `A`**: The restriction homomorphism `Fin B → Fin A` (for `A ≤ B`, sending extra
   variables to `0`) preserves `msymm` and `hsymmPart`, which immediately gives `A ≤ n`; for
   `A ≥ n`, symmetry and degree-`n` homogeneity imply that restriction to `Fin n` is injective.
-/

namespace Arxiv260520131H2

open MvPolynomial
open scoped BigOperators

/-! ### Part 1: Homogeneity of symmetric polynomial families -/

private lemma isHomogeneous_multiset_prod_X {A : ℕ} (m : Multiset (Fin A)) :
    (m.map (X (R := ℤ))).prod.IsHomogeneous m.card := by
  induction m using Multiset.induction_on with
  | empty =>
    simpa using isHomogeneous_one (Fin A) ℤ
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (isHomogeneous_X ℤ a).mul ih

private lemma isHomogeneous_msymm {A n : ℕ} (shape : Nat.Partition n) :
    (msymm (Fin A) ℤ shape).IsHomogeneous n := by
  classical
  unfold msymm
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have h := isHomogeneous_multiset_prod_X s.1.1
  rwa [s.1.2] at h

private lemma isHomogeneous_hsymm (A k : ℕ) :
    (hsymm (Fin A) ℤ k).IsHomogeneous k := by
  classical
  unfold hsymm
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have h := isHomogeneous_multiset_prod_X s.1
  rwa [s.2] at h

private lemma isHomogeneous_esymm (A k : ℕ) :
    (esymm (Fin A) ℤ k).IsHomogeneous k := by
  classical
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  have hprod : (∏ i ∈ t, (X i : MvPolynomial (Fin A) ℤ)).IsHomogeneous t.card := by
    clear ht hcard
    induction t using Finset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin A) ℤ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact (isHomogeneous_X ℤ a).mul ih
  rwa [hcard] at hprod

private lemma isHomogeneous_multiset_prod {A : ℕ} (f : ℕ → MvPolynomial (Fin A) ℤ)
    (hf : ∀ k, (f k).IsHomogeneous k) (m : Multiset ℕ) :
    (m.map f).prod.IsHomogeneous m.sum := by
  induction m using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin A) ℤ
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (hf a).mul ih

private lemma isHomogeneous_hsymmPart {A n : ℕ} (part : Nat.Partition n) :
    (hsymmPart (Fin A) ℤ part).IsHomogeneous n := by
  have h := isHomogeneous_multiset_prod (hsymm (Fin A) ℤ) (isHomogeneous_hsymm A) part.parts
  rwa [part.parts_sum] at h

private lemma isSymmetric_multiset_prod {A : ℕ} (f : ℕ → MvPolynomial (Fin A) ℤ)
    (hf : ∀ k, (f k).IsSymmetric) (m : Multiset ℕ) :
    (m.map f).prod.IsSymmetric := by
  induction m using Multiset.induction_on with
  | empty => simp [IsSymmetric.one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (hf a).mul ih

private lemma isSymmetric_hsymmPart {A n : ℕ} (part : Nat.Partition n) :
    (hsymmPart (Fin A) ℤ part).IsSymmetric :=
  isSymmetric_multiset_prod (hsymm (Fin A) ℤ) (hsymm_isSymmetric (Fin A) ℤ) part.parts

/-! ### Part 2: Power-series identity relating `esymm` and `hsymm` -/

private lemma coeff_zero_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero]
  simp [PowerSeries.coeff_X]

private lemma coeff_succ_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.X : PowerSeries R) * PowerSeries.coeff j f)]
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hne
    simp [PowerSeries.coeff_X, hne]
  · intro h1
    exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

private lemma one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (r : R) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun m => r ^ m) = 1 := by
  ext k
  cases k with
  | zero =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_zero_X_mul]
    simp
  | succ k =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero k), pow_succ', sub_self]

private noncomputable def elemPS {A : ℕ} (s : Finset (Fin A)) :
    PowerSeries (MvPolynomial (Fin A) ℤ) :=
  ∏ j ∈ s, (1 - PowerSeries.C (X j) * PowerSeries.X)

private noncomputable def homPS {A : ℕ} (s : Finset (Fin A)) :
    PowerSeries (MvPolynomial (Fin A) ℤ) :=
  ∏ j ∈ s, PowerSeries.mk (fun m => (X j : MvPolynomial (Fin A) ℤ) ^ m)

private lemma elemPS_mul_homPS {A : ℕ} (s : Finset (Fin A)) :
    elemPS s * homPS s = 1 := by
  unfold elemPS homPS
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => one_sub_C_mul_X_mul_geom (X j)

private lemma coeff_elemPS {A : ℕ} (s : Finset (Fin A)) :
    ∀ k : ℕ, PowerSeries.coeff k (elemPS s) =
      (-1 : MvPolynomial (Fin A) ℤ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, X j := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    unfold elemPS
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k =>
      have hempty : Finset.powersetCard (k + 1) (∅ : Finset (Fin A)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [hempty]
  | insert a s ha ih =>
    intro k
    unfold elemPS
    rw [Finset.prod_insert ha]
    change PowerSeries.coeff k ((1 - PowerSeries.C (X a) * PowerSeries.X) * elemPS s) = _
    cases k with
    | zero =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_zero_X_mul,
        mul_zero, sub_zero, ih 0]
      simp
    | succ k =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_succ_X_mul,
        ih (k + 1), ih k, Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hterm : ∀ t ∈ s.powersetCard k,
              (∏ j ∈ insert a t, (X j : MvPolynomial (Fin A) ℤ)) = X a * ∏ j ∈ t, X j := by
            intro t ht
            have hnot : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
            exact Finset.prod_insert hnot
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_add, pow_succ]
          ring
        · intro t1 ht1 t2 ht2 heq
          have h1 : a ∉ t1 := fun h => ha ((Finset.mem_powersetCard.mp ht1).1 h)
          have h2 : a ∉ t2 := fun h => ha ((Finset.mem_powersetCard.mp ht2).1 h)
          have h := congrArg (fun u => Finset.erase u a) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

private lemma coeff_homPS {A : ℕ} (s : Finset (Fin A)) :
    ∀ k : ℕ, PowerSeries.coeff k (homPS s) =
      ∑ u ∈ Finset.univ.filter (fun u : Sym (Fin A) k => ∀ x ∈ u.1, x ∈ s),
        (u.1.map (X (R := ℤ))).prod := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    unfold homPS
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    cases k with
    | zero =>
      have hfilt : (Finset.univ.filter fun u : Sym (Fin A) 0 => ∀ x ∈ u.1, x ∈ (∅ : Finset (Fin A))) =
          {Sym.nil} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subtype.ext (Multiset.card_eq_zero.mp u.2)
        · rintro rfl x hx; simp at hx
      rw [if_pos rfl, hfilt, Finset.sum_singleton]
      simp
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_filter] at hu
      have hne : u.1 ≠ 0 := fun h => by have := u.2; rw [h] at this; simp at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      exact False.elim (Finset.notMem_empty x (hu.2 x hx))
  | insert a s ha ih =>
    intro k
    unfold homPS
    rw [Finset.prod_insert ha]
    change PowerSeries.coeff k (PowerSeries.mk (fun m => (X a : MvPolynomial (Fin A) ℤ) ^ m) * homPS s) = _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m j => PowerSeries.coeff m (PowerSeries.mk fun r => (X a : MvPolynomial (Fin A) ℤ) ^ r) *
        PowerSeries.coeff j (homPS s))]
    simp_rw [PowerSeries.coeff_mk, ih, Finset.mul_sum]
    -- Partition `u : Sym (Fin A) k` supported in `insert a s` by `m = u.1.count a`
    let S := Finset.univ.filter (fun u : Sym (Fin A) k => ∀ x ∈ u.1, x ∈ insert a s)
    let f : Sym (Fin A) k → MvPolynomial (Fin A) ℤ := fun u => (u.1.map (X (R := ℤ))).prod
    have hpart : ∑ u ∈ S, f u =
        ∑ m ∈ Finset.range (k + 1), ∑ u ∈ S.filter (fun u => u.1.count a = m), f u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Sym (Fin A) k => u.1.count a)]
      intro u _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      calc u.1.count a ≤ u.1.card := Multiset.count_le_card a u.1
        _ = k := u.2
    rw [hpart]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    let Tm := Finset.univ.filter (fun v : Sym (Fin A) (k - m) => ∀ x ∈ v.1, x ∈ s)
    let Um := S.filter (fun u => u.1.count a = m)
    refine Finset.sum_bij
      (fun v _ => (⟨Multiset.replicate m a + v.1, by simp [hmk]⟩ : Sym (Fin A) k))
      ?_ ?_ ?_ ?_
    · intro v hv
      have hv' : ∀ x ∈ v.1, x ∈ s := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hx with hx | hx
        · rw [Multiset.eq_of_mem_replicate hx]; exact Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem (hv' x hx)
      · have hnot : a ∉ v.1 := fun h => ha (hv' a h)
        change (Multiset.replicate m a + v.1).count a = m
        rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hnot, add_zero]
    · intro v1 _ v2 _ heq
      have h1 : Multiset.replicate m a + v1.1 = Multiset.replicate m a + v2.1 := congrArg Subtype.val heq
      exact Subtype.ext (add_left_cancel h1)
    · intro u hu
      have hS : ∀ x ∈ u.1, x ∈ insert a s := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hcnt : u.1.count a = m := (Finset.mem_filter.mp hu).2
      let v1 : Multiset (Fin A) := u.1.filter (· ≠ a)
      have hv1_add : Multiset.replicate m a + v1 = u.1 := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, v1, Multiset.count_filter, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          exact hcnt.symm
        · simp [v1, hxa, Ne.symm hxa]
      have hv1_card : v1.card = k - m := by
        have hc := congrArg Multiset.card hv1_add
        rw [Multiset.card_add, Multiset.card_replicate, u.2] at hc
        omega
      let v : Sym (Fin A) (k - m) := ⟨v1, hv1_card⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, Subtype.ext hv1_add⟩
      have hx' := Multiset.mem_filter.mp hx
      rcases Finset.mem_insert.mp (hS x hx'.1) with rfl | hxs
      · exact False.elim (hx'.2 rfl)
      · exact hxs
    · intro v _
      change (X a : MvPolynomial (Fin A) ℤ) ^ m * (v.1.map (X (R := ℤ))).prod =
        ((Multiset.replicate m a + v.1).map (X (R := ℤ))).prod
      rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]

private lemma sum_esymm_mul_hsymm_eq_zero (A k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin A) ℤ) ^ i * esymm (Fin A) ℤ i * hsymm (Fin A) ℤ (k - i) = 0 := by
  have h1 := congrArg (PowerSeries.coeff k) (elemPS_mul_homPS (Finset.univ : Finset (Fin A)))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k ≠ 0),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (elemPS (Finset.univ : Finset (Fin A))) *
        PowerSeries.coeff j (homPS (Finset.univ : Finset (Fin A))))] at h1
  refine (Eq.trans ?_ h1)
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_elemPS, coeff_homPS]
  have hfilt : (Finset.univ.filter fun u : Sym (Fin A) (k - i) =>
      ∀ x ∈ u.1, x ∈ (Finset.univ : Finset (Fin A))) = Finset.univ := by
    ext u; simp
  rw [hfilt]
  rfl

private lemma esymm_eq_sum_esymm_mul_hsymm (A k : ℕ) (hk : 1 ≤ k) :
    esymm (Fin A) ℤ k = ∑ i ∈ Finset.range k,
      C ((-1 : ℤ) ^ (k + i + 1)) * (esymm (Fin A) ℤ i * hsymm (Fin A) ℤ (k - i)) := by
  have h0 := sum_esymm_mul_hsymm_eq_zero A k hk
  rw [Finset.sum_range_succ, Nat.sub_self, hsymm_zero, mul_one] at h0
  have hneg : (-1 : MvPolynomial (Fin A) ℤ) ^ k * esymm (Fin A) ℤ k =
      -∑ i ∈ Finset.range k,
        (-1 : MvPolynomial (Fin A) ℤ) ^ i * esymm (Fin A) ℤ i * hsymm (Fin A) ℤ (k - i) :=
    eq_neg_of_add_eq_zero_right h0
  have hmul := congrArg (fun p => (-1 : MvPolynomial (Fin A) ℤ) ^ k * p) hneg
  rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib] at hmul
  rw [hmul]
  apply Finset.sum_congr rfl
  intro i _
  have hsign : (C ((-1 : ℤ) ^ (k + i + 1)) : MvPolynomial (Fin A) ℤ) =
      -((-1 : MvPolynomial (Fin A) ℤ) ^ k * (-1 : MvPolynomial (Fin A) ℤ) ^ i) := by
    rw [map_pow, map_neg, map_one, ← pow_add, pow_succ]
    ring
  rw [hsign]
  ring

/-! ### Part 3: Spanning in the `hsymmPart` basis at `A = n` -/

private noncomputable def hSpan (A k : ℕ) : Submodule ℤ (MvPolynomial (Fin A) ℤ) :=
  Submodule.span ℤ (Set.range (hsymmPart (Fin A) ℤ : Nat.Partition k → MvPolynomial (Fin A) ℤ))

private lemma hsymm_mem_hSpan (A k : ℕ) : hsymm (Fin A) ℤ k ∈ hSpan A k := by
  rw [← hsymmPart_indiscrete (Fin A) ℤ k]
  exact Submodule.subset_span ⟨Nat.Partition.indiscrete k, rfl⟩

private def partAdd {a b : ℕ} (μ : Nat.Partition a) (ν : Nat.Partition b) :
    Nat.Partition (a + b) where
  parts := μ.parts + ν.parts
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with h | h
    · exact μ.parts_pos h
    · exact ν.parts_pos h
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, ν.parts_sum]

private lemma hsymmPart_partAdd {A a b : ℕ} (μ : Nat.Partition a) (ν : Nat.Partition b) :
    hsymmPart (Fin A) ℤ (partAdd μ ν) = hsymmPart (Fin A) ℤ μ * hsymmPart (Fin A) ℤ ν := by
  simp [hsymmPart, partAdd]

private lemma mul_mem_hSpan {A a b : ℕ} {p q : MvPolynomial (Fin A) ℤ}
    (hp : p ∈ hSpan A a) (hq : q ∈ hSpan A b) : p * q ∈ hSpan A (a + b) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨μ, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨ν, rfl⟩
      rw [← hsymmPart_partAdd]
      exact Submodule.subset_span ⟨partAdd μ ν, rfl⟩
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma esymm_mem_hSpan (A : ℕ) : ∀ k : ℕ, esymm (Fin A) ℤ k ∈ hSpan A k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [esymm_zero, ← hsymm_zero (Fin A) ℤ]
      exact hsymm_mem_hSpan A 0
    | succ k =>
      rw [esymm_eq_sum_esymm_mul_hsymm A (k + 1) (Nat.succ_pos k)]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have h1 : esymm (Fin A) ℤ i ∈ hSpan A i := ih i hik
      have h2 : hsymm (Fin A) ℤ (k + 1 - i) ∈ hSpan A (k + 1 - i) := hsymm_mem_hSpan A _
      have hmul : esymm (Fin A) ℤ i * hsymm (Fin A) ℤ (k + 1 - i) ∈ hSpan A (i + (k + 1 - i)) :=
        mul_mem_hSpan h1 h2
      have hadd : i + (k + 1 - i) = k + 1 := by omega
      rw [hadd] at hmul
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hmul

private lemma multiset_prod_esymm_mem_hSpan (A : ℕ) (m : Multiset ℕ) :
    (m.map (esymm (Fin A) ℤ)).prod ∈ hSpan A m.sum := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    rw [← hsymm_zero (Fin A) ℤ]
    exact hsymm_mem_hSpan A 0
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact mul_mem_hSpan (esymm_mem_hSpan A a) ih

private lemma msymm_mem_hSpan (n : ℕ) (shape : Nat.Partition n) :
    msymm (Fin n) ℤ shape ∈ hSpan n n := by
  classical
  have hsym : msymm (Fin n) ℤ shape ∈ symmetricSubalgebra (Fin n) ℤ :=
    msymm_isSymmetric (Fin n) ℤ shape
  obtain ⟨q, hq⟩ := (esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).surjective ⟨_, hsym⟩
  have hval : msymm (Fin n) ℤ shape =
      aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) q := by
    have := congrArg Subtype.val hq
    simpa [esymmAlgEquiv_apply, esymmAlgHom_apply] using this.symm
  -- Extract degree-n homogeneous component to keep only weighted-degree-n monomials of q
  have hcomp := congrArg (homogeneousComponent n) hval
  rw [homogeneousComponent_eq_self (isHomogeneous_msymm shape)] at hcomp
  rw [hcomp, q.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  let m : Multiset ℕ := ∑ i ∈ t.support, Multiset.replicate (t i) (i.val + 1)
  have hprod_eq : (t.prod fun i k => esymm (Fin n) ℤ (i.val + 1) ^ k) =
      (m.map (esymm (Fin n) ℤ)).prod := by
    unfold Finsupp.prod
    dsimp only [m]
    induction t.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, ih]
  rw [hprod_eq, ← smul_eq_C_mul, map_smul]
  have hhom : (m.map (esymm (Fin n) ℤ)).prod.IsHomogeneous m.sum :=
    isHomogeneous_multiset_prod (esymm (Fin n) ℤ) (isHomogeneous_esymm n) m
  rw [homogeneousComponent_of_mem hhom]
  split_ifs with hdeg
  · have hmem := multiset_prod_esymm_mem_hSpan n m
    rw [← hdeg] at hmem
    exact Submodule.smul_mem _ _ hmem
  · rw [smul_zero]
    exact Submodule.zero_mem _

/-! ### Part 4: Restriction homomorphism and stability across all `A : ℕ` -/

private noncomputable def proj {B A : ℕ} (_h : A ≤ B) :
    MvPolynomial (Fin B) ℤ →ₐ[ℤ] MvPolynomial (Fin A) ℤ :=
  aeval fun i : Fin B => if hi : i.val < A then X ⟨i.val, hi⟩ else 0

private lemma ofSym_map_injective {n : ℕ} {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (hf : Function.Injective f) (s : Sym σ n) :
    Nat.Partition.ofSym (s.map f) = Nat.Partition.ofSym s := by
  simp only [Nat.Partition.ofSym, Sym.val_eq_coe, Sym.coe_map, Nat.Partition.mk.injEq]
  rw [Multiset.dedup_map_of_injective hf]
  simp only [Multiset.map_map, Function.comp_apply]
  congr
  funext i
  rw [← Multiset.count_map_eq_count' f _ hf]

private lemma proj_sym_prod_of_mem {B A k : ℕ} (h : A ≤ B) (v : Sym (Fin A) k) :
    proj h (((v.map (Fin.castLE h)).1.map (X (R := ℤ))).prod) =
      (v.1.map (X (R := ℤ))).prod := by
  rw [Sym.val_eq_coe, Sym.coe_map, Multiset.map_map, ← Multiset.prod_hom, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp [proj, Fin.castLE, x.isLt]

private lemma proj_sym_prod_eq_zero {B A k : ℕ} (h : A ≤ B) (u : Sym (Fin B) k)
    (hnot : ∃ x ∈ u.1, A ≤ x.val) :
    proj h ((u.1.map (X (R := ℤ))).prod) = 0 := by
  obtain ⟨x, hx, hxA⟩ := hnot
  rw [← Multiset.prod_hom, Multiset.map_map]
  apply Multiset.prod_eq_zero
  refine Multiset.mem_map.mpr ⟨x, hx, ?_⟩
  simp [proj, not_lt.mpr hxA]

private lemma proj_hsymm {B A : ℕ} (h : A ≤ B) (k : ℕ) :
    proj h (hsymm (Fin B) ℤ k) = hsymm (Fin A) ℤ k := by
  classical
  unfold hsymm
  rw [map_sum]
  let S := Finset.univ.filter (fun u : Sym (Fin B) k => ∀ x ∈ u.1, x.val < A)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · symm
    refine Finset.sum_bij (fun v _ => v.map (Fin.castLE h)) ?_ ?_ ?_ ?_
    · intro v _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      rw [Sym.val_eq_coe, Sym.coe_map] at hx
      rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.isLt
    · intro v1 _ v2 _ heq
      have h1 := congrArg Subtype.val heq
      rw [Sym.val_eq_coe, Sym.coe_map, Sym.val_eq_coe, Sym.coe_map] at h1
      exact Subtype.ext (Multiset.map_injective (Fin.castLE_injective h) h1)
    · intro u hu
      rw [Finset.mem_filter] at hu
      let m : Multiset (Fin A) := u.1.pmap (fun (x : Fin B) (hx : x.val < A) => ⟨x.val, hx⟩) hu.2
      have hm_card : m.card = k := by simp [m]
      refine ⟨⟨m, hm_card⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      change m.map (Fin.castLE h) = u.1
      simp [m, Multiset.map_pmap, Multiset.pmap_eq_map]
    · intro v _
      exact (proj_sym_prod_of_mem h v).symm
  · intro u _ hu
    rw [Finset.mem_filter] at hu
    push Not at hu
    exact proj_sym_prod_eq_zero h u (hu (Finset.mem_univ u))

private lemma proj_hsymmPart {B A n : ℕ} (h : A ≤ B) (part : Nat.Partition n) :
    proj h (hsymmPart (Fin B) ℤ part) = hsymmPart (Fin A) ℤ part := by
  unfold hsymmPart
  rw [← Multiset.prod_hom, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro k _
  exact proj_hsymm h k

private lemma proj_msymm {B A n : ℕ} (h : A ≤ B) (shape : Nat.Partition n) :
    proj h (msymm (Fin B) ℤ shape) = msymm (Fin A) ℤ shape := by
  classical
  unfold msymm
  rw [map_sum]
  let S := Finset.univ.filter (fun u : {a : Sym (Fin B) n // Nat.Partition.ofSym a = shape} =>
    ∀ x ∈ u.1.1, x.val < A)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · symm
    refine Finset.sum_bij
      (fun v _ => (⟨v.1.map (Fin.castLE h), by rw [ofSym_map_injective (Fin.castLE_injective h), v.2]⟩))
      ?_ ?_ ?_ ?_
    · intro v _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      rw [Sym.val_eq_coe, Sym.coe_map] at hx
      rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.isLt
    · intro v1 _ v2 _ heq
      have h1 := congrArg (fun z => z.1.1) heq
      rw [Sym.val_eq_coe, Sym.coe_map, Sym.val_eq_coe, Sym.coe_map] at h1
      exact Subtype.ext (Subtype.ext (Multiset.map_injective (Fin.castLE_injective h) h1))
    · intro u hu
      rw [Finset.mem_filter] at hu
      let m : Multiset (Fin A) := u.1.1.pmap (fun (x : Fin B) (hx : x.val < A) => ⟨x.val, hx⟩) hu.2
      have hm_card : m.card = n := by simp [m]
      let v : Sym (Fin A) n := ⟨m, hm_card⟩
      have hmap : v.map (Fin.castLE h) = u.1 := by
        apply Subtype.ext
        change m.map (Fin.castLE h) = u.1.1
        simp [m, Multiset.map_pmap, Multiset.pmap_eq_map]
      have hshape : Nat.Partition.ofSym v = shape := by
        rw [← ofSym_map_injective (Fin.castLE_injective h) v, hmap, u.2]
      exact ⟨⟨v, hshape⟩, Finset.mem_univ _, Subtype.ext hmap⟩
    · intro v _
      exact (proj_sym_prod_of_mem h v.1).symm
  · intro u _ hu
    rw [Finset.mem_filter] at hu
    push Not at hu
    exact proj_sym_prod_eq_zero h u.1 (hu (Finset.mem_univ u))

private lemma proj_coeff_eq {B A : ℕ} (h : A ≤ B) (P : MvPolynomial (Fin B) ℤ) (d₀ : Fin A →₀ ℕ) :
    coeff d₀ (proj h P) = coeff (d₀.mapDomain (Fin.castLE h)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [proj, aeval_monomial, algebraMap_eq]
    by_cases hsupp : ∀ i ∈ m.support, i.val < A
    · let m₀ : Fin A →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin A => m (Fin.castLE h j))
      have hm_eq : m₀.mapDomain (Fin.castLE h) = m := by
        ext i
        by_cases hi : i.val < A
        · have heq : i = Fin.castLE h ⟨i.val, hi⟩ := rfl
          rw [heq, Finsupp.mapDomain_apply (Fin.castLE_injective h)]
          rfl
        · have hmi : m i = 0 := by
            by_contra hne
            exact hi (hsupp i (Finsupp.mem_support_iff.mpr hne))
          rw [hmi]
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩
          exact hi (by rw [← hj]; exact j.isLt)
      have hprod : (m.prod fun i k => (if hi : i.val < A then (X ⟨i.val, hi⟩ : MvPolynomial (Fin A) ℤ) else 0) ^ k) =
          monomial m₀ 1 := by
        rw [← hm_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp only [Fin.castLE, Fin.is_lt, ↓reduceDIte]
        rw [monomial_eq, map_one, one_mul]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
      have hiff : m₀ = d₀ ↔ m = d₀.mapDomain (Fin.castLE h) := by
        rw [← hm_eq]
        exact ⟨fun he => by rw [he], fun he => Finsupp.mapDomain_injective (Fin.castLE_injective h) he⟩
      by_cases hmd : m₀ = d₀
      · rw [if_pos hmd, if_pos (hiff.mp hmd)]
      · rw [if_neg hmd, if_neg (mt hiff.mpr hmd)]
    · push Not at hsupp
      obtain ⟨i, hi, hiA⟩ := hsupp
      have hprod0 : (m.prod fun j k =>
          (if hj : j.val < A then (X ⟨j.val, hj⟩ : MvPolynomial (Fin A) ℤ) else 0) ^ k) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero hi
        dsimp only
        rw [dif_neg (not_lt.mpr hiA), zero_pow (Finsupp.mem_support_iff.mp hi)]
      have hne : m ≠ d₀.mapDomain (Fin.castLE h) := by
        intro heq
        have h1 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
        rw [heq, Finsupp.mapDomain_of_notMem_range] at h1
        · exact h1 rfl
        · rintro ⟨j, hj⟩
          have hlt := j.isLt
          have hval : j.val = i.val := congrArg Fin.val hj
          omega
      rw [hprod0, mul_zero, coeff_zero, coeff_monomial, if_neg hne]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]

private lemma exists_perm_maps_to_lt {A n : ℕ} (h : n ≤ A) (S : Finset (Fin A)) (hS : S.card ≤ n) :
    ∃ e : Equiv.Perm (Fin A), ∀ i ∈ S, (e i).val < n := by
  classical
  let T : Finset (Fin A) := Finset.univ.filter (fun j : Fin A => j.val < n)
  have hTcard : T.card = n := by
    have hbij : T = Finset.univ.image (Fin.castLE h) := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective h), Finset.card_univ, Fintype.card_fin]
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (hS.trans_eq hTcard.symm)
  let e1 : {x // x ∈ S} ≃ {x // x ∈ T'} := Fintype.equivOfCardEq (by simp [hT'card])
  let e2 : {x // x ∈ Sᶜ} ≃ {x // x ∈ T'ᶜ} := Fintype.equivOfCardEq (by simp [hT'card])
  let e : Equiv.Perm (Fin A) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr e1 (by simpa [Finset.mem_compl] using e2)).trans
        (Equiv.sumCompl (· ∈ T')))
  refine ⟨e, fun i hi => ?_⟩
  have hmem : e i ∈ T' := by
    dsimp only [e]
    rw [Equiv.trans_apply, Equiv.trans_apply]
    have hsum : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inl ⟨i, hi⟩ := by
      apply (Equiv.sumCompl (· ∈ S)).injective
      simp
    rw [hsum]
    simp
  exact (Finset.mem_filter.mp (hT'sub hmem)).2

private lemma eq_zero_of_proj_eq_zero {A n : ℕ} (h : n ≤ A) {P : MvPolynomial (Fin A) ℤ}
    (hsym : P.IsSymmetric) (hhom : P.IsHomogeneous n) (hproj : proj h P = 0) : P = 0 := by
  ext d
  rw [coeff_zero]
  by_cases hd : coeff d P = 0
  · exact hd
  · have hdeg : d.sum (fun _ k => k) = n := by
      simpa [Finsupp.weight_apply] using hhom hd
    have hcard : d.support.card ≤ n := by
      rw [← hdeg]
      unfold Finsupp.sum
      calc d.support.card = ∑ _i ∈ d.support, 1 := by simp
        _ ≤ ∑ i ∈ d.support, d i :=
            Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    obtain ⟨e, he⟩ := exists_perm_maps_to_lt h d.support hcard
    let d' : Fin A →₀ ℕ := d.mapDomain e
    have hcoeff_eq : coeff d P = coeff d' P := by
      have hr := coeff_rename_mapDomain e e.injective P d
      rw [hsym e] at hr
      exact hr.symm
    let d₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin n => d' (Fin.castLE h j))
    have hd'_eq : d₀.mapDomain (Fin.castLE h) = d' := by
      ext j
      by_cases hj : j.val < n
      · have hje : j = Fin.castLE h ⟨j.val, hj⟩ := rfl
        rw [hje, Finsupp.mapDomain_apply (Fin.castLE_injective h)]
        rfl
      · rw [Finsupp.mapDomain_of_notMem_range]
        · symm
          dsimp only [d']
          rw [Finsupp.mapDomain_equiv_apply]
          by_contra hne
          have hlt := he (e.symm j) (Finsupp.mem_support_iff.mpr hne)
          rw [Equiv.apply_symm_apply] at hlt
          exact hj hlt
        · rintro ⟨x, hx⟩
          exact hj (by rw [← hx]; exact x.isLt)
    rw [hcoeff_eq, ← hd'_eq, ← proj_coeff_eq h P d₀, hproj, coeff_zero]

theorem h2_proof : OMA.R_arxiv_2605_20131_R1.H2 := by
  intro n shape
  have hmem : msymm (Fin n) ℤ shape ∈ hSpan n n := msymm_mem_hSpan n shape
  rw [hSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨weights, hweights⟩ := hmem
  refine ⟨weights, fun A => ?_⟩
  have hbase : msymm (Fin n) ℤ shape =
      weights.sum (fun part c => C c * hsymmPart (Fin n) ℤ part) := by
    rw [← hweights]
    refine Finsupp.sum_congr fun part _ => ?_
    rw [smul_eq_C_mul]
  rcases le_or_gt A n with hAn | hnA
  · have hp := congrArg (proj hAn) hbase
    rw [proj_msymm hAn shape, map_finsuppSum] at hp
    rw [hp]
    refine Finsupp.sum_congr fun part _ => ?_
    rw [map_mul, proj, aeval_C, algebraMap_eq]
    exact congrArg (C (weights part) * ·) (proj_hsymmPart hAn part)
  · have hle : n ≤ A := hnA.le
    let P : MvPolynomial (Fin A) ℤ :=
      msymm (Fin A) ℤ shape - weights.sum (fun part c => C c * hsymmPart (Fin A) ℤ part)
    suffices hP : P = 0 from sub_eq_zero.mp hP
    apply eq_zero_of_proj_eq_zero hle
    · refine (msymm_isSymmetric (Fin A) ℤ shape).sub ?_
      change (∑ part ∈ weights.support, C (weights part) * hsymmPart (Fin A) ℤ part).IsSymmetric
      induction weights.support using Finset.induction_on with
      | empty => simp [IsSymmetric.zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((IsSymmetric.C _).mul (isSymmetric_hsymmPart a)).add ih
    · refine (isHomogeneous_msymm shape).sub ?_
      change (∑ part ∈ weights.support, C (weights part) * hsymmPart (Fin A) ℤ part).IsHomogeneous n
      refine IsHomogeneous.sum _ _ _ fun part _ => ?_
      have h := (isHomogeneous_C (Fin A) (weights part)).mul (isHomogeneous_hsymmPart part)
      rwa [zero_add] at h
    · dsimp only [P]
      rw [map_sub, proj_msymm hle shape, map_finsuppSum]
      have hrhs : weights.sum (fun part c => proj hle (C c * hsymmPart (Fin A) ℤ part)) =
          weights.sum (fun part c => C c * hsymmPart (Fin n) ℤ part) := by
        refine Finsupp.sum_congr fun part _ => ?_
        rw [map_mul, proj_hsymmPart hle part]
        simp [proj]
      rw [hrhs, hbase, sub_self]

end Arxiv260520131H2

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H2 :=
  Arxiv260520131H2.h2_proof
