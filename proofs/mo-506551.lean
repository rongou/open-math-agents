import OMAStatements.S_mo_506551

open OMA.S_mo_506551
open Finset.HasAntidiagonal

namespace OMA.P_mo_506551

/-! ## Section 1: Quasi-homogeneity and positive integrality of `invPoly` and `kdvPoly` -/

section Section1

/-- Weight of a monomial `d : ℕ →₀ ℕ` where `X k` (representing `q^{(k)}`) has weight `k + 2`. -/
def kdvWeight (d : ℕ →₀ ℕ) : ℕ :=
  d.sum fun k v => v * (k + 2)

/-- A polynomial `p : MvPolynomial ℕ ℤ` is quasi-homogeneous of weight `w` if every monomial in
its support has `kdvWeight d = w`. -/
def IsKdVQuasiHomog (w : ℕ) (p : MvPolynomial ℕ ℤ) : Prop :=
  ∀ d ∈ p.support, kdvWeight d = w

lemma kdvWeight_zero : kdvWeight 0 = 0 := by
  simp [kdvWeight]

lemma kdvWeight_single (k n : ℕ) : kdvWeight (Finsupp.single k n) = n * (k + 2) := by
  simp [kdvWeight]

lemma kdvWeight_add (d₁ d₂ : ℕ →₀ ℕ) : kdvWeight (d₁ + d₂) = kdvWeight d₁ + kdvWeight d₂ := by
  unfold kdvWeight
  rw [Finsupp.sum_add_index']
  · intro k; simp
  · intro k a b; ring

lemma isKdVQuasiHomog_zero (w : ℕ) : IsKdVQuasiHomog w 0 := by
  intro d hd; simp at hd

lemma isKdVQuasiHomog_X (k : ℕ) : IsKdVQuasiHomog (k + 2) (MvPolynomial.X k : MvPolynomial ℕ ℤ) := by
  intro d hd
  rw [MvPolynomial.support_X] at hd
  simp only [Finset.mem_singleton] at hd
  subst hd
  simp [kdvWeight_single]

lemma isKdVQuasiHomog_add {w : ℕ} {p q : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) (hq : IsKdVQuasiHomog w q) :
    IsKdVQuasiHomog w (p + q) := by
  intro d hd
  have h := MvPolynomial.support_add hd
  rcases Finset.mem_union.mp h with h1 | h2
  · exact hp d h1
  · exact hq d h2

lemma isKdVQuasiHomog_neg {w : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) : IsKdVQuasiHomog w (-p) := by
  intro d hd
  rw [MvPolynomial.support_neg] at hd
  exact hp d hd

lemma isKdVQuasiHomog_sub {w : ℕ} {p q : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) (hq : IsKdVQuasiHomog w q) :
    IsKdVQuasiHomog w (p - q) := by
  rw [sub_eq_add_neg]
  exact isKdVQuasiHomog_add hp (isKdVQuasiHomog_neg hq)

lemma isKdVQuasiHomog_smul {w : ℕ} (c : ℤ) {p : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) : IsKdVQuasiHomog w (c • p) := by
  intro d hd
  exact hp d (MvPolynomial.support_smul hd)

lemma isKdVQuasiHomog_sum {ι : Type*} {w : ℕ} (s : Finset ι) (f : ι → MvPolynomial ℕ ℤ)
    (hf : ∀ i ∈ s, IsKdVQuasiHomog w (f i)) :
    IsKdVQuasiHomog w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isKdVQuasiHomog_zero w
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isKdVQuasiHomog_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isKdVQuasiHomog_mul {w₁ w₂ : ℕ} {p q : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w₁ p) (hq : IsKdVQuasiHomog w₂ q) :
    IsKdVQuasiHomog (w₁ + w₂) (p * q) := by
  intro d hd
  have h := MvPolynomial.support_mul p q hd
  rw [Finset.mem_add] at h
  rcases h with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [kdvWeight_add, hp d₁ hd₁, hq d₂ hd₂]

lemma isKdVQuasiHomog_monomial {w : ℕ} {d : ℕ →₀ ℕ} {c : ℤ} (hw : kdvWeight d = w) :
    IsKdVQuasiHomog w (MvPolynomial.monomial d c) := by
  intro d' hd'
  have h : d' ∈ ({d} : Finset (ℕ →₀ ℕ)) := MvPolynomial.support_monomial_subset hd'
  simp only [Finset.mem_singleton] at h
  subst h
  exact hw

lemma isKdVQuasiHomog_pderiv_mul_X {w : ℕ} {p : MvPolynomial ℕ ℤ} (k : ℕ)
    (hp : IsKdVQuasiHomog w p) :
    IsKdVQuasiHomog (w + 1) (MvPolynomial.pderiv k p * MvPolynomial.X (k + 1)) := by
  intro d hd
  have hmul := MvPolynomial.support_mul (MvPolynomial.pderiv k p) (MvPolynomial.X (k + 1)) hd
  rw [Finset.mem_add] at hmul
  rcases hmul with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [MvPolynomial.support_X] at hd₂
  simp only [Finset.mem_singleton] at hd₂
  subst hd₂
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd₁
  have hmem : d₁ + Finsupp.single k 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hd₁
    simp [h0]
  have hw := hp (d₁ + Finsupp.single k 1) hmem
  rw [kdvWeight_add, kdvWeight_single] at hw ⊢
  omega

lemma isKdVQuasiHomog_diffPoly {w : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) : IsKdVQuasiHomog (w + 1) (diffPoly p) := by
  unfold diffPoly
  exact isKdVQuasiHomog_sum p.vars _ fun k _ => isKdVQuasiHomog_pderiv_mul_X k hp

lemma isKdVQuasiHomog_riccatiPoly : ∀ n : ℕ, 1 ≤ n → IsKdVQuasiHomog (n + 1) (riccatiPoly n)
  | 0, h => by omega
  | 1, _ => by
      simpa [riccatiPoly] using isKdVQuasiHomog_X 0
  | n + 2, _ => by
      rw [riccatiPoly]
      refine isKdVQuasiHomog_sub ?_ ?_
      · exact isKdVQuasiHomog_diffPoly (isKdVQuasiHomog_riccatiPoly (n + 1) (by omega))
      · refine isKdVQuasiHomog_sum Finset.univ _ fun j _ => ?_
        have h1 := isKdVQuasiHomog_riccatiPoly (j.1 + 1) (by omega)
        have h2 := isKdVQuasiHomog_riccatiPoly (n - j.1) (by omega)
        have hmul := isKdVQuasiHomog_mul h1 h2
        have heq : (j.1 + 1 + 1) + (n - j.1 + 1) = n + 2 + 1 := by omega
        rwa [heq] at hmul
termination_by n => n

lemma isKdVQuasiHomog_kdvPoly (m : ℕ) : IsKdVQuasiHomog (2 * m + 2) (kdvPoly m) := by
  unfold kdvPoly
  exact isKdVQuasiHomog_smul _ (isKdVQuasiHomog_riccatiPoly (2 * m + 1) (by omega))

lemma aeval_scale_of_isKdVQuasiHomog {R : Type*} [CommRing R] {w : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) (t : R) (a : ℕ → R) :
    MvPolynomial.aeval (fun k => t ^ (k + 2) * a k) p = t ^ w * MvPolynomial.aeval a p := by
  rw [MvPolynomial.as_sum p, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [MvPolynomial.aeval_monomial, eq_intCast]
  have hprod : (d.prod fun k v => (t ^ (k + 2) * a k) ^ v) =
      t ^ kdvWeight d * d.prod fun k v => (a k) ^ v := by
    unfold Finsupp.prod kdvWeight
    have h1 : ∀ k ∈ d.support, (t ^ (k + 2) * a k) ^ d k = t ^ (d k * (k + 2)) * a k ^ d k := by
      intro k _
      rw [mul_pow, ← pow_mul, mul_comm (k + 2) (d k)]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, hp d hd]
  ring

lemma kdvPoly_quasiHomog (m : ℕ) (t : ℤ) (a : ℕ → ℤ) :
    MvPolynomial.aeval (fun k => t ^ (k + 2) * a k) (kdvPoly m) =
      t ^ (2 * m + 2) * MvPolynomial.aeval a (kdvPoly m) :=
  aeval_scale_of_isKdVQuasiHomog (isKdVQuasiHomog_kdvPoly m) t a

lemma diffPoly_eq_sum_of_subset (p : MvPolynomial ℕ ℤ) (s : Finset ℕ) (hs : p.vars ⊆ s) :
    diffPoly p = ∑ k ∈ s, MvPolynomial.pderiv k p * MvPolynomial.X (k + 1) := by
  unfold diffPoly
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hk, zero_mul]

lemma diffPoly_add (p q : MvPolynomial ℕ ℤ) : diffPoly (p + q) = diffPoly p + diffPoly q := by
  classical
  have hsub : (p + q).vars ⊆ p.vars ∪ q.vars := MvPolynomial.vars_add_subset p q
  rw [diffPoly_eq_sum_of_subset (p + q) (p.vars ∪ q.vars) hsub,
    diffPoly_eq_sum_of_subset p (p.vars ∪ q.vars) Finset.subset_union_left,
    diffPoly_eq_sum_of_subset q (p.vars ∪ q.vars) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, add_mul]

lemma diffPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ ℤ) :
    diffPoly (∑ i ∈ s, f i) = ∑ i ∈ s, diffPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffPoly]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, diffPoly_add, ih, Finset.sum_insert ha]

/-- Key Euler-type identity for the singular potential `q(x) = γ / x^2`:
when `a (k + 1) = -(k + 2) * a k`, evaluating `diffPoly p` at `a` multiplies `aeval a p` by `-w`. -/
lemma aeval_diffPoly_of_isKdVQuasiHomog {K : Type*} [CommRing K] {w : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : IsKdVQuasiHomog w p) (a : ℕ → K)
    (ha : ∀ k, a (k + 1) = -((k + 2 : ℕ) : K) * a k) :
    MvPolynomial.aeval a (diffPoly p) = -((w : ℕ) : K) * MvPolynomial.aeval a p := by
  rw [MvPolynomial.as_sum p, diffPoly_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hp d hd
  have hsub : (MvPolynomial.monomial d (MvPolynomial.coeff d p)).vars ⊆ d.support := by
    intro k hk
    have h1 := MvPolynomial.vars_monomial (s := d) (MvPolynomial.mem_support_iff.mp hd)
    rwa [h1] at hk
  rw [diffPoly_eq_sum_of_subset _ d.support hsub, map_sum]
  have hterm : ∀ k ∈ d.support,
      MvPolynomial.aeval a
        (MvPolynomial.pderiv k (MvPolynomial.monomial d (MvPolynomial.coeff d p)) *
          MvPolynomial.X (k + 1)) =
      -((d k * (k + 2) : ℕ) : K) *
        MvPolynomial.aeval a (MvPolynomial.monomial d (MvPolynomial.coeff d p)) := by
    intro k hk
    rw [map_mul, MvPolynomial.aeval_X, ha k, MvPolynomial.pderiv_monomial]
    simp only [MvPolynomial.aeval_monomial, eq_intCast]
    have hdk : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
    have hprod :
        ((d - Finsupp.single k 1).prod fun j v => a j ^ v) * a k =
          d.prod fun j v => a j ^ v := by
      have hdecomp : d = (d - Finsupp.single k 1) + Finsupp.single k 1 := by
        ext j
        by_cases hjk : j = k
        · subst hjk
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hjk]
      conv_rhs => rw [hdecomp]
      rw [Finsupp.prod_add_index']
      · simp
      · intro j; exact pow_zero _
      · intro j b₁ b₂; exact pow_add _ _ _
    push_cast
    calc
      (((MvPolynomial.coeff d p : ℤ) : K) * (d k : K)) *
          ((d - Finsupp.single k 1).prod fun j v => a j ^ v) *
          (-((k : K) + 2) * a k)
        = -((d k : K) * ((k : K) + 2)) *
            (((MvPolynomial.coeff d p : ℤ) : K) *
              (((d - Finsupp.single k 1).prod fun j v => a j ^ v) * a k)) := by ring
      _ = -((d k : K) * ((k : K) + 2)) *
            (((MvPolynomial.coeff d p : ℤ) : K) * (d.prod fun j v => a j ^ v)) := by rw [hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : (∑ k ∈ d.support, -((d k * (k + 2) : ℕ) : K)) = -((w : ℕ) : K) := by
    rw [Finset.sum_neg_distrib, ← hw]
    unfold kdvWeight Finsupp.sum
    push_cast
    rfl
  rw [hsum]

/-- Quasi-homogeneity of `invPoly m`. -/
lemma invPoly_quasiHomog (m : ℕ) (t : ℚ) (a : ℕ → ℚ) :
    MvPolynomial.aeval (fun j => t ^ (j + 1) * a j) (invPoly m) =
      t ^ (m + 1) * MvPolynomial.aeval a (invPoly m) := by
  unfold invPoly
  simp only [map_smul, map_sum, map_prod, MvPolynomial.aeval_X, smul_eq_mul]
  calc
    (2 * (2 * (m : ℚ) + 1))⁻¹ *
        ∑ k ∈ Finset.Icc 2 (m + 1),
          ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ) *
            ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
              (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
              ∏ i : Fin k, (t ^ (c i + 1) * a (c i))
      = (2 * (2 * (m : ℚ) + 1))⁻¹ *
          ∑ k ∈ Finset.Icc 2 (m + 1),
            t ^ (m + 1) * (((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ) *
              ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
                (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
                ∏ i : Fin k, a (c i)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hinner :
              ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
                (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
                ∏ i : Fin k, (t ^ (c i + 1) * a (c i)) =
              t ^ (m + 1) *
                ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
                  (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
                  ∏ i : Fin k, a (c i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hsum : (∑ i : Fin k, (c i + 1)) = m + 1 := (Finset.mem_filter.mp hc).2
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
          rw [hinner, mul_left_comm]
    _ = t ^ (m + 1) *
          ((2 * (2 * (m : ℚ) + 1))⁻¹ *
            ∑ k ∈ Finset.Icc 2 (m + 1),
              ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ) *
                ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
                  (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
                  ∏ i : Fin k, a (c i)) := by
          rw [← Finset.mul_sum, mul_left_comm]

/-- Monomial vector associated to a composition `c : Fin k → ℕ`. -/
noncomputable def compMonomial {k : ℕ} (c : Fin k → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin k, Finsupp.single (c i) 1

lemma prod_X_eq_monomial {k : ℕ} (c : Fin k → ℕ) :
    (∏ i : Fin k, (MvPolynomial.X (c i) : MvPolynomial ℕ ℚ)) =
      MvPolynomial.monomial (compMonomial c) 1 := by
  unfold compMonomial
  have h : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (MvPolynomial.X (c i) : MvPolynomial ℕ ℚ)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) 1) 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul, one_mul]
  exact h Finset.univ

lemma compMonomial_sum_one {k : ℕ} (c : Fin k → ℕ) :
    (compMonomial c).sum (fun _ v => v) = k := by
  unfold compMonomial
  have h : ∀ s : Finset (Fin k),
      (∑ i ∈ s, Finsupp.single (c i) 1).sum (fun _ v => v) = s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp [ih, Finset.card_insert_of_notMem ha, add_comm]
  simpa using h Finset.univ

lemma compMonomial_weight {k : ℕ} (c : Fin k → ℕ) :
    (compMonomial c).sum (fun j v => v * (j + 1)) = ∑ i : Fin k, (c i + 1) := by
  unfold compMonomial
  have h : ∀ s : Finset (Fin k),
      (∑ i ∈ s, Finsupp.single (c i) 1).sum (fun j v => v * (j + 1)) =
        ∑ i ∈ s, (c i + 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
          Finset.sum_insert ha, ih]
        simp
  exact h Finset.univ

lemma compMonomial_apply {k : ℕ} (c : Fin k → ℕ) (j : ℕ) :
    compMonomial c j = (Finset.univ.filter fun i : Fin k => c i = j).card := by
  unfold compMonomial
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.single_apply]

/-- Set of ordered `k`-tuples with multiplicity vector `d` (restricted to entries `≤ m`). -/
noncomputable def compSet (m k : ℕ) (d : ℕ →₀ ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter fun c => compMonomial c = d

/-- Double counting `(c, i)` with `c ∈ compSet m (k + 1) d` and `c i = j`:
`d j * |compSet m (k + 1) d| = (k + 1) * |compSet m k (d - single j 1)|`. -/
lemma double_count_compSet (m k : ℕ) (d : ℕ →₀ ℕ) (j : ℕ) (hj : j ≤ m) (hdj : 1 ≤ d j) :
    d j * (compSet m (k + 1) d).card =
      (k + 1) * (compSet m k (d - Finsupp.single j 1)).card := by
  classical
  let P : Finset ((Fin (k + 1) → ℕ) × Fin (k + 1)) :=
    (compSet m (k + 1) d ×ˢ (Finset.univ : Finset (Fin (k + 1)))).filter fun p => p.1 p.2 = j
  -- Count P by first coordinate
  have h1 : P.card = d j * (compSet m (k + 1) d).card := by
    have hcard : P.card =
        ∑ c ∈ compSet m (k + 1) d, (Finset.univ.filter fun i : Fin (k + 1) => c i = j).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_filter]
    rw [hcard]
    have hconst : ∀ c ∈ compSet m (k + 1) d,
        (Finset.univ.filter fun i : Fin (k + 1) => c i = j).card = d j := by
      intro c hc
      have hcm := (Finset.mem_filter.mp hc).2
      rw [← compMonomial_apply, hcm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count P by second coordinate via bijection with compSet m k (d - single j 1)
  have h2 : P.card = (k + 1) * (compSet m k (d - Finsupp.single j 1)).card := by
    let Q := (Finset.univ : Finset (Fin (k + 1))) ×ˢ compSet m k (d - Finsupp.single j 1)
    have hQcard : Q.card = (k + 1) * (compSet m k (d - Finsupp.single j 1)).card := by
      simp [Q]
    rw [← hQcard]
    refine Finset.card_bij
      (fun p _ => (p.2, fun r : Fin k => p.1 (p.2.succAbove r)))
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun q hq => ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hp', hval⟩
      rcases Finset.mem_product.mp hp' with ⟨hc, _⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_pi, hcm⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [Fintype.mem_piFinset] at hc_pi ⊢
        intro r
        exact hc_pi (p.2.succAbove r)
      · have hsplit : compMonomial p.1 =
            Finsupp.single (p.1 p.2) 1 + compMonomial (fun r : Fin k => p.1 (p.2.succAbove r)) := by
          unfold compMonomial
          exact Fin.sum_univ_succAbove (fun i => Finsupp.single (p.1 i) 1) p.2
        rw [hval] at hsplit
        ext t
        have := congrArg (fun f => f t) hsplit
        simp only [Finsupp.add_apply, hcm] at this
        simp only [Finsupp.tsub_apply]
        omega
    · rcases Finset.mem_filter.mp hp₁ with ⟨_, hv₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, hv₂⟩
      have hidx : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hfun : (fun r : Fin k => p₁.1 (p₁.2.succAbove r)) =
          (fun r : Fin k => p₂.1 (p₂.2.succAbove r)) := congrArg Prod.snd heq
      ext1
      · funext i
        by_cases hi : i = p₁.2
        · subst hi; rw [hv₁, hidx, hv₂]
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hi
          subst hr
          have := congrFun hfun r
          simpa [hidx] using this
      · exact hidx
    · rcases Finset.mem_product.mp hq with ⟨_, hc'⟩
      rcases Finset.mem_filter.mp hc' with ⟨hc'_pi, hcm'⟩
      let c : Fin (k + 1) → ℕ := q.1.insertNth j q.2
      refine ⟨(c, q.1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
          Finset.mem_univ _⟩, ?_⟩
        · rw [Fintype.mem_piFinset] at hc'_pi ⊢
          intro i
          by_cases hi : i = q.1
          · subst hi; simp [c, Finset.mem_Iic, hj]
          · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hi
            subst hr
            simpa [c] using hc'_pi r
        · have hsplit : compMonomial c =
              Finsupp.single (c q.1) 1 + compMonomial (fun r : Fin k => c (q.1.succAbove r)) := by
            unfold compMonomial
            exact Fin.sum_univ_succAbove (fun i => Finsupp.single (c i) 1) q.1
          have h1' : c q.1 = j := by simp [c]
          have h2' : (fun r : Fin k => c (q.1.succAbove r)) = q.2 := by
            funext r; simp [c]
          rw [hsplit, h1', h2', hcm']
          ext t
          by_cases ht : t = j
          · subst ht
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne ht]
        · simp [c]
      · refine Prod.ext rfl ?_
        funext r
        simp [c]
  omega

/-- Every nonzero coefficient of `invPoly m` is a positive integer. -/
lemma invPoly_pos_int_coeff (m : ℕ) (d : ℕ →₀ ℕ) (hd : d ∈ (invPoly m).support) :
    ∃ n : ℕ, 0 < n ∧ MvPolynomial.coeff d (invPoly m) = (n : ℚ) := by
  classical
  let k := d.sum fun _ v => v
  have hcoeff : MvPolynomial.coeff d (invPoly m) =
      ((2 * (2 * m + 1) : ℚ)⁻¹) *
        ∑ j ∈ Finset.Icc 2 (m + 1),
          ((Nat.choose (2 * m + 1) j * 2 ^ j : ℕ) : ℚ) *
            (((Fintype.piFinset fun _ : Fin j => Finset.Iic m).filter
              (fun c => (∑ i : Fin j, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card : ℚ) := by
    unfold invPoly
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    congr 1
    simp_rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    rw [Finset.sum_boole, Finset.filter_filter]
  have hne : MvPolynomial.coeff d (invPoly m) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  -- Only j = k can have nonempty filter
  have honly : ∀ j ∈ Finset.Icc 2 (m + 1), j ≠ k →
      ((Fintype.piFinset fun _ : Fin j => Finset.Iic m).filter
        (fun c => (∑ i : Fin j, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card = 0 := by
    intro j _ hjk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ ⟨_, hcm⟩
    apply hjk
    have := compMonomial_sum_one c
    rw [hcm] at this
    exact this.symm
  -- Must have k ∈ Icc 2 (m + 1) and the filter for k is nonempty
  have hk_mem : k ∈ Finset.Icc 2 (m + 1) := by
    by_contra hk_not
    apply hne
    rw [hcoeff]
    have hzero : ∑ j ∈ Finset.Icc 2 (m + 1),
        ((Nat.choose (2 * m + 1) j * 2 ^ j : ℕ) : ℚ) *
          (((Fintype.piFinset fun _ : Fin j => Finset.Iic m).filter
            (fun c => (∑ i : Fin j, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne' : j ≠ k := fun h => hk_not (h ▸ hj)
      rw [honly j hj hne']
      simp
    rw [hzero, mul_zero]
  have hsum_single :
      ∑ j ∈ Finset.Icc 2 (m + 1),
        ((Nat.choose (2 * m + 1) j * 2 ^ j : ℕ) : ℚ) *
          (((Fintype.piFinset fun _ : Fin j => Finset.Iic m).filter
            (fun c => (∑ i : Fin j, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card : ℚ) =
      ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ) *
        (((Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
          (fun c => (∑ i : Fin k, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card : ℚ) := by
    rw [Finset.sum_eq_single k]
    · intro j hj hjk; rw [honly j hj hjk]; simp
    · intro hk'; exact absurd hk_mem hk'
  rw [hsum_single] at hcoeff
  have hcard_pos : 0 < ((Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
      (fun c => (∑ i : Fin k, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card := by
    by_contra h0
    have h0' : ((Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
        (fun c => (∑ i : Fin k, (c i + 1)) = m + 1 ∧ compMonomial c = d)).card = 0 := by omega
    apply hne
    rw [hcoeff, h0']
    simp
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hcard_pos
  have hc₀' := Finset.mem_filter.mp hc₀
  have hwt : d.sum (fun j v => v * (j + 1)) = m + 1 := by
    rw [← hc₀'.2.2, compMonomial_weight, hc₀'.2.1]
  -- So the filter condition ∑ (c i + 1) = m + 1 is automatic from compMonomial c = d
  have hfilt_eq :
      ((Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
        (fun c => (∑ i : Fin k, (c i + 1)) = m + 1 ∧ compMonomial c = d)) =
      compSet m k d := by
    ext c
    simp only [compSet, Finset.mem_filter]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [← compMonomial_weight, h3, hwt]
  rw [hfilt_eq] at hcoeff hcard_pos
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk_mem).2
  -- Show (2 * m + 1) ∣ Nat.choose (2 * m + 1) k * (compSet m k d).card
  have hdvd_term : ∀ j ∈ d.support,
      (2 * m + 1) ∣ d j * (Nat.choose (2 * m + 1) k * (compSet m k d).card) := by
    intro j hj
    have hdj : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hjm : j ≤ m := by
      have : d j * (j + 1) ≤ m + 1 := by
        rw [← hwt]
        exact Finset.single_le_sum (f := fun r => d r * (r + 1)) (fun _ _ => Nat.zero_le _) hj
      nlinarith
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk']
    have hdc := double_count_compSet m k' d j hjm hdj
    have hch : (k' + 1) * Nat.choose (2 * m + 1) (k' + 1) =
        (2 * m + 1) * Nat.choose (2 * m) k' := by
      have := Nat.add_one_mul_choose_eq (2 * m) k'
      linarith
    have heq : d j * (Nat.choose (2 * m + 1) (k' + 1) * (compSet m (k' + 1) d).card) =
        (2 * m + 1) * (Nat.choose (2 * m) k' * (compSet m k' (d - Finsupp.single j 1)).card) := by
      calc
        d j * (Nat.choose (2 * m + 1) (k' + 1) * (compSet m (k' + 1) d).card)
          = Nat.choose (2 * m + 1) (k' + 1) * (d j * (compSet m (k' + 1) d).card) := by ring
        _ = Nat.choose (2 * m + 1) (k' + 1) *
              ((k' + 1) * (compSet m k' (d - Finsupp.single j 1)).card) := by rw [hdc]
        _ = ((k' + 1) * Nat.choose (2 * m + 1) (k' + 1)) *
              (compSet m k' (d - Finsupp.single j 1)).card := by ring
        _ = ((2 * m + 1) * Nat.choose (2 * m) k') *
              (compSet m k' (d - Finsupp.single j 1)).card := by rw [hch]
        _ = (2 * m + 1) * (Nat.choose (2 * m) k' *
              (compSet m k' (d - Finsupp.single j 1)).card) := by ring
    exact ⟨Nat.choose (2 * m) k' * (compSet m k' (d - Finsupp.single j 1)).card, heq⟩
  have hdvd_sum : (2 * m + 1) ∣ (m + 1) * (Nat.choose (2 * m + 1) k * (compSet m k d).card) := by
    rw [← hwt, Finsupp.sum, Finset.sum_mul]
    refine Finset.dvd_sum fun j hj => ?_
    have h1 := hdvd_term j hj
    have : d j * (j + 1) * (Nat.choose (2 * m + 1) k * (compSet m k d).card) =
        (j + 1) * (d j * (Nat.choose (2 * m + 1) k * (compSet m k d).card)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right h1 (j + 1)
  have hcop : Nat.Coprime (2 * m + 1) (m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (2 * m + 1) (m + 1) ∣ (2 * m + 1) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * m + 1) (m + 1) ∣ 2 * (m + 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
    have h3 : Nat.gcd (2 * m + 1) (m + 1) ∣ 2 * (m + 1) - (2 * m + 1) := Nat.dvd_sub h2 h1
    have h4 : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
    rw [h4] at h3
    exact Nat.dvd_one.mp h3
  have hdvd : (2 * m + 1) ∣ Nat.choose (2 * m + 1) k * (compSet m k d).card :=
    hcop.dvd_of_dvd_mul_left hdvd_sum
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    have hch_pos : 0 < Nat.choose (2 * m + 1) k := Nat.choose_pos (by omega)
    have hprod_pos : 0 < Nat.choose (2 * m + 1) k * (compSet m k d).card :=
      Nat.mul_pos hch_pos hcard_pos
    rw [hq] at hprod_pos
    exact Nat.pos_of_mul_pos_left hprod_pos
  refine ⟨q * 2 ^ (k - 1), Nat.mul_pos hq_pos (by positivity), ?_⟩
  rw [hcoeff]
  have h2k : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hqQ : ((Nat.choose (2 * m + 1) k : ℚ) * ((compSet m k d).card : ℚ)) =
      ((2 * m + 1 : ℚ)) * (q : ℚ) := by
    exact_mod_cast hq
  have h2m1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  calc
    (2 * (2 * (m : ℚ) + 1))⁻¹ * ((Nat.choose (2 * m + 1) k : ℚ) * 2 ^ k * (compSet m k d).card)
      = (2 * (2 * (m : ℚ) + 1))⁻¹ *
          (((Nat.choose (2 * m + 1) k : ℚ) * (compSet m k d).card) * (2 * 2 ^ (k - 1))) := by
        rw [h2k]; ring
    _ = (2 * (2 * (m : ℚ) + 1))⁻¹ * (((2 * (m : ℚ) + 1) * q) * (2 * 2 ^ (k - 1))) := by
        rw [hqQ]
    _ = (q : ℚ) * 2 ^ (k - 1) := by field_simp

end Section1

/-! ## Section 2: Delmastro's functional equation and Lagrange inversion -/

section Section2

variable {R : Type*} [CommRing R]

lemma constantCoeff_oddSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (oddSeries x) = 0 := by
  simp [oddSeries, PowerSeries.constantCoeff_mk]

lemma ps_constantCoeff_subst {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0)
    (f : PowerSeries R) :
    PowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  have ha' : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  change MvPowerSeries.constantCoeff (f.subst a) = _
  rw [PowerSeries.constantCoeff_subst ha' f, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff (a ^ d) = 0 := by
      change PowerSeries.constantCoeff (a ^ d) = 0
      rw [map_pow, ha, zero_pow hd]
    simp [h0]

lemma coeff_oddSeries_even (x : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (2 * m) (oddSeries x) = 0 := by
  simp [oddSeries, Nat.mul_mod_right]

lemma coeff_oddSeries_odd (x : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (oddSeries x) = x m := by
  simp [oddSeries, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

lemma constantCoeff_one_add_two_X_mul (f : PowerSeries R) :
    PowerSeries.constantCoeff (1 + (2 : ℕ) • (PowerSeries.X * f)) = 1 := by
  simp

lemma coeff_invOfUnit_congr {φ₁ φ₂ : PowerSeries R}
    (h1 : PowerSeries.constantCoeff φ₁ = 1) (h2 : PowerSeries.constantCoeff φ₂ = 1)
    (n : ℕ) (h : ∀ k ≤ n, PowerSeries.coeff k φ₁ = PowerSeries.coeff k φ₂) :
    ∀ k ≤ n, PowerSeries.coeff k (PowerSeries.invOfUnit φ₁ 1) =
      PowerSeries.coeff k (PowerSeries.invOfUnit φ₂ 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hm1 : PowerSeries.coeff k (φ₁ * PowerSeries.invOfUnit φ₁ 1) = PowerSeries.coeff k (1 : PowerSeries R) := by
      rw [PowerSeries.mul_invOfUnit φ₁ 1 (by simpa using h1)]
    have hm2 : PowerSeries.coeff k (φ₂ * PowerSeries.invOfUnit φ₂ 1) = PowerSeries.coeff k (1 : PowerSeries R) := by
      rw [PowerSeries.mul_invOfUnit φ₂ 1 (by simpa using h2)]
    have heq := hm1.trans hm2.symm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    cases k with
    | zero =>
        simpa [PowerSeries.constantCoeff_invOfUnit] using
          (PowerSeries.constantCoeff_invOfUnit φ₁ 1).trans (PowerSeries.constantCoeff_invOfUnit φ₂ 1).symm
    | succ k =>
        -- Split off the (0, k+1) term in antidiagonal (k + 1)
        have hsplit : ∀ ψ₁ ψ₂ : PowerSeries R,
            ∑ p ∈ antidiagonal (k + 1), PowerSeries.coeff p.1 ψ₁ * PowerSeries.coeff p.2 ψ₂ =
              PowerSeries.constantCoeff ψ₁ * PowerSeries.coeff (k + 1) ψ₂ +
                ∑ p ∈ (antidiagonal (k + 1)).erase (0, k + 1),
                  PowerSeries.coeff p.1 ψ₁ * PowerSeries.coeff p.2 ψ₂ := by
          intro ψ₁ ψ₂
          rw [← Finset.add_sum_erase _ _ (mem_antidiagonal (a := (0, k + 1)).mpr (zero_add (k + 1)))]
          simp
        rw [hsplit, hsplit, h1, h2, one_mul, one_mul] at heq
        have hsum_eq :
            ∑ p ∈ (antidiagonal (k + 1)).erase (0, k + 1),
              PowerSeries.coeff p.1 φ₁ * PowerSeries.coeff p.2 (PowerSeries.invOfUnit φ₁ 1) =
            ∑ p ∈ (antidiagonal (k + 1)).erase (0, k + 1),
              PowerSeries.coeff p.1 φ₂ * PowerSeries.coeff p.2 (PowerSeries.invOfUnit φ₂ 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmem := mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
          have hne : p ≠ (0, k + 1) := Finset.ne_of_mem_erase hp
          have hp1 : p.1 ≤ n := by omega
          have hp2 : p.2 < k + 1 := by
            by_contra hge
            have hp2' : p.2 = k + 1 := by omega
            have hp1' : p.1 = 0 := by omega
            exact hne (Prod.ext hp1' hp2')
          rw [h p.1 hp1, ih p.2 hp2 (by omega)]
        rw [hsum_eq] at heq
        exact add_right_cancel heq

lemma coeff_pow_congr {a b : PowerSeries R} (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k a = PowerSeries.coeff k b) :
    ∀ m : ℕ, ∀ k ≤ n, PowerSeries.coeff k (a ^ m) = PowerSeries.coeff k (b ^ m) := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
      intro k hk
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmem := mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), h p.2 (by omega)]

lemma coeff_subst_congr (g : PowerSeries R) {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    (n : ℕ) (h : ∀ k ≤ n, PowerSeries.coeff k a = PowerSeries.coeff k b) :
    PowerSeries.coeff n (g.subst a) = PowerSeries.coeff n (g.subst b) := by
  have ha' : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hb' : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  rw [PowerSeries.coeff_subst' ha' g n, PowerSeries.coeff_subst' hb' g n]
  refine finsum_congr fun d => ?_
  rw [coeff_pow_congr n h d n le_rfl]

/-- Uniqueness of solutions to Delmastro's functional equation with zero constant term. -/
lemma delmastro_unique (x : ℕ → R) {f₁ f₂ : PowerSeries R}
    (hf₁ : f₁ + (oddSeries x).subst
      (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * f₁)) 1) = 0)
    (hf₂ : f₂ + (oddSeries x).subst
      (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * f₂)) 1) = 0) :
    f₁ = f₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let φ₁ : PowerSeries R := 1 + 2 • (PowerSeries.X * f₁)
    let φ₂ : PowerSeries R := 1 + 2 • (PowerSeries.X * f₂)
    have hφ : ∀ k ≤ n, PowerSeries.coeff k φ₁ = PowerSeries.coeff k φ₂ := by
      intro k hk
      cases k with
      | zero => simp [φ₁, φ₂]
      | succ k =>
          simp only [φ₁, φ₂, map_add, map_nsmul, PowerSeries.coeff_succ_X_mul]
          rw [ih k (by omega)]
    have hinv := coeff_invOfUnit_congr (constantCoeff_one_add_two_X_mul f₁)
      (constantCoeff_one_add_two_X_mul f₂) n hφ
    let u₁ : PowerSeries R := PowerSeries.X * PowerSeries.invOfUnit φ₁ 1
    let u₂ : PowerSeries R := PowerSeries.X * PowerSeries.invOfUnit φ₂ 1
    have hu : ∀ k ≤ n, PowerSeries.coeff k u₁ = PowerSeries.coeff k u₂ := by
      intro k hk
      cases k with
      | zero => simp [u₁, u₂]
      | succ k =>
          simp only [u₁, u₂, PowerSeries.coeff_succ_X_mul]
          exact hinv k (by omega)
    have hsub := coeff_subst_congr (oddSeries x) (by simp [u₁]) (by simp [u₂]) n hu
    have h1 : f₁ = -((oddSeries x).subst u₁) := eq_neg_of_add_eq_zero_left hf₁
    have h2 : f₂ = -((oddSeries x).subst u₂) := eq_neg_of_add_eq_zero_left hf₂
    rw [h1, h2, map_neg, map_neg, hsub]

/-- One-line residue identity purely in `PowerSeries R`:
`coeff r (X * d/dX P - r • P) = 0`. -/
lemma coeff_X_mul_derivative_sub_nsmul (P : PowerSeries R) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.X * PowerSeries.derivative R P - r • P) = 0 := by
  cases r with
  | zero => simp
  | succ r =>
      rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_nsmul]
      simp [nsmul_eq_mul, mul_comm]

/-- Lagrange inversion in `PowerSeries R` for `w = X * Φ⁻¹` where `Φ.constantCoeff = 1`:
for `u` the compositional inverse of `w` (`u = X * U`), we have
`(n : R) * coeff (n + 1) U⁻¹ = -coeff (n + 1) (Φ ^ n)` for all `n ≥ 1`. -/
lemma lagrange_inv_coeff [Algebra ℚ R] (Φ : PowerSeries R)
    (hΦ : PowerSeries.constantCoeff Φ = 1) :
    let w : PowerSeries R := PowerSeries.X * PowerSeries.invOfUnit Φ 1
    let hw1 : IsUnit (PowerSeries.coeff 1 w) := by
      simp [w, PowerSeries.coeff_succ_X_mul, PowerSeries.constantCoeff_invOfUnit]
    let u : PowerSeries R := w.substInvOfIsUnit hw1
    let H : PowerSeries R := PowerSeries.invOfUnit (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) u) 1
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ) • PowerSeries.coeff (n + 1) H) = -PowerSeries.coeff (n + 1) (Φ ^ n) := by
  intro w hw1 u H n hn
  let Φinv : PowerSeries R := PowerSeries.invOfUnit Φ 1
  have hΦmul : Φ * Φinv = 1 := PowerSeries.mul_invOfUnit Φ 1 (by simpa using hΦ)
  have hΦmul' : Φinv * Φ = 1 := PowerSeries.invOfUnit_mul Φ 1 (by simpa using hΦ)
  have hwΦ : w * Φ = PowerSeries.X := by
    change (PowerSeries.X * Φinv) * Φ = PowerSeries.X
    rw [mul_assoc, hΦmul', mul_one]
  have hw_const : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hw_subst : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw_const
  have hu_const : PowerSeries.constantCoeff u = 0 := PowerSeries.constantCoeff_substInvOfIsUnit w hw1
  have hu_one : PowerSeries.coeff 1 u = 1 := by
    have h1 := PowerSeries.coeff_one_substInvOfIsUnit w hw1
    have hw1_eq : PowerSeries.coeff 1 w = 1 := by
      simp [w, PowerSeries.coeff_succ_X_mul, PowerSeries.constantCoeff_invOfUnit]
    have hu_unit : hw1.unit = 1 := Units.ext (by simpa using hw1_eq)
    rw [show u = w.substInvOfIsUnit hw1 from rfl, h1, hu_unit]
    simp
  let U : PowerSeries R := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) u
  have hU_const : PowerSeries.constantCoeff U = 1 := by
    simpa [U, PowerSeries.constantCoeff_mk] using hu_one
  have hu_eq : u = PowerSeries.X * U := by
    ext k
    cases k with
    | zero => simp [hu_const]
    | succ k => simp [U, PowerSeries.coeff_succ_X_mul]
  have hHU : H * U = 1 := PowerSeries.invOfUnit_mul U 1 (by simpa using hU_const)
  -- Show H.subst w = Φinv
  have hUw : U.subst w = Φ := by
    have h1 : (PowerSeries.X * U).subst w = PowerSeries.X := by
      rw [← hu_eq]
      exact PowerSeries.subst_substInvOfIsUnit_left w hw_const hw1
    rw [PowerSeries.subst_mul hw_subst, PowerSeries.subst_X hw_subst] at h1
    have h2 : w * (U.subst w) = w * Φ := by rw [h1, hwΦ]
    have h3 : (PowerSeries.X : PowerSeries R) * (U.subst w) = PowerSeries.X * Φ := by
      calc
        PowerSeries.X * (U.subst w) = (w * Φ) * (U.subst w) := by rw [hwΦ]
        _ = Φ * (w * (U.subst w)) := by ring
        _ = Φ * (w * Φ) := by rw [h2]
        _ = PowerSeries.X * Φ := by rw [hwΦ]; ring
    ext k
    have := congrArg (PowerSeries.coeff (k + 1)) h3
    simpa [PowerSeries.coeff_succ_X_mul] using this
  have hHw : H.subst w = Φinv := by
    have h1 : (H * U).subst w = 1 := by
      rw [hHU, show (1 : PowerSeries R) = PowerSeries.C 1 from rfl, PowerSeries.subst_C]
      rfl
    rw [PowerSeries.subst_mul hw_subst, hUw] at h1
    calc
      H.subst w = (H.subst w * Φ) * Φinv := by rw [mul_assoc, hΦmul, mul_one]
      _ = 1 * Φinv := by rw [h1]
      _ = Φinv := one_mul _
  -- Derivative identity: d(w) * Φ^2 = Φ - X * d(Φ)
  have hdwΦ : PowerSeries.derivative R w * Φ ^ 2 = Φ - PowerSeries.X * PowerSeries.derivative R Φ := by
    have hd := congrArg (PowerSeries.derivative R) hwΦ
    simp only [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul] at hd
    -- w * d(Φ) + Φ * d(w) = 1
    calc
      PowerSeries.derivative R w * Φ ^ 2
        = (Φ * PowerSeries.derivative R w) * Φ := by ring
      _ = (1 - w * PowerSeries.derivative R Φ) * Φ := by
          have : Φ * PowerSeries.derivative R w = 1 - w * PowerSeries.derivative R Φ :=
            eq_sub_of_add_eq' hd
          rw [this]
      _ = Φ - (w * Φ) * PowerSeries.derivative R Φ := by ring
      _ = Φ - PowerSeries.X * PowerSeries.derivative R Φ := by rw [hwΦ]
  -- Truncate H at degree N = n + 1: H = ∑_{k=0}^N (C (coeff k H)) * X^k + X^(N+1) * Rrem
  let N := n + 1
  let Htrunc : PowerSeries R := ∑ k ∈ Finset.range (N + 1), PowerSeries.C (PowerSeries.coeff k H) * PowerSeries.X ^ k
  let Hrem : PowerSeries R := PowerSeries.mk fun k => PowerSeries.coeff (k + (N + 1)) H
  have hH_decomp : H = Htrunc + PowerSeries.X ^ (N + 1) * Hrem := by
    ext k
    simp only [Htrunc, Hrem, map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hk : k < N + 1
    · rw [Finset.sum_eq_single k]
      · have h0 : PowerSeries.coeff k (PowerSeries.X ^ (N + 1) * PowerSeries.mk fun j => PowerSeries.coeff (j + (N + 1)) H) = 0 := by
          rw [PowerSeries.coeff_X_pow_mul']
          simp [show ¬ (N + 1 ≤ k) by omega]
        simp [h0]
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hkn; exact absurd (Finset.mem_range.mpr hk) hkn
    · have hsum0 : ∑ x ∈ Finset.range (N + 1), PowerSeries.coeff x H * (if k = x then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : k ≠ x := by
          have := Finset.mem_range.mp hx
          omega
        simp [hne]
      rw [hsum0, zero_add, PowerSeries.coeff_X_pow_mul']
      have hkge : N + 1 ≤ k := by omega
      simp [hkge, show k - (N + 1) + (N + 1) = k by omega]
  -- Substitute w and multiply by d(w) * Φ^(N + 1)
  have hsub_eq : (H.subst w) * (PowerSeries.derivative R w * Φ ^ (N + 1)) =
      (∑ k ∈ Finset.range (N + 1),
        PowerSeries.C (PowerSeries.coeff k H) * (w ^ k * (PowerSeries.derivative R w * Φ ^ (N + 1)))) +
      (w ^ (N + 1) * (Hrem.subst w)) * (PowerSeries.derivative R w * Φ ^ (N + 1)) := by
    conv_lhs => rw [hH_decomp]
    rw [PowerSeries.subst_add hw_subst, add_mul]
    congr 1
    · have hsubst_sum : Htrunc.subst w =
          ∑ k ∈ Finset.range (N + 1),
            PowerSeries.C (PowerSeries.coeff k H) * w ^ k := by
        have hgen : ∀ m : ℕ,
            (∑ k ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff k H) * PowerSeries.X ^ k).subst w =
              ∑ k ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff k H) * w ^ k := by
          intro m
          induction m with
          | zero =>
              simp only [Finset.range_zero, Finset.sum_empty]
              rw [show (0 : PowerSeries R) = PowerSeries.C 0 from (map_zero _).symm, PowerSeries.subst_C]
              rfl
          | succ m ihm =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, PowerSeries.subst_add hw_subst,
                ihm, PowerSeries.subst_mul hw_subst, PowerSeries.subst_C,
                PowerSeries.subst_pow hw_subst, PowerSeries.subst_X hw_subst]
              rfl
        exact hgen (N + 1)
      rw [hsubst_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [PowerSeries.subst_mul hw_subst, PowerSeries.subst_pow hw_subst, PowerSeries.subst_X hw_subst]
  -- Evaluate coeff N of BOTH sides
  -- 1. Remainder term has coeff N = 0
  have hrem0 : PowerSeries.coeff N
      ((w ^ (N + 1) * (Hrem.subst w)) * (PowerSeries.derivative R w * Φ ^ (N + 1))) = 0 := by
    have hmul : (w ^ (N + 1) * (Hrem.subst w)) * (PowerSeries.derivative R w * Φ ^ (N + 1)) =
        PowerSeries.X ^ (N + 1) * ((Hrem.subst w) * PowerSeries.derivative R w) := by
      calc
        (w ^ (N + 1) * (Hrem.subst w)) * (PowerSeries.derivative R w * Φ ^ (N + 1))
          = (w * Φ) ^ (N + 1) * ((Hrem.subst w) * PowerSeries.derivative R w) := by rw [mul_pow]; ring
        _ = PowerSeries.X ^ (N + 1) * ((Hrem.subst w) * PowerSeries.derivative R w) := by rw [hwΦ]
    rw [hmul, PowerSeries.coeff_X_pow_mul']
    simp
  -- 2. For k < N, coeff N of w^k * (d(w) * Φ^(N + 1)) is 0
  have hlt0 : ∀ k ∈ Finset.range N,
      PowerSeries.coeff N (w ^ k * (PowerSeries.derivative R w * Φ ^ (N + 1))) = 0 := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    let r := N - k
    have hr1 : 1 ≤ r := by omega
    have hkr : k + r = N := by omega
    have hpow_eq : w ^ k * (PowerSeries.derivative R w * Φ ^ (N + 1)) =
        PowerSeries.X ^ k * (Φ ^ (r - 1) * (PowerSeries.derivative R w * Φ ^ 2)) := by
      have h1 : N + 1 = k + (r - 1) + 2 := by omega
      rw [h1, pow_add, pow_add]
      calc
        w ^ k * (PowerSeries.derivative R w * (Φ ^ k * Φ ^ (r - 1) * Φ ^ 2))
          = (w * Φ) ^ k * (Φ ^ (r - 1) * (PowerSeries.derivative R w * Φ ^ 2)) := by
              rw [mul_pow]; ring
        _ = PowerSeries.X ^ k * (Φ ^ (r - 1) * (PowerSeries.derivative R w * Φ ^ 2)) := by
              rw [hwΦ]
    rw [hpow_eq, hdwΦ, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ N := by omega
    simp only [hle, ↓reduceIte]
    -- Need coeff r (Φ^(r-1) * (Φ - X * d(Φ))) = 0
    -- Multiply by r : ℕ using nsmul: r • (Φ^(r-1) * (Φ - X * d(Φ))) = -(X * d(Φ^r) - r • Φ^r)
    have hq_eq : r • (Φ ^ (r - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ)) =
        -(PowerSeries.X * PowerSeries.derivative R (Φ ^ r) - r • Φ ^ r) := by
      have hdpow : PowerSeries.derivative R (Φ ^ r) = r • (Φ ^ (r - 1) * PowerSeries.derivative R Φ) := by
        rw [PowerSeries.derivative_pow]
        simp only [nsmul_eq_mul]
        ring
      have hΦr : Φ ^ (r - 1) * Φ = Φ ^ r := by
        rw [← pow_succ, show r - 1 + 1 = r by omega]
      rw [hdpow, mul_sub, hΦr, smul_sub]
      simp only [nsmul_eq_mul]
      ring
    have hcoeff_r : (r : ℚ) • PowerSeries.coeff r (Φ ^ (r - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ)) = 0 := by
      have h1 : r • PowerSeries.coeff r (Φ ^ (r - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ)) = 0 := by
        rw [← map_nsmul, hq_eq, map_neg, coeff_X_mul_derivative_sub_nsmul, neg_zero]
      simpa [Rat.smul_def, Algebra.smul_def, nsmul_eq_mul] using h1
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := congrArg (fun z => (r : ℚ)⁻¹ • z) hcoeff_r
    simpa [smul_smul, inv_mul_cancel₀ hr_ne] using h
  -- 3. For k = N, coeff N of w^N * (d(w) * Φ^(N + 1)) is 1
  have heq1 : PowerSeries.coeff N (w ^ N * (PowerSeries.derivative R w * Φ ^ (N + 1))) = 1 := by
    have h1 : w ^ N * (PowerSeries.derivative R w * Φ ^ (N + 1)) =
        PowerSeries.X ^ N * (Φinv * (PowerSeries.derivative R w * Φ ^ 2)) := by
      calc
        w ^ N * (PowerSeries.derivative R w * Φ ^ (N + 1))
          = (w * Φ) ^ N * ((Φinv * Φ) * (PowerSeries.derivative R w * Φ)) := by
              rw [mul_pow, pow_succ, hΦmul']; ring
        _ = PowerSeries.X ^ N * (Φinv * (PowerSeries.derivative R w * Φ ^ 2)) := by
              rw [hwΦ]; ring
    rw [h1, hdwΦ, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_sub, hΦmul', map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    have hX0 : PowerSeries.constantCoeff (Φinv * (PowerSeries.X * PowerSeries.derivative R Φ)) = 0 := by
      simp
    rw [hX0, sub_zero]
  -- 4. Compute coeff N of LHS: Φinv * (d(w) * Φ^(N + 1)) = Φ^(n - 1) * (Φ - X * d(Φ))
  have hlhs : (n : ℚ) • PowerSeries.coeff N ((H.subst w) * (PowerSeries.derivative R w * Φ ^ (N + 1))) =
      -PowerSeries.coeff N (Φ ^ n) := by
    rw [hHw]
    have h1 : Φinv * (PowerSeries.derivative R w * Φ ^ (N + 1)) =
        Φ ^ (n - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ) := by
      have hN1 : N + 1 = 1 + (n - 1) + 2 := by omega
      rw [hN1, pow_add, pow_add, pow_one]
      calc
        Φinv * (PowerSeries.derivative R w * (Φ * Φ ^ (n - 1) * Φ ^ 2))
          = (Φinv * Φ) * (Φ ^ (n - 1) * (PowerSeries.derivative R w * Φ ^ 2)) := by ring
        _ = Φ ^ (n - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ) := by
              rw [hΦmul', one_mul, hdwΦ]
    rw [h1]
    have hq_eq : n • (Φ ^ (n - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ)) =
        n • Φ ^ n - PowerSeries.X * PowerSeries.derivative R (Φ ^ n) := by
      have hdpow : PowerSeries.derivative R (Φ ^ n) = n • (Φ ^ (n - 1) * PowerSeries.derivative R Φ) := by
        rw [PowerSeries.derivative_pow]
        simp only [nsmul_eq_mul]
        ring
      have hΦn : Φ ^ (n - 1) * Φ = Φ ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [hdpow, mul_sub, hΦn, smul_sub]
      simp only [nsmul_eq_mul]
      ring
    have hnat : n • PowerSeries.coeff N (Φ ^ (n - 1) * (Φ - PowerSeries.X * PowerSeries.derivative R Φ)) =
        -PowerSeries.coeff N (Φ ^ n) := by
      rw [← map_nsmul, hq_eq, map_sub, map_nsmul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [N, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    simpa [Rat.smul_def, Algebra.smul_def, nsmul_eq_mul] using hnat
  -- Put 1, 2, 3, 4 together!
  have hRHS_N : PowerSeries.coeff N ((H.subst w) * (PowerSeries.derivative R w * Φ ^ (N + 1))) =
      PowerSeries.coeff N H := by
    rw [hsub_eq, map_add, hrem0, add_zero, map_sum, Finset.sum_range_succ]
    have hprev : ∑ k ∈ Finset.range N,
        PowerSeries.coeff N (PowerSeries.C (PowerSeries.coeff k H) *
          (w ^ k * (PowerSeries.derivative R w * Φ ^ (N + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [PowerSeries.coeff_C_mul, hlt0 k hk, mul_zero]
    rw [hprev, zero_add, PowerSeries.coeff_C_mul, heq1, mul_one]
  rw [hRHS_N] at hlhs
  exact hlhs

/-- An even power series has zero odd coefficients, and products/powers of even series are even. -/
lemma coeff_pow_even_odd_eq_zero {P : PowerSeries R}
    (hP : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) P = 0) :
    ∀ n k : ℕ, PowerSeries.coeff (2 * k + 1) (P ^ n) = 0 := by
  intro n
  induction n with
  | zero =>
      intro k; simp
  | succ n ih =>
      intro k
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hmem := mem_antidiagonal.mp hp
      rcases Nat.even_or_odd p.1 with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hp2 : p.2 = 2 * (k - a) + 1 := by omega
        rw [hp2, hP, mul_zero]
      · rw [ha, ih, zero_mul]

/-- Key combinatorial expansion of `[X^{2m+2}] (1 + 2 X · oddSeries x)^{2m+1}`:
it equals `2 * (2m + 1) * (x m + aeval x (invPoly m))`. -/
lemma coeff_pow_odd_Phi [Algebra ℚ R] (x : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (2 * m + 2) ((1 + (2 : ℕ) • (PowerSeries.X * oddSeries x)) ^ (2 * m + 1)) =
      ((2 * (2 * m + 1) : ℕ) : R) * (x m + MvPolynomial.aeval x (invPoly m)) := by
  let S : PowerSeries R := PowerSeries.X * oddSeries x
  have hS_even : ∀ k : ℕ, PowerSeries.coeff (2 * k) S = if k = 0 then 0 else x (k - 1) := by
    intro k
    cases k with
    | zero => simp [S]
    | succ k =>
        simp only [S, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          coeff_oddSeries_odd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
  have hS_odd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) S = 0 := by
    intro k
    simp only [S, PowerSeries.coeff_succ_X_mul, coeff_oddSeries_even]
  have hS_pow : ∀ k : ℕ, PowerSeries.coeff (2 * m + 2) (S ^ k) =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
        (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
        ∏ i : Fin k, x (c i) := by
    have hgen : ∀ (k : ℕ) (M : ℕ),
        PowerSeries.coeff (2 * M) (S ^ k) =
          ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic M).filter
            (fun c => (∑ i : Fin k, (c i + 1)) = M),
            ∏ i : Fin k, x (c i) := by
      intro k
      induction k with
      | zero =>
          intro M
          cases M with
          | zero => simp
          | succ M =>
              simp only [pow_zero, PowerSeries.coeff_one, show 2 * (M + 1) ≠ 0 by omega, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun c hc => ?_
              have := (Finset.mem_filter.mp hc).2
              simp at this
      | succ k ih =>
          intro M
          rw [pow_succ, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (S ^ k) * PowerSeries.coeff j S)]
          have hS_pow_odd : ∀ j, PowerSeries.coeff (2 * j + 1) (S ^ k) = 0 :=
            coeff_pow_even_odd_eq_zero hS_odd k
          -- Split range (2 * M + 1) into even and odd indices
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * M + 1)) (fun i => i % 2 = 0)]
          have hodd0 : ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => ¬ i % 2 = 0),
              PowerSeries.coeff i (S ^ k) * PowerSeries.coeff (2 * M - i) S = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hmod : i % 2 = 1 := by
              have := (Finset.mem_filter.mp hi).2
              omega
            rw [show i = 2 * (i / 2) + 1 by omega, hS_pow_odd, zero_mul]
          rw [hodd0, add_zero]
          -- Reindex even i = 2 * b, b ∈ range (M + 1)
          have heven :
              ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 = 0),
                PowerSeries.coeff i (S ^ k) * PowerSeries.coeff (2 * M - i) S =
              ∑ b ∈ Finset.range (M + 1),
                PowerSeries.coeff (2 * b) (S ^ k) * PowerSeries.coeff (2 * (M - b)) S := by
            refine Finset.sum_bij (fun i _ => i / 2)
              (fun i hi => by
                have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                exact Finset.mem_range.mpr (by omega))
              (fun i₁ hi₁ i₂ hi₂ heq => by
                have h1 := (Finset.mem_filter.mp hi₁).2
                have h2 := (Finset.mem_filter.mp hi₂).2
                omega)
              (fun b hb => ⟨2 * b, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega), by omega⟩,
                by omega⟩)
              (fun i hi => by
                have h1 := (Finset.mem_filter.mp hi).2
                have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                have hi_eq : 2 * (i / 2) = i := by omega
                have hsub_eq : 2 * (M - i / 2) = 2 * M - i := by omega
                rw [hi_eq, hsub_eq])
          rw [heven]
          -- Drop b = M (since coeff 0 S = 0), then substitute a = M - b - 1 ∈ range M
          have hdrop :
              ∑ b ∈ Finset.range (M + 1),
                PowerSeries.coeff (2 * b) (S ^ k) * PowerSeries.coeff (2 * (M - b)) S =
              ∑ a ∈ Finset.range M,
                PowerSeries.coeff (2 * (M - (a + 1))) (S ^ k) * x a := by
            have hS0 : PowerSeries.coeff 0 S = 0 := by simp [S]
            rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, hS0, mul_zero, add_zero]
            refine Finset.sum_bij (fun b _ => M - 1 - b)
              (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
              (fun b₁ hb₁ b₂ hb₂ heq => by
                have h1 := Finset.mem_range.mp hb₁
                have h2 := Finset.mem_range.mp hb₂
                omega)
              (fun a ha => ⟨M - 1 - a, Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega),
                by have := Finset.mem_range.mp ha; omega⟩)
              (fun b hb => by
                have h1 := Finset.mem_range.mp hb
                rw [hS_even (M - b)]
                simp only [show M - b ≠ 0 by omega, ↓reduceIte]
                have h2 : M - (M - 1 - b + 1) = b := by omega
                have h3 : M - b - 1 = M - 1 - b := by omega
                rw [h2, h3])
          rw [hdrop]
          simp_rw [ih]
          -- Now expand the RHS by splitting off the last coordinate c (Fin.last k) = a
          symm
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun c : Fin (k + 1) → ℕ => c (Fin.last k))
            (t := Finset.range M)
            (fun c hc => by
              have hsum := (Finset.mem_filter.mp hc).2
              have hle : c (Fin.last k) + 1 ≤ ∑ i : Fin (k + 1), (c i + 1) :=
                Finset.single_le_sum (f := fun i : Fin (k + 1) => c i + 1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k))
              exact Finset.mem_range.mpr (by omega))]
          refine Finset.sum_congr rfl fun a ha => ?_
          have haM : a < M := Finset.mem_range.mp ha
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun c _ => fun i : Fin k => c i.castSucc)
            (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun c' hc' => ?_) (fun c hc => ?_)
          · rcases Finset.mem_filter.mp hc with ⟨hc_f, hlast⟩
            rcases Finset.mem_filter.mp hc_f with ⟨_, hsum⟩
            rw [Fin.sum_univ_castSucc, hlast] at hsum
            refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
            rw [Fintype.mem_piFinset]
            intro i
            have hle : c i.castSucc + 1 ≤ ∑ j : Fin k, (c j.castSucc + 1) :=
              Finset.single_le_sum (f := fun j : Fin k => c j.castSucc + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            exact Finset.mem_Iic.mpr (by omega)
          · rcases Finset.mem_filter.mp hc₁ with ⟨_, hl₁⟩
            rcases Finset.mem_filter.mp hc₂ with ⟨_, hl₂⟩
            funext i
            refine Fin.lastCases ?_ (fun j => congrFun heq j) i
            rw [hl₁, hl₂]
          · rcases Finset.mem_filter.mp hc' with ⟨_, hsum'⟩
            let c : Fin (k + 1) → ℕ := Fin.snoc c' a
            refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro i
              refine Fin.lastCases ?_ ?_ i
              · simp [c, Finset.mem_Iic]; omega
              · intro j
                have hle : c' j + 1 ≤ ∑ r : Fin k, (c' r + 1) :=
                  Finset.single_le_sum (f := fun r : Fin k => c' r + 1)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                simp only [c, Fin.snoc_castSucc, Finset.mem_Iic]
                omega
            · rw [Fin.sum_univ_castSucc]
              simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
              omega
            · simp [c]
            · funext j; simp [c]
          · rcases Finset.mem_filter.mp hc with ⟨_, hlast⟩
            rw [Fin.prod_univ_castSucc, hlast]
    intro k
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, hgen k (m + 1)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · rintro ⟨_, hsum⟩
      refine ⟨fun i => ?_, hsum⟩
      have hle : c i + 1 ≤ ∑ j : Fin k, (c j + 1) :=
        Finset.single_le_sum (f := fun j : Fin k => c j + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro ⟨hc, hsum⟩
      exact ⟨fun i => by have := hc i; omega, hsum⟩
  -- Now expand (1 + 2 • S)^(2*m + 1) by add_pow
  have h1 : (1 + (2 : ℕ) • S) ^ (2 * m + 1) =
      ∑ k ∈ Finset.range (2 * m + 2),
        ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : R) • S ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, nsmul_eq_mul, mul_pow, PowerSeries.smul_eq_C_mul]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  rw [h1, map_sum]
  -- Terms with k = 0 and k > m + 1 vanish at coeff (2*m + 2)
  have hk0 : PowerSeries.coeff (2 * m + 2) (S ^ 0) = 0 := by simp
  have hkgt : ∀ k, m + 1 < k → PowerSeries.coeff (2 * m + 2) (S ^ k) = 0 := by
    intro k hk
    rw [hS_pow k]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hsum := (Finset.mem_filter.mp hc).2
    have hge : k ≤ ∑ i : Fin k, (c i + 1) := by
      calc
        k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, (c i + 1) := Finset.sum_le_sum fun i _ => by omega
    omega
  -- Reduce sum over range (2*m + 2) to k = 1 plus k ∈ Icc 2 (m + 1)
  have hsum_split :
      ∑ k ∈ Finset.range (2 * m + 2),
        PowerSeries.coeff (2 * m + 2) (((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : R) • S ^ k) =
      ((2 * (2 * m + 1) : ℕ) : R) * x m +
      ∑ k ∈ Finset.Icc 2 (m + 1),
        ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : R) *
          ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
            (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
            ∏ i : Fin k, x (c i) := by
    have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (2 * m + 2) := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      congr 1
      · rw [map_smul, smul_eq_mul, pow_one, show 2 * m + 2 = (2 * m + 1) + 1 by omega]
        simp only [S, PowerSeries.coeff_succ_X_mul, coeff_oddSeries_odd, Nat.choose_one_right,
          pow_one]
        push_cast; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, hS_pow k]
    · intro k hk hk_not
      rw [map_smul, smul_eq_mul]
      simp only [Finset.mem_Icc, not_and, not_le] at hk_not
      by_cases h0 : k = 0
      · subst h0; rw [hk0, mul_zero]
      · rw [hkgt k (hk_not (by omega)), mul_zero]
  rw [hsum_split]
  -- Compare with 2*(2*m+1) * (x m + aeval x (invPoly m))
  unfold invPoly
  simp only [map_smul, map_sum, map_prod, MvPolynomial.aeval_X]
  rw [mul_add ((2 * (2 * m + 1) : ℕ) : R)]
  congr 1
  symm
  have hcast : ((2 * (2 * m + 1) : ℕ) : R) = (2 * (2 * (m : ℚ) + 1)) • (1 : R) := by
    rw [Algebra.smul_def, mul_one, map_mul, map_ofNat, map_add, map_mul, map_ofNat,
      map_natCast, map_one]
    push_cast; ring
  have hne : (2 * (2 * (m : ℚ) + 1)) ≠ 0 := by positivity
  rw [hcast, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_natCast]

/-- Delmastro's functional equation (existence and uniqueness) and Lagrange inversion equivalence. -/
theorem delmastro_and_lagrange [Algebra ℚ R] (x : ℕ → R) :
    (∀ f : PowerSeries R, PowerSeries.constantCoeff f = 0 →
      (f + (oddSeries x).subst
        (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * f)) 1) = 0 ↔
        f = delmastroSeries x)) ∧
    (∀ I : ℕ → R,
      oddSeries x = (oddSeries I).subst
        (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * oddSeries x)) 1) ↔
      ∀ m, x m = -MvPolynomial.aeval x (invPoly m) + I m) := by
  let g : PowerSeries R := oddSeries x
  let Φ : PowerSeries R := 1 + (2 : ℕ) • (PowerSeries.X * g)
  have hΦ : PowerSeries.constantCoeff Φ = 1 := constantCoeff_one_add_two_X_mul g
  let Φinv : PowerSeries R := PowerSeries.invOfUnit Φ 1
  have hΦmul : Φ * Φinv = 1 := PowerSeries.mul_invOfUnit Φ 1 (by simpa using hΦ)
  have hΦmul' : Φinv * Φ = 1 := PowerSeries.invOfUnit_mul Φ 1 (by simpa using hΦ)
  let w : PowerSeries R := PowerSeries.X * Φinv
  have hw_const : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hw_subst : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw_const
  have hw1 : IsUnit (PowerSeries.coeff 1 w) := by
    simp [w, Φinv, PowerSeries.coeff_succ_X_mul, PowerSeries.constantCoeff_invOfUnit]
  let u : PowerSeries R := w.substInvOfIsUnit hw1
  have hu_const : PowerSeries.constantCoeff u = 0 := PowerSeries.constantCoeff_substInvOfIsUnit w hw1
  have hu_subst : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu_const
  have hu_one : PowerSeries.coeff 1 u = 1 := by
    have h1 := PowerSeries.coeff_one_substInvOfIsUnit w hw1
    have hw1_eq : PowerSeries.coeff 1 w = 1 := by
      simp [w, Φinv, PowerSeries.coeff_succ_X_mul, PowerSeries.constantCoeff_invOfUnit]
    have hu_unit : hw1.unit = 1 := Units.ext (by simpa using hw1_eq)
    rw [show u = w.substInvOfIsUnit hw1 from rfl, h1, hu_unit]
    simp
  let f₀ : PowerSeries R := -(g.subst u)
  -- Step A: u = X * invOfUnit (1 + 2 • (X * f₀)) 1
  have hu_eq_expr : u = PowerSeries.X * PowerSeries.invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1 := by
    have hwΦ : w * Φ = PowerSeries.X := by
      change (PowerSeries.X * Φinv) * Φ = PowerSeries.X
      rw [mul_assoc, hΦmul', mul_one]
    have hsub := congrArg (PowerSeries.subst u) hwΦ
    rw [PowerSeries.subst_mul hu_subst, PowerSeries.subst_substInvOfIsUnit_right w hw_const hw1,
      PowerSeries.subst_X hu_subst] at hsub
    have hΦu : Φ.subst u = 1 + (2 : ℕ) • (u * (-f₀)) := by
      have hΦ' : Φ = PowerSeries.C 1 + PowerSeries.C 2 * (PowerSeries.X * g) := by
        simp only [Φ, nsmul_eq_mul, Nat.cast_ofNat, map_one, map_ofNat]
      rw [hΦ', PowerSeries.subst_add hu_subst, PowerSeries.subst_C,
        PowerSeries.subst_mul hu_subst, PowerSeries.subst_C,
        PowerSeries.subst_mul hu_subst, PowerSeries.subst_X hu_subst]
      simp only [f₀, neg_neg, nsmul_eq_mul, Nat.cast_ofNat]
      rfl
    rw [hΦu] at hsub
    have hXu : u * (1 + (2 : ℕ) • (PowerSeries.X * f₀)) = PowerSeries.X := by
      -- hsub : X * (1 + 2 • (u * (-f₀))) = u
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsub ⊢
      linear_combination -hsub
    have hinv_mul := PowerSeries.mul_invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1
      (by simpa using constantCoeff_one_add_two_X_mul f₀)
    calc
      u = u * ((1 + (2 : ℕ) • (PowerSeries.X * f₀)) *
            PowerSeries.invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1) := by
          rw [hinv_mul, mul_one]
      _ = (u * (1 + (2 : ℕ) • (PowerSeries.X * f₀))) *
            PowerSeries.invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1 := by ring
      _ = PowerSeries.X * PowerSeries.invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1 := by
          rw [hXu]
  -- Step B: f₀ solves Delmastro's equation
  have hf₀_solves :
      f₀ + g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 + (2 : ℕ) • (PowerSeries.X * f₀)) 1) = 0 := by
    rw [← hu_eq_expr]
    simp [f₀]
  -- Step C: f₀ = delmastroSeries x via lagrange_inv_coeff
  have hf₀_eq : f₀ = delmastroSeries x := by
    let U : PowerSeries R := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) u
    have hU_const : PowerSeries.constantCoeff U = 1 := by
      simpa [U, PowerSeries.constantCoeff_mk] using hu_one
    let H : PowerSeries R := PowerSeries.invOfUnit U 1
    have hu_eq : u = PowerSeries.X * U := by
      ext k
      cases k with
      | zero => simp [hu_const]
      | succ k => simp [U, PowerSeries.coeff_succ_X_mul]
    have hH_eq : H = 1 + (2 : ℕ) • (PowerSeries.X * f₀) := by
      have hXu : PowerSeries.X * U * (1 + (2 : ℕ) • (PowerSeries.X * f₀)) = PowerSeries.X := by
        rw [← hu_eq, hu_eq_expr, mul_assoc,
          PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_one_add_two_X_mul f₀), mul_one]
      have hU_mul : U * (1 + (2 : ℕ) • (PowerSeries.X * f₀)) = 1 := by
        ext k
        have h := congrArg (PowerSeries.coeff (k + 1)) hXu
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul] at h
        simpa [PowerSeries.coeff_X] using h
      calc
        H = H * (U * (1 + (2 : ℕ) • (PowerSeries.X * f₀))) := by rw [hU_mul, mul_one]
        _ = (H * U) * (1 + (2 : ℕ) • (PowerSeries.X * f₀)) := by ring
        _ = 1 + (2 : ℕ) • (PowerSeries.X * f₀) := by
            rw [PowerSeries.invOfUnit_mul U 1 (by simpa using hU_const), one_mul]
    have hlag := lagrange_inv_coeff Φ hΦ
    have hΦ_odd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) Φ = 0 := by
      intro k
      have hΦ' : Φ = 1 + PowerSeries.C (2 : R) * (PowerSeries.X * g) := by
        simp [Φ, nsmul_eq_mul, map_ofNat]
      rw [hΦ', map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_oddSeries_even, mul_zero]
    ext n
    cases n with
    | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp only [f₀, delmastroSeries, map_neg, constantCoeff_oddSeries]
        rw [ps_constantCoeff_subst hu_const]
        simp [g, constantCoeff_oddSeries]
    | succ n =>
        have hn1 : 1 ≤ n + 1 := by omega
        have hL := hlag (n + 1) hn1
        -- hL : ((n + 1 : ℚ) • coeff (n + 2) H) = -coeff (n + 2) (Φ ^ (n + 1))
        have hH_coeff : PowerSeries.coeff (n + 2) H = (2 : ℚ) • PowerSeries.coeff (n + 1) f₀ := by
          rw [hH_eq]
          simp only [map_add, PowerSeries.coeff_one, show n + 2 ≠ 0 by omega, ↓reduceIte, zero_add,
            PowerSeries.coeff_succ_X_mul, map_nsmul]
          rw [two_smul, two_smul]
        rw [hH_coeff, smul_smul] at hL
        rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · -- n + 1 = 2 * m (m ≥ 1)
          have hodd : n + 2 = 2 * m + 1 := by omega
          have h0 : PowerSeries.coeff (n + 2) (Φ ^ (n + 1)) = 0 := by
            rw [hodd]; exact coeff_pow_even_odd_eq_zero hΦ_odd (n + 1) m
          rw [h0, neg_zero] at hL
          have hne : (((n + 1 : ℕ) : ℚ) * 2) ≠ 0 := by positivity
          have hf0_zero : PowerSeries.coeff (n + 1) f₀ = 0 := by
            have h := congrArg (fun z => (((n + 1 : ℕ) : ℚ) * 2)⁻¹ • z) hL
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h
            exact h
          rw [hf0_zero, show n + 1 = 2 * m by omega]
          simp [delmastroSeries, coeff_oddSeries_even]
        · -- n + 1 = 2 * m + 1
          have h2m1 : n + 1 = 2 * m + 1 := hm
          have h2m2 : n + 2 = 2 * m + 2 := by omega
          have hL1 : (((2 * m + 1 : ℕ) : ℚ) * 2) • PowerSeries.coeff (2 * m + 1) f₀ =
              -PowerSeries.coeff (2 * m + 2) (Φ ^ (2 * m + 1)) := by
            simpa [h2m1, h2m2] using hL
          rw [coeff_pow_odd_Phi x m] at hL1
          have hne : (((2 * m + 1 : ℕ) : ℚ) * 2) ≠ 0 := by positivity
          have hf0_val : PowerSeries.coeff (2 * m + 1) f₀ =
              -(x m + MvPolynomial.aeval x (invPoly m)) := by
            have hL' : (((2 * m + 1 : ℕ) : ℚ) * 2) • PowerSeries.coeff (2 * m + 1) f₀ =
                (((2 * m + 1 : ℕ) : ℚ) * 2) • (-(x m + MvPolynomial.aeval x (invPoly m))) := by
              rw [hL1, smul_neg]
              congr 1
              rw [Algebra.smul_def, map_mul, map_natCast, map_ofNat]
              push_cast; ring
            have h := congrArg (fun z => (((2 * m + 1 : ℕ) : ℚ) * 2)⁻¹ • z) hL'
            rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h
            exact h
          rw [h2m1, hf0_val]
          simp [delmastroSeries, coeff_oddSeries_odd]
  -- Assemble both parts of the theorem!
  constructor
  · intro f _
    constructor
    · intro hf
      rw [← hf₀_eq]
      exact delmastro_unique x hf hf₀_solves
    · intro hf
      rw [hf, ← hf₀_eq]
      exact hf₀_solves
  · intro I
    -- We have g = (-f₀).subst w = (-delmastroSeries x).subst w!
    have hg_eq : g = (-delmastroSeries x).subst w := by
      rw [← hf₀_eq]
      simp only [f₀, neg_neg]
      rw [PowerSeries.subst_comp_subst_apply hu_subst hw_subst,
        PowerSeries.subst_substInvOfIsUnit_left w hw_const hw1, PowerSeries.X_subst]
    constructor
    · intro hEq
      have h1 : (oddSeries I).subst w = (-delmastroSeries x).subst w := by
        have hEq' : g = (oddSeries I).subst w := hEq
        rw [← hEq', hg_eq]
      have h2 := congrArg (PowerSeries.subst u) h1
      rw [PowerSeries.subst_comp_subst_apply hw_subst hu_subst,
        PowerSeries.subst_comp_subst_apply hw_subst hu_subst,
        PowerSeries.subst_substInvOfIsUnit_right w hw_const hw1,
        PowerSeries.X_subst, PowerSeries.X_subst] at h2
      intro m
      have hm := congrArg (PowerSeries.coeff (2 * m + 1)) h2
      simp only [delmastroSeries, neg_neg, coeff_oddSeries_odd] at hm
      linear_combination -hm
    · intro hrec
      have hI : oddSeries I = -delmastroSeries x := by
        simp only [delmastroSeries, neg_neg]
        congr 1
        funext m
        linear_combination -(hrec m)
      rw [hI, ← hg_eq]

end Section2

/-! ## Section 3: Explicit low-order polynomials `P_1, P_3, P_5` and `Q_1, Q_3, Q_5, Q_7` -/

section Section3

lemma diffPoly_C (c : ℤ) : diffPoly (MvPolynomial.C c) = 0 := by
  simp [diffPoly]

lemma diffPoly_X (k : ℕ) : diffPoly (MvPolynomial.X k) = MvPolynomial.X (k + 1) := by
  unfold diffPoly
  rw [MvPolynomial.vars_X, Finset.sum_singleton, MvPolynomial.pderiv_X_self, one_mul]

lemma diffPoly_neg (p : MvPolynomial ℕ ℤ) : diffPoly (-p) = -diffPoly p := by
  have h : diffPoly (p + -p) = 0 := by simp [diffPoly]
  rw [diffPoly_add] at h
  exact eq_neg_of_add_eq_zero_right h

lemma diffPoly_sub (p q : MvPolynomial ℕ ℤ) : diffPoly (p - q) = diffPoly p - diffPoly q := by
  rw [sub_eq_add_neg, diffPoly_add, diffPoly_neg, ← sub_eq_add_neg]

lemma diffPoly_mul (p q : MvPolynomial ℕ ℤ) :
    diffPoly (p * q) = diffPoly p * q + p * diffPoly q := by
  classical
  have hsub : (p * q).vars ⊆ p.vars ∪ q.vars := MvPolynomial.vars_mul p q
  rw [diffPoly_eq_sum_of_subset (p * q) (p.vars ∪ q.vars) hsub,
    diffPoly_eq_sum_of_subset p (p.vars ∪ q.vars) Finset.subset_union_left,
    diffPoly_eq_sum_of_subset q (p.vars ∪ q.vars) Finset.subset_union_right,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.pderiv_mul]
  ring

lemma diffPoly_smul (c : ℤ) (p : MvPolynomial ℕ ℤ) : diffPoly (c • p) = c • diffPoly p := by
  rw [← MvPolynomial.C_mul', diffPoly_mul, diffPoly_C, zero_mul, zero_add, MvPolynomial.C_mul']

lemma diffPoly_pow (p : MvPolynomial ℕ ℤ) (n : ℕ) :
    diffPoly (p ^ n) = (n : ℤ) • (p ^ (n - 1) * diffPoly p) := by
  induction n with
  | zero =>
      rw [pow_zero, show (1 : MvPolynomial ℕ ℤ) = MvPolynomial.C 1 from rfl, diffPoly_C]
      simp
  | succ n ih =>
      rw [pow_succ, diffPoly_mul, ih]
      cases n with
      | zero =>
          simp only [pow_zero, one_mul, Nat.sub_self, zero_smul, Nat.cast_zero,
            Nat.cast_one, one_smul, zero_add, zero_mul]
      | succ n =>
          simp only [Nat.add_sub_cancel, zsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          rw [pow_succ]
          push_cast
          ring

lemma kdvPoly_explicit :
    kdvPoly 0 = MvPolynomial.X 0 ∧
    kdvPoly 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ∧
    kdvPoly 2 = 2 * MvPolynomial.X 0 ^ 3 - 5 * MvPolynomial.X 1 ^ 2 -
      6 * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 4 := by
  have hR1 : riccatiPoly 1 = MvPolynomial.X 0 := by rw [riccatiPoly]
  have hR2 : riccatiPoly 2 = MvPolynomial.X 1 := by
    rw [riccatiPoly, hR1, diffPoly_X]; simp
  have hR3 : riccatiPoly 3 = MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 := by
    rw [riccatiPoly, hR2, diffPoly_X, Fin.sum_univ_one]
    simp [hR1]; ring
  have hR4 : riccatiPoly 4 = MvPolynomial.X 3 - 4 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [riccatiPoly, hR3, diffPoly_sub, diffPoly_X, diffPoly_pow, diffPoly_X, Fin.sum_univ_two]
    simp [hR1, hR2, zsmul_eq_mul]; ring
  have hR5 : riccatiPoly 5 =
      2 * MvPolynomial.X 0 ^ 3 - 5 * MvPolynomial.X 1 ^ 2 -
        6 * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 4 := by
    rw [riccatiPoly, hR4, diffPoly_sub, diffPoly_X, show (4 : MvPolynomial ℕ ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 =
      (4 : ℤ) • (MvPolynomial.X 0 * MvPolynomial.X 1) by simp [zsmul_eq_mul]; ring,
      diffPoly_smul, diffPoly_mul, diffPoly_X, diffPoly_X, Fin.sum_univ_three]
    simp [hR1, hR2, hR3, zsmul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp [kdvPoly, hR1]
  · simp [kdvPoly, hR3]
  · simp [kdvPoly, hR5]

/-- Polynomial identity for computing `invPoly m` as a single power-series coefficient! -/
lemma invPoly_eq_coeff_pow (m : ℕ) :
    ((2 * (2 * m + 1) : ℕ) : MvPolynomial ℕ ℚ) * (MvPolynomial.X m + invPoly m) =
      PowerSeries.coeff (2 * m + 2)
        ((1 + (2 : ℕ) • (PowerSeries.X * oddSeries (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) ^ (2 * m + 1)) := by
  have h := coeff_pow_odd_Phi (R := MvPolynomial ℕ ℚ) (fun j => MvPolynomial.X j) m
  have haeval : MvPolynomial.aeval (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) (invPoly m) = invPoly m :=
    MvPolynomial.aeval_X_left_apply (invPoly m)
  rw [haeval] at h
  exact h.symm

/-- Truncated polynomial version of `invPoly_eq_coeff_pow` for fast ring computation of `Q_1..Q_7`. -/
lemma invPoly_eq_poly_coeff (m : ℕ) :
    ((2 * (2 * m + 1) : ℕ) : MvPolynomial ℕ ℚ) * (MvPolynomial.X m + invPoly m) =
      Polynomial.coeff
        ((1 + 2 * ∑ j ∈ Finset.range (m + 1), Polynomial.C (MvPolynomial.X j : MvPolynomial ℕ ℚ) * Polynomial.X ^ (j + 1)) ^ (2 * m + 1))
        (m + 1) := by
  -- Prove directly by add_pow on the polynomial and comparing with invPoly definition!
  let T : Polynomial (MvPolynomial ℕ ℚ) :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (j + 1)
  have hT_pow : ∀ k : ℕ, ∀ M : ℕ, M ≤ m + 1 →
      Polynomial.coeff (T ^ k) M =
        ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
          (fun c => (∑ i : Fin k, (c i + 1)) = M),
          ∏ i : Fin k, MvPolynomial.X (c i) := by
    intro k
    induction k with
    | zero =>
        intro M _
        cases M with
        | zero => simp
        | succ M =>
            simp only [pow_zero, Polynomial.coeff_one, show M + 1 ≠ 0 by omega, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun c hc => ?_
            have := (Finset.mem_filter.mp hc).2
            simp at this
    | succ k ih =>
        intro M hM
        rw [pow_succ, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Polynomial.coeff (T ^ k) i * Polynomial.coeff T j)]
        have hT_coeff : ∀ r : ℕ, r ≤ m + 1 →
            Polynomial.coeff T r = if r = 0 then 0 else MvPolynomial.X (r - 1) := by
          intro r hr
          simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          cases r with
          | zero =>
              simp
          | succ r =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [Finset.sum_eq_single r]
              · simp
              · intro b _ hbr; simp [Ne.symm hbr]
              · intro hr'; exact absurd (Finset.mem_range.mpr (by omega)) hr'
        -- Drop r = M (where M - r = 0), reindex a = M - r - 1 ∈ range M
        rw [Finset.sum_range_succ, Nat.sub_self, hT_coeff 0 (by omega)]
        simp only [↓reduceIte, mul_zero, add_zero]
        have hreidx :
            ∑ b ∈ Finset.range M, Polynomial.coeff (T ^ k) b * Polynomial.coeff T (M - b) =
            ∑ a ∈ Finset.range M, Polynomial.coeff (T ^ k) (M - (a + 1)) * MvPolynomial.X a := by
          refine Finset.sum_bij (fun b _ => M - 1 - b)
            (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
            (fun b₁ hb₁ b₂ hb₂ heq => by
              have h1 := Finset.mem_range.mp hb₁; have h2 := Finset.mem_range.mp hb₂; omega)
            (fun a ha => ⟨M - 1 - a, Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega),
              by have := Finset.mem_range.mp ha; omega⟩)
            (fun b hb => by
              have hbM := Finset.mem_range.mp hb
              rw [hT_coeff (M - b) (by omega)]
              simp only [show M - b ≠ 0 by omega, ↓reduceIte]
              rw [show M - (M - 1 - b + 1) = b by omega, show M - b - 1 = M - 1 - b by omega])
        rw [hreidx]
        have hsum_eq : ∑ a ∈ Finset.range M, Polynomial.coeff (T ^ k) (M - (a + 1)) * MvPolynomial.X a =
            ∑ a ∈ Finset.range M,
              (∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
                (fun c => (∑ i : Fin k, (c i + 1)) = M - (a + 1)),
                ∏ i : Fin k, MvPolynomial.X (c i)) * MvPolynomial.X a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [ih (M - (a + 1)) (by omega)]
        rw [hsum_eq]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun c : Fin (k + 1) → ℕ => c (Fin.last k))
          (t := Finset.range M)
          (fun c hc => by
            have hsum := (Finset.mem_filter.mp hc).2
            have hle : c (Fin.last k) + 1 ≤ ∑ i : Fin (k + 1), (c i + 1) :=
              Finset.single_le_sum (f := fun i : Fin (k + 1) => c i + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k))
            exact Finset.mem_range.mpr (by omega))]
        refine Finset.sum_congr rfl fun a ha => ?_
        have haM := Finset.mem_range.mp ha
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun c _ => fun i : Fin k => c i.castSucc)
          (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun c' hc' => ?_) (fun c hc => ?_)
        · rcases Finset.mem_filter.mp hc with ⟨hc_f, hlast⟩
          rcases Finset.mem_filter.mp hc_f with ⟨hc_pi, hsum⟩
          rw [Fin.sum_univ_castSucc, hlast] at hsum
          refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
          rw [Fintype.mem_piFinset] at hc_pi ⊢
          intro i; exact hc_pi i.castSucc
        · rcases Finset.mem_filter.mp hc₁ with ⟨_, hl₁⟩
          rcases Finset.mem_filter.mp hc₂ with ⟨_, hl₂⟩
          funext i
          refine Fin.lastCases ?_ (fun j => congrFun heq j) i
          rw [hl₁, hl₂]
        · rcases Finset.mem_filter.mp hc' with ⟨hc'_pi, hsum'⟩
          let c : Fin (k + 1) → ℕ := Fin.snoc c' a
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Fintype.mem_piFinset] at hc'_pi ⊢
            intro i
            refine Fin.lastCases ?_ (fun j => by simpa [c] using hc'_pi j) i
            simp only [c, Fin.snoc_last, Finset.mem_Iic]; omega
          · rw [Fin.sum_univ_castSucc]; simp only [c, Fin.snoc_castSucc, Fin.snoc_last]; omega
          · simp [c]
          · funext j; simp [c]
        · rcases Finset.mem_filter.mp hc with ⟨_, hlast⟩
          rw [Fin.prod_univ_castSucc, hlast]
  have h1 : (1 + 2 * T) ^ (2 * m + 1) =
      ∑ k ∈ Finset.range (2 * m + 2),
        Polynomial.C ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : MvPolynomial ℕ ℚ) * T ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_pow]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  rw [h1, Polynomial.finsetSum_coeff]
  have hk0 : Polynomial.coeff (T ^ 0) (m + 1) = 0 := by
    simp [Polynomial.coeff_one]
  have hkgt : ∀ k, m + 1 < k → Polynomial.coeff (T ^ k) (m + 1) = 0 := by
    intro k hk
    rw [hT_pow k (m + 1) le_rfl]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hsum := (Finset.mem_filter.mp hc).2
    have hge : k ≤ ∑ i : Fin k, (c i + 1) := by
      calc
        k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, (c i + 1) := Finset.sum_le_sum fun i _ => by omega
    omega
  have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (2 * m + 2) := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Polynomial.coeff_C_mul]
    rw [pow_one, hT_pow 1 (m + 1) le_rfl]
    have h1_sum : ∑ c ∈ (Fintype.piFinset fun _ : Fin 1 => Finset.Iic m).filter
        (fun c => (∑ i : Fin 1, (c i + 1)) = m + 1), ∏ i : Fin 1, (MvPolynomial.X (c i) : MvPolynomial ℕ ℚ) =
        MvPolynomial.X m := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => m)]
      · simp
      · intro c hc hne
        exfalso; apply hne
        have hsum := (Finset.mem_filter.mp hc).2
        simp only [Fin.sum_univ_one] at hsum
        funext i; fin_cases i
        have h0 : c 0 = m := by omega
        exact h0
      · intro hnot
        exfalso; apply hnot
        simp [Fintype.mem_piFinset]
    rw [h1_sum]
    have hQ : ((2 * (2 * m + 1) : ℕ) : MvPolynomial ℕ ℚ) * invPoly m =
        ∑ k ∈ Finset.Icc 2 (m + 1),
          ((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : MvPolynomial ℕ ℚ) *
            ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
              (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
              ∏ i : Fin k, MvPolynomial.X (c i) := by
      unfold invPoly
      rw [mul_smul_comm, MvPolynomial.smul_eq_C_mul,
        show ((2 * (2 * m + 1) : ℕ) : MvPolynomial ℕ ℚ) = MvPolynomial.C ((2 * (2 * m + 1) : ℕ) : ℚ) by
          simp [map_ofNat],
        ← mul_assoc, ← map_mul]
      have hne : (2 * (2 * m + 1) : ℚ) ≠ 0 := by positivity
      have h1' : ((2 * (2 * m + 1) : ℚ)⁻¹ * ((2 * (2 * m + 1) : ℕ) : ℚ)) = 1 := by
        push_cast; field_simp
      rw [h1', map_one, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      simp [map_mul, map_pow, map_ofNat]
    rw [mul_add, hQ]
    congr 1
    · simp only [Nat.choose_one_right, pow_one]; push_cast; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT_pow k (m + 1) le_rfl]
  · intro k _ hk_not
    rw [Polynomial.coeff_C_mul]
    simp only [Finset.mem_Icc, not_and, not_le] at hk_not
    by_cases h0 : k = 0
    · subst h0; rw [hk0, mul_zero]
    · rw [hkgt k (hk_not (by omega)), mul_zero]

lemma invPoly_explicit :
    invPoly 0 = 0 ∧
    invPoly 1 = 2 * MvPolynomial.X 0 ^ 2 ∧
    invPoly 2 = 8 * MvPolynomial.X 0 ^ 3 + 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
    invPoly 3 = 40 * MvPolynomial.X 0 ^ 4 + 60 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      6 * MvPolynomial.X 1 ^ 2 + 12 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
  have cancel_nat : ∀ (n : ℕ) (p q : MvPolynomial ℕ ℚ), n ≠ 0 →
      (n : MvPolynomial ℕ ℚ) * p = (n : MvPolynomial ℕ ℚ) * q → p = q := by
    intro n p q hn h
    have h1 := congrArg (fun r => ((n : ℚ)⁻¹) • r) h
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hCn : (n : MvPolynomial ℕ ℚ) = MvPolynomial.C (n : ℚ) := by simp
    rw [hCn, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hnQ, map_one, one_mul, one_mul] at h1
    exact h1
  have hc_pow : ∀ (P Q : Polynomial (MvPolynomial ℕ ℚ)),
      Polynomial.coeff (P * Q) 0 = P.coeff 0 * Q.coeff 0 ∧
      Polynomial.coeff (P * Q) 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 ∧
      Polynomial.coeff (P * Q) 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 ∧
      Polynomial.coeff (P * Q) 3 = P.coeff 0 * Q.coeff 3 + P.coeff 1 * Q.coeff 2 +
        P.coeff 2 * Q.coeff 1 + P.coeff 3 * Q.coeff 0 ∧
      Polynomial.coeff (P * Q) 4 = P.coeff 0 * Q.coeff 4 + P.coeff 1 * Q.coeff 3 +
        P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 + P.coeff 4 * Q.coeff 0 := by
    intro P Q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)];
       simp [Finset.sum_range_succ]; try ring)
  have h0 : invPoly 0 = 0 := by simp [invPoly]
  have h1 : invPoly 1 = 2 * MvPolynomial.X 0 ^ 2 := by
    have hc := invPoly_eq_poly_coeff 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hc
    let A : Polynomial (MvPolynomial ℕ ℚ) :=
      1 + Polynomial.C (2 * MvPolynomial.X 0) * Polynomial.X ^ 1 +
        Polynomial.C (2 * MvPolynomial.X 1) * Polynomial.X ^ 2
    have hA : (1 + 2 * (Polynomial.C (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) * Polynomial.X ^ 1 +
        Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2)) = A := by
      simp only [A, map_mul, map_ofNat]; ring
    rw [hA, show A ^ 3 = A * A * A by ring] at hc
    have hA_c : A.coeff 0 = 1 ∧ A.coeff 1 = 2 * MvPolynomial.X 0 ∧ A.coeff 2 = 2 * MvPolynomial.X 1 := by
      simp [A, mul_assoc, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h2' := hc_pow A A
    have h3' := hc_pow (A * A) A
    rw [h3'.2.2.1, h2'.1, h2'.2.1, h2'.2.2.1, hA_c.1, hA_c.2.1, hA_c.2.2] at hc
    exact cancel_nat 6 _ _ (by norm_num) (by push_cast at hc ⊢; linear_combination hc)
  have h2 : invPoly 2 = 8 * MvPolynomial.X 0 ^ 3 + 8 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have hc := invPoly_eq_poly_coeff 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hc
    let A : Polynomial (MvPolynomial ℕ ℚ) :=
      1 + Polynomial.C (2 * MvPolynomial.X 0) * Polynomial.X ^ 1 +
        Polynomial.C (2 * MvPolynomial.X 1) * Polynomial.X ^ 2 +
        Polynomial.C (2 * MvPolynomial.X 2) * Polynomial.X ^ 3
    have hA : (1 + 2 * (Polynomial.C (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) * Polynomial.X ^ 1 +
        Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.X 2) * Polynomial.X ^ 3)) = A := by
      simp only [A, map_mul, map_ofNat]; ring
    rw [hA, show A ^ 5 = A * A * (A * A) * A by ring] at hc
    have hA_c : A.coeff 0 = 1 ∧ A.coeff 1 = 2 * MvPolynomial.X 0 ∧
        A.coeff 2 = 2 * MvPolynomial.X 1 ∧ A.coeff 3 = 2 * MvPolynomial.X 2 := by
      simp [A, mul_assoc, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h2' := hc_pow A A
    have h4' := hc_pow (A * A) (A * A)
    have h5' := hc_pow (A * A * (A * A)) A
    rw [h5'.2.2.2.1, h4'.1, h4'.2.1, h4'.2.2.1, h4'.2.2.2.1,
      h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1,
      hA_c.1, hA_c.2.1, hA_c.2.2.1, hA_c.2.2.2] at hc
    exact cancel_nat 10 _ _ (by norm_num) (by push_cast at hc ⊢; linear_combination hc)
  have h3 : invPoly 3 = 40 * MvPolynomial.X 0 ^ 4 + 60 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      6 * MvPolynomial.X 1 ^ 2 + 12 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
    have hc := invPoly_eq_poly_coeff 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hc
    let A : Polynomial (MvPolynomial ℕ ℚ) :=
      1 + Polynomial.C (2 * MvPolynomial.X 0) * Polynomial.X ^ 1 +
        Polynomial.C (2 * MvPolynomial.X 1) * Polynomial.X ^ 2 +
        Polynomial.C (2 * MvPolynomial.X 2) * Polynomial.X ^ 3 +
        Polynomial.C (2 * MvPolynomial.X 3) * Polynomial.X ^ 4
    have hA : (1 + 2 * (Polynomial.C (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) * Polynomial.X ^ 1 +
        Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.X 2) * Polynomial.X ^ 3 +
        Polynomial.C (MvPolynomial.X 3) * Polynomial.X ^ 4)) = A := by
      simp only [A, map_mul, map_ofNat]; ring
    rw [hA, show A ^ 7 = A * A * (A * A) * (A * A * A) by ring] at hc
    have hA_c : A.coeff 0 = 1 ∧ A.coeff 1 = 2 * MvPolynomial.X 0 ∧
        A.coeff 2 = 2 * MvPolynomial.X 1 ∧ A.coeff 3 = 2 * MvPolynomial.X 2 ∧
        A.coeff 4 = 2 * MvPolynomial.X 3 := by
      simp [A, mul_assoc, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h2' := hc_pow A A
    have h3' := hc_pow (A * A) A
    have h4' := hc_pow (A * A) (A * A)
    have h7' := hc_pow (A * A * (A * A)) (A * A * A)
    rw [h7'.2.2.2.2, h4'.1, h4'.2.1, h4'.2.2.1, h4'.2.2.2.1, h4'.2.2.2.2,
      h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2.1, h3'.2.2.2.2,
      h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1, h2'.2.2.2.2,
      hA_c.1, hA_c.2.1, hA_c.2.2.1, hA_c.2.2.2.1, hA_c.2.2.2.2] at hc
    exact cancel_nat 14 _ _ (by norm_num) (by push_cast at hc ⊢; linear_combination hc)
  exact ⟨h0, h1, h2, h3⟩

end Section3

/-! ## Section 4: All-orders singular inverse-square identity for all `ν ∈ ℂ` -/

section Section4

/-- Singular evaluation sequence `a_k(ν) = (-1)^k (k+1)! (ν^2 - 1/4)` for `q(x) = (ν^2 - 1/4)/x^2`. -/
noncomputable def singSeq {K : Type*} [Field K] (ν : K) (k : ℕ) : K :=
  ((-1 : K) ^ k) * (Nat.factorial (k + 1) : K) * (ν ^ 2 - 1 / 4)

lemma singSeq_succ {K : Type*} [Field K] (ν : K) (k : ℕ) :
    singSeq ν (k + 1) = -((k + 2 : ℕ) : K) * singSeq ν k := by
  unfold singSeq
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

/-- Value of `riccatiPoly n` at `singSeq ν`. -/
noncomputable def singRiccati {K : Type*} [Field K] (ν : K) (n : ℕ) : K :=
  MvPolynomial.aeval (singSeq ν) (riccatiPoly n)

lemma singRiccati_one {K : Type*} [Field K] (ν : K) :
    singRiccati ν 1 = ν ^ 2 - 1 / 4 := by
  simp [singRiccati, riccatiPoly, singSeq]

lemma singRiccati_rec {K : Type*} [Field K] (ν : K) (n : ℕ) :
    singRiccati ν (n + 2) =
      -((n + 2 : ℕ) : K) * singRiccati ν (n + 1) -
        ∑ j : Fin n, singRiccati ν (j.1 + 1) * singRiccati ν (n - j.1) := by
  unfold singRiccati
  rw [riccatiPoly, map_sub, map_sum]
  congr 1
  · exact aeval_diffPoly_of_isKdVQuasiHomog (isKdVQuasiHomog_riccatiPoly (n + 1) (by omega))
      (singSeq ν) (singSeq_succ ν)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]

lemma singularKdVCoeff_eq {K : Type*} [Field K] (ν : K) (m : ℕ) :
    singularKdVCoeff ν m = (-1 : K) ^ m * singRiccati ν (2 * m + 1) := by
  unfold singularKdVCoeff kdvPoly singRiccati singSeq
  rw [map_smul, zsmul_eq_mul]
  push_cast
  rfl

lemma hankelCoeff_zero (ν : ℂ) : hankelCoeff ν 0 = 1 := by
  simp [hankelCoeff]

lemma hankelCoeff_succ (ν : ℂ) (k : ℕ) :
    hankelCoeff ν (k + 1) =
      (4 * ν ^ 2 - ((2 * k + 1 : ℕ) : ℂ) ^ 2) / (8 * ((k + 1 : ℕ) : ℂ)) * hankelCoeff ν k := by
  unfold hankelCoeff
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h3 : (8 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast at h1 ⊢
  field_simp
  ring

lemma constantCoeff_hankelSeries (ν : ℂ) :
    PowerSeries.constantCoeff (hankelSeries ν) = 1 := by
  simp [hankelSeries, hankelCoeff_zero]

/-- Formal ODE for `A = hankelSeries ν`:
`X^2 * d²A + (2 * X - C I) * dA = C (ν^2 - 1/4) * A`. -/
lemma hankelSeries_ode (ν : ℂ) :
    PowerSeries.X ^ 2 * PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (hankelSeries ν)) +
      (2 * PowerSeries.X - PowerSeries.C Complex.I) * PowerSeries.derivative ℂ (hankelSeries ν) =
      PowerSeries.C (ν ^ 2 - 1 / 4) * hankelSeries ν := by
  ext k
  have hcoeffA : ∀ n, PowerSeries.coeff n (hankelSeries ν) = (2 * Complex.I) ^ n * hankelCoeff ν n := by
    intro n; simp [hankelSeries]
  have hX2 : PowerSeries.coeff k (PowerSeries.X ^ 2 * PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (hankelSeries ν))) =
      ((k * (k - 1) : ℕ) : ℂ) * PowerSeries.coeff k (hankelSeries ν) := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hk : 2 ≤ k
    · simp only [hk, ↓reduceIte, PowerSeries.coeff_derivative]
      have h1 : k - 2 + 1 = k - 1 := by omega
      have h2 : k - 2 + 1 + 1 = k := by omega
      have h3 : ((k - 2 + 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
        rw [← Nat.cast_add_one, h2]
      have h4 : ((k - 2 : ℕ) : ℂ) + 1 = ((k - 1 : ℕ) : ℂ) := by
        rw [← Nat.cast_add_one, h1]
      rw [h2, h3, h4, Nat.cast_mul]
      ring
    · simp only [hk, ↓reduceIte]
      have : k * (k - 1) = 0 := by cases k with | zero => simp | succ k => cases k <;> omega
      simp [this]
  have hX1 : PowerSeries.coeff k ((2 * PowerSeries.X) * PowerSeries.derivative ℂ (hankelSeries ν)) =
      (2 * (k : ℂ)) * PowerSeries.coeff k (hankelSeries ν) := by
    rw [mul_assoc, show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast; ring
  rw [map_add, sub_mul, map_sub, hX2, hX1, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, hcoeffA k, hcoeffA (k + 1), hankelCoeff_succ, pow_succ]
  have hk_mul : ((k * (k - 1) : ℕ) : ℂ) + 2 * (k : ℂ) = (k : ℂ) * ((k : ℂ) + 1) := by
    cases k with
    | zero => simp
    | succ k => push_cast; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
    have : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simpa using this
  have hscalar :
      ((k * (k - 1) : ℕ) : ℂ) + 2 * (k : ℂ) -
        Complex.I * (((k : ℂ) + 1) * (2 * Complex.I * ((4 * ν ^ 2 - ((2 * k + 1 : ℕ) : ℂ) ^ 2) / (8 * ((k + 1 : ℕ) : ℂ))))) =
      ν ^ 2 - 1 / 4 := by
    rw [hk_mul]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  push_cast at hscalar ⊢
  linear_combination (2 * Complex.I) ^ k * hankelCoeff ν k * hscalar

/-- Logarithmic derivative `L = A' / A` of `hankelSeries ν` has exact coefficients
`coeff n L = I^(n+1) * singRiccati ν (n + 1)`. -/
lemma coeff_hankel_logDeriv (ν : ℂ) :
    let A := hankelSeries ν
    let L := PowerSeries.derivative ℂ A * PowerSeries.invOfUnit A 1
    ∀ n : ℕ, PowerSeries.coeff n L = Complex.I ^ (n + 1) * singRiccati ν (n + 1) := by
  intro A L
  have hA1 : PowerSeries.constantCoeff A = 1 := constantCoeff_hankelSeries ν
  have hAinv : A * PowerSeries.invOfUnit A 1 = 1 := PowerSeries.mul_invOfUnit A 1 (by simpa using hA1)
  have hAinv' : PowerSeries.invOfUnit A 1 * A = 1 := PowerSeries.invOfUnit_mul A 1 (by simpa using hA1)
  have hdA : PowerSeries.derivative ℂ A = L * A := by
    simp only [L, mul_assoc, hAinv', mul_one]
  have hd2A : PowerSeries.derivative ℂ (PowerSeries.derivative ℂ A) =
      (PowerSeries.derivative ℂ L + L ^ 2) * A := by
    rw [hdA, Derivation.leibniz, hdA]
    simp only [smul_eq_mul]
    ring
  have hode := hankelSeries_ode ν
  rw [hd2A, hdA] at hode
  -- Cancel unit A by multiplying on the right by invOfUnit A 1
  have hric : PowerSeries.X ^ 2 * (PowerSeries.derivative ℂ L + L ^ 2) +
      (2 * PowerSeries.X - PowerSeries.C Complex.I) * L = PowerSeries.C (ν ^ 2 - 1 / 4) := by
    have hmul := congrArg (fun f => f * PowerSeries.invOfUnit A 1) hode
    have h1 : (PowerSeries.X ^ 2 * ((PowerSeries.derivative ℂ L + L ^ 2) * A) +
        (2 * PowerSeries.X - PowerSeries.C Complex.I) * (L * A)) * PowerSeries.invOfUnit A 1 =
        PowerSeries.X ^ 2 * (PowerSeries.derivative ℂ L + L ^ 2) +
          (2 * PowerSeries.X - PowerSeries.C Complex.I) * L := by
      calc
        _ = (PowerSeries.X ^ 2 * (PowerSeries.derivative ℂ L + L ^ 2) +
              (2 * PowerSeries.X - PowerSeries.C Complex.I) * L) * (A * PowerSeries.invOfUnit A 1) := by ring
        _ = _ := by rw [hAinv, mul_one]
    have h2 : PowerSeries.C (ν ^ 2 - 1 / 4) * A * PowerSeries.invOfUnit A 1 =
        PowerSeries.C (ν ^ 2 - 1 / 4) := by
      rw [mul_assoc, hAinv, mul_one]
    exact h1.symm.trans (hmul.trans h2)
  -- Strong induction on n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (PowerSeries.coeff n) hric
    cases n with
    | zero =>
        simp only [map_add, sub_mul, map_sub, PowerSeries.coeff_X_pow_mul',
          show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          mul_zero, zero_mul, zero_sub, PowerSeries.constantCoeff_C] at hc
        -- hc : -(I * coeff 0 L) = ν^2 - 1/4
        rw [← PowerSeries.coeff_zero_eq_constantCoeff] at hc
        rw [pow_one, singRiccati_one]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination Complex.I * hc + PowerSeries.coeff 0 L * hI
    | succ n =>
        cases n with
        | zero =>
            -- n = 1
            simp only [map_add, sub_mul, map_sub, PowerSeries.coeff_X_pow_mul',
              show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_C, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hc
            have hX : PowerSeries.coeff 1 (2 * PowerSeries.X * L) = 2 * PowerSeries.coeff 0 L := by
              rw [mul_assoc, show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl,
                PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
            rw [hX, ih 0 (by omega), pow_one, singRiccati_one] at hc
            have hsr2 : singRiccati ν 2 = -2 * (ν ^ 2 - 1 / 4) := by
              have := singRiccati_rec (K := ℂ) ν 0
              simpa [singRiccati_one] using this
            rw [hsr2]
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            have hc' : Complex.I * PowerSeries.coeff 1 L = 2 * (Complex.I * (ν ^ 2 - 1 / 4)) := by
              linear_combination -hc
            calc
              PowerSeries.coeff 1 L
                = -Complex.I * (Complex.I * PowerSeries.coeff 1 L) := by
                    linear_combination PowerSeries.coeff 1 L * hI2
              _ = -Complex.I * (2 * (Complex.I * (ν ^ 2 - 1 / 4))) := by rw [hc']
              _ = Complex.I ^ 2 * (-2 * (ν ^ 2 - 1 / 4)) := by ring
        | succ n =>
            -- Index is n + 2
            have hX2 : PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * (PowerSeries.derivative ℂ L + L ^ 2)) =
                ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) L +
                  ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 L * PowerSeries.coeff p.2 L := by
              rw [PowerSeries.coeff_X_pow_mul']
              simp only [show 2 ≤ n + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, map_add,
                PowerSeries.coeff_derivative, sq, PowerSeries.coeff_mul]
              push_cast; ring
            have hX1 : PowerSeries.coeff (n + 2) (2 * PowerSeries.X * L) =
                2 * PowerSeries.coeff (n + 1) L := by
              rw [mul_assoc, show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl,
                PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
            rw [map_add, sub_mul, map_sub, hX2, hX1, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_C, if_neg (by omega)] at hc
            -- Substitute ih for n + 1 and antidiagonal n
            rw [ih (n + 1) (by omega)] at hc
            have hdiag : ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 L * PowerSeries.coeff p.2 L =
                Complex.I ^ (n + 2) * ∑ j : Fin (n + 1), singRiccati ν (j.1 + 1) * singRiccati ν (n + 1 - j.1) := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i L * PowerSeries.coeff j L),
                Fin.sum_univ_eq_sum_range (fun j => singRiccati ν (j + 1) * singRiccati ν (n + 1 - j)), Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjlt : j < n + 1 := Finset.mem_range.mp hj
              rw [ih j (by omega), ih (n - j) (by omega)]
              have hexp : Complex.I ^ (j + 1) * Complex.I ^ (n - j + 1) = Complex.I ^ (n + 2) := by
                rw [← pow_add]; congr 1; omega
              rw [show n - j + 1 = n + 1 - j by omega]
              calc
                Complex.I ^ (j + 1) * singRiccati ν (j + 1) *
                    (Complex.I ^ (n + 1 - j) * singRiccati ν (n + 1 - j))
                  = (Complex.I ^ (j + 1) * Complex.I ^ (n - j + 1)) *
                      (singRiccati ν (j + 1) * singRiccati ν (n + 1 - j)) := by
                    rw [show n - j + 1 = n + 1 - j by omega]; ring
                _ = Complex.I ^ (n + 2) * (singRiccati ν (j + 1) * singRiccati ν (n + 1 - j)) := by
                    rw [hexp]
            rw [hdiag] at hc
            rw [singRiccati_rec ν (n + 1)]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            have hpow3 : Complex.I ^ (n + 3) = Complex.I * Complex.I ^ (n + 2) := by
              rw [pow_succ']
            push_cast at hc ⊢
            linear_combination Complex.I * hc + PowerSeries.coeff (n + 2) L * hI2 -
              (∑ j : Fin (n + 1), singRiccati ν (j.1 + 1) * singRiccati ν (n + 1 - j.1)) *
                (by rw [hpow3]; ring : Complex.I ^ (n + 3) - Complex.I * Complex.I ^ (n + 2) = 0) -
              ((n : ℂ) + 3) * singRiccati ν (n + 2) *
                (by rw [hpow3]; ring : Complex.I ^ (n + 3) - Complex.I * Complex.I ^ (n + 2) = 0)

/-- Formal Wronskian identity for `hankelSeries ν`:
`A' * A(-X) - (A(-X))' * A = (∑_{m=0}^∞ 2 i c_{2m+1}(ν) X^{2m}) * A * A(-X)`. -/
lemma hankelSeries_wronskian (ν : ℂ) :
    let A : PowerSeries ℂ := hankelSeries ν
    let Am : PowerSeries ℂ := A.subst (-PowerSeries.X : PowerSeries ℂ)
    PowerSeries.derivative ℂ A * Am - PowerSeries.derivative ℂ Am * A =
      (PowerSeries.mk fun n => if n % 2 = 0 then 2 * Complex.I * singularKdVCoeff ν (n / 2) else 0) *
        A * Am := by
  intro A Am
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hA1 : PowerSeries.constantCoeff A = 1 := constantCoeff_hankelSeries ν
  let L := PowerSeries.derivative ℂ A * PowerSeries.invOfUnit A 1
  have hAinv' : PowerSeries.invOfUnit A 1 * A = 1 := PowerSeries.invOfUnit_mul A 1 (by simpa using hA1)
  have hdA : PowerSeries.derivative ℂ A = L * A := by simp only [L, mul_assoc, hAinv', mul_one]
  have hdAm : PowerSeries.derivative ℂ Am = -(L.subst (-PowerSeries.X)) * Am := by
    have h1 : PowerSeries.derivative ℂ Am =
        (PowerSeries.derivative ℂ A).subst (-PowerSeries.X) * PowerSeries.derivative ℂ (-PowerSeries.X) := by
      simpa [Am] using PowerSeries.derivative_subst (f := A) hnegX
    rw [h1, hdA, PowerSeries.subst_mul hnegX, map_neg, PowerSeries.derivative_X]
    ring
  have hsumL : L + L.subst (-PowerSeries.X) =
      PowerSeries.mk fun n => if n % 2 = 0 then 2 * Complex.I * singularKdVCoeff ν (n / 2) else 0 := by
    ext n
    have hLsub : PowerSeries.coeff n (L.subst (-PowerSeries.X)) = (-1 : ℂ) ^ n * PowerSeries.coeff n L := by
      have hrescale : L.subst (-PowerSeries.X) = PowerSeries.rescale (-1 : ℂ) L := by
        rw [PowerSeries.rescale_eq_subst]
        simp
      rw [hrescale, PowerSeries.coeff_rescale]
    rw [map_add, hLsub, coeff_hankel_logDeriv ν n, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : n = 2 * m := by omega
      subst h1
      simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * m / 2 = m by omega,
        Even.neg_one_pow (even_two_mul m), one_mul, singularKdVCoeff_eq]
      have hI2m : Complex.I ^ (2 * m + 1) = Complex.I * (-1 : ℂ) ^ m := by
        rw [pow_succ, pow_mul, Complex.I_sq]; ring
      rw [hI2m]; ring
    · have h1 : n = 2 * m + 1 := hm
      subst h1
      simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        Odd.neg_one_pow ⟨m, rfl⟩]
      ring
  rw [hdA, hdAm]
  linear_combination A * Am * hsumL

/-- Formal Hankel phase identity:
`exp(-2i ∑ I_{2m+1}^{sing}(ν) t^{2m+1}) * A_ν(-t) = A_ν(t)` in `PowerSeries ℂ`. -/
theorem hankel_phase_identity (ν : ℂ) :
    (PowerSeries.exp ℂ).subst ((-2 * Complex.I) • oddSeries (singularKdVIntegral ν)) *
      (hankelSeries ν).subst (-PowerSeries.X) = hankelSeries ν := by
  let A : PowerSeries ℂ := hankelSeries ν
  let Am : PowerSeries ℂ := A.subst (-PowerSeries.X : PowerSeries ℂ)
  let Φ : PowerSeries ℂ := (-2 * Complex.I) • oddSeries (singularKdVIntegral ν)
  have hΦ0 : PowerSeries.constantCoeff Φ = 0 := by
    simp [Φ, constantCoeff_oddSeries]
  have hΦ_subst : PowerSeries.HasSubst Φ := PowerSeries.HasSubst.of_constantCoeff_zero' hΦ0
  have hnegΦ_subst : PowerSeries.HasSubst (-Φ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hΦ0])
  have hA1 : PowerSeries.constantCoeff A = 1 := constantCoeff_hankelSeries ν
  have hAm1 : PowerSeries.constantCoeff Am = 1 := by
    rw [show Am = A.subst (-PowerSeries.X : PowerSeries ℂ) from rfl,
      ps_constantCoeff_subst (by simp), hA1]
  -- Derivative of Φ equals 2 * I * ∑ c_m t^(2m)
  have hdΦ : PowerSeries.derivative ℂ Φ =
      PowerSeries.mk fun n => if n % 2 = 0 then 2 * Complex.I * singularKdVCoeff ν (n / 2) else 0 := by
    ext n
    rw [PowerSeries.coeff_derivative]
    simp only [Φ, map_smul, smul_eq_mul, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : n = 2 * m := by omega
      subst h1
      simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * m / 2 = m by omega, coeff_oddSeries_odd,
        singularKdVIntegral]
      have hne : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hne ⊢
      field_simp
    · have h1 : n = 2 * m + 1 := hm
      subst h1
      simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_oddSeries_even, mul_zero, zero_mul]
  have hL_eq : PowerSeries.derivative ℂ A * Am - PowerSeries.derivative ℂ Am * A =
      PowerSeries.derivative ℂ Φ * A * Am := by
    rw [hdΦ]
    exact hankelSeries_wronskian ν
  -- Now let W := exp(-Φ) * A * Am⁻¹; show d(W) = 0 and constantCoeff W = 1
  let E := (PowerSeries.exp ℂ).subst Φ
  let Em := (PowerSeries.exp ℂ).subst (-Φ)
  let Aminv := PowerSeries.invOfUnit Am 1
  have hAminv : Am * Aminv = 1 := PowerSeries.mul_invOfUnit Am 1 (by simpa using hAm1)
  have hAminv' : Aminv * Am = 1 := PowerSeries.invOfUnit_mul Am 1 (by simpa using hAm1)
  have hdE : PowerSeries.derivative ℂ E = PowerSeries.derivative ℂ Φ * E := by
    have h1 := PowerSeries.derivative_subst (f := PowerSeries.exp ℂ) hΦ_subst
    rw [PowerSeries.derivative_exp] at h1
    rw [show E = (PowerSeries.exp ℂ).subst Φ from rfl, h1, mul_comm]
  have hdEm : PowerSeries.derivative ℂ Em = -(PowerSeries.derivative ℂ Φ) * Em := by
    have h1 := PowerSeries.derivative_subst (f := PowerSeries.exp ℂ) hnegΦ_subst
    rw [PowerSeries.derivative_exp, map_neg] at h1
    rw [show Em = (PowerSeries.exp ℂ).subst (-Φ) from rfl, h1, mul_comm]
  have hEEm : E * Em = 1 := by
    have hd : PowerSeries.derivative ℂ (E * Em) = 0 := by
      rw [Derivation.leibniz, hdE, hdEm]
      simp only [smul_eq_mul]; ring
    have hc : PowerSeries.constantCoeff (E * Em) = PowerSeries.constantCoeff (1 : PowerSeries ℂ) := by
      rw [map_mul, show E = (PowerSeries.exp ℂ).subst Φ from rfl,
        show Em = (PowerSeries.exp ℂ).subst (-Φ) from rfl,
        ps_constantCoeff_subst hΦ0, ps_constantCoeff_subst (by simp [hΦ0]),
        PowerSeries.constantCoeff_exp, map_one, one_mul]
    exact PowerSeries.derivative.ext (by rw [hd, PowerSeries.derivative_one]) hc
  have hdAminv : PowerSeries.derivative ℂ Aminv = -(PowerSeries.derivative ℂ Am) * Aminv ^ 2 := by
    have h := congrArg (PowerSeries.derivative ℂ) hAminv
    rw [Derivation.leibniz, PowerSeries.derivative_one] at h
    simp only [smul_eq_mul] at h
    have h1 : Am * PowerSeries.derivative ℂ Aminv = -(PowerSeries.derivative ℂ Am * Aminv) := by
      linear_combination h
    calc
      PowerSeries.derivative ℂ Aminv
        = (Aminv * Am) * PowerSeries.derivative ℂ Aminv := by rw [hAminv', one_mul]
      _ = Aminv * (Am * PowerSeries.derivative ℂ Aminv) := by ring
      _ = Aminv * (-(PowerSeries.derivative ℂ Am * Aminv)) := by rw [h1]
      _ = -(PowerSeries.derivative ℂ Am) * Aminv ^ 2 := by ring
  let W := Em * A * Aminv
  have hdW : PowerSeries.derivative ℂ W = 0 := by
    simp only [W, Derivation.leibniz, hdEm, hdAminv, smul_eq_mul]
    linear_combination Em * Aminv ^ 2 * hL_eq +
      Em * (PowerSeries.derivative ℂ A - PowerSeries.derivative ℂ Φ * A) * Aminv *
        (by rw [hAminv']; ring : 1 - Aminv * Am = 0)
  have hcW : PowerSeries.constantCoeff W = PowerSeries.constantCoeff (1 : PowerSeries ℂ) := by
    rw [show W = Em * A * Aminv from rfl, map_mul, map_mul,
      show Em = (PowerSeries.exp ℂ).subst (-Φ) from rfl, ps_constantCoeff_subst (by simp [hΦ0]),
      PowerSeries.constantCoeff_exp, hA1, PowerSeries.constantCoeff_invOfUnit, map_one]
    simp
  have hW1 : W = 1 := PowerSeries.derivative.ext (by rw [hdW, PowerSeries.derivative_one]) hcW
  calc
    E * Am = E * (1 * Am) := by rw [one_mul]
    _ = E * (W * Am) := by rw [hW1]
    _ = (E * Em) * A * (Aminv * Am) := by simp only [W]; ring
    _ = A := by rw [hEEm, hAminv', one_mul, mul_one]

end Section4

/-! ## Section 5: Analytic all-orders eigenvalue asymptotics for centrifugal potentials `ℓ(ℓ+1)/x^2` -/

section Section5

/-- Every variable appearing in `invPoly m` has index strictly less than `m`. -/
lemma invPoly_vars_lt (m : ℕ) : ∀ j ∈ (invPoly m).vars, j < m := by
  intro j hj
  rw [MvPolynomial.mem_vars] at hj
  rcases hj with ⟨d, hd, hdj⟩
  have hdj1 : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdj)
  -- Re-extract composition witnessing d ∈ (invPoly m).support
  have hne : MvPolynomial.coeff d (invPoly m) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  unfold invPoly at hne
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum] at hne
  have hex : ∃ k ∈ Finset.Icc 2 (m + 1),
      ∃ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
        (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
        compMonomial c = d := by
    by_contra hall
    push_neg at hall
    apply hne
    have h0 : ∑ k ∈ Finset.Icc 2 (m + 1),
        MvPolynomial.coeff d
          (((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ) •
            ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
              (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
              ∏ i : Fin k, (MvPolynomial.X (c i) : MvPolynomial ℕ ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
      have hinner : ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
          (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
          MvPolynomial.coeff d (∏ i : Fin k, (MvPolynomial.X (c i) : MvPolynomial ℕ ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial, if_neg (hall k hk c hc)]
      rw [hinner, mul_zero]
    rw [h0, mul_zero]
  rcases hex with ⟨k, hk, c, hc, hcm⟩
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hsum : (∑ i : Fin k, (c i + 1)) = m + 1 := (Finset.mem_filter.mp hc).2
  have hwt : d.sum (fun r v => v * (r + 1)) = m + 1 := by
    rw [← hcm, compMonomial_weight, hsum]
  have hdeg : d.sum (fun _ v => v) = k := by
    rw [← hcm, compMonomial_sum_one]
  -- Since total degree k ≥ 2 and d j ≥ 1, either d j ≥ 2 or there is another index r ≠ j with d r ≥ 1
  have hsplit : d.sum (fun r v => v * (r + 1)) =
      d j * (j + 1) + (d.support.erase j).sum (fun r => d r * (r + 1)) := by
    unfold Finsupp.sum
    exact (Finset.add_sum_erase d.support (fun r => d r * (r + 1)) hdj).symm
  have hdeg_split : d.sum (fun _ v => v) = d j + (d.support.erase j).sum (fun r => d r) := by
    unfold Finsupp.sum
    exact (Finset.add_sum_erase d.support (fun r => d r) hdj).symm
  have hge_rem : (d.support.erase j).sum (fun r => d r) ≤
      (d.support.erase j).sum (fun r => d r * (r + 1)) :=
    Finset.sum_le_sum fun r _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have h1 : d j * (j + 1) + (k - d j) ≤ m + 1 := by omega
  nlinarith

/-- `singularR ν` satisfies the exact recursion `r_m = -Q_m(r) + I_m` for all `m`. -/
lemma singularR_rec (ν : ℝ) (m : ℕ) :
    singularR ν m = -MvPolynomial.aeval (singularR ν) (invPoly m) + singularKdVIntegral ν m := by
  cases m with
  | zero =>
      simp [singularR, invPoly]
  | succ m =>
      rw [singularR]
      congr 2
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
      refine MvPolynomial.eval₂Hom_congr' rfl (fun j hj => ?_) rfl
      have hlt : j < m + 1 := invPoly_vars_lt (m + 1) j hj
      simp [hlt]

/-- Real Hankel coefficient `a_k(ℓ + 1/2)`. -/
noncomputable def hankelRealCoeff (ℓ k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (((2 * ℓ + 1 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2)) /
    ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k)

lemma hankelRealCoeff_cast (ℓ k : ℕ) :
    (hankelRealCoeff ℓ k : ℂ) = hankelCoeff ((ℓ : ℂ) + 1 / 2) k := by
  unfold hankelRealCoeff hankelCoeff
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

lemma hankelRealCoeff_zero (ℓ : ℕ) : hankelRealCoeff ℓ 0 = 1 := by
  simp [hankelRealCoeff]

lemma hankelRealCoeff_eq_zero_of_gt (ℓ k : ℕ) (hk : ℓ < k) : hankelRealCoeff ℓ k = 0 := by
  unfold hankelRealCoeff
  have h0 : ∏ j ∈ Finset.range k, (((2 * ℓ + 1 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by ring)
  rw [h0, zero_div]

lemma hankelCoeff_half_eq_zero_of_gt (ℓ k : ℕ) (hk : ℓ < k) :
    hankelCoeff ((ℓ : ℂ) + 1 / 2) k = 0 := by
  rw [← hankelRealCoeff_cast, hankelRealCoeff_eq_zero_of_gt ℓ k hk, Complex.ofReal_zero]

/-- The terminating complex Hankel polynomial `A_{ℓ+1/2}(t) = ∑_{k=0}^ℓ (2 i t)^k a_k(ℓ + 1/2)`. -/
noncomputable def hankelPoly (ℓ : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    Polynomial.C ((2 * Complex.I) ^ k * hankelCoeff ((ℓ : ℂ) + 1 / 2) k) * Polynomial.X ^ k

/-- Even real part `P_ℓ(t)` of `A_{ℓ+1/2}(t)`. -/
noncomputable def hankelP (ℓ : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    if k % 2 = 0 then
      Polynomial.C ((-1 : ℝ) ^ (k / 2) * (2 : ℝ) ^ k * hankelRealCoeff ℓ k) * Polynomial.X ^ k
    else 0

/-- Odd imaginary part `Q_ℓ(t)` of `A_{ℓ+1/2}(t)`. -/
noncomputable def hankelQ (ℓ : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    if k % 2 = 1 then
      Polynomial.C ((-1 : ℝ) ^ (k / 2) * (2 : ℝ) ^ k * hankelRealCoeff ℓ k) * Polynomial.X ^ k
    else 0

lemma hankelPoly_coe_eq_series (ℓ : ℕ) :
    ((hankelPoly ℓ : Polynomial ℂ) : PowerSeries ℂ) = hankelSeries ((ℓ : ℂ) + 1 / 2) := by
  ext k
  rw [Polynomial.coeff_coe]
  simp only [hankelPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    hankelSeries, PowerSeries.coeff_mk]
  by_cases hk : k < ℓ + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have hsum0 : ∑ b ∈ Finset.range (ℓ + 1),
        (2 * Complex.I) ^ b * hankelCoeff ((ℓ : ℂ) + 1 / 2) b * (if k = b then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hblt := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]
    rw [hsum0, hankelCoeff_half_eq_zero_of_gt ℓ k (by omega), mul_zero]

lemma hankelP_eval_zero (ℓ : ℕ) : Polynomial.eval 0 (hankelP ℓ) = 1 := by
  unfold hankelP
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp [hankelRealCoeff_zero]
  · intro k _ hk0
    split_ifs
    · simp [zero_pow hk0]
    · simp
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos ℓ))

lemma hankelQ_eval_zero (ℓ : ℕ) : Polynomial.eval 0 (hankelQ ℓ) = 0 := by
  unfold hankelQ
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  · simp

lemma hankelPoly_eval_real (ℓ : ℕ) (t : ℝ) :
    Polynomial.eval (t : ℂ) (hankelPoly ℓ) =
      Complex.ofReal (Polynomial.eval t (hankelP ℓ)) +
        Complex.I * Complex.ofReal (Polynomial.eval t (hankelQ ℓ)) := by
  unfold hankelPoly hankelP hankelQ
  simp only [Polynomial.eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hankelRealCoeff_cast]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    subst hk
    simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * m / 2 = m by omega,
      show ¬ ((0 : ℕ) = 1) by omega, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, Complex.ofReal_zero,
      mul_zero, add_zero]
    rw [mul_pow, show Complex.I ^ (2 * m) = (Complex.I ^ 2) ^ m from pow_mul Complex.I 2 m,
      Complex.I_sq]
    push_cast; ring
  · have hk : k = 2 * m + 1 := hm
    subst hk
    simp only [show (2 * m + 1) % 2 = 1 by omega, show ¬ ((1 : ℕ) = 0) by omega,
      ↓reduceIte, show (2 * m + 1) / 2 = m by omega, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, Complex.ofReal_zero,
      zero_add]
    rw [mul_pow, pow_succ Complex.I (2 * m),
      show Complex.I ^ (2 * m) = (Complex.I ^ 2) ^ m from pow_mul Complex.I 2 m,
      Complex.I_sq]
    push_cast; ring

lemma hankelP_eval_neg (ℓ : ℕ) (t : ℝ) :
    Polynomial.eval (-t) (hankelP ℓ) = Polynomial.eval t (hankelP ℓ) := by
  unfold hankelP
  simp only [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · have hk : k = 2 * (k / 2) := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hk, Even.neg_pow (even_two_mul _)]
  · simp

lemma hankelQ_eval_neg (ℓ : ℕ) (t : ℝ) :
    Polynomial.eval (-t) (hankelQ ℓ) = -Polynomial.eval t (hankelQ ℓ) := by
  unfold hankelQ
  simp only [Polynomial.eval_finsetSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · have hk : Odd k := ⟨k / 2, by omega⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Odd.neg_pow hk]; ring
  · simp

lemma hankelPoly_eval_neg_real (ℓ : ℕ) (t : ℝ) :
    Polynomial.eval ((-t : ℝ) : ℂ) (hankelPoly ℓ) =
      Complex.ofReal (Polynomial.eval t (hankelP ℓ)) -
        Complex.I * Complex.ofReal (Polynomial.eval t (hankelQ ℓ)) := by
  rw [hankelPoly_eval_real, hankelP_eval_neg, hankelQ_eval_neg]
  push_cast; ring

lemma hankelPoly_deriv_eval_real (ℓ : ℕ) (t : ℝ) :
    Polynomial.eval (t : ℂ) (Polynomial.derivative (hankelPoly ℓ)) =
      Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) +
        Complex.I * Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ))) := by
  have h1 : HasDerivAt (fun s : ℝ => Polynomial.eval (s : ℂ) (hankelPoly ℓ))
      (Polynomial.eval (t : ℂ) (Polynomial.derivative (hankelPoly ℓ))) t :=
    (Polynomial.hasDerivAt (hankelPoly ℓ) (t : ℂ)).comp_ofReal
  have h2 : HasDerivAt
      (fun s : ℝ => Complex.ofReal (Polynomial.eval s (hankelP ℓ)) +
        Complex.I * Complex.ofReal (Polynomial.eval s (hankelQ ℓ)))
      (Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) +
        Complex.I * Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)))) t := by
    have hp := (Polynomial.hasDerivAt (hankelP ℓ) t).ofReal_comp
    have hq := ((Polynomial.hasDerivAt (hankelQ ℓ) t).ofReal_comp).const_mul Complex.I
    exact hp.add hq
  have heq : (fun s : ℝ => Polynomial.eval (s : ℂ) (hankelPoly ℓ)) =
      (fun s : ℝ => Complex.ofReal (Polynomial.eval s (hankelP ℓ)) +
        Complex.I * Complex.ofReal (Polynomial.eval s (hankelQ ℓ))) := by
    funext s; exact hankelPoly_eval_real ℓ s
  rw [heq] at h1
  exact h1.unique h2

/-- Polynomial ODE for `A = hankelPoly ℓ`:
`X^2 * A'' + (2*X - C I) * A' = C (ℓ*(ℓ+1)) * A`. -/
lemma hankelPoly_ode (ℓ : ℕ) :
    Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ)) +
      (2 * Polynomial.X - Polynomial.C Complex.I) * Polynomial.derivative (hankelPoly ℓ) =
      Polynomial.C (((ℓ * (ℓ + 1) : ℕ) : ℂ)) * hankelPoly ℓ := by
  have hps := hankelSeries_ode ((ℓ : ℂ) + 1 / 2)
  rw [← hankelPoly_coe_eq_series ℓ] at hps
  have hgam : (((ℓ : ℂ) + 1 / 2) ^ 2 - 1 / 4) = ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
    push_cast; ring
  rw [hgam] at hps
  apply Polynomial.coe_injective (R := ℂ)
  have h2 : ((2 : Polynomial ℂ) : PowerSeries ℂ) = 2 := by
    rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl, Polynomial.coe_C]; rfl
  simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_C, h2, PowerSeries.derivative_coe] using hps

/-- Complex spherical Hankel function `F_ℓ(z) = exp(i(z - ℓπ/2)) * A_{ℓ+1/2}(1/(2z))`. -/
noncomputable def F_bessel (ℓ : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ)

/-- Real spherical Bessel solution `u_ℓ(z) = Im(F_ℓ(z))`. -/
noncomputable def u_bessel (ℓ : ℕ) (z : ℝ) : ℝ :=
  (F_bessel ℓ (z : ℂ)).im

lemma F_bessel_hasDerivAt (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (F_bessel ℓ)
      (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
        (Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) -
          (1 / (2 * z ^ 2)) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)))) z := by
  unfold F_bessel
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)))
      (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I) z := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)) Complex.I z := by
      simpa using ((hasDerivAt_id z).sub_const ((ℓ : ℂ) * Real.pi / 2)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hinv : HasDerivAt (fun w : ℂ => 1 / (2 * w)) (-(1 / (2 * z ^ 2))) z := by
    have h2z : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have h : HasDerivAt (fun w : ℂ => 1 / (2 * w)) ((0 * (2 * z) - 1 * 2) / (2 * z) ^ 2) z :=
      (hasDerivAt_const z (1 : ℂ)).div h2z (mul_ne_zero (by norm_num) hz)
    have heq : (0 * (2 * z) - 1 * 2) / (2 * z) ^ 2 = -(1 / (2 * z ^ 2)) := by field_simp; ring
    rwa [heq] at h
  have hpoly : HasDerivAt (fun w : ℂ => Polynomial.eval (1 / (2 * w)) (hankelPoly ℓ))
      (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) z := by
    simpa only [Function.comp_def] using (Polynomial.hasDerivAt (hankelPoly ℓ) (1 / (2 * z))).comp z hinv
  have hmul : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)) *
        Polynomial.eval (1 / (2 * w)) (hankelPoly ℓ))
      (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I *
          Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) +
        Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
          (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2))))) z :=
    hexp.mul hpoly
  have heq :
      Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I *
          Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) +
        Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
          (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) =
      Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
        (Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) -
          (1 / (2 * z ^ 2)) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))) := by
    ring
  rwa [heq] at hmul

lemma F_bessel_ode (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (F_bessel ℓ))
      ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / z ^ 2 - 1) * F_bessel ℓ z) z := by
  let g : ℂ → ℂ := fun w =>
    Complex.exp (Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)) *
      (Complex.I * Polynomial.eval (1 / (2 * w)) (hankelPoly ℓ) -
        (1 / (2 * w ^ 2)) * Polynomial.eval (1 / (2 * w)) (Polynomial.derivative (hankelPoly ℓ)))
  have hEq : deriv (F_bessel ℓ) =ᶠ[nhds z] g := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (F_bessel_hasDerivAt ℓ hw).deriv
  have hg : HasDerivAt g ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / z ^ 2 - 1) * F_bessel ℓ z) z := by
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)))
        (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I) z := by
      have h1 : HasDerivAt (fun w : ℂ => Complex.I * (w - (ℓ : ℂ) * Real.pi / 2)) Complex.I z := by
        simpa using ((hasDerivAt_id z).sub_const ((ℓ : ℂ) * Real.pi / 2)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have hinv : HasDerivAt (fun w : ℂ => 1 / (2 * w)) (-(1 / (2 * z ^ 2))) z := by
      have h2z : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
      have h : HasDerivAt (fun w : ℂ => 1 / (2 * w)) ((0 * (2 * z) - 1 * 2) / (2 * z) ^ 2) z :=
        (hasDerivAt_const z (1 : ℂ)).div h2z (mul_ne_zero (by norm_num) hz)
      have heq : (0 * (2 * z) - 1 * 2) / (2 * z) ^ 2 = -(1 / (2 * z ^ 2)) := by field_simp; ring
      rwa [heq] at h
    have hinv2 : HasDerivAt (fun w : ℂ => 1 / (2 * w ^ 2)) (-(1 / z ^ 3)) z := by
      have h2z2 : HasDerivAt (fun w : ℂ => 2 * w ^ 2) (4 * z) z := by
        have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
          simpa using hasDerivAt_pow 2 z
        have h2 : HasDerivAt (fun w : ℂ => 2 * w ^ 2) (2 * (2 * z)) z := hsq.const_mul (2 : ℂ)
        have hval : (2 : ℂ) * (2 * z) = 4 * z := by ring
        rwa [hval] at h2
      have h : HasDerivAt (fun w : ℂ => 1 / (2 * w ^ 2)) ((0 * (2 * z ^ 2) - 1 * (4 * z)) / (2 * z ^ 2) ^ 2) z :=
        (hasDerivAt_const z (1 : ℂ)).div h2z2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))
      have heq : (0 * (2 * z ^ 2) - 1 * (4 * z)) / (2 * z ^ 2) ^ 2 = -(1 / z ^ 3) := by field_simp; ring
      rwa [heq] at h
    have hA : HasDerivAt (fun w : ℂ => Polynomial.eval (1 / (2 * w)) (hankelPoly ℓ))
        (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) z := by
      simpa only [Function.comp_def] using (Polynomial.hasDerivAt (hankelPoly ℓ) (1 / (2 * z))).comp z hinv
    have hA' : HasDerivAt (fun w : ℂ => Polynomial.eval (1 / (2 * w)) (Polynomial.derivative (hankelPoly ℓ)))
        (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ))) *
          (-(1 / (2 * z ^ 2)))) z := by
      simpa only [Function.comp_def] using
        (Polynomial.hasDerivAt (Polynomial.derivative (hankelPoly ℓ)) (1 / (2 * z))).comp z hinv
    have hinner : HasDerivAt
        (fun w : ℂ => Complex.I * Polynomial.eval (1 / (2 * w)) (hankelPoly ℓ) -
          (1 / (2 * w ^ 2)) * Polynomial.eval (1 / (2 * w)) (Polynomial.derivative (hankelPoly ℓ)))
        (Complex.I * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) -
          (-(1 / z ^ 3) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) +
            1 / (2 * z ^ 2) * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ))) *
              (-(1 / (2 * z ^ 2)))))) z :=
      (hA.const_mul Complex.I).sub (hinv2.mul hA')
    have hmul : HasDerivAt g
        (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I *
            (Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) -
              (1 / (2 * z ^ 2)) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))) +
          Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
            (Complex.I * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) -
              (-(1 / z ^ 3) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) +
                1 / (2 * z ^ 2) * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ))) *
                  (-(1 / (2 * z ^ 2))))))) z :=
      hexp.mul hinner
    have hval :
        Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) * Complex.I *
            (Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) -
              (1 / (2 * z ^ 2)) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))) +
          Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
            (Complex.I * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) * (-(1 / (2 * z ^ 2)))) -
              (-(1 / z ^ 3) * Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ)) +
                1 / (2 * z ^ 2) * (Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ))) *
                  (-(1 / (2 * z ^ 2)))))) =
        ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / z ^ 2 - 1) * F_bessel ℓ z) := by
      have hode := congrArg (Polynomial.eval (1 / (2 * z))) (hankelPoly_ode ℓ)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hode
      simp only [F_bessel]
      set a0 := Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ)
      set a1 := Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))
      set a2 := Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (Polynomial.derivative (hankelPoly ℓ)))
      set E := Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2))
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hode' : a2 + (4 * z - 4 * Complex.I * z ^ 2) * a1 =
          4 * ((ℓ * (ℓ + 1) : ℕ) : ℂ) * z ^ 2 * a0 := by
        field_simp at hode
        linear_combination hode
      field_simp
      linear_combination E * hode' + 4 * z ^ 4 * E * a0 * hI2
    rwa [hval] at hmul
  exact hg.congr_of_eventuallyEq hEq

lemma u_bessel_ode (ℓ : ℕ) {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (deriv (fun s : ℝ => u_bessel ℓ (lam * s)))
      ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / x ^ 2 - lam ^ 2) * u_bessel ℓ (lam * x)) x ∧
    DifferentiableAt ℝ (fun s : ℝ => u_bessel ℓ (lam * s)) x := by
  have hre_deriv : ∀ w : ℝ, w ≠ 0 →
      HasDerivAt (u_bessel ℓ) (deriv (F_bessel ℓ) (w : ℂ)).im w := by
    intro w hw
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hF := F_bessel_hasDerivAt ℓ hwC
    have hF' : HasDerivAt (F_bessel ℓ) (deriv (F_bessel ℓ) (w : ℂ)) (w : ℂ) := by
      rw [hF.deriv]; exact hF
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hF'.comp_ofReal
  have hre_deriv2 : ∀ w : ℝ, w ≠ 0 →
      HasDerivAt (deriv (u_bessel ℓ))
        ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / w ^ 2 - 1) * u_bessel ℓ w) w := by
    intro w hw
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hEq : deriv (u_bessel ℓ) =ᶠ[nhds w] (fun s : ℝ => (deriv (F_bessel ℓ) (s : ℂ)).im) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with s hs
      exact (hre_deriv s hs).deriv
    have hF2 := (F_bessel_ode ℓ hwC).comp_ofReal
    have him : HasDerivAt (fun s : ℝ => (deriv (F_bessel ℓ) (s : ℂ)).im)
        ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / (w : ℂ) ^ 2 - 1) * F_bessel ℓ (w : ℂ)).im w :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hF2
    have hval : ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / (w : ℂ) ^ 2 - 1) * F_bessel ℓ (w : ℂ)).im =
        ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / w ^ 2 - 1) * u_bessel ℓ w) := by
      have hreal : ((((ℓ * (ℓ + 1) : ℕ) : ℂ) / (w : ℂ) ^ 2 - 1)) =
          Complex.ofReal ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / w ^ 2 - 1)) := by push_cast; rfl
      rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rfl
    rw [hval] at him
    exact him.congr_of_eventuallyEq hEq
  have hmul_ne : lam * x ≠ 0 := ne_of_gt (mul_pos hlam hx)
  have h1 : HasDerivAt (fun s : ℝ => u_bessel ℓ (lam * s))
      (deriv (u_bessel ℓ) (lam * x) * lam) x := by
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam x := by simpa using (hasDerivAt_id x).const_mul lam
    have hbase := hre_deriv (lam * x) hmul_ne
    rw [← hbase.deriv] at hbase
    exact hbase.comp x hlin
  refine ⟨?_, h1.differentiableAt⟩
  have hEq : deriv (fun s : ℝ => u_bessel ℓ (lam * s)) =ᶠ[nhds x]
      (fun s : ℝ => deriv (u_bessel ℓ) (lam * s) * lam) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
    have hne : lam * s ≠ 0 := ne_of_gt (mul_pos hlam hs)
    have hlin : HasDerivAt (fun r : ℝ => lam * r) lam s := by simpa using (hasDerivAt_id s).const_mul lam
    have hbase := hre_deriv (lam * s) hne
    rw [← hbase.deriv] at hbase
    exact (hbase.comp s hlin).deriv
  have h2 : HasDerivAt (fun s : ℝ => deriv (u_bessel ℓ) (lam * s) * lam)
      (((((ℓ * (ℓ + 1) : ℕ) : ℝ) / (lam * x) ^ 2 - 1) * u_bessel ℓ (lam * x) * lam) * lam) x := by
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam x := by simpa using (hasDerivAt_id x).const_mul lam
    exact ((hre_deriv2 (lam * x) hmul_ne).comp x hlin).mul_const lam
  have h2' := h2.congr_of_eventuallyEq hEq
  have hval : ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / (lam * x) ^ 2 - 1) * u_bessel ℓ (lam * x) * lam) * lam =
      ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / x ^ 2 - lam ^ 2) * u_bessel ℓ (lam * x)) := by
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp
  rwa [hval] at h2'

/-- Algebraic recurrence for the Hankel numerators:
`P(ℓ+1, k+1) - P(ℓ, k+1) = 8*(k+1)*(ℓ+k+1) * P(ℓ, k)`. -/
lemma hankelProd_rec (ℓ k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), (((2 * (ℓ + 1) + 1 : ℕ) : ℂ) ^ 2 - ((2 * j + 1 : ℕ) : ℂ) ^ 2)) -
      (∏ j ∈ Finset.range (k + 1), (((2 * ℓ + 1 : ℕ) : ℂ) ^ 2 - ((2 * j + 1 : ℕ) : ℂ) ^ 2)) =
    8 * ((k + 1 : ℕ) : ℂ) * ((ℓ + k + 1 : ℕ) : ℂ) *
      ∏ j ∈ Finset.range k, (((2 * ℓ + 1 : ℕ) : ℂ) ^ 2 - ((2 * j + 1 : ℕ) : ℂ) ^ 2) := by
  induction k with
  | zero =>
      simp; push_cast; ring
  | succ k ih =>
      rw [Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ (k + 1)]
      conv_rhs => rw [Finset.prod_range_succ]
      push_cast at ih ⊢
      have hsucc : ∏ j ∈ Finset.range (k + 1), (((2 * (ℓ : ℂ) + 1) ^ 2 - (2 * (j : ℂ) + 1) ^ 2)) =
          (∏ j ∈ Finset.range k, (((2 * (ℓ : ℂ) + 1) ^ 2 - (2 * (j : ℂ) + 1) ^ 2))) *
            ((2 * (ℓ : ℂ) + 1) ^ 2 - (2 * (k : ℂ) + 1) ^ 2) := by
        rw [Finset.prod_range_succ]
      linear_combination (((2 * (ℓ : ℂ) + 3) ^ 2 - (2 * (k : ℂ) + 3) ^ 2)) * ih +
        (8 * (ℓ : ℂ) + 8) * hsucc

lemma hankelCoeff_step (ℓ k : ℕ) :
    hankelCoeff (((ℓ + 1 : ℕ) : ℂ) + 1 / 2) (k + 1) - hankelCoeff ((ℓ : ℂ) + 1 / 2) (k + 1) =
      ((ℓ + k + 1 : ℕ) : ℂ) * hankelCoeff ((ℓ : ℂ) + 1 / 2) k := by
  unfold hankelCoeff
  have h4 : ∀ n : ℕ, 4 * ((n : ℂ) + 1 / 2) ^ 2 = ((2 * n + 1 : ℕ) : ℂ) ^ 2 := by
    intro n; push_cast; ring
  simp_rw [h4]
  rw [← sub_div, hankelProd_rec ℓ k, Nat.factorial_succ, pow_succ]
  have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h3 : (8 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast at h1 ⊢
  field_simp
  ring

/-- Polynomial recurrence for `hankelPoly`:
`-i * A_{ℓ+1}(t) = (2(ℓ+1)t - i) * A_ℓ(t) + 2 t^2 * A_ℓ'(t)`. -/
lemma hankelPoly_step (ℓ : ℕ) :
    (-Complex.I) • hankelPoly (ℓ + 1) =
      (Polynomial.C (2 * ((ℓ + 1 : ℕ) : ℂ)) * Polynomial.X - Polynomial.C Complex.I) * hankelPoly ℓ +
        2 * Polynomial.X ^ 2 * Polynomial.derivative (hankelPoly ℓ) := by
  ext k
  have hcoeff : ∀ n m, (hankelPoly n).coeff m = (2 * Complex.I) ^ m * hankelCoeff ((n : ℂ) + 1 / 2) m := by
    intro n m
    rw [← Polynomial.coeff_coe, hankelPoly_coe_eq_series n]
    simp [hankelSeries]
  rw [Polynomial.coeff_smul, smul_eq_mul, hcoeff (ℓ + 1) k]
  cases k with
  | zero =>
      simp [hcoeff ℓ 0, hankelCoeff_zero]
  | succ k =>
      have h1 : ((Polynomial.C (2 * ((ℓ + 1 : ℕ) : ℂ)) * Polynomial.X - Polynomial.C Complex.I) *
          hankelPoly ℓ).coeff (k + 1) =
          2 * ((ℓ + 1 : ℕ) : ℂ) * (hankelPoly ℓ).coeff k - Complex.I * (hankelPoly ℓ).coeff (k + 1) := by
        rw [sub_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have h2 : (2 * Polynomial.X ^ 2 * Polynomial.derivative (hankelPoly ℓ)).coeff (k + 1) =
          2 * (k : ℂ) * (hankelPoly ℓ).coeff k := by
        rw [show (2 : Polynomial ℂ) * Polynomial.X ^ 2 * Polynomial.derivative (hankelPoly ℓ) =
          Polynomial.C (2 : ℂ) * (Polynomial.derivative (hankelPoly ℓ) * Polynomial.X ^ 2) by
            rw [show (2 : Polynomial ℂ) = Polynomial.C (2 : ℂ) from rfl]; ring]
        rw [Polynomial.coeff_C_mul]
        cases k with
        | zero =>
            rw [Polynomial.coeff_mul_X_pow']; simp
        | succ k =>
            rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_derivative]
            push_cast; ring
      rw [Polynomial.coeff_add, h1, h2, hcoeff ℓ k, hcoeff ℓ (k + 1)]
      have hstep := hankelCoeff_step ℓ k
      rw [pow_succ]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast at hstep ⊢
      linear_combination (-Complex.I) * (2 * Complex.I) ^ k * (2 * Complex.I) * hstep -
        2 * ((ℓ : ℂ) + (k : ℂ) + 1) * (2 * Complex.I) ^ k * hankelCoeff ((ℓ : ℂ) + 1 / 2) k * hI2

/-- Recurrence `F_{ℓ+1}(z) = ((ℓ+1)/z) F_ℓ(z) - F_ℓ'(z)` for `z ≠ 0`. -/
lemma F_bessel_step (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    F_bessel (ℓ + 1) z = (((ℓ + 1 : ℕ) : ℂ) / z) * F_bessel ℓ z - deriv (F_bessel ℓ) z := by
  rw [(F_bessel_hasDerivAt ℓ hz).deriv]
  unfold F_bessel
  have hexp_step : Complex.exp (Complex.I * (z - ((ℓ + 1 : ℕ) : ℂ) * Real.pi / 2)) =
      (-Complex.I) * Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) := by
    have harg : Complex.I * (z - ((ℓ + 1 : ℕ) : ℂ) * Real.pi / 2) =
        Complex.I * (z - (ℓ : ℂ) * Real.pi / 2) + -(Real.pi / 2 * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hinv : Complex.I⁻¹ = -Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -hI2
    rw [hinv]; ring
  rw [hexp_step, mul_assoc]
  have hpoly := congrArg (Polynomial.eval (1 / (2 * z))) (hankelPoly_step ℓ)
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_ofNat] at hpoly
  calc
    -Complex.I * (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
        Polynomial.eval (1 / (2 * z)) (hankelPoly (ℓ + 1)))
      = Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
          (-Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly (ℓ + 1))) := by ring
    _ = Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
          ((2 * ((ℓ + 1 : ℕ) : ℂ) * (1 / (2 * z)) - Complex.I) *
              Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) +
            2 * (1 / (2 * z)) ^ 2 *
              Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))) := by rw [hpoly]
    _ = (((ℓ + 1 : ℕ) : ℂ) / z) *
          (Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
            Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ)) -
        Complex.exp (Complex.I * (z - (ℓ : ℂ) * Real.pi / 2)) *
          (Complex.I * Polynomial.eval (1 / (2 * z)) (hankelPoly ℓ) -
            1 / (2 * z ^ 2) *
              Polynomial.eval (1 / (2 * z)) (Polynomial.derivative (hankelPoly ℓ))) := by
        field_simp; ring

/-- Smooth auxiliary function `H_ℓ(z) = z^ℓ u_ℓ(z)` defined on all of `ℝ`. -/
noncomputable def H_bessel : ℕ → ℝ → ℝ
  | 0 => Real.sin
  | ℓ + 1 => fun z => (2 * ℓ + 1 : ℝ) * H_bessel ℓ z - z * deriv (H_bessel ℓ) z

lemma H_bessel_contDiff : ∀ ℓ : ℕ, ContDiff ℝ (⊤ : ℕ∞) (H_bessel ℓ)
  | 0 => Real.contDiff_sin
  | ℓ + 1 => by
      have hℓ := H_bessel_contDiff ℓ
      have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv (H_bessel ℓ)) := (contDiff_infty_iff_deriv.mp hℓ).2
      exact (contDiff_const.mul hℓ).sub (contDiff_id.mul hd)

lemma H_bessel_eq_pow_mul_u_bessel :
    ∀ (ℓ : ℕ) (z : ℝ), z ≠ 0 → H_bessel ℓ z = z ^ ℓ * u_bessel ℓ z
  | 0, z, _ => by
      simp [H_bessel, u_bessel, F_bessel, hankelPoly, hankelCoeff_zero, Complex.exp_mul_I,
        mul_comm Complex.I, Complex.sin_ofReal_re]
  | ℓ + 1, z, hz => by
      have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      have hrec : u_bessel (ℓ + 1) z = ((ℓ + 1 : ℝ) / z) * u_bessel ℓ z - deriv (u_bessel ℓ) z := by
        have hF := F_bessel_step ℓ hzC
        have hre : deriv (u_bessel ℓ) z = (deriv (F_bessel ℓ) (z : ℂ)).im := by
          have h1 := F_bessel_hasDerivAt ℓ hzC
          have h1' : HasDerivAt (F_bessel ℓ) (deriv (F_bessel ℓ) (z : ℂ)) (z : ℂ) := by
            rw [h1.deriv]; exact h1
          exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h1'.comp_ofReal).deriv
        have him := congrArg Complex.im hF
        simp only [Complex.sub_im] at him
        have hreal : (((ℓ + 1 : ℕ) : ℂ) / (z : ℂ)) = Complex.ofReal (((ℓ + 1 : ℝ) / z)) := by
          push_cast; rfl
        rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
        rw [hre]
        unfold u_bessel
        exact him
      have hderiv_H : deriv (H_bessel ℓ) z =
          (ℓ : ℝ) * z ^ (ℓ - 1) * u_bessel ℓ z + z ^ ℓ * deriv (u_bessel ℓ) z := by
        have hEq : H_bessel ℓ =ᶠ[nhds z] (fun s => s ^ ℓ * u_bessel ℓ s) := by
          filter_upwards [isOpen_ne.mem_nhds hz] with s hs
          exact H_bessel_eq_pow_mul_u_bessel ℓ s hs
        have hdu : HasDerivAt (u_bessel ℓ) (deriv (u_bessel ℓ) z) z := by
          have h1 := F_bessel_hasDerivAt ℓ hzC
          have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h1.comp_ofReal
          exact h2.differentiableAt.hasDerivAt
        have hpow : HasDerivAt (fun s : ℝ => s ^ ℓ) ((ℓ : ℝ) * z ^ (ℓ - 1)) z := by
          simpa using hasDerivAt_pow ℓ z
        exact ((hpow.mul hdu).congr_of_eventuallyEq hEq).deriv
      change (2 * (ℓ : ℝ) + 1) * H_bessel ℓ z - z * deriv (H_bessel ℓ) z = z ^ (ℓ + 1) * u_bessel (ℓ + 1) z
      rw [H_bessel_eq_pow_mul_u_bessel ℓ z hz, hderiv_H, hrec]
      cases ℓ with
      | zero =>
          simp; field_simp
      | succ ℓ =>
          simp only [Nat.add_sub_cancel]
          field_simp; ring

/-- `iteratedDeriv j (fun z => z * deriv f z) 0 = j * iteratedDeriv j f 0` for smooth `f`. -/
lemma iteratedDeriv_mul_id_deriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    iteratedDeriv j (fun z => z * deriv f z) 0 = (j : ℝ) * iteratedDeriv j f 0 := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hle : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := j)
    (contDiff_id.contDiffAt.of_le hle) (hd.contDiffAt.of_le hle)
  change iteratedDeriv j (id * deriv f) 0 = _
  rw [hmul]
  have hid : ∀ k : ℕ, iteratedDeriv k (id : ℝ → ℝ) 0 = if k = 1 then 1 else 0 := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
        cases k with
        | zero => simp [iteratedDeriv_succ]
        | succ k =>
            have h1 : deriv (id : ℝ → ℝ) = fun _ => (1 : ℝ) := by
              funext z; exact (hasDerivAt_id z).deriv
            rw [iteratedDeriv_succ', h1]
            have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
              funext z; exact (hasDerivAt_const z (1 : ℝ)).deriv
            rw [iteratedDeriv_succ', h2, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
              iteratedDeriv_const_zero]
            simp
  cases j with
  | zero => simp
  | succ j =>
      rw [Finset.sum_eq_single 1]
      · simp only [Nat.choose_one_right, hid 1, ↓reduceIte, mul_one, Nat.add_sub_cancel,
          ← iteratedDeriv_succ']
      · intro k _ hk1
        rw [hid k, if_neg hk1]; simp
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))

lemma iteratedDeriv_sin_even_zero (k : ℕ) : iteratedDeriv (2 * k) Real.sin 0 = 0 := by
  have hgen : ∀ k : ℕ, iteratedDeriv (2 * k) Real.sin = fun z => (-1 : ℝ) ^ k * Real.sin z := by
    intro k
    induction k with
    | zero => funext z; simp
    | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iteratedDeriv_succ, iteratedDeriv_succ, ih]
        funext z
        have h1 : deriv (fun x => (-1 : ℝ) ^ k * Real.sin x) = fun x => (-1 : ℝ) ^ k * Real.cos x := by
          funext x; exact ((Real.hasDerivAt_sin x).const_mul _).deriv
        rw [h1]
        have h2 : deriv (fun x => (-1 : ℝ) ^ k * Real.cos x) z = (-1 : ℝ) ^ k * (-Real.sin z) :=
          ((Real.hasDerivAt_cos z).const_mul _).deriv
        rw [h2, pow_succ]; ring
  rw [hgen k]; simp

lemma iteratedDeriv_H_bessel_zero :
    ∀ (ℓ j : ℕ), (j ≤ 2 * ℓ ∨ Even j) → iteratedDeriv j (H_bessel ℓ) 0 = 0
  | 0, j, hj => by
      rcases hj with h0 | ⟨k, hk⟩
      · have hj0 : j = 0 := by omega
        subst hj0; simp [H_bessel]
      · rw [show j = 2 * k by omega]; exact iteratedDeriv_sin_even_zero k
  | ℓ + 1, j, hj => by
      have hℓ := H_bessel_contDiff ℓ
      have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv (H_bessel ℓ)) := (contDiff_infty_iff_deriv.mp hℓ).2
      have hle : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hstep : iteratedDeriv j (H_bessel (ℓ + 1)) 0 =
          ((2 * ℓ + 1 : ℝ) - (j : ℝ)) * iteratedDeriv j (H_bessel ℓ) 0 := by
        change iteratedDeriv j ((fun x => (2 * (ℓ : ℝ) + 1) * H_bessel ℓ x) -
            (fun x => id x * deriv (H_bessel ℓ) x)) 0 = _
        have hsub := iteratedDeriv_sub (x := (0 : ℝ)) (n := j)
          (((contDiff_const (c := (2 * (ℓ : ℝ) + 1))).mul hℓ).contDiffAt.of_le hle)
          ((contDiff_id.mul hd).contDiffAt.of_le hle)
        rw [hsub, iteratedDeriv_const_mul_field]
        dsimp only [id]
        rw [iteratedDeriv_mul_id_deriv_zero hℓ j]
        ring
      rw [hstep]
      rcases hj with hle' | hev
      · by_cases hjeq : j = 2 * ℓ + 1
        · subst hjeq; push_cast; ring
        · by_cases hjle : j ≤ 2 * ℓ
          · rw [iteratedDeriv_H_bessel_zero ℓ j (Or.inl hjle), mul_zero]
          · have hj2 : j = 2 * (ℓ + 1) := by omega
            rw [iteratedDeriv_H_bessel_zero ℓ j (Or.inr ⟨ℓ + 1, by omega⟩), mul_zero]
      · rw [iteratedDeriv_H_bessel_zero ℓ j (Or.inr hev), mul_zero]

/-- Elementary MVT bound: if `f` is smooth with `f^{(j)}(0) = 0` for all `j ≤ m`, then
`|f(z)| ≤ C * z^(m+1)` on `[0, 1]`. -/
lemma smooth_bound_of_iteratedDeriv_zero :
    ∀ (m : ℕ) (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j ≤ m, iteratedDeriv j f 0 = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1, |f z| ≤ C * z ^ (m + 1)
  | 0, f, hf, h0 => by
      have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
      have hcont : ContinuousOn (fun s => |deriv f s|) (Set.Icc (0 : ℝ) 1) :=
        hdf.continuous.abs.continuousOn
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
      let C := |deriv f x₀|
      refine ⟨C, abs_nonneg _, fun z hz => ?_⟩
      have hf0 : f 0 = 0 := by simpa using h0 0 le_rfl
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) z, ‖deriv f s‖ ≤ C := fun s hs => by
        rw [Real.norm_eq_abs]
        exact hx₀ ⟨hs.1, le_trans hs.2 hz.2⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) z)
        (fun s _ => (hf.differentiable (by simp) s)) hbound (convex_Icc 0 z)
        ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1] at hmvt
      simpa using hmvt
  | m + 1, f, hf, h0 => by
      have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
      have hd0 : ∀ j ≤ m, iteratedDeriv j (deriv f) 0 = 0 := by
        intro j hj
        rw [← iteratedDeriv_succ']
        exact h0 (j + 1) (by omega)
      obtain ⟨C, hC0, hC⟩ := smooth_bound_of_iteratedDeriv_zero m (deriv f) hdf hd0
      refine ⟨C, hC0, fun z hz => ?_⟩
      have hf0 : f 0 = 0 := by simpa using h0 0 (Nat.zero_le _)
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) z, ‖deriv f s‖ ≤ C * z ^ (m + 1) := fun s hs => by
        rw [Real.norm_eq_abs]
        calc
          |deriv f s| ≤ C * s ^ (m + 1) := hC s ⟨hs.1, le_trans hs.2 hz.2⟩
          _ ≤ C * z ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 (m + 1)) hC0
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) z)
        (fun s _ => (hf.differentiable (by simp) s)) hbound (convex_Icc 0 z)
        ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1] at hmvt
      simpa [pow_succ, mul_assoc] using hmvt

lemma u_bessel_tendsto_zero (ℓ : ℕ) :
    Filter.Tendsto (u_bessel ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC0, hC⟩ := smooth_bound_of_iteratedDeriv_zero ℓ (H_bessel ℓ) (H_bessel_contDiff ℓ)
    (fun j hj => iteratedDeriv_H_bessel_zero ℓ j (Or.inl (by omega)))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (div_pos hε (by linarith)), fun z hz hdist => ?_⟩
  have hzpos : 0 < z := hz
  have hzlt : z < min 1 (ε / (C + 1)) := by
    simpa [Real.dist_eq, abs_of_pos hzpos] using hdist
  have hz1 : z ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_left _ _))
  have hz2 : z < ε / (C + 1) := lt_of_lt_of_le hzlt (min_le_right _ _)
  have hH := hC z ⟨le_of_lt hzpos, hz1⟩
  rw [H_bessel_eq_pow_mul_u_bessel ℓ z (ne_of_gt hzpos), abs_mul,
    abs_of_pos (pow_pos hzpos ℓ), pow_succ'] at hH
  have hu : |u_bessel ℓ z| ≤ C * z := by
    have hpow_pos : 0 < z ^ ℓ := pow_pos hzpos ℓ
    nlinarith
  rw [Real.dist_eq, sub_zero]
  calc
    |u_bessel ℓ z| ≤ C * z := hu
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Phase correction `ψ_ℓ(t) = arctan(Q_ℓ(t) / P_ℓ(t))`. -/
noncomputable def ψ_bessel (ℓ : ℕ) (t : ℝ) : ℝ :=
  Real.arctan (Polynomial.eval t (hankelQ ℓ) / Polynomial.eval t (hankelP ℓ))

/-- Total phase `φ_ℓ(lam) = lam + ψ_ℓ(1/(2*lam))`. -/
noncomputable def φ_bessel (ℓ : ℕ) (lam : ℝ) : ℝ :=
  lam + ψ_bessel ℓ (1 / (2 * lam))

/-- Exact polar representation of `u_bessel ℓ lam` when `P_ℓ(1/(2*lam)) > 0`. -/
lemma u_bessel_eq_polar (ℓ : ℕ) {lam : ℝ} (hP : 0 < Polynomial.eval (1 / (2 * lam)) (hankelP ℓ)) :
    u_bessel ℓ lam =
      Real.sqrt ((Polynomial.eval (1 / (2 * lam)) (hankelP ℓ)) ^ 2 +
        (Polynomial.eval (1 / (2 * lam)) (hankelQ ℓ)) ^ 2) *
      Real.sin (φ_bessel ℓ lam - (ℓ : ℝ) * Real.pi / 2) := by
  let t : ℝ := 1 / (2 * lam)
  let P : ℝ := Polynomial.eval t (hankelP ℓ)
  let Q : ℝ := Polynomial.eval t (hankelQ ℓ)
  let θ : ℝ := lam - (ℓ : ℝ) * Real.pi / 2
  have hP0 : P ≠ 0 := ne_of_gt hP
  have harg : (1 : ℂ) / (2 * (lam : ℂ)) = (t : ℂ) := by simp [t]
  have hF : F_bessel ℓ (lam : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) * ((P : ℂ) + Complex.I * (Q : ℂ)) := by
    unfold F_bessel
    rw [harg, hankelPoly_eval_real ℓ t]
    congr 1; congr 1; push_cast [θ]; ring
  have hu : u_bessel ℓ lam = P * Real.sin θ + Q * Real.cos θ := by
    unfold u_bessel
    rw [hF, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hu]
  have hangle : φ_bessel ℓ lam - (ℓ : ℝ) * Real.pi / 2 = θ + Real.arctan (Q / P) := by
    unfold φ_bessel ψ_bessel; ring
  rw [hangle, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  have hsqrt : Real.sqrt (P ^ 2 + Q ^ 2) = P * Real.sqrt (1 + (Q / P) ^ 2) := by
    have h1 : P ^ 2 + Q ^ 2 = P ^ 2 * (1 + (Q / P) ^ 2) := by field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq (le_of_lt hP)]
  have hsqpos : 0 < Real.sqrt (1 + (Q / P) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hsqrt]
  field_simp

/-- Derivative of `ψ_bessel ℓ` wherever `P_ℓ(t) ≠ 0`. -/
lemma ψ_bessel_hasDerivAt (ℓ : ℕ) {t : ℝ} (hP : Polynomial.eval t (hankelP ℓ) ≠ 0) :
    HasDerivAt (ψ_bessel ℓ)
      ((Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
        Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) /
        ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)) t := by
  unfold ψ_bessel
  have hdiv : HasDerivAt (fun x => Polynomial.eval x (hankelQ ℓ) / Polynomial.eval x (hankelP ℓ))
      ((Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
        Polynomial.eval t (hankelQ ℓ) * Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) /
        Polynomial.eval t (hankelP ℓ) ^ 2) t :=
    (Polynomial.hasDerivAt (hankelQ ℓ) t).div (Polynomial.hasDerivAt (hankelP ℓ) t) hP
  have h := hdiv.arctan
  have hdenom : (Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2 ≠ 0 := by
    have : 0 < (Polynomial.eval t (hankelP ℓ)) ^ 2 := sq_pos_of_ne_zero hP
    positivity
  have hval :
      1 / (1 + (Polynomial.eval t (hankelQ ℓ) / Polynomial.eval t (hankelP ℓ)) ^ 2) *
        ((Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
          Polynomial.eval t (hankelQ ℓ) * Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) /
          Polynomial.eval t (hankelP ℓ) ^ 2) =
      (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
        Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) /
        ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2) := by
    field_simp
  rwa [hval] at h

/-- All-orders Taylor bound for `ψ_bessel ℓ t`:
`|ψ_bessel ℓ t + ∑_{m=0}^M singularKdVIntegral (ℓ + 1/2) m * t^(2m+1)| ≤ B * t^(2M+3)` on `[0, δ]`. -/
lemma ψ_bessel_taylor_bound (ℓ M : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ t ∈ Set.Icc (-δ) δ, (1 : ℝ) / 2 ≤ Polynomial.eval t (hankelP ℓ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) δ,
      |ψ_bessel ℓ t + ∑ m ∈ Finset.range (M + 1),
        singularKdVIntegral ((ℓ : ℝ) + 1 / 2) m * t ^ (2 * m + 1)| ≤ B * t ^ (2 * M + 3) := by
  let νR : ℝ := (ℓ : ℝ) + 1 / 2
  let νC : ℂ := ((ℓ : ℂ) + 1 / 2)
  have hcastC : ∀ m, Complex.ofReal (singularKdVCoeff νR m) = singularKdVCoeff νC m := by
    intro m
    unfold singularKdVCoeff
    change Complex.ofRealHom (MvPolynomial.aeval
        (fun k => ((-1 : ℝ) ^ k) * (Nat.factorial (k + 1) : ℝ) * (νR ^ 2 - 1 / 4)) (kdvPoly m)) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
    · ext x; simp
    · funext k
      simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one, map_natCast, map_sub,
        map_div₀, map_ofNat]
      have hν : Complex.ofRealHom νR = νC := by simp [νR, νC]
      rw [hν]
  -- Define polynomial A = hankelPoly ℓ, Am = A.comp (-X), S_M = ∑_{m=0}^M C(2i c_m) X^(2m)
  let A : Polynomial ℂ := hankelPoly ℓ
  let Am : Polynomial ℂ := A.comp (-Polynomial.X)
  let S_M : Polynomial ℂ := ∑ m ∈ Finset.range (M + 1),
    Polynomial.C (2 * Complex.I * singularKdVCoeff νC m) * Polynomial.X ^ (2 * m)
  let E_M : Polynomial ℂ :=
    Polynomial.derivative A * Am - Polynomial.derivative Am * A - S_M * A * Am
  -- Show E_M.coeff k = 0 for all k < 2 * M + 2 using hankelSeries_wronskian νC!
  have hE_zero : ∀ k < 2 * M + 2, E_M.coeff k = 0 := by
    intro k hk
    have hwr := hankelSeries_wronskian νC
    have hA_coe : ((A : Polynomial ℂ) : PowerSeries ℂ) = hankelSeries νC := hankelPoly_coe_eq_series ℓ
    have hAm_coe : ((Am : Polynomial ℂ) : PowerSeries ℂ) = (hankelSeries νC).subst (-PowerSeries.X : PowerSeries ℂ) := by
      rw [← hA_coe]
      have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℂ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      -- Compare coefficients via induction or subst_coe!
      have hsub : ((A : Polynomial ℂ) : PowerSeries ℂ).subst (-PowerSeries.X : PowerSeries ℂ) =
          Polynomial.aeval (-PowerSeries.X : PowerSeries ℂ) A :=
        PowerSeries.subst_coe hnegX A
      have hcomp : ((A.comp (-Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
          Polynomial.aeval (-PowerSeries.X : PowerSeries ℂ) A := by
        induction A using Polynomial.induction_on' with
        | add p q ihp ihq =>
            simp only [Polynomial.add_comp, Polynomial.coe_add, map_add, ihp, ihq]
        | monomial n a =>
            simp [Polynomial.monomial_comp]
      rw [show Am = A.comp (-Polynomial.X) from rfl, hcomp, hsub]
    let Cser : PowerSeries ℂ := PowerSeries.mk fun n =>
      if n % 2 = 0 then 2 * Complex.I * singularKdVCoeff νC (n / 2) else 0
    have hE_ps : ((E_M : Polynomial ℂ) : PowerSeries ℂ) = (Cser - (S_M : PowerSeries ℂ)) * hankelSeries νC *
        (hankelSeries νC).subst (-PowerSeries.X : PowerSeries ℂ) := by
      simp only [E_M, Polynomial.coe_sub, Polynomial.coe_mul, ← PowerSeries.derivative_coe, hA_coe, hAm_coe]
      have hwr' : PowerSeries.derivative ℂ (hankelSeries νC) * (hankelSeries νC).subst (-PowerSeries.X : PowerSeries ℂ) -
          PowerSeries.derivative ℂ ((hankelSeries νC).subst (-PowerSeries.X : PowerSeries ℂ)) * hankelSeries νC =
          Cser * hankelSeries νC * (hankelSeries νC).subst (-PowerSeries.X : PowerSeries ℂ) := hwr
      linear_combination hwr'
    have hCdiff : ∀ j < 2 * M + 2, PowerSeries.coeff j (Cser - (S_M : PowerSeries ℂ)) = 0 := by
      intro j hj
      rw [map_sub, Polynomial.coeff_coe]
      simp only [Cser, PowerSeries.coeff_mk, S_M, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hj' : j = 2 * m := by omega
        subst hj'
        simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * m / 2 = m by omega]
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [show 2 * m ≠ 2 * b by omega]
        · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
      · have hj' : j = 2 * m + 1 := hm
        subst hj'
        simp only [show ¬ ((2 * m + 1) % 2 = 0) by omega, ↓reduceIte]
        have h0 : ∑ b ∈ Finset.range (M + 1),
            2 * Complex.I * singularKdVCoeff νC b * (if 2 * m + 1 = 2 * b then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [show 2 * m + 1 ≠ 2 * b by omega]
        rw [h0, sub_zero]
    rw [← Polynomial.coeff_coe, hE_ps, mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hmem := mem_antidiagonal.mp hp
    rw [hCdiff p.1 (by omega), zero_mul]
  -- Extract R_M with E_M = X^(2*M + 2) * R_M
  obtain ⟨R_M, hR_M⟩ := Polynomial.X_pow_dvd_iff.mpr hE_zero
  -- Bound ‖eval (t : ℂ) R_M‖ on [-δ, δ]
  have hR_cont : ContinuousOn (fun t : ℝ => ‖Polynomial.eval (t : ℂ) R_M‖) (Set.Icc (-δ) δ) :=
    ((R_M.continuous).comp Complex.continuous_ofReal).norm.continuousOn
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hR_cont
  let B₁ : ℝ := 2 * ‖Polynomial.eval (t₀ : ℂ) R_M‖
  have hB₁_nonneg : 0 ≤ B₁ := by positivity
  -- Relate E_M(t) to deriv (ψ_bessel ℓ) t - ∑ c_m t^(2m)
  have hderiv_err : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ‖(Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
          Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) /
        ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2) -
        ∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)‖ ≤
      B₁ * t ^ (2 * M + 2) := by
    intro t ht
    have htIcc : t ∈ Set.Icc (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    have hPt : (1 : ℝ) / 2 ≤ Polynomial.eval t (hankelP ℓ) := hP t htIcc
    have hden_ge : (1 : ℝ) / 4 ≤ (Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2 := by
      nlinarith [sq_nonneg (Polynomial.eval t (hankelQ ℓ))]
    have hden_pos : 0 < (Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2 := by
      linarith
    -- Compute eval (t : ℂ) E_M in terms of P, Q, P', Q'
    have hAm_eval : Polynomial.eval (t : ℂ) Am =
        Complex.ofReal (Polynomial.eval t (hankelP ℓ)) -
          Complex.I * Complex.ofReal (Polynomial.eval t (hankelQ ℓ)) := by
      simp only [Am, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      simpa using hankelPoly_eval_neg_real ℓ t
    have hdAm_eval : Polynomial.eval (t : ℂ) (Polynomial.derivative Am) =
        Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) -
          Complex.I * Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ))) := by
      have h1 : HasDerivAt (fun s : ℝ => Polynomial.eval (s : ℂ) Am)
          (Polynomial.eval (t : ℂ) (Polynomial.derivative Am)) t :=
        (Polynomial.hasDerivAt Am (t : ℂ)).comp_ofReal
      have h2 : HasDerivAt
          (fun s : ℝ => Complex.ofReal (Polynomial.eval s (hankelP ℓ)) -
            Complex.I * Complex.ofReal (Polynomial.eval s (hankelQ ℓ)))
          (Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) -
            Complex.I * Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)))) t :=
        ((Polynomial.hasDerivAt (hankelP ℓ) t).ofReal_comp).sub
          (((Polynomial.hasDerivAt (hankelQ ℓ) t).ofReal_comp).const_mul Complex.I)
      have heq : (fun s : ℝ => Polynomial.eval (s : ℂ) Am) =
          (fun s : ℝ => Complex.ofReal (Polynomial.eval s (hankelP ℓ)) -
            Complex.I * Complex.ofReal (Polynomial.eval s (hankelQ ℓ))) := by
        funext s
        simp only [Am, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        simpa using hankelPoly_eval_neg_real ℓ s
      rw [heq] at h1
      exact h1.unique h2
    have hA_eval : Polynomial.eval (t : ℂ) A =
        Complex.ofReal (Polynomial.eval t (hankelP ℓ)) +
          Complex.I * Complex.ofReal (Polynomial.eval t (hankelQ ℓ)) :=
      hankelPoly_eval_real ℓ t
    have hdA_eval : Polynomial.eval (t : ℂ) (Polynomial.derivative A) =
        Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelP ℓ))) +
          Complex.I * Complex.ofReal (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ))) :=
      hankelPoly_deriv_eval_real ℓ t
    have hS_eval : Polynomial.eval (t : ℂ) S_M =
        2 * Complex.I * Complex.ofReal (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)) := by
      simp only [S_M, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hcastC m]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have hE_eval : Polynomial.eval (t : ℂ) E_M =
        2 * Complex.I *
          Complex.ofReal ((Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
              Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) -
            (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)) *
              ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)) := by
      simp only [E_M, Polynomial.eval_sub, Polynomial.eval_mul, hA_eval, hAm_eval, hdA_eval,
        hdAm_eval, hS_eval]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination ((Complex.ofReal (Polynomial.eval t (hankelQ ℓ))) ^ 2 * (2 * Complex.I) *
        Complex.ofReal (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m))) * hI2
    have hnormE : ‖Polynomial.eval (t : ℂ) E_M‖ ≤ ‖Polynomial.eval (t₀ : ℂ) R_M‖ * t ^ (2 * M + 2) := by
      rw [hR_M, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht₀ htIcc) (pow_nonneg ht.1 _)
    have hnormLHS : ‖Polynomial.eval (t : ℂ) E_M‖ =
        2 * |(Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
              Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) -
            (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)) *
              ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)| := by
      rw [hE_eval, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [Real.norm_eq_abs]
    have hdiv_eq :
        (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
            Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) /
          ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2) -
          ∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m) =
        ((Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
            Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) -
          (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)) *
            ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)) /
          ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2) := by
      field_simp
    rw [hdiv_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    rw [hnormLHS] at hnormE
    calc
      |(Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
            Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) -
          (∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * t ^ (2 * m)) *
            ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)|
        ≤ (‖Polynomial.eval (t₀ : ℂ) R_M‖ * t ^ (2 * M + 2)) / 2 := by linarith
      _ = B₁ * t ^ (2 * M + 2) * (1 / 4) := by simp only [B₁]; ring
      _ ≤ B₁ * t ^ (2 * M + 2) * ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (mul_nonneg hB₁_nonneg (pow_nonneg ht.1 _))
  -- Apply MVT to D_M(t) = ψ_bessel ℓ t + ∑ I_m t^(2m+1) on [0, t]
  refine ⟨B₁, hB₁_nonneg, fun t ht => ?_⟩
  let D_M : ℝ → ℝ := fun s =>
    ψ_bessel ℓ s + ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * s ^ (2 * m + 1)
  have hD0 : D_M 0 = 0 := by
    simp [D_M, ψ_bessel, hankelP_eval_zero, hankelQ_eval_zero]
  have hD_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt D_M
        ((Polynomial.eval s (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval s (hankelP ℓ) -
            Polynomial.eval s (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval s (hankelQ ℓ)) /
          ((Polynomial.eval s (hankelP ℓ)) ^ 2 + (Polynomial.eval s (hankelQ ℓ)) ^ 2) -
          ∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * s ^ (2 * m)) s := by
    intro s hs
    have hPs : Polynomial.eval s (hankelP ℓ) ≠ 0 := by
      have := hP s ⟨by linarith [hs.1], le_trans hs.2 ht.2⟩
      linarith
    have h1 := ψ_bessel_hasDerivAt ℓ hPs
    have h2 : HasDerivAt (fun r => ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * r ^ (2 * m + 1))
        (-(∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * s ^ (2 * m))) s := by
      rw [← Finset.sum_neg_distrib]
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hp := (hasDerivAt_pow (2 * m + 1) s).const_mul (singularKdVIntegral νR m)
      have hval : singularKdVIntegral νR m * ((2 * m + 1 : ℕ) * s ^ (2 * m + 1 - 1)) =
          -(singularKdVCoeff νR m * s ^ (2 * m)) := by
        simp only [singularKdVIntegral, Nat.add_sub_cancel]
        have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp
      rw [hval] at hp
      exact hp
    have hadd : HasDerivAt D_M
        ((Polynomial.eval s (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval s (hankelP ℓ) -
            Polynomial.eval s (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval s (hankelQ ℓ)) /
          ((Polynomial.eval s (hankelP ℓ)) ^ 2 + (Polynomial.eval s (hankelQ ℓ)) ^ 2) +
          -(∑ m ∈ Finset.range (M + 1), singularKdVCoeff νR m * s ^ (2 * m))) s :=
      h1.add h2
    rw [← sub_eq_add_neg] at hadd
    exact hadd
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖deriv D_M s‖ ≤ B₁ * t ^ (2 * M + 2) := by
    intro s hs
    rw [(hD_deriv s hs).deriv]
    calc
      _ ≤ B₁ * s ^ (2 * M + 2) := hderiv_err s ⟨hs.1, le_trans hs.2 ht.2⟩
      _ ≤ B₁ * t ^ (2 * M + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 _) hB₁_nonneg
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) t)
    (fun s hs => (hD_deriv s hs).differentiableAt) hbound (convex_Icc 0 t)
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  rw [hD0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
  simpa [D_M, νR, pow_succ, mul_assoc] using hmvt

/-- Formal inversion truncation bound: for `r = singularR ν`, `I = singularKdVIntegral ν`,
`g_M(t) = ∑_{m=0}^M r_m t^(2m+1)`, `D(t) = 1 + 2 t g_M(t)`:
`|g_M(t) - ∑_{m=0}^M I_m (t / D(t))^(2m+1)| ≤ B * t^(2M+3)` for small `t ≥ 0`. -/
lemma formal_inversion_trunc_bound (ν : ℝ) (M : ℕ) :
    ∃ δ₂ > 0, ∃ B₂ : ℝ, 0 ≤ B₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) δ₂,
        let gM := ∑ m ∈ Finset.range (M + 1), singularR ν m * t ^ (2 * m + 1)
        let D := 1 + 2 * t * gM
        (1 : ℝ) / 2 ≤ D ∧
        |gM - ∑ m ∈ Finset.range (M + 1), singularKdVIntegral ν m * (t / D) ^ (2 * m + 1)| ≤
          B₂ * t ^ (2 * M + 3) := by
  let r := singularR ν
  let I := singularKdVIntegral ν
  let gPoly : Polynomial ℝ :=
    ∑ m ∈ Finset.range (M + 1), Polynomial.C (r m) * Polynomial.X ^ (2 * m + 1)
  let DPoly : Polynomial ℝ := 1 + 2 * Polynomial.X * gPoly
  let HPoly : Polynomial ℝ :=
    gPoly * DPoly ^ (2 * M + 1) -
      ∑ m ∈ Finset.range (M + 1),
        Polynomial.C (I m) * Polynomial.X ^ (2 * m + 1) * DPoly ^ (2 * M - 2 * m)
  -- Show HPoly.coeff k = 0 for all k < 2 * M + 3!
  have hH_zero : ∀ k < 2 * M + 3, HPoly.coeff k = 0 := by
    let gr : PowerSeries ℝ := oddSeries r
    let gI : PowerSeries ℝ := oddSeries I
    let Φ : PowerSeries ℝ := 1 + (2 : ℕ) • (PowerSeries.X * gr)
    let w : PowerSeries ℝ := PowerSeries.X * PowerSeries.invOfUnit Φ 1
    have hlag : gr = gI.subst w :=
      ((delmastro_and_lagrange r).2 I).mpr (singularR_rec ν)
    -- Show (gPoly : PowerSeries ℝ) agrees with gr up to 2M+2
    have hg_agree : ∀ k ≤ 2 * M + 2, PowerSeries.coeff k (gPoly : PowerSeries ℝ) = PowerSeries.coeff k gr := by
      intro k hk
      rw [Polynomial.coeff_coe]
      simp only [gPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, gr]
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show k = 2 * m by omega, coeff_oddSeries_even]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [show 2 * m ≠ 2 * b + 1 by omega]
      · rw [hm, coeff_oddSeries_odd]
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; rw [if_neg (by omega), mul_zero]
        · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
    have hD_agree : ∀ k ≤ 2 * M + 2, PowerSeries.coeff k (DPoly : PowerSeries ℝ) = PowerSeries.coeff k Φ := by
      intro k hk
      have h2coe : ((2 : Polynomial ℝ) : PowerSeries ℝ) = 2 := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.coe_C]; rfl
      simp only [DPoly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
        h2coe, Polynomial.coe_X, Φ, nsmul_eq_mul, Nat.cast_ofNat]
      cases k with
      | zero => simp
      | succ k =>
          rw [map_add, map_add, mul_assoc (2 : PowerSeries ℝ),
            show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
            hg_agree k (by omega)]
    -- Multiply hlag by Φ^(2M+1) and compare coeff k for k ≤ 2M+2
    have hΦ1 : PowerSeries.constantCoeff Φ = 1 := constantCoeff_one_add_two_X_mul gr
    have hΦinv : PowerSeries.invOfUnit Φ 1 * Φ = 1 := PowerSeries.invOfUnit_mul Φ 1 (by simpa using hΦ1)
    have hwΦ : w * Φ = PowerSeries.X := by
      change (PowerSeries.X * PowerSeries.invOfUnit Φ 1) * Φ = PowerSeries.X
      rw [mul_assoc, hΦinv, mul_one]
    have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
    have hw_subst : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
    -- Write gI = Itrunc + X^(2M+3) * Irem
    let Itrunc : PowerSeries ℝ :=
      ∑ m ∈ Finset.range (M + 1), PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1)
    let Irem : PowerSeries ℝ := PowerSeries.mk fun j => PowerSeries.coeff (j + (2 * M + 3)) gI
    have hgI_decomp : gI = Itrunc + PowerSeries.X ^ (2 * M + 3) * Irem := by
      ext k
      simp only [Itrunc, Irem, map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hk : k < 2 * M + 3
      · have hrem0 : PowerSeries.coeff k (PowerSeries.X ^ (2 * M + 3) *
            PowerSeries.mk fun j => PowerSeries.coeff (j + (2 * M + 3)) gI) = 0 := by
          rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        rw [hrem0, add_zero]
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [show k = 2 * m by omega, show gI = oddSeries I from rfl, coeff_oddSeries_even]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [show 2 * m ≠ 2 * b + 1 by omega]
        · rw [hm, show gI = oddSeries I from rfl, coeff_oddSeries_odd]
          symm
          rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; rw [if_neg (by omega), mul_zero]
          · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
      · have hsum0 : ∑ b ∈ Finset.range (M + 1), I b * (if k = 2 * b + 1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hblt := Finset.mem_range.mp hb
          simp [show k ≠ 2 * b + 1 by omega]
        rw [hsum0, zero_add, PowerSeries.coeff_X_pow_mul', if_pos (by omega), PowerSeries.coeff_mk,
          show k - (2 * M + 3) + (2 * M + 3) = k by omega]
    have hItrunc_subst : Itrunc.subst w =
        ∑ m ∈ Finset.range (M + 1), PowerSeries.C (I m) * w ^ (2 * m + 1) := by
      have hgen : ∀ n : ℕ,
          (∑ m ∈ Finset.range n, PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1)).subst w =
            ∑ m ∈ Finset.range n, PowerSeries.C (I m) * w ^ (2 * m + 1) := by
        intro n
        induction n with
        | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            rw [show (0 : PowerSeries ℝ) = PowerSeries.C 0 from (map_zero _).symm, PowerSeries.subst_C]
            rfl
        | succ n ihn =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, PowerSeries.subst_add hw_subst, ihn,
              PowerSeries.subst_mul hw_subst, PowerSeries.subst_C, PowerSeries.subst_pow hw_subst,
              PowerSeries.subst_X hw_subst]
            rfl
      exact hgen (M + 1)
    have hps_id : gr * Φ ^ (2 * M + 1) -
        ∑ m ∈ Finset.range (M + 1),
          PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m) =
        PowerSeries.X ^ (2 * M + 3) * (PowerSeries.invOfUnit Φ 1 ^ 2 * (Irem.subst w)) := by
      have h1 := congrArg (fun f => f * Φ ^ (2 * M + 1)) hlag
      rw [hgI_decomp, PowerSeries.subst_add hw_subst, hItrunc_subst,
        PowerSeries.subst_mul hw_subst, PowerSeries.subst_pow hw_subst, PowerSeries.subst_X hw_subst,
        add_mul, Finset.sum_mul] at h1
      have hsum_eq :
          ∑ m ∈ Finset.range (M + 1), PowerSeries.C (I m) * w ^ (2 * m + 1) * Φ ^ (2 * M + 1) =
          ∑ m ∈ Finset.range (M + 1),
            PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt := Finset.mem_range.mp hm
        have hexp : 2 * M + 1 = (2 * m + 1) + (2 * M - 2 * m) := by omega
        rw [hexp, pow_add Φ (2 * m + 1) (2 * M - 2 * m)]
        calc
          PowerSeries.C (I m) * w ^ (2 * m + 1) * (Φ ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m))
            = PowerSeries.C (I m) * (w ^ (2 * m + 1) * Φ ^ (2 * m + 1)) * Φ ^ (2 * M - 2 * m) := by
                ring
          _ = PowerSeries.C (I m) * (w * Φ) ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m) := by
                rw [← mul_pow w Φ (2 * m + 1)]
          _ = PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m) := by
                rw [hwΦ]
      have hrem_eq : w ^ (2 * M + 3) * Irem.subst w * Φ ^ (2 * M + 1) =
          PowerSeries.X ^ (2 * M + 3) * (PowerSeries.invOfUnit Φ 1 ^ 2 * Irem.subst w) := by
        have h2 : w ^ (2 * M + 3) * Φ ^ (2 * M + 1) = PowerSeries.X ^ (2 * M + 3) * PowerSeries.invOfUnit Φ 1 ^ 2 := by
          rw [show 2 * M + 3 = (2 * M + 1) + 2 by omega, pow_add w (2 * M + 1) 2,
            pow_add PowerSeries.X (2 * M + 1) 2]
          calc
            w ^ (2 * M + 1) * w ^ 2 * Φ ^ (2 * M + 1)
              = (w ^ (2 * M + 1) * Φ ^ (2 * M + 1)) * w ^ 2 := by ring
            _ = (w * Φ) ^ (2 * M + 1) * (PowerSeries.X * PowerSeries.invOfUnit Φ 1) ^ 2 := by
                rw [← mul_pow w Φ (2 * M + 1)]
            _ = PowerSeries.X ^ (2 * M + 1) * (PowerSeries.X ^ 2 * PowerSeries.invOfUnit Φ 1 ^ 2) := by
                rw [hwΦ, mul_pow]
            _ = PowerSeries.X ^ (2 * M + 1) * PowerSeries.X ^ 2 * PowerSeries.invOfUnit Φ 1 ^ 2 := by ring
        linear_combination (Irem.subst w) * h2
      rw [hsum_eq, hrem_eq] at h1
      linear_combination h1
    intro k hk
    have hk_le : k ≤ 2 * M + 2 := by omega
    have hmul_congr : ∀ {a₁ a₂ b₁ b₂ : PowerSeries ℝ},
        (∀ j ≤ 2 * M + 2, PowerSeries.coeff j a₁ = PowerSeries.coeff j a₂) →
        (∀ j ≤ 2 * M + 2, PowerSeries.coeff j b₁ = PowerSeries.coeff j b₂) →
        ∀ j ≤ 2 * M + 2, PowerSeries.coeff j (a₁ * b₁) = PowerSeries.coeff j (a₂ * b₂) := by
      intro a₁ a₂ b₁ b₂ ha hb j hj
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmem := mem_antidiagonal.mp hp
      rw [ha p.1 (by omega), hb p.2 (by omega)]
    rw [← Polynomial.coeff_coe]
    have hcoe_sum :
        ((∑ m ∈ Finset.range (M + 1),
          Polynomial.C (I m) * Polynomial.X ^ (2 * m + 1) * DPoly ^ (2 * M - 2 * m) : Polynomial ℝ) : PowerSeries ℝ) =
        ∑ m ∈ Finset.range (M + 1),
          PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * (DPoly : PowerSeries ℝ) ^ (2 * M - 2 * m) := by
      change Polynomial.coeToPowerSeries.ringHom (∑ m ∈ Finset.range (M + 1), _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom]
    simp only [HPoly, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      hcoe_sum, map_sub, map_sum]
    have h1 := hmul_congr hg_agree (coeff_pow_congr (2 * M + 2) hD_agree (2 * M + 1)) k hk_le
    have h2 : ∑ m ∈ Finset.range (M + 1),
        PowerSeries.coeff k (PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * (DPoly : PowerSeries ℝ) ^ (2 * M - 2 * m)) =
      ∑ m ∈ Finset.range (M + 1),
        PowerSeries.coeff k (PowerSeries.C (I m) * PowerSeries.X ^ (2 * m + 1) * Φ ^ (2 * M - 2 * m)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      exact hmul_congr (fun _ _ => rfl) (coeff_pow_congr (2 * M + 2) hD_agree (2 * M - 2 * m)) k hk_le
    rw [h1, h2, ← map_sum, ← map_sub, hps_id, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  -- Extract RPoly with HPoly = X^(2*M + 3) * RPoly
  obtain ⟨RPoly, hRPoly⟩ := Polynomial.X_pow_dvd_iff.mpr hH_zero
  -- Choose δ₂ > 0 so DPoly(t) ≥ 1/2 on [0, δ₂]
  have hD0 : Polynomial.eval 0 DPoly = 1 := by simp [DPoly]
  have hcontD : Continuous (fun t : ℝ => Polynomial.eval t DPoly) := DPoly.continuous
  have hev : ∀ᶠ t in nhds (0 : ℝ), (1 : ℝ) / 2 < Polynomial.eval t DPoly :=
    hcontD.continuousAt.eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < Polynomial.eval 0 DPoly by rw [hD0]; norm_num))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev
  have hD_ge : ∀ t ∈ Set.Icc (0 : ℝ) (δ₂ / 2), (1 : ℝ) / 2 ≤ Polynomial.eval t DPoly := by
    intro t ht
    apply le_of_lt
    apply hδ₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hR_cont : ContinuousOn (fun t : ℝ => |Polynomial.eval t RPoly|) (Set.Icc (0 : ℝ) (δ₂ / 2)) :=
    RPoly.continuous.abs.continuousOn
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by linarith⟩ hR_cont
  let B₂ : ℝ := 2 ^ (2 * M + 1) * |Polynomial.eval t₀ RPoly|
  refine ⟨δ₂ / 2, by linarith, B₂, by positivity, fun t ht => ?_⟩
  have hDt : (1 : ℝ) / 2 ≤ Polynomial.eval t DPoly := hD_ge t ht
  have hDt_pos : 0 < Polynomial.eval t DPoly := by linarith
  have hg_eval : Polynomial.eval t gPoly = ∑ m ∈ Finset.range (M + 1), singularR ν m * t ^ (2 * m + 1) := by
    simp [gPoly, r, Polynomial.eval_finsetSum]
  have hD_eval : Polynomial.eval t DPoly = 1 + 2 * t * Polynomial.eval t gPoly := by
    simp [DPoly]
  refine ⟨by rw [← hg_eval, ← hD_eval]; exact hDt, ?_⟩
  have hH_eval : Polynomial.eval t HPoly =
      (Polynomial.eval t DPoly) ^ (2 * M + 1) *
        (Polynomial.eval t gPoly -
          ∑ m ∈ Finset.range (M + 1), singularKdVIntegral ν m * (t / Polynomial.eval t DPoly) ^ (2 * m + 1)) := by
    simp only [HPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X, I]
    rw [mul_sub, mul_comm (Polynomial.eval t gPoly), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmlt := Finset.mem_range.mp hm
    have hexp : 2 * M + 1 = (2 * m + 1) + (2 * M - 2 * m) := by omega
    rw [div_pow, hexp, pow_add]
    have hDne : Polynomial.eval t DPoly ≠ 0 := ne_of_gt hDt_pos
    field_simp
    ring
  rw [← hg_eval, ← hD_eval]
  have hpow_pos : 0 < (Polynomial.eval t DPoly) ^ (2 * M + 1) := pow_pos hDt_pos _
  have habs_H : |Polynomial.eval t HPoly| ≤ |Polynomial.eval t₀ RPoly| * t ^ (2 * M + 3) := by
    rw [hRPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow,
      abs_of_nonneg ht.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht₀ ht) (pow_nonneg ht.1 _)
  rw [hH_eval, abs_mul, abs_of_pos hpow_pos] at habs_H
  have hpow_ge : (1 / 2 : ℝ) ^ (2 * M + 1) ≤ (Polynomial.eval t DPoly) ^ (2 * M + 1) :=
    pow_le_pow_left₀ (by norm_num) hDt _
  have hmul_le : (1 / 2 : ℝ) ^ (2 * M + 1) *
      |Polynomial.eval t gPoly -
        ∑ m ∈ Finset.range (M + 1), singularKdVIntegral ν m * (t / Polynomial.eval t DPoly) ^ (2 * m + 1)| ≤
      |Polynomial.eval t₀ RPoly| * t ^ (2 * M + 3) :=
    le_trans (mul_le_mul_of_nonneg_right hpow_ge (abs_nonneg _)) habs_H
  have hinv2 : (2 : ℝ) ^ (2 * M + 1) * (1 / 2 : ℝ) ^ (2 * M + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hscaled := mul_le_mul_of_nonneg_left hmul_le (by positivity : (0 : ℝ) ≤ 2 ^ (2 * M + 1))
  rw [← mul_assoc, hinv2, one_mul] at hscaled
  simpa only [B₂, mul_assoc] using hscaled

/-- Main analytic theorem for Part (5): for every `ℓ : ℕ`, existence of a strictly increasing
sequence of Dirichlet eigenvalues of `-y'' + (ℓ(ℓ+1)/x^2) y = λ^2 y` satisfying the all-orders
`(P, Q)` asymptotic expansion around `a_n = (n + ℓ/2) π`. -/
theorem singular_eigenvalue_asymptotics (ℓ : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ lam : ℕ → ℝ,
      StrictMonoOn lam {n | N₀ ≤ n} ∧
      (∀ n, N₀ ≤ n → IsSingularDirichletEigenvalue ℓ (lam n)) ∧
      ∀ M : ℕ, ∃ C : ℝ, ∀ n, N₀ ≤ n →
        let a : ℝ := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
        |lam n - (a + ∑ m ∈ Finset.range (M + 1),
          singularR ((ℓ : ℝ) + 1 / 2) m / (2 * a) ^ (2 * m + 1))| ≤
          C / (n : ℝ) ^ (2 * M + 3) := by
  -- 1. Find δ > 0 so P_ℓ(t) ≥ 1/2 on [-δ, δ]
  have hP0 : Polynomial.eval 0 (hankelP ℓ) = 1 := hankelP_eval_zero ℓ
  have hevP : ∀ᶠ t in nhds (0 : ℝ), (1 : ℝ) / 2 < Polynomial.eval t (hankelP ℓ) :=
    (hankelP ℓ).continuous.continuousAt.eventually
      (Ioi_mem_nhds (show (1 : ℝ) / 2 < Polynomial.eval 0 (hankelP ℓ) by rw [hP0]; norm_num))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hevP
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hP_ge : ∀ t ∈ Set.Icc (-δ) δ, (1 : ℝ) / 2 ≤ Polynomial.eval t (hankelP ℓ) := by
    intro t ht
    apply le_of_lt
    apply hδ₀
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h1 : δ ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  -- 2. Bound |ψ_bessel' t| on [-δ, δ]
  let ψ' : ℝ → ℝ := fun t =>
    (Polynomial.eval t (Polynomial.derivative (hankelQ ℓ)) * Polynomial.eval t (hankelP ℓ) -
      Polynomial.eval t (Polynomial.derivative (hankelP ℓ)) * Polynomial.eval t (hankelQ ℓ)) /
      ((Polynomial.eval t (hankelP ℓ)) ^ 2 + (Polynomial.eval t (hankelQ ℓ)) ^ 2)
  have hψ'_cont : ContinuousOn (fun t => |ψ' t|) (Set.Icc (-δ) δ) := by
    refine ContinuousOn.abs ?_
    refine ContinuousOn.div ?_ ?_ fun t ht => ?_
    · exact (((Polynomial.derivative (hankelQ ℓ)).continuous.mul (hankelP ℓ).continuous).sub
        ((Polynomial.derivative (hankelP ℓ)).continuous.mul (hankelQ ℓ).continuous)).continuousOn
    · exact (((hankelP ℓ).continuous.pow 2).add ((hankelQ ℓ).continuous.pow 2)).continuousOn
    · have := hP_ge t ht
      nlinarith [sq_nonneg (Polynomial.eval t (hankelQ ℓ))]
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hψ'_cont
  let Bψ : ℝ := |ψ' t_max| + 1
  have hBψ_pos : 0 < Bψ := by positivity
  -- 3. Choose R₀ ≥ max (1/(2*δ)) (max Bψ (2*π)) + 2 so φ_bessel' ≥ 1/2 on [R₀, ∞)
  let R₀ : ℝ := max (1 / (2 * δ)) (max Bψ (2 * Real.pi)) + 2
  have hR₀_pos : 0 < R₀ := by
    have : 0 < 2 * Real.pi := by positivity
    have : 2 * Real.pi ≤ max Bψ (2 * Real.pi) := le_max_right _ _
    have : max Bψ (2 * Real.pi) ≤ max (1 / (2 * δ)) (max Bψ (2 * Real.pi)) := le_max_right _ _
    linarith
  have hR₀_inv : ∀ x : ℝ, R₀ ≤ x → 1 / (2 * x) ∈ Set.Icc (0 : ℝ) δ := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hR₀_pos hx
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / (2 * δ) ≤ R₀ := le_trans (le_max_left _ _) (by linarith)
    have h2 : 1 / (2 * δ) ≤ x := le_trans h1 hx
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h2
    linarith
  have hφ_deriv : ∀ x : ℝ, R₀ ≤ x →
      HasDerivAt (φ_bessel ℓ) (1 - ψ' (1 / (2 * x)) / (2 * x ^ 2)) x ∧
      (1 : ℝ) / 2 ≤ 1 - ψ' (1 / (2 * x)) / (2 * x ^ 2) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hR₀_pos hx
    have ht_mem : 1 / (2 * x) ∈ Set.Icc (0 : ℝ) δ := hR₀_inv x hx
    have ht_Icc : 1 / (2 * x) ∈ Set.Icc (-δ) δ := ⟨by linarith [ht_mem.1], ht_mem.2⟩
    have hPx : Polynomial.eval (1 / (2 * x)) (hankelP ℓ) ≠ 0 := by
      have := hP_ge _ ht_Icc; linarith
    have hinv : HasDerivAt (fun s : ℝ => 1 / (2 * s)) (-(1 / (2 * x ^ 2))) x := by
      have h2x : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h : HasDerivAt (fun s : ℝ => 1 / (2 * s)) ((0 * (2 * x) - 1 * 2) / (2 * x) ^ 2) x :=
        (hasDerivAt_const x (1 : ℝ)).div h2x (by positivity)
      have heq : (0 * (2 * x) - 1 * 2) / (2 * x) ^ 2 = -(1 / (2 * x ^ 2)) := by field_simp; ring
      rwa [heq] at h
    have hcomp : HasDerivAt (fun s : ℝ => ψ_bessel ℓ (1 / (2 * s))) (ψ' (1 / (2 * x)) * (-(1 / (2 * x ^ 2)))) x := by
      simpa only [Function.comp_def, ψ'] using (ψ_bessel_hasDerivAt ℓ hPx).comp x hinv
    have hadd : HasDerivAt (φ_bessel ℓ) (1 + ψ' (1 / (2 * x)) * (-(1 / (2 * x ^ 2)))) x :=
      (hasDerivAt_id x).add hcomp
    refine ⟨?_, ?_⟩
    · have hval : 1 + ψ' (1 / (2 * x)) * (-(1 / (2 * x ^ 2))) = 1 - ψ' (1 / (2 * x)) / (2 * x ^ 2) := by
        ring
      rwa [hval] at hadd
    · have hbd : |ψ' (1 / (2 * x))| ≤ Bψ := le_trans (ht_max ht_Icc) (by linarith)
      have hB_le : Bψ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
      have h1_le : 1 ≤ x := by
        have : 2 * Real.pi ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
        linarith [Real.pi_gt_three]
      have hdiv_le : |ψ' (1 / (2 * x)) / (2 * x ^ 2)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x ^ 2),
          div_le_iff₀ (by positivity)]
        nlinarith
      linarith [(abs_le.mp hdiv_le).2]
  -- Consequence: φ_bessel ℓ is strictly increasing with slope ≥ 1/2 on [R₀, ∞)
  have hφ_slope : ∀ x y : ℝ, R₀ ≤ x → x ≤ y →
      (1 : ℝ) / 2 * (y - x) ≤ φ_bessel ℓ y - φ_bessel ℓ x := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hcont : ContinuousOn (φ_bessel ℓ) (Set.Icc x y) := fun s hs =>
        (hφ_deriv s (le_trans hx hs.1)).1.continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo x y, HasDerivAt (φ_bessel ℓ) (1 - ψ' (1 / (2 * s)) / (2 * s ^ 2)) s :=
        fun s hs => (hφ_deriv s (le_trans hx (le_of_lt hs.1))).1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (φ_bessel ℓ) _ hlt hcont hdiff
      have hge := (hφ_deriv c (le_trans hx (le_of_lt hc.1))).2
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hge
      linarith
  have hφ_abs_slope : ∀ x y : ℝ, R₀ ≤ x → R₀ ≤ y →
      (1 : ℝ) / 2 * |y - x| ≤ |φ_bessel ℓ y - φ_bessel ℓ x| := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      have h := hφ_slope x y hx hxy
      rw [abs_of_nonneg (by linarith)]
      exact h
    · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
      have h := hφ_slope y x hy hyx
      rw [abs_of_nonneg (by linarith)]
      exact h
  -- 4. Choose N₀ ≥ 1 so a_{N₀} ≥ φ_bessel ℓ R₀ + 2*π
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((φ_bessel ℓ R₀ + 2 * Real.pi) / Real.pi + R₀)
  let N₀ : ℕ := max 1 N₁
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have ha_ge : ∀ n : ℕ, N₀ ≤ n →
      φ_bessel ℓ R₀ + Real.pi ≤ ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi := by
    intro n hn
    have h1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N₁) hn)
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : (φ_bessel ℓ R₀ + 2 * Real.pi) / Real.pi < (n : ℝ) := by linarith
    have h3 := (div_lt_iff₀ hpi).mp h2
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) / 2 := by positivity
    nlinarith
  -- 5. For each n ≥ N₀, construct lam n ≥ R₀ with φ_bessel ℓ (lam n) = a_n
  have hex_lam : ∀ n : ℕ, N₀ ≤ n →
      ∃ z : ℝ, R₀ ≤ z ∧ φ_bessel ℓ z = ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi := by
    intro n hn
    let a := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
    have ha_def : a = ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi := rfl
    have hlo : φ_bessel ℓ R₀ ≤ a := by linarith [ha_ge n hn, Real.pi_pos]
    let hi := max R₀ (a + Real.pi)
    have hhi_ge : R₀ ≤ hi := le_max_left _ _
    have hhi : a ≤ φ_bessel ℓ hi := by
      have harctan : -(Real.pi / 2) < ψ_bessel ℓ (1 / (2 * hi)) := Real.neg_pi_div_two_lt_arctan _
      have ha_le : a + Real.pi ≤ hi := le_max_right _ _
      unfold φ_bessel
      linarith [Real.pi_pos]
    have hcont : ContinuousOn (φ_bessel ℓ) (Set.Icc R₀ hi) := fun s hs =>
      (hφ_deriv s hs.1).1.continuousAt.continuousWithinAt
    obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hhi_ge hcont ⟨hlo, hhi⟩
    exact ⟨z, hz.1, heq⟩
  classical
  let lam : ℕ → ℝ := fun n =>
    if h : N₀ ≤ n then Classical.choose (hex_lam n h) else 0
  have hlam_ge : ∀ n, N₀ ≤ n → R₀ ≤ lam n := fun n hn => by
    simp only [lam, dif_pos hn]; exact (Classical.choose_spec (hex_lam n hn)).1
  have hlam_eq : ∀ n, N₀ ≤ n → φ_bessel ℓ (lam n) = ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi := fun n hn => by
    simp only [lam, dif_pos hn]; exact (Classical.choose_spec (hex_lam n hn)).2
  refine ⟨N₀, hN₀_ge1, lam, ?_, ?_, ?_⟩
  · -- StrictMonoOn lam {n | N₀ ≤ n}
    intro n₁ hn₁ n₂ hn₂ hlt
    have h1 := hlam_eq n₁ hn₁
    have h2 := hlam_eq n₂ hn₂
    have ha_lt : φ_bessel ℓ (lam n₁) < φ_bessel ℓ (lam n₂) := by
      rw [h1, h2]
      have hcast : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hlt
      nlinarith [Real.pi_pos]
    by_contra hge
    push_neg at hge
    have hle := hφ_slope (lam n₂) (lam n₁) (hlam_ge n₂ hn₂) hge
    linarith
  · -- IsSingularDirichletEigenvalue ℓ (lam n)
    intro n hn
    have hlam_pos : 0 < lam n := lt_of_lt_of_le hR₀_pos (hlam_ge n hn)
    refine ⟨hlam_pos, fun x => u_bessel ℓ (lam n * x), ?_, ?_, ?_, ?_⟩
    · -- Nontrivial on (0, 1): pick z₀ ∈ (R₀, lam n) with φ_bessel ℓ z₀ = a_n - π/2
      let a := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
      have ha_def : a = ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi := rfl
      have hlo : φ_bessel ℓ R₀ ≤ a - Real.pi / 2 := by linarith [ha_ge n hn, Real.pi_pos]
      have hhi : a - Real.pi / 2 ≤ φ_bessel ℓ (lam n) := by
        rw [hlam_eq n hn]; linarith [Real.pi_pos]
      have hcont : ContinuousOn (φ_bessel ℓ) (Set.Icc R₀ (lam n)) := fun s hs =>
        (hφ_deriv s hs.1).1.continuousAt.continuousWithinAt
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc (hlam_ge n hn) hcont ⟨hlo, hhi⟩
      have hz₀_pos : 0 < z₀ := lt_of_lt_of_le hR₀_pos hz₀.1
      have hz₀_lt : z₀ < lam n := by
        by_contra hge
        have heq : z₀ = lam n := le_antisymm hz₀.2 (not_lt.mp hge)
        rw [heq, hlam_eq n hn] at hz₀_eq
        linarith [Real.pi_pos]
      refine ⟨z₀ / lam n, ⟨div_pos hz₀_pos hlam_pos, (div_lt_one hlam_pos).mpr hz₀_lt⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (ne_of_gt hlam_pos)]
      have hPz₀ : 0 < Polynomial.eval (1 / (2 * z₀)) (hankelP ℓ) := by
        have ht := hR₀_inv z₀ hz₀.1
        have := hP_ge _ ⟨by linarith [ht.1], ht.2⟩
        linarith
      rw [u_bessel_eq_polar ℓ hPz₀, hz₀_eq]
      have hsqrt_pos : 0 < Real.sqrt ((Polynomial.eval (1 / (2 * z₀)) (hankelP ℓ)) ^ 2 +
          (Polynomial.eval (1 / (2 * z₀)) (hankelQ ℓ)) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hsin_eq : Real.sin (a - Real.pi / 2 - (ℓ : ℝ) * Real.pi / 2) = -Real.cos ((n : ℝ) * Real.pi) := by
        have harg : a - Real.pi / 2 - (ℓ : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi - Real.pi / 2 := by
          simp only [a]; ring
        rw [harg, Real.sin_sub_pi_div_two]
      rw [hsin_eq]
      have hcos_ne : Real.cos ((n : ℝ) * Real.pi) ≠ 0 := by
        rw [Real.cos_nat_mul_pi]
        exact pow_ne_zero n (by norm_num)
      exact mul_ne_zero (ne_of_gt hsqrt_pos) (neg_ne_zero.mpr hcos_ne)
    · -- ODE on x > 0
      intro x hx
      exact u_bessel_ode ℓ hlam_pos hx
    · -- Tendsto to 0 as x → 0⁺
      have hlin : Filter.Tendsto (fun x : ℝ => lam n * x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h := (continuous_const_mul (lam n)).continuousAt (x := (0 : ℝ))
          simpa using h.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact mul_pos hlam_pos hx
      exact (u_bessel_tendsto_zero ℓ).comp hlin
    · -- Boundary condition y 1 = 0
      dsimp only
      rw [mul_one]
      have hP1 : 0 < Polynomial.eval (1 / (2 * lam n)) (hankelP ℓ) := by
        have ht := hR₀_inv (lam n) (hlam_ge n hn)
        have := hP_ge _ ⟨by linarith [ht.1], ht.2⟩
        linarith
      rw [u_bessel_eq_polar ℓ hP1, hlam_eq n hn]
      have harg : ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi - (ℓ : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
  · -- All-orders asymptotic bound for arbitrary M : ℕ
    intro M
    let νR : ℝ := (ℓ : ℝ) + 1 / 2
    obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := ψ_bessel_taylor_bound ℓ M hδ_pos hP_ge
    obtain ⟨δ₂, hδ₂_pos, B₂, hB₂_nonneg, hB₂⟩ := formal_inversion_trunc_bound νR M
    -- Choose threshold N_cut ≥ N₀ so that for n ≥ N_cut:
    -- t_n = 1/(2*a_n) ≤ min δ₂ (δ/2), and λ̃_n = a_n + gM(t_n) ≥ R₀
    let t_cut : ℝ := min δ₂ (δ / 2)
    have ht_cut_pos : 0 < t_cut := lt_min hδ₂_pos (by linarith)
    let gBound : ℝ := ∑ m ∈ Finset.range (M + 1), |singularR νR m|
    obtain ⟨N_raw, hN_raw⟩ := exists_nat_gt
      (max (1 / (2 * Real.pi * t_cut)) ((R₀ + gBound + 1) / Real.pi) + 1)
    let N_cut : ℕ := max N₀ (max 1 N_raw)
    -- Bound for n ≥ N_cut
    let B_tail : ℝ := 2 * (B₂ + B₁ * 2 ^ (2 * M + 3))
    have htail : ∀ n : ℕ, N_cut ≤ n →
        let a : ℝ := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
        |lam n - (a + ∑ m ∈ Finset.range (M + 1), singularR νR m / (2 * a) ^ (2 * m + 1))| ≤
          B_tail / (n : ℝ) ^ (2 * M + 3) := by
      intro n hn
      have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left 1 N_raw) (le_max_right N₀ _)) hn
      have hn_raw : (N_raw : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_trans (le_max_right 1 N_raw) (le_max_right N₀ _)) hn)
      let a : ℝ := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_ge_npi : (n : ℝ) * Real.pi ≤ a := by
        simp only [a]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) ℓ]
      have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) ha_ge_npi
      let t : ℝ := 1 / (2 * a)
      have ht_pos : 0 < t := by positivity
      have ht_le_inv_n : t ≤ 1 / (n : ℝ) := by
        simp only [t]
        rw [one_div_le_one_div (by positivity) hn_pos]
        nlinarith [Real.pi_gt_three]
      have ht_le_1 : t ≤ 1 := by
        refine le_trans ht_le_inv_n ?_
        rw [div_le_one hn_pos]
        exact_mod_cast hn1
      have ht_le_cut : t ≤ t_cut := by
        have h1 : 1 / (2 * Real.pi * t_cut) < (n : ℝ) := by
          have := le_max_left (1 / (2 * Real.pi * t_cut)) ((R₀ + gBound + 1) / Real.pi)
          linarith
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi * t_cut)).mp h1
        simp only [t]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have ht_le_δ₂ : t ≤ δ₂ := le_trans ht_le_cut (min_le_left _ _)
      have ht_le_halfδ : t ≤ δ / 2 := le_trans ht_le_cut (min_le_right _ _)
      let gM : ℝ := ∑ m ∈ Finset.range (M + 1), singularR νR m * t ^ (2 * m + 1)
      have hgM_eq : gM = ∑ m ∈ Finset.range (M + 1), singularR νR m / (2 * a) ^ (2 * m + 1) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [t, div_pow, one_pow]
        ring
      have hgM_abs : |gM| ≤ gBound := by
        calc
          |gM| ≤ ∑ m ∈ Finset.range (M + 1), |singularR νR m * t ^ (2 * m + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range (M + 1), |singularR νR m| := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul, abs_pow, abs_of_pos ht_pos]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (le_of_lt ht_pos) ht_le_1)
      let lam_approx : ℝ := a + gM
      have hlam_approx_ge : R₀ ≤ lam_approx := by
        have h1 : (R₀ + gBound + 1) / Real.pi < (n : ℝ) := by
          have := le_max_right (1 / (2 * Real.pi * t_cut)) ((R₀ + gBound + 1) / Real.pi)
          linarith
        have h2 := (div_lt_iff₀ Real.pi_pos).mp h1
        have h3 := (abs_le.mp hgM_abs).1
        linarith
      let D : ℝ := 1 + 2 * t * gM
      have hinv_bd := hB₂ t ⟨le_of_lt ht_pos, ht_le_δ₂⟩
      have hD_ge : (1 : ℝ) / 2 ≤ D := hinv_bd.1
      have hD_pos : 0 < D := by linarith
      let w : ℝ := 1 / (2 * lam_approx)
      have hw_eq : w = t / D := by
        have h2a : 2 * a ≠ 0 := ne_of_gt (by positivity)
        have hlam_a : 2 * lam_approx = 2 * a * D := by
          simp only [lam_approx, D, t]
          field_simp
        simp only [w, hlam_a, t]
        field_simp
      have hw_pos : 0 < w := by
        rw [hw_eq]; exact div_pos ht_pos hD_pos
      have hw_le_2t : w ≤ 2 * t := by
        rw [hw_eq, div_le_iff₀ hD_pos]; nlinarith
      have hw_le_δ : w ≤ δ := by linarith
      have hψ_bd := hB₁ w ⟨le_of_lt hw_pos, hw_le_δ⟩
      have hφ_err : |φ_bessel ℓ lam_approx - a| ≤ (B₂ + B₁ * 2 ^ (2 * M + 3)) * t ^ (2 * M + 3) := by
        have hdiff : φ_bessel ℓ lam_approx - a =
            (gM - ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * (t / D) ^ (2 * m + 1)) +
            (ψ_bessel ℓ w + ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * w ^ (2 * m + 1)) := by
          unfold φ_bessel
          change lam_approx + ψ_bessel ℓ w - a = _
          rw [hw_eq]
          simp only [lam_approx]
          ring
        rw [hdiff]
        calc
          |(gM - ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * (t / D) ^ (2 * m + 1)) +
              (ψ_bessel ℓ w + ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * w ^ (2 * m + 1))|
            ≤ |gM - ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * (t / D) ^ (2 * m + 1)| +
                |ψ_bessel ℓ w + ∑ m ∈ Finset.range (M + 1), singularKdVIntegral νR m * w ^ (2 * m + 1)| :=
                abs_add_le _ _
          _ ≤ B₂ * t ^ (2 * M + 3) + B₁ * w ^ (2 * M + 3) := add_le_add hinv_bd.2 hψ_bd
          _ ≤ B₂ * t ^ (2 * M + 3) + B₁ * (2 * t) ^ (2 * M + 3) := by
                gcongr
          _ = (B₂ + B₁ * 2 ^ (2 * M + 3)) * t ^ (2 * M + 3) := by rw [mul_pow]; ring
      -- Apply MVT slope bound on φ_bessel ℓ between lam_approx and lam n
      have hslope := hφ_abs_slope lam_approx (lam n) hlam_approx_ge (hlam_ge n hn0)
      rw [hlam_eq n hn0, abs_sub_comm a (φ_bessel ℓ lam_approx)] at hslope
      have hbound_t : |lam n - lam_approx| ≤ B_tail * t ^ (2 * M + 3) := by
        simp only [B_tail]; linarith
      have ht_pow : t ^ (2 * M + 3) ≤ 1 / (n : ℝ) ^ (2 * M + 3) := by
        have h := pow_le_pow_left₀ (le_of_lt ht_pos) ht_le_inv_n (2 * M + 3)
        simpa [one_div, inv_pow] using h
      dsimp only
      change |lam n - (a + ∑ m ∈ Finset.range (M + 1), singularR νR m / (2 * a) ^ (2 * m + 1))| ≤ _
      rw [← hgM_eq]
      calc
        |lam n - (a + gM)| ≤ B_tail * t ^ (2 * M + 3) := hbound_t
        _ ≤ B_tail * (1 / (n : ℝ) ^ (2 * M + 3)) :=
            mul_le_mul_of_nonneg_left ht_pow (by positivity)
        _ = B_tail / (n : ℝ) ^ (2 * M + 3) := by ring
    -- Absorb the finitely many n ∈ [N₀, N_cut) into C!
    let f_err : ℕ → ℝ := fun n =>
      let a : ℝ := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
      |lam n - (a + ∑ m ∈ Finset.range (M + 1), singularR νR m / (2 * a) ^ (2 * m + 1))| *
        (n : ℝ) ^ (2 * M + 3)
    let C : ℝ := max B_tail (∑ k ∈ Finset.range N_cut, f_err k)
    refine ⟨C, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hn)
    by_cases hcut : N_cut ≤ n
    · calc
        _ ≤ B_tail / (n : ℝ) ^ (2 * M + 3) := htail n hcut
        _ ≤ C / (n : ℝ) ^ (2 * M + 3) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hn_pos) _)
    · have hlt : n < N_cut := not_le.mp hcut
      have hsingle : f_err n ≤ ∑ k ∈ Finset.range N_cut, f_err k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg k) _))
          (Finset.mem_range.mpr hlt)
      have hleC : f_err n ≤ C := le_trans hsingle (le_max_right _ _)
      rw [le_div_iff₀ (pow_pos hn_pos _)]
      exact hleC

end Section5

end OMA.P_mo_506551

theorem OMA.solution : type_of% @OMA.S_mo_506551.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.P_mo_506551.invPoly_pos_int_coeff,
      OMA.P_mo_506551.invPoly_quasiHomog,
      OMA.P_mo_506551.kdvPoly_quasiHomog⟩
  · intro R _ _ x
    exact OMA.P_mo_506551.delmastro_and_lagrange x
  · exact ⟨OMA.P_mo_506551.kdvPoly_explicit, OMA.P_mo_506551.invPoly_explicit⟩
  · exact OMA.P_mo_506551.hankel_phase_identity
  · exact OMA.P_mo_506551.singular_eigenvalue_asymptotics


