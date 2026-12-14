import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3
import Mathlib

/-!
# Plane Jacobian pairs at a corner above the diagonal

Credit: @mattdax
SPDX-License-Identifier: Apache-2.0

Normalize a pair of nondividing partial degrees. Separate the passage
to a rectangle from the restriction on an edge below it. The degree
descent in this file also explains why just the first two steps suffice
when either coordinate has small total degree.

The geometric approach is motivated by Guccione, Guccione and Valqui,
On the shape of possible counterexamples to the Jacobian Conjecture,
arXiv 1401.1784, especially Lemma 2.2 and Theorem 2.6. The hypotheses
below are stated for partial degrees and signed supporting lines.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1

open Polynomial

noncomputable section

/-- Pass to a rectangular pair. The first leading coefficient has a zero
of order at least the outer degree. The size of the first upper corner
does not increase. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    ∀ (f g : K[X][X]) (c : K), c ≠ 0 →
      D f*g.derivative - f.derivative*D g = C (C c) →
      0 < f.natDegree → 0 < g.natDegree →
      ¬ f.natDegree ∣ g.natDegree → ¬ g.natDegree ∣ f.natDegree →
      ∃ (p q : K[X][X]) (d : K), d ≠ 0 ∧
        D p*q.derivative - p.derivative*D q = C (C d) ∧
        0 < p.natDegree ∧ 0 < q.natDegree ∧
        ¬ p.natDegree ∣ q.natDegree ∧ ¬ q.natDegree ∣ p.natDegree ∧
        p.natDegree ≤ p.leadingCoeff.natTrailingDegree ∧
        (∀ i, (p.coeff i).natDegree ≤ p.leadingCoeff.natDegree) ∧
        (∀ i, (q.coeff i).natDegree ≤ q.leadingCoeff.natDegree) ∧
        p.natDegree + p.leadingCoeff.natDegree ≤ f.natDegree + f.leadingCoeff.natDegree

/-- Find the crossing of the diagonal on a common lower supporting edge.
The two normalized endpoints are (u,v) and (i,j). The additional lattice
point (k,l) records the constraint from a second Jacobian bracket. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    ∀ (p q : K[X][X]) (d : K) (r s t : ℕ), d ≠ 0 →
      D p*q.derivative - p.derivative*D q = C (C d) →
      1 < r → 1 < s → Nat.Coprime r s → 0 < t →
      p.natDegree = r*t → q.natDegree = s*t →
      p.natDegree ≤ p.leadingCoeff.natTrailingDegree →
      ∃ u v i j k l : ℕ, u < v ∧ j < i ∧ 2 ≤ k ∧ k*i < u ∧
        k*v = l*u ∧ (k-1)*(v-j) = (l-1)*(u-i) ∧
        u ≤ t ∧ r*v ≤ p.leadingCoeff.natTrailingDegree ∧
        ∀ (P : K[X][X]) (z : ℕ), (P = p ∧ z = r) ∨ (P = q ∧ z = s) →
          (P.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (P.coeff (z*i)).coeff (z*j) ≠ 0 ∧
          ∀ x y : ℕ, (P.coeff x).coeff y ≠ 0 →
            (v-j)*x + (u-i)*(z*v) ≤ (v-j)*(z*u) + (u-i)*y

/-- Exclude the remaining rectangular pairs, with a prescribed common
edge and arithmetic restrictions on its endpoints. -/
def H3 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    ∀ (p q : K[X][X]) (d : K) (r s t u v i j k l : ℕ),
      1 < r → 1 < s → Nat.Coprime r s → 0 < t →
      p.natDegree = r*t → q.natDegree = s*t →
      p.natDegree ≤ p.leadingCoeff.natTrailingDegree →
      (∀ h, (p.coeff h).natDegree ≤ p.leadingCoeff.natDegree) →
      (∀ h, (q.coeff h).natDegree ≤ q.leadingCoeff.natDegree) →
      u < v → j < i → 2 ≤ k → k*i < u →
      k*v = l*u → (k-1)*(v-j) = (l-1)*(u-i) →
      u ≤ t → r*v ≤ p.leadingCoeff.natTrailingDegree →
      3 ≤ u → 9 ≤ u+v → 18 ≤ p.natDegree + p.leadingCoeff.natDegree →
      (∀ (P : K[X][X]) (z : ℕ), (P = p ∧ z = r) ∨ (P = q ∧ z = s) →
        (P.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (P.coeff (z*i)).coeff (z*j) ≠ 0 ∧
        ∀ x y : ℕ, (P.coeff x).coeff y ≠ 0 →
          (v-j)*x + (u-i)*(z*v) ≤ (v-j)*(z*u) + (u-i)*y) →
      d ≠ 0 → D p*q.derivative - p.derivative*D q ≠ C (C d)


/-- Split off the common factor. Neither primitive coordinate can be one. -/
lemma split_degrees {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ¬ n ∣ m) (h' : ¬ m ∣ n) :
    ∃ r s t : ℕ, 1 < r ∧ 1 < s ∧ Nat.Coprime r s ∧ 0 < t ∧ n = r*t ∧ m = s*t := by
  let t := Nat.gcd n m
  have ht : 0 < t := Nat.gcd_pos_of_pos_left m hn
  have hn' : n = n/t*t := (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
  have hm' : m = m/t*t := (Nat.div_mul_cancel (Nat.gcd_dvd_right n m)).symm
  have aux {a b u : ℕ} (ha : 0 < a) (e : a = u*t) (htb : t ∣ b)
      (hab : ¬ a ∣ b) : 1 < u := by
    by_contra! hu
    rcases (show u = 0 ∨ u = 1 by omega) with hu|hu
    · rw [hu,zero_mul] at e
      omega
    rw [hu,one_mul] at e
    exact hab (e.symm ▸ htb)
  exact ⟨n/t,m/t,t,aux hn hn' (Nat.gcd_dvd_right n m) h,
    aux hm hm' (Nat.gcd_dvd_left n m) h',Nat.coprime_div_gcd_div_gcd ht,ht,hn',hm'⟩

/-- A crossing edge with the additional lattice point forces a corner
of total size at least nine before either degree multiplier is applied. -/
theorem corner_size {u v i j k l : ℕ} (hu : u < v) (hj : j < i)
    (hk : 2 ≤ k) (hki : k*i < u) (hkv : k*v = l*u) : 3 ≤ u ∧ 9 ≤ u+v := by
  have hku : k < u := lt_of_le_of_lt (Nat.le_mul_of_pos_right k (by omega)) hki
  refine ⟨by omega,?_⟩
  by_contra! h
  have hu' : u = 3 := by omega
  have hk' : k = 2 := by omega
  rw [hu',hk'] at hkv
  omega

variable {K : Type} [Field K] [CharZero K]

theorem closed_bounds [IsAlgClosed K] (normalize : H1) (crossing : H2)
    (f g : K[X][X]) (c : K) (hc : c ≠ 0)
    (hj : let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
      D f*g.derivative - f.derivative*D g = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < g.natDegree)
    (hd : ¬ f.natDegree ∣ g.natDegree) (hd' : ¬ g.natDegree ∣ f.natDegree) :
    18 ≤ f.natDegree + f.leadingCoeff.natDegree ∧ (H3 → False) := by
  obtain ⟨p,q,d,hc',hjac,hp,hq,hdp,hdq,hord,hrp,hrq,hsize⟩ :=
    normalize f g c hc hj hn hm hd hd'
  obtain ⟨r,s,t,hr,hs,hcop,ht,hpt,hqt⟩ := split_degrees hp hq hdp hdq
  obtain ⟨u,v,i,j,k,l,hu,hj',hk,hki,hkv,hdir,ht',hv,hsupp⟩ :=
    crossing p q d r s t hc' hjac hr hs hcop ht hpt hqt hord
  obtain ⟨hu',hsz⟩ := corner_size hu hj' hk hki hkv
  have hbig : 18 ≤ p.natDegree + p.leadingCoeff.natDegree := by
    calc
      18 = 2*9 := rfl
      _ ≤ r*(u+v) := Nat.mul_le_mul hr hsz
      _ = r*u + r*v := Nat.mul_add _ _ _
      _ ≤ r*t + p.leadingCoeff.natDegree := Nat.add_le_add
        (Nat.mul_le_mul_left r ht') (hv.trans (natTrailingDegree_le_natDegree _))
      _ = _ := by rw [hpt]
  refine ⟨hbig.trans hsize,fun tail => ?_⟩
  exact tail p q d r s t u v i j k l hr hs hcop ht hpt hqt hord hrp hrq
    hu hj' hk hki hkv hdir ht' hv hu' hsz hbig hsupp hc' hjac


/-- Both conclusions descend to the original field, since degrees are
unchanged by an injective map on coefficients. -/
theorem bounds (normalize : H1) (crossing : H2)
    (f g : K[X][X]) (c : K) (hc : c ≠ 0)
    (hj : let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
      D f*g.derivative - f.derivative*D g = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < g.natDegree)
    (hd : ¬ f.natDegree ∣ g.natDegree) (hd' : ¬ g.natDegree ∣ f.natDegree) :
    18 ≤ f.natDegree + f.leadingCoeff.natDegree ∧ (H3 → False) := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let σ := Polynomial.mapRingHom ι
  let D : Derivation K K[X][X] K[X][X] :=
    PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
  let E : Derivation L L[X][X] L[X][X] :=
    PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' L _).mapCoeffs
  have hi : Function.Injective σ := Polynomial.map_injective ι ι.injective
  have hD (p : K[X][X]) (i : ℕ) : (D p).coeff i = (p.coeff i).derivative := rfl
  have hE (p : L[X][X]) (i : ℕ) : (E p).coeff i = (p.coeff i).derivative := rfl
  have hσ (p : K[X][X]) : E (p.map σ) = (D p).map σ := by
    ext i : 1
    rw [hE,coeff_map,coeff_map,hD]
    exact derivative_map _ ι
  have h' : E (f.map σ)*(g.map σ).derivative - (f.map σ).derivative*E (g.map σ) =
      C (C (ι c)) := by
    change D f*g.derivative - f.derivative*D g = C (C c) at hj
    rw [hσ,hσ,derivative_map,derivative_map,← Polynomial.map_mul,← Polynomial.map_mul,
      ← Polynomial.map_sub,hj,map_C]
    exact congrArg C (Polynomial.map_C ι)
  have hp := natDegree_map_eq_of_injective hi f
  have hq := natDegree_map_eq_of_injective hi g
  have h := closed_bounds normalize crossing (f.map σ) (g.map σ) (ι c)
    ((map_ne_zero_iff ι ι.injective).mpr hc) h' (by rwa [hp]) (by rwa [hq])
      (by rwa [hp,hq]) (by rwa [hp,hq])
  have hl : ((f.map σ).leadingCoeff).natDegree = f.leadingCoeff.natDegree := by
    rw [leadingCoeff_map_of_injective hi]
    exact natDegree_map_eq_of_injective ι.injective f.leadingCoeff
  rwa [hp,hl] at h

/-- Read the highest coefficient of the logarithmic derivative identity. -/
lemma degree_relation {p q : K[X]} {n m : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (m : K[X])*p.derivative*q = (n : K[X])*p*q.derivative) :
    m*p.natDegree = n*q.natDegree := by
  have he (u : K[X]) (i : ℕ) : (X*u.derivative).coeff i = u.coeff i * i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have hl (u : K[X]) : (X*u.derivative).natDegree ≤ u.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [he,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have hs : C (m : K) * (X*p.derivative*q) = C (n : K) * (p*(X*q.derivative)) := by
    rw [C_eq_natCast,C_eq_natCast]
    linear_combination X * h
  have ht := congrArg (fun u : K[X] => u.coeff (p.natDegree+q.natDegree)) hs
  rw [coeff_C_mul,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (hl p) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (hl q),he,he,coeff_natDegree,coeff_natDegree] at ht
  suffices (m : K)*p.natDegree = (n : K)*q.natDegree by exact_mod_cast this
  apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
                                      (leadingCoeff_ne_zero.mpr hq))
  linear_combination ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L470-L492 (via LTS Wiki)
lemma corner_le_of_degree_le {f g : K[X][X]} {c : K}
    (hj : let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
      D f*g.derivative - f.derivative*D g = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < g.natDegree) (h : f.natDegree ≤ g.natDegree) :
    f.natDegree + f.leadingCoeff.natDegree ≤ g.natDegree + g.leadingCoeff.natDegree := by
  have hh := degree_relation (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm))
    (LinearCoordinate.leading_relation f g c hn hm hj)
  apply Nat.add_le_add h
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [hh]
  exact Nat.mul_le_mul_right _ h


section Coordinates

open MvPolynomial (RegularFunction)

variable (E : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X])
  (hE : E = (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))))

omit [CharZero K] in
lemma inner_degree_le (p : MvPolynomial (Fin 1) K) :
    (MvPolynomial.uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro v hv
  rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_monomial]
  apply (natDegree_C_mul_le _ _).trans
  rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum,natDegree_X_pow]
  exact MvPolynomial.le_totalDegree hv

include hE

omit [CharZero K] in
lemma corner_le_total (p : MvPolynomial (Fin 2) K) :
    (E p).natDegree + (E p).leadingCoeff.natDegree ≤ p.totalDegree := by
  subst E
  let f := MvPolynomial.finSuccEquiv K 1 p
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  change (f.map e.toRingHom).natDegree + (f.map e.toRingHom).leadingCoeff.natDegree ≤ _
  rw [natDegree_map_eq_of_injective e.injective,leadingCoeff_map_of_injective e.injective]
  by_cases hf : f = 0
  · simp [hf]
  have hh : f.coeff f.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  have ht := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p f.natDegree hh
  rw [add_comm]
  exact (Nat.add_le_add_right (inner_degree_le f.leadingCoeff) _).trans ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L302-L308 (via LTS Wiki)
omit [CharZero K] in
lemma transport (F : RegularFunction K (Fin 2) (Fin 2)) :
    E F.Jacobian.det = -(
      let D : Derivation K K[X][X] K[X][X] :=
        PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
      D (E (F 0))*(E (F 1)).derivative - (E (F 0)).derivative*D (E (F 1))) := by
  subst E
  exact LinearCoordinate.nested_jacobian F

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L270-L271 (via LTS Wiki)
omit [CharZero K] hE in
lemma transport_C (c : K) : E (MvPolynomial.C c) = C (C c) := E.commutes c

omit [CharZero K] in
lemma nested_jac (F : RegularFunction K (Fin 2) (Fin 2)) (c : K)
    (h : F.Jacobian.det = MvPolynomial.C c) :
    let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    D (E (F 0))*(E (F 1)).derivative - (E (F 0)).derivative*D (E (F 1)) =
      C (C (-c)) := by
  have he := transport E hE F
  rw [h,transport_C E c] at he
  rw [map_neg,map_neg,he,neg_neg]


omit hE

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L389-L392 (via LTS Wiki)
omit [CharZero K] in
lemma comp_assoc (F G H : RegularFunction K (Fin 2) (Fin 2)) : (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (MvPolynomial.bind₁_bind₁ G F (H i)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L394-L397 (via LTS Wiki)
omit [CharZero K] in
lemma comp_id (F : RegularFunction K (Fin 2) (Fin 2)) : F.comp (MvPolynomial.RegularFunction.id K (Fin 2)) = F := by
  funext i
  exact MvPolynomial.bind₁_X_right F i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L399-L403 (via LTS Wiki)
omit [CharZero K] in
lemma id_comp (F : RegularFunction K (Fin 2) (Fin 2)) : (MvPolynomial.RegularFunction.id K (Fin 2)).comp F = F := by
  funext i
  change MvPolynomial.bind₁ MvPolynomial.X (F i) = F i
  rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L546-L557 (via LTS Wiki)
omit [CharZero K] in
lemma cancel_output_change {F T U : RegularFunction K (Fin 2) (Fin 2)}
    (hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2))
    (h : (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp (F.comp T) = RegularFunction.id K (Fin 2) ∧ (F.comp T).comp G = RegularFunction.id K (Fin 2))) : (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2)) := by
  obtain ⟨G,hG₁,hG₂⟩ := h
  have he : G.comp F = U := by
    calc
      _ = (G.comp F).comp (MvPolynomial.RegularFunction.id K (Fin 2)) := (comp_id _).symm
      _ = ((G.comp F).comp T).comp U := by rw [comp_assoc (G.comp F) T U, hTU]
      _ = (G.comp (F.comp T)).comp U := congrArg (fun A => A.comp U) (comp_assoc G F T)
      _ = _ := by rw [hG₁, id_comp]
  exact ⟨T.comp G, by rw [comp_assoc, he, hTU], by rw [← comp_assoc, hG₂]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L559-L559 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L561-L568 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L570-L581 (via LTS Wiki)
omit [CharZero K] in
lemma exchange (F : RegularFunction K (Fin 2) (Fin 2)) :
    ∃ S : RegularFunction K (Fin 2) (Fin 2), S 0 = F 1 ∧ S 1 = F 0 ∧
      S.Jacobian.det = -F.Jacobian.det ∧
      ((∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp S = RegularFunction.id K (Fin 2) ∧ S.comp G = RegularFunction.id K (Fin 2)) → (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2))) := by
  let T : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 1, MvPolynomial.X 0]
  have h0 : F.comp T 0 = F 1 := MvPolynomial.bind₁_X_right F 1
  have h1 : F.comp T 1 = F 0 := MvPolynomial.bind₁_X_right F 0
  refine ⟨F.comp T,h0,h1,?_,cancel_output_change (U := T) ?_⟩
  · rw [Matrix.det_fin_two,Matrix.det_fin_two]
    change MvPolynomial.pderiv 0 (F.comp T 0) * MvPolynomial.pderiv 1 (F.comp T 1) -
      MvPolynomial.pderiv 0 (F.comp T 1) * MvPolynomial.pderiv 1 (F.comp T 0) =
      -(MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
        MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0))
    rw [h0,h1]
    ring
  funext i
  fin_cases i
  · exact MvPolynomial.bind₁_X_right T 1
  · exact MvPolynomial.bind₁_X_right T 0

include hE

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L496-L538 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L592-L624 (via LTS Wiki)
lemma lower_second (F : RegularFunction K (Fin 2) (Fin 2)) (c : K)
    (h : F.Jacobian.det = MvPolynomial.C c)
    (hp : 0 < (E (F 0)).natDegree) (hq : 0 < (E (F 1)).natDegree)
    (hd : (E (F 0)).natDegree ∣ (E (F 1)).natDegree) :
    ∃ F' : RegularFunction K (Fin 2) (Fin 2), F' 0 = F 0 ∧
      (E (F' 1)).natDegree < (E (F 1)).natDegree ∧
      F'.Jacobian.det = MvPolynomial.C c ∧ ((∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F' = RegularFunction.id K (Fin 2) ∧ F'.comp G = RegularFunction.id K (Fin 2)) → (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2))) := by
  obtain ⟨d,hd⟩ := hd
  have hc := nested_jac E hE F c h
  obtain ⟨s,hs,hnew⟩ := LinearCoordinate.cancel_divisible_outer_degree _ _ (-c) hp hq d hd hc
  let T : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let U : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let F' := F.comp T
  have h0 : F' 0 = F 0 := MvPolynomial.bind₁_X_right F 0
  have h1 : F' 1 = F 1 - MvPolynomial.C s*(F 0)^d := by
    change MvPolynomial.bind₁ F (MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d) = _
    simp
  have h1n : E (F' 1) = E (F 1)-C (C s)*(E (F 0))^d := by
    rw [h1, map_sub, map_mul, transport_C E, map_pow]
  have hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2) := by
    funext i
    fin_cases i
    · exact MvPolynomial.bind₁_X_right T 0
    · change MvPolynomial.bind₁ T (MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d) =
        MvPolynomial.X 1
      rw [map_add,map_mul,map_pow,MvPolynomial.bind₁_X_right,MvPolynomial.bind₁_X_right]
      simp [T]

  refine ⟨F',h0,?_,?_,cancel_output_change hTU⟩
  · rwa [h1n]
  · apply E.injective
    rw [transport E hE,h0,h1n,transport_C E]
    exact (congrArg Neg.neg hnew).trans (by rw [map_neg,map_neg,neg_neg])


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L407-L464 (via LTS Wiki)
lemma outer_small (F : RegularFunction K (Fin 2) (Fin 2)) (c : K) (hc : c ≠ 0)
    (h : F.Jacobian.det = MvPolynomial.C c) (hd : (E (F 0)).natDegree ≤ 1) :
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2) := by
  subst E
  exact LinearCoordinate.invert_of_outer_degree_le_one F hd c hc h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L626-L660 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
/-- Descent preserves a small first upper corner. When the roles are reversed,
the ratio of the two leading degrees ensures the new first corner is no larger. -/
theorem descend (norm : H1) (edge : H2) (F : RegularFunction K (Fin 2) (Fin 2))
    (c : K) (hc : c ≠ 0) (h : F.Jacobian.det = MvPolynomial.C c)
    (hsize : H3 ∨ (E (F 0)).natDegree + (E (F 0)).leadingCoeff.natDegree < 18) :
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2) := by
  generalize hn : (E (F 0)).natDegree + (E (F 1)).natDegree = n
  induction n using Nat.strong_induction_on generalizing F c with
  | h n ih =>
    obtain ⟨S,h0,h1,hj,hs⟩ := exchange F
    have hJ : S.Jacobian.det = MvPolynomial.C (-c) := by rw [hj,h,map_neg]
    by_cases hp : (E (F 0)).natDegree ≤ 1
    · exact outer_small E hE F c hc h hp
    by_cases hq : (E (F 1)).natDegree ≤ 1
    · exact hs (outer_small E hE S (-c) (neg_ne_zero.mpr hc) hJ (by rwa [h0]))
    have hp' : 0 < (E (F 0)).natDegree := by omega
    have hq' : 0 < (E (F 1)).natDegree := by omega
    by_cases hd : (E (F 0)).natDegree ∣ (E (F 1)).natDegree
    · obtain ⟨R,hr,hl,he,hi⟩ := lower_second E hE F c h hp' hq' hd
      apply hi
      exact ih _ (by rw [hr]; omega) R c hc he (by rwa [hr]) rfl
    have hj' := nested_jac E hE F c h
    by_cases hd' : (E (F 1)).natDegree ∣ (E (F 0)).natDegree
    · have hl := corner_le_of_degree_le (nested_jac E hE S (-c) hJ)
        (by rwa [h0]) (by rwa [h1]) (by rw [h0,h1]; exact Nat.le_of_dvd hp' hd')
      obtain ⟨R,hr,ht,he,hi⟩ := lower_second E hE S (-c) hJ (by rwa [h0]) (by rwa [h1])
        (by rwa [h0,h1])
      rw [h1] at ht hl
      apply hs
      apply hi
      refine ih _ (by rw [hr,h0]; omega) R (-c) (neg_ne_zero.mpr hc) he ?_ rfl
      rw [hr]
      exact hsize.imp_right (lt_of_le_of_lt hl)
    obtain ⟨hb,ht⟩ := bounds norm edge _ _ _ (neg_ne_zero.mpr hc) hj' hp' hq' hd hd'
    exact (hsize.elim ht (not_lt.mpr hb)).elim

end Coordinates


open MvPolynomial (RegularFunction)

/-- The bounded plane Jacobian theorem follows from the first two steps
alone, with no condition on the degree of the other component. -/
theorem small_plane (norm : H1) (edge : H2) (F : RegularFunction K (Fin 2) (Fin 2))
    (h : ∃ c : K, c ≠ 0 ∧ F.Jacobian.det = MvPolynomial.C c)
    (hsmall : (F 0).totalDegree < 18 ∨ (F 1).totalDegree < 18) :
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2) := by
  let E := (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))
  obtain ⟨c,hc,hj⟩ := h
  rcases hsmall with hp|hq
  · exact descend E rfl norm edge F c hc hj
      (.inr (lt_of_le_of_lt (corner_le_total E rfl (F 0)) hp))
  obtain ⟨S,h0,_,hs,hi⟩ := exchange F
  apply hi
  exact descend E rfl norm edge S (-c) (neg_ne_zero.mpr hc) (by rw [hs,hj,map_neg])
    (.inr (lt_of_le_of_lt (corner_le_total E rfl (S 0)) (by rwa [h0])))

theorem main : H1 → H2 → H3 →
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3.H2 := by
  intro norm edge tail K _ _ F h _ _ _ _ _
  obtain ⟨c,hc,hj⟩ := h
  exact descend _ rfl norm edge F c hc hj (.inl tail)

end

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1

