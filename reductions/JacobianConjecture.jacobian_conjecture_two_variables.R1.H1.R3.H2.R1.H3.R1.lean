import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1
import Mathlib

/-!
# Local and global restrictions at a crossing edge of a plane Jacobian pair

Credit: @mattdax
SPDX-License-Identifier: Apache-2.0

The Newton polygon method is motivated by J. A. Guccione, J. J. Guccione
and C. Valqui, On the shape of possible counterexamples to the Jacobian
Conjecture, arXiv 1401.1784, sections 5–7.

Write p as a polynomial in x over K[y]. On the supporting line
A i − B j = z D put y = 1, giving a univariate polynomial W z p.
The new hypotheses separate the arithmetic of its roots from the
propagation of a divisibility condition back to the top corner.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1

open Polynomial

noncomputable section

/-- Project a crossing edge and find a nonzero root with large order.
The two endpoints here are the actual extreme points on the line.
The factor r (respectively s) has been removed from both coordinates. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ)*i + (-(B : ℚ))*j = ↑(z*D : ℕ) then monomial i c else 0
    ∀ (p q : K[X][X]) (d : K) (r s t : ℕ),
      1 < r → 1 < s → Nat.Coprime r s → 0 < t →
      p.natDegree = r*t → q.natDegree = s*t →
      p.natDegree ≤ p.leadingCoeff.natTrailingDegree →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q = C (C d) →
      (∃ u v i j : ℕ, u < v ∧ j < i ∧ i < u ∧
        ∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
          (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
          ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 →
            (v-j)*a + (u-i)*(z*v) ≤ (v-j)*(z*u) + (u-i)*b) →
      ∃ (A B m D u v i j k l γ : ℕ) (x : K),
        m+B = A ∧ 0 < m ∧ 0 < B ∧ Nat.Coprime A B ∧ A ≤ D ∧
        u < v ∧ j < i ∧ A*u = D+B*v ∧ A*i = D+B*j ∧
        u ≤ t ∧ r*v ≤ p.leadingCoeff.natTrailingDegree ∧
        2 ≤ k ∧ D*k = m*u ∧ D*l = m*v ∧
        D < m*γ ∧ D+A*(B*γ) ≤ A*u ∧ x ≠ 0 ∧
        (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
          (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
          ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) ∧
        ∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
          (W A B D z f).natDegree = z*u ∧ (W A B D z f).natTrailingDegree = z*i ∧
          (taylor x (W A B D z f)).natTrailingDegree = z*γ

/-- The local obstruction at a high root. The exceptional ratio one
half is excluded, and the root either shares a factor with D or lies
strictly beyond the critical gap. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ)*i + (-(B : ℚ))*j = ↑(z*D : ℕ) then monomial i c else 0
    ∀ (p q : K[X][X]) (d : K) (r s A B m D γ : ℕ) (x : K),
      1 < r → 1 < s → Nat.Coprime r s →
      m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q = C (C d) →
      m*(W A B D r p).natTrailingDegree < r*D →
      r*D < m*(W A B D r p).natDegree → D < m*γ →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) ∧
        W A B D z f ≠ 0 ∧ (taylor x (W A B D z f)).natTrailingDegree = z*γ) →
      D ≠ 2*m ∧ (¬ Nat.Coprime D γ ∨ D+γ < m*γ)

/-- Propagate the denominator of m/D from a crossing to the top
coefficient. Only the support of p on the given edge is required. -/
def H3 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    ∀ (p q : K[X][X]) (d : K) (r s t A B m D u v i j : ℕ),
      1 < r → 1 < s → Nat.Coprime r s → 0 < t →
      p.natDegree = r*t → q.natDegree = s*t →
      p.natDegree ≤ p.leadingCoeff.natTrailingDegree →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q = C (C d) →
      m+B = A → 0 < m → 0 < B → u < v → j < i →
      A*u = D+B*v → A*i = D+B*j →
      (p.coeff (r*u)).coeff (r*v) ≠ 0 → (p.coeff (r*i)).coeff (r*j) ≠ 0 →
      (∀ a b : ℕ, (p.coeff a).coeff b ≠ 0 → A*a ≤ r*D+B*b) →
      ∃ T : ℕ, p.leadingCoeff.natTrailingDegree = r*T ∧
        q.leadingCoeff.natTrailingDegree = s*T ∧ t < T ∧ D ∣ m*t ∧ D ∣ m*T

/-- The residual rectangular case with simultaneous local root,
denominator and size restrictions. -/
def H4 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ)*i + (-(B : ℚ))*j = ↑(z*D : ℕ) then monomial i c else 0
    ∀ (p q : K[X][X]) (d : K) (r s t T A B m D u v i j k l γ : ℕ) (x : K),
      1 < r → 1 < s → Nat.Coprime r s →
      p.natDegree = r*t → q.natDegree = s*t →
      p.leadingCoeff.natTrailingDegree = r*T → q.leadingCoeff.natTrailingDegree = s*T →
      (∀ h, (p.coeff h).natDegree ≤ p.leadingCoeff.natDegree) →
      (∀ h, (q.coeff h).natDegree ≤ q.leadingCoeff.natDegree) →
      m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
      u < v → j < i → A*u = D+B*v → A*i = D+B*j →
      u ≤ t → v ≤ T → t < T → 3 ≤ Nat.gcd t T → D ∣ m*t → D ∣ m*T →
      2 ≤ k → D*k = m*u → D*l = m*v → D ≠ 2*m →
      D < m*γ → D+A*(B*γ) ≤ A*u → (¬ Nat.Coprime D γ ∨ D+γ < m*γ) →
      4 ≤ u → 16 ≤ u+v → x ≠ 0 →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
        ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (W A B D z f).natDegree = z*u ∧ (W A B D z f).natTrailingDegree = z*i ∧
        (taylor x (W A B D z f)).natTrailingDegree = z*γ) →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q ≠ C (C d)


/- Arithmetic of the crossing under the two chart constraints. -/
lemma corner_arithmetic {A B m D u k γ : ℕ} (hA : m+B = A) (hm : 0 < m) (hB : 0 < B)
    (hD : A ≤ D) (hk : 2 ≤ k) (he : D*k = m*u)
    (hg : D < m*γ) (hw : D + A*(B*γ) ≤ A*u)
    (ht : ¬ Nat.Coprime D γ ∨ D+γ < m*γ) :
    4 ≤ u ∧ 16*B+D ≤ (A+B)*u := by
  have hgp : 2 ≤ γ := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show γ ≤ 1 by omega)
    omega
  have hku : k < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hdu : D < m*u := by
    rw [← he]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  have hgu : B*γ < u :=
    Nat.lt_of_mul_lt_mul_left (show A*(B*γ) < A*u by omega)
  have hgu' := (Nat.le_mul_of_pos_left γ hB).trans_lt hgu
  have hu : 4 ≤ u := by
    by_contra! h
    obtain ⟨rfl,rfl,rfl⟩ : u = 3 ∧ k = 2 ∧ γ = 2 := by omega
    have hB' : B = 1 := by omega
    subst B
    rw [one_mul] at hw
    have hD' : D = 3 := by omega
    subst D
    exact ht.elim (fun hc => hc (by decide)) (by omega)
  refine ⟨hu,?_⟩
  by_contra! h
  have hu' : u ≤ 7 := by
    have h' : B*(2*u) < B*16 := by
      rw [← hA] at h
      nlinarith
    have := Nat.lt_of_mul_lt_mul_left h'
    omega
  have hs : u + A*γ < 16 := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    nlinarith
  have ha₂ : 2 ≤ A := by omega
  have ha₅ : A ≤ 5 := by
    have := Nat.mul_le_mul_left A hgp
    omega
  have hg₅ : γ ≤ 5 := by
    have := Nat.mul_le_mul_right γ ha₂
    omega
  have hb₃ : B ≤ 3 := by
    have := Nat.mul_le_mul_left B hgp
    omega
  have hm₄ : m ≤ 4 := by omega
  have hk₆ : k ≤ 6 := by omega
  interval_cases A <;> interval_cases γ <;> try omega
  all_goals interval_cases B <;> try omega
  all_goals interval_cases m <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases D <;> first | omega | exact ht.elim (fun hc => hc (by decide)) (by omega)


lemma denominator_gcd {m D t T : ℕ}
    (h : m < D) (hm : 0 < m) (ht : 0 < t)
    (h₁ : D ∣ m*t) (h₂ : D ∣ m*T) (hne : D ≠ 2*m) : 3 ≤ Nat.gcd t T := by
  have hg := Nat.gcd_pos_of_pos_left T ht
  have hd := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left] at hd
  obtain ⟨k,hk⟩ := hd
  have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.mul_pos hm hg : 0 < D*k)
  by_contra! hg'
  have hlt := Nat.mul_lt_mul_of_pos_right h hk₀
  rw [← hk] at hlt
  have : k < Nat.gcd t T := Nat.lt_of_mul_lt_mul_left hlt
  have he : Nat.gcd t T = 2 := by omega
  have he' : k = 1 := by omega
  rw [he,he',mul_one] at hk
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1.H3 := by
  intro root localTest propagate residual K _ _ _ δ p q d r s t u₀ v₀ i₀ j₀ k₀ l₀
    hr hs hcop ht hp hq hlead hrect hrect' hu₀ hj₀ hk₀ hki₀ _ _ _ _ _ _ _ hedge hc hj
  have hi₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < k₀)) hki₀
  obtain ⟨A,B,m,D,u,v,i,j,k,l,γ,x,hA,hm,hB,hab,hD,hu,hj',he,he',hu',hv,hk,hku,hlv,
    hγ,hspan,hx,hsite,hw⟩ := root p q d r s t hr hs hcop ht hp hq hlead hc hj
      ⟨u₀,v₀,i₀,j₀,hu₀,hj₀,hi₀,hedge⟩
  have hr' : 0 < r := by omega
  have hhi : D < m*u := by
    rw [← hku]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  have hlo : m*i < D := by
    rw [← hA,add_mul] at he'
    have := Nat.mul_lt_mul_of_pos_left hj' hB
    omega
  obtain ⟨hpu,hpi,hpt⟩ := hsite p r (.inl ⟨rfl,rfl⟩)
  obtain ⟨T,hT,hT',htT,hd,hd'⟩ :=
    propagate p q d r s t A B m D u v i j hr hs hcop ht hp hq hlead hc hj
      hA hm hB hu hj' he he' hpu hpi hpt
  obtain ⟨hlo',hhi',_⟩ := hw p r (.inl ⟨rfl,rfl⟩)
  obtain ⟨hne,hgap⟩ := localTest p q d r s A B m D γ x hr hs hcop hA hm hB hab hD hc hj
    (by rw [hhi',Nat.mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hlo hr')
    (by rw [hlo',Nat.mul_left_comm m]; exact Nat.mul_lt_mul_of_pos_left hhi hr')
    hγ (by
      intro f z hf
      obtain ⟨hz,_,hx⟩ := hw f z hf
      refine ⟨(hsite f z hf).2.2,?_,hx⟩
      have hz' : 0 < z := by rcases hf with h|h <;> omega
      have hu'' : 0 < u := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hhi)
      exact ne_zero_of_natDegree_gt (hz.symm ▸ Nat.mul_pos hz' hu''))
  obtain ⟨h₄,h₁₆⟩ := corner_arithmetic hA hm hB hD hk hku hγ hspan hgap
  have hsize : 16 ≤ u+v := by
    apply Nat.le_of_mul_le_mul_left _ hB
    linarith only [h₁₆,he]
  rw [hT] at hv
  exact residual p q d r s t T A B m D u v i j k l γ x hr hs hcop hp hq hT hT'
    hrect hrect' hA hm hB hab hD hu hj' he he' hu' (Nat.le_of_mul_le_mul_left hv hr') htT
    (denominator_gcd (by omega) hm ht hd hd' hne) hd hd' hk hku hlv hne hγ hspan hgap
    h₄ hsize hx hsite hw hc hj

end

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1

