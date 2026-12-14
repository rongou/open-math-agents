import OMAReductions.R_oeis_a398229_R1

/-!
Step oeis-a398229.R1.H1: every monic irreducible g over GF(2) of degree at least 4 is a
continuant of polynomials of degree 1 or 2. In fact all entries can be taken of degree 1.
This case is attributed to Mesirov and Sweet (J. Number Theory 27 (1987) 144-148) and to
Lauder (thesis, 1999, Prop. 3.17), as surveyed in arXiv:1704.02640. The proof below is
self-contained.

1. Invariant (step1). Call (g, f) good if f^2 + (X+1) f g + g^2 + 1 = X t^2 for some t.
   If (g, f) is good and f = 0 or deg f < deg g, then g = K(l) for a list l of polynomials
   of degree 1 with aux l = (g, f). Division g = a f + r forces deg a = 1 by a parity
   argument on degrees, and (f, r) is good again (witness t + f for a = X, t for a = X+1).
2. Existence (exists_f). In the field K = GF(2)[X]/(g) with root a and d = g'(a), the trace
   identity Tr(h(a)/d) = coeff h (n-1) for deg h < n (dual basis of the power basis) gives
   Tr(1/(a d)) = Tr(1/((a+1) d)) = 1, hence Tr(1/(a (a+1) d)) = 0. Artin-Schreier
   (range of v -> v^2+v is the kernel of the trace) gives v with v^2+v = 1/(a (a+1) d).
   Then phi = a (a+1) d v^2 solves phi^2 + a (a+1) d phi + 1 = 0 and Tr(phi/d) = 1.
3. Lift (lift). With f, t the reduced representatives of phi and a square root of
   (a+1) d phi, the polynomial F = f^2 + (X+1) f g + g^2 + 1 + X t^2 and its derivative
   vanish at the root, so g^2 divides F (g is separable); deg F < 2 deg g because the top
   coefficient of f is Tr(phi/d) = 1, hence F = 0 and (g, f) is good.
-/

open Polynomial OMA.S_oeis_a398229

namespace OMA.L8a398229

lemma two0 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

def EE (g f : (ZMod 2)[X]) : Prop :=
  ∃ t : (ZMod 2)[X], f ^ 2 + (X + 1) * f * g + g ^ 2 + 1 = X * t ^ 2

lemma natDegree_X_mul_sq {t : (ZMod 2)[X]} (ht : t ≠ 0) :
    (X * t ^ 2).natDegree = 2 * t.natDegree + 1 := by
  rw [natDegree_X_mul (pow_ne_zero 2 ht), natDegree_pow]

lemma case_zero {g : (ZMod 2)[X]} (h : EE g 0) : g = 1 := by
  obtain ⟨t, ht⟩ := h
  have hsq : (g + 1) ^ 2 = X * t ^ 2 := by
    rw [← ht]; linear_combination g * two0
  by_cases ht0 : t = 0
  · rw [ht0] at hsq
    have : g + 1 = 0 := by simpa using hsq
    linear_combination this - two0
  · exfalso
    have hne : g + 1 ≠ 0 := by
      intro h0
      rw [h0] at hsq
      have : X * t ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 ht0)
      exact this (by rw [← hsq]; ring)
    have h1 := congrArg natDegree hsq
    rw [natDegree_pow, natDegree_X_mul_sq ht0] at h1
    omega

lemma key_identity (a f r : (ZMod 2)[X]) :
    f ^ 2 + (X + 1) * f * (a * f + r) + (a * f + r) ^ 2 + 1 =
      (r ^ 2 + (X + 1) * r * f + f ^ 2 + 1) + f ^ 2 * (a * (a + X + 1)) := by
  linear_combination (a * f * r) * two0

lemma natDegree_Xp1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
  rw [show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp]; exact natDegree_X_add_C 1

lemma lhs_le (f r : (ZMod 2)[X]) (hr : r = 0 ∨ r.natDegree < f.natDegree) :
    (r ^ 2 + (X + 1) * r * f + f ^ 2 + 1).natDegree ≤ 2 * f.natDegree := by
  have h1 : (r ^ 2).natDegree ≤ 2 * f.natDegree := by
    rw [natDegree_pow]; rcases hr with rfl | hr
    · simp
    · omega
  have h2 : ((X + 1) * r * f).natDegree ≤ 2 * f.natDegree := by
    rcases hr with rfl | hr
    · simp
    · calc ((X + 1) * r * f).natDegree ≤ ((X + 1) * r).natDegree + f.natDegree :=
            natDegree_mul_le
        _ ≤ ((X + 1 : (ZMod 2)[X]).natDegree + r.natDegree) + f.natDegree := by
            gcongr; exact natDegree_mul_le
        _ ≤ 2 * f.natDegree := by rw [natDegree_Xp1]; omega
  have h3 : (f ^ 2).natDegree ≤ 2 * f.natDegree := by rw [natDegree_pow]
  have h4 : (1 : (ZMod 2)[X]).natDegree ≤ 2 * f.natDegree := by simp
  refine (natDegree_add_le _ _).trans (max_le ?_ h4)
  refine (natDegree_add_le _ _).trans (max_le ?_ h3)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

lemma descent (g f : (ZMod 2)[X]) (hf : f ≠ 0) (hlt : f.natDegree < g.natDegree)
    (hE : EE g f) :
    (g / f).natDegree = 1 ∧ EE f (g % f) ∧ (g % f = 0 ∨ (g % f).natDegree < f.natDegree) := by
  set a := g / f with ha_def
  set r := g % f with hr_def
  have hg : a * f + r = g := by rw [mul_comm]; exact EuclideanDomain.div_add_mod g f
  have hr : r = 0 ∨ r.natDegree < f.natDegree := by
    by_cases h0 : f.natDegree = 0
    · left
      have hu : IsUnit f := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hf, h0]; rfl
      exact EuclideanDomain.mod_eq_zero.mpr hu.dvd
    · right; exact natDegree_mod_lt g h0
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hg
    rcases hr with h | h
    · rw [h] at hg; rw [← hg] at hlt; simp at hlt
    · rw [hg] at h; omega
  have hdeg : g.natDegree = a.natDegree + f.natDegree := by
    rw [← hg]
    have haf : (a * f).natDegree = a.natDegree + f.natDegree := natDegree_mul ha0 hf
    rcases hr with h | h
    · rw [h, add_zero, haf]
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega), haf]
  obtain ⟨t, ht⟩ := hE
  rw [← hg, key_identity] at ht
  have ha1 : a.natDegree = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a.natDegree := by omega
    have hb : (a + X + 1).natDegree = a.natDegree := by
      rw [add_assoc]
      exact natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_Xp1]; omega)
    have hb0 : a + X + 1 ≠ 0 := by
      intro h; rw [h] at hb; simp at hb; omega
    have hQ : (f ^ 2 * (a * (a + X + 1))).natDegree = 2 * f.natDegree + 2 * a.natDegree := by
      rw [natDegree_mul (pow_ne_zero 2 hf) (mul_ne_zero ha0 hb0), natDegree_mul ha0 hb0, hb,
        natDegree_pow]; ring
    have hsum : ((r ^ 2 + (X + 1) * r * f + f ^ 2 + 1) + f ^ 2 * (a * (a + X + 1))).natDegree =
        2 * f.natDegree + 2 * a.natDegree := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hQ]; have := lhs_le f r hr; omega), hQ]
    rw [ht] at hsum
    by_cases ht0 : t = 0
    · rw [ht0] at hsum; simp at hsum; omega
    · rw [natDegree_X_mul_sq ht0] at hsum; omega
  refine ⟨ha1, ?_, hr⟩
  have hform : a = C (a.coeff 1) * X + C (a.coeff 0) :=
    eq_X_add_C_of_degree_le_one (by rw [degree_eq_natDegree ha0, ha1]; rfl)
  have hlead : a.coeff 1 = 1 := by
    have : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
    rw [leadingCoeff, ha1] at this
    rcases zmod2_cases (a.coeff 1) with h | h
    · exact absurd h this
    · exact h
  rw [hlead, C_1, one_mul] at hform
  rcases zmod2_cases (a.coeff 0) with h | h
  · rw [h, C_0, add_zero] at hform
    rw [hform] at ht
    refine ⟨t + f, ?_⟩
    linear_combination ht - (X ^ 2 * f ^ 2 + X * f ^ 2 + X * t * f) * two0
  · rw [h, C_1] at hform
    rw [hform] at ht
    refine ⟨t, ?_⟩
    linear_combination ht - (f ^ 2 * (X + 1) * (X + 1)) * two0

lemma step1 : ∀ n : ℕ, ∀ g f : (ZMod 2)[X], g.natDegree ≤ n →
    (f = 0 ∨ f.natDegree < g.natDegree) → EE g f →
    ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1) ∧ aux l = (g, f) := by
  intro n
  induction n with
  | zero =>
    intro g f hg hf hE
    rcases hf with rfl | hf
    · exact ⟨[], by simp, by rw [case_zero hE]; rfl⟩
    · omega
  | succ n ih =>
    intro g f hg hf hE
    by_cases hf0 : f = 0
    · subst hf0; exact ⟨[], by simp, by rw [case_zero hE]; rfl⟩
    have hlt : f.natDegree < g.natDegree := by
      rcases hf with h | h
      · exact absurd h hf0
      · exact h
    obtain ⟨ha, hE', hr⟩ := descent g f hf0 hlt hE
    obtain ⟨l, hl, hl'⟩ := ih f (g % f) (by omega) hr hE'
    refine ⟨(g / f) :: l, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha
      · exact hl q hq
    · simp only [aux, hl']
      rw [mul_comm]
      rw [EuclideanDomain.div_add_mod g f]




lemma natDegree_add_X_mul_lt (g f : (ZMod 2)[X]) (hm : g.Monic) (hn : 1 ≤ g.natDegree)
    (hf : f.natDegree < g.natDegree) (hf1 : f.coeff (g.natDegree - 1) = 1) :
    (g + X * f).natDegree < g.natDegree := by
  have hf0 : f ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
  have hfd : f.natDegree = g.natDegree - 1 := by
    apply le_antisymm (by omega)
    exact le_natDegree_of_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hXf : (X * f).natDegree = g.natDegree := by rw [natDegree_X_mul hf0]; omega
  have hXf0 : X * f ≠ 0 := mul_ne_zero X_ne_zero hf0
  have hlc : g.leadingCoeff = (X * f).leadingCoeff := by
    rw [hm.leadingCoeff, leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff, hfd, hf1]
  have hdeg : g.degree = (X * f).degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hXf0, hXf]
  have hlt := degree_sub_lt_left hdeg hm.ne_zero hlc
  have heq : g + X * f = g - X * f := by linear_combination (X * f) * two0
  rw [heq]
  by_cases h0 : g - X * f = 0
  · rw [h0]; simp; omega
  · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hm.ne_zero]; exact hlt

lemma lift (g f t : (ZMod 2)[X]) (hsep : g.Separable) (hm : g.Monic)
    (hn : 1 ≤ g.natDegree)
    (hf : f.natDegree < g.natDegree) (hf1 : f.coeff (g.natDegree - 1) = 1)
    (ht : t.natDegree < g.natDegree)
    (h1 : g ∣ f ^ 2 + (X + 1) * f * g + g ^ 2 + 1 + X * t ^ 2)
    (h2 : g ∣ derivative (f ^ 2 + (X + 1) * f * g + g ^ 2 + 1 + X * t ^ 2)) : EE g f := by
  set F := f ^ 2 + (X + 1) * f * g + g ^ 2 + 1 + X * t ^ 2 with hF
  obtain ⟨H, hH⟩ := h1
  have hgH : g ∣ H := by
    have h3 : derivative F = derivative g * H + g * derivative H := by
      rw [hH, derivative_mul]
    rw [h3] at h2
    have h4 : g ∣ derivative g * H := by
      have : derivative g * H = (derivative g * H + g * derivative H) - g * derivative H := by ring
      rw [this]; exact dvd_sub h2 (dvd_mul_right _ _)
    exact hsep.dvd_of_dvd_mul_left h4
  obtain ⟨H2, hH2⟩ := hgH
  have hdvd : g ^ 2 ∣ F := ⟨H2, by rw [hH, hH2]; ring⟩
  have hdegF : F.natDegree < (g ^ 2).natDegree := by
    rw [natDegree_pow]
    have hsplit : F = g * (g + X * f) + (f ^ 2 + f * g + 1 + X * t ^ 2) := by rw [hF]; ring
    have hA := natDegree_add_X_mul_lt g f hm hn hf hf1
    have e1 : (g * (g + X * f)).natDegree < 2 * g.natDegree := by
      calc (g * (g + X * f)).natDegree ≤ g.natDegree + (g + X * f).natDegree := natDegree_mul_le
        _ < 2 * g.natDegree := by omega
    have e2 : (f ^ 2).natDegree < 2 * g.natDegree := by rw [natDegree_pow]; omega
    have e3 : (f * g).natDegree < 2 * g.natDegree :=
      lt_of_le_of_lt natDegree_mul_le (by omega)
    have e4 : (1 : (ZMod 2)[X]).natDegree < 2 * g.natDegree := by simp; omega
    have e5 : (X * t ^ 2).natDegree < 2 * g.natDegree := by
      calc (X * t ^ 2).natDegree ≤ (X : (ZMod 2)[X]).natDegree + (t ^ 2).natDegree :=
            natDegree_mul_le
        _ < 2 * g.natDegree := by rw [natDegree_X, natDegree_pow]; omega
    rw [hsplit]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt e1 ?_)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ e5)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ e4)
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt e2 e3)
  have hF0 : F = 0 := eq_zero_of_dvd_of_natDegree_lt hdvd hdegF
  refine ⟨t, ?_⟩
  rw [hF] at hF0
  linear_combination hF0 - (X * t ^ 2) * two0


section Field

variable (g : (ZMod 2)[X]) [Fact (Irreducible g)]


lemma euler (hm : g.Monic) (h : (ZMod 2)[X]) (hh : h.natDegree < g.natDegree) :
    Algebra.trace (ZMod 2) (AdjoinRoot g)
      ((AdjoinRoot.mk g (derivative g))⁻¹ * AdjoinRoot.mk g h) = h.coeff (g.natDegree - 1) := by
  have hg0 : g ≠ 0 := hm.ne_zero
  have := (AdjoinRoot.powerBasis hg0).finite
  have hn : 0 < g.natDegree := Irreducible.natDegree_pos (Fact.out)
  have hmin : minpoly (ZMod 2) (AdjoinRoot.root g) = g := by
    rw [AdjoinRoot.minpoly_root hg0, hm.leadingCoeff, inv_one, C_1, mul_one]
  have hgen : (AdjoinRoot.powerBasis hg0).gen = AdjoinRoot.root g := AdjoinRoot.powerBasis_gen hg0
  have hdim : (AdjoinRoot.powerBasis hg0).dim = g.natDegree := AdjoinRoot.powerBasis_dim hg0
  have hint : IsIntegral (ZMod 2) (AdjoinRoot.root g) := by
    rw [← hgen]; exact (AdjoinRoot.powerBasis hg0).isIntegral_gen
  have hmd : (minpolyDiv (ZMod 2) (AdjoinRoot.root g)).coeff (g.natDegree - 1) = 1 := by
    have h1 := minpolyDiv_monic hint
    have h2 : (minpolyDiv (ZMod 2) (AdjoinRoot.root g)).natDegree = g.natDegree - 1 := by
      rw [natDegree_minpolyDiv, hmin]
    rw [← h2]; exact h1
  let i0 : Fin (AdjoinRoot.powerBasis hg0).dim := ⟨g.natDegree - 1, by omega⟩
  have hdual : (AdjoinRoot.powerBasis hg0).basis.traceDual i0 =
      (AdjoinRoot.mk g (derivative g))⁻¹ := by
    rw [Module.Basis.traceDual_powerBasis_eq, hgen, hmin]
    simp only [i0, hmd, one_div, AdjoinRoot.aeval_eq]
  have key : ∀ j < g.natDegree, Algebra.trace (ZMod 2) (AdjoinRoot g)
      ((AdjoinRoot.mk g (derivative g))⁻¹ * (AdjoinRoot.root g) ^ j) =
      if j = g.natDegree - 1 then 1 else 0 := by
    intro j hj
    have := Module.Basis.trace_traceDual_mul (AdjoinRoot.powerBasis hg0).basis i0 ⟨j, by omega⟩
    rw [hdual, PowerBasis.coe_basis] at this
    simp only [hgen] at this
    rw [this]
    simp [Fin.ext_iff, i0]
  rw [show AdjoinRoot.mk g h = aeval (AdjoinRoot.root g) h from (AdjoinRoot.aeval_eq h).symm,
    aeval_eq_sum_range' hh, Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range g.natDegree,
      Algebra.trace (ZMod 2) (AdjoinRoot g)
        ((AdjoinRoot.mk g (derivative g))⁻¹ * (h.coeff i • (AdjoinRoot.root g) ^ i)) =
      if i = g.natDegree - 1 then h.coeff i else 0 := by
    intro i hi
    rw [mul_smul_comm, map_smul, key i (Finset.mem_range.mp hi), smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range]; omega



lemma charP2 : CharP (AdjoinRoot g) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot g)).injective 2

lemma trace_sq (hg0 : g ≠ 0) (x : AdjoinRoot g) :
    Algebra.trace (ZMod 2) (AdjoinRoot g) (x ^ 2) = Algebra.trace (ZMod 2) (AdjoinRoot g) x := by
  have := (AdjoinRoot.powerBasis hg0).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 2)
  have := charP2 g
  apply (algebraMap (ZMod 2) (AdjoinRoot g)).injective
  have e2 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (AdjoinRoot g) x
  have hsq : (algebraMap (ZMod 2) (AdjoinRoot g) (Algebra.trace (ZMod 2) (AdjoinRoot g) x)) ^ 2 =
      algebraMap (ZMod 2) (AdjoinRoot g) (Algebra.trace (ZMod 2) (AdjoinRoot g) x) := by
    rw [← map_pow, ZMod.pow_card]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, ← hsq, e2, sum_pow_char, Nat.card_zmod]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma artin_schreier (hg0 : g ≠ 0) (c : AdjoinRoot g)
    (hc : Algebra.trace (ZMod 2) (AdjoinRoot g) c = 0) : ∃ v : AdjoinRoot g, v ^ 2 + v = c := by
  have := (AdjoinRoot.powerBasis hg0).finite
  have := charP2 g
  have two : (2 : AdjoinRoot g) = 0 := CharTwo.two_eq_zero
  let φ : AdjoinRoot g →+ AdjoinRoot g :=
    { toFun := fun v => v ^ 2 + v
      map_zero' := by simp
      map_add' := fun a b => by
        show (a + b) ^ 2 + (a + b) = (a ^ 2 + a) + (b ^ 2 + b)
        linear_combination (a * b) * two }
  let L := AddMonoidHom.toZModLinearMap 2 φ
  have hLv : ∀ v, L v = v ^ 2 + v := fun v => rfl
  have hrange : LinearMap.range L ≤ LinearMap.ker (Algebra.trace (ZMod 2) (AdjoinRoot g)) := by
    rintro y ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hLv, map_add, trace_sq g hg0]
    generalize Algebra.trace (ZMod 2) (AdjoinRoot g) v = z
    revert z; decide
  have hker : LinearMap.ker L ≤ Submodule.span (ZMod 2) {(1 : AdjoinRoot g)} := by
    intro v hv
    rw [LinearMap.mem_ker, hLv] at hv
    have h0 : v * (v + 1) = 0 := by linear_combination hv
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h]; exact Submodule.zero_mem _
    · have : v = 1 := by linear_combination h - two
      rw [this]; exact Submodule.subset_span rfl
  have hkerdim : Module.finrank (ZMod 2) (LinearMap.ker L) ≤ 1 := by
    have := Submodule.finrank_mono hker
    rwa [finrank_span_singleton one_ne_zero] at this
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have htrne : LinearMap.ker (Algebra.trace (ZMod 2) (AdjoinRoot g)) ≠ ⊤ := by
    intro htop
    have hnd := (traceForm_nondegenerate (ZMod 2) (AdjoinRoot g)).1 1
    apply one_ne_zero (α := AdjoinRoot g)
    apply hnd
    intro y
    rw [Algebra.traceForm_apply, one_mul]
    have : y ∈ LinearMap.ker (Algebra.trace (ZMod 2) (AdjoinRoot g)) := by
      rw [htop]; exact Submodule.mem_top
    exact this
  have hlt := Submodule.finrank_lt htrne
  have heq : LinearMap.range L = LinearMap.ker (Algebra.trace (ZMod 2) (AdjoinRoot g)) :=
    Submodule.eq_of_le_of_finrank_le hrange (by omega)
  have hcmem : c ∈ LinearMap.range L := by rw [heq]; exact hc
  obtain ⟨v, hv⟩ := hcmem
  exact ⟨v, hv⟩


end Field


section Exist

variable (g : (ZMod 2)[X]) [Fact (Irreducible g)]

lemma mk_modByMonic (p : (ZMod 2)[X]) :
    AdjoinRoot.mk g (p %ₘ g) = AdjoinRoot.mk g p := by
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]

lemma no_root (hn : 2 ≤ g.natDegree) (a : ZMod 2) : g.eval a = 1 := by
  have hirr : Irreducible g := Fact.out
  have hnr : ¬ g.IsRoot a := by
    intro hr
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hr
    rw [degree_eq_natDegree hirr.ne_zero] at h1
    have h2 : g.natDegree = 1 := by exact_mod_cast h1
    omega
  rcases zmod2_cases (g.eval a) with h | h
  · exact absurd h hnr
  · exact h

lemma quot_props (hm : g.Monic) (hn : 2 ≤ g.natDegree) (a : ZMod 2) :
    (X - C a) * ((g + 1) /ₘ (X - C a)) = g + 1 ∧
    ((g + 1) /ₘ (X - C a)).natDegree < g.natDegree ∧
    ((g + 1) /ₘ (X - C a)).coeff (g.natDegree - 1) = 1 := by
  have hroot : (g + 1).IsRoot a := by
    rw [IsRoot, eval_add, eval_one, no_root g hn a]; decide
  have h1 : (X - C a) * ((g + 1) /ₘ (X - C a)) = g + 1 := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hdeg1 : (g + 1).natDegree = g.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt]; simp; omega
  have hqne : (g + 1) /ₘ (X - C a) ≠ 0 := by
    intro h; rw [h, mul_zero] at h1
    have h2 : (g + 1).natDegree = 0 := by rw [← h1]; simp
    omega
  have hdq : ((g + 1) /ₘ (X - C a)).natDegree = g.natDegree - 1 := by
    have h2 := congrArg natDegree h1
    rw [natDegree_mul (X_sub_C_ne_zero a) hqne, natDegree_X_sub_C, hdeg1] at h2
    omega
  refine ⟨h1, by omega, ?_⟩
  have hlc := congrArg leadingCoeff h1
  rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at hlc
  have hg1 : (g + 1).leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg1, coeff_add, hm.coeff_natDegree, coeff_one, if_neg (by omega), add_zero]
  rw [hg1] at hlc
  rw [← hdq]; exact hlc

lemma exists_f (hm : g.Monic) (hn : 2 ≤ g.natDegree) :
    ∃ f : (ZMod 2)[X], f.natDegree < g.natDegree ∧ EE g f := by
  have hirr : Irreducible g := Fact.out
  have hg0 : g ≠ 0 := hm.ne_zero
  have := (AdjoinRoot.powerBasis hg0).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 2)
  have : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have := charP2 g
  have two : (2 : AdjoinRoot g) = 0 := CharTwo.two_eq_zero
  have hsep : g.Separable := PerfectField.separable_of_irreducible hirr
  obtain ⟨α, hα⟩ : ∃ α, α = AdjoinRoot.root g := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = AdjoinRoot.mk g (derivative g) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    intro h
    rw [hd, AdjoinRoot.mk_eq_zero] at h
    exact hirr.not_isUnit (IsCoprime.isUnit_of_dvd' hsep (dvd_refl g) h)
  have hdd : d⁻¹ * d = 1 := inv_mul_cancel₀ hd0
  obtain ⟨q0, hq0m, hq0d, hq0c⟩ : ∃ q : (ZMod 2)[X], (X - C 0) * q = g + 1 ∧
      q.natDegree < g.natDegree ∧ q.coeff (g.natDegree - 1) = 1 := ⟨_, quot_props g hm hn 0⟩
  obtain ⟨q1, hq1m, hq1d, hq1c⟩ : ∃ q : (ZMod 2)[X], (X - C 1) * q = g + 1 ∧
      q.natDegree < g.natDegree ∧ q.coeff (g.natDegree - 1) = 1 := ⟨_, quot_props g hm hn 1⟩
  have e0 : AdjoinRoot.mk g (q0) * α = 1 := by
    have h := congrArg (AdjoinRoot.mk g) hq0m
    simp only [map_mul, map_add, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_self, map_zero,
      sub_zero, zero_add] at h
    rw [hα]; linear_combination h
  have e1 : AdjoinRoot.mk g (q1) * (α + 1) = 1 := by
    have h := congrArg (AdjoinRoot.mk g) hq1m
    simp only [map_mul, map_sub, map_add, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_self,
      zero_add] at h
    rw [hα]
    linear_combination h + (AdjoinRoot.mk g (q1)) * two
  have t0 : Algebra.trace (ZMod 2) (AdjoinRoot g) (d⁻¹ * AdjoinRoot.mk g (q0))
      = 1 := by rw [hd, euler g hm _ hq0d, hq0c]
  have t1 : Algebra.trace (ZMod 2) (AdjoinRoot g) (d⁻¹ * AdjoinRoot.mk g (q1))
      = 1 := by rw [hd, euler g hm _ hq1d, hq1c]
  obtain ⟨u0, hu0⟩ : ∃ u, u = AdjoinRoot.mk g (q0) := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, u = AdjoinRoot.mk g (q1) := ⟨_, rfl⟩
  rw [← hu0] at e0 t0
  rw [← hu1] at e1 t1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = d⁻¹ * (u0 + u1) := ⟨_, rfl⟩
  have hDε : ε * (α * (α + 1) * d) = 1 := by
    rw [hε]
    linear_combination (u0 * α * (α + 1) + u1 * (α + 1) * α) * hdd + (α + 1) * e0 + α * e1
      + α * two
  have htrε : Algebra.trace (ZMod 2) (AdjoinRoot g) ε = 0 := by
    rw [hε, mul_add, map_add, t0, t1]; decide
  obtain ⟨v, hv⟩ := artin_schreier g hg0 ε htrε
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = α * (α + 1) * d * v ^ 2 := ⟨_, rfl⟩
  have hφ : φ ^ 2 + α * (α + 1) * d * φ + 1 = 0 := by
    rw [hφdef]
    linear_combination ((α * (α + 1) * d) ^ 2 * (v ^ 2 + v + ε)) * hv
      + (ε * (α * (α + 1) * d) + 1) * hDε + (1 - (α * (α + 1) * d) ^ 2 * v ^ 3) * two
  have htrφ : Algebra.trace (ZMod 2) (AdjoinRoot g) (d⁻¹ * φ) = 1 := by
    have h1 : d⁻¹ * φ = (α * v) ^ 2 + α * v ^ 2 := by
      rw [hφdef]; linear_combination (α * (α + 1) * v ^ 2) * hdd
    have h2 : α * v + α * v ^ 2 = d⁻¹ * u1 := by
      have h3 : α * v + α * v ^ 2 = α * ε := by linear_combination α * hv
      rw [h3, hε]
      linear_combination d⁻¹ * e0 + d⁻¹ * e1 + d⁻¹ * (1 - u1) * two
    rw [h1, map_add, trace_sq g hg0, ← map_add, h2, t1]
  obtain ⟨τ, hτ⟩ := surjective_frobenius (AdjoinRoot g) 2 ((α + 1) * d * φ)
  rw [frobenius_def] at hτ
  obtain ⟨f0, hf0⟩ := AdjoinRoot.mk_surjective φ
  obtain ⟨s0, hs0⟩ := AdjoinRoot.mk_surjective τ
  have hmf : AdjoinRoot.mk g (f0 %ₘ g) = φ := by rw [mk_modByMonic g, hf0]
  have hmt : AdjoinRoot.mk g (s0 %ₘ g) = τ := by rw [mk_modByMonic g, hs0]
  have hg1 : g ≠ 1 := by intro h; rw [h] at hn; simp at hn
  have hfd : (f0 %ₘ g).natDegree < g.natDegree := natDegree_modByMonic_lt f0 hm hg1
  have htd : (s0 %ₘ g).natDegree < g.natDegree := natDegree_modByMonic_lt s0 hm hg1
  have hf1 : (f0 %ₘ g).coeff (g.natDegree - 1) = 1 := by
    rw [← euler g hm _ hfd, hmf, ← hd, htrφ]
  refine ⟨f0 %ₘ g, hfd, lift g (f0 %ₘ g) (s0 %ₘ g) hsep hm (by omega) hfd hf1 htd ?_ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]
    simp only [map_add, map_mul, map_pow, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_self, hmf, hmt]
    rw [← hα]
    linear_combination hφ + α * hτ
  · have hder : derivative ((f0 %ₘ g) ^ 2 + (X + 1) * (f0 %ₘ g) * g + g ^ 2 + 1
        + X * (s0 %ₘ g) ^ 2) =
        (f0 %ₘ g) * g + (X + 1) * derivative (f0 %ₘ g) * g + (X + 1) * (f0 %ₘ g) * derivative g
          + (s0 %ₘ g) ^ 2 + 2 * ((f0 %ₘ g) * derivative (f0 %ₘ g) + g * derivative g
          + X * (s0 %ₘ g) * derivative (s0 %ₘ g)) := by
      simp only [sq, derivative_add, derivative_mul, derivative_X, derivative_one]; ring
    rw [hder, ← AdjoinRoot.mk_eq_zero]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_self,
      hmf, hmt, two, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hα, ← hd]
    linear_combination hτ + ((α + 1) * d * φ) * two

end Exist

end OMA.L8a398229

theorem OMA.solution : OMA.R_oeis_a398229_R1.H1 := by
  intro g hm hn hirr
  have : Fact (Irreducible g) := ⟨hirr⟩
  obtain ⟨f, hf, hE⟩ := OMA.L8a398229.exists_f g hm (by omega)
  obtain ⟨l, hl, hl'⟩ := OMA.L8a398229.step1 g.natDegree g f le_rfl (Or.inr hf) hE
  refine ⟨l, fun q hq => Or.inl (hl q hq), ?_⟩
  simp only [cont, hl']
