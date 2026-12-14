/-
Credit: @bigdegenenergy

Proof of `OMA.R_arxiv_2501_12623_R1.H1`: rationality and sharp total-degree bound
(`deg P + deg Q ≤ d`) for the zeta function of an affine subvariety of `𝔸¹` over a finite field
defined by `r` univariate polynomial equations of degree at most `d`.

Case 1: all equations vanish identically. Then the subvariety is `𝔸¹` itself; separability of
`X ^ (q ^ (m + 1)) - X` in `AlgebraicClosure F` gives `q ^ (m + 1)` rational points over `𝔽_{q^{m+1}}`,
which is realized by `P = 1`, `Q = 1 - q X` of total degree `1 ≤ d`.

Case 2: at least one equation `f` is nonzero. Then the common root locus `S ⊂ AlgebraicClosure F`
is finite of cardinality `|S| ≤ deg f ≤ d`, and the `q`-power Frobenius restricts to a permutation
`σ` of `S`. Decomposing `S` into `σ`-orbits of lengths `c_ω ≥ 1` yields `P = 1` and
`Q = ∏ ω, (1 - X ^ (c_ω))`, with `Q(0) = 1`, `deg Q ≤ ∑ ω, c_ω = |S| ≤ d`, and the desired
logarithmic derivative identity in `PowerSeries ℚ`.
-/
import OMAReductions.R_arxiv_2501_12623_R1

namespace OMA.P_arxiv_2501_12623_R1_H1

private lemma card_frobenius_fixed (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Nat.card {x : AlgebraicClosure F // x ^ (Fintype.card F ^ (m + 1)) = x} =
      Fintype.card F ^ (m + 1) := by
  classical
  obtain ⟨p, hchar, ⟨k, hp, hcard⟩⟩ := FiniteField.card' F
  have : CharP F p := hchar
  let q : ℕ := Fintype.card F
  let N : ℕ := q ^ (m + 1)
  have hq1 : 1 < q := Fintype.one_lt_card
  have hN1 : 1 < N := one_lt_pow₀ hq1 (Nat.succ_ne_zero m)
  let P : Polynomial F := Polynomial.X ^ N - Polynomial.X
  have hPdeg : P.natDegree = N := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ N : Polynomial F).natDegree := by
      simp [hN1]
    simpa [P] using Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  have hp_dvd_q : p ∣ q := by
    change p ∣ Fintype.card F
    rw [hcard]
    exact dvd_pow_self p k.pos.ne'
  have hp_dvd_N : p ∣ N := dvd_pow hp_dvd_q (Nat.succ_ne_zero m)
  have hN_zero : (N : F) = 0 := (CharP.cast_eq_zero_iff F p N).mpr hp_dvd_N
  have hPderiv : Polynomial.derivative P = -1 := by
    dsimp [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hN_zero, map_zero, zero_mul, zero_sub]
  have hPsep : P.Separable := by
    rw [Polynomial.Separable, hPderiv]
    exact ⟨0, -1, by ring⟩
  have hsplit : (P.map (algebraMap F (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits _
  have hcard_roots : Fintype.card (P.rootSet (AlgebraicClosure F)) = P.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hPsep hsplit
  have hequiv :
      {x : AlgebraicClosure F // x ^ N = x} ≃ P.rootSet (AlgebraicClosure F) :=
    Equiv.subtypeEquivRight fun x => by
      rw [Polynomial.mem_rootSet_of_ne hPne]
      simp [P, sub_eq_zero]
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, hcard_roots, hPdeg]

private lemma one_sub_C_mul_X_series (q : ℚ) :
    -(Polynomial.derivative (1 - Polynomial.C q * Polynomial.X) : PowerSeries ℚ) =
      ((1 - Polynomial.C q * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.mk fun m : ℕ => q ^ (m + 1) := by
  have hderiv : Polynomial.derivative (1 - Polynomial.C q * Polynomial.X) = -Polynomial.C q := by
    simp
  rw [hderiv, Polynomial.coe_neg, neg_neg, Polynomial.coe_C, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C]
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
    simp
  | succ k =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [pow_succ']

private lemma one_sub_X_pow_series (c : ℕ) (hc : 0 < c) :
    -(Polynomial.derivative (1 - Polynomial.X ^ c : Polynomial ℚ) : PowerSeries ℚ) =
      ((1 - Polynomial.X ^ c : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.mk fun m : ℕ => if c ∣ (m + 1) then (c : ℚ) else 0 := by
  have hderiv :
      Polynomial.derivative (1 - Polynomial.X ^ c : Polynomial ℚ) =
        -(Polynomial.C (c : ℚ) * Polynomial.X ^ (c - 1)) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow, zero_sub]
  rw [hderiv, Polynomial.coe_neg, neg_neg, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases hcn : c ≤ n
  · have hne : n ≠ c - 1 := by omega
    have hdvd : c ∣ (n - c) + 1 ↔ c ∣ n + 1 := by
      have hadd : (n - c) + 1 + c = n + 1 := by omega
      rw [← hadd, Nat.dvd_add_self_right]
    simp [hcn, hne, hdvd]
  · have hlt : n < c := Nat.lt_of_not_ge hcn
    have hdvd : c ∣ n + 1 ↔ n = c - 1 := by
      constructor
      · intro h
        have hle : c ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h
        omega
      · intro h
        have : n + 1 = c := by omega
        rw [this]
    simp [hcn, hdvd]

private lemma prod_log_deriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q : ι → Polynomial ℚ) (S : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, -(Polynomial.derivative (q i) : PowerSeries ℚ) = (q i : PowerSeries ℚ) * S i) :
    -(Polynomial.derivative (∏ i ∈ s, q i) : PowerSeries ℚ) =
      ((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) * ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_eq := h a (Finset.mem_insert_self a s)
    have ih_eq := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul]
    calc
      -((Polynomial.derivative (q a) : PowerSeries ℚ) * ((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) +
          (q a : PowerSeries ℚ) * (Polynomial.derivative (∏ i ∈ s, q i) : PowerSeries ℚ))
          = (-(Polynomial.derivative (q a) : PowerSeries ℚ)) * ((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) +
              (q a : PowerSeries ℚ) * (-(Polynomial.derivative (∏ i ∈ s, q i) : PowerSeries ℚ)) := by
            ring
      _ = ((q a : PowerSeries ℚ) * S a) * ((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) +
            (q a : PowerSeries ℚ) * (((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) * ∑ i ∈ s, S i) := by
            rw [ha_eq, ih_eq]
      _ = (q a : PowerSeries ℚ) * ((∏ i ∈ s, q i : Polynomial ℚ) : PowerSeries ℚ) *
            (S a + ∑ i ∈ s, S i) := by
            ring

private lemma perm_fixed_points_orbit_decomposition {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ (Ω : Type) (_ : Fintype Ω) (c : Ω → ℕ),
      (∀ ω, 0 < c ω) ∧
      (∑ ω, c ω = Fintype.card α) ∧
      ∀ n : ℕ, Fintype.card {x : α // (σ ^ n) x = x} = ∑ ω, if c ω ∣ n then c ω else 0 := by
  classical
  let G := Subgroup.zpowers σ
  let Ω := MulAction.orbitRel.Quotient G α
  have : Finite Ω := Finite.of_surjective (Quotient.mk (MulAction.orbitRel G α)) Quotient.mk_surjective
  let : Fintype Ω := Fintype.ofFinite Ω
  let c : Ω → ℕ := fun ω => Fintype.card (MulAction.orbit G ω.out)
  refine ⟨Ω, inferInstance, c, ?_, ?_, ?_⟩
  · intro ω
    exact Fintype.card_pos_iff.mpr ⟨⟨ω.out, MulAction.mem_orbit_self ω.out⟩⟩
  · have hcard := Fintype.card_congr (MulAction.selfEquivSigmaOrbits G α)
    rw [Fintype.card_sigma] at hcard
    exact hcard.symm
  · intro n
    let e₁ : {x : α // (σ ^ n) x = x} ≃
        {p : (ω : Ω) × MulAction.orbit G ω.out // (σ ^ n) p.2.1 = p.2.1} :=
      Equiv.subtypeEquiv (MulAction.selfEquivSigmaOrbits G α) fun _ => Iff.rfl
    let e₂ : {p : (ω : Ω) × MulAction.orbit G ω.out // (σ ^ n) p.2.1 = p.2.1} ≃
        (ω : Ω) × {y : MulAction.orbit G ω.out // (σ ^ n) y.1 = y.1} :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : ∀ y : MulAction.orbit G ω.out, (σ ^ n) y.1 = y.1 ↔ c ω ∣ n := by
      intro y
      have horb : MulAction.orbit G y.1 = MulAction.orbit G ω.out :=
        MulAction.orbit_eq_iff.mpr y.2
      have hper : Function.minimalPeriod (σ • ·) y.1 = c ω := by
        rw [MulAction.minimalPeriod_eq_card]
        change Fintype.card (MulAction.orbit G y.1) = Fintype.card (MulAction.orbit G ω.out)
        exact Fintype.card_congr (Equiv.setCongr horb)
      change σ ^ n • y.1 = y.1 ↔ c ω ∣ n
      rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd, hper]
    have e₃ : {y : MulAction.orbit G ω.out // (σ ^ n) y.1 = y.1} ≃
        {y : MulAction.orbit G ω.out // c ω ∣ n} :=
      Equiv.subtypeEquivRight hiff
    rw [Fintype.card_congr e₃]
    by_cases hdvd : c ω ∣ n
    · rw [if_pos hdvd]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => hdvd)
    · rw [if_neg hdvd]
      have : IsEmpty {y : MulAction.orbit G ω.out // c ω ∣ n} := ⟨fun y => hdvd y.2⟩
      exact Fintype.card_eq_zero

end OMA.P_arxiv_2501_12623_R1_H1

theorem OMA.solution : OMA.R_arxiv_2501_12623_R1.H1 := by
  classical
  intro F _ _ r d hr hd equations hdeg
  by_cases hall : ∀ j : Fin r, equations j = 0
  · let q : ℚ := (Fintype.card F : ℚ)
    refine ⟨1, 1 - Polynomial.C q * Polynomial.X, by simp, by simp, isCoprime_one_left, ?_, ?_⟩
    · have hQdeg : (1 - Polynomial.C q * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
        exact (Polynomial.natDegree_C_mul_le q Polynomial.X).trans (by simp)
      simp only [Polynomial.natDegree_one, zero_add]
      omega
    · have hseries :
          (PowerSeries.mk fun m : ℕ =>
            (Nat.card {x : AlgebraicClosure F //
              x ^ (Fintype.card F ^ (m + 1)) = x ∧
              ∀ j : Fin r,
                Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0} : ℚ)) =
          PowerSeries.mk fun m : ℕ => q ^ (m + 1) := by
        ext m
        simp only [PowerSeries.coeff_mk]
        have heq :
            {x : AlgebraicClosure F //
              x ^ (Fintype.card F ^ (m + 1)) = x ∧
              ∀ j : Fin r,
                Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0} ≃
            {x : AlgebraicClosure F // x ^ (Fintype.card F ^ (m + 1)) = x} :=
          Equiv.subtypeEquivRight fun x => by
            simp [hall]
        rw [Nat.card_congr heq, OMA.P_arxiv_2501_12623_R1_H1.card_frobenius_fixed F m]
        simp [q]
      rw [hseries, Polynomial.derivative_one, Polynomial.coe_zero, Polynomial.coe_one,
        zero_mul, zero_sub, one_mul, one_mul]
      exact OMA.P_arxiv_2501_12623_R1_H1.one_sub_C_mul_X_series q
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    obtain ⟨p, hchar, ⟨k, hp, hcard⟩⟩ := FiniteField.card' F
    have : CharP F p := hchar
    have : CharP (AlgebraicClosure F) p :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    have : ExpChar (AlgebraicClosure F) p := ExpChar.prime hp
    let f₀ : Polynomial (AlgebraicClosure F) :=
      (equations j₀).map (algebraMap F (AlgebraicClosure F))
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0
      exact hj₀ (Polynomial.map_injective (algebraMap F (AlgebraicClosure F))
        (algebraMap F (AlgebraicClosure F)).injective (by simpa [f₀] using h0))
    let S : Finset (AlgebraicClosure F) :=
      f₀.roots.toFinset.filter fun x =>
        ∀ j : Fin r, Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0
    have hmemS : ∀ x : AlgebraicClosure F,
        x ∈ S ↔ ∀ j : Fin r,
          Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0 := by
      intro x
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf₀_ne,
        Polynomial.IsRoot.def, f₀, Polynomial.eval_map]
      exact ⟨fun h => h.2, fun h => ⟨h j₀, h⟩⟩
    have hScard : S.card ≤ d := by
      calc
        S.card ≤ f₀.roots.toFinset.card := Finset.card_filter_le _ _
        _ ≤ f₀.roots.card := Multiset.toFinset_card_le _
        _ ≤ f₀.natDegree := Polynomial.card_roots' f₀
        _ = (equations j₀).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective _
        _ ≤ d := hdeg j₀
    let φ : AlgebraicClosure F →+* AlgebraicClosure F :=
      iterateFrobenius (AlgebraicClosure F) p (k : ℕ)
    have hφ_apply : ∀ x : AlgebraicClosure F, φ x = x ^ Fintype.card F := by
      intro x
      change iterateFrobenius (AlgebraicClosure F) p (k : ℕ) x = x ^ Fintype.card F
      rw [hcard, iterateFrobenius_def]
    have hφ_comp :
        φ.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) := by
      ext a
      simp only [RingHom.coe_comp, Function.comp_apply, hφ_apply, ← map_pow, FiniteField.pow_card]
    have hφ_eval : ∀ (g : Polynomial F) (x : AlgebraicClosure F),
        Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (φ x) g =
          φ (Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x g) := by
      intro g x
      have h := (Polynomial.hom_eval₂ g (algebraMap F (AlgebraicClosure F)) φ x).symm
      rwa [hφ_comp] at h
    have hφ_mem : ∀ x : S, φ x.1 ∈ S := by
      intro x
      rw [hmemS]
      intro j
      rw [hφ_eval, (hmemS x.1).mp x.2 j, map_zero]
    let fS : S → S := fun x => ⟨φ x.1, hφ_mem x⟩
    have hfS_inj : Function.Injective fS := by
      intro x y hxy
      ext
      exact φ.injective (congrArg Subtype.val hxy)
    let σ : Equiv.Perm S :=
      Equiv.ofBijective fS (Finite.injective_iff_bijective.mp hfS_inj)
    have hσ_pow : ∀ (n : ℕ) (x : S), ((σ ^ n) x).1 = x.1 ^ (Fintype.card F ^ n) := by
      intro n
      induction n with
      | zero =>
        intro x
        simp
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        change φ (((σ ^ n) x).1) = x.1 ^ (Fintype.card F ^ (n + 1))
        rw [hφ_apply, ih x, ← pow_mul, ← pow_succ]
    obtain ⟨Ω, _, c, hc_pos, hsum_c, hfix⟩ :=
      OMA.P_arxiv_2501_12623_R1_H1.perm_fixed_points_orbit_decomposition σ
    let Q : Polynomial ℚ := ∏ ω : Ω, (1 - Polynomial.X ^ (c ω))
    refine ⟨1, Q, by simp, ?_, isCoprime_one_left, ?_, ?_⟩
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_eq_one fun ω _ => ?_
      simp [zero_pow (hc_pos ω).ne']
    · simp only [Polynomial.natDegree_one, zero_add]
      have hQdeg : Q.natDegree ≤ ∑ ω : Ω, (1 - Polynomial.X ^ (c ω) : Polynomial ℚ).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have hterm : ∀ ω : Ω, (1 - Polynomial.X ^ (c ω) : Polynomial ℚ).natDegree ≤ c ω := by
        intro ω
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      calc
        Q.natDegree ≤ ∑ ω : Ω, (1 - Polynomial.X ^ (c ω) : Polynomial ℚ).natDegree := hQdeg
        _ ≤ ∑ ω : Ω, c ω := Finset.sum_le_sum fun ω _ => hterm ω
        _ = Fintype.card S := hsum_c
        _ = S.card := Fintype.card_coe S
        _ ≤ d := hScard
    · rw [Polynomial.derivative_one, Polynomial.coe_zero, Polynomial.coe_one,
        zero_mul, zero_sub, one_mul, one_mul]
      have hlog := OMA.P_arxiv_2501_12623_R1_H1.prod_log_deriv Finset.univ
        (fun ω : Ω => (1 - Polynomial.X ^ (c ω) : Polynomial ℚ))
        (fun ω : Ω => PowerSeries.mk fun m : ℕ => if c ω ∣ (m + 1) then (c ω : ℚ) else 0)
        (fun ω _ => OMA.P_arxiv_2501_12623_R1_H1.one_sub_X_pow_series (c ω) (hc_pos ω))
      have hseries :
          (∑ ω : Ω, PowerSeries.mk fun m : ℕ => if c ω ∣ (m + 1) then (c ω : ℚ) else 0) =
          PowerSeries.mk fun m : ℕ =>
            (Nat.card {x : AlgebraicClosure F //
              x ^ (Fintype.card F ^ (m + 1)) = x ∧
              ∀ j : Fin r,
                Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0} : ℚ) := by
        ext m
        simp only [map_sum, PowerSeries.coeff_mk]
        have hequiv :
            {x : AlgebraicClosure F //
              x ^ (Fintype.card F ^ (m + 1)) = x ∧
              ∀ j : Fin r,
                Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0} ≃
            {x : S // (σ ^ (m + 1)) x = x} :=
          { toFun := fun x =>
              ⟨⟨x.1, (hmemS x.1).mpr x.2.2⟩, by
                ext
                rw [hσ_pow]
                exact x.2.1⟩
            invFun := fun x =>
              ⟨x.1.1, by
                have h := congrArg Subtype.val x.2
                rw [hσ_pow] at h
                exact h, (hmemS x.1.1).mp x.1.2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, hfix (m + 1), Nat.cast_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp
      rw [← hseries]
      exact hlog
