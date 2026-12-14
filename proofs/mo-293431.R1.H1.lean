import OMAReductions.R_mo_293431_R1
import Mathlib
-- Credit: @pankajarm

open MvPowerSeries

namespace OMA.X293431

open OMA.S_mo_293431

noncomputable section

/-! ## Generic substitution helpers -/

instance instDomPS (V : Type) : IsDomain (MvPowerSeries V ℚ) := NoZeroDivisors.to_isDomain _

lemma subst_zero' {V W : Type} {a : V → MvPowerSeries W ℚ} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries V ℚ) = 0 := by
  rw [← coe_substAlgHom ha, map_zero]

lemma Xne {V : Type} (v : V) : (X v : MvPowerSeries V ℚ) ≠ 0 := by
  intro h
  classical
  have := congrArg (coeff (Finsupp.single v 1)) h
  simp [coeff_X] at this

/-- Family killing the variable `v`. -/
def kil {V : Type} [DecidableEq V] (v : V) : V → MvPowerSeries V ℚ :=
  fun w => if w = v then 0 else X w

lemma hasSubst_kil {V : Type} [Finite V] [DecidableEq V] (v : V) : HasSubst (kil v) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold kil; split_ifs <;> simp)

lemma prod_kil {V : Type} [DecidableEq V] (v : V) (d : V →₀ ℕ) :
    (d.prod fun s e => (kil v s) ^ e) = if d v = 0 then monomial d (1 : ℚ) else 0 := by
  split_ifs with h
  · have hm : (monomial d (1 : ℚ) : MvPowerSeries V ℚ) = d.prod fun s e => X s ^ e := by
      simpa using (monomial_mapDomain_apply_one (R := ℚ) d id)
    rw [hm, Finsupp.prod, Finsupp.prod]
    apply Finset.prod_congr rfl
    intro s hs
    have hsv : s ≠ v := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hs) h
    simp [kil, hsv]
  · rw [Finsupp.prod]
    apply Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.mpr h)
    simp [kil, zero_pow h]

lemma coeff_kil {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (m : V →₀ ℕ) :
    coeff m (subst (kil v) φ) = if m v = 0 then coeff m φ else 0 := by
  rw [coeff_subst (hasSubst_kil v)]
  simp_rw [prod_kil]
  rw [finsum_eq_single _ m]
  · split_ifs with h <;> simp [coeff_monomial_same]
  · intro d hd
    split_ifs <;> simp [coeff_monomial, Ne.symm hd]

lemma dvd_of_kil {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (h : subst (kil v) φ = 0) : X v ∣ φ := by
  rw [X_dvd_iff]
  intro m hm
  have := congrArg (coeff m) h
  rw [coeff_kil, if_pos hm] at this
  simpa using this

lemma kil_of_dvd {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (h : X v ∣ φ) : subst (kil v) φ = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [subst_mul (hasSubst_kil v), subst_X (hasSubst_kil v)]
  simp [kil]

lemma eq_zero_of_pow_dvd {V : Type} (v : V) (u : MvPowerSeries V ℚ)
    (h : ∀ m : ℕ, (X v : MvPowerSeries V ℚ) ^ m ∣ u) : u = 0 := by
  ext μ
  have := X_pow_dvd_iff.mp (h (μ v + 1)) μ (Nat.lt_succ_self _)
  simpa using this

/-- Square substitution `x0 ↦ T²`, other variables to themselves. -/
def sqF {C : Type} [DecidableEq C] (x0 : C) : C → MvPowerSeries (Option C) ℚ :=
  fun c => if c = x0 then X none ^ 2 else X (some c)

lemma hasSubst_sqF {C : Type} [Finite C] [DecidableEq C] (x0 : C) : HasSubst (sqF x0) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold sqF; split_ifs <;> simp)

lemma hasSubst_someX (C : Type) [Finite C] :
    HasSubst (X ∘ (someEmb C) : C → MvPowerSeries (Option C) ℚ) :=
  hasSubst_of_constantCoeff_zero (fun w => by simp)

lemma sq_pow_dvd {C : Type} [Finite C] [DecidableEq C] (x0 : C) :
    ∀ m : ℕ, ∀ u : MvPowerSeries C ℚ, subst (sqF x0) u = 0 →
      (X x0 : MvPowerSeries C ℚ) ^ m ∣ u := by
  intro m
  induction m with
  | zero => intro u _; exact one_dvd _
  | succ m ih =>
    intro u hu
    have h1 : subst (kil none) (subst (sqF x0) u) =
        subst (X ∘ (someEmb C)) (subst (kil x0) u) := by
      rw [subst_comp_subst_apply (hasSubst_sqF x0) (hasSubst_kil none),
        subst_comp_subst_apply (hasSubst_kil x0) (hasSubst_someX C)]
      congr 1
      funext c
      by_cases hc : c = x0
      · simp [sqF, kil, hc, subst_pow (hasSubst_kil none), subst_X (hasSubst_kil none),
          subst_zero' (hasSubst_someX C)]
      · simp only [sqF, kil, hc, if_false]
        rw [subst_X (hasSubst_kil none), subst_X (hasSubst_someX C)]
        simp [kil]
        rfl
    rw [hu, subst_zero' (hasSubst_kil none), ← rename_eq_subst] at h1
    have h2 : subst (kil x0) u = 0 :=
      rename_injective (someEmb C) (by rw [← h1, map_zero])
    obtain ⟨u', rfl⟩ := dvd_of_kil x0 u h2
    have h3 : subst (sqF x0) u' = 0 := by
      rw [subst_mul (hasSubst_sqF x0), subst_X (hasSubst_sqF x0)] at hu
      simp only [sqF] at hu
      exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (Xne _))
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u' h3)

lemma sq_inj {C : Type} [Finite C] [DecidableEq C] (x0 : C) (u : MvPowerSeries C ℚ)
    (h : subst (sqF x0) u = 0) : u = 0 :=
  eq_zero_of_pow_dvd x0 u (fun m => sq_pow_dvd x0 m u h)

/-- No square root of a variable. -/
lemma not_sq_X {C : Type} (x0 : C) (r : MvPowerSeries C ℚ) : r ^ 2 ≠ X x0 := by
  classical
  intro h
  have hc : constantCoeff r = 0 := by
    have := congrArg constantCoeff h
    simp only [map_pow, constantCoeff_X] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have := congrArg (coeff (Finsupp.single x0 1)) h
  rw [coeff_X, if_pos rfl, pow_two, coeff_mul, Finset.sum_eq_zero] at this
  · exact zero_ne_one this
  · rintro ⟨p1, p2⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have hd := congrArg Finsupp.degree hp
    rw [map_add, Finsupp.degree_single] at hd
    rcases Nat.eq_zero_or_pos (Finsupp.degree p1) with h0 | h0
    · rw [(Finsupp.degree_eq_zero_iff p1).mp h0, coeff_zero_eq_constantCoeff_apply, hc,
        zero_mul]
    · have h0' : Finsupp.degree p2 = 0 := by omega
      rw [(Finsupp.degree_eq_zero_iff p2).mp h0', coeff_zero_eq_constantCoeff_apply, hc,
        mul_zero]

lemma someEmb_apply (V : Type) (v : V) : someEmb V v = some v := rfl

/-! ## The substitution `x ↦ t² - y t` on the ambient ring -/

/-- Family of `ψ`. -/
def psiF (k : ℕ) : Ambient k → PS (Ambient k) :=
  fun v => if v = some none then X none ^ 2 - X (some (some none)) * X none else X v

lemma hasSubst_psiF (k : ℕ) : HasSubst (psiF k) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold psiF; split_ifs <;> simp)

lemma incl_eq (k : ℕ) (h : PS (Coeff k)) :
    includeCoeff k h = subst (X ∘ (someEmb (Coeff k))) h := by
  rw [includeCoeff, rename_eq_subst]

lemma incl_X (k : ℕ) (c : Coeff k) : includeCoeff k (X c) = X (some c) := by
  rw [includeCoeff, rename_X, someEmb_apply]

lemma psi_incl_X (k : ℕ) (c : Coeff k) :
    subst (psiF k) (includeCoeff k (X c)) = psiF k (some c) := by
  rw [incl_X, subst_X (hasSubst_psiF k)]

lemma incl_inj (k : ℕ) : Function.Injective (includeCoeff k) :=
  rename_injective (someEmb (Coeff k))

lemma hasSubst_psiS (k : ℕ) : HasSubst (fun c : Coeff k => psiF k (some c)) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold psiF; split_ifs <;> simp)

lemma psi_incl (k : ℕ) (h : PS (Coeff k)) :
    subst (psiF k) (includeCoeff k h) = subst (fun c : Coeff k => psiF k (some c)) h := by
  rw [incl_eq, subst_comp_subst_apply (hasSubst_someX _) (hasSubst_psiF k)]
  congr 1
  funext c
  simp [someEmb_apply, subst_X (hasSubst_psiF k)]

lemma relY (k : ℕ) (h : PS (Coeff k)) :
    subst (kil (some (some none))) (subst (psiF k) (includeCoeff k h)) =
      subst (sqF none) (subst (kil (some none)) h) := by
  rw [psi_incl, subst_comp_subst_apply (hasSubst_psiS k) (hasSubst_kil _),
    subst_comp_subst_apply (hasSubst_kil _) (hasSubst_sqF _)]
  congr 1
  funext c
  rcases c with _ | _ | j
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_sub (hasSubst_kil (some (some none))),
      subst_mul (hasSubst_kil (some (some none))), subst_pow (hasSubst_kil (some (some none))),
      subst_X (hasSubst_sqF (none : Coeff k))]
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_zero' (hasSubst_sqF (none : Coeff k))]
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_X (hasSubst_sqF (none : Coeff k))]

lemma relT (k : ℕ) (h : PS (Coeff k)) :
    subst (kil none) (subst (psiF k) (includeCoeff k h)) =
      includeCoeff k (subst (kil none) h) := by
  rw [psi_incl, incl_eq, subst_comp_subst_apply (hasSubst_psiS k) (hasSubst_kil _),
    subst_comp_subst_apply (hasSubst_kil _) (hasSubst_someX _)]
  congr 1
  funext c
  rcases c with _ | _ | j
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_sub (hasSubst_kil (none : Ambient k)),
      subst_mul (hasSubst_kil (none : Ambient k)), subst_pow (hasSubst_kil (none : Ambient k)),
      subst_zero' (hasSubst_someX (Coeff k))]
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_X (hasSubst_someX (Coeff k))]
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_X (hasSubst_someX (Coeff k))]

lemma cop (k : ℕ) : ∀ n : ℕ, ∀ w : PS (Ambient k),
    (X none : PS (Ambient k)) ^ n ∣ (X none - X (some (some none))) * w →
      (X none : PS (Ambient k)) ^ n ∣ w := by
  intro n
  induction n with
  | zero => intro w _; exact one_dvd _
  | succ n ih =>
    intro w hw
    have h1 : (X none : PS (Ambient k)) ∣ (X none - X (some (some none))) * w :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hw
    have h2 := kil_of_dvd none _ h1
    rw [subst_mul (hasSubst_kil _), subst_sub (hasSubst_kil _), subst_X (hasSubst_kil _),
      subst_X (hasSubst_kil _)] at h2
    have h3 : subst (kil (none : Ambient k)) w = 0 := by
      simpa [kil, Xne] using h2
    obtain ⟨w', rfl⟩ := dvd_of_kil none w h3
    have e : (X none - X (some (some none))) * (X none * w') =
        (X none : PS (Ambient k)) * ((X none - X (some (some none))) * w') := by ring
    rw [e, pow_succ', mul_dvd_mul_iff_left (Xne _)] at hw
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih w' hw)

lemma tpow (k : ℕ) : ∀ n : ℕ, ∀ u : PS (Coeff k),
    (X none : PS (Ambient k)) ^ n ∣ subst (psiF k) (includeCoeff k u) →
      (X none : PS (Coeff k)) ^ n ∣ u := by
  intro n
  induction n with
  | zero => intro u _; exact one_dvd _
  | succ n ih =>
    intro u hu
    have h1 : (X none : PS (Ambient k)) ∣ subst (psiF k) (includeCoeff k u) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hu
    have h2 := kil_of_dvd none _ h1
    rw [relT] at h2
    have h3 : subst (kil (none : Coeff k)) u = 0 := incl_inj k (by rw [h2, map_zero])
    obtain ⟨u', rfl⟩ := dvd_of_kil none u h3
    rw [map_mul, subst_mul (hasSubst_psiF k), psi_incl_X] at hu
    have e : psiF k (some none) * subst (psiF k) (includeCoeff k u') =
        (X none : PS (Ambient k)) *
          ((X none - X (some (some none))) * subst (psiF k) (includeCoeff k u')) := by
      simp only [psiF, ↓reduceIte]
      ring
    rw [e, pow_succ', mul_dvd_mul_iff_left (Xne _)] at hu
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u' (cop k n _ hu))

lemma contr (k n : ℕ) (h : PS (Coeff k))
    (hd : (X (some (some none)) * X none ^ n : PS (Ambient k)) ∣
      subst (psiF k) (includeCoeff k h)) :
    (X (some none) * X none ^ n : PS (Coeff k)) ∣ h := by
  have h1 : (X (some (some none)) : PS (Ambient k)) ∣ subst (psiF k) (includeCoeff k h) :=
    dvd_trans (dvd_mul_right _ _) hd
  have h2 := kil_of_dvd _ _ h1
  rw [relY] at h2
  have h3 := sq_inj (none : Coeff k) _ h2
  obtain ⟨h', rfl⟩ := dvd_of_kil _ h h3
  rw [map_mul, subst_mul (hasSubst_psiF k), psi_incl_X] at hd
  have e : psiF k (some (some none)) = X (some (some none)) := by simp [psiF]
  rw [e, mul_dvd_mul_iff_left (Xne _)] at hd
  exact mul_dvd_mul_left _ (tpow k n h' hd)

/-! ## The ideals -/

/-- Generators `y^(n-m+1) t^(n+m)`. -/
def gen (k n : ℕ) (m : Fin (n + 1)) : PS (Ambient k) :=
  X (some (some none)) ^ (n - (m : ℕ) + 1) * X none ^ (n + (m : ℕ))

/-- The ideal `y t^n (t, y)^n`. -/
def Jid (k n : ℕ) : Ideal (PS (Ambient k)) := Ideal.span (Set.range (gen k n))

/-- The ideal `(f) + J`. -/
def Iid (k n : ℕ) : Ideal (PS (Ambient k)) := Ideal.span {fSeries k} ⊔ Jid k n

lemma fSeries_eq (k : ℕ) :
    fSeries k = X none ^ 2 - X (some (some none)) * X none - X (some none) := by
  simp only [fSeries, f, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [incl_X, incl_X]

lemma gSeries_eq : gSeries = X none ^ 2 - X (some ()) := by
  simp only [gSeries, g, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [rename_X, someEmb_apply]

lemma psi_f (k : ℕ) : subst (psiF k) (fSeries k) = 0 := by
  rw [fSeries_eq, subst_sub (hasSubst_psiF k), subst_sub (hasSubst_psiF k),
    subst_mul (hasSubst_psiF k), subst_pow (hasSubst_psiF k), subst_X (hasSubst_psiF k),
    subst_X (hasSubst_psiF k), subst_X (hasSubst_psiF k)]
  simp [psiF]

lemma psi_gen (k n : ℕ) (m : Fin (n + 1)) : subst (psiF k) (gen k n m) = gen k n m := by
  rw [gen, subst_mul (hasSubst_psiF k), subst_pow (hasSubst_psiF k),
    subst_pow (hasSubst_psiF k), subst_X (hasSubst_psiF k), subst_X (hasSubst_psiF k)]
  simp [psiF]

/-- `ψ` as an algebra map. -/
def Psi (k : ℕ) : PS (Ambient k) →ₐ[ℚ] PS (Ambient k) := substAlgHom (hasSubst_psiF k)

lemma Psi_apply (k : ℕ) (φ : PS (Ambient k)) : Psi k φ = subst (psiF k) φ := by
  rw [Psi, coe_substAlgHom]

lemma I_le (k n : ℕ) : Iid k n ≤ (Jid k n).comap (Psi k) := by
  apply sup_le
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show Psi k (fSeries k) ∈ Jid k n
    rw [Psi_apply, psi_f]
    exact Ideal.zero_mem _
  · rw [Jid, Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    show Psi k (gen k n m) ∈ Jid k n
    rw [Psi_apply, psi_gen]
    exact Ideal.subset_span ⟨m, rfl⟩

lemma J_le (k n : ℕ) :
    Jid k n ≤ Ideal.span {(X (some (some none)) * X none ^ n : PS (Ambient k))} := by
  rw [Jid, Ideal.span_le]
  rintro _ ⟨m, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  refine ⟨X (some (some none)) ^ (n - (m : ℕ)) * X none ^ (m : ℕ), ?_⟩
  rw [gen]
  ring

lemma ycn_mem (k n : ℕ) :
    (X (some (some none)) * (X none ^ 2 - X (some (some none)) * X none) ^ n :
      PS (Ambient k)) ∈ Jid k n := by
  have e : (X (some (some none)) * (X none ^ 2 - X (some (some none)) * X none) ^ n :
      PS (Ambient k)) = X (some (some none)) * X none ^ n *
        (X none + (- X (some (some none)))) ^ n := by
    rw [show (X none ^ 2 - X (some (some none)) * X none : PS (Ambient k)) =
      X none * (X none + -X (some (some none))) by ring, mul_pow, mul_assoc]
  rw [e, add_pow, Finset.mul_sum]
  apply Ideal.sum_mem
  intro m hm
  have hm' : m < n + 1 := Finset.mem_range.mp hm
  have e2 : (X (some (some none)) * X none ^ n *
      (X none ^ m * (-X (some (some none))) ^ (n - m) * (Nat.choose n m : PS (Ambient k)))) =
      ((-1) ^ (n - m) * (Nat.choose n m : PS (Ambient k))) * gen k n ⟨m, hm'⟩ := by
    rw [gen, neg_pow]
    simp only
    ring
  rw [e2]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨m, hm'⟩, rfl⟩)

/-! ## Degree bookkeeping -/

/-- Exponent of `gen k n b`. -/
def mu (k n : ℕ) (b : Fin (n + 1)) : Ambient k →₀ ℕ :=
  Finsupp.single (some (some none)) (n - (b : ℕ) + 1) + Finsupp.single none (n + (b : ℕ))

lemma gen_eq (k n : ℕ) (b : Fin (n + 1)) : gen k n b = monomial (mu k n b) 1 := by
  rw [gen, mu, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

lemma deg_mu (k n : ℕ) (b : Fin (n + 1)) : Finsupp.degree (mu k n b) = 2 * n + 1 := by
  rw [mu, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have := b.isLt
  omega

lemma mu_none (k n : ℕ) (b : Fin (n + 1)) : mu k n b none = n + (b : ℕ) := by
  simp [mu]

lemma coeff_gen (k n : ℕ) (m b : Fin (n + 1)) :
    coeff (mu k n b) (gen k n m) = if m = b then 1 else 0 := by
  classical
  rw [gen_eq, coeff_monomial]
  by_cases h : m = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'
    have := congrArg (fun z => z none) h'
    simp only [mu_none] at this
    exact h (Fin.ext (by omega))

lemma lowJ (k n : ℕ) (φ : PS (Ambient k)) (hφ : φ ∈ Jid k n) :
    ∀ ν : Ambient k →₀ ℕ, Finsupp.degree ν < 2 * n + 1 → coeff ν φ = 0 := by
  classical
  induction hφ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    intro ν hν
    rw [gen_eq, coeff_monomial, if_neg]
    rintro rfl
    rw [deg_mu] at hν
    omega
  | zero => intro ν _; simp
  | add a b _ _ ha hb => intro ν hν; rw [map_add, ha ν hν, hb ν hν, add_zero]
  | smul a b _ hb =>
    intro ν hν
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨p1, p2⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have hd := congrArg Finsupp.degree hp
    rw [map_add] at hd
    rw [hb p2 (by omega), mul_zero]

lemma coeff_mul_low (k n : ℕ) (a φ : PS (Ambient k))
    (hφ : ∀ ν : Ambient k →₀ ℕ, Finsupp.degree ν < 2 * n + 1 → coeff ν φ = 0)
    (μ : Ambient k →₀ ℕ) (hμ : Finsupp.degree μ = 2 * n + 1) :
    coeff μ (a * φ) = constantCoeff a * coeff μ φ := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, μ)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have hd := congrArg Finsupp.degree hp
    rw [map_add] at hd
    by_cases h2 : Finsupp.degree p2 < 2 * n + 1
    · rw [hφ p2 h2, mul_zero]
    · exfalso
      have h1 : Finsupp.degree p1 = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h1
      subst h1
      rw [zero_add] at hp
      exact hne (by rw [hp])
  · intro h
    exact absurd (by simp) h

lemma card_bound (k n : ℕ) (S : Finset (PS (Ambient k)))
    (hS : Ideal.span (S : Set (PS (Ambient k))) = Iid k n) : n + 1 ≤ S.card := by
  classical
  have hSJ : ∀ i ∈ S, Psi k i ∈ Jid k n := by
    intro i hi
    have : i ∈ Iid k n := hS ▸ Ideal.subset_span hi
    exact I_le k n this
  let v : PS (Ambient k) → (Fin (n + 1) → ℚ) := fun i b => coeff (mu k n b) (Psi k i)
  have key : ∀ m : Fin (n + 1), (fun b => if m = b then (1 : ℚ) else 0) ∈
      Submodule.span ℚ ((S.image v : Finset _) : Set (Fin (n + 1) → ℚ)) := by
    intro m
    have hm : gen k n m ∈ Ideal.span (S : Set (PS (Ambient k))) := by
      rw [hS]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨m, rfl⟩)
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
    have hc2 : gen k n m = ∑ i ∈ S, Psi k (c i) * Psi k i := by
      rw [← Psi_apply k (gen k n m) |>.trans (psi_gen k n m), ← hc, map_sum]
      simp [smul_eq_mul]
    have hv : (fun b => if m = b then (1 : ℚ) else 0) =
        ∑ i ∈ S, constantCoeff (Psi k (c i)) • v i := by
      funext b
      rw [← coeff_gen k n m b, hc2, map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [coeff_mul_low k n _ _ (lowJ k n _ (hSJ i hi)) _ (deg_mu k n b)]
      simp [v]
    rw [hv]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi))))
  have htop : Submodule.span ℚ ((S.image v : Finset _) : Set (Fin (n + 1) → ℚ)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [pi_eq_sum_univ w]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (key i))
  have h1 := finrank_span_finset_le_card (R := ℚ) (S.image v)
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h1
  exact h1.trans Finset.card_image_le

/-! ## Assembling -/

lemma gMonic : g.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero

lemma gIrr : Irreducible g := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three gMonic
    (by rw [g, Polynomial.natDegree_X_pow_sub_C]) (by rw [g, Polynomial.natDegree_X_pow_sub_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
  rw [Polynomial.mem_roots gMonic.ne_zero, Polynomial.IsRoot.def] at hr
  have h0 : r ^ 2 - X () = 0 := by simpa [g] using hr
  exact not_sq_X () r (sub_eq_zero.mp h0)

lemma fMonic (k : ℕ) : (f k).Monic := by
  unfold f
  monicity!

lemma fDeg (k : ℕ) : (f k).natDegree = 2 := by
  unfold f
  compute_degree!

lemma fIrr (k : ℕ) : Irreducible (f k) := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three (fMonic k)
    (by rw [fDeg]) (by rw [fDeg]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
  rw [Polynomial.mem_roots (fMonic k).ne_zero, Polynomial.IsRoot.def] at hr
  have h0 : r ^ 2 - X (some none) * r - X none = 0 := by simpa [f] using hr
  have hK : HasSubst (kil (some none) : Coeff k → PS (Coeff k)) := hasSubst_kil _
  have h1 := congrArg (subst (kil (some none) : Coeff k → PS (Coeff k))) h0
  rw [subst_sub hK, subst_sub hK, subst_mul hK, subst_pow hK, subst_X hK, subst_X hK,
    subst_zero' hK] at h1
  have h2 : subst (kil (some none) : Coeff k → PS (Coeff k)) r ^ 2 - X none = 0 := by
    simpa [kil] using h1
  exact not_sq_X none _ (sub_eq_zero.mp h2)

lemma fMap (k : ℕ) : (f k).map (specializeCoeff k).toRingHom = g := by
  have hy : (specializeCoeff k) (X (some none)) = 0 :=
    killCompl_X_eq_zero (by rintro ⟨u, hu⟩; simp [keepX] at hu)
  have hx : (specializeCoeff k) (X none) = X () := killCompl_X (e := keepX k) ()
  simp only [f, g, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hy, hx]
  simp

lemma fInj (k : ℕ) : Function.Injective ((Ideal.Quotient.mk (Ideal.span {fSeries k})).comp
    (includeCoeff k).toRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hh
  obtain ⟨q, hq⟩ := hh
  have h0 : subst (psiF k) (includeCoeff k h) = 0 := by
    change includeCoeff k h = _ at hq
    rw [hq, subst_mul (hasSubst_psiF k), psi_f, zero_mul]
  exact eq_zero_of_pow_dvd none h (fun m => tpow k m h (by rw [h0]; exact dvd_zero _))

/-- Substitution `t ↦ t`, `x ↦ t²` on the two-variable ring. -/
def psiG : Option Unit → PS (Option Unit) := fun v => if v = none then X none else X none ^ 2

lemma hasSubst_psiG : HasSubst psiG :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold psiG; split_ifs <;> simp)

lemma gInj : Function.Injective ((Ideal.Quotient.mk (Ideal.span {gSeries})).comp
    (rename (R := ℚ) (someEmb Unit)).toRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hh
  obtain ⟨q, hq⟩ := hh
  change rename (someEmb Unit) h = _ at hq
  have hg : subst psiG gSeries = 0 := by
    rw [gSeries_eq, subst_sub hasSubst_psiG, subst_pow hasSubst_psiG, subst_X hasSubst_psiG,
      subst_X hasSubst_psiG]
    simp [psiG]
  have h1 : subst psiG (rename (someEmb Unit) h) = subst (sqF ()) h := by
    rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_someX Unit) hasSubst_psiG]
    congr 1
    funext c
    simp [sqF, psiG, someEmb_apply, subst_X hasSubst_psiG]
  have h2 : subst (sqF ()) h = 0 := by
    rw [← h1, hq, subst_mul hasSubst_psiG, hg, zero_mul]
  exact sq_inj () h h2

lemma spec_map (k n : ℕ) : (Iid k n).map (specialize k).toRingHom = Ideal.span {gSeries} := by
  have hT : (specialize k) (X none) = X none := killCompl_X (e := keepTX k) none
  have hXv : (specialize k) (X (some none)) = X (some ()) := killCompl_X (e := keepTX k) (some ())
  have hY : (specialize k) (X (some (some none))) = 0 := by
    apply killCompl_X_eq_zero
    rintro ⟨u, hu⟩
    rcases u with _ | u <;> simp [keepTX, keepX] at hu
  have hf : (specialize k).toRingHom (fSeries k) = gSeries := by
    rw [fSeries_eq, gSeries_eq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_pow]
    rw [hT, hXv, hY]
    ring
  have hJ : (Jid k n).map (specialize k).toRingHom = ⊥ := by
    rw [Jid, Ideal.map_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    simp only [gen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
    rw [hY, zero_pow (Nat.succ_ne_zero _), zero_mul]
  rw [Iid, Ideal.map_sup, hJ, sup_bot_eq, Ideal.map_span, Set.image_singleton, hf]

lemma comap_eq (k n : ℕ) :
    (Iid k n).comap (includeCoeff k).toRingHom = Ideal.span {y * x ^ n} := by
  ext h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro hI
    have h1 := J_le k n (I_le k n hI)
    rw [Ideal.mem_span_singleton, Psi_apply] at h1
    exact contr k n h h1
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    apply Ideal.mul_mem_right
    have e : (includeCoeff k).toRingHom (y * x ^ n) =
        X (some (some none)) * X (some none) ^ n := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
      rw [incl_X, incl_X]
    rw [e]
    have e2 : (X (some (some none)) * X (some none) ^ n : PS (Ambient k)) =
        X (some (some none)) * (X none ^ 2 - X (some (some none)) * X none) ^ n -
        X (some (some none)) * ((X none ^ 2 - X (some (some none)) * X none) ^ n -
          X (some none) ^ n) := by ring
    rw [e2]
    apply Ideal.sub_mem
    · exact Ideal.mem_sup_right (ycn_mem k n)
    · apply Ideal.mem_sup_left
      apply Ideal.mul_mem_left
      rw [Ideal.mem_span_singleton, fSeries_eq]
      exact sub_dvd_pow_sub_pow _ _ n

theorem full : type_of% @OMA.S_mo_293431.main := by
  refine ⟨gMonic, gIrr, gInj, fun k => ⟨fMonic k, fIrr k, fMap k, fInj k, fun n =>
    ⟨Iid k n, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), spec_map k n,
      comap_eq k n, card_bound k n⟩⟩⟩

end

end OMA.X293431

-- Step H1 of mo-293431.R1: irreducibility of `g = T^2 - x` over `PS Unit`; this is exactly the
-- accepted proof's own `gIrr` (Monic quadratic without a root, since `x` is not a square).
theorem OMA.solution : OMA.R_mo_293431_R1.H1 := OMA.X293431.gIrr
