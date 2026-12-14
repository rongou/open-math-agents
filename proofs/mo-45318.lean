import OMAStatements.S_mo_45318
import Mathlib

namespace OMA_mo_45318_aux

open Classical

/-! ### Part 1: Sylvester's theorem on the numerical semigroup ⟨p, q⟩ -/

def isRep (p q n : ℕ) : Prop :=
  ∃ a b : ℕ, a * p + b * q = n

noncomputable def gaps (p q : ℕ) : Finset ℕ :=
  (Finset.range ((p - 1) * (q - 1))).filter (fun n => ¬ isRep p q n)

lemma dvd_sub_of_mod_eq {p a b : ℕ} (h : a % p = b % p) (hle : b ≤ a) : p ∣ (a - b) := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  refine ⟨a / p - b / p, ?_⟩
  have hdiv : b / p ≤ a / p := Nat.div_le_div_right hle
  zify [hle, hdiv] at ha hb ⊢
  linarith

lemma exists_mul_mod_eq {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) (n : ℕ) :
    ∃ b : ℕ, b < p ∧ (b * q) % p = n % p := by
  have : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  let k : ℕ := (u⁻¹ : ZMod p).val
  have hk_zmod : ((k * q : ℕ) : ZMod p) = 1 := by
    simp only [Nat.cast_mul, k, ZMod.natCast_zmod_val]
    have hu : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop.symm
    rw [← hu]
    exact Units.inv_mul u
  have hk : (k * q) % p = 1 := by
    have h2 := congrArg ZMod.val hk_zmod
    rw [ZMod.val_natCast] at h2
    have h1 : (1 : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨by omega⟩
      exact ZMod.val_one p
    rw [h2, h1]
  refine ⟨(k * n) % p, Nat.mod_lt _ (by omega), ?_⟩
  calc ((k * n) % p * q) % p
      = (k * n * q) % p := by rw [Nat.mod_mul_mod]
    _ = ((k * q) * n) % p := by ring_nf
    _ = ((k * q) % p * n) % p := by rw [Nat.mod_mul_mod]
    _ = (1 * n) % p := by rw [hk]
    _ = n % p := by rw [one_mul]

lemma rep_of_ge {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {n : ℕ} (hn : (p - 1) * (q - 1) ≤ n) : isRep p q n := by
  obtain ⟨b, hb_lt, hb_mod⟩ := exists_mul_mod_eq hp hcop n
  have hle : b * q ≤ n := by
    by_contra hlt
    have hlt' : n < b * q := Nat.lt_of_not_ge hlt
    have hdvd : p ∣ (b * q - n) := dvd_sub_of_mod_eq hb_mod (le_of_lt hlt')
    have hge_p : p ≤ b * q - n := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt') hdvd
    have hbq : b * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h1 : (p - 1) * (q - 1) + p = (p - 1) * q + 1 := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
      ring
    omega
  have hdvd : p ∣ (n - b * q) := dvd_sub_of_mod_eq hb_mod.symm hle
  rcases hdvd with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [mul_comm a p]
  omega

lemma rep_iff_not_rep_symm {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {n : ℕ} (hn : n < (p - 1) * (q - 1)) :
    isRep p q n ↔ ¬ isRep p q ((p - 1) * (q - 1) - 1 - n) := by
  have hN : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    ring
  constructor
  · rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    have hsum : (a₁ + a₂ + 1) * p + (b₁ + b₂ + 1) * q = p * q := by
      have hadd : n + ((p - 1) * (q - 1) - 1 - n) = (p - 1) * (q - 1) - 1 := by omega
      zify [show 1 ≤ (p - 1) * (q - 1) by nlinarith] at hadd hN h₁ h₂ ⊢
      linarith
    have hdvd : p ∣ (b₁ + b₂ + 1) * q := by
      refine ⟨q - (a₁ + a₂ + 1), ?_⟩
      have hle1 : (a₁ + a₂ + 1) * p ≤ q * p := by nlinarith
      have hle2 : a₁ + a₂ + 1 ≤ q := Nat.le_of_mul_le_mul_right hle1 (by omega)
      zify [hle2]
      linarith
    have hdvd' : p ∣ (b₁ + b₂ + 1) := hcop.dvd_of_dvd_mul_right hdvd
    have hge : p ≤ b₁ + b₂ + 1 := Nat.le_of_dvd (by omega) hdvd'
    nlinarith
  · intro hnot
    obtain ⟨b, hb_lt, hb_mod⟩ := exists_mul_mod_eq hp hcop n
    by_cases hle : b * q ≤ n
    · have hdvd : p ∣ (n - b * q) := dvd_sub_of_mod_eq hb_mod.symm hle
      rcases hdvd with ⟨a, ha⟩
      refine ⟨a, b, ?_⟩
      rw [mul_comm a p]
      omega
    · exfalso
      apply hnot
      have hlt : n < b * q := Nat.lt_of_not_ge hle
      have hdvd : p ∣ (b * q - n) := dvd_sub_of_mod_eq hb_mod (le_of_lt hlt)
      have hge_p : p ≤ b * q - n := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      rcases hdvd with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by nlinarith
      refine ⟨k - 1, p - 1 - b, ?_⟩
      have hsub1 : (p - 1) * (q - 1) - 1 - n + (n + 1) = (p - 1) * (q - 1) := by omega
      zify [hk_pos, show b ≤ p - 1 by omega, show 1 ≤ p by omega, show 1 ≤ q by omega,
        le_of_lt hlt] at hk hsub1 hN ⊢
      linarith

lemma two_mul_card_gaps {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    2 * (gaps p q).card = (p - 1) * (q - 1) := by
  set N := (p - 1) * (q - 1)
  let R := (Finset.range N).filter (fun n => isRep p q n)
  have hsum : R.card + (gaps p q).card = N := by
    simpa [R, gaps, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun n => isRep p q n)
  have hbij : R.card = (gaps p q).card := by
    refine Finset.card_bij (fun n _ => N - 1 - n) ?_ ?_ ?_
    · intro n hn
      simp only [R, Finset.mem_filter, Finset.mem_range] at hn
      simp only [gaps, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (rep_iff_not_rep_symm hp hq hcop hn.1).mp hn.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [R, Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      omega
    · intro m hm
      simp only [gaps, Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨N - 1 - m, ?_, by omega⟩
      simp only [R, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h1 := rep_iff_not_rep_symm hp hq hcop (n := N - 1 - m) (by omega)
      have h2 : N - 1 - (N - 1 - m) = m := by omega
      rw [h2] at h1
      exact h1.mpr hm.2
  omega

/-! ### Part 2: Milnor number μ = (p - 1) * (q - 1) -/

lemma coeff_mem_monomial_ideal {p q : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P ∈ Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
      Set (MvPolynomial (Fin 2) ℂ)))
    (i : Fin (p - 1)) (j : Fin (q - 1)) :
    MvPolynomial.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val) P = 0 := by
  rw [Ideal.mem_span_pair] at hP
  rcases hP with ⟨A, B, rfl⟩
  rw [MvPolynomial.coeff_add]
  have hA : MvPolynomial.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val)
      (A * MvPolynomial.X 0 ^ (p - 1)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    rw [if_neg]
    intro hle
    have h0 := hle 0
    simp at h0
    omega
  have hB : MvPolynomial.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val)
      (B * MvPolynomial.X 1 ^ (q - 1)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    rw [if_neg]
    intro hle
    have h1 := hle 1
    simp at h1
    omega
  rw [hA, hB, add_zero]

lemma finrank_milnor (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
        Set (MvPolynomial (Fin 2) ℂ))) = (p - 1) * (q - 1) := by
  set I : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
      Set (MvPolynomial (Fin 2) ℂ))
  let toFun : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (Fin (p - 1) × Fin (q - 1) → ℂ) :=
    { toFun := fun P x => MvPolynomial.coeff (Finsupp.single 0 x.1.val + Finsupp.single 1 x.2.val) P
      map_add' := fun P Q => by ext x; simp
      map_smul' := fun c P => by ext x; simp }
  have hker : I.restrictScalars ℂ ≤ LinearMap.ker toFun := by
    intro P hP
    rw [LinearMap.mem_ker]
    ext ⟨i, j⟩
    exact coeff_mem_monomial_ideal hP i j
  let f : (MvPolynomial (Fin 2) ℂ ⧸ I) →ₗ[ℂ] (Fin (p - 1) × Fin (q - 1) → ℂ) :=
    Submodule.liftQ (I.restrictScalars ℂ) toFun hker
  let g : (Fin (p - 1) × Fin (q - 1) → ℂ) →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I) :=
    { toFun := fun c => ∑ x : Fin (p - 1) × Fin (q - 1),
        c x • Submodule.Quotient.mk (MvPolynomial.monomial (Finsupp.single 0 x.1.val + Finsupp.single 1 x.2.val) 1)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  have hfg : ∀ c, f (g c) = c := by
    intro c
    ext ⟨i, j⟩
    change f (∑ x : Fin (p - 1) × Fin (q - 1),
      c x • Submodule.Quotient.mk (MvPolynomial.monomial (Finsupp.single 0 x.1.val + Finsupp.single 1 x.2.val) 1)) (i, j) = c (i, j)
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (i, j)]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change c (i, j) * MvPolynomial.coeff _ (MvPolynomial.monomial _ 1) = c (i, j)
      simp [MvPolynomial.coeff_monomial]
    · rintro ⟨i', j'⟩ _ hne
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change c (i', j') * MvPolynomial.coeff _ (MvPolynomial.monomial _ 1) = 0
      rw [MvPolynomial.coeff_monomial, if_neg]
      · simp
      · intro h
        apply hne
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
        have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
        simp at h0 h1
        exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgf : ∀ u, g (f u) = u := by
    intro u
    induction u using Submodule.Quotient.induction_on with
    | _ P =>
      induction P using MvPolynomial.induction_on' with
      | monomial d a =>
        by_cases h0 : d 0 < p - 1
        · by_cases h1 : d 1 < q - 1
          · have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
              ext k; fin_cases k <;> simp
            have hmk : f (Submodule.Quotient.mk (MvPolynomial.monomial d a)) =
                fun x => if x = (⟨d 0, h0⟩, ⟨d 1, h1⟩) then a else 0 := by
              ext ⟨i, j⟩
              change MvPolynomial.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val)
                (MvPolynomial.monomial d a) = _
              rw [MvPolynomial.coeff_monomial]
              split_ifs with heq1 heq2 heq2
              · rfl
              · exfalso; apply heq2
                have hi := congrArg (fun e : Fin 2 →₀ ℕ => e 0) heq1
                have hj := congrArg (fun e : Fin 2 →₀ ℕ => e 1) heq1
                simp at hi hj
                exact Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm)
              · exfalso; apply heq1
                rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
                exact hd
              · rfl
            rw [hmk]
            change ∑ x : Fin (p - 1) × Fin (q - 1),
              (if x = (⟨d 0, h0⟩, ⟨d 1, h1⟩) then a else 0) •
                Submodule.Quotient.mk (MvPolynomial.monomial (Finsupp.single 0 x.1.val + Finsupp.single 1 x.2.val) 1) = _
            rw [Finset.sum_eq_single (⟨d 0, h0⟩, ⟨d 1, h1⟩)]
            · simp only [↓reduceIte, ← Submodule.Quotient.mk_smul, MvPolynomial.smul_monomial,
                smul_eq_mul, mul_one]
              rw [← hd]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hmem : MvPolynomial.monomial d a ∈ I := by
              have hge : q - 1 ≤ d 1 := by omega
              have hfac : MvPolynomial.monomial d a =
                  MvPolynomial.monomial (d - Finsupp.single 1 (q - 1)) a * MvPolynomial.X 1 ^ (q - 1) := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
                have hd' : d = d - Finsupp.single 1 (q - 1) + Finsupp.single 1 (q - 1) := by
                  ext k; fin_cases k <;> simp [hge]
                rw [← hd']
              rw [hfac]
              exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
            have hzero : (Submodule.Quotient.mk (MvPolynomial.monomial d a) :
                MvPolynomial (Fin 2) ℂ ⧸ I) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hmem
            rw [hzero, map_zero, map_zero]
        · have hmem : MvPolynomial.monomial d a ∈ I := by
            have hge : p - 1 ≤ d 0 := by omega
            have hfac : MvPolynomial.monomial d a =
                MvPolynomial.monomial (d - Finsupp.single 0 (p - 1)) a * MvPolynomial.X 0 ^ (p - 1) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
              have hd' : d = d - Finsupp.single 0 (p - 1) + Finsupp.single 0 (p - 1) := by
                ext k; fin_cases k <;> simp [hge]
              rw [← hd']
            rw [hfac]
            exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
          have hzero : (Submodule.Quotient.mk (MvPolynomial.monomial d a) :
              MvPolynomial (Fin 2) ℂ ⧸ I) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hmem
          rw [hzero, map_zero, map_zero]
      | add P₁ P₂ ih₁ ih₂ =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
  let e : (MvPolynomial (Fin 2) ℂ ⧸ I) ≃ₗ[ℂ] (Fin (p - 1) × Fin (q - 1) → ℂ) :=
    LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### Part 3: δ-invariant = (gaps p q).card -/

lemma coeff_adjoin_eq_zero {p q : ℕ} {P : Polynomial ℂ}
    (hP : P ∈ Algebra.adjoin ℂ ({Polynomial.X ^ p, Polynomial.X ^ q} : Set (Polynomial ℂ)))
    (n : ℕ) (hn : ¬ isRep p q n) : P.coeff n = 0 := by
  revert n
  refine Algebra.adjoin_induction
    (p := fun P _ => ∀ n, ¬ isRep p q n → P.coeff n = 0) ?_ ?_ ?_ ?_ hP
  · rintro P (rfl | rfl) n hn
    · rw [Polynomial.coeff_X_pow, if_neg]
      rintro rfl
      exact hn ⟨1, 0, by simp⟩
    · rw [Polynomial.coeff_X_pow, if_neg]
      rintro rfl
      exact hn ⟨0, 1, by simp⟩
  · intro c n hn
    rw [Polynomial.algebraMap_eq, Polynomial.coeff_C, if_neg]
    rintro rfl
    exact hn ⟨0, 0, by simp⟩
  · intro P₁ P₂ _ _ h₁ h₂ n hn
    rw [Polynomial.coeff_add, h₁ n hn, h₂ n hn, add_zero]
  · intro P₁ P₂ _ _ h₁ h₂ n hn
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, j⟩ hij
    simp at hij
    by_cases hi : isRep p q i
    · by_cases hj : isRep p q j
      · rcases hi with ⟨a₁, b₁, rfl⟩
        rcases hj with ⟨a₂, b₂, rfl⟩
        exfalso
        exact hn ⟨a₁ + a₂, b₁ + b₂, by linarith⟩
      · rw [h₂ j hj, mul_zero]
    · rw [h₁ i hi, zero_mul]

lemma finrank_delta {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    Module.finrank ℂ (Polynomial ℂ ⧸
      Subalgebra.toSubmodule (Algebra.adjoin ℂ
        ({Polynomial.X ^ p, Polynomial.X ^ q} : Set (Polynomial ℂ)))) = (gaps p q).card := by
  set S : Submodule ℂ (Polynomial ℂ) :=
    Subalgebra.toSubmodule (Algebra.adjoin ℂ
      ({Polynomial.X ^ p, Polynomial.X ^ q} : Set (Polynomial ℂ)))
  let toFun : Polynomial ℂ →ₗ[ℂ] (gaps p q → ℂ) :=
    { toFun := fun P n => P.coeff n.val
      map_add' := fun P Q => by ext n; simp
      map_smul' := fun c P => by ext n; simp }
  have hker : S ≤ LinearMap.ker toFun := by
    intro P hP
    rw [LinearMap.mem_ker]
    ext ⟨n, hn⟩
    simp only [gaps, Finset.mem_filter, Finset.mem_range] at hn
    exact coeff_adjoin_eq_zero hP n hn.2
  let f : (Polynomial ℂ ⧸ S) →ₗ[ℂ] (gaps p q → ℂ) := Submodule.liftQ S toFun hker
  let g : (gaps p q → ℂ) →ₗ[ℂ] (Polynomial ℂ ⧸ S) :=
    { toFun := fun c => ∑ n : gaps p q, c n • Submodule.Quotient.mk (Polynomial.X ^ n.val)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  have hfg : ∀ c, f (g c) = c := by
    intro c
    ext n
    change f (∑ m : gaps p q, c m • Submodule.Quotient.mk (Polynomial.X ^ m.val)) n = c n
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single n]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change c n * (Polynomial.X ^ n.val).coeff n.val = c n
      simp [Polynomial.coeff_X_pow]
    · intro m _ hne
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change c m * (Polynomial.X ^ m.val).coeff n.val = 0
      rw [Polynomial.coeff_X_pow, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgf : ∀ u, g (f u) = u := by
    intro u
    induction u using Submodule.Quotient.induction_on with
    | _ P =>
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        by_cases hrep : isRep p q n
        · rcases hrep with ⟨k, l, rfl⟩
          have hmem : Polynomial.monomial (k * p + l * q) a ∈ S := by
            have hX : Polynomial.monomial (k * p + l * q) a =
                a • ((Polynomial.X ^ p) ^ k * (Polynomial.X ^ q) ^ l) := by
              rw [← pow_mul, ← pow_mul, mul_comm p k, mul_comm q l, ← pow_add,
                Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
            rw [hX]
            exact S.smul_mem a (Subalgebra.mul_mem _
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) k)
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) l))
          have hzero : (Submodule.Quotient.mk (Polynomial.monomial (k * p + l * q) a) :
              Polynomial ℂ ⧸ S) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hmem
          rw [hzero, map_zero, map_zero]
        · have hlt : n < (p - 1) * (q - 1) := by
            by_contra hge
            exact hrep (rep_of_ge hp hq hcop (Nat.le_of_not_lt hge))
          have hmem : n ∈ gaps p q := by
            simp only [gaps, Finset.mem_filter, Finset.mem_range]
            exact ⟨hlt, hrep⟩
          have hmk : f (Submodule.Quotient.mk (Polynomial.monomial n a)) =
              fun m => if m = ⟨n, hmem⟩ then a else 0 := by
            ext m
            change (Polynomial.monomial n a).coeff m.val = _
            rw [Polynomial.coeff_monomial]
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (Subtype.ext h1.symm) h2
            · exact absurd (congrArg Subtype.val h2.symm) h1
            · rfl
          rw [hmk]
          change ∑ m : gaps p q, (if m = (⟨n, hmem⟩ : gaps p q) then a else 0) •
            Submodule.Quotient.mk (Polynomial.X ^ m.val) = _
          rw [Finset.sum_eq_single (⟨n, hmem⟩ : gaps p q)]
          · simp only [↓reduceIte, ← Submodule.Quotient.mk_smul, Polynomial.smul_eq_C_mul,
              Polynomial.C_mul_X_pow_eq_monomial]
          · intro m _ hm; simp [hm]
          · intro h; exact absurd (Finset.mem_univ _) h
  let e : (Polynomial ℂ ⧸ S) ≃ₗ[ℂ] (gaps p q → ℂ) :=
    LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

end OMA_mo_45318_aux

open OMA_mo_45318_aux in
theorem OMA.solution : type_of% @OMA.S_mo_45318.main := by
  intro p q hp hq hcop
  rw [finrank_milnor p q, finrank_delta hp hq hcop, two_mul_card_gaps hp hq hcop]
