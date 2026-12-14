import OMAStatements.S_arxiv_2110_09029

-- Reduction R1 of arxiv-2110.09029: Fitting height of finite groups with a
-- fixed-point-free automorphism satisfying an ordered polynomial identity.
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2110_09029_R1

/-- A subsingleton group has Fitting height at most `0`. -/
theorem fittingHeightLE_zero_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    OMA.S_arxiv_2110_09029.FittingHeightLE G 0 := by
  refine ⟨fun _ => ⊥, rfl, ?_, fun _ => le_rfl, fun _ => ⟨inferInstance, ?_⟩⟩
  · ext x
    simp [Subsingleton.elim x 1]
  · infer_instance

/-- Every nilpotent group has Fitting height at most `1`. -/
theorem fittingHeightLE_one_of_isNilpotent (G : Type) [Group G] [Group.IsNilpotent G] :
    OMA.S_arxiv_2110_09029.FittingHeightLE G 1 := by
  refine ⟨fun i => match i with | 0 => ⊥ | _ + 1 => ⊤, rfl, rfl, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact bot_le
    | succ _ => exact le_rfl
  · intro i
    cases i with
    | zero =>
      refine ⟨inferInstance, ?_⟩
      have : Group.IsNilpotent (G ⧸ (⊥ : Subgroup G)) := inferInstance
      infer_instance
    | succ _ =>
      refine ⟨inferInstance, ?_⟩
      have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
        ⟨fun a b => QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y =>
          QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
      infer_instance

/-- Every abelian group has Fitting height at most `1`. -/
theorem fittingHeightLE_one_of_comm (G : Type) [Group G] (hcomm : ∀ x y : G, x * y = y * x) :
    OMA.S_arxiv_2110_09029.FittingHeightLE G 1 := by
  let : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact fittingHeightLE_one_of_isNilpotent G

/-- Fitting height bounds are monotone in the bound `h`. -/
theorem fittingHeightLE_mono {G : Type} [Group G] {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (hG : OMA.S_arxiv_2110_09029.FittingHeightLE G h₁) :
    OMA.S_arxiv_2110_09029.FittingHeightLE G h₂ := by
  obtain ⟨N, h0, hh1, hmono, hnil⟩ := hG
  refine ⟨fun i => if i ≤ h₁ then N i else ⊤, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases h21 : h₂ ≤ h₁
    · have heq : h₂ = h₁ := le_antisymm h21 hle
      simp [heq, hh1]
    · simp [h21]
  · intro i
    by_cases hi1 : i + 1 ≤ h₁
    · have hi : i ≤ h₁ := Nat.le_of_succ_le hi1
      simp only [hi, hi1, ↓reduceIte]
      exact hmono i
    · simp only [hi1, ↓reduceIte]
      exact le_top
  · intro i
    have htrans : ∀ {A B A' B' : Subgroup G}, A = A' → B = B' →
        (∃ _ : A'.Normal, Group.IsNilpotent (B'.map (QuotientGroup.mk' A'))) →
        (∃ _ : A.Normal, Group.IsNilpotent (B.map (QuotientGroup.mk' A))) := by
      rintro A B A' B' rfl rfl h
      exact h
    dsimp only
    by_cases hi : i < h₁
    · exact htrans (if_pos (Nat.le_of_lt hi)) (if_pos hi) (hnil i)
    · have hMi : (if i ≤ h₁ then N i else ⊤) = ⊤ := by
        by_cases hle' : i ≤ h₁
        · have heq : i = h₁ := le_antisymm hle' (Nat.le_of_not_lt hi)
          simp [heq, hh1]
        · simp [hle']
      have hMi1 : (if i + 1 ≤ h₁ then N (i + 1) else ⊤) = ⊤ := by
        have hnot : ¬ (i + 1 ≤ h₁) := by omega
        simp [hnot]
      refine htrans hMi hMi1 ⟨inferInstance, ?_⟩
      have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
        ⟨fun a b => QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y =>
          QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
      infer_instance

/-- A nonzero constant integer polynomial has zero positive-degree irreducible factors over `ℚ`. -/
theorem irr_eq_zero_of_natDegree_eq_zero {f : Polynomial ℤ} (hf : f ≠ 0) (hdeg : f.natDegree = 0) :
    OMA.S_arxiv_2110_09029.irr f = 0 := by
  unfold OMA.S_arxiv_2110_09029.irr
  set q : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hq0 : q ≠ 0 := by
    intro h
    apply hf
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [q] using h)
  have hqdeg : q.natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hqunit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
    intro hc
    apply hq0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, hc, map_zero]
  rw [UniqueFactorizationMonoid.normalizedFactors_of_isUnit hqunit]
  rfl

/-- A degree-`1` integer polynomial has exactly one irreducible factor over `ℚ`. -/
theorem irr_eq_one_of_natDegree_eq_one {f : Polynomial ℤ} (hdeg : f.natDegree = 1) :
    OMA.S_arxiv_2110_09029.irr f = 1 := by
  unfold OMA.S_arxiv_2110_09029.irr
  set q : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hqdeg : q.natDegree = 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hqdeg
    exact absurd hqdeg (by decide)
  have hqirr : Irreducible q :=
    Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hq0, hqdeg]; rfl)
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hqirr]
  simp

/-- For a fixed-point-free automorphism `α` of a finite group `G`, the commutator-like map
`g ↦ g⁻¹ * α g` is bijective. -/
theorem inv_mul_aut_bijective {G : Type} [Group G] [Finite G] (α : MulAut G)
    (hfpf : ∀ g : G, α g = g → g = 1) :
    Function.Bijective (fun g : G => g⁻¹ * α g) := by
  rw [Finite.injective_iff_bijective.symm]
  intro g h hgh
  dsimp only at hgh
  have hfix : α (h * g⁻¹) = h * g⁻¹ := by
    calc α (h * g⁻¹) = α h * (α g)⁻¹ := by simp
      _ = h * (h⁻¹ * α h) * (α g)⁻¹ := by group
      _ = h * (g⁻¹ * α g) * (α g)⁻¹ := by rw [← hgh]
      _ = h * g⁻¹ := by group
  exact (eq_of_mul_inv_eq_one (hfpf (h * g⁻¹) hfix)).symm

/-- In a finite group `G`, if `gcd(|G|, |m|) = 1` and `g ^ m = 1`, then `g = 1`. -/
theorem zpow_eq_one_imp_eq_one {G : Type} [Group G] [Finite G] {m : ℤ}
    (hcop : Nat.Coprime (Nat.card G) m.natAbs) {g : G} (hg : g ^ m = 1) : g = 1 := by
  have hpow : g ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm, zpow_natCast] at hg
      exact hg
    · rw [hm, zpow_neg, zpow_natCast, inv_eq_one] at hg
      exact hg
  have hdvd1 : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
  have hdvd2 : orderOf g ∣ m.natAbs := orderOf_dvd_of_pow_eq_one hpow
  have hdvd : orderOf g ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd1 hdvd2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

/-- In a finite group `G`, if `gcd(|G|, |m|) = 1`, then raising to the `m`-th power has a
uniform integer left inverse `x ↦ x ^ u`. -/
theorem exists_zpow_left_inv_of_coprime {G : Type} [Group G] [Finite G] {m : ℤ}
    (hcop : Nat.Coprime (Nat.card G) m.natAbs) :
    ∃ u : ℤ, ∀ x : G, (x ^ m) ^ u = x := by
  let a : ℤ := Nat.gcdA (Nat.card G) m.natAbs
  let b : ℤ := Nat.gcdB (Nat.card G) m.natAbs
  have hbez : (Nat.card G : ℤ) * a + (m.natAbs : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab (Nat.card G) m.natAbs
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hcard : ∀ x : G, x ^ Nat.card G = 1 :=
    fun x => orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)
  rcases Int.natAbs_eq m with hm | hm
  · refine ⟨b, fun x => ?_⟩
    have h1 : (Nat.card G : ℤ) * a + m * b = 1 := by
      simpa [← hm] using hbez
    calc (x ^ m) ^ b
        = 1 * x ^ (m * b) := by rw [one_mul, ← zpow_mul]
      _ = (x ^ (Nat.card G : ℤ)) ^ a * x ^ (m * b) := by
          rw [zpow_natCast, hcard x, one_zpow]
      _ = x ^ ((Nat.card G : ℤ) * a + m * b) := by rw [← zpow_mul, ← zpow_add]
      _ = x := by rw [h1, zpow_one]
  · refine ⟨-b, fun x => ?_⟩
    have h1 : (Nat.card G : ℤ) * a + m * (-b) = 1 := by
      have hmb : m * (-b) = (m.natAbs : ℤ) * b := by
        calc m * (-b) = (-(m.natAbs : ℤ)) * (-b) := by rw [← hm]
          _ = (m.natAbs : ℤ) * b := neg_mul_neg _ _
      rw [hmb]
      exact hbez
    calc (x ^ m) ^ (-b)
        = 1 * x ^ (m * (-b)) := by rw [one_mul, ← zpow_mul]
      _ = (x ^ (Nat.card G : ℤ)) ^ a * x ^ (m * (-b)) := by
          rw [zpow_natCast, hcard x, one_zpow]
      _ = x ^ ((Nat.card G : ℤ) * a + m * (-b)) := by rw [← zpow_mul, ← zpow_add]
      _ = x := by rw [h1, zpow_one]

/-- In a finite group `G`, if `gcd(|G|, |m|) = 1`, then `x ↦ x ^ m` is injective. -/
theorem zpow_inj_of_coprime {G : Type} [Group G] [Finite G] {m : ℤ}
    (hcop : Nat.Coprime (Nat.card G) m.natAbs) :
    Function.Injective (fun x : G => x ^ m) := by
  obtain ⟨u, hu⟩ := exists_zpow_left_inv_of_coprime (G := G) hcop
  intro x y hxy
  dsimp only at hxy
  rw [← hu x, ← hu y, hxy]

/-- The degree-`0` case of Conjecture 1.5(b): every nonzero constant polynomial forces `G` to be
trivial when `gcd(|G|, |a₀|) = 1`, giving Fitting height `0 = irr f`. -/
theorem case_natDegree_zero (f : Polynomial ℤ) (hf : f ≠ 0) (hdeg : f.natDegree = 0) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        OMA.S_arxiv_2110_09029.IsOrderedIdentity α f →
        OMA.S_arxiv_2110_09029.FittingHeightLE G (OMA.S_arxiv_2110_09029.irr f) := by
  have ha0 : f.coeff 0 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨(f.coeff 0).natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  intro G _ _ α _ hcop hid
  have htriv : ∀ g : G, g = 1 := by
    intro g
    have hg := hid g
    rw [hdeg] at hg
    simp only [Nat.reduceAdd, List.range_one, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, pow_zero, MulAut.one_apply, mul_one] at hg
    exact zpow_eq_one_imp_eq_one hcop hg
  have : Subsingleton G := ⟨fun x y => by rw [htriv x, htriv y]⟩
  rw [irr_eq_zero_of_natDegree_eq_zero hf hdeg]
  exact fittingHeightLE_zero_of_subsingleton G

def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = 1 →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        OMA.S_arxiv_2110_09029.IsOrderedIdentity α f →
        OMA.S_arxiv_2110_09029.FittingHeightLE G (OMA.S_arxiv_2110_09029.irr f)

def H2 : Prop :=
  ∀ f : Polynomial ℤ, 2 ≤ f.natDegree →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        OMA.S_arxiv_2110_09029.IsOrderedIdentity α f →
        OMA.S_arxiv_2110_09029.FittingHeightLE G (OMA.S_arxiv_2110_09029.irr f)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_09029.main := by
  intro h1 h2 f hf
  by_cases h0 : f.natDegree = 0
  · exact case_natDegree_zero f hf h0
  · by_cases hdeg1 : f.natDegree = 1
    · exact h1 f hdeg1
    · exact h2 f (by omega)

end OMA.R_arxiv_2110_09029_R1
