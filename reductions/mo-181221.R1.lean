import OMAStatements.S_mo_181221

/-!
Reduction R1 for mo-181221. Credit: @bigdegenenergy.

H1: an abstract three-step subquotient short exact sequence (used for both `E^∞` sequences).
H2: an abstract lattice short exact sequence (the `E^1` sequence for forgetting one level).
H3: the explicit sharpness example on `ℤ × ℤ`.
Everything else (page invariance, index shifts, monotonicity) is proved below.
-/

namespace OMA.R_mo_181221_R1

open OMA.S_mo_181221

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (A B C Z D : Submodule R M), A ≤ B → B ≤ C → D ≤ Z →
    ∃ (i : ((B ⊓ Z ⊔ A : Submodule R M) ⧸ (B ⊓ D ⊔ A).comap (B ⊓ Z ⊔ A).subtype) →ₗ[R]
          ((C ⊓ Z ⊔ A : Submodule R M) ⧸ (C ⊓ D ⊔ A).comap (C ⊓ Z ⊔ A).subtype))
      (π : ((C ⊓ Z ⊔ A : Submodule R M) ⧸ (C ⊓ D ⊔ A).comap (C ⊓ Z ⊔ A).subtype) →ₗ[R]
          ((C ⊓ Z ⊔ B : Submodule R M) ⧸ (C ⊓ D ⊔ B).comap (C ⊓ Z ⊔ B).subtype)),
      Function.Injective i ∧ Function.Surjective π ∧ LinearMap.range i = LinearMap.ker π

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M) (A B C : Submodule R M), A ≤ B → B ≤ C → (∀ x ∈ A, d x ∈ A) →
    ∃ (i : ((B ⊓ A.comap d ⊔ A : Submodule R M) ⧸
            (B ⊓ C.map d ⊔ A).comap (B ⊓ A.comap d ⊔ A).subtype) →ₗ[R]
          ((C ⊓ A.comap d ⊔ A : Submodule R M) ⧸
            (C ⊓ C.map d ⊔ A).comap (C ⊓ A.comap d ⊔ A).subtype))
      (π : ((C ⊓ A.comap d ⊔ A : Submodule R M) ⧸
            (C ⊓ C.map d ⊔ A).comap (C ⊓ A.comap d ⊔ A).subtype) →ₗ[R]
          ((C ⊓ A.comap d : Submodule R M) ⧸
            (B ⊓ A.comap d ⊔ C ⊓ C.map d).comap (C ⊓ A.comap d).subtype)),
      Function.Injective i ∧ Function.Surjective π ∧ LinearMap.range i = LinearMap.ker π

def H3 : Prop :=
  ∃ (fc₁ fc₂ : FilteredComplex ℤ (ℤ × ℤ)),
    fc₁.d = fc₂.d ∧
    (∀ p : ℤ, p ≠ 1 → fc₁.F p = fc₂.F p) ∧
    (∃ x : EPage fc₁ 1 1, x ≠ 0) ∧
    (∀ x : EPage fc₂ 1 1, x = 0)

theorem qeq {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {A A' B B' : Submodule R M} (h1 : A = A') (h2 : B = B') :
    Nonempty ((A ⧸ B.comap A.subtype) ≃ₗ[R] (A' ⧸ B'.comap A'.subtype)) := by
  subst h1; subst h2; exact ⟨LinearEquiv.refl R _⟩

theorem ses_transport {R : Type} [CommRing R] {X Y Z X' Y' Z' : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y'] [AddCommGroup Z'] [Module R Z']
    (h : ∃ (i : X →ₗ[R] Y) (π : Y →ₗ[R] Z),
      Function.Injective i ∧ Function.Surjective π ∧ LinearMap.range i = LinearMap.ker π)
    (hX : Nonempty (X ≃ₗ[R] X')) (hY : Nonempty (Y ≃ₗ[R] Y')) (hZ : Nonempty (Z ≃ₗ[R] Z')) :
    ∃ (i : X' →ₗ[R] Y') (π : Y' →ₗ[R] Z'), IsShortExact i π := by
  obtain ⟨i, π, hi, hπ, hex⟩ := h
  obtain ⟨eX⟩ := hX
  obtain ⟨eY⟩ := hY
  obtain ⟨eZ⟩ := hZ
  refine ⟨eY.toLinearMap ∘ₗ i ∘ₗ eX.symm.toLinearMap,
    eZ.toLinearMap ∘ₗ π ∘ₗ eY.symm.toLinearMap, ?_, ?_, ?_⟩
  · exact eY.injective.comp (hi.comp eX.symm.injective)
  · exact eZ.surjective.comp (hπ.comp eY.symm.surjective)
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hm : i (eX.symm x) ∈ LinearMap.ker π := hex ▸ LinearMap.mem_range_self i _
      rw [LinearMap.mem_ker] at hm
      simp [hm]
    · intro hy
      have h0 : π (eY.symm y) = 0 := by simpa using hy
      have hm : eY.symm y ∈ LinearMap.range i := hex ▸ (LinearMap.mem_ker.mpr h0)
      obtain ⟨x, hx⟩ := hm
      exact ⟨eX x, by simp [hx]⟩

theorem range_le_ker {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) : LinearMap.range fc.d ≤ LinearMap.ker fc.d := by
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr (fc.d_comp_d x)

theorem einf_iso {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (K fc : FilteredComplex R C) (a b : ℤ) (hd : K.d = fc.d) (h0 : K.F a = fc.F b)
    (h1 : K.F (a - 1) = fc.F (b - 1)) : Nonempty (EInf K a ≃ₗ[R] EInf fc b) := by
  apply qeq
  · unfold EInfNum ZInf; rw [h0, h1, hd]
  · unfold EInfDen BInf; rw [h0, h1, hd]

theorem e1_iso {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (K fc : FilteredComplex R C) (a b : ℤ) (hd : K.d = fc.d) (h0 : K.F a = fc.F b)
    (h1 : K.F (a - 1) = fc.F (b - 1)) : Nonempty (EPage K 1 a ≃ₗ[R] EPage fc 1 b) := by
  apply qeq
  · unfold EPageNum ZPage; simp only [Nat.cast_one]; rw [h0, h1, hd]
  · unfold EPageDen BPage; simp only [Nat.cast_one, add_sub_cancel_right]; rw [h0, h1, hd]

theorem hstep_ses (h1 : H1) {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) :
    ∃ (i : EInf fc q →ₗ[R] HStep fc (q - 1) (q + 1))
      (π : HStep fc (q - 1) (q + 1) →ₗ[R] EInf fc (q + 1)), IsShortExact i π := by
  unfold H1 at h1
  have h := h1 R C (fc.F (q - 1)) (fc.F q) (fc.F (q + 1)) (LinearMap.ker fc.d)
    (LinearMap.range fc.d) (fc.mono (by omega)) (fc.mono (by omega)) (range_le_ker fc)
  have e : q + 1 - 1 = q := by omega
  refine ses_transport h (qeq rfl rfl) (qeq rfl rfl) (qeq ?_ ?_)
  · unfold EInfNum ZInf; rw [e]
  · unfold EInfDen BInf; rw [e]

theorem part1 (h1 : H1) :
    ∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc₁ fc₂ : FilteredComplex R C) (q : ℤ),
      fc₁.d = fc₂.d →
      (∀ p : ℤ, p ≠ q → fc₁.F p = fc₂.F p) →
      (∀ (r : ℕ) (p : ℤ),
        p ≠ q → p ≠ q + 1 → p ≠ q + r → p ≠ q - r + 1 →
        ZPage fc₁ r p = ZPage fc₂ r p ∧
        BPage fc₁ r p = BPage fc₂ r p ∧
        Nonempty (EPage fc₁ r p ≃ₗ[R] EPage fc₂ r p)) ∧
      (∀ p : ℤ, p ≠ q → p ≠ q + 1 →
        ZInf fc₁ p = ZInf fc₂ p ∧
        BInf fc₁ p = BInf fc₂ p ∧
        Nonempty (EInf fc₁ p ≃ₗ[R] EInf fc₂ p)) ∧
      Nonempty (HStep fc₁ (q - 1) (q + 1) ≃ₗ[R] HStep fc₂ (q - 1) (q + 1)) ∧
      (∃ (i₁ : EInf fc₁ q →ₗ[R] HStep fc₁ (q - 1) (q + 1))
         (π₁ : HStep fc₁ (q - 1) (q + 1) →ₗ[R] EInf fc₁ (q + 1)),
        IsShortExact i₁ π₁) ∧
      (∃ (i₂ : EInf fc₂ q →ₗ[R] HStep fc₂ (q - 1) (q + 1))
         (π₂ : HStep fc₂ (q - 1) (q + 1) →ₗ[R] EInf fc₂ (q + 1)),
        IsShortExact i₂ π₂) := by
  intro R _ C _ _ fc₁ fc₂ q hd hF
  refine ⟨?_, ?_, ?_, hstep_ses h1 fc₁ q, hstep_ses h1 fc₂ q⟩
  · intro r p a1 a2 a3 a4
    have e0 : fc₁.F p = fc₂.F p := hF p a1
    have e1 : fc₁.F (p - 1) = fc₂.F (p - 1) := hF _ (by omega)
    have er : fc₁.F (p - r) = fc₂.F (p - r) := hF _ (by omega)
    have eb : fc₁.F (p + r - 1) = fc₂.F (p + r - 1) := hF _ (by omega)
    have hZ : ZPage fc₁ r p = ZPage fc₂ r p := by unfold ZPage; rw [e0, er, hd]
    have hB : BPage fc₁ r p = BPage fc₂ r p := by unfold BPage; rw [e0, eb, hd]
    refine ⟨hZ, hB, qeq ?_ ?_⟩
    · unfold EPageNum; rw [hZ, e1]
    · unfold EPageDen; rw [hB, e1]
  · intro p a1 a2
    have e0 : fc₁.F p = fc₂.F p := hF p a1
    have e1 : fc₁.F (p - 1) = fc₂.F (p - 1) := hF _ (by omega)
    have hZ : ZInf fc₁ p = ZInf fc₂ p := by unfold ZInf; rw [e0, hd]
    have hB : BInf fc₁ p = BInf fc₂ p := by unfold BInf; rw [e0, hd]
    exact ⟨hZ, hB, einf_iso fc₁ fc₂ p p hd e0 e1⟩
  · have ea : fc₁.F (q - 1) = fc₂.F (q - 1) := hF _ (by omega)
    have eb : fc₁.F (q + 1) = fc₂.F (q + 1) := hF _ (by omega)
    apply qeq
    · unfold HStepNum ZInf; rw [ea, eb, hd]
    · unfold BInf; rw [ea, eb, hd]

theorem ci_lt {q k : ℤ} (h : k < q) : coarsenIndex q k = k := by
  unfold coarsenIndex; rw [if_pos h]

theorem ci_ge {q k : ℤ} (h : ¬ k < q) : coarsenIndex q k = k + 1 := by
  unfold coarsenIndex; rw [if_neg h]

theorem cF {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q k : ℤ) :
    (coarsenAt fc q).F k = fc.F (coarsenIndex q k) := rfl

theorem cd {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) : (coarsenAt fc q).d = fc.d := rfl

theorem part3 (h2 : H2) :
    ∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc : FilteredComplex R C) (q : ℤ),
      (∀ k : ℤ, k < q - 1 → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 k)) ∧
      (∀ k : ℤ, q + 1 < k → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 (k + 1))) ∧
      ∃ (i : CoarsenE1Sub fc q →ₗ[R] EPage (coarsenAt fc q) 1 q)
        (π : EPage (coarsenAt fc q) 1 q →ₗ[R] CoarsenE1Quot fc q),
        IsShortExact i π := by
  intro R _ C _ _ fc q
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact e1_iso _ fc k k (cd fc q) (by rw [cF, ci_lt (by omega)])
      (by rw [cF, ci_lt (by omega)])
  · intro k hk
    exact e1_iso _ fc k (k + 1) (cd fc q) (by rw [cF, ci_ge (by omega)])
      (by rw [cF, ci_ge (by omega)]; congr 1; omega)
  · have hA : ∀ x ∈ fc.F (q - 1), fc.d x ∈ fc.F (q - 1) := fc.d_maps _
    unfold H2 at h2
    have h := h2 R C fc.d (fc.F (q - 1)) (fc.F q) (fc.F (q + 1))
      (fc.mono (by omega)) (fc.mono (by omega)) hA
    have kq : (coarsenAt fc q).F q = fc.F (q + 1) := by rw [cF, ci_ge (by omega)]
    have kq1 : (coarsenAt fc q).F (q - 1) = fc.F (q - 1) := by rw [cF, ci_lt (by omega)]
    have e2 : q + ((2 : ℕ) : ℤ) - 1 = q + 1 := by push_cast; ring
    have e3 : q + 1 - ((2 : ℕ) : ℤ) = q - 1 := by push_cast; ring
    refine ses_transport h (qeq ?_ ?_) (qeq ?_ ?_) (qeq ?_ ?_)
    · unfold CoarsenE1SubNum ZPage; simp only [Nat.cast_one]
    · unfold BPage; rw [e2]
    · unfold EPageNum ZPage; simp only [Nat.cast_one]; rw [kq, kq1, cd]
    · unfold EPageDen BPage
      simp only [Nat.cast_one, add_sub_cancel_right]; rw [kq, kq1, cd]
    · unfold ZPage; rw [e3]
    · unfold ZPage BPage; simp only [Nat.cast_one, add_sub_cancel_right]

theorem smono_add (idx : ℤ → ℤ) (h : StrictMono idx) (k : ℤ) :
    ∀ n : ℕ, idx k + n ≤ idx (k + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := h (show k + (n : ℤ) < k + (n : ℤ) + 1 by omega)
    push_cast
    rw [show k + ((n : ℤ) + 1) = k + n + 1 by ring]
    omega

theorem part4 :
    ∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc K : FilteredComplex R C) (idx : ℤ → ℤ),
      K.d = fc.d →
      StrictMono idx →
      (∀ k : ℤ, K.F k = fc.F (idx k)) →
      ∀ (r : ℕ) (k : ℤ), 1 ≤ r →
        ZPage K r k ≤ ZPage fc r (idx k) ∧
        BPage fc r (idx k) ≤ BPage K r k := by
  intro R _ C _ _ fc K idx hd hm hK r k hr
  have a1 : idx (k - r) ≤ idx k - r := by
    have := smono_add idx hm (k - r) r
    rw [sub_add_cancel] at this
    omega
  have a2 : idx k + r - 1 ≤ idx (k + r - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have := smono_add idx hm k n
    push_cast
    rw [show k + ((n : ℤ) + 1) - 1 = k + n by ring]
    omega
  constructor
  · unfold ZPage; simp only [hK, hd]
    exact inf_le_inf_left _ (Submodule.comap_mono (fc.mono a1))
  · unfold BPage; simp only [hK, hd]
    exact inf_le_inf_left _ (Submodule.map_mono (fc.mono a2))

theorem part5 (h1 : H1) :
    ∀ (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
      (fc : FilteredComplex R C) (q : ℤ),
      (∀ k : ℤ, k < q → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc k)) ∧
      (∀ k : ℤ, q < k → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc (k + 1))) ∧
      ∃ (i : EInf fc q →ₗ[R] EInf (coarsenAt fc q) q)
        (π : EInf (coarsenAt fc q) q →ₗ[R] EInf fc (q + 1)),
        IsShortExact i π := by
  intro R _ C _ _ fc q
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact einf_iso _ fc k k (cd fc q) (by rw [cF, ci_lt (by omega)])
      (by rw [cF, ci_lt (by omega)])
  · intro k hk
    exact einf_iso _ fc k (k + 1) (cd fc q) (by rw [cF, ci_ge (by omega)])
      (by rw [cF, ci_ge (by omega)]; congr 1; omega)
  · unfold H1 at h1
    have h := h1 R C (fc.F (q - 1)) (fc.F q) (fc.F (q + 1)) (LinearMap.ker fc.d)
      (LinearMap.range fc.d) (fc.mono (by omega)) (fc.mono (by omega)) (range_le_ker fc)
    have kq : (coarsenAt fc q).F q = fc.F (q + 1) := by rw [cF, ci_ge (by omega)]
    have kq1 : (coarsenAt fc q).F (q - 1) = fc.F (q - 1) := by rw [cF, ci_lt (by omega)]
    have e : q + 1 - 1 = q := by omega
    refine ses_transport h (qeq rfl rfl) (qeq ?_ ?_) (qeq ?_ ?_)
    · unfold EInfNum ZInf; rw [kq, kq1, cd]
    · unfold EInfDen BInf; rw [kq, kq1, cd]
    · unfold EInfNum ZInf; rw [e]
    · unfold EInfDen BInf; rw [e]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_181221.main := by
  intro h1 h2 h3
  exact ⟨part1 h1, h3, part3 h2, part4, part5 h1⟩

end OMA.R_mo_181221_R1
