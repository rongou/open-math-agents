import OMAStatements.S_mo_444343
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_444343 in
theorem OMA.x190w8_sum_add (c p q : Fin 3 → ℤ) :
    ∑ i : Fin 3, c i * (p i + q i) = ∑ i : Fin 3, c i * p i + ∑ i : Fin 3, c i * q i := by
  simp only [Fin.sum_univ_three]; ring

open OMA.S_mo_444343 in
theorem OMA.x190w8_int_add {A B : Finset (Fin 3 → ℕ)} {p q : Fin 3 → ℕ}
    (hp : InStrictInterior3 A p) (hq : q ∈ B) :
    InStrictInterior3 (minkowskiSum3 A B) (fun i => p i + q i) := by
  obtain ⟨⟨a, ha⟩, h⟩ := hp
  refine ⟨⟨fun i => a i + q i, Finset.mem_image.2 ⟨(a, q), Finset.mem_product.2 ⟨ha, hq⟩, rfl⟩⟩,
    fun c hc => ?_⟩
  obtain ⟨v, hv, hlt⟩ := h c hc
  obtain ⟨w, hw, hmax⟩ := B.exists_max_image (fun w => ∑ i : Fin 3, c i * (w i : ℤ)) ⟨q, hq⟩
  refine ⟨fun i => v i + w i, Finset.mem_image.2 ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, rfl⟩, ?_⟩
  have h1 := hmax q hq
  push_cast
  rw [OMA.x190w8_sum_add, OMA.x190w8_sum_add]
  linarith

open OMA.S_mo_444343 in
theorem OMA.x190w8_int_add' {A B : Finset (Fin 3 → ℕ)} {p q : Fin 3 → ℕ}
    (hp : InStrictInterior3 B p) (hq : q ∈ A) :
    InStrictInterior3 (minkowskiSum3 A B) (fun i => q i + p i) := by
  obtain ⟨⟨a, ha⟩, h⟩ := hp
  refine ⟨⟨fun i => q i + a i, Finset.mem_image.2 ⟨(q, a), Finset.mem_product.2 ⟨hq, ha⟩, rfl⟩⟩,
    fun c hc => ?_⟩
  obtain ⟨v, hv, hlt⟩ := h c hc
  obtain ⟨w, hw, hmax⟩ := A.exists_max_image (fun w => ∑ i : Fin 3, c i * (w i : ℤ)) ⟨q, hq⟩
  refine ⟨fun i => w i + v i, Finset.mem_image.2 ⟨(w, v), Finset.mem_product.2 ⟨hw, hv⟩, rfl⟩, ?_⟩
  have h1 := hmax q hq
  push_cast
  rw [OMA.x190w8_sum_add, OMA.x190w8_sum_add]
  linarith

open OMA.S_mo_444343 in
theorem OMA.x190w8_mem_box {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ}
    (hp : InStrictInterior3 S p) : p ∈ boundingBox3 S := by
  have key : ∀ j : Fin 3, p j ≤ S.sup (fun v => v j) := by
    intro j
    obtain ⟨v, hv, hlt⟩ := hp.2 (fun i => if i = j then 1 else 0) (by fin_cases j <;> simp)
    simp only [Fin.sum_univ_three] at hlt
    have hle : v j ≤ S.sup (fun v => v j) := Finset.le_sup (f := fun v => v j) hv
    fin_cases j <;> simp at hlt hle ⊢ <;> omega
  simp only [boundingBox3, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨((p 0, p 1), p 2), ⟨⟨Nat.lt_succ_of_le (key 0), Nat.lt_succ_of_le (key 1)⟩,
    Nat.lt_succ_of_le (key 2)⟩, ?_⟩
  ext i; fin_cases i <;> rfl

open OMA.S_mo_444343 in
theorem OMA.x190w8_mem_int {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ} :
    p ∈ interiorPoints3 S ↔ InStrictInterior3 S p := by
  simp only [interiorPoints3, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨OMA.x190w8_mem_box h, h⟩⟩

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_poly_eq (K : Type) [Field K] (I : Finset (Fin 3 → ℕ)) :
    polySpace3 K I = restrictSupport K {e : Fin 3 →₀ ℕ | (fun i => e i) ∈ I} := by
  ext h
  rw [mem_restrictSupport_iff]
  exact ⟨fun hh e he => hh e he, fun hh e he => hh he⟩

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_equiv (I : Finset (Fin 3 → ℕ)) :
    Nonempty ({e : Fin 3 →₀ ℕ | (fun i => e i) ∈ I} ≃ (I : Set (Fin 3 → ℕ))) :=
  ⟨{ toFun := fun e => ⟨fun i => e.1 i, e.2⟩
     invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm f.1, by
        show (fun i => (Finsupp.equivFunOnFinite.symm f.1) i) ∈ I
        simpa using f.2⟩
     left_inv := fun e => by ext; simp
     right_inv := fun f => by ext; simp }⟩

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_finrank (K : Type) [Field K] (I : Finset (Fin 3 → ℕ)) :
    Module.finrank K (polySpace3 K I) = I.card := by
  rw [OMA.x190w8_poly_eq]
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  obtain ⟨e⟩ := OMA.x190w8_equiv I
  rw [Nat.card_congr e]
  simp

open OMA.S_mo_444343 MvPolynomial in
instance OMA.x190w8_fd (K : Type) [Field K] (I : Finset (Fin 3 → ℕ)) :
    FiniteDimensional K (polySpace3 K I) := by
  rw [OMA.x190w8_poly_eq]
  obtain ⟨e⟩ := OMA.x190w8_equiv I
  have : Finite {e : Fin 3 →₀ ℕ | (fun i => e i) ∈ I} := Finite.of_equiv _ e.symm
  exact Module.Finite.of_basis (basisRestrictSupport K _)

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_mul_mem (K : Type) [Field K] (f₁ f₂ h : MvPolynomial (Fin 3) K)
    (hh : h ∈ polySpace3 K (interiorPoints3 (newtonSupport3 f₁))) :
    h * f₂ ∈ khovanskiiResSpace K f₁ f₂ := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul h f₂ he)
  have hint : InStrictInterior3 (newtonSupport3 f₁) (fun i => a i) :=
    OMA.x190w8_mem_int.1 (hh a ha)
  have hbB : (fun i => b i) ∈ newtonSupport3 f₂ := Finset.mem_image_of_mem _ hb
  rw [OMA.x190w8_mem_int]
  simpa only [Finsupp.coe_add, Pi.add_apply] using OMA.x190w8_int_add hint hbB

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_mul_mem' (K : Type) [Field K] (f₁ f₂ h : MvPolynomial (Fin 3) K)
    (hh : h ∈ polySpace3 K (interiorPoints3 (newtonSupport3 f₂))) :
    h * f₁ ∈ khovanskiiResSpace K f₁ f₂ := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul h f₁ he)
  have hint : InStrictInterior3 (newtonSupport3 f₂) (fun i => a i) :=
    OMA.x190w8_mem_int.1 (hh a ha)
  have hbA : (fun i => b i) ∈ newtonSupport3 f₁ := Finset.mem_image_of_mem _ hb
  rw [OMA.x190w8_mem_int]
  have := OMA.x190w8_int_add' hint hbA
  simp only [Finsupp.coe_add, Pi.add_apply]
  convert this using 2
  exact add_comm _ _

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_rel_le (K : Type) [Field K] (f₁ f₂ : MvPolynomial (Fin 3) K) :
    khovanskiiRelSubmodule K f₁ f₂ ≤ khovanskiiResSpace K f₁ f₂ := by
  refine sup_le (Submodule.map_le_iff_le_comap.2 fun h hh => ?_)
    (Submodule.map_le_iff_le_comap.2 fun h hh => ?_)
  · simp only [Submodule.mem_comap, LinearMap.mulRight_apply]
    exact OMA.x190w8_mul_mem K f₁ f₂ h hh
  · simp only [Submodule.mem_comap, LinearMap.mulRight_apply]
    exact OMA.x190w8_mul_mem' K f₁ f₂ h hh

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_deg (K : Type) [Field K] (f₁ c : MvPolynomial (Fin 3) K) (h1 : f₁ ≠ 0)
    (hh : c * f₁ ∈ polySpace3 K (interiorPoints3 (newtonSupport3 f₁))) : c = 0 := by
  by_contra hc
  have hne : c * f₁ ≠ 0 := mul_ne_zero hc h1
  obtain ⟨e, he, hdeg⟩ := Finset.exists_mem_eq_sup (c * f₁).support
    (Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])) (fun s => s.sum fun _ e => e)
  have htd : totalDegree (c * f₁) = totalDegree c + totalDegree f₁ :=
    totalDegree_mul_of_isDomain hc h1
  have hint := OMA.x190w8_mem_int.1 (hh e he)
  obtain ⟨v, hv, hlt⟩ := hint.2 (fun _ => 1) (by simp)
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hv
  have hle := le_totalDegree he'
  have hdeg' : totalDegree (c * f₁) = e.sum fun _ e => e := hdeg
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)] at hle hdeg'
  simp only [Fin.sum_univ_three, one_mul] at hlt hle hdeg'
  omega

open OMA.S_mo_444343 MvPolynomial in
theorem OMA.x190w8_part1 (K : Type) [Field K] (f₁ f₂ : MvPolynomial (Fin 3) K)
    (h1 : f₁ ≠ 0) (_h2 : f₂ ≠ 0)
    (hsyz : ∀ q₁ q₂ : MvPolynomial (Fin 3) K, q₂ * f₂ + q₁ * f₁ = 0 →
        ∃ c : MvPolynomial (Fin 3) K, q₂ = c * f₁ ∧ q₁ = -(c * f₂)) :
      khovanskiiRelSubmodule K f₁ f₂ ≤ khovanskiiResSpace K f₁ f₂ ∧
      (interiorPoints3 (newtonSupport3 f₁)).card + (interiorPoints3 (newtonSupport3 f₂)).card ≤
        (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card ∧
      Module.finrank K
        (khovanskiiResSpace K f₁ f₂ ⧸
          (khovanskiiRelSubmodule K f₁ f₂).comap (khovanskiiResSpace K f₁ f₂).subtype) =
        (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card -
        (interiorPoints3 (newtonSupport3 f₁)).card -
        (interiorPoints3 (newtonSupport3 f₂)).card := by
  have hle := OMA.x190w8_rel_le K f₁ f₂
  set V1 := polySpace3 K (interiorPoints3 (newtonSupport3 f₁)) with hV1
  set V2 := polySpace3 K (interiorPoints3 (newtonSupport3 f₂)) with hV2
  let Φ : (V1 × V2) →ₗ[K] MvPolynomial (Fin 3) K :=
    (LinearMap.mulRight K f₂ ∘ₗ V1.subtype).coprod (LinearMap.mulRight K f₁ ∘ₗ V2.subtype)
  have hrange : LinearMap.range Φ = khovanskiiRelSubmodule K f₁ f₂ := by
    simp only [Φ, LinearMap.range_coprod, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, k⟩ hz
    have hz' : h.1 * f₂ + k.1 * f₁ = 0 := hz
    obtain ⟨c, hc1, hc2⟩ := hsyz k.1 h.1 hz'
    have hc : c = 0 := OMA.x190w8_deg K f₁ c h1 (hc1 ▸ h.2)
    subst hc
    simp only [zero_mul, neg_zero] at hc1 hc2
    ext <;> simp [hc1, hc2]
  have hfr : Module.finrank K (khovanskiiRelSubmodule K f₁ f₂) =
      (interiorPoints3 (newtonSupport3 f₁)).card + (interiorPoints3 (newtonSupport3 f₂)).card := by
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
      OMA.x190w8_finrank, OMA.x190w8_finrank]
  have hres : Module.finrank K (khovanskiiResSpace K f₁ f₂) =
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card :=
    OMA.x190w8_finrank K _
  have : FiniteDimensional K (khovanskiiResSpace K f₁ f₂) := OMA.x190w8_fd K _
  refine ⟨hle, ?_, ?_⟩
  · rw [← hfr, ← hres]; exact Submodule.finrank_mono hle
  · have hq := Submodule.finrank_quotient_add_finrank
      ((khovanskiiRelSubmodule K f₁ f₂).comap (khovanskiiResSpace K f₁ f₂).subtype)
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle), hfr, hres] at hq
    omega

def OMA.x190w8_A1 (D : ℕ) : Finset ℕ := (Finset.range D).filter (fun z => 1 ≤ z)

def OMA.x190w8_A2 (D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range D ×ˢ Finset.range D).filter (fun t => 1 ≤ t.1 ∧ 1 ≤ t.2 ∧ t.1 + t.2 < D)

def OMA.x190w8_A3 (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range D ×ˢ (Finset.range D ×ˢ Finset.range D)).filter
    (fun t => 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 < D)

theorem OMA.x190w8_A1_card (n : ℕ) : (OMA.x190w8_A1 (n + 1)).card = n := by
  have : OMA.x190w8_A1 (n + 1) = Finset.Icc 1 n := by
    ext z; simp [OMA.x190w8_A1]; omega
  rw [this, Nat.card_Icc]; omega

theorem OMA.x190w8_A2_succ (D : ℕ) : OMA.x190w8_A2 (D + 1) =
    (OMA.x190w8_A2 D).image (fun t => (t.1 + 1, t.2)) ∪ (OMA.x190w8_A1 D).image (fun z => (1, z)) := by
  ext ⟨y, z⟩
  simp only [OMA.x190w8_A2, OMA.x190w8_A1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    by_cases hy : y = 1
    · right; exact ⟨z, ⟨by omega, h4⟩, hy.symm, rfl⟩
    · left; exact ⟨y - 1, z, ⟨⟨by omega, by omega⟩, by omega, h4, by omega⟩, by omega, rfl⟩
  · rintro (⟨a, b, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl, rfl⟩ | ⟨w, ⟨h1, h2⟩, rfl, rfl⟩) <;> omega

theorem OMA.x190w8_A3_succ (D : ℕ) : OMA.x190w8_A3 (D + 1) =
    (OMA.x190w8_A3 D).image (fun t => (t.1 + 1, t.2)) ∪ (OMA.x190w8_A2 D).image (fun u => (1, u)) := by
  ext ⟨x, y, z⟩
  simp only [OMA.x190w8_A3, OMA.x190w8_A2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    by_cases hx : x = 1
    · right; exact ⟨y, z, ⟨⟨by omega, by omega⟩, h5, h6, by omega⟩, hx.symm, rfl, rfl⟩
    · left; exact ⟨x - 1, y, z, ⟨⟨by omega, by omega, by omega⟩, by omega, h5, h6, by omega⟩,
        by omega, rfl, rfl⟩
  · rintro (⟨a, b, c, ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩, rfl, rfl, rfl⟩ |
      ⟨b, c, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl, rfl, rfl⟩) <;> omega

theorem OMA.x190w8_A23_card (n : ℕ) :
    (OMA.x190w8_A2 (n + 1)).card = n.choose 2 ∧ (OMA.x190w8_A3 (n + 1)).card = n.choose 3 := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    have d2 : Disjoint ((OMA.x190w8_A2 (n + 1)).image (fun t => (t.1 + 1, t.2)))
        ((OMA.x190w8_A1 (n + 1)).image (fun z => (1, z))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image, OMA.x190w8_A2, Finset.mem_filter] at ha hb
      obtain ⟨t, ⟨-, h1, -⟩, rfl⟩ := ha
      obtain ⟨z, -, hz⟩ := hb
      simp only [Prod.mk.injEq] at hz; omega
    have d3 : Disjoint ((OMA.x190w8_A3 (n + 1)).image (fun t => (t.1 + 1, t.2)))
        ((OMA.x190w8_A2 (n + 1)).image (fun u => (1, u))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image, OMA.x190w8_A3, Finset.mem_filter] at ha hb
      obtain ⟨t, ⟨-, h1, -⟩, rfl⟩ := ha
      obtain ⟨z, -, hz⟩ := hb
      simp only [Prod.mk.injEq] at hz; omega
    have i1 : Function.Injective (fun t : ℕ × ℕ => (t.1 + 1, t.2)) := by
      intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
    have i2 : Function.Injective (fun z : ℕ => ((1 : ℕ), z)) := by
      intro a b h; simp only [Prod.mk.injEq] at h; exact h.2
    have i3 : Function.Injective (fun t : ℕ × ℕ × ℕ => (t.1 + 1, t.2)) := by
      intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
    have i4 : Function.Injective (fun u : ℕ × ℕ => ((1 : ℕ), u)) := by
      intro a b h; simp only [Prod.mk.injEq] at h; exact h.2
    rw [OMA.x190w8_A2_succ, OMA.x190w8_A3_succ, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d3, Finset.card_image_of_injective _ i1,
      Finset.card_image_of_injective _ i2, Finset.card_image_of_injective _ i3,
      Finset.card_image_of_injective _ i4, ih.1, ih.2, OMA.x190w8_A1_card,
      Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_one_right]
    constructor <;> ring

theorem OMA.x190w8_choose (n : ℕ) :
    (n.choose 2 : ℤ) * 2 = n * (n - 1) ∧ (n.choose 3 : ℤ) * 6 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_one_right]
    push_cast
    constructor
    · linear_combination ih.1
    · linear_combination ih.2 + 3 * ih.1

theorem OMA.x190w8_genus (d₁ d₂ : ℕ) (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) :
    2 * (Nat.choose (d₁ + d₂ - 1) 3 - Nat.choose (d₁ - 1) 3 - Nat.choose (d₂ - 1) 3) =
      d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂ := by
  obtain ⟨a, rfl⟩ : ∃ a, d₁ = a + 1 := ⟨d₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d₂ = b + 1 := ⟨d₂ - 1, by omega⟩
  have e1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  simp only [e1, Nat.add_sub_cancel]
  have hX := (OMA.x190w8_choose (a + b + 1)).2
  have hY := (OMA.x190w8_choose a).2
  have hZ := (OMA.x190w8_choose b).2
  push_cast at hX
  have hpos : (0 : ℤ) ≤ (a + 1) * (b + 1) * (a + b - 2) + 2 := by
    rcases Nat.lt_or_ge (a + b) 2 with h | h
    · have ha : a ≤ 1 := by omega
      have hb : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;> norm_num <;> omega
    · have : (2 : ℤ) ≤ a + b := by exact_mod_cast h
      positivity
  have hle : Nat.choose a 3 + Nat.choose b 3 ≤ Nat.choose (a + b + 1) 3 := by
    have : ((Nat.choose a 3 + Nat.choose b 3 : ℕ) : ℤ) ≤ (Nat.choose (a + b + 1) 3 : ℤ) := by
      push_cast; nlinarith
    exact_mod_cast this
  have hle2 : 4 * (a + 1) * (b + 1) ≤ (a + 1) * (b + 1) * (a + 1 + (b + 1)) + 2 := by
    have : ((4 * (a + 1) * (b + 1) : ℕ) : ℤ) ≤ (((a + 1) * (b + 1) * (a + 1 + (b + 1)) + 2 : ℕ) : ℤ) := by
      push_cast; nlinarith
    exact_mod_cast this
  zify [hle, hle2, Nat.sub_sub, show Nat.choose a 3 + Nat.choose b 3 ≤ Nat.choose (a + b + 1) 3 from hle]
  nlinarith

open OMA.S_mo_444343 in
theorem OMA.x190w8_simplex (S : Finset (Fin 3 → ℕ)) (D : ℕ)
    (h0 : ![0, 0, 0] ∈ S) (hx : ![D, 0, 0] ∈ S) (hy : ![0, D, 0] ∈ S) (hz : ![0, 0, D] ∈ S)
    (hb : ∀ v ∈ S, v 0 + v 1 + v 2 ≤ D) (p : Fin 3 → ℕ) :
    InStrictInterior3 S p ↔ 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ 1 ≤ p 2 ∧ p 0 + p 1 + p 2 < D := by
  constructor
  · intro hp
    have k : ∀ j : Fin 3, 1 ≤ p j := by
      intro j
      obtain ⟨v, hv, hlt⟩ := hp.2 (fun i => if i = j then -1 else 0) (by fin_cases j <;> simp)
      simp only [Fin.sum_univ_three] at hlt
      fin_cases j <;> simp at hlt ⊢ <;> omega
    obtain ⟨v, hv, hlt⟩ := hp.2 (fun _ => 1) (by simp)
    have := hb v hv
    simp only [Fin.sum_univ_three, one_mul] at hlt
    exact ⟨k 0, k 1, k 2, by omega⟩
  · rintro ⟨p0, p1, p2, ps⟩
    refine ⟨⟨_, h0⟩, fun c hc => ?_⟩
    by_contra hne
    push Not at hne
    have e0 := hne _ h0
    have ex := hne _ hx
    have ey := hne _ hy
    have ez := hne _ hz
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, mul_zero,
      add_zero, zero_add] at e0 ex ey ez
    set X := c 0 * (p 0 : ℤ) + c 1 * (p 1 : ℤ) + c 2 * (p 2 : ℤ) with hX
    have q0 : (1 : ℤ) ≤ p 0 := by exact_mod_cast p0
    have q1 : (1 : ℤ) ≤ p 1 := by exact_mod_cast p1
    have q2 : (1 : ℤ) ≤ p 2 := by exact_mod_cast p2
    have qs : (p 0 : ℤ) + p 1 + p 2 + 1 ≤ D := by exact_mod_cast ps
    have m0 := mul_nonneg (show (0 : ℤ) ≤ p 0 by linarith) (sub_nonneg.2 ex)
    have m1 := mul_nonneg (show (0 : ℤ) ≤ p 1 by linarith) (sub_nonneg.2 ey)
    have m2 := mul_nonneg (show (0 : ℤ) ≤ p 2 by linarith) (sub_nonneg.2 ez)
    have hX0 : X = 0 := by nlinarith
    have c0 : c 0 ≤ 0 := by nlinarith
    have c1 : c 1 ≤ 0 := by nlinarith
    have c2 : c 2 ≤ 0 := by nlinarith
    have d0 : c 0 = 0 := by nlinarith
    have d1 : c 1 = 0 := by nlinarith
    have d2 : c 2 = 0 := by nlinarith
    rcases hc with h | h | h <;> contradiction

def OMA.x190w8_toF (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![t.1, t.2.1, t.2.2]

theorem OMA.x190w8_toF_inj : Function.Injective OMA.x190w8_toF := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [OMA.x190w8_toF] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

open OMA.S_mo_444343 in
theorem OMA.x190w8_simplex_card (S : Finset (Fin 3 → ℕ)) (D : ℕ)
    (h0 : ![0, 0, 0] ∈ S) (hx : ![D, 0, 0] ∈ S) (hy : ![0, D, 0] ∈ S) (hz : ![0, 0, D] ∈ S)
    (hb : ∀ v ∈ S, v 0 + v 1 + v 2 ≤ D) :
    (interiorPoints3 S).card = (D - 1).choose 3 := by
  have heq : interiorPoints3 S = (OMA.x190w8_A3 D).image OMA.x190w8_toF := by
    ext p
    rw [OMA.x190w8_mem_int, OMA.x190w8_simplex S D h0 hx hy hz hb]
    simp only [Finset.mem_image, OMA.x190w8_A3, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨a, b, c, d⟩
      refine ⟨(p 0, p 1, p 2), ⟨⟨show p 0 < D by omega, show p 1 < D by omega, show p 2 < D by omega⟩, a, b, c, d⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨t, ⟨-, a, b, c, d⟩, rfl⟩
      simp only [OMA.x190w8_toF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      omega
  rw [heq, Finset.card_image_of_injective _ OMA.x190w8_toF_inj]
  rcases D with _ | n
  · rfl
  · exact (OMA.x190w8_A23_card n).2

open OMA.S_mo_444343 in
theorem OMA.x190w8_part4 :
    ((∀ d : ℕ, 1 ≤ d → (interiorPoints3 (simplex3Vertices d)).card = Nat.choose (d - 1) 3) ∧
     (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ →
      (interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card =
        Nat.choose (d₁ + d₂ - 1) 3 ∧
      2 * ((interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card -
           (interiorPoints3 (simplex3Vertices d₁)).card -
           (interiorPoints3 (simplex3Vertices d₂)).card) =
        d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂)) := by
  have hs : ∀ d : ℕ, (interiorPoints3 (simplex3Vertices d)).card = Nat.choose (d - 1) 3 := by
    intro d
    apply OMA.x190w8_simplex_card <;> simp [simplex3Vertices]
  have hm : ∀ d₁ d₂ : ℕ,
      (interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card =
        Nat.choose (d₁ + d₂ - 1) 3 := by
    intro d₁ d₂
    have mem : ∀ a b : Fin 3 → ℕ, a ∈ simplex3Vertices d₁ → b ∈ simplex3Vertices d₂ →
        (fun i => a i + b i) ∈ minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂) :=
      fun a b ha hb => Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩
    have sv : ∀ d : ℕ, ![0, 0, 0] ∈ simplex3Vertices d ∧ ![d, 0, 0] ∈ simplex3Vertices d ∧
        ![0, d, 0] ∈ simplex3Vertices d ∧ ![0, 0, d] ∈ simplex3Vertices d := by
      intro d; simp [simplex3Vertices]
    apply OMA.x190w8_simplex_card
    · convert mem _ _ (sv d₁).1 (sv d₂).1 using 1
      ext i; fin_cases i <;> rfl
    · convert mem _ _ (sv d₁).2.1 (sv d₂).2.1 using 1
      ext i; fin_cases i <;> rfl
    · convert mem _ _ (sv d₁).2.2.1 (sv d₂).2.2.1 using 1
      ext i; fin_cases i <;> rfl
    · convert mem _ _ (sv d₁).2.2.2 (sv d₂).2.2.2 using 1
      ext i; fin_cases i <;> rfl
    · intro v hv
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      simp only [simplex3Vertices, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp <;> omega
  refine ⟨fun d _ => hs d, fun d₁ d₂ h1 h2 => ⟨hm d₁ d₂, ?_⟩⟩
  rw [hm, hs, hs]
  exact OMA.x190w8_genus d₁ d₂ h1 h2

def OMA.x190w8_dotZ (g : ℤ × ℤ × ℤ) (t : ℕ × ℕ × ℕ) : ℤ :=
  g.1 * (t.1 : ℤ) + g.2.1 * (t.2.1 : ℤ) + g.2.2 * (t.2.2 : ℤ)

def OMA.x190w8_wsum : List ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ
  | a :: w, t :: V =>
    (a * t.1 + (OMA.x190w8_wsum w V).1, a * t.2.1 + (OMA.x190w8_wsum w V).2.1,
      a * t.2.2 + (OMA.x190w8_wsum w V).2.2)
  | _, _ => (0, 0, 0)

def OMA.x190w8_det3 (a b c : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def OMA.x190w8_dif (a b : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((a.1 : ℤ) - b.1, (a.2.1 : ℤ) - b.2.1, (a.2.2 : ℤ) - b.2.2)

def OMA.x190w8_detOK : List (ℕ × ℕ × ℕ) → Bool
  | a :: b :: c :: d :: _ =>
    OMA.x190w8_det3 (OMA.x190w8_dif b a) (OMA.x190w8_dif c a) (OMA.x190w8_dif d a) != 0
  | _ => false

def OMA.x190w8_certOK (V : List (ℕ × ℕ × ℕ)) (x : (ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  x.2.length == V.length && x.2.all (fun a => 0 < a) &&
    OMA.x190w8_wsum x.2 V == (x.2.sum * x.1.1, x.2.sum * x.1.2.1, x.2.sum * x.1.2.2)

def OMA.x190w8_boxL (M0 M1 M2 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (M0 + 1)).flatMap fun a => (List.range (M1 + 1)).flatMap fun b =>
    (List.range (M2 + 1)).map fun c => (a, b, c)

def OMA.x190w8_strict (F : List ((ℤ × ℤ × ℤ) × ℤ)) (p : ℕ × ℕ × ℕ) : Bool :=
  F.all fun f => decide (OMA.x190w8_dotZ f.1 p < f.2)

def OMA.x190w8_chk (L V : List (ℕ × ℕ × ℕ)) (F : List ((ℤ × ℤ × ℤ) × ℤ))
    (C : List ((ℕ × ℕ × ℕ) × List ℕ)) (M0 M1 M2 : ℕ) : Bool :=
  F.all (fun f => f.1 != (0, 0, 0)) &&
  L.all (fun t => F.all fun f => decide (OMA.x190w8_dotZ f.1 t ≤ f.2)) &&
  L.all (fun t => decide (t.1 ≤ M0) && decide (t.2.1 ≤ M1) && decide (t.2.2 ≤ M2)) &&
  OMA.x190w8_detOK V && C.all (OMA.x190w8_certOK V) &&
  ((OMA.x190w8_boxL M0 M1 M2).filter (OMA.x190w8_strict F) == C.map Prod.fst) &&
  decide (C.map Prod.fst).Nodup

theorem OMA.x190w8_dot_toF (c : Fin 3 → ℤ) (t : ℕ × ℕ × ℕ) :
    ∑ i : Fin 3, c i * ((OMA.x190w8_toF t i : ℕ) : ℤ) = OMA.x190w8_dotZ (c 0, c 1, c 2) t := by
  simp [Fin.sum_univ_three, OMA.x190w8_toF, OMA.x190w8_dotZ]

theorem OMA.x190w8_toF_eta (v : Fin 3 → ℕ) : OMA.x190w8_toF (v 0, v 1, v 2) = v := by
  ext i; fin_cases i <;> rfl

theorem OMA.x190w8_wsum_dot (g : ℤ × ℤ × ℤ) (a : ℕ) (w : List ℕ) (t : ℕ × ℕ × ℕ)
    (V : List (ℕ × ℕ × ℕ)) :
    OMA.x190w8_dotZ g (OMA.x190w8_wsum (a :: w) (t :: V)) =
      a * OMA.x190w8_dotZ g t + OMA.x190w8_dotZ g (OMA.x190w8_wsum w V) := by
  simp only [OMA.x190w8_wsum, OMA.x190w8_dotZ]; push_cast; ring

theorem OMA.x190w8_wsum_le (g : ℤ × ℤ × ℤ) (D : ℤ) : ∀ (w : List ℕ) (V : List (ℕ × ℕ × ℕ)),
    w.length = V.length → (∀ t ∈ V, OMA.x190w8_dotZ g t ≤ D) →
    OMA.x190w8_dotZ g (OMA.x190w8_wsum w V) ≤ w.sum * D
  | [], [], _, _ => by simp [OMA.x190w8_wsum, OMA.x190w8_dotZ]
  | a :: w, t :: V, hl, hV => by
    rw [OMA.x190w8_wsum_dot]
    have h1 := OMA.x190w8_wsum_le g D w V (by simpa using hl) (fun s hs => hV s (by simp [hs]))
    have h2 := hV t (by simp)
    have h3 : (0 : ℤ) ≤ a := by positivity
    simp only [List.sum_cons, Nat.cast_add]
    nlinarith
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem OMA.x190w8_wsum_eq (g : ℤ × ℤ × ℤ) (D : ℤ) : ∀ (w : List ℕ) (V : List (ℕ × ℕ × ℕ)),
    w.length = V.length → (∀ a ∈ w, 0 < a) → (∀ t ∈ V, OMA.x190w8_dotZ g t ≤ D) →
    OMA.x190w8_dotZ g (OMA.x190w8_wsum w V) = w.sum * D → ∀ t ∈ V, OMA.x190w8_dotZ g t = D
  | [], [], _, _, _, _ => by simp
  | a :: w, t :: V, hl, hw, hV, he => by
    rw [OMA.x190w8_wsum_dot] at he
    have hl' : w.length = V.length := by simpa using hl
    have hV' : ∀ s ∈ V, OMA.x190w8_dotZ g s ≤ D := fun s hs => hV s (by simp [hs])
    have h1 := OMA.x190w8_wsum_le g D w V hl' hV'
    have h2 := hV t (by simp)
    have h3 : (0 : ℤ) < a := by exact_mod_cast hw a (by simp)
    simp only [List.sum_cons, Nat.cast_add] at he
    have e1 : OMA.x190w8_dotZ g t = D := by nlinarith
    have e2 : OMA.x190w8_dotZ g (OMA.x190w8_wsum w V) = w.sum * D := by nlinarith
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact e1
    · exact OMA.x190w8_wsum_eq g D w V hl' (fun b hb => hw b (by simp [hb])) hV' e2 s hs
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

theorem OMA.x190w8_det_zero (g r1 r2 r3 : ℤ × ℤ × ℤ)
    (h1 : g.1 * r1.1 + g.2.1 * r1.2.1 + g.2.2 * r1.2.2 = 0)
    (h2 : g.1 * r2.1 + g.2.1 * r2.2.1 + g.2.2 * r2.2.2 = 0)
    (h3 : g.1 * r3.1 + g.2.1 * r3.2.1 + g.2.2 * r3.2.2 = 0)
    (hd : OMA.x190w8_det3 r1 r2 r3 ≠ 0) : g.1 = 0 ∧ g.2.1 = 0 ∧ g.2.2 = 0 := by
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨a1, a2, a3⟩ := r1
  obtain ⟨b1, b2, b3⟩ := r2
  obtain ⟨c1, c2, c3⟩ := r3
  simp only [OMA.x190w8_det3] at hd h1 h2 h3 ⊢
  have k1 : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * g1 = 0 := by
    linear_combination (b2 * c3 - b3 * c2) * h1 + (c2 * a3 - c3 * a2) * h2 + (a2 * b3 - a3 * b2) * h3
  have k2 : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * g2 = 0 := by
    linear_combination (b3 * c1 - b1 * c3) * h1 + (c3 * a1 - c1 * a3) * h2 + (a3 * b1 - a1 * b3) * h3
  have k3 : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * g3 = 0 := by
    linear_combination (b1 * c2 - b2 * c1) * h1 + (c1 * a2 - c2 * a1) * h2 + (a1 * b2 - a2 * b1) * h3
  exact ⟨(mul_eq_zero.1 k1).resolve_left hd, (mul_eq_zero.1 k2).resolve_left hd,
    (mul_eq_zero.1 k3).resolve_left hd⟩

open OMA.S_mo_444343 in
theorem OMA.x190w8_cert (S : Finset (Fin 3 → ℕ)) (V : List (ℕ × ℕ × ℕ))
    (hV : ∀ t ∈ V, OMA.x190w8_toF t ∈ S) (hdet : OMA.x190w8_detOK V = true)
    (x : (ℕ × ℕ × ℕ) × List ℕ) (hx : OMA.x190w8_certOK V x = true) :
    InStrictInterior3 S (OMA.x190w8_toF x.1) := by
  obtain ⟨a, b, c, d, rest, rfl⟩ : ∃ a b c d rest, V = a :: b :: c :: d :: rest := by
    match V, hdet with
    | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩
  refine ⟨⟨_, hV a (by simp)⟩, fun cc hc => ?_⟩
  by_contra hne
  push Not at hne
  set g : ℤ × ℤ × ℤ := (cc 0, cc 1, cc 2) with hg
  have hle : ∀ t ∈ a :: b :: c :: d :: rest,
      OMA.x190w8_dotZ g t ≤ OMA.x190w8_dotZ g x.1 := by
    intro t ht
    have := hne _ (hV t ht)
    rwa [OMA.x190w8_dot_toF, OMA.x190w8_dot_toF] at this
  simp only [OMA.x190w8_certOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hx
  obtain ⟨⟨hl, hpos⟩, hw⟩ := hx
  have hsum : OMA.x190w8_dotZ g (OMA.x190w8_wsum x.2 (a :: b :: c :: d :: rest)) =
      x.2.sum * OMA.x190w8_dotZ g x.1 := by
    rw [hw]; simp only [OMA.x190w8_dotZ]; push_cast; ring
  have heq := OMA.x190w8_wsum_eq g _ x.2 _ hl hpos hle hsum
  have ea := heq a (by simp)
  have eb := heq b (by simp)
  have ec := heq c (by simp)
  have ed := heq d (by simp)
  simp only [OMA.x190w8_detOK, bne_iff_ne, ne_eq] at hdet
  have key := OMA.x190w8_det_zero g (OMA.x190w8_dif b a) (OMA.x190w8_dif c a)
    (OMA.x190w8_dif d a)
    (by simp only [OMA.x190w8_dif, OMA.x190w8_dotZ] at ea eb ⊢; linarith)
    (by simp only [OMA.x190w8_dif, OMA.x190w8_dotZ] at ea ec ⊢; linarith)
    (by simp only [OMA.x190w8_dif, OMA.x190w8_dotZ] at ea ed ⊢; linarith) hdet
  simp only [hg] at key
  rcases hc with h | h | h
  · exact h key.1
  · exact h key.2.1
  · exact h key.2.2

theorem OMA.x190w8_mem_boxL (M0 M1 M2 : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ OMA.x190w8_boxL M0 M1 M2 ↔ t.1 ≤ M0 ∧ t.2.1 ≤ M1 ∧ t.2.2 ≤ M2 := by
  obtain ⟨a, b, c⟩ := t
  simp only [OMA.x190w8_boxL, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, rfl, rfl, rfl⟩; omega
  · rintro ⟨ha, hb, hc⟩; exact ⟨a, by omega, b, by omega, c, by omega, rfl, rfl, rfl⟩

open OMA.S_mo_444343 in
theorem OMA.x190w8_comp (S : Finset (Fin 3 → ℕ)) (L V : List (ℕ × ℕ × ℕ))
    (F : List ((ℤ × ℤ × ℤ) × ℤ)) (C : List ((ℕ × ℕ × ℕ) × List ℕ)) (M0 M1 M2 : ℕ)
    (hsub : ∀ v ∈ S, (v 0, v 1, v 2) ∈ L) (hV : ∀ t ∈ V, OMA.x190w8_toF t ∈ S)
    (hchk : OMA.x190w8_chk L V F C M0 M1 M2 = true) :
    (interiorPoints3 S).card = C.length := by
  simp only [OMA.x190w8_chk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hF0, hFb⟩, hM⟩, hdet⟩, hC⟩, hT⟩, hnd⟩ := hchk
  have heq : interiorPoints3 S = ((C.map Prod.fst).map OMA.x190w8_toF).toFinset := by
    ext p
    rw [OMA.x190w8_mem_int, List.mem_toFinset, List.mem_map]
    constructor
    · intro hp
      refine ⟨(p 0, p 1, p 2), ?_, OMA.x190w8_toF_eta p⟩
      rw [← hT, List.mem_filter, OMA.x190w8_mem_boxL]
      refine ⟨?_, ?_⟩
      · have k : ∀ j : Fin 3, ∃ v ∈ S, p j < v j := by
          intro j
          obtain ⟨v, hv, hlt⟩ := hp.2 (fun i => if i = j then 1 else 0) (by fin_cases j <;> simp)
          refine ⟨v, hv, ?_⟩
          simp only [Fin.sum_univ_three] at hlt
          fin_cases j <;> simp at hlt ⊢ <;> omega
        obtain ⟨v0, hv0, l0⟩ := k 0
        obtain ⟨v1, hv1, l1⟩ := k 1
        obtain ⟨v2, hv2, l2⟩ := k 2
        have b0 := (hM _ (hsub v0 hv0)).1.1
        have b1 := (hM _ (hsub v1 hv1)).1.2
        have b2 := (hM _ (hsub v2 hv2)).2
        exact ⟨by simp only at b0 ⊢; omega, by simp only at b1 ⊢; omega,
          by simp only at b2 ⊢; omega⟩
      · simp only [OMA.x190w8_strict, List.all_eq_true, decide_eq_true_eq]
        intro f hf
        have hf0 := hF0 f hf
        obtain ⟨⟨f1, f2, f3⟩, M⟩ := f
        obtain ⟨v, hv, hlt⟩ := hp.2 ![f1, f2, f3] (by
          by_contra hcon
          push Not at hcon
          simp at hcon
          exact hf0 (by simp [hcon.1, hcon.2.1, hcon.2.2]))
        have hb := hFb _ (hsub v hv) _ hf
        rw [← OMA.x190w8_toF_eta p, ← OMA.x190w8_toF_eta v, OMA.x190w8_dot_toF,
          OMA.x190w8_dot_toF] at hlt
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hlt
        simp only at hb ⊢
        linarith
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact OMA.x190w8_cert S V hV hdet x (hC x hx)
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_map_iff OMA.x190w8_toF_inj).2 hnd),
    List.length_map, List.length_map]

def OMA.x190w8_LP : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 3), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 4, 1), (2, 0, 0), (2, 0, 1), (2, 0, 3), (2, 2, 1), (4, 0, 1)]

def OMA.x190w8_LQ : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 4, 0), (0, 4, 2), (0, 6, 0), (1, 1, 0), (2, 0, 0), (2, 0, 2), (2, 0, 4), (2, 2, 0), (2, 2, 2), (2, 4, 0), (4, 0, 0), (4, 0, 2), (4, 2, 0), (6, 0, 0)]

def OMA.x190w8_LPQ : List (ℕ × ℕ × ℕ) :=
  OMA.x190w8_LP.flatMap fun a => OMA.x190w8_LQ.map fun b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def OMA.x190w8_VP : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 5), (0, 2, 0), (2, 0, 0), (0, 4, 1), (4, 0, 1)]

def OMA.x190w8_FP : List ((ℤ × ℤ × ℤ) × ℤ) := [((-1, -1, -2), -2), ((-1, 0, 0), 0), ((0, -1, 0), 0), ((1, 1, -2), 2), ((1, 1, 1), 5)]

def OMA.x190w8_CP : List ((ℕ × ℕ × ℕ) × List ℕ) := [((1, 1, 1), [3, 2, 7, 1, 1, 4]), ((1, 1, 2), [3, 5, 1, 1, 4, 4]), ((1, 2, 1), [3, 2, 6, 2, 15, 8]), ((2, 1, 1), [3, 2, 6, 2, 6, 17])]

def OMA.x190w8_VPQ : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 11), (0, 2, 0), (2, 0, 0), (0, 8, 0), (0, 10, 1), (8, 0, 0), (10, 0, 1)]

def OMA.x190w8_FPQ : List ((ℤ × ℤ × ℤ) × ℤ) := [((-1, -1, -2), -2), ((-1, 0, 0), 0), ((0, -1, 0), 0), ((0, 0, -1), 0), ((1, 1, -2), 8), ((1, 1, 1), 11)]

def OMA.x190w8_CPQ : List ((ℕ × ℕ × ℕ) × List ℕ) := [((1, 1, 1), [62, 8, 35, 35, 5, 5, 5, 5]), ((1, 1, 2), [54, 16, 15, 15, 5, 5, 5, 5]), ((1, 1, 3), [42, 28, 15, 15, 5, 5, 5, 5]), ((1, 1, 4), [6, 8, 3, 3, 1, 1, 1, 1]), ((1, 1, 5), [18, 52, 15, 15, 5, 5, 5, 5]), ((1, 1, 6), [6, 64, 15, 15, 5, 5, 5, 5]), ((1, 1, 7), [21, 149, 10, 10, 15, 10, 15, 10]), ((1, 1, 8), [8, 142, 5, 5, 5, 15, 5, 15]), ((1, 2, 1), [33, 37, 300, 20, 20, 20, 30, 20]), ((1, 2, 2), [183, 67, 20, 60, 90, 20, 20, 20]), ((1, 2, 3), [27, 23, 4, 12, 18, 4, 4, 4]), ((1, 2, 4), [87, 163, 20, 60, 90, 20, 20, 20]), ((1, 2, 5), [39, 211, 20, 60, 90, 20, 20, 20]), ((1, 2, 6), [12, 128, 10, 10, 45, 10, 15, 10]), ((1, 2, 7), [8, 122, 5, 5, 5, 35, 5, 15]), ((1, 3, 1), [33, 5, 4, 12, 30, 4, 4, 4]), ((1, 3, 2), [117, 73, 20, 60, 150, 20, 20, 20]), ((1, 3, 3), [69, 121, 20, 60, 150, 20, 20, 20]), ((1, 3, 4), [21, 169, 20, 60, 150, 20, 20, 20]), ((1, 3, 5), [45, 201, 20, 20, 20, 124, 30, 20]), ((1, 3, 6), [8, 102, 5, 5, 5, 55, 5, 15]), ((1, 4, 1), [99, 31, 20, 60, 210, 20, 20, 20]), ((1, 4, 2), [51, 79, 20, 60, 210, 20, 20, 20]), ((1, 4, 3), [15, 27, 5, 15, 5, 43, 5, 5]), ((1, 4, 4), [45, 153, 20, 20, 20, 172, 30, 20]), ((1, 4, 5), [8, 82, 5, 5, 5, 75, 5, 15]), ((1, 5, 1), [33, 37, 20, 60, 270, 20, 20, 20]), ((1, 5, 2), [3, 3, 1, 3, 1, 11, 1, 1]), ((1, 5, 3), [9, 21, 4, 4, 4, 44, 6, 4]), ((1, 5, 4), [8, 62, 5, 5, 5, 95, 5, 15]), ((1, 6, 1), [9, 5, 5, 15, 25, 51, 5, 5]), ((1, 6, 2), [45, 57, 20, 20, 20, 268, 30, 20]), ((1, 6, 3), [8, 42, 5, 5, 5, 115, 5, 15]), ((1, 7, 1), [22, 10, 10, 10, 55, 178, 25, 10]), ((1, 7, 2), [8, 22, 5, 5, 5, 135, 5, 15]), ((1, 8, 1), [14, 10, 10, 10, 25, 426, 55, 10]), ((2, 1, 1), [33, 37, 20, 300, 30, 20, 20, 20]), ((2, 1, 2), [183, 67, 60, 20, 20, 20, 90, 20]), ((2, 1, 3), [27, 23, 12, 4, 4, 4, 18, 4]), ((2, 1, 4), [87, 163, 60, 20, 20, 20, 90, 20]), ((2, 1, 5), [39, 211, 60, 20, 20, 20, 90, 20]), ((2, 1, 6), [12, 128, 10, 10, 15, 10, 45, 10]), ((2, 1, 7), [8, 122, 5, 5, 5, 15, 5, 35]), ((2, 2, 1), [99, 11, 10, 10, 45, 10, 45, 10]), ((2, 2, 2), [15, 7, 2, 2, 9, 2, 9, 2]), ((2, 2, 3), [51, 59, 10, 10, 45, 10, 45, 10]), ((2, 2, 4), [27, 83, 10, 10, 45, 10, 45, 10]), ((2, 2, 5), [27, 207, 20, 20, 90, 20, 20, 76]), ((2, 2, 6), [8, 102, 5, 5, 5, 35, 5, 35]), ((2, 3, 1), [66, 14, 10, 10, 75, 10, 45, 10]), ((2, 3, 2), [42, 38, 10, 10, 75, 10, 45, 10]), ((2, 3, 3), [18, 62, 10, 10, 75, 10, 45, 10]), ((2, 3, 4), [27, 159, 20, 20, 20, 124, 90, 20]), ((2, 3, 5), [8, 82, 5, 5, 5, 55, 5, 35]), ((2, 4, 1), [33, 17, 10, 10, 105, 10, 45, 10]), ((2, 4, 2), [39, 75, 20, 20, 210, 20, 20, 76]), ((2, 4, 3), [27, 111, 20, 20, 20, 172, 90, 20]), ((2, 4, 4), [8, 62, 5, 5, 5, 75, 5, 35]), ((2, 5, 1), [21, 33, 20, 20, 270, 20, 20, 76]), ((2, 5, 2), [27, 63, 20, 20, 20, 220, 90, 20]), ((2, 5, 3), [8, 42, 5, 5, 5, 95, 5, 35]), ((2, 6, 1), [19, 10, 15, 10, 10, 181, 65, 10]), ((2, 6, 2), [8, 22, 5, 5, 5, 115, 5, 35]), ((2, 7, 1), [7, 5, 5, 5, 35, 167, 5, 51]), ((3, 1, 1), [33, 5, 12, 4, 4, 4, 30, 4]), ((3, 1, 2), [117, 73, 60, 20, 20, 20, 150, 20]), ((3, 1, 3), [69, 121, 60, 20, 20, 20, 150, 20]), ((3, 1, 4), [21, 169, 60, 20, 20, 20, 150, 20]), ((3, 1, 5), [45, 201, 20, 20, 30, 20, 20, 124]), ((3, 1, 6), [8, 102, 5, 5, 5, 15, 5, 55]), ((3, 2, 1), [66, 14, 10, 10, 45, 10, 75, 10]), ((3, 2, 2), [42, 38, 10, 10, 45, 10, 75, 10]), ((3, 2, 3), [18, 62, 10, 10, 45, 10, 75, 10]), ((3, 2, 4), [27, 159, 20, 20, 90, 20, 20, 124]), ((3, 2, 5), [8, 82, 5, 5, 5, 35, 5, 55]), ((3, 3, 1), [33, 17, 10, 10, 75, 10, 75, 10]), ((3, 3, 2), [57, 69, 20, 20, 150, 20, 20, 124]), ((3, 3, 3), [12, 26, 5, 5, 5, 31, 5, 31]), ((3, 3, 4), [8, 62, 5, 5, 5, 55, 5, 55]), ((3, 4, 1), [39, 27, 20, 20, 210, 20, 20, 124]), ((3, 4, 2), [12, 14, 5, 5, 5, 43, 5, 31]), ((3, 4, 3), [8, 42, 5, 5, 5, 75, 5, 55]), ((3, 5, 1), [23, 27, 20, 20, 20, 300, 210, 20]), ((3, 5, 2), [8, 22, 5, 5, 5, 95, 5, 55]), ((3, 6, 1), [7, 5, 5, 5, 35, 139, 5, 79]), ((4, 1, 1), [99, 31, 60, 20, 20, 20, 210, 20]), ((4, 1, 2), [51, 79, 60, 20, 20, 20, 210, 20]), ((4, 1, 3), [15, 27, 15, 5, 5, 5, 5, 43]), ((4, 1, 4), [45, 153, 20, 20, 30, 20, 20, 172]), ((4, 1, 5), [8, 82, 5, 5, 5, 15, 5, 75]), ((4, 2, 1), [33, 17, 10, 10, 45, 10, 105, 10]), ((4, 2, 2), [75, 63, 20, 20, 90, 20, 20, 172]), ((4, 2, 3), [27, 111, 20, 20, 90, 20, 20, 172]), ((4, 2, 4), [8, 62, 5, 5, 5, 35, 5, 75]), ((4, 3, 1), [57, 21, 20, 20, 150, 20, 20, 172]), ((4, 3, 2), [12, 14, 5, 5, 5, 31, 5, 43]), ((4, 3, 3), [8, 42, 5, 5, 5, 55, 5, 75]), ((4, 4, 1), [11, 5, 5, 5, 35, 35, 5, 59]), ((4, 4, 2), [8, 22, 5, 5, 5, 75, 5, 75]), ((4, 5, 1), [7, 5, 5, 5, 35, 111, 5, 107]), ((5, 1, 1), [33, 37, 60, 20, 20, 20, 270, 20]), ((5, 1, 2), [3, 3, 3, 1, 1, 1, 1, 11]), ((5, 1, 3), [9, 21, 4, 4, 6, 4, 4, 44]), ((5, 1, 4), [8, 62, 5, 5, 5, 15, 5, 95]), ((5, 2, 1), [21, 33, 20, 20, 20, 76, 270, 20]), ((5, 2, 2), [27, 63, 20, 20, 90, 20, 20, 220]), ((5, 2, 3), [8, 42, 5, 5, 5, 35, 5, 95]), ((5, 3, 1), [23, 27, 20, 20, 210, 20, 20, 300]), ((5, 3, 2), [8, 22, 5, 5, 5, 55, 5, 95]), ((5, 4, 1), [7, 5, 5, 5, 35, 83, 5, 135]), ((6, 1, 1), [9, 5, 15, 5, 5, 5, 25, 51]), ((6, 1, 2), [45, 57, 20, 20, 30, 20, 20, 268]), ((6, 1, 3), [8, 42, 5, 5, 5, 15, 5, 115]), ((6, 2, 1), [27, 15, 25, 15, 95, 15, 15, 273]), ((6, 2, 2), [8, 22, 5, 5, 5, 35, 5, 115]), ((6, 3, 1), [7, 5, 5, 5, 35, 55, 5, 163]), ((7, 1, 1), [22, 10, 10, 10, 25, 10, 55, 178]), ((7, 1, 2), [8, 22, 5, 5, 5, 15, 5, 135]), ((7, 2, 1), [7, 5, 5, 5, 35, 27, 5, 191]), ((8, 1, 1), [14, 10, 10, 10, 55, 10, 25, 426])]

theorem OMA.x190w8_chkP : OMA.x190w8_chk OMA.x190w8_LP OMA.x190w8_VP OMA.x190w8_FP OMA.x190w8_CP 4 4 5 = true := by
  decide +kernel

theorem OMA.x190w8_chkPQ : OMA.x190w8_chk OMA.x190w8_LPQ OMA.x190w8_VPQ OMA.x190w8_FPQ OMA.x190w8_CPQ 10 10 11 = true := by
  decide +kernel

theorem OMA.x190w8_lenP : OMA.x190w8_CP.length = 4 := by decide +kernel

theorem OMA.x190w8_lenPQ : OMA.x190w8_CPQ.length = 120 := by decide +kernel

open OMA.S_mo_444343 in
theorem OMA.x190w8_mem_box2 {S : Finset (Fin 2 → ℕ)} {p : Fin 2 → ℕ}
    (hp : InStrictInterior2 S p) : p ∈ boundingBox2 S := by
  have key : ∀ j : Fin 2, p j ≤ S.sup (fun v => v j) := by
    intro j
    obtain ⟨v, hv, hlt⟩ := hp.2 (fun i => if i = j then 1 else 0) (by fin_cases j <;> simp)
    simp only [Fin.sum_univ_two] at hlt
    have hle : v j ≤ S.sup (fun v => v j) := Finset.le_sup (f := fun v => v j) hv
    fin_cases j <;> simp at hlt hle ⊢ <;> omega
  simp only [boundingBox2, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨(p 0, p 1), ⟨Nat.lt_succ_of_le (key 0), Nat.lt_succ_of_le (key 1)⟩, ?_⟩
  ext i; fin_cases i <;> rfl

open OMA.S_mo_444343 in
theorem OMA.x190w8_mem_int2 {S : Finset (Fin 2 → ℕ)} {p : Fin 2 → ℕ} :
    p ∈ interiorPoints2 S ↔ InStrictInterior2 S p := by
  simp only [interiorPoints2, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨OMA.x190w8_mem_box2 h, h⟩⟩

open OMA.S_mo_444343 in
theorem OMA.x190w8_simplex2 (S : Finset (Fin 2 → ℕ)) (D : ℕ)
    (h0 : ![0, 0] ∈ S) (hx : ![D, 0] ∈ S) (hy : ![0, D] ∈ S)
    (hb : ∀ v ∈ S, v 0 + v 1 ≤ D) (p : Fin 2 → ℕ) :
    InStrictInterior2 S p ↔ 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 + p 1 < D := by
  constructor
  · intro hp
    have k : ∀ j : Fin 2, 1 ≤ p j := by
      intro j
      obtain ⟨v, hv, hlt⟩ := hp.2 (fun i => if i = j then -1 else 0) (by fin_cases j <;> simp)
      simp only [Fin.sum_univ_two] at hlt
      fin_cases j <;> simp at hlt ⊢ <;> omega
    obtain ⟨v, hv, hlt⟩ := hp.2 (fun _ => 1) (by simp)
    have := hb v hv
    simp only [Fin.sum_univ_two, one_mul] at hlt
    exact ⟨k 0, k 1, by omega⟩
  · rintro ⟨p0, p1, ps⟩
    refine ⟨⟨_, h0⟩, fun c hc => ?_⟩
    by_contra hne
    push Not at hne
    have e0 := hne _ h0
    have ex := hne _ hx
    have ey := hne _ hy
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.cast_zero, mul_zero, add_zero, zero_add] at e0 ex ey
    set X := c 0 * (p 0 : ℤ) + c 1 * (p 1 : ℤ) with hX
    have q0 : (1 : ℤ) ≤ p 0 := by exact_mod_cast p0
    have q1 : (1 : ℤ) ≤ p 1 := by exact_mod_cast p1
    have qs : (p 0 : ℤ) + p 1 + 1 ≤ D := by exact_mod_cast ps
    have m0 := mul_nonneg (show (0 : ℤ) ≤ p 0 by linarith) (sub_nonneg.2 ex)
    have m1 := mul_nonneg (show (0 : ℤ) ≤ p 1 by linarith) (sub_nonneg.2 ey)
    have hX0 : X = 0 := by nlinarith
    have c0 : c 0 ≤ 0 := by nlinarith
    have c1 : c 1 ≤ 0 := by nlinarith
    have d0 : c 0 = 0 := by nlinarith
    have d1 : c 1 = 0 := by nlinarith
    rcases hc with h | h <;> contradiction

open OMA.S_mo_444343 in
theorem OMA.x190w8_simplex2_card (S : Finset (Fin 2 → ℕ)) (D : ℕ)
    (h0 : ![0, 0] ∈ S) (hx : ![D, 0] ∈ S) (hy : ![0, D] ∈ S)
    (hb : ∀ v ∈ S, v 0 + v 1 ≤ D) :
    (interiorPoints2 S).card = (D - 1).choose 2 := by
  have heq : interiorPoints2 S = (OMA.x190w8_A2 D).image (fun t => ![t.1, t.2]) := by
    ext p
    rw [OMA.x190w8_mem_int2, OMA.x190w8_simplex2 S D h0 hx hy hb]
    simp only [Finset.mem_image, OMA.x190w8_A2, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨a, b, d⟩
      refine ⟨(p 0, p 1), ⟨⟨show p 0 < D by omega, show p 1 < D by omega⟩, a, b, d⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨t, ⟨-, a, b, d⟩, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      omega
  have inj : Function.Injective (fun t : ℕ × ℕ => ![t.1, t.2]) := by
    intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact Prod.ext h0 h1
  rw [heq, Finset.card_image_of_injective _ inj]
  rcases D with _ | n
  · rfl
  · exact (OMA.x190w8_A23_card n).1

def OMA.x190w8_LPc (m : ℤ) : List ((ℕ × ℕ × ℕ) × ℤ) := [((0, 0, 1), (-3*m^2)), ((0, 0, 3), (6*m + 1)), ((0, 0, 5), (-3)), ((0, 2, 0), (-1)), ((0, 2, 1), (6*m)), ((0, 2, 3), (-6)), ((0, 4, 1), (-3)), ((2, 0, 0), (1)), ((2, 0, 1), (6*m)), ((2, 0, 3), (-6)), ((2, 2, 1), (-6)), ((4, 0, 1), (-3))]

def OMA.x190w8_LQc (m : ℤ) : List ((ℕ × ℕ × ℕ) × ℤ) := [((0, 0, 0), (-m^3)), ((0, 0, 2), (3*m*(m + 1))), ((0, 0, 4), (-3*(m + 1))), ((0, 0, 6), (1)), ((0, 2, 0), (3*m^2)), ((0, 2, 2), (-3*(2*m + 1))), ((0, 2, 4), (3)), ((0, 4, 0), (-3*m)), ((0, 4, 2), (3)), ((0, 6, 0), (1)), ((1, 1, 0), (2)), ((2, 0, 0), (3*m^2)), ((2, 0, 2), (-3*(2*m + 1))), ((2, 0, 4), (3)), ((2, 2, 0), (-6*m)), ((2, 2, 2), (6)), ((2, 4, 0), (3)), ((4, 0, 0), (-3*m)), ((4, 0, 2), (3)), ((4, 2, 0), (3)), ((6, 0, 0), (1))]

noncomputable def OMA.x190w8_mk (t : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (OMA.x190w8_toF t)

noncomputable def OMA.x190w8_polyOf (L : List ((ℕ × ℕ × ℕ) × ℤ)) : MvPolynomial (Fin 3) ℤ :=
  (L.map fun x => MvPolynomial.monomial (OMA.x190w8_mk x.1) x.2).sum

theorem OMA.x190w8_mk_coe (t : ℕ × ℕ × ℕ) : ⇑(OMA.x190w8_mk t) = OMA.x190w8_toF t := by
  simp [OMA.x190w8_mk]

theorem OMA.x190w8_mk_inj {a b : ℕ × ℕ × ℕ} : OMA.x190w8_mk a = OMA.x190w8_mk b ↔ a = b := by
  constructor
  · intro h
    apply OMA.x190w8_toF_inj
    rw [← OMA.x190w8_mk_coe, ← OMA.x190w8_mk_coe, h]
  · rintro rfl; rfl

theorem OMA.x190w8_monomial (a b c : ℕ) (r : ℤ) :
    MvPolynomial.monomial (OMA.x190w8_mk (a, b, c)) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [OMA.x190w8_mk_coe, OMA.x190w8_toF, mul_assoc]

theorem OMA.x190w8_support (L : List ((ℕ × ℕ × ℕ) × ℤ)) :
    ∀ e ∈ (OMA.x190w8_polyOf L).support, ∃ x ∈ L, OMA.x190w8_mk x.1 = e := by
  classical
  induction L with
  | nil => simp [OMA.x190w8_polyOf]
  | cons x L ih =>
    intro e he
    simp only [OMA.x190w8_polyOf, List.map_cons, List.sum_cons] at he
    rcases Finset.mem_union.1 (MvPolynomial.support_add he) with h | h
    · exact ⟨x, by simp, (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h)).symm⟩
    · obtain ⟨y, hy, hye⟩ := ih e h
      exact ⟨y, by simp [hy], hye⟩

theorem OMA.x190w8_coeff (L : List ((ℕ × ℕ × ℕ) × ℤ)) (t : ℕ × ℕ × ℕ) :
    MvPolynomial.coeff (OMA.x190w8_mk t) (OMA.x190w8_polyOf L) =
      (L.map fun x => if x.1 = t then x.2 else 0).sum := by
  classical
  induction L with
  | nil => simp [OMA.x190w8_polyOf]
  | cons x L ih =>
    simp only [OMA.x190w8_polyOf, List.map_cons, List.sum_cons, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial, OMA.x190w8_mk_inj] at ih ⊢
    rw [ih]

open OMA.S_mo_444343 in
theorem OMA.x190w8_ns_sub (L : List ((ℕ × ℕ × ℕ) × ℤ)) :
    ∀ v ∈ newtonSupport3 (OMA.x190w8_polyOf L), (v 0, v 1, v 2) ∈ L.map Prod.fst := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨x, hx, rfl⟩ := OMA.x190w8_support L e he
  rw [List.mem_map]
  refine ⟨x, hx, ?_⟩
  simp [OMA.x190w8_mk_coe, OMA.x190w8_toF]

open OMA.S_mo_444343 in
theorem OMA.x190w8_ns_mem (L : List ((ℕ × ℕ × ℕ) × ℤ)) (t : ℕ × ℕ × ℕ)
    (h : (L.map fun x => if x.1 = t then x.2 else 0).sum ≠ 0) :
    OMA.x190w8_toF t ∈ newtonSupport3 (OMA.x190w8_polyOf L) := by
  rw [← OMA.x190w8_coeff] at h
  refine Finset.mem_image.2 ⟨OMA.x190w8_mk t, MvPolynomial.mem_support_iff.2 h, ?_⟩
  rw [← OMA.x190w8_mk_coe]

open OMA.S_mo_444343 in
theorem OMA.x190w8_eqP (m : ℤ) : questionRealPoly m = OMA.x190w8_polyOf (OMA.x190w8_LPc m) := by
  simp only [questionRealPoly, OMA.x190w8_polyOf, OMA.x190w8_LPc, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, OMA.x190w8_monomial]
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, map_one, map_sub]
  ring

open OMA.S_mo_444343 in
theorem OMA.x190w8_eqQ (m : ℤ) : questionImagPoly m = OMA.x190w8_polyOf (OMA.x190w8_LQc m) := by
  simp only [questionImagPoly, OMA.x190w8_polyOf, OMA.x190w8_LQc, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, OMA.x190w8_monomial]
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, map_one, map_sub]
  ring

def OMA.x190w8_VQ : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (6, 0, 0), (0, 6, 0), (0, 0, 6)]

theorem OMA.x190w8_decomp : ∀ t ∈ OMA.x190w8_VPQ, ∃ a ∈ OMA.x190w8_VP, ∃ b ∈ OMA.x190w8_VQ,
    t = (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by decide +kernel

theorem OMA.x190w8_degP : ∀ t ∈ OMA.x190w8_LP, t.1 + t.2.1 + t.2.2 ≤ 6 := by decide +kernel

theorem OMA.x190w8_degQ : ∀ t ∈ OMA.x190w8_LQ, t.1 + t.2.1 + t.2.2 ≤ 6 := by decide +kernel

open OMA.S_mo_444343 in
theorem OMA.x190w8_part3 : ∀ m : ℤ, m ≠ 0 →
      (interiorPoints2 (questionSlice2DSupport m)).card = 10 ∧
      (interiorPoints3 (newtonSupport3 (questionRealPoly m) ∪
        newtonSupport3 (questionImagPoly m))).card = 10 ∧
      (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card = 4 ∧
      (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 10 ∧
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
        (newtonSupport3 (questionImagPoly m)))).card = 120 ∧
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
        (newtonSupport3 (questionImagPoly m)))).card -
      (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card -
      (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 106 := by
  intro m hm
  simp only [questionSlice2DSupport, OMA.x190w8_eqP, OMA.x190w8_eqQ]
  set SP := newtonSupport3 (OMA.x190w8_polyOf (OMA.x190w8_LPc m)) with hSP
  set SQ := newtonSupport3 (OMA.x190w8_polyOf (OMA.x190w8_LQc m)) with hSQ
  have hPsub : ∀ v ∈ SP, (v 0, v 1, v 2) ∈ OMA.x190w8_LP := OMA.x190w8_ns_sub _
  have hQsub : ∀ v ∈ SQ, (v 0, v 1, v 2) ∈ OMA.x190w8_LQ := OMA.x190w8_ns_sub _
  have hPv : ∀ t ∈ OMA.x190w8_VP, OMA.x190w8_toF t ∈ SP := by
    intro t ht
    apply OMA.x190w8_ns_mem
    simp only [OMA.x190w8_VP, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [OMA.x190w8_LPc, hm]
  have hQv : ∀ t ∈ OMA.x190w8_VQ, OMA.x190w8_toF t ∈ SQ := by
    intro t ht
    apply OMA.x190w8_ns_mem
    simp only [OMA.x190w8_VQ, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [OMA.x190w8_LQc, hm]
  have q0 : ![0, 0, 0] ∈ SQ := hQv (0, 0, 0) (by simp [OMA.x190w8_VQ])
  have q1 : ![6, 0, 0] ∈ SQ := hQv (6, 0, 0) (by simp [OMA.x190w8_VQ])
  have q2 : ![0, 6, 0] ∈ SQ := hQv (0, 6, 0) (by simp [OMA.x190w8_VQ])
  have q3 : ![0, 0, 6] ∈ SQ := hQv (0, 0, 6) (by simp [OMA.x190w8_VQ])
  have bP : ∀ v ∈ SP, v 0 + v 1 + v 2 ≤ 6 := fun v hv => OMA.x190w8_degP _ (hPsub v hv)
  have bQ : ∀ v ∈ SQ, v 0 + v 1 + v 2 ≤ 6 := fun v hv => OMA.x190w8_degQ _ (hQsub v hv)
  have cP : (interiorPoints3 SP).card = 4 := by
    rw [OMA.x190w8_comp SP OMA.x190w8_LP OMA.x190w8_VP OMA.x190w8_FP OMA.x190w8_CP 4 4 5
      hPsub hPv OMA.x190w8_chkP, OMA.x190w8_lenP]
  have cQ : (interiorPoints3 SQ).card = 10 := by
    rw [OMA.x190w8_simplex_card SQ 6 q0 q1 q2 q3 bQ]; rfl
  have cPQ : (interiorPoints3 (minkowskiSum3 SP SQ)).card = 120 := by
    rw [← OMA.x190w8_lenPQ]
    refine OMA.x190w8_comp _ OMA.x190w8_LPQ OMA.x190w8_VPQ OMA.x190w8_FPQ OMA.x190w8_CPQ 10 10 11
      ?_ ?_ OMA.x190w8_chkPQ
    · intro v hv
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      simp only [OMA.x190w8_LPQ, List.mem_flatMap, List.mem_map]
      exact ⟨_, hPsub a ha, _, hQsub b hb, rfl⟩
    · intro t ht
      obtain ⟨a, ha, b, hb, rfl⟩ := OMA.x190w8_decomp t ht
      refine Finset.mem_image.2 ⟨(OMA.x190w8_toF a, OMA.x190w8_toF b),
        Finset.mem_product.2 ⟨hPv a ha, hQv b hb⟩, ?_⟩
      ext i; fin_cases i <;> rfl
  have cU : (interiorPoints3 (SP ∪ SQ)).card = 10 := by
    rw [OMA.x190w8_simplex_card (SP ∪ SQ) 6 (Finset.mem_union_right _ q0)
      (Finset.mem_union_right _ q1) (Finset.mem_union_right _ q2) (Finset.mem_union_right _ q3)
      (fun v hv => (Finset.mem_union.1 hv).elim (bP v) (bQ v))]
    rfl
  have c2 : (interiorPoints2 (((SP ∪ SQ).filter (fun v => v 2 = 0)).image
      (fun v => ![v 0, v 1]))).card = 10 := by
    have mem : ∀ v ∈ SQ, v 2 = 0 →
        ![v 0, v 1] ∈ ((SP ∪ SQ).filter (fun v => v 2 = 0)).image (fun v => ![v 0, v 1]) :=
      fun v hv h2 => Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hv, h2⟩, rfl⟩
    rw [OMA.x190w8_simplex2_card _ 6 (mem _ q0 rfl) (mem _ q1 rfl) (mem _ q2 rfl)]
    · rfl
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hv, -⟩ := Finset.mem_filter.1 hv
      have := (Finset.mem_union.1 hv).elim (bP v) (bQ v)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      omega
  refine ⟨c2, cU, cP, cQ, cPQ, ?_⟩
  rw [cPQ, cP, cQ]

open OMA.S_mo_444343 in
theorem OMA.x190w8_part2 : ∀ m : ℤ,
      let kx : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
      let ky : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
      let kz : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
      let R : MvPolynomial (Fin 3) ℤ := kx ^ 2 + ky ^ 2 + kz ^ 2 - MvPolynomial.C m
      questionRealPoly m = (kx ^ 2 - ky ^ 2) - 3 * R ^ 2 * kz + kz ^ 3 ∧
      questionImagPoly m = 2 * kx * ky + R ^ 3 - 3 * R * kz ^ 2 := by
  intro m
  simp only [questionRealPoly, questionImagPoly]
  constructor <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_444343.main :=
  ⟨fun K _ f₁ f₂ h1 h2 hs => OMA.x190w8_part1 K f₁ f₂ h1 h2 hs, OMA.x190w8_part2,
    OMA.x190w8_part3, OMA.x190w8_part4⟩
