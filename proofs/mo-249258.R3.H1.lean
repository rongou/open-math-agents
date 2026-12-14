import OMAReductions.R_mo_249258_R3

/-!
# Step H1 of reduction R3 for mo-249258

Credit: @bigdegenenergy

A finite 2-group of isometries of a nonempty uniquely geodesic space has a common
fixed point. Properness is not needed.
-/

namespace OMA.P_mo_249258_R3_H1

open OMA.S_mo_249258

/-- Unique geodesics with the length given as a separate variable. -/
lemma ugl {X : Type} [MetricSpace X] (h : UniquelyGeodesic X)
    (x y : X) (r : ℝ) (hr : dist x y = r) (h0 : 0 ≤ r) :
    ∃! γ : Set.Icc (0 : ℝ) r → X,
      Isometry γ ∧ γ ⟨0, le_rfl, h0⟩ = x ∧ γ ⟨r, h0, le_rfl⟩ = y := by
  subst hr
  exact h x y

/-- An involutive isometry has a fixed point (the midpoint). -/
lemma invol_fix {Y : Type} [MetricSpace Y] [Nonempty Y] (hU : UniquelyGeodesic Y)
    (f : Y ≃ᵢ Y) (hf : ∀ y, f (f y) = y) : ∃ y, f y = y := by
  obtain x : Y := Classical.arbitrary Y
  set d := dist x (f x) with hd
  have h0 : 0 ≤ d := dist_nonneg
  obtain ⟨γ, ⟨hγi, hγ0, hγ1⟩, huniq⟩ := ugl hU x (f x) d rfl h0
  let δ : Set.Icc (0 : ℝ) d → Y := fun t =>
    f (γ ⟨d - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩)
  have hδi : Isometry δ := by
    apply Isometry.of_dist_eq
    intro s t
    simp only [δ, f.dist_eq, hγi.dist_eq, Subtype.dist_eq, Real.dist_eq]
    rw [← abs_neg]
    congr 1
    ring
  have hδ0 : δ ⟨0, le_rfl, h0⟩ = x := by
    simp only [δ, sub_zero]
    rw [hγ1, hf]
  have hδ1 : δ ⟨d, h0, le_rfl⟩ = f x := by
    simp only [δ, sub_self]
    rw [hγ0]
  have hδγ : δ = γ := huniq δ ⟨hδi, hδ0, hδ1⟩
  refine ⟨γ ⟨d / 2, by linarith, by linarith⟩, ?_⟩
  have := congrFun hδγ ⟨d / 2, by linarith, by linarith⟩
  simp only [δ] at this
  have e : (⟨d - d / 2, by linarith, by linarith⟩ : Set.Icc (0 : ℝ) d) =
      ⟨d / 2, by linarith, by linarith⟩ := Subtype.ext (by ring)
  rw [e] at this
  exact this

/-- The fixed set of an isometry, if nonempty, is uniquely geodesic. -/
lemma fix_ug {Y : Type} [MetricSpace Y] (hU : UniquelyGeodesic Y) (f : Y ≃ᵢ Y) :
    UniquelyGeodesic {y : Y // f y = y} := by
  intro p q
  obtain ⟨γ, ⟨hγi, hγ0, hγ1⟩, huniq⟩ :=
    ugl hU p.1 q.1 (dist p q) rfl dist_nonneg
  have hfγ : (fun t => f (γ t)) = γ :=
    huniq _ ⟨f.isometry.comp hγi, by simp [hγ0, p.2], by simp [hγ1, q.2]⟩
  have hmem : ∀ t, f (γ t) = γ t := fun t => congrFun hfγ t
  refine ⟨fun t => ⟨γ t, hmem t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Isometry.of_dist_eq
    intro s t
    rw [Subtype.dist_eq]
    exact hγi.dist_eq s t
  · exact Subtype.ext hγ0
  · exact Subtype.ext hγ1
  · rintro δ ⟨hδi, hδ0, hδ1⟩
    have h := huniq (fun t => (δ t).1)
      ⟨by
        apply Isometry.of_dist_eq
        intro s t
        rw [← Subtype.dist_eq]
        exact hδi.dist_eq s t,
       by simp only [hδ0], by simp only [hδ1]⟩
    funext t
    exact Subtype.ext (congrFun h t)

theorem key : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n → IsPGroup 2 G →
    ∀ (Y : Type) [MetricSpace Y] [Nonempty Y], UniquelyGeodesic Y →
      ∀ ρ : G →* (Y ≃ᵢ Y), ∃ y, ∀ g, ρ g y = y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hp Y _ _ hU ρ
  rcases subsingleton_or_nontrivial G with hs | hnt
  · refine ⟨Classical.arbitrary Y, fun g => ?_⟩
    rw [Subsingleton.elim g 1, map_one]
    rfl
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI := hp.center_nontrivial
    have hpc : IsPGroup 2 (Subgroup.center G) := hp.to_subgroup _
    obtain ⟨k, hk, hck⟩ := hpc.nontrivial_iff_card.mp inferInstance
    have hdvd : 2 ∣ Nat.card (Subgroup.center G) := by
      rw [hck]
      exact dvd_pow_self 2 (by omega)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    set σ : G := (z : G) with hσdef
    have hσc : ∀ g : G, g * σ = σ * g := fun g =>
      (Subgroup.mem_center_iff.mp z.2 g)
    have hσo : orderOf σ = 2 := by
      rw [hσdef, Subgroup.orderOf_coe]
      exact hz
    have hσ2 : σ * σ = 1 := by
      rw [← pow_two, ← hσo]
      exact pow_orderOf_eq_one σ
    have hσ1 : σ ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hσo
      omega
    -- the fixed set of σ
    let F := {y : Y // ρ σ y = y}
    have hmemF : ∀ (g : G) (y : F), ρ σ (ρ g y.1) = ρ g y.1 := by
      intro g y
      rw [← IsometryEquiv.mul_apply, ← map_mul, ← hσc, map_mul,
        IsometryEquiv.mul_apply, y.2]
    have hinv : ∀ y, ρ σ (ρ σ y) = y := by
      intro y
      rw [← IsometryEquiv.mul_apply, ← map_mul, hσ2, map_one]
      rfl
    haveI : Nonempty F := by
      obtain ⟨y, hy⟩ := invol_fix hU (ρ σ) hinv
      exact ⟨⟨y, hy⟩⟩
    have hUF : UniquelyGeodesic F := fix_ug hU (ρ σ)
    let res : G → (F ≃ᵢ F) := fun g =>
      { toFun := fun y => ⟨ρ g y.1, hmemF g y⟩
        invFun := fun y => ⟨ρ g⁻¹ y.1, hmemF g⁻¹ y⟩
        left_inv := by
          intro y
          apply Subtype.ext
          show ρ g⁻¹ (ρ g y.1) = y.1
          rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
        right_inv := by
          intro y
          apply Subtype.ext
          show ρ g (ρ g⁻¹ y.1) = y.1
          rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
        isometry_toFun := by
          apply Isometry.of_dist_eq
          intro s t
          show dist (ρ g s.1) (ρ g t.1) = dist s.1 t.1
          exact (ρ g).dist_eq _ _ }
    have hres : ∀ g y, (res g y).1 = ρ g y.1 := fun _ _ => rfl
    let ρ' : G →* (F ≃ᵢ F) :=
      { toFun := res
        map_one' := by
          ext y
          rw [hres, map_one]
          rfl
        map_mul' := by
          intro g h
          ext y
          rw [hres, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hres, hres] }
    have hρ' : ∀ g y, (ρ' g y).1 = ρ g y.1 := fun _ _ => rfl
    haveI : Finite ρ'.range :=
      Finite.of_surjective ρ'.rangeRestrict ρ'.rangeRestrict_surjective
    have hpH : IsPGroup 2 ρ'.range := hp.of_surjective _ ρ'.rangeRestrict_surjective
    have hlt : Nat.card ρ'.range < n := by
      haveI := Fintype.ofFinite G
      haveI := Fintype.ofFinite ρ'.range
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_surjective_not_injective _ ρ'.rangeRestrict_surjective
      intro hinj
      apply hσ1
      apply hinj
      rw [map_one]
      apply Subtype.ext
      ext y
      show (ρ' σ y).1 = y.1
      rw [hρ']
      exact y.2
    obtain ⟨y, hy⟩ := ih _ hlt ρ'.range rfl hpH F hUF ρ'.range.subtype
    refine ⟨y.1, fun g => ?_⟩
    have := congrArg Subtype.val (hy ⟨ρ' g, g, rfl⟩)
    exact this

end OMA.P_mo_249258_R3_H1

theorem OMA.solution : OMA.R_mo_249258_R3.H1 := by
  intro S _ _ K hK hp hU
  haveI := hK
  obtain ⟨y, hy⟩ :=
    OMA.P_mo_249258_R3_H1.key (Nat.card K) K rfl hp S hU K.subtype
  exact ⟨y, fun g hg => hy ⟨g, hg⟩⟩
