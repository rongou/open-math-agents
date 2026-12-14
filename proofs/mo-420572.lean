import OMAStatements.S_mo_420572

open OMA.S_mo_420572
open scoped Pointwise

namespace OMA.P_mo_420572

section ConductorExact

variable {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B) (I : Ideal B)

private def incl : A →+* B := Subring.inclusion hAB

private def IA : Ideal A := I.comap (incl hAB)

private def mkIA_to_BI : A ⧸ IA hAB I →+* B ⧸ I :=
  Ideal.Quotient.lift (IA hAB I) ((Ideal.Quotient.mk I).comp (incl hAB))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

private def J_sub (u : (B ⧸ I)ˣ) : Submodule A K where
  carrier := {x : K | ∃ b : B, x = b.1 ∧ ∃ a : A,
    Ideal.Quotient.mk I b = Ideal.Quotient.mk I (incl hAB a) * u.1}
  add_mem' := by
    rintro x y ⟨b₁, rfl, a₁, h₁⟩ ⟨b₂, rfl, a₂, h₂⟩
    refine ⟨b₁ + b₂, rfl, a₁ + a₂, ?_⟩
    rw [map_add, h₁, h₂, map_add, map_add, add_mul]
  zero_mem' := ⟨0, rfl, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨b, rfl, a, h⟩
    refine ⟨incl hAB c * b, rfl, c * a, ?_⟩
    rw [map_mul, h, map_mul, map_mul, mul_assoc]

private lemma mem_J_sub_of_mem_I (u : (B ⧸ I)ˣ) {i : B} (hi : i ∈ I) :
    i.1 ∈ J_sub hAB I u := by
  refine ⟨i, rfl, 0, ?_⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi]
  simp

private lemma J_sub_one (hI : ∀ b ∈ I, b.1 ∈ A) :
    J_sub hAB I 1 = (1 : Submodule A K) := by
  apply le_antisymm
  · rintro x ⟨b, rfl, a, h⟩
    rw [Submodule.mem_one]
    have hdiff : b - incl hAB a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h]
      simp
    have hmem : (b - incl hAB a).1 ∈ A := hI _ hdiff
    have hbA : b.1 ∈ A := by
      have heq : b.1 = a.1 + (b - incl hAB a).1 := by
        change b.1 = a.1 + (b.1 - a.1)
        ring
      rw [heq]
      exact A.add_mem a.2 hmem
    exact ⟨⟨b.1, hbA⟩, rfl⟩
  · intro x hx
    rw [Submodule.mem_one] at hx
    rcases hx with ⟨a, rfl⟩
    exact ⟨incl hAB a, rfl, a, by simp⟩

private lemma J_sub_mul (u v : (B ⧸ I)ˣ) :
    J_sub hAB I u * J_sub hAB I v = J_sub hAB I (u * v) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro x ⟨b₁, rfl, a₁, h₁⟩ y ⟨b₂, rfl, a₂, h₂⟩
    refine ⟨b₁ * b₂, rfl, a₁ * a₂, ?_⟩
    rw [map_mul, h₁, h₂, map_mul, map_mul]
    change Ideal.Quotient.mk I (incl hAB a₁) * u.1 * (Ideal.Quotient.mk I (incl hAB a₂) * v.1) =
      Ideal.Quotient.mk I (incl hAB a₁) * Ideal.Quotient.mk I (incl hAB a₂) * (u.1 * v.1)
    ring
  · rintro z ⟨b₃, rfl, a₃, h₃⟩
    rcases Ideal.Quotient.mk_surjective u.1 with ⟨b₁, hb₁⟩
    rcases Ideal.Quotient.mk_surjective u.inv with ⟨c₁, hc₁⟩
    rcases Ideal.Quotient.mk_surjective v.1 with ⟨b₂, hb₂⟩
    have h1 : 1 - b₁ * c₁ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hb₁, hc₁]
      simp
    have hb₁_mem : b₁.1 ∈ J_sub hAB I u := ⟨b₁, rfl, 1, by simp [hb₁]⟩
    have hb₂_mem : b₂.1 ∈ J_sub hAB I v := ⟨b₂, rfl, 1, by simp [hb₂]⟩
    have hi_mem : ∀ i ∈ I, i.1 ∈ J_sub hAB I u * J_sub hAB I v := by
      intro i hi
      have heq : i.1 = b₁.1 * (i * c₁).1 + i.1 * (1 - b₁ * c₁).1 := by
        change i.1 = b₁.1 * (i.1 * c₁.1) + i.1 * (1 - b₁.1 * c₁.1)
        ring
      rw [heq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mul_mem_mul hb₁_mem
          (mem_J_sub_of_mem_I hAB I v (I.mul_mem_right c₁ hi))
      · exact Submodule.mul_mem_mul (mem_J_sub_of_mem_I hAB I u hi)
          (mem_J_sub_of_mem_I hAB I v h1)
    have hdiff : b₃ - incl hAB a₃ * b₁ * b₂ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h₃, map_mul, map_mul, hb₁, hb₂]
      change Ideal.Quotient.mk I (incl hAB a₃) * (u.1 * v.1) -
        Ideal.Quotient.mk I (incl hAB a₃) * u.1 * v.1 = 0
      ring
    have heq : b₃.1 = (a₃ • b₁.1) * b₂.1 + (b₃ - incl hAB a₃ * b₁ * b₂).1 := by
      change b₃.1 = (a₃.1 * b₁.1) * b₂.1 + (b₃.1 - a₃.1 * b₁.1 * b₂.1)
      ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mul_mem_mul (Submodule.smul_mem _ a₃ hb₁_mem) hb₂_mem)
      (hi_mem _ hdiff)

private def J_unit (hI : ∀ b ∈ I, b.1 ∈ A) : (B ⧸ I)ˣ →* (Submodule A K)ˣ where
  toFun u :=
    { val := J_sub hAB I u
      inv := J_sub hAB I u⁻¹
      val_inv := by rw [J_sub_mul, mul_inv_cancel, J_sub_one hAB I hI]
      inv_val := by rw [J_sub_mul, inv_mul_cancel, J_sub_one hAB I hI] }
  map_one' := by
    apply Units.ext
    exact J_sub_one hAB I hI
  map_mul' u v := by
    apply Units.ext
    exact (J_sub_mul hAB I u v).symm

private lemma extUnit_J_unit (hI : ∀ b ∈ I, b.1 ∈ A) (u : (B ⧸ I)ˣ) :
    extUnit hAB (J_unit hAB I hI u) = 1 := by
  apply Units.ext
  change Submodule.span B (J_sub hAB I u : Set K) = 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨b, rfl, _, _⟩
    rw [SetLike.mem_coe, Submodule.mem_one]
    exact ⟨b, rfl⟩
  · rw [Submodule.one_eq_span, Submodule.span_le]
    rintro _ rfl
    rcases Ideal.Quotient.mk_surjective u.1 with ⟨b, hb⟩
    rcases Ideal.Quotient.mk_surjective u.inv with ⟨c, hc⟩
    have h1 : 1 - b * c ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hb, hc]
      simp
    have hb_mem : b.1 ∈ J_sub hAB I u := ⟨b, rfl, 1, by simp [hb]⟩
    have h1_mem : (1 - b * c).1 ∈ J_sub hAB I u := mem_J_sub_of_mem_I hAB I u h1
    have heq : (1 : K) = c • b.1 + (1 - b * c).1 := by
      change (1 : K) = c.1 * b.1 + (1 - b.1 * c.1)
      ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c (Submodule.subset_span hb_mem))
      (Submodule.subset_span h1_mem)

private def conductorMap (hI : ∀ b ∈ I, b.1 ∈ A) :
    (B ⧸ I)ˣ →* (picPullback hAB).ker where
  toFun u := ⟨QuotientGroup.mk (J_unit hAB I hI u), by
    change picPullback hAB (QuotientGroup.mk (J_unit hAB I hI u)) = 1
    change QuotientGroup.mk (extUnit hAB (J_unit hAB I hI u)) = 1
    rw [extUnit_J_unit hAB I hI u]
    rfl⟩
  map_one' := by
    apply Subtype.ext
    change QuotientGroup.mk (J_unit hAB I hI 1) = 1
    rw [map_one]
    rfl
  map_mul' u v := by
    apply Subtype.ext
    change QuotientGroup.mk (J_unit hAB I hI (u * v)) =
      QuotientGroup.mk (J_unit hAB I hI u) * QuotientGroup.mk (J_unit hAB I hI v)
    rw [map_mul]
    rfl

private lemma conductorMap_ker (hI : ∀ b ∈ I, b.1 ∈ A) :
    (conductorMap hAB I hI).ker = conductorSubgroup hAB I := by
  ext u
  rw [MonoidHom.mem_ker]
  have hiff : conductorMap hAB I hI u = 1 ↔ J_unit hAB I hI u ∈ prinFrac A := by
    constructor
    · intro h
      have hq : (QuotientGroup.mk (J_unit hAB I hI u) : Pic A) = 1 := congrArg Subtype.val h
      exact (QuotientGroup.eq_one_iff _).mp hq
    · intro h
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff _).mpr h
  rw [hiff]
  constructor
  · rintro ⟨x, hx⟩
    change J_sub hAB I u = Submodule.span A {(x : K)} at hx
    have hx_mem : (x : K) ∈ J_sub hAB I u := by
      rw [hx]; exact Submodule.mem_span_singleton_self (x : K)
    rcases hx_mem with ⟨bx, hbx, ax, hax⟩
    have hspanB : Submodule.span B {(x : K)} = (1 : Submodule B K) := by
      have hext := congrArg Units.val (extUnit_J_unit hAB I hI u)
      change Submodule.span B (J_sub hAB I u : Set K) = 1 at hext
      rw [hx] at hext
      rw [← hext]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ rfl
        exact Submodule.subset_span (Submodule.mem_span_singleton_self (x : K))
      · rw [Submodule.span_le]
        intro z hz
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨a, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨incl hAB a, rfl⟩
    have h1_mem : (1 : K) ∈ Submodule.span B {(x : K)} := by
      rw [hspanB]
      exact (Submodule.mem_one).mpr ⟨1, rfl⟩
    rcases Submodule.mem_span_singleton.mp h1_mem with ⟨bx_inv, hbx_inv⟩
    have hmul1 : bx * bx_inv = 1 := by
      apply Subtype.ext
      change bx.1 * bx_inv.1 = 1
      rw [← hbx, mul_comm]
      exact hbx_inv
    let xB : Bˣ :=
      { val := bx
        inv := bx_inv
        val_inv := hmul1
        inv_val := by rw [mul_comm]; exact hmul1 }
    rcases Ideal.Quotient.mk_surjective u.1 with ⟨b, hb⟩
    have hb_mem : b.1 ∈ Submodule.span A {(x : K)} := by
      rw [← hx]
      exact ⟨b, rfl, 1, by simp [hb]⟩
    rcases Submodule.mem_span_singleton.mp hb_mem with ⟨a₁, ha₁⟩
    have hb_eq : b = incl hAB a₁ * bx := by
      apply Subtype.ext
      change b.1 = a₁.1 * bx.1
      rw [← hbx]
      exact ha₁.symm
    have hu_eq : u.1 = Ideal.Quotient.mk I (incl hAB a₁) * Ideal.Quotient.mk I bx := by
      rw [← hb, hb_eq, map_mul]
    have ha_prod : Ideal.Quotient.mk I (incl hAB (ax * a₁)) = 1 := by
      have h1 : Ideal.Quotient.mk I bx =
          Ideal.Quotient.mk I (incl hAB (ax * a₁)) * Ideal.Quotient.mk I bx := by
        calc Ideal.Quotient.mk I bx
            = Ideal.Quotient.mk I (incl hAB ax) * u.1 := hax
          _ = Ideal.Quotient.mk I (incl hAB ax) *
                (Ideal.Quotient.mk I (incl hAB a₁) * Ideal.Quotient.mk I bx) := by rw [hu_eq]
          _ = Ideal.Quotient.mk I (incl hAB (ax * a₁)) * Ideal.Quotient.mk I bx := by
                rw [map_mul, map_mul, mul_assoc]
      have hmul := congrArg (· * Ideal.Quotient.mk I bx_inv) h1
      have hbx_unit : Ideal.Quotient.mk I bx * Ideal.Quotient.mk I bx_inv = 1 := by
        rw [← map_mul, hmul1, map_one]
      simpa [mul_assoc, hbx_unit] using hmul.symm
    have hmemIA : ax * a₁ - 1 ∈ IA hAB I := by
      change incl hAB (ax * a₁ - 1) ∈ I
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sub, map_one, ha_prod, sub_self]
    have hprodIA : Ideal.Quotient.mk (IA hAB I) ax * Ideal.Quotient.mk (IA hAB I) a₁ = 1 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr hmemIA
    let uA : (A ⧸ IA hAB I)ˣ :=
      { val := Ideal.Quotient.mk (IA hAB I) a₁
        inv := Ideal.Quotient.mk (IA hAB I) ax
        val_inv := by rw [mul_comm]; exact hprodIA
        inv_val := hprodIA }
    have hu_split : u = Units.map (Ideal.Quotient.mk I).toMonoidHom xB *
        Units.map (mkIA_to_BI hAB I).toMonoidHom uA := by
      apply Units.ext
      change u.1 = Ideal.Quotient.mk I bx * Ideal.Quotient.mk I (incl hAB a₁)
      rw [hu_eq, mul_comm]
    rw [hu_split]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨xB, rfl⟩)
      (Subgroup.mem_sup_right ⟨uA, rfl⟩)
  · intro hu
    have hle : conductorSubgroup hAB I ≤
        Subgroup.comap (J_unit hAB I hI) (prinFrac A) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨xB, rfl⟩
        have hxne : xB.1.1 ≠ 0 := by
          intro h0
          have h1 : (xB.1 * xB.inv).1 = 1 := congrArg Subtype.val xB.val_inv
          change xB.1.1 * xB.inv.1 = 1 at h1
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1
        refine ⟨Units.mk0 xB.1.1 hxne, ?_⟩
        change J_sub hAB I (Units.map (Ideal.Quotient.mk I).toMonoidHom xB) =
          Submodule.span A {xB.1.1}
        apply le_antisymm
        · rintro z ⟨b, rfl, a, h⟩
          change Ideal.Quotient.mk I b =
            Ideal.Quotient.mk I (incl hAB a) * Ideal.Quotient.mk I xB.1 at h
          have hdiff : b - incl hAB a * xB.1 ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h, sub_self]
          have hdiff2 : b * xB.inv - incl hAB a ∈ I := by
            have hmul := I.mul_mem_right xB.inv hdiff
            have heq : (b - incl hAB a * xB.1) * xB.inv = b * xB.inv - incl hAB a := by
              rw [sub_mul, mul_assoc, xB.val_inv, mul_one]
            rwa [heq] at hmul
          have hmemA : (b * xB.inv).1 ∈ A := by
            have h1 := hI _ hdiff2
            have heq : (b * xB.inv).1 = a.1 + (b * xB.inv - incl hAB a).1 := by
              change (b * xB.inv).1 = a.1 + ((b * xB.inv).1 - a.1)
              ring
            rw [heq]
            exact A.add_mem a.2 h1
          refine Submodule.mem_span_singleton.mpr ⟨⟨(b * xB.inv).1, hmemA⟩, ?_⟩
          change (b.1 * xB.inv.1) * xB.1.1 = b.1
          have hinv : xB.inv.1 * xB.1.1 = 1 := congrArg Subtype.val xB.inv_val
          rw [mul_assoc, hinv, mul_one]
        · rw [Submodule.span_le]
          rintro _ rfl
          exact ⟨xB.1, rfl, 1, by simp⟩
      · rintro _ ⟨uA, rfl⟩
        refine ⟨1, ?_⟩
        change J_sub hAB I (Units.map (mkIA_to_BI hAB I).toMonoidHom uA) =
          Submodule.span A {(1 : K)}
        rw [← Submodule.one_eq_span]
        rcases Ideal.Quotient.mk_surjective uA.1 with ⟨a₁, ha₁⟩
        rcases Ideal.Quotient.mk_surjective uA.inv with ⟨a₂, ha₂⟩
        have hmk1 : (Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1 =
            Ideal.Quotient.mk I (incl hAB a₁) := by
          change mkIA_to_BI hAB I uA.1 = Ideal.Quotient.mk I (incl hAB a₁)
          rw [← ha₁]
          rfl
        apply le_antisymm
        · rintro z ⟨b, rfl, a, h⟩
          rw [hmk1, ← map_mul] at h
          have hdiff : b - incl hAB (a * a₁) ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h, ← map_mul (incl hAB), sub_self]
          have hbA : b.1 ∈ A := by
            have heq : b.1 = (a * a₁).1 + (b - incl hAB (a * a₁)).1 := by
              change b.1 = (a * a₁).1 + (b.1 - (a * a₁).1)
              ring
            rw [heq]
            exact A.add_mem (a * a₁).2 (hI _ hdiff)
          exact (Submodule.mem_one).mpr ⟨⟨b.1, hbA⟩, rfl⟩
        · intro z hz
          rcases (Submodule.mem_one).mp hz with ⟨a, rfl⟩
          refine ⟨incl hAB a, rfl, a * a₂, ?_⟩
          rw [hmk1]
          have hprod : Ideal.Quotient.mk (IA hAB I) (a₂ * a₁) = 1 := by
            have ha₁' : Ideal.Quotient.mk (IA hAB I) a₁ = uA.1 := ha₁
            have ha₂' : Ideal.Quotient.mk (IA hAB I) a₂ = uA.inv := ha₂
            rw [map_mul, ha₂', ha₁']
            exact uA.inv_val
          have hprodI : Ideal.Quotient.mk I (incl hAB a₂) *
              Ideal.Quotient.mk I (incl hAB a₁) = 1 := by
            have h0 := congrArg (mkIA_to_BI hAB I) hprod
            simpa [mkIA_to_BI, map_mul] using h0
          rw [map_mul, map_mul, mul_assoc, hprodI, mul_one]
    exact hle hu

private lemma conductorMap_surjective (hI : ∀ b ∈ I, b.1 ∈ A)
    (hloc : IsLocalRing (A ⧸ IA hAB I)) :
    Function.Surjective (conductorMap hAB I hI) := by
  rintro ⟨q, hq⟩
  rcases QuotientGroup.mk_surjective q with ⟨J, rfl⟩
  have hJB : extUnit hAB J ∈ prinFrac B := by
    have h1 : (QuotientGroup.mk (extUnit hAB J) : Pic B) = 1 := hq
    exact (QuotientGroup.eq_one_iff _).mp h1
  rcases hJB with ⟨y, hy⟩
  let yUnitA : (Submodule A K)ˣ :=
    { val := Submodule.span A {((y⁻¹ : Kˣ) : K)}
      inv := Submodule.span A {(y : K)}
      val_inv := by
        rw [Submodule.span_mul_span, Submodule.one_eq_span]
        congr 1; ext z; simp
      inv_val := by
        rw [Submodule.span_mul_span, Submodule.one_eq_span]
        congr 1; ext z; simp }
  have hyUnitA_mem : yUnitA ∈ prinFrac A := ⟨y⁻¹, rfl⟩
  let J₀ : (Submodule A K)ˣ := J * yUnitA
  have hq_eq : (QuotientGroup.mk J₀ : Pic A) = QuotientGroup.mk J := by
    change QuotientGroup.mk (J * yUnitA) = QuotientGroup.mk J
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff yUnitA).mpr hyUnitA_mem]
    exact mul_one (QuotientGroup.mk J : Pic A)
  have hJ₀B : extUnit hAB J₀ = 1 := by
    apply Units.ext
    have hmul : extUnit hAB J₀ = extUnit hAB J * extUnit hAB yUnitA := map_mul _ _ _
    rw [hmul]
    change (extUnit hAB J).val * (extUnit hAB yUnitA).val = 1
    have hyB : (extUnit hAB yUnitA).val = Submodule.span B {((y⁻¹ : Kˣ) : K)} := by
      change Submodule.span B (Submodule.span A {((y⁻¹ : Kˣ) : K)} : Set K) =
        Submodule.span B {((y⁻¹ : Kˣ) : K)}
      apply le_antisymm
      · rw [Submodule.span_le]
        intro z hz
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨a, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨incl hAB a, rfl⟩
      · rw [Submodule.span_le]
        rintro _ rfl
        exact Submodule.subset_span (Submodule.mem_span_singleton_self _)
    rw [hy, hyB, Submodule.span_mul_span, Submodule.one_eq_span]
    congr 1; ext z; simp
  have hJ₀_le_B : ∀ x ∈ J₀.val, x ∈ B := by
    intro x hx
    have hJ₀B_val : (extUnit hAB J₀).val = (1 : Submodule B K) := congrArg Units.val hJ₀B
    have hx1 : x ∈ (1 : Submodule B K) := by
      rw [← hJ₀B_val]
      exact Submodule.subset_span hx
    rcases (Submodule.mem_one).mp hx1 with ⟨b, rfl⟩
    exact b.2
  have hJ₀inv_le_B : ∀ x ∈ J₀.inv, x ∈ B := by
    intro x hx
    have hinv1 : (extUnit hAB J₀).inv = 1 := by
      have h := congrArg Units.inv hJ₀B
      simpa using h
    have hx1 : x ∈ (1 : Submodule B K) := by
      rw [← hinv1]
      exact Submodule.subset_span hx
    rcases (Submodule.mem_one).mp hx1 with ⟨b, rfl⟩
    exact b.2
  have hprod_le_A : ∀ x ∈ J₀.val, ∀ y ∈ J₀.inv, x * y ∈ A := by
    intro x hx y hy
    have h1 : x * y ∈ (1 : Submodule A K) := by
      rw [← J₀.val_inv]
      exact Submodule.mul_mem_mul hx hy
    rcases (Submodule.mem_one).mp h1 with ⟨a, ha⟩
    rw [← ha]
    exact a.2
  have hI_le_J₀ : ∀ i ∈ I, i.1 ∈ J₀.val := by
    intro i hi
    have h1mem : (1 : K) ∈ J₀.val * J₀.inv := by
      rw [J₀.val_inv]
      exact (Submodule.mem_one).mpr ⟨1, rfl⟩
    have hmul : i.1 * 1 ∈ J₀.val := by
      refine Submodule.mul_induction_on h1mem (fun x hx y hy => ?_) (fun u v hu hv => ?_)
      · have hiyB : i * ⟨y, hJ₀inv_le_B y hy⟩ ∈ I := I.mul_mem_right _ hi
        have hiyA : (i * ⟨y, hJ₀inv_le_B y hy⟩).1 ∈ A := hI _ hiyB
        have heq : i.1 * (x * y) = (⟨(i * ⟨y, hJ₀inv_le_B y hy⟩).1, hiyA⟩ : A) • x := by
          change i.1 * (x * y) = (i.1 * y) * x
          ring
        rw [heq]
        exact Submodule.smul_mem _ _ hx
      · rw [mul_add]
        exact Submodule.add_mem _ hu hv
    simpa using hmul
  have hex : ∃ x, ∃ hx : x ∈ J₀.val, ∃ y, ∃ hy : y ∈ J₀.inv,
      IsUnit (Ideal.Quotient.mk (IA hAB I) ⟨x * y, hprod_le_A x hx y hy⟩) := by
    by_contra hnone
    have hstep : ∀ z ∈ J₀.val * J₀.inv,
        ∃ hzA : z ∈ A, ¬ IsUnit (Ideal.Quotient.mk (IA hAB I) ⟨z, hzA⟩) := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun u v hu hv => ?_)
      · refine ⟨hprod_le_A x hx y hy, fun hunit => hnone ⟨x, hx, y, hy, hunit⟩⟩
      · rcases hu with ⟨huA, hnu⟩
        rcases hv with ⟨hvA, hnv⟩
        refine ⟨A.add_mem huA hvA, fun hunit => ?_⟩
        have heq : Ideal.Quotient.mk (IA hAB I) ⟨u + v, A.add_mem huA hvA⟩ =
            Ideal.Quotient.mk (IA hAB I) ⟨u, huA⟩ + Ideal.Quotient.mk (IA hAB I) ⟨v, hvA⟩ := by
          rw [← map_add]; rfl
        rw [heq] at hunit
        rcases hunit with ⟨w, hw⟩
        have hadd1 : w.inv * Ideal.Quotient.mk (IA hAB I) ⟨u, huA⟩ +
            w.inv * Ideal.Quotient.mk (IA hAB I) ⟨v, hvA⟩ = 1 := by
          rw [← mul_add, ← hw, w.inv_val]
        rcases hloc.isUnit_or_isUnit_of_add_one hadd1 with h | h
        · rcases h with ⟨wu, hwu⟩
          exact hnu ⟨w * wu, by
            change w.val * wu.val = _
            rw [hwu, ← mul_assoc, w.val_inv, one_mul]⟩
        · rcases h with ⟨wv, hwv⟩
          exact hnv ⟨w * wv, by
            change w.val * wv.val = _
            rw [hwv, ← mul_assoc, w.val_inv, one_mul]⟩
    have h1mem : (1 : K) ∈ J₀.val * J₀.inv := by
      rw [J₀.val_inv]; exact (Submodule.mem_one).mpr ⟨1, rfl⟩
    rcases hstep 1 h1mem with ⟨h1A, hnu1⟩
    exact hnu1 (by
      have : (⟨1, h1A⟩ : A) = 1 := rfl
      rw [this, map_one]
      exact isUnit_one)
  rcases hex with ⟨x₀, hx₀, y₀, hy₀, ⟨u₀, hu₀⟩⟩
  rcases Ideal.Quotient.mk_surjective u₀.inv with ⟨a₀, ha₀⟩
  have ha₀_prod : Ideal.Quotient.mk (IA hAB I) (a₀ * ⟨x₀ * y₀, hprod_le_A x₀ hx₀ y₀ hy₀⟩) = 1 := by
    rw [map_mul, ha₀, ← hu₀, u₀.inv_val]
  have ha₀_prodI : Ideal.Quotient.mk I (incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ *
      ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩) = 1 := by
    have h0 := congrArg (mkIA_to_BI hAB I) ha₀_prod
    have heq : mkIA_to_BI hAB I (Ideal.Quotient.mk (IA hAB I)
        (a₀ * ⟨x₀ * y₀, hprod_le_A x₀ hx₀ y₀ hy₀⟩)) =
        Ideal.Quotient.mk I (incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ *
          ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩) := by
      change Ideal.Quotient.mk I (incl hAB (a₀ * ⟨x₀ * y₀, _⟩)) = _
      congr 1; apply Subtype.ext; change a₀.1 * (x₀ * y₀) = a₀.1 * x₀ * y₀; ring
    rw [← heq, h0, map_one]
  let u : (B ⧸ I)ˣ :=
    { val := Ideal.Quotient.mk I ⟨x₀, hJ₀_le_B x₀ hx₀⟩
      inv := Ideal.Quotient.mk I (incl hAB a₀ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩)
      val_inv := by
        rw [← map_mul]
        have heq : (⟨x₀, hJ₀_le_B x₀ hx₀⟩ : B) * (incl hAB a₀ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩) =
            incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩ := by
          apply Subtype.ext; change x₀ * (a₀.1 * y₀) = a₀.1 * x₀ * y₀; ring
        rw [heq, ha₀_prodI]
      inv_val := by
        rw [← map_mul]
        have heq : (incl hAB a₀ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩) * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ =
            incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩ := by
          apply Subtype.ext; change (a₀.1 * y₀) * x₀ = a₀.1 * x₀ * y₀; ring
        rw [heq, ha₀_prodI] }
  have hJu_eq : J_unit hAB I hI u = J₀ := by
    apply Units.ext
    change J_sub hAB I u = J₀.val
    apply le_antisymm
    · rintro z ⟨b, rfl, a, h⟩
      change Ideal.Quotient.mk I b =
        Ideal.Quotient.mk I (incl hAB a) * Ideal.Quotient.mk I ⟨x₀, hJ₀_le_B x₀ hx₀⟩ at h
      have hdiff : b - incl hAB a * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h, sub_self]
      have heq : b.1 = a • x₀ + (b - incl hAB a * ⟨x₀, hJ₀_le_B x₀ hx₀⟩).1 := by
        change b.1 = a.1 * x₀ + (b.1 - a.1 * x₀)
        ring
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a hx₀) (hI_le_J₀ _ hdiff)
    · intro w hw
      have hwB : w ∈ B := hJ₀_le_B w hw
      let c : A := a₀ * ⟨w * y₀, hprod_le_A w hw y₀ hy₀⟩
      refine ⟨⟨w, hwB⟩, rfl, c, ?_⟩
      have h1 : 1 - incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩ ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ha₀_prodI, sub_self]
      have h2 : (⟨w, hwB⟩ : B) - incl hAB c * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ ∈ I := by
        have hmul := I.mul_mem_left ⟨w, hwB⟩ h1
        have heq : (⟨w, hwB⟩ : B) *
            (1 - incl hAB a₀ * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ * ⟨y₀, hJ₀inv_le_B y₀ hy₀⟩) =
            ⟨w, hwB⟩ - incl hAB c * ⟨x₀, hJ₀_le_B x₀ hx₀⟩ := by
          apply Subtype.ext
          change w * (1 - a₀.1 * x₀ * y₀) = w - (a₀.1 * (w * y₀)) * x₀
          ring
        rwa [heq] at hmul
      have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
      rw [map_sub, map_mul, sub_eq_zero] at h3
      exact h3
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change QuotientGroup.mk (J_unit hAB I hI u) = QuotientGroup.mk J
  rw [hJu_eq, hq_eq]

end ConductorExact

section NodalAndCuspidal

private lemma isLocalRing_of_ringEquiv_field {R k : Type*} [CommRing R] [Field k]
    (e : R ≃+* k) : IsLocalRing R :=
  { exists_pair_ne := ⟨0, 1, fun h => (zero_ne_one : (0 : k) ≠ 1) (by simpa using congrArg e h)⟩
    isUnit_or_isUnit_of_add_one := fun {a b} hab => by
      by_cases ha : e a = 0
      · right
        have hb : e b = 1 := by
          have h1 := congrArg e hab
          rw [map_add, map_one, ha, zero_add] at h1
          exact h1
        have hu : IsUnit (e b) := by rw [hb]; exact isUnit_one
        simpa using hu.map e.symm.toMonoidHom
      · left
        have hu : IsUnit (e a) := isUnit_iff_ne_zero.mpr ha
        simpa using hu.map e.symm.toMonoidHom }


private noncomputable def polyEquiv (k : Type*) [Field k] :
    Polynomial k ≃+* polySubring k :=
  RingEquiv.ofBijective
    ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).rangeRestrict)
    ⟨fun _ _ h => IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
        (congrArg Subtype.val h),
     fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩

private lemma polyEquiv_val (k : Type*) [Field k] (f : Polynomial k) :
    (polyEquiv k f).1 = algebraMap (Polynomial k) (FractionRing (Polynomial k)) f := rfl

private lemma poly_unit_eq_C {k : Type*} [Field k] (f : (Polynomial k)ˣ) :
    ∃ c : kˣ, (f : Polynomial k) = Polynomial.C (c : k) := by
  have hne0 : (f : Polynomial k) ≠ 0 := f.ne_zero
  have hdeg : (f : Polynomial k).natDegree = 0 := by
    have hinv_ne0 : f.inv ≠ 0 := (f⁻¹ : (Polynomial k)ˣ).ne_zero
    have hmul : (f.val * f.inv).natDegree = 0 := by
      rw [f.val_inv]; simp
    rw [Polynomial.natDegree_mul hne0 hinv_ne0] at hmul
    omega
  have heq := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hcne : (f : Polynomial k).coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at heq
    exact hne0 heq
  exact ⟨Units.mk0 _ hcne, heq⟩

private lemma nodal_iso (k : Type*) [Field k] :
    Nonempty (kˣ ≃* (picPullback (show nodalSubring k ≤ polySubring k from
      fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker) := by
  let hAB : nodalSubring k ≤ polySubring k := fun _ ⟨f, _, h⟩ => ⟨f, h⟩
  let eB := polyEquiv k
  let ev01 : polySubring k →+* k × k :=
    (RingHom.prod (Polynomial.evalRingHom (0 : k)) (Polynomial.evalRingHom (1 : k))).comp
      eB.symm.toRingHom
  let I : Ideal (polySubring k) := RingHom.ker ev01
  have hI : ∀ b ∈ I, b.1 ∈ nodalSubring k := by
    intro b hb
    have h01 : ev01 b = 0 := hb
    have h0 : (eB.symm b).eval 0 = 0 := congrArg Prod.fst h01
    have h1 : (eB.symm b).eval 1 = 0 := congrArg Prod.snd h01
    refine ⟨eB.symm b, ?_, ?_⟩
    · change (eB.symm b).eval 0 = (eB.symm b).eval 1
      rw [h0, h1]
    · rw [← polyEquiv_val, eB.apply_symm_apply]
  have hev01_surj : Function.Surjective ev01 := by
    rintro ⟨c, d⟩
    refine ⟨eB (Polynomial.C c + Polynomial.C (d - c) * Polynomial.X), ?_⟩
    change ((eB.symm (eB (Polynomial.C c + Polynomial.C (d - c) * Polynomial.X))).eval 0,
      (eB.symm (eB (Polynomial.C c + Polynomial.C (d - c) * Polynomial.X))).eval 1) = (c, d)
    rw [eB.symm_apply_apply]
    ext <;> simp
  let qEquiv : (polySubring k ⧸ I) ≃+* k × k :=
    RingHom.quotientKerEquivOfSurjective hev01_surj
  let ev0A : nodalSubring k →+* k :=
    (Polynomial.evalRingHom (0 : k)).comp (eB.symm.toRingHom.comp (incl hAB))
  have hev0A_surj : Function.Surjective ev0A := by
    intro c
    have hc_mem : (eB (Polynomial.C c)).1 ∈ nodalSubring k :=
      ⟨Polynomial.C c, by change (Polynomial.C c).eval 0 = (Polynomial.C c).eval 1; simp, rfl⟩
    refine ⟨⟨(eB (Polynomial.C c)).1, hc_mem⟩, ?_⟩
    have hsub : incl hAB ⟨(eB (Polynomial.C c)).1, hc_mem⟩ = eB (Polynomial.C c) :=
      Subtype.ext rfl
    change (eB.symm (incl hAB ⟨(eB (Polynomial.C c)).1, hc_mem⟩)).eval 0 = c
    rw [hsub, eB.symm_apply_apply, Polynomial.eval_C]
  have hkerA : RingHom.ker ev0A = IA hAB I := by
    ext a
    simp only [RingHom.mem_ker, IA, Ideal.mem_comap, I, ev01, ev0A]
    constructor
    · intro h0
      have ha_mem : (eB.symm (incl hAB a)).eval 0 = (eB.symm (incl hAB a)).eval 1 := by
        rcases a.2 with ⟨f, hf, hfeq⟩
        have heqf : eB.symm (incl hAB a) = f := by
          apply eB.injective
          rw [eB.apply_symm_apply]
          exact Subtype.ext hfeq.symm
        rw [heqf]
        exact hf
      apply Prod.ext
      · exact h0
      · change (eB.symm (incl hAB a)).eval 1 = 0
        rw [← ha_mem]
        exact h0
    · intro h01
      exact congrArg Prod.fst h01
  let aEquiv : (nodalSubring k ⧸ IA hAB I) ≃+* k :=
    (Ideal.quotEquivOfEq hkerA.symm).trans (RingHom.quotientKerEquivOfSurjective hev0A_surj)
  have hloc : IsLocalRing (nodalSubring k ⧸ IA hAB I) :=
    isLocalRing_of_ringEquiv_field aEquiv
  let f := conductorMap hAB I hI
  have hf_surj : Function.Surjective f := conductorMap_surjective hAB I hI hloc
  have hf_ker : f.ker = conductorSubgroup hAB I := conductorMap_ker hAB I hI
  let uEquiv : (polySubring k ⧸ I)ˣ ≃* kˣ × kˣ :=
    (Units.mapEquiv qEquiv.toMulEquiv).trans MulEquiv.prodUnits
  have hdiag : ∀ u : (polySubring k ⧸ I)ˣ,
      u ∈ conductorSubgroup hAB I ↔ (uEquiv u).1 = (uEquiv u).2 := by
    intro u
    constructor
    · intro hu
      have hle : conductorSubgroup hAB I ≤
          Subgroup.comap uEquiv.toMonoidHom
            { carrier := {p : kˣ × kˣ | p.1 = p.2}
              mul_mem' := fun ha hb => by
                change _ = _ at ha hb ⊢; rw [Prod.fst_mul, Prod.snd_mul, ha, hb]
              one_mem' := rfl
              inv_mem' := fun ha => by
                change _ = _ at ha ⊢; rw [Prod.fst_inv, Prod.snd_inv, ha] } := by
        refine sup_le ?_ ?_
        · rintro _ ⟨bU, rfl⟩
          rcases poly_unit_eq_C (Units.map eB.symm.toMonoidHom bU) with ⟨c, hc⟩
          apply Units.ext
          change (eB.symm bU.1).eval 0 = (eB.symm bU.1).eval 1
          have hbe : eB.symm bU.1 = Polynomial.C (c : k) := hc
          rw [hbe, Polynomial.eval_C, Polynomial.eval_C]
        · rintro _ ⟨uA, rfl⟩
          rcases Ideal.Quotient.mk_surjective uA.1 with ⟨a, ha⟩
          apply Units.ext
          have hval : qEquiv ((Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1) =
              ev01 (incl hAB a) := by
            change qEquiv (mkIA_to_BI hAB I uA.1) = ev01 (incl hAB a)
            rw [← ha]
            rfl
          change (qEquiv ((Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1)).1 =
            (qEquiv ((Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1)).2
          rw [hval]
          rcases a.2 with ⟨g, hg, hgeq⟩
          have heqg : eB.symm (incl hAB a) = g := by
            apply eB.injective
            rw [eB.apply_symm_apply]
            exact Subtype.ext hgeq.symm
          change (eB.symm (incl hAB a)).eval 0 = (eB.symm (incl hAB a)).eval 1
          rw [heqg]
          exact hg
      exact hle hu
    · intro hdiag_u
      let c : kˣ := (uEquiv u).1
      let bU : (polySubring k)ˣ := Units.map eB.toMonoidHom (Units.map Polynomial.C.toMonoidHom c)
      have hu_eq : u = Units.map (Ideal.Quotient.mk I).toMonoidHom bU := by
        apply uEquiv.injective
        apply Prod.ext
        · apply Units.ext
          change (uEquiv u).1.1 = (ev01 (eB (Polynomial.C (c : k)))).1
          change c.1 = (eB.symm (eB (Polynomial.C (c : k)))).eval 0
          rw [eB.symm_apply_apply, Polynomial.eval_C]
        · apply Units.ext
          rw [← hdiag_u]
          change c.1 = (eB.symm (eB (Polynomial.C (c : k)))).eval 1
          rw [eB.symm_apply_apply, Polynomial.eval_C]
      rw [hu_eq]
      exact Subgroup.mem_sup_left ⟨bU, rfl⟩
  let emb : kˣ →* (polySubring k ⧸ I)ˣ :=
    uEquiv.symm.toMonoidHom.comp (MonoidHom.inr kˣ kˣ)
  let φ : kˣ →* (picPullback hAB).ker := f.comp emb
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro c hc
    have hmem : emb c ∈ conductorSubgroup hAB I := by
      rw [← hf_ker, MonoidHom.mem_ker]; exact hc
    have hd := (hdiag (emb c)).mp hmem
    have heq : uEquiv (emb c) = (1, c) := uEquiv.apply_symm_apply (1, c)
    rw [heq] at hd
    exact hd.symm
  · intro g
    rcases hf_surj g with ⟨u, rfl⟩
    let p := uEquiv u
    refine ⟨p.1⁻¹ * p.2, ?_⟩
    have hdiff : emb (p.1⁻¹ * p.2) * u⁻¹ ∈ conductorSubgroup hAB I := by
      rw [hdiag]
      have h1 : uEquiv (emb (p.1⁻¹ * p.2) * u⁻¹) = (1, p.1⁻¹ * p.2) * p⁻¹ := by
        rw [map_mul, map_inv]
        congr 1
        exact uEquiv.apply_symm_apply (1, p.1⁻¹ * p.2)
      rw [h1]
      change (1 : kˣ) * p.1⁻¹ = (p.1⁻¹ * p.2) * p.2⁻¹
      rw [one_mul, mul_assoc, mul_inv_cancel, mul_one]
    have hker : f (emb (p.1⁻¹ * p.2) * u⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, hf_ker]; exact hdiff
    rw [map_mul, map_inv, mul_inv_eq_one] at hker
    exact hker

private structure Dual (k : Type*) where
  fst : k
  snd : k

private lemma Dual.mk_eq {k : Type*} {a b : Dual k} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; congr

private instance (k : Type*) [Field k] : Zero (Dual k) := ⟨⟨0, 0⟩⟩
private instance (k : Type*) [Field k] : One (Dual k) := ⟨⟨1, 0⟩⟩
private instance (k : Type*) [Field k] : Add (Dual k) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance (k : Type*) [Field k] : Neg (Dual k) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance (k : Type*) [Field k] : Sub (Dual k) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance (k : Type*) [Field k] : Mul (Dual k) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩⟩

private instance (k : Type*) [Field k] : CommRing (Dual k) where
  add_assoc a b c := Dual.mk_eq (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := Dual.mk_eq (zero_add a.fst) (zero_add a.snd)
  add_zero a := Dual.mk_eq (add_zero a.fst) (add_zero a.snd)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := Dual.mk_eq (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  neg_add_cancel a := Dual.mk_eq (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := Dual.mk_eq (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  left_distrib a b c := Dual.mk_eq
    (show a.fst * (b.fst + c.fst) = a.fst * b.fst + a.fst * c.fst by ring)
    (show a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst) by ring)
  right_distrib a b c := Dual.mk_eq
    (show (a.fst + b.fst) * c.fst = a.fst * c.fst + b.fst * c.fst by ring)
    (show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst) by ring)
  zero_mul a := Dual.mk_eq
    (show (0 : k) * a.fst = 0 by ring)
    (show (0 : k) * a.snd + (0 : k) * a.fst = 0 by ring)
  mul_zero a := Dual.mk_eq
    (show a.fst * (0 : k) = 0 by ring)
    (show a.fst * (0 : k) + a.snd * (0 : k) = 0 by ring)
  mul_assoc a b c := Dual.mk_eq
    (show (a.fst * b.fst) * c.fst = a.fst * (b.fst * c.fst) by ring)
    (show (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
      a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst) by ring)
  one_mul a := Dual.mk_eq
    (show (1 : k) * a.fst = a.fst by ring)
    (show (1 : k) * a.snd + (0 : k) * a.fst = a.snd by ring)
  mul_one a := Dual.mk_eq
    (show a.fst * (1 : k) = a.fst by ring)
    (show a.fst * (0 : k) + a.snd * (1 : k) = a.snd by ring)
  mul_comm a b := Dual.mk_eq
    (show a.fst * b.fst = b.fst * a.fst by ring)
    (show a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst by ring)

private lemma cuspidal_iso (k : Type*) [Field k] :
    Nonempty (Multiplicative k ≃* (picPullback (show cuspidalSubring k ≤ polySubring k from
      fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker) := by
  let hAB : cuspidalSubring k ≤ polySubring k := fun _ ⟨f, _, h⟩ => ⟨f, h⟩
  let eB := polyEquiv k
  let jetPoly : Polynomial k →+* Dual k :=
    { toFun := fun p => ⟨p.eval 0, p.derivative.eval 0⟩
      map_one' := by
        change Dual.mk _ _ = Dual.mk 1 0
        simp
      map_mul' := fun p q => by
        change Dual.mk _ _ = Dual.mk _ _
        simp only [Polynomial.eval_mul, Polynomial.derivative_mul, Polynomial.eval_add]
        congr 1
        ring
      map_zero' := by
        change Dual.mk _ _ = Dual.mk 0 0
        simp
      map_add' := fun p q => by
        change Dual.mk _ _ = Dual.mk _ _
        simp }
  let jet : polySubring k →+* Dual k := jetPoly.comp eB.symm.toRingHom
  let I : Ideal (polySubring k) := RingHom.ker jet
  have hI : ∀ b ∈ I, b.1 ∈ cuspidalSubring k := by
    intro b hb
    have h0 : (eB.symm b).derivative.eval 0 = 0 := congrArg Dual.snd hb
    refine ⟨eB.symm b, h0, ?_⟩
    rw [← polyEquiv_val, eB.apply_symm_apply]
  have hjet_surj : Function.Surjective jet := by
    rintro ⟨c, d⟩
    refine ⟨eB (Polynomial.C c + Polynomial.C d * Polynomial.X), ?_⟩
    change jetPoly (eB.symm (eB (Polynomial.C c + Polynomial.C d * Polynomial.X))) = ⟨c, d⟩
    rw [eB.symm_apply_apply]
    change Dual.mk _ _ = Dual.mk c d
    simp [Polynomial.derivative_mul]
  let qEquiv : (polySubring k ⧸ I) ≃+* Dual k :=
    RingHom.quotientKerEquivOfSurjective hjet_surj
  let ev0A : cuspidalSubring k →+* k :=
    (Polynomial.evalRingHom (0 : k)).comp (eB.symm.toRingHom.comp (incl hAB))
  have hev0A_surj : Function.Surjective ev0A := by
    intro c
    have hc_mem : (eB (Polynomial.C c)).1 ∈ cuspidalSubring k :=
      ⟨Polynomial.C c, by change (Polynomial.C c).derivative.eval 0 = 0; simp, rfl⟩
    refine ⟨⟨(eB (Polynomial.C c)).1, hc_mem⟩, ?_⟩
    have hsub : incl hAB ⟨(eB (Polynomial.C c)).1, hc_mem⟩ = eB (Polynomial.C c) :=
      Subtype.ext rfl
    change (eB.symm (incl hAB ⟨(eB (Polynomial.C c)).1, hc_mem⟩)).eval 0 = c
    rw [hsub, eB.symm_apply_apply, Polynomial.eval_C]
  have hkerA : RingHom.ker ev0A = IA hAB I := by
    ext a
    simp only [RingHom.mem_ker, IA, Ideal.mem_comap, I, jet, jetPoly, ev0A]
    constructor
    · intro h0
      have hd0 : (eB.symm (incl hAB a)).derivative.eval 0 = 0 := by
        rcases a.2 with ⟨g, hg, hgeq⟩
        have heqg : eB.symm (incl hAB a) = g := by
          apply eB.injective
          rw [eB.apply_symm_apply]
          exact Subtype.ext hgeq.symm
        rw [heqg]
        exact hg
      have h0' : (eB.symm (incl hAB a)).eval 0 = 0 := h0
      change Dual.mk ((eB.symm (incl hAB a)).eval 0)
        ((eB.symm (incl hAB a)).derivative.eval 0) = Dual.mk 0 0
      rw [h0', hd0]
    · intro h01
      exact congrArg Dual.fst h01
  let aEquiv : (cuspidalSubring k ⧸ IA hAB I) ≃+* k :=
    (Ideal.quotEquivOfEq hkerA.symm).trans (RingHom.quotientKerEquivOfSurjective hev0A_surj)
  have hloc : IsLocalRing (cuspidalSubring k ⧸ IA hAB I) :=
    isLocalRing_of_ringEquiv_field aEquiv
  let f := conductorMap hAB I hI
  have hf_surj : Function.Surjective f := conductorMap_surjective hAB I hI hloc
  have hf_ker : f.ker = conductorSubgroup hAB I := conductorMap_ker hAB I hI
  let uEquiv : (polySubring k ⧸ I)ˣ ≃* (Dual k)ˣ :=
    Units.mapEquiv qEquiv.toMulEquiv
  have hsnd0 : ∀ u : (polySubring k ⧸ I)ˣ,
      u ∈ conductorSubgroup hAB I ↔ (uEquiv u).1.snd = 0 := by
    intro u
    constructor
    · intro hu
      have hle : conductorSubgroup hAB I ≤
          Subgroup.comap uEquiv.toMonoidHom
            { carrier := {d : (Dual k)ˣ | d.1.snd = 0}
              mul_mem' := fun ha hb => by
                change _ = 0 at ha hb
                change _ * _ + _ * _ = 0
                rw [ha, hb, mul_zero, zero_mul, add_zero]
              one_mem' := rfl
              inv_mem' := fun {d} hd => by
                change d.1.snd = 0 at hd
                have h1 : d.1.fst * d.inv.fst = 1 := congrArg Dual.fst d.val_inv
                have h2 : d.1.fst * d.inv.snd + d.1.snd * d.inv.fst = 0 :=
                  congrArg Dual.snd d.val_inv
                rw [hd, zero_mul, add_zero] at h2
                have hfne : d.1.fst ≠ 0 := by
                  intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
                exact (mul_eq_zero.mp h2).resolve_left hfne } := by
        refine sup_le ?_ ?_
        · rintro _ ⟨bU, rfl⟩
          rcases poly_unit_eq_C (Units.map eB.symm.toMonoidHom bU) with ⟨c, hc⟩
          change (jet bU.1).snd = 0
          change (eB.symm bU.1).derivative.eval 0 = 0
          have hbe : eB.symm bU.1 = Polynomial.C (c : k) := hc
          rw [hbe, Polynomial.derivative_C, Polynomial.eval_zero]
        · rintro _ ⟨uA, rfl⟩
          rcases Ideal.Quotient.mk_surjective uA.1 with ⟨a, ha⟩
          have hval : qEquiv ((Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1) =
              jet (incl hAB a) := by
            change qEquiv (mkIA_to_BI hAB I uA.1) = jet (incl hAB a)
            rw [← ha]
            rfl
          change (qEquiv ((Units.map (mkIA_to_BI hAB I).toMonoidHom uA).1)).snd = 0
          rw [hval]
          rcases a.2 with ⟨g, hg, hgeq⟩
          have heqg : eB.symm (incl hAB a) = g := by
            apply eB.injective
            rw [eB.apply_symm_apply]
            exact Subtype.ext hgeq.symm
          change (eB.symm (incl hAB a)).derivative.eval 0 = 0
          rw [heqg]
          exact hg
      exact hle hu
    · intro hs0
      have hfne : (uEquiv u).1.fst ≠ 0 := by
        intro h0
        have h1 : (uEquiv u).1.fst * (uEquiv u).inv.fst = 1 :=
          congrArg Dual.fst (uEquiv u).val_inv
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      let c : kˣ := Units.mk0 (uEquiv u).1.fst hfne
      let bU : (polySubring k)ˣ := Units.map eB.toMonoidHom (Units.map Polynomial.C.toMonoidHom c)
      have hu_eq : u = Units.map (Ideal.Quotient.mk I).toMonoidHom bU := by
        apply uEquiv.injective
        apply Units.ext
        have h1 : (uEquiv (Units.map (Ideal.Quotient.mk I).toMonoidHom bU)).1 =
            jet (eB (Polynomial.C (c : k))) := rfl
        rw [h1]
        have h2 : jet (eB (Polynomial.C (c : k))) = Dual.mk (c : k) 0 := by
          change Dual.mk ((eB.symm (eB (Polynomial.C (c : k)))).eval 0)
            ((eB.symm (eB (Polynomial.C (c : k)))).derivative.eval 0) = Dual.mk (c : k) 0
          rw [eB.symm_apply_apply]
          simp
        rw [h2]
        cases hdu : (uEquiv u).1 with
        | mk a b =>
          have hb0 : b = 0 := by simpa [hdu] using hs0
          have ha : a = (c : k) := by simp [c, hdu]
          rw [ha, hb0]
      rw [hu_eq]
      exact Subgroup.mem_sup_left ⟨bU, rfl⟩
  let embDual : Multiplicative k →* (Dual k)ˣ :=
    { toFun := fun t =>
        { val := ⟨1, Multiplicative.toAdd t⟩
          inv := ⟨1, -Multiplicative.toAdd t⟩
          val_inv := by change Dual.mk _ _ = Dual.mk 1 0; congr 1 <;> ring
          inv_val := by change Dual.mk _ _ = Dual.mk 1 0; congr 1 <;> ring }
      map_one' := by
        apply Units.ext
        change Dual.mk 1 (Multiplicative.toAdd (1 : Multiplicative k)) = Dual.mk 1 0
        simp
      map_mul' := fun s t => by
        apply Units.ext
        change Dual.mk 1 (Multiplicative.toAdd (s * t)) =
          Dual.mk (1 * 1) (1 * Multiplicative.toAdd t + Multiplicative.toAdd s * 1)
        simp [add_comm] }
  let emb : Multiplicative k →* (polySubring k ⧸ I)ˣ :=
    uEquiv.symm.toMonoidHom.comp embDual
  let φ : Multiplicative k →* (picPullback hAB).ker := f.comp emb
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro t ht
    have hmem : emb t ∈ conductorSubgroup hAB I := by
      rw [← hf_ker, MonoidHom.mem_ker]; exact ht
    have hs := (hsnd0 (emb t)).mp hmem
    have heq : uEquiv (emb t) = embDual t := uEquiv.apply_symm_apply (embDual t)
    rw [heq] at hs
    change Multiplicative.toAdd t = 0 at hs
    exact Multiplicative.toAdd.injective hs
  · intro g
    rcases hf_surj g with ⟨u, rfl⟩
    let d := uEquiv u
    have hfne : d.1.fst ≠ 0 := by
      intro h0
      have h1 : d.1.fst * d.inv.fst = 1 := congrArg Dual.fst d.val_inv
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    let t : Multiplicative k := Multiplicative.ofAdd (d.1.fst⁻¹ * d.1.snd)
    refine ⟨t, ?_⟩
    have hdiff : emb t * u⁻¹ ∈ conductorSubgroup hAB I := by
      rw [hsnd0]
      have h1 : uEquiv (emb t * u⁻¹) = embDual t * d⁻¹ := by
        rw [map_mul, map_inv]
        congr 1
        exact uEquiv.apply_symm_apply (embDual t)
      rw [h1]
      have hdinv_fst : d.1.fst * d.inv.fst = 1 := congrArg Dual.fst d.val_inv
      have hdinv_snd : d.1.fst * d.inv.snd + d.1.snd * d.inv.fst = 0 :=
        congrArg Dual.snd d.val_inv
      change (1 : k) * d.inv.snd + (d.1.fst⁻¹ * d.1.snd) * d.inv.fst = 0
      have hmul : d.1.fst * ((1 : k) * d.inv.snd + (d.1.fst⁻¹ * d.1.snd) * d.inv.fst) = 0 := by
        calc d.1.fst * ((1 : k) * d.inv.snd + (d.1.fst⁻¹ * d.1.snd) * d.inv.fst)
            = d.1.fst * d.inv.snd + (d.1.fst * d.1.fst⁻¹) * d.1.snd * d.inv.fst := by ring
          _ = d.1.fst * d.inv.snd + d.1.snd * d.inv.fst := by rw [mul_inv_cancel₀ hfne, one_mul]
          _ = 0 := hdinv_snd
      exact (mul_eq_zero.mp hmul).resolve_left hfne
    have hker : f (emb t * u⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, hf_ker]; exact hdiff
    rw [map_mul, map_inv, mul_inv_eq_one] at hker
    exact hker

private lemma charP_torsion_of_equiv {k G : Type*} [Field k] [Group G]
    (p : ℕ) [CharP k p] (hp : 0 < p) (e : Multiplicative k ≃* G) :
    (∀ g : G, g ^ p = 1) ∧ IsMulTorsion G := by
  have hpow : ∀ g : G, g ^ p = 1 := by
    intro g
    obtain ⟨x, rfl⟩ := e.surjective g
    have hx : x ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul]
    rw [← map_pow, hx, map_one]
  exact ⟨hpow, fun g => isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, hpow g⟩⟩

end NodalAndCuspidal

end OMA.P_mo_420572

theorem OMA.solution : type_of% @OMA.S_mo_420572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ A B hAB I hI hloc
    exact ⟨OMA.P_mo_420572.conductorMap hAB I hI,
      OMA.P_mo_420572.conductorMap_surjective hAB I hI hloc,
      OMA.P_mo_420572.conductorMap_ker hAB I hI⟩
  · intro K _ A g
    apply Subtype.ext
    have hker : picPullback (le_refl A) g.1 = 1 := g.2
    have hid : ∀ q : Pic A, picPullback (le_refl A) q = q := by
      intro q
      rcases QuotientGroup.mk_surjective q with ⟨J, rfl⟩
      change QuotientGroup.mk (extUnit (le_refl A) J) = QuotientGroup.mk J
      congr 1
      apply Units.ext
      change Submodule.span A (J.val : Set K) = J.val
      exact Submodule.span_eq J.val
    rw [hid] at hker
    exact hker
  · intro K _ A B hAB I hI hloc htor g
    rcases OMA.P_mo_420572.conductorMap_surjective hAB I hI hloc g with ⟨u, rfl⟩
    have hu : IsOfFinOrder u := htor u
    rw [isOfFinOrder_iff_pow_eq_one] at hu ⊢
    rcases hu with ⟨n, hn, hpow⟩
    exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  · intro k _
    exact OMA.P_mo_420572.nodal_iso k
  · intro htor
    rcases OMA.P_mo_420572.nodal_iso ℚ with ⟨e⟩
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    have hfin : IsOfFinOrder (e u2) := htor (e u2)
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    rcases hfin with ⟨n, hn, hpow⟩
    have hpow2 : u2 ^ n = 1 := e.injective (by rw [map_pow, hpow, map_one])
    have hq2 : (2 : ℚ) ^ n = 1 := congrArg Units.val hpow2
    have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
    linarith
  · intro k _
    exact OMA.P_mo_420572.cuspidal_iso k
  · intro k _ _ htor
    rcases OMA.P_mo_420572.cuspidal_iso k with ⟨e⟩
    let u1 : Multiplicative k := Multiplicative.ofAdd (1 : k)
    have hfin : IsOfFinOrder (e u1) := htor (e u1)
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    rcases hfin with ⟨n, hn, hpow⟩
    have hpow1 : u1 ^ n = 1 := e.injective (by rw [map_pow, hpow, map_one])
    have hadd : (n : ℕ) • (1 : k) = 0 := congrArg Multiplicative.toAdd hpow1
    rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hadd
    exact (Nat.ne_of_gt hn) hadd
  · intro k _ p _ hp
    rcases OMA.P_mo_420572.cuspidal_iso k with ⟨e⟩
    exact OMA.P_mo_420572.charP_torsion_of_equiv p hp e
