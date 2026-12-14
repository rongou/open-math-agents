import OMAStatements.S_mo_267277
import Mathlib.Tactic.Group

open OMA.S_mo_267277

private lemma smul_mk {G : Type*} [Group G] (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = ((g * a : G) : G ⧸ H) :=
  rfl

private def rightMulQuot {G : Type*} [Group G] (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) (x : G ⧸ H) : G ⧸ H :=
  Quotient.liftOn' x (fun g => ((g * n.1⁻¹ : G) : G ⧸ H)) fun g₁ g₂ hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel
    change ((g₁ * n.1⁻¹ : G) : G ⧸ H) = ((g₂ * n.1⁻¹ : G) : G ⧸ H)
    rw [QuotientGroup.eq]
    have h1 : (g₁ * n.1⁻¹)⁻¹ * (g₂ * n.1⁻¹) = n.1 * (g₁⁻¹ * g₂) * n.1⁻¹ := by group
    rw [h1]
    exact (Subgroup.mem_normalizer_iff.mp n.2 (g₁⁻¹ * g₂)).mp hrel

private def rightMulPerm {G : Type*} [Group G] (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) : Equiv.Perm (G ⧸ H) where
  toFun := rightMulQuot H n
  invFun := rightMulQuot H n⁻¹
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      change ((g * n.1⁻¹ * (n.1⁻¹)⁻¹ : G) : G ⧸ H) = (g : G ⧸ H)
      simp
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      change ((g * (n.1⁻¹)⁻¹ * n.1⁻¹ : G) : G ⧸ H) = (g : G ⧸ H)
      simp

private def normToAutG {G : Type*} [Group G] (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) →* autG G H where
  toFun n := ⟨rightMulPerm H n, fun g x => by
    induction x using QuotientGroup.induction_on with
    | H a =>
      change ((g * a * n.1⁻¹ : G) : G ⧸ H) = g • ((a * n.1⁻¹ : G) : G ⧸ H)
      rw [smul_mk, mul_assoc]⟩
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H a =>
      change ((a * (1 : G)⁻¹ : G) : G ⧸ H) = (a : G ⧸ H)
      simp
  map_mul' n₁ n₂ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H a =>
      change ((a * (n₁.1 * n₂.1)⁻¹ : G) : G ⧸ H) = ((a * n₂.1⁻¹ * n₁.1⁻¹ : G) : G ⧸ H)
      rw [mul_inv_rev, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_267277.main := by
  intro G _ H
  dsimp only
  have : (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal :=
    ⟨fun h hh n => (Subgroup.mem_normalizer_iff.mp n.2 h.1).mp hh⟩
  let φ := normToAutG H
  have hker : φ.ker = H.subgroupOf (Subgroup.normalizer (H : Set G)) := by
    ext n
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hn
      have h1 : (φ n).1 ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        rw [hn]
        rfl
      change (((1 : G) * n.1⁻¹ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h1
      rw [one_mul, QuotientGroup.eq, inv_inv, mul_one] at h1
      exact h1
    · intro hn
      ext x
      induction x using QuotientGroup.induction_on with
      | H a =>
        change ((a * n.1⁻¹ : G) : G ⧸ H) = (a : G ⧸ H)
        rw [QuotientGroup.eq]
        have : (a * n.1⁻¹)⁻¹ * a = n.1 := by group
        rw [this]
        exact hn
  have hsurj : Function.Surjective φ := by
    intro μ
    obtain ⟨a, ha⟩ := Quotient.exists_rep (μ.1 ((1 : G) : G ⧸ H))
    have ha' : μ.1 ((1 : G) : G ⧸ H) = (a : G ⧸ H) := ha.symm
    have hnorm : a⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have h1 : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
          rw [smul_mk, mul_one, QuotientGroup.eq, mul_one]
          exact H.inv_mem hh
        have h2 : ((h * a : G) : G ⧸ H) = (a : G ⧸ H) := by
          rw [← smul_mk, ← ha', ← μ.2 h _, h1, ha']
        rw [QuotientGroup.eq] at h2
        have h3 : (h * a)⁻¹ * a = (a⁻¹ * h * a)⁻¹ := by group
        rw [h3] at h2
        simpa using H.inv_mem h2
      · intro hh
        have h2 : ((h * a : G) : G ⧸ H) = (a : G ⧸ H) := by
          rw [QuotientGroup.eq]
          have h3 : (h * a)⁻¹ * a = (a⁻¹ * h * a)⁻¹ := by group
          rw [h3]
          exact H.inv_mem (by simpa using hh)
        have h3 : μ.1 (h • ((1 : G) : G ⧸ H)) = μ.1 ((1 : G) : G ⧸ H) := by
          rw [μ.2 h _, ha', smul_mk, h2]
        have h4 := μ.1.injective h3
        rw [smul_mk, mul_one, QuotientGroup.eq, mul_one] at h4
        simpa using H.inv_mem h4
    refine ⟨⟨a⁻¹, hnorm⟩, ?_⟩
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change ((g * (a⁻¹)⁻¹ : G) : G ⧸ H) = μ.1 (g : G ⧸ H)
      rw [inv_inv, ← smul_mk, ← ha', ← μ.2 g _, smul_mk, mul_one]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
