import OMAStatements.S_mo_409525

namespace OMA.P_mo_409525

open OMA.S_mo_409525

-- ============================================================================
-- Basic GroupAlg Helpers & Algebra Properties
-- ============================================================================

private theorem ga_ext {K G : Type*} {a b : GroupAlg K G} (h : ∀ x, a.coeff x = b.coeff x) :
    a = b := by
  rcases a with ⟨fa⟩
  rcases b with ⟨fb⟩
  apply congrArg GroupAlg.mk
  funext x
  exact h x

private theorem coeff_zero {K G : Type*} [Zero K] (x : G) :
    (0 : GroupAlg K G).coeff x = 0 := rfl

private theorem coeff_one {K G : Type*} [Zero K] [One K] [Group G] [DecidableEq G] (x : G) :
    (1 : GroupAlg K G).coeff x = if x = 1 then 1 else 0 := rfl

private theorem coeff_add {K G : Type*} [Add K] (a b : GroupAlg K G) (x : G) :
    (a + b).coeff x = a.coeff x + b.coeff x := rfl

private theorem coeff_smul {K G : Type*} [Mul K] (c : K) (a : GroupAlg K G) (x : G) :
    (c • a).coeff x = c * a.coeff x := rfl

private theorem coeff_mul {K G : Type*} [CommRing K] [Group G] [Fintype G]
    (a b : GroupAlg K G) (x : G) :
    (a * b).coeff x = ∑ y : G, a.coeff y * b.coeff (y⁻¹ * x) := rfl

private theorem coeff_sum {K G ι : Type*} [AddCommGroup K] (s : Finset ι)
    (f : ι → GroupAlg K G) (x : G) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, ih]

private theorem smul_mul_ga {K G : Type*} [CommRing K] [Group G] [Fintype G] [DecidableEq G]
    (c : K) (a b : GroupAlg K G) : (c • a) * b = c • (a * b) := by
  apply ga_ext; intro x
  simp only [coeff_mul, coeff_smul, mul_assoc, Finset.mul_sum]

private theorem mul_smul_ga {K G : Type*} [CommRing K] [Group G] [Fintype G] [DecidableEq G]
    (c : K) (a b : GroupAlg K G) : a * (c • b) = c • (a * b) := by
  apply ga_ext; intro x
  simp only [coeff_mul, coeff_smul, mul_left_comm, Finset.mul_sum]

private theorem smul_add_ga {K G : Type*} [CommRing K] (c : K) (a b : GroupAlg K G) :
    c • (a + b) = c • a + c • b := by
  apply ga_ext; intro x
  simp only [coeff_smul, coeff_add, mul_add]

private theorem add_smul_ga {K G : Type*} [CommRing K] (c d : K) (a : GroupAlg K G) :
    (c + d) • a = c • a + d • a := by
  apply ga_ext; intro x
  simp only [coeff_smul, coeff_add, add_mul]

private theorem zero_smul_ga {K G : Type*} [CommRing K] (a : GroupAlg K G) :
    (0 : K) • a = 0 := by
  apply ga_ext; intro x
  simp only [coeff_smul, coeff_zero, zero_mul]

private theorem one_smul_ga {K G : Type*} [CommRing K] (a : GroupAlg K G) :
    (1 : K) • a = a := by
  apply ga_ext; intro x
  simp only [coeff_smul, one_mul]

private theorem smul_zero_ga {K G : Type*} [CommRing K] (c : K) :
    c • (0 : GroupAlg K G) = 0 := by
  apply ga_ext; intro x
  simp only [coeff_smul, coeff_zero, mul_zero]

private theorem smul_smul_ga {K G : Type*} [CommRing K] (a b : K) (x : GroupAlg K G) :
    a • (b • x) = (a * b) • x := by
  apply ga_ext; intro g
  simp only [coeff_smul, mul_assoc]

private theorem smul_sum_ga {K G ι : Type*} [CommRing K] (c : K) (s : Finset ι)
    (f : ι → GroupAlg K G) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply ga_ext; intro x
    simp [coeff_smul, coeff_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add_ga, ih]

private theorem basis_mul_basis {K G : Type*} [CommRing K] [Group G] [Fintype G] [DecidableEq G]
    (g h : G) :
    (GroupAlg.basis g : GroupAlg K G) * GroupAlg.basis h = GroupAlg.basis (g * h) := by
  apply ga_ext; intro x
  simp only [coeff_mul, GroupAlg.basis]
  have hsum : ∀ y : G, ((if y = g then (1 : K) else 0) *
      if y⁻¹ * x = h then 1 else 0) = if y = g then (if g⁻¹ * x = h then 1 else 0) else 0 := by
    intro y
    by_cases hy : y = g
    · subst hy; simp
    · simp [hy]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hiff : g⁻¹ * x = h ↔ x = g * h := by
    constructor
    · intro h1; rw [← h1, mul_inv_cancel_left]
    · intro h1; subst h1; simp
  simp [hiff]

private theorem ga_eq_sum_basis {K G : Type*} [CommRing K] [Group G] [Fintype G] [DecidableEq G]
    (a : GroupAlg K G) : a = ∑ g : G, a.coeff g • GroupAlg.basis g := by
  apply ga_ext; intro x
  rw [coeff_sum]
  have hsum : ∀ g : G, (a.coeff g • (GroupAlg.basis g : GroupAlg K G)).coeff x =
      if g = x then a.coeff x else 0 := by
    intro g
    simp only [coeff_smul, GroupAlg.basis]
    by_cases hg : g = x
    · subst hg; simp
    · have hx : x ≠ g := fun h => hg h.symm
      simp [hg, hx]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

-- ============================================================================
-- Part 1: General Structure & Orbit-Sum Basis
-- ============================================================================

private theorem part1_smul_mem (k n : Nat) (c : ℂ)
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)))
    (hα : α ∈ invSubalg k n) : c • α ∈ invSubalg k n := by
  intro π
  apply ga_ext; intro σ
  change c * α.coeff (diagConj π⁻¹ σ) = c * α.coeff σ
  have h := congrFun (congrArg GroupAlg.coeff (hα π)) σ
  exact congrArg (c * ·) h

private theorem part1_conjAct_eq (k n : Nat) (π : Equiv.Perm (Fin k))
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    conjAct π α = diagEmbed π * α * diagEmbed π⁻¹ := by
  apply ga_ext; intro σ
  change α.coeff (diagConj π⁻¹ σ) =
    ∑ u : Fin n → Equiv.Perm (Fin k),
      (∑ y : Fin n → Equiv.Perm (Fin k),
        (diagEmbed π).coeff y * α.coeff (y⁻¹ * u)) *
      (diagEmbed π⁻¹).coeff (u⁻¹ * σ)
  have hinner : ∀ u : Fin n → Equiv.Perm (Fin k),
      (∑ y : Fin n → Equiv.Perm (Fin k),
        (diagEmbed π).coeff y * α.coeff (y⁻¹ * u)) =
      α.coeff ((fun _ => π)⁻¹ * u) := by
    intro u
    simp only [diagEmbed, GroupAlg.basis, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have houter : ∀ u : Fin n → Equiv.Perm (Fin k),
      (α.coeff ((fun _ => π)⁻¹ * u) * (diagEmbed π⁻¹).coeff (u⁻¹ * σ)) =
      if u = σ * (fun _ => π) then α.coeff ((fun _ => π)⁻¹ * (σ * (fun _ => π))) else 0 := by
    intro u
    simp only [diagEmbed, GroupAlg.basis]
    have hiff : u⁻¹ * σ = (fun _ => π⁻¹) ↔ u = σ * (fun _ => π) := by
      constructor
      · intro h
        have h1 : u⁻¹ = (fun _ => π⁻¹) * σ⁻¹ := eq_mul_inv_of_mul_eq h
        have h2 : u = ((fun _ => π⁻¹) * σ⁻¹)⁻¹ := inv_injective (by simpa using h1)
        rw [h2, mul_inv_rev, inv_inv]
        rfl
      · intro h
        subst h
        funext i
        simp [mul_assoc]
    by_cases hu : u = σ * (fun _ => π)
    · subst hu
      have h1 : (σ * fun _ => π)⁻¹ * σ = (fun _ => π⁻¹) := hiff.mpr rfl
      rw [if_pos h1, if_pos rfl, mul_one]
    · have h1 : u⁻¹ * σ ≠ (fun _ => π⁻¹) := fun h => hu (hiff.mp h)
      rw [if_neg h1, if_neg hu, mul_zero]
  simp_rw [houter]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  congr 1

private theorem diagEmbed_mul_inv (k n : Nat) (π : Equiv.Perm (Fin k)) :
    (diagEmbed π : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * diagEmbed π⁻¹ = 1 := by
  rw [diagEmbed, diagEmbed, basis_mul_basis]
  have h : (fun (_ : Fin n) => π) * (fun _ => π⁻¹) = 1 := by
    funext i; simp
  rw [h]
  rfl

private theorem diagEmbed_inv_mul (k n : Nat) (π : Equiv.Perm (Fin k)) :
    (diagEmbed π⁻¹ : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * diagEmbed π = 1 := by
  rw [diagEmbed, diagEmbed, basis_mul_basis]
  have h : (fun (_ : Fin n) => π⁻¹) * (fun _ => π) = 1 := by
    funext i; simp
  rw [h]
  rfl

private theorem part1_mem_iff_comm (k n : Nat)
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    α ∈ invSubalg k n ↔ ∀ π : Equiv.Perm (Fin k), α * diagEmbed π = diagEmbed π * α := by
  constructor
  · intro hα π
    have h := hα π
    rw [part1_conjAct_eq] at h
    calc α * diagEmbed π
        = (diagEmbed π * α * diagEmbed π⁻¹) * diagEmbed π := by rw [h]
      _ = diagEmbed π * α * (diagEmbed π⁻¹ * diagEmbed π) := by simp [mul_assoc]
      _ = diagEmbed π * α := by rw [diagEmbed_inv_mul, mul_one]
  · intro hcomm π
    rw [part1_conjAct_eq, ← hcomm π, mul_assoc, diagEmbed_mul_inv, mul_one]

private theorem part1_mem_iff_orbit (k n : Nat)
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    α ∈ invSubalg k n ↔
      ∀ (π : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)),
        α.coeff (diagConj π σ) = α.coeff σ := by
  constructor
  · intro hα π σ
    have h := congrFun (congrArg GroupAlg.coeff (hα π⁻¹)) σ
    have heq : diagConj (π⁻¹)⁻¹ σ = diagConj π σ := by
      funext i; simp [diagConj]
    change α.coeff (diagConj (π⁻¹)⁻¹ σ) = α.coeff σ at h
    rwa [heq] at h
  · intro horb π
    apply ga_ext; intro σ
    exact horb π⁻¹ σ

private theorem mem_orbitFinset_self {k n : Nat} (σ : Fin n → Equiv.Perm (Fin k)) :
    σ ∈ orbitFinset σ := by
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨1, by funext i; simp [diagConj]⟩

private theorem orbitFinset_eq_of_mem {k n : Nat}
    {σ₁ σ₂ : Fin n → Equiv.Perm (Fin k)} (h : σ₁ ∈ orbitFinset σ₂) :
    orbitFinset σ₁ = orbitFinset σ₂ := by
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨π₀, rfl⟩ := h
  ext τ
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨π * π₀, ?_⟩
    funext i; simp [diagConj, mul_assoc]
  · rintro ⟨π, rfl⟩
    refine ⟨π * π₀⁻¹, ?_⟩
    funext i; simp [diagConj, mul_assoc]

private theorem part1_orbit_basis (k n : Nat) :
    let orbits : Finset (Finset (Fin n → Equiv.Perm (Fin k))) :=
      (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset
    ∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))), α ∈ invSubalg k n →
      ∃! c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ,
        (∀ O ∉ orbits, c O = 0) ∧
        α = ∑ O ∈ orbits, c O • orbitSum O := by
  intro orbits α hα
  have horb := (part1_mem_iff_orbit k n α).mp hα
  let c₀ : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ := fun O =>
    if O ∈ orbits then (∑ σ ∈ O, α.coeff σ) / (O.card : ℂ) else 0
  refine ⟨c₀, ⟨fun O hO => if_neg hO, ?_⟩, ?_⟩
  · apply ga_ext; intro σ
    rw [coeff_sum]
    have hOσ : orbitFinset σ ∈ orbits :=
      Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    have hterm : ∀ O ∈ orbits, (c₀ O • orbitSum O).coeff σ =
        if O = orbitFinset σ then α.coeff σ else 0 := by
      intro O hO
      simp only [coeff_smul, orbitSum]
      by_cases heq : O = orbitFinset σ
      · subst heq
        rw [if_pos (mem_orbitFinset_self σ), if_pos rfl]
        simp only [c₀, if_pos hOσ]
        have hconst : ∀ τ ∈ orbitFinset σ, α.coeff τ = α.coeff σ := by
          intro τ hτ
          simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hτ
          obtain ⟨π, rfl⟩ := hτ
          exact horb π σ
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hne0 : ((orbitFinset σ).card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨σ, mem_orbitFinset_self σ⟩).ne'
        rw [mul_comm ↑(orbitFinset σ).card (α.coeff σ), mul_div_cancel_right₀ _ hne0, mul_one]
      · have hnot : σ ∉ O := by
          intro h1
          apply heq
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hO
          exact (orbitFinset_eq_of_mem h1).symm
        simp [hnot, heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hOσ]
  · intro c ⟨hc_out, hc_eq⟩
    funext O
    by_cases hO : O ∈ orbits
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hO
      have heval := congrFun (congrArg GroupAlg.coeff hc_eq) σ
      rw [coeff_sum] at heval
      have hterm : ∀ O' ∈ orbits, (c O' • orbitSum O').coeff σ =
          if O' = orbitFinset σ then c (orbitFinset σ) else 0 := by
        intro O' hO'
        simp only [coeff_smul, orbitSum]
        by_cases heq : O' = orbitFinset σ
        · subst heq; simp [mem_orbitFinset_self σ]
        · have hnot : σ ∉ O' := by
            intro h1
            apply heq
            obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hO'
            exact (orbitFinset_eq_of_mem h1).symm
          simp [hnot, heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hO] at heval
      have hc0 : c₀ (orbitFinset σ) = α.coeff σ := by
        simp only [c₀, if_pos hO]
        have hconst : ∀ τ ∈ orbitFinset σ, α.coeff τ = α.coeff σ := by
          intro τ hτ
          simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hτ
          obtain ⟨π, rfl⟩ := hτ
          exact horb π σ
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hne0 : ((orbitFinset σ).card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨σ, mem_orbitFinset_self σ⟩).ne'
        rw [mul_comm]
        exact mul_div_cancel_right₀ _ hne0
      rw [hc0, heval]
    · simp [c₀, hO, hc_out O hO]

private theorem part1_proof :
    ∀ (k n : Nat),
      (∀ (c : ℂ) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n → c • α ∈ invSubalg k n) ∧
      (∀ (π : Equiv.Perm (Fin k)) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        conjAct π α = diagEmbed π * α * diagEmbed π⁻¹) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔ ∀ π : Equiv.Perm (Fin k), α * diagEmbed π = diagEmbed π * α) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔
          ∀ (π : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)),
            α.coeff (diagConj π σ) = α.coeff σ) ∧
      (let orbits : Finset (Finset (Fin n → Equiv.Perm (Fin k))) :=
        (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset
       ∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))), α ∈ invSubalg k n →
        ∃! c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ,
          (∀ O ∉ orbits, c O = 0) ∧
          α = ∑ O ∈ orbits, c O • orbitSum O) :=
  fun k n =>
    ⟨part1_smul_mem k n, part1_conjAct_eq k n, part1_mem_iff_comm k n,
     part1_mem_iff_orbit k n, part1_orbit_basis k n⟩

-- ============================================================================
-- Part 2: General Central Idempotent Product Formula
-- ============================================================================

private theorem tensorAlg_mul {k n : Nat}
    (f g : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    tensorAlg f * tensorAlg g = tensorAlg (fun r => f r * g r) := by
  apply ga_ext; intro σ
  simp only [coeff_mul, tensorAlg]
  have hprod : ∀ y : Fin n → Equiv.Perm (Fin k),
      (∏ i : Fin n, (f i).coeff (y i)) * (∏ i : Fin n, (g i).coeff ((y⁻¹ * σ) i)) =
      ∏ i : Fin n, (f i).coeff (y i) * (g i).coeff ((y i)⁻¹ * σ i) := by
    intro y
    rw [← Finset.prod_mul_distrib]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i y => (f i).coeff y * (g i).coeff (y⁻¹ * σ i))]

private theorem tensorAlg_one {k n : Nat} :
    tensorAlg (fun _ : Fin n => (1 : GroupAlg ℂ (Equiv.Perm (Fin k)))) = 1 := by
  apply ga_ext; intro σ
  simp only [tensorAlg, coeff_one]
  by_cases h : σ = 1
  · subst h; simp
  · have hex : ∃ i : Fin n, σ i ≠ 1 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private theorem tensorAlg_sum {k n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    (∑ idx : Fin n → ι, tensorAlg (fun r => e (idx r))) =
    tensorAlg (fun _ => ∑ i : ι, e i) := by
  apply ga_ext; intro σ
  rw [coeff_sum]
  simp only [tensorAlg, coeff_sum]
  exact (Fintype.prod_sum (fun r i => (e i).coeff (σ r))).symm

private theorem tensorAlg_central_of_central {k n : Nat}
    (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k)))
    (hf : ∀ r, ∀ a : GroupAlg ℂ (Equiv.Perm (Fin k)), f r * a = a * f r)
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    tensorAlg f * α = α * tensorAlg f := by
  rw [ga_eq_sum_basis α]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_ga, smul_mul_ga]
  refine Finset.sum_congr rfl fun σ _ => congrArg (α.coeff σ • ·) ?_
  have hbasis : (GroupAlg.basis σ : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
      tensorAlg (fun r => GroupAlg.basis (σ r)) := by
    apply ga_ext; intro τ
    simp only [GroupAlg.basis, tensorAlg]
    by_cases h : τ = σ
    · subst h; simp
    · have hex : ∃ r : Fin n, τ r ≠ σ r := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      rw [if_neg h]
      have hz : (GroupAlg.basis (σ r₀) : GroupAlg ℂ (Equiv.Perm (Fin k))).coeff (τ r₀) = 0 := by simp [GroupAlg.basis, hr₀]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) hz
  rw [hbasis, tensorAlg_mul, tensorAlg_mul]
  congr 1
  funext r
  exact hf r (GroupAlg.basis (σ r))

private theorem diagAlg_mul {k n : Nat}
    (a b : GroupAlg ℂ (Equiv.Perm (Fin k))) :
    (diagAlg a : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * diagAlg b = diagAlg (a * b) := by
  simp only [diagAlg, Finset.sum_mul, Finset.mul_sum, smul_mul_ga, mul_smul_ga, diagEmbed,
    basis_mul_basis]
  have hmul : ∀ π₁ π₂ : Equiv.Perm (Fin k),
      (fun (_ : Fin n) => π₁) * (fun _ => π₂) = (fun _ => π₁ * π₂) := fun _ _ => rfl
  simp_rw [hmul]
  have hsmul : ∀ (c d : ℂ) (x : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
      c • (d • x) = (c * d) • x := by
    intro c d x; apply ga_ext; intro σ; simp [coeff_smul, mul_assoc]
  simp_rw [hsmul]
  apply ga_ext; intro σ
  simp only [coeff_sum, coeff_smul, coeff_mul, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π₁ _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft π₁) _ _ fun π₂ => ?_
  change b.coeff π₂ * a.coeff π₁ * (GroupAlg.basis (fun _ => π₁ * π₂) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))).coeff σ =
    a.coeff π₁ * b.coeff (π₁⁻¹ * (π₁ * π₂)) * (GroupAlg.basis (fun _ => π₁ * π₂) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))).coeff σ
  rw [inv_mul_cancel_left, mul_comm (b.coeff π₂) (a.coeff π₁)]

private theorem diagAlg_zero {k n : Nat} :
    (diagAlg (0 : GroupAlg ℂ (Equiv.Perm (Fin k))) :
      GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = 0 := by
  apply ga_ext; intro σ
  simp [diagAlg, coeff_sum, coeff_smul, coeff_zero]

private theorem diagAlg_one {k n : Nat} :
    (diagAlg (1 : GroupAlg ℂ (Equiv.Perm (Fin k))) :
      GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = 1 := by
  apply ga_ext; intro σ
  simp only [diagAlg, coeff_sum, coeff_smul, coeff_one, ite_mul, one_mul, zero_mul]
  have hsum : ∀ π : Equiv.Perm (Fin k),
      (if π = 1 then (diagEmbed π : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))).coeff σ else 0) =
      if π = 1 then (1 : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))).coeff σ else 0 := by
    intro π
    split_ifs with h
    · subst h; rfl
    · rfl
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private theorem diagAlg_sum {k n : Nat} {ι : Type*} [Fintype ι]
    (e : ι → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    (∑ i : ι, (diagAlg (e i) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)))) =
    diagAlg (∑ i : ι, e i) := by
  apply ga_ext; intro σ
  simp only [diagAlg, coeff_sum, coeff_smul, Finset.sum_mul]
  exact Finset.sum_comm

private theorem diagAlg_comm_invSubalg {k n : Nat}
    (g : GroupAlg ℂ (Equiv.Perm (Fin k)))
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) (hα : α ∈ invSubalg k n) :
    (diagAlg g : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * α = α * diagAlg g := by
  simp only [diagAlg, Finset.sum_mul, Finset.mul_sum, smul_mul_ga, mul_smul_ga]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hcomm := (part1_mem_iff_comm k n α).mp hα π
  rw [hcomm]

private theorem tensorAlg_zero {k n : Nat} (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k)))
    (r : Fin n) (hr : f r = 0) :
    tensorAlg f = 0 := by
  apply ga_ext; intro σ
  simp only [tensorAlg, coeff_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr, coeff_zero])

private theorem part2_proof :
    ∀ (k n m : Nat) (e : Fin m → GroupAlg ℂ (Equiv.Perm (Fin k))),
      (∀ i, IsCentralIdempotent (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) →
      (∑ i : Fin m, e i) = 1 →
      ∃ P : (Fin n → Fin m) → Fin m → invSubalg k n,
        (∀ idx j, (P idx j : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
          tensorAlg (fun r => e (idx r)) * diagAlg (e j)) ∧
        (∀ idx j, IsCentralIdempotent (P idx j)) ∧
        (∀ idx₁ j₁ idx₂ j₂, (idx₁, j₁) ≠ (idx₂, j₂) → P idx₁ j₁ * P idx₂ j₂ = 0) ∧
        (∑ idx : Fin n → Fin m, ∑ j : Fin m, P idx j) = 1 := by
  intro k n m e he_ci he_orth he_sum
  have hPmem : ∀ (idx : Fin n → Fin m) (j : Fin m),
      tensorAlg (fun r => e (idx r)) * diagAlg (e j) ∈ invSubalg k n := by
    intro idx j
    rw [part1_mem_iff_comm]
    intro π
    have ht : tensorAlg (fun r => e (idx r)) * diagEmbed π =
        diagEmbed π * tensorAlg (fun r => e (idx r)) :=
      tensorAlg_central_of_central _ (fun r => (he_ci (idx r)).2) (diagEmbed π)
    have hd : (diagAlg (e j) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * diagEmbed π =
        diagEmbed π * diagAlg (e j) := by
      have hde : (diagEmbed π : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
          diagAlg (GroupAlg.basis π) := by
        apply ga_ext; intro σ
        simp only [diagAlg, coeff_sum, coeff_smul, GroupAlg.basis]
        have hsum : ∀ π' : Equiv.Perm (Fin k),
            ((if π' = π then (1 : ℂ) else 0) * (diagEmbed π').coeff σ) =
            if π' = π then (diagEmbed π).coeff σ else 0 := by
          intro π'; split_ifs with h
          · subst h; simp
          · simp
        simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hde, diagAlg_mul, diagAlg_mul, (he_ci j).2]
    calc (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) * diagEmbed π
        = tensorAlg (fun r => e (idx r)) * (diagAlg (e j) * diagEmbed π) := by rw [mul_assoc]
      _ = tensorAlg (fun r => e (idx r)) * (diagEmbed π * diagAlg (e j)) := by rw [hd]
      _ = (tensorAlg (fun r => e (idx r)) * diagEmbed π) * diagAlg (e j) := by rw [← mul_assoc]
      _ = (diagEmbed π * tensorAlg (fun r => e (idx r))) * diagAlg (e j) := by rw [ht]
      _ = diagEmbed π * (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) := by rw [mul_assoc]
  refine ⟨fun idx j => ⟨tensorAlg (fun r => e (idx r)) * diagAlg (e j), hPmem idx j⟩,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro idx j
    constructor
    · apply Subtype.ext
      change (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) *
        (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) =
        tensorAlg (fun r => e (idx r)) * diagAlg (e j)
      have hcomm : diagAlg (e j) * tensorAlg (fun r => e (idx r)) =
          tensorAlg (fun r => e (idx r)) * diagAlg (e j) :=
        (tensorAlg_central_of_central _ (fun r => (he_ci (idx r)).2) (diagAlg (e j))).symm
      calc (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) *
            (tensorAlg (fun r => e (idx r)) * diagAlg (e j))
          = tensorAlg (fun r => e (idx r)) * (diagAlg (e j) * tensorAlg (fun r => e (idx r))) *
            diagAlg (e j) := by simp [mul_assoc]
        _ = (tensorAlg (fun r => e (idx r)) * tensorAlg (fun r => e (idx r))) *
            (diagAlg (e j) * diagAlg (e j)) := by rw [hcomm]; simp [mul_assoc]
        _ = tensorAlg (fun r => e (idx r) * e (idx r)) * diagAlg (e j * e j) := by
            rw [tensorAlg_mul, diagAlg_mul]
        _ = tensorAlg (fun r => e (idx r)) * diagAlg (e j) := by
            congr 2
            · funext r; exact (he_ci (idx r)).1
            · exact (he_ci j).1
    · intro α
      apply Subtype.ext
      change (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) * α.1 =
        α.1 * (tensorAlg (fun r => e (idx r)) * diagAlg (e j))
      have ht := tensorAlg_central_of_central (fun r => e (idx r)) (fun r => (he_ci (idx r)).2) α.1
      have hd := diagAlg_comm_invSubalg (e j) α.1 α.2
      calc (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) * α.1
          = tensorAlg (fun r => e (idx r)) * (diagAlg (e j) * α.1) := by rw [mul_assoc]
        _ = tensorAlg (fun r => e (idx r)) * (α.1 * diagAlg (e j)) := by rw [hd]
        _ = (tensorAlg (fun r => e (idx r)) * α.1) * diagAlg (e j) := by rw [← mul_assoc]
        _ = (α.1 * tensorAlg (fun r => e (idx r))) * diagAlg (e j) := by rw [ht]
        _ = α.1 * (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) := by rw [mul_assoc]
  · intro idx₁ j₁ idx₂ j₂ hne
    apply Subtype.ext
    change (tensorAlg (fun r => e (idx₁ r)) * diagAlg (e j₁)) *
      (tensorAlg (fun r => e (idx₂ r)) * diagAlg (e j₂)) = 0
    have hcomm : diagAlg (e j₁) * tensorAlg (fun r => e (idx₂ r)) =
        tensorAlg (fun r => e (idx₂ r)) * diagAlg (e j₁) :=
      (tensorAlg_central_of_central _ (fun r => (he_ci (idx₂ r)).2) (diagAlg (e j₁))).symm
    have hmul : (tensorAlg (fun r => e (idx₁ r)) * diagAlg (e j₁)) *
        (tensorAlg (fun r => e (idx₂ r)) * diagAlg (e j₂)) =
        tensorAlg (fun r => e (idx₁ r) * e (idx₂ r)) * diagAlg (e j₁ * e j₂) := by
      calc (tensorAlg (fun r => e (idx₁ r)) * diagAlg (e j₁)) *
            (tensorAlg (fun r => e (idx₂ r)) * diagAlg (e j₂))
          = tensorAlg (fun r => e (idx₁ r)) * (diagAlg (e j₁) * tensorAlg (fun r => e (idx₂ r))) *
            diagAlg (e j₂) := by simp [mul_assoc]
        _ = (tensorAlg (fun r => e (idx₁ r)) * tensorAlg (fun r => e (idx₂ r))) *
            (diagAlg (e j₁) * diagAlg (e j₂)) := by rw [hcomm]; simp [mul_assoc]
        _ = tensorAlg (fun r => e (idx₁ r) * e (idx₂ r)) * diagAlg (e j₁ * e j₂) := by
            rw [tensorAlg_mul, diagAlg_mul]
    rw [hmul]
    by_cases hidx : idx₁ = idx₂
    · have hj : j₁ ≠ j₂ := fun h => hne (Prod.ext hidx h)
      rw [he_orth j₁ j₂ hj, diagAlg_zero, mul_zero]
    · have hex : ∃ r : Fin n, idx₁ r ≠ idx₂ r := by
        by_contra hall
        push Not at hall
        exact hidx (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      rw [tensorAlg_zero _ r₀ (he_orth _ _ hr₀), zero_mul]
  · apply Subtype.ext
    rw [Subring.coe_one]
    simp only [AddSubmonoidClass.coe_finsetSum]
    change ∑ idx : Fin n → Fin m, ∑ j : Fin m,
        tensorAlg (fun r => e (idx r)) * diagAlg (e j) = 1
    have hinner : ∀ idx : Fin n → Fin m,
        (∑ j : Fin m, tensorAlg (fun r => e (idx r)) * diagAlg (e j)) =
        tensorAlg (fun r => e (idx r)) * diagAlg (∑ j : Fin m, e j) := by
      intro idx
      rw [← Finset.mul_sum, diagAlg_sum]
    simp_rw [hinner, he_sum, diagAlg_one, mul_one, tensorAlg_sum, he_sum, tensorAlg_one]

private theorem part3_comm_n1 (k : Nat) (α β : invSubalg k 1) : α * β = β * α := by
  apply Subtype.ext
  change α.1 * β.1 = β.1 * α.1
  rw [ga_eq_sum_basis β.1]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_ga, smul_mul_ga]
  refine Finset.sum_congr rfl fun σ _ => congrArg (β.1.coeff σ • ·) ?_
  have hσ : (GroupAlg.basis σ : GroupAlg ℂ (Fin 1 → Equiv.Perm (Fin k))) = diagEmbed (σ 0) := by
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  rw [hσ]
  exact (part1_mem_iff_comm k 1 α.1).mp α.2 (σ 0)

-- ============================================================================
-- Explicit S_3 Enumeration & Fast Integer Arithmetic
-- ============================================================================

private def s0 : Equiv.Perm (Fin 3) := 1
private def s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def s4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def s5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

private def toS3 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5

private theorem toS3_inj_aux : ∀ a b : Fin 6,
    (toS3 a 0, toS3 a 1, toS3 a 2) = (toS3 b 0, toS3 b 1, toS3 b 2) → a = b := by
  decide

private theorem toS3_inj : Function.Injective toS3 := by
  intro a b h
  exact toS3_inj_aux a b (by rw [h])

private theorem toS3_surj : Function.Surjective toS3 := by
  intro σ
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 :=
    match σ 0 with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)
  have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 :=
    match σ 1 with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)
  have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 :=
    match σ 2 with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals
    try (exfalso; have := σ.injective (h0.trans h1.symm); revert this; decide)
    try (exfalso; have := σ.injective (h0.trans h2.symm); revert this; decide)
    try (exfalso; have := σ.injective (h1.trans h2.symm); revert this; decide)
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [toS3, s0, h0, h1, h2]
  · refine ⟨2, ?_⟩; ext x; fin_cases x <;> (simp [toS3, s2, h0, h1, h2]; try decide)
  · refine ⟨1, ?_⟩; ext x; fin_cases x <;> (simp [toS3, s1, h0, h1, h2]; try decide)
  · refine ⟨4, ?_⟩; ext x; fin_cases x <;> (simp [toS3, s4, h0, h1, h2]; try decide)
  · refine ⟨5, ?_⟩; ext x; fin_cases x <;> (simp [toS3, s5, h0, h1, h2]; try decide)
  · refine ⟨3, ?_⟩; ext x; fin_cases x <;> (simp [toS3, s3, h0, h1, h2]; try decide)

private noncomputable def equivFin6S3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective toS3 ⟨toS3_inj, toS3_surj⟩

private theorem sum_S3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) = ∑ i : Fin 6, f (toS3 i) := by
  rw [← Fintype.sum_equiv equivFin6S3 (fun i => f (toS3 i)) f (fun _ => rfl)]

private def mul6 (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
  | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 1
  | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 5 | 4, 5 => 0
  | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 1 | 5, 4 => 0 | 5, 5 => 4
  | _, _ => 0

private def inv6 : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 4

private theorem toS3_mul_aux : ∀ (a b : Fin 6) (x : Fin 3),
    toS3 (mul6 a b) x = (toS3 a * toS3 b) x := by
  decide

private theorem toS3_mul (a b : Fin 6) : toS3 (mul6 a b) = toS3 a * toS3 b := by
  exact Equiv.ext fun x => toS3_mul_aux a b x

private theorem toS3_inv (a : Fin 6) : toS3 (inv6 a) = (toS3 a)⁻¹ := by
  apply mul_left_cancel (a := toS3 a)
  rw [mul_inv_cancel, ← toS3_mul]
  fin_cases a <;> rfl

-- ============================================================================
-- Part 3b: Non-commutativity for k = 3, n = 3
-- ============================================================================

private theorem orbitSum_mem_invSubalg {k n : Nat} (seed : Fin n → Equiv.Perm (Fin k)) :
    orbitSum (orbitFinset seed) ∈ invSubalg k n := by
  rw [part1_mem_iff_orbit]
  intro π σ
  simp only [orbitSum]
  have hiff : diagConj π σ ∈ orbitFinset seed ↔ σ ∈ orbitFinset seed := by
    simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨π⁻¹ * ρ, ?_⟩
      funext i
      have hi := congrFun hρ i
      simp only [diagConj] at hi ⊢
      have h1 : ρ * (seed i * ρ⁻¹) = π * (σ i * π⁻¹) := by simpa [mul_assoc] using hi
      calc π⁻¹ * (ρ * seed i * ρ⁻¹) * (π⁻¹)⁻¹
          = π⁻¹ * (ρ * (seed i * ρ⁻¹)) * π := by simp [mul_assoc]
        _ = π⁻¹ * (π * (σ i * π⁻¹)) * π := by rw [h1]
        _ = σ i := by simp [mul_assoc]
    · rintro ⟨ρ, hρ⟩
      refine ⟨π * ρ, ?_⟩
      funext i
      rw [← hρ]
      simp [diagConj, mul_assoc]
  by_cases h : σ ∈ orbitFinset seed
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h1 => h (hiff.mp h1)), if_neg h]

private def conj6 (π : Fin 6) (f : Fin 3 → Fin 6) : Fin 3 → Fin 6 :=
  fun r => mul6 (mul6 π (f r)) (inv6 π)

private def s1_6 : Fin 3 → Fin 6 := ![1, 2, 4]
private def s2_6 : Fin 3 → Fin 6 := ![1, 4, 2]
private def w6 : Fin 3 → Fin 6 := ![4, 1, 3]

private theorem conj6_s1_inj :
    Function.Injective (fun i : Fin 6 => (conj6 i s1_6 0, conj6 i s1_6 1, conj6 i s1_6 2)) := by
  decide

private theorem conj6_s2_inj :
    Function.Injective (fun i : Fin 6 => (conj6 i s2_6 0, conj6 i s2_6 1, conj6 i s2_6 2)) := by
  decide

private theorem part3_lhs_mem : ∀ i : Fin 6,
    (∃ j : Fin 6,
      (mul6 (inv6 (conj6 i s1_6 0)) (w6 0),
       mul6 (inv6 (conj6 i s1_6 1)) (w6 1),
       mul6 (inv6 (conj6 i s1_6 2)) (w6 2)) =
      (conj6 j s2_6 0, conj6 j s2_6 1, conj6 j s2_6 2)) ↔ (i = 0 ∨ i = 4) := by
  decide

private theorem part3_rhs_mem : ∀ i j : Fin 6,
    (mul6 (inv6 (conj6 i s2_6 0)) (w6 0),
     mul6 (inv6 (conj6 i s2_6 1)) (w6 1),
     mul6 (inv6 (conj6 i s2_6 2)) (w6 2)) ≠
    (conj6 j s1_6 0, conj6 j s1_6 1, conj6 j s1_6 2) := by
  decide

private theorem part3_noncomm_3_3 :
    ∃ α β : invSubalg 3 3, α * β ≠ β * α := by
  let seed₁ : Fin 3 → Equiv.Perm (Fin 3) := ![s1, s2, s4]
  let seed₂ : Fin 3 → Equiv.Perm (Fin 3) := ![s1, s4, s2]
  let O₁ := orbitFinset seed₁
  let O₂ := orbitFinset seed₂
  refine ⟨⟨orbitSum O₁, orbitSum_mem_invSubalg seed₁⟩,
    ⟨orbitSum O₂, orbitSum_mem_invSubalg seed₂⟩, ?_⟩
  intro heq
  let w : Fin 3 → Equiv.Perm (Fin 3) := ![s4, s1, s3]
  have hcoeff := congrFun (congrArg GroupAlg.coeff (congrArg Subtype.val heq)) w
  change (orbitSum O₁ * orbitSum O₂).coeff w = (orbitSum O₂ * orbitSum O₁).coeff w at hcoeff
  have hmul_coeff : ∀ (A B : Finset (Fin 3 → Equiv.Perm (Fin 3))),
      (orbitSum A * orbitSum B).coeff w =
        ∑ y : Fin 3 → Equiv.Perm (Fin 3), if y ∈ A ∧ y⁻¹ * w ∈ B then (1 : ℂ) else 0 := by
    intro A B
    simp only [coeff_mul, orbitSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ A <;> by_cases hw : y⁻¹ * w ∈ B <;> simp [hy, hw]
  let lift3 (f : Fin 3 → Fin 6) : Fin 3 → Equiv.Perm (Fin 3) := fun r => toS3 (f r)
  have lift3_inj : Function.Injective lift3 := fun a b h => funext fun r => toS3_inj (congrFun h r)
  have hseed₁ : seed₁ = lift3 s1_6 := by funext r; fin_cases r <;> rfl
  have hseed₂ : seed₂ = lift3 s2_6 := by funext r; fin_cases r <;> rfl
  have hw_eq : w = lift3 w6 := by funext r; fin_cases r <;> rfl
  have hconj3 : ∀ (π : Fin 6) (f : Fin 3 → Fin 6),
      diagConj (toS3 π) (lift3 f) = lift3 (conj6 π f) := by
    intro π f; funext r; simp [diagConj, lift3, conj6, toS3_mul, toS3_inv]
  have hO₁ : ∀ y : Fin 3 → Equiv.Perm (Fin 3),
      y ∈ O₁ ↔ ∃ i : Fin 6, y = lift3 (conj6 i s1_6) := by
    intro y
    simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and, hseed₁]
    constructor
    · rintro ⟨π, rfl⟩; obtain ⟨i, rfl⟩ := toS3_surj π; exact ⟨i, hconj3 i s1_6⟩
    · rintro ⟨i, rfl⟩; exact ⟨toS3 i, hconj3 i s1_6⟩
  have hO₂ : ∀ y : Fin 3 → Equiv.Perm (Fin 3),
      y ∈ O₂ ↔ ∃ i : Fin 6, y = lift3 (conj6 i s2_6) := by
    intro y
    simp only [O₂, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and, hseed₂]
    constructor
    · rintro ⟨π, rfl⟩; obtain ⟨i, rfl⟩ := toS3_surj π; exact ⟨i, hconj3 i s2_6⟩
    · rintro ⟨i, rfl⟩; exact ⟨toS3 i, hconj3 i s2_6⟩
  have h1_inj : Function.Injective (fun i : Fin 6 => lift3 (conj6 i s1_6)) := by
    intro a b hab
    have h := lift3_inj hab
    exact conj6_s1_inj (by dsimp only; rw [congrFun h 0, congrFun h 1, congrFun h 2])
  have h2_inj : Function.Injective (fun i : Fin 6 => lift3 (conj6 i s2_6)) := by
    intro a b hab
    have h := lift3_inj hab
    exact conj6_s2_inj (by dsimp only; rw [congrFun h 0, congrFun h 1, congrFun h 2])
  have hinv_mul : ∀ (f g : Fin 3 → Fin 6),
      (lift3 f)⁻¹ * lift3 g = lift3 (fun r => mul6 (inv6 (f r)) (g r)) := by
    intro f g; funext r; simp [lift3, toS3_mul, toS3_inv]
  have hLHS : (orbitSum O₁ * orbitSum O₂).coeff w = 2 := by
    rw [hmul_coeff]
    have hsum1 : (∑ y : Fin 3 → Equiv.Perm (Fin 3), if y ∈ O₁ ∧ y⁻¹ * w ∈ O₂ then (1 : ℂ) else 0) =
        ∑ i : Fin 6, if (lift3 (conj6 i s1_6))⁻¹ * w ∈ O₂ then (1 : ℂ) else 0 := by
      have hO1_eq : O₁ = Finset.univ.image (fun i : Fin 6 => lift3 (conj6 i s1_6)) := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, hO₁]; constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      have hite : ∀ y : Fin 3 → Equiv.Perm (Fin 3),
          (if y ∈ O₁ ∧ y⁻¹ * w ∈ O₂ then (1 : ℂ) else 0) =
          if y ∈ O₁ then (if y⁻¹ * w ∈ O₂ then (1 : ℂ) else 0) else 0 := by
        intro y; by_cases h1 : y ∈ O₁ <;> by_cases h2 : y⁻¹ * w ∈ O₂ <;> simp [h1, h2]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, hO1_eq]
      exact Finset.sum_image (fun a _ b _ h => h1_inj h)
    rw [hsum1]
    have hmem : ∀ i : Fin 6,
        ((lift3 (conj6 i s1_6))⁻¹ * w ∈ O₂) ↔ (i = 0 ∨ i = 4) := by
      intro i
      rw [hw_eq, hinv_mul, hO₂, ← part3_lhs_mem i]
      constructor
      · rintro ⟨j, hj⟩
        have h := lift3_inj hj
        exact ⟨j, by rw [congrFun h 0, congrFun h 1, congrFun h 2]⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, congrArg lift3 (funext fun r => ?_)⟩
        fin_cases r
        · exact congrArg Prod.fst hj
        · exact congrArg (fun p => p.2.1) hj
        · exact congrArg (fun p => p.2.2) hj
    simp_rw [hmem]
    rw [Fin.sum_univ_six]
    have h1 : ¬((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 4) := by decide
    have h2 : ¬((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 4) := by decide
    have h3 : ¬((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 4) := by decide
    have h5 : ¬((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 4) := by decide
    simp only [h1, h2, h3, h5, ↓reduceIte]
    norm_num
  have hRHS : (orbitSum O₂ * orbitSum O₁).coeff w = 0 := by
    rw [hmul_coeff]
    have hsum2 : (∑ y : Fin 3 → Equiv.Perm (Fin 3), if y ∈ O₂ ∧ y⁻¹ * w ∈ O₁ then (1 : ℂ) else 0) =
        ∑ i : Fin 6, if (lift3 (conj6 i s2_6))⁻¹ * w ∈ O₁ then (1 : ℂ) else 0 := by
      have hO2_eq : O₂ = Finset.univ.image (fun i : Fin 6 => lift3 (conj6 i s2_6)) := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, hO₂]; constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      have hite : ∀ y : Fin 3 → Equiv.Perm (Fin 3),
          (if y ∈ O₂ ∧ y⁻¹ * w ∈ O₁ then (1 : ℂ) else 0) =
          if y ∈ O₂ then (if y⁻¹ * w ∈ O₁ then (1 : ℂ) else 0) else 0 := by
        intro y; by_cases h1 : y ∈ O₂ <;> by_cases h2 : y⁻¹ * w ∈ O₁ <;> simp [h1, h2]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, hO2_eq]
      exact Finset.sum_image (fun a _ b _ h => h2_inj h)
    rw [hsum2]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine if_neg fun hmem => ?_
    rw [hw_eq, hinv_mul, hO₁] at hmem
    rcases hmem with ⟨j, hj⟩
    have h := lift3_inj hj
    exact part3_rhs_mem i j (by rw [congrFun h 0, congrFun h 1, congrFun h 2])
  rw [hLHS, hRHS] at hcoeff
  norm_num at hcoeff

-- ============================================================================
-- Part 4: Complete Centrally Primitive Idempotent Decomposition for k = 3, n = 2
-- ============================================================================

private def eS3Z (a : Fin 3) (i : Fin 6) : ℤ :=
  match a with
  | 0 => 1
  | 1 => match i with
    | 0 => 1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => 1 | 5 => 1
  | 2 => match i with
    | 0 => 4 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -2 | 5 => -2

private theorem eS3_coeff_toS3 (a : Fin 3) (i : Fin 6) :
    (eS3 a).coeff (toS3 i) = (eS3Z a i : ℂ) / 6 := by
  fin_cases a
  · simp [eS3, eS3Z]
  · fin_cases i
    · simp [eS3, eS3Z, toS3, s0]
    · simp [eS3, eS3Z, toS3, s1]
    · simp [eS3, eS3Z, toS3, s2]
    · simp [eS3, eS3Z, toS3, s3]
    · simp [eS3, eS3Z, toS3, s4, map_mul]
    · simp [eS3, eS3Z, toS3, s5, map_mul]
  · have hfix : ∀ j : Fin 6,
        ((Finset.univ : Finset (Fin 3)).filter (fun x => toS3 j x = x)).card =
        match j with | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 := by
      intro j; fin_cases j <;> decide
    simp only [eS3, eS3Z, hfix]
    fin_cases i <;> norm_num

private theorem eS3_mul_eq (a b : Fin 3) :
    eS3 a * eS3 b = if a = b then eS3 a else 0 := by
  apply ga_ext; intro σ
  obtain ⟨k, rfl⟩ := toS3_surj σ
  rw [coeff_mul, sum_S3]
  have hterm : ∀ i : Fin 6,
      (eS3 a).coeff (toS3 i) * (eS3 b).coeff ((toS3 i)⁻¹ * toS3 k) =
      ((eS3Z a i * eS3Z b (mul6 (inv6 i) k) : ℤ) : ℂ) / 36 := by
    intro i
    rw [← toS3_inv, ← toS3_mul, eS3_coeff_toS3, eS3_coeff_toS3]
    push_cast; ring
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum, ← div_eq_mul_inv]
  have hZ_all : ∀ (a b : Fin 3) (k : Fin 6),
      eS3Z a 0 * eS3Z b (mul6 (inv6 0) k) + eS3Z a 1 * eS3Z b (mul6 (inv6 1) k) +
      eS3Z a 2 * eS3Z b (mul6 (inv6 2) k) + eS3Z a 3 * eS3Z b (mul6 (inv6 3) k) +
      eS3Z a 4 * eS3Z b (mul6 (inv6 4) k) + eS3Z a 5 * eS3Z b (mul6 (inv6 5) k) =
      if a = b then 6 * eS3Z a k else 0 := by
    decide
  have hZ : (∑ i : Fin 6, eS3Z a i * eS3Z b (mul6 (inv6 i) k)) =
      if a = b then 6 * eS3Z a k else 0 := by
    rw [Fin.sum_univ_six]; exact hZ_all a b k
  rw [hZ]
  split_ifs with h
  · rw [eS3_coeff_toS3]; push_cast; ring
  · simp [coeff_zero]

private theorem eS3_central (a : Fin 3) (x : GroupAlg ℂ (Equiv.Perm (Fin 3))) :
    eS3 a * x = x * eS3 a := by
  rw [ga_eq_sum_basis x]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_ga, smul_mul_ga]
  refine Finset.sum_congr rfl fun σ _ => congrArg (x.coeff σ • ·) ?_
  obtain ⟨k, rfl⟩ := toS3_surj σ
  apply ga_ext; intro τ
  obtain ⟨m, rfl⟩ := toS3_surj τ
  simp only [coeff_mul, sum_S3, GroupAlg.basis]
  have hL : ∀ i : Fin 6,
      ((eS3 a).coeff (toS3 i) * if (toS3 i)⁻¹ * toS3 m = toS3 k then (1 : ℂ) else 0) =
      if i = mul6 m (inv6 k) then (eS3Z a i : ℂ) / 6 else 0 := by
    intro i
    have hiff : (toS3 i)⁻¹ * toS3 m = toS3 k ↔ i = mul6 m (inv6 k) := by
      constructor
      · intro h
        apply toS3_inj
        have h1 : toS3 m = toS3 i * toS3 k := eq_mul_of_inv_mul_eq h
        have h2 : toS3 i = toS3 m * (toS3 k)⁻¹ := eq_mul_inv_of_mul_eq h1.symm
        rw [h2, toS3_mul, toS3_inv]
      · intro h; subst h
        rw [toS3_mul, toS3_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    by_cases hi : i = mul6 m (inv6 k)
    · rw [if_pos (hiff.mpr hi), if_pos hi, mul_one, eS3_coeff_toS3]
    · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi, mul_zero]
  have hR : ∀ i : Fin 6,
      ((if toS3 i = toS3 k then (1 : ℂ) else 0) * (eS3 a).coeff ((toS3 i)⁻¹ * toS3 m)) =
      if i = k then (eS3Z a (mul6 (inv6 k) m) : ℂ) / 6 else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi; rw [if_pos rfl, if_pos rfl, one_mul, ← toS3_inv, ← toS3_mul, eS3_coeff_toS3]
    · have hne : toS3 i ≠ toS3 k := fun h => hi (toS3_inj h)
      rw [if_neg hne, if_neg hi, zero_mul]
  simp_rw [hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_pos True.intro]
  have hZ_all : ∀ (a : Fin 3) (m k : Fin 6),
      eS3Z a (mul6 m (inv6 k)) = eS3Z a (mul6 (inv6 k) m) := by
    decide
  have hZ := hZ_all a m k
  rw [hZ]

private theorem eS3_sum_eq_one : (∑ i : Fin 3, eS3 i) = 1 := by
  apply ga_ext; intro σ
  obtain ⟨k, rfl⟩ := toS3_surj σ
  rw [coeff_sum, Fin.sum_univ_three]
  simp_rw [eS3_coeff_toS3, ← add_div, ← Int.cast_add]
  have hZ : eS3Z 0 k + eS3Z 1 k + eS3Z 2 k = if k = 0 then 6 else 0 := by
    fin_cases k <;> decide
  rw [hZ]
  by_cases hk : k = 0
  · subst hk; simp [toS3, s0, coeff_one]
  · have hne : toS3 k ≠ 1 := fun h => hk (toS3_inj (h.trans rfl))
    simp [hk, coeff_one, hne]

private theorem eS3_primitive (i : Fin 3) : IsCentrallyPrimitive (eS3 i) := by
  refine ⟨?_, ⟨eS3_mul_eq i i |>.trans (if_pos rfl), eS3_central i⟩, ?_⟩
  · intro h0
    have h := congrFun (congrArg GroupAlg.coeff h0) (toS3 0)
    rw [eS3_coeff_toS3, coeff_zero] at h
    have hne : eS3Z i 0 ≠ 0 := by fin_cases i <;> decide
    have hnum : (eS3Z i 0 : ℂ) = 0 := by
      calc (eS3Z i 0 : ℂ) = ((eS3Z i 0 : ℂ) / 6) * 6 := by ring
        _ = 0 := by rw [h, zero_mul]
    exact hne (Int.cast_eq_zero.mp hnum)
  · intro e₁ e₂ he₁ he₂ h12 hsum
    have hz_basis : ∀ z : GroupAlg ℂ (Equiv.Perm (Fin 3)),
        (∀ a : GroupAlg ℂ (Equiv.Perm (Fin 3)), z * a = a * z) →
        ∃ c : Fin 3 → ℂ, z = ∑ j : Fin 3, c j • eS3 j := by
      intro z hz
      have hconj : ∀ (k m : Fin 6), z.coeff (toS3 m) = z.coeff (toS3 (mul6 k (mul6 m (inv6 k)))) := by
        intro k m
        have hcom := congrFun (congrArg GroupAlg.coeff (hz (GroupAlg.basis (toS3 k)))) (toS3 (mul6 k m))
        simp only [coeff_mul, sum_S3, GroupAlg.basis] at hcom
        have hL : ∀ j : Fin 6,
            (z.coeff (toS3 j) * if (toS3 j)⁻¹ * toS3 (mul6 k m) = toS3 k then (1 : ℂ) else 0) =
            if j = mul6 k (mul6 m (inv6 k)) then z.coeff (toS3 j) else 0 := by
          intro j
          have hiff : (toS3 j)⁻¹ * toS3 (mul6 k m) = toS3 k ↔ j = mul6 k (mul6 m (inv6 k)) := by
            rw [toS3_mul]
            constructor
            · intro h
              apply toS3_inj
              have h1 : toS3 k * toS3 m = toS3 j * toS3 k := eq_mul_of_inv_mul_eq h
              have h2 : toS3 j = toS3 k * toS3 m * (toS3 k)⁻¹ := eq_mul_inv_of_mul_eq h1.symm
              rw [h2, toS3_mul, toS3_mul, toS3_inv, mul_assoc]
            · intro h; subst h; rw [toS3_mul, toS3_mul, toS3_inv]; simp [mul_assoc]
          by_cases hj : j = mul6 k (mul6 m (inv6 k))
          · rw [if_pos (hiff.mpr hj), if_pos hj, mul_one]
          · rw [if_neg (fun h => hj (hiff.mp h)), if_neg hj, mul_zero]
        have hR : ∀ j : Fin 6,
            ((if toS3 j = toS3 k then (1 : ℂ) else 0) * z.coeff ((toS3 j)⁻¹ * toS3 (mul6 k m))) =
            if j = k then z.coeff (toS3 m) else 0 := by
          intro j
          by_cases hj : j = k
          · subst hj; rw [if_pos rfl, if_pos rfl, one_mul, toS3_mul, inv_mul_cancel_left]
          · have hne : toS3 j ≠ toS3 k := fun h => hj (toS3_inj h)
            rw [if_neg hne, if_neg hj, zero_mul]
        simp_rw [hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_pos True.intro] at hcom
        exact hcom.symm
      have hz12 : z.coeff (toS3 2) = z.coeff (toS3 1) := by
        simpa [mul6, inv6] using (hconj 3 1).symm
      have hz13 : z.coeff (toS3 3) = z.coeff (toS3 1) := by
        simpa [mul6, inv6] using (hconj 1 2).symm.trans hz12
      have hz45 : z.coeff (toS3 5) = z.coeff (toS3 4) := by
        simpa [mul6, inv6] using (hconj 1 4).symm
      let c : Fin 3 → ℂ := ![
        z.coeff (toS3 0) + 3 * z.coeff (toS3 1) + 2 * z.coeff (toS3 4),
        z.coeff (toS3 0) - 3 * z.coeff (toS3 1) + 2 * z.coeff (toS3 4),
        z.coeff (toS3 0) - z.coeff (toS3 4)]
      refine ⟨c, ?_⟩
      apply ga_ext; intro σ
      obtain ⟨k, rfl⟩ := toS3_surj σ
      rw [coeff_sum, Fin.sum_univ_three]
      simp only [coeff_smul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fin_cases k
      · simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
      · simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
      · change z.coeff (toS3 2) = _; rw [hz12]; simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
      · change z.coeff (toS3 3) = _; rw [hz13]; simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
      · change z.coeff (toS3 4) = _; simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
      · change z.coeff (toS3 5) = _; rw [hz45]; simp only [eS3_coeff_toS3, eS3Z]; norm_num; ring
    obtain ⟨c₁, hc₁⟩ := hz_basis e₁ he₁.2
    obtain ⟨c₂, hc₂⟩ := hz_basis e₂ he₂.2
    have hmul1 : e₁ = c₁ i • eS3 i := by
      have h1 : e₁ * eS3 i = e₁ := by
        calc e₁ * eS3 i = e₁ * (e₁ + e₂) := by rw [← hsum]
          _ = e₁ * e₁ + e₁ * e₂ := by rw [mul_add]
          _ = e₁ := by rw [he₁.1, h12, add_zero]
      rw [← h1, hc₁, Finset.sum_mul]
      simp_rw [smul_mul_ga, eS3_mul_eq]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj, smul_zero_ga]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmul2 : e₂ = c₂ i • eS3 i := by
      have h2 : e₂ * eS3 i = e₂ := by
        calc e₂ * eS3 i = e₂ * (e₁ + e₂) := by rw [← hsum]
          _ = e₂ * e₁ + e₂ * e₂ := by rw [mul_add]
          _ = e₂ := by rw [he₂.2 e₁, h12, zero_add, he₂.1]
      rw [← h2, hc₂, Finset.sum_mul]
      simp_rw [smul_mul_ga, eS3_mul_eq]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj, smul_zero_ga]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hprod : (c₁ i * c₂ i) • eS3 i = 0 := by
      have h := h12
      rw [hmul1, hmul2, smul_mul_ga, mul_smul_ga, eS3_mul_eq, if_pos rfl] at h
      rw [smul_smul_ga] at h; exact h
    have he_ne : (eS3 i).coeff (toS3 0) ≠ 0 := by
      rw [eS3_coeff_toS3]
      have hne : eS3Z i 0 ≠ 0 := by fin_cases i <;> decide
      exact div_ne_zero (Int.cast_ne_zero.mpr hne) (by norm_num)
    have hcoeff0 := congrFun (congrArg GroupAlg.coeff hprod) (toS3 0)
    simp only [coeff_smul, coeff_zero, mul_eq_zero] at hcoeff0
    rcases hcoeff0 with hc0 | hc0
    · rcases hc0 with hc10 | hc20
      · left; rw [hmul1, hc10, zero_smul_ga]
      · right; rw [hmul2, hc20, zero_smul_ga]
    · exact absurd hc0 he_ne

private theorem span_of_linIndep : ∀ (d : Nat) (w : Fin d → (Fin d → ℂ)),
    (∀ c : Fin d → ℂ, (∑ i : Fin d, c i • w i) = 0 → ∀ i, c i = 0) →
    ∀ v : Fin d → ℂ, ∃ c : Fin d → ℂ, v = ∑ i : Fin d, c i • w i
  | 0, _, _, v => ⟨fun i => i.elim0, by funext i; exact i.elim0⟩
  | d + 1, w, hli, v => by
    have hex0 : ∃ i₀ : Fin (d + 1), w i₀ 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      let w' : Fin d → (Fin d → ℂ) := fun i j => w i.castSucc j.succ
      have hli' : ∀ c : Fin d → ℂ, (∑ i : Fin d, c i • w' i) = 0 → ∀ i, c i = 0 := by
        intro c hc
        let c' : Fin (d + 1) → ℂ := Fin.snoc c 0
        have hc' : (∑ i : Fin (d + 1), c' i • w i) = 0 := by
          funext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [Fin.sum_univ_castSucc]
          simp only [c', Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc]
          refine Fin.cases ?_ ?_ j
          · exact Finset.sum_eq_zero fun i _ => by rw [hall i.castSucc, mul_zero]
          · intro j'
            have h := congrFun hc j'
            simpa [w'] using h
        intro i
        have := hli c' hc' i.castSucc
        simpa [c', Fin.snoc_castSucc] using this
      obtain ⟨c, hc⟩ := span_of_linIndep d w' hli' (fun j => w (Fin.last d) j.succ)
      let c' : Fin (d + 1) → ℂ := Fin.snoc c (-1)
      have hc' : (∑ i : Fin (d + 1), c' i • w i) = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_last, Fin.snoc_castSucc]
        refine Fin.cases ?_ ?_ j
        · simp [hall]
        · intro j'
          have h := congrFun hc j'
          simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
          rw [← h]; ring
      have hcontra := hli c' hc' (Fin.last d)
      simp [c'] at hcontra
    obtain ⟨i₀, hi₀⟩ := hex0
    let eSwap : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap 0 i₀
    let wS : Fin (d + 1) → (Fin (d + 1) → ℂ) := fun i => w (eSwap i)
    have hliS : ∀ c : Fin (d + 1) → ℂ, (∑ i : Fin (d + 1), c i • wS i) = 0 → ∀ i, c i = 0 := by
      intro c hc i
      have hc' : (∑ j : Fin (d + 1), c (eSwap.symm j) • w j) = 0 := by
        rw [← hc]
        exact (Fintype.sum_equiv eSwap (fun k => c k • w (eSwap k))
          (fun j => c (eSwap.symm j) • w j) (fun k => by simp)).symm
      have := hli _ hc' (eSwap i)
      simpa using this
    have hwS0 : wS 0 0 ≠ 0 := by simpa [wS, eSwap] using hi₀
    let w' : Fin d → (Fin d → ℂ) := fun i j =>
      wS i.succ j.succ - (wS i.succ 0 / wS 0 0) * wS 0 j.succ
    have hli' : ∀ c : Fin d → ℂ, (∑ i : Fin d, c i • w' i) = 0 → ∀ i, c i = 0 := by
      intro c hc
      let c0 : ℂ := - (∑ i : Fin d, c i * (wS i.succ 0 / wS 0 0))
      let c' : Fin (d + 1) → ℂ := Fin.cons c0 c
      have hc' : (∑ i : Fin (d + 1), c' i • wS i) = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Fin.sum_univ_succ]
        simp only [c', Fin.cons_zero, Fin.cons_succ]
        refine Fin.cases ?_ ?_ j
        · simp only [c0, neg_mul, Finset.sum_mul]
          have hterm : ∀ i : Fin d, c i * (wS i.succ 0 / wS 0 0) * wS 0 0 = c i * wS i.succ 0 := by
            intro i; rw [mul_assoc, div_mul_cancel₀ _ hwS0]
          simp_rw [hterm]
          ring
        · intro j'
          have h := congrFun hc j'
          simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            mul_sub, Finset.sum_sub_distrib] at h
          have h2 : c0 * wS 0 j'.succ =
              - (∑ i : Fin d, c i * ((wS i.succ 0 / wS 0 0) * wS 0 j'.succ)) := by
            simp only [c0, neg_mul, Finset.sum_mul, mul_assoc]
          rw [h2, ← sub_eq_zero.mp h]
          ring
      intro i
      have := hliS c' hc' i.succ
      simpa [c'] using this
    let v' : Fin d → ℂ := fun j => v j.succ - (v 0 / wS 0 0) * wS 0 j.succ
    obtain ⟨c, hc⟩ := span_of_linIndep d w' hli' v'
    let c0 : ℂ := (v 0 - ∑ i : Fin d, c i * wS i.succ 0) / wS 0 0
    let c' : Fin (d + 1) → ℂ := Fin.cons c0 c
    refine ⟨fun i => c' (eSwap.symm i), ?_⟩
    rw [Fintype.sum_equiv eSwap.symm (fun i => c' (eSwap.symm i) • w i)
      (fun i => c' i • wS i) (fun i => by simp [wS])]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    simp only [c', Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ?_ ?_ j
    · simp only [c0, div_mul_cancel₀ _ hwS0]; ring
    · intro j'
      have h := congrFun hc j'
      simp only [v', w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib] at h
      have hv : v j'.succ = (v 0 / wS 0 0) * wS 0 j'.succ +
          (∑ i : Fin d, c i * wS i.succ j'.succ -
           ∑ i : Fin d, c i * ((wS i.succ 0 / wS 0 0) * wS 0 j'.succ)) := by
        rw [← h]; ring
      rw [hv]
      simp only [c0, sub_div, Finset.sum_mul, sub_mul, div_mul_eq_mul_div]
      have hsum_eq : (∑ x : Fin d, c x * (wS x.succ 0 * wS 0 j'.succ / wS 0 0)) =
          (∑ i : Fin d, c i * wS i.succ 0 * wS 0 j'.succ) / wS 0 0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      ring

private def s32Reps6 : Fin 11 → Fin 6 × Fin 6
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 4)
  | 3 => (1, 0) | 4 => (1, 1) | 5 => (1, 2) | 6 => (1, 4)
  | 7 => (4, 0) | 8 => (4, 1) | 9 => (4, 4) | 10 => (4, 5)

private def s32Reps (r : Fin 11) : Fin 2 → Equiv.Perm (Fin 3) :=
  ![toS3 (s32Reps6 r).1, toS3 (s32Reps6 r).2]

private def s32Witness (i j : Fin 6) : Fin 11 × Fin 6 :=
  match i.val, j.val with
  | 0, 0 => (0, 0) | 0, 1 => (1, 0) | 0, 2 => (1, 3) | 0, 3 => (1, 2) | 0, 4 => (2, 0) | 0, 5 => (2, 1)
  | 1, 0 => (3, 0) | 1, 1 => (4, 0) | 1, 2 => (5, 0) | 1, 3 => (5, 1) | 1, 4 => (6, 0) | 1, 5 => (6, 1)
  | 2, 0 => (3, 3) | 2, 1 => (5, 3) | 2, 2 => (4, 3) | 2, 3 => (5, 4) | 2, 4 => (6, 4) | 2, 5 => (6, 3)
  | 3, 0 => (3, 2) | 3, 1 => (5, 5) | 3, 2 => (5, 2) | 3, 3 => (4, 2) | 3, 4 => (6, 5) | 3, 5 => (6, 2)
  | 4, 0 => (7, 0) | 4, 1 => (8, 0) | 4, 2 => (8, 4) | 4, 3 => (8, 5) | 4, 4 => (9, 0) | 4, 5 => (10, 0)
  | 5, 0 => (7, 1) | 5, 1 => (8, 1) | 5, 2 => (8, 3) | 5, 3 => (8, 2) | 5, 4 => (10, 1) | 5, 5 => (9, 1)
  | _, _ => (0, 0)

private theorem s32Witness_spec : ∀ i j : Fin 6,
    mul6 (mul6 (s32Witness i j).2 (s32Reps6 (s32Witness i j).1).1) (inv6 (s32Witness i j).2) = i ∧
    mul6 (mul6 (s32Witness i j).2 (s32Reps6 (s32Witness i j).1).2) (inv6 (s32Witness i j).2) = j := by
  decide

private theorem s32_orbit_cover (σ : Fin 2 → Equiv.Perm (Fin 3)) :
    ∃ r : Fin 11, σ ∈ orbitFinset (s32Reps r) := by
  obtain ⟨i, hi⟩ := toS3_surj (σ 0)
  obtain ⟨j, hj⟩ := toS3_surj (σ 1)
  have hσ : σ = ![toS3 i, toS3 j] := by
    funext x; fin_cases x <;> simp [hi, hj]
  rw [hσ]
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨(s32Witness i j).1, toS3 (s32Witness i j).2, ?_⟩
  have hsp := s32Witness_spec i j
  funext x
  fin_cases x
  · simp [diagConj, s32Reps, ← toS3_inv, ← toS3_mul, hsp.1]
  · simp [diagConj, s32Reps, ← toS3_inv, ← toS3_mul, hsp.2]

private def P3Z_term (a b c : Fin 3) (i j π : Fin 6) : ℤ :=
  eS3Z a (mul6 (inv6 π) i) * eS3Z b (mul6 (inv6 π) j) * eS3Z c π

private def P3Z (a b c : Fin 3) (i j : Fin 6) : ℤ :=
  P3Z_term a b c i j 0 + P3Z_term a b c i j 1 + P3Z_term a b c i j 2 +
  P3Z_term a b c i j 3 + P3Z_term a b c i j 4 + P3Z_term a b c i j 5

private theorem P3Z_eq_sum (a b c : Fin 3) (i j : Fin 6) :
    P3Z a b c i j = ∑ π : Fin 6, P3Z_term a b c i j π := by
  rw [Fin.sum_univ_six]; rfl

private def adm3 (a b c : Fin 3) : Bool :=
  (a == 0 && b == 0 && c == 0) || (a == 0 && b == 1 && c == 1) || (a == 0 && b == 2 && c == 2) ||
  (a == 1 && b == 0 && c == 1) || (a == 1 && b == 1 && c == 0) || (a == 1 && b == 2 && c == 2) ||
  (a == 2 && b == 0 && c == 2) || (a == 2 && b == 1 && c == 2) ||
  (a == 2 && b == 2 && c == 0) || (a == 2 && b == 2 && c == 1) || (a == 2 && b == 2 && c == 2)

private def admList : Fin 11 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0) | 1 => (0, 1, 1) | 2 => (0, 2, 2)
  | 3 => (1, 0, 1) | 4 => (1, 1, 0) | 5 => (1, 2, 2)
  | 6 => (2, 0, 2) | 7 => (2, 1, 2)
  | 8 => (2, 2, 0) | 9 => (2, 2, 1) | 10 => (2, 2, 2)

private theorem part4_proof :
    (∀ i : Fin 3, IsCentrallyPrimitive (eS3 i)) ∧
    (∀ i j : Fin 3, i ≠ j → eS3 i * eS3 j = 0) ∧
    (∑ i : Fin 3, eS3 i) = 1 ∧
    ∃ P3 : Fin 3 → Fin 3 → Fin 3 → invSubalg 3 2,
      (∀ a b c : Fin 3, (P3 a b c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) =
        tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c)) ∧
      (∀ a b c : Fin 3,
        let adm : Prop :=
          (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
          (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
          (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
          (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2)
        (adm → IsCentrallyPrimitive (P3 a b c)) ∧ (¬ adm → P3 a b c = 0)) ∧
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3,
        (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) → P3 a₁ b₁ c₁ * P3 a₂ b₂ c₂ = 0) ∧
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, P3 a b c) = 1 := by
  have he_ci : ∀ i : Fin 3, IsCentralIdempotent (eS3 i) :=
    fun i => (eS3_primitive i).2.1
  have he_orth : ∀ i j : Fin 3, i ≠ j → eS3 i * eS3 j = 0 :=
    fun i j h => (eS3_mul_eq i j).trans (if_neg h)
  obtain ⟨P, hP_eq, hP_ci, hP_orth, hP_sum⟩ :=
    part2_proof 3 2 3 eS3 he_ci he_orth eS3_sum_eq_one
  let P3 : Fin 3 → Fin 3 → Fin 3 → invSubalg 3 2 := fun a b c => P ![a, b] c
  have hP3_eq : ∀ a b c : Fin 3,
      (P3 a b c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) =
      tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c) := by
    intro a b c
    rw [hP_eq ![a, b] c]
    congr 2
    funext r
    fin_cases r <;> rfl
  have eS3_coeff_comm : ∀ (a : Fin 3) (x y : Equiv.Perm (Fin 3)),
      (eS3 a).coeff (x * y) = (eS3 a).coeff (y * x) := by
    intro a x y
    have hcom := congrFun (congrArg GroupAlg.coeff (eS3_central a (GroupAlg.basis x⁻¹))) y
    simp only [coeff_mul, GroupAlg.basis] at hcom
    have hL : ∀ g : Equiv.Perm (Fin 3),
        ((eS3 a).coeff g * if g⁻¹ * y = x⁻¹ then (1 : ℂ) else 0) =
        if g = y * x then (eS3 a).coeff (y * x) else 0 := by
      intro g
      have hiff : g⁻¹ * y = x⁻¹ ↔ g = y * x := by
        constructor
        · intro h
          have h1 : g⁻¹ = x⁻¹ * y⁻¹ := eq_mul_inv_of_mul_eq h
          have h2 : g = (x⁻¹ * y⁻¹)⁻¹ := inv_injective (by simpa using h1)
          simpa [mul_inv_rev] using h2
        · intro h; subst h; simp [mul_assoc]
      by_cases hg : g = y * x
      · subst hg; rw [if_pos (hiff.mpr rfl), if_pos rfl, mul_one]
      · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg, mul_zero]
    have hR : ∀ g : Equiv.Perm (Fin 3),
        ((if g = x⁻¹ then (1 : ℂ) else 0) * (eS3 a).coeff (g⁻¹ * y)) =
        if g = x⁻¹ then (eS3 a).coeff (x * y) else 0 := by
      intro g
      by_cases hg : g = x⁻¹
      · subst hg; simp
      · rw [if_neg hg, if_neg hg, zero_mul]
    simp_rw [hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_pos True.intro] at hcom
    exact hcom.symm
  have hP3_coeff : ∀ (a b c : Fin 3) (i j : Fin 6),
      (P3 a b c).1.coeff ![toS3 i, toS3 j] = (P3Z a b c i j : ℂ) / 216 := by
    intro a b c i j
    rw [hP3_eq a b c, coeff_mul]
    have hdiag : ∀ y : Fin 2 → Equiv.Perm (Fin 3),
        (diagAlg (eS3 c) : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))).coeff (y⁻¹ * ![toS3 i, toS3 j]) =
        ∑ π : Equiv.Perm (Fin 3),
          if y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹ then (eS3 c).coeff π else 0 := by
      intro y
      simp only [diagAlg, coeff_sum, coeff_smul, diagEmbed, GroupAlg.basis]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hiff : y⁻¹ * ![toS3 i, toS3 j] = (fun _ => π) ↔
          y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹ := by
        constructor
        · intro h
          have h1 : y⁻¹ = (fun _ => π) * ![toS3 i, toS3 j]⁻¹ := eq_mul_inv_of_mul_eq h
          have h2 : y = ((fun _ => π) * ![toS3 i, toS3 j]⁻¹)⁻¹ := inv_injective (by simpa using h1)
          rw [h2, mul_inv_rev, inv_inv]
        · intro h
          subst h
          funext r; simp [mul_assoc]
      by_cases hy : y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹
      · rw [if_pos (hiff.mpr hy), if_pos hy, mul_one]
      · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, mul_zero]
    simp_rw [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ π : Equiv.Perm (Fin 3),
        (∑ y : Fin 2 → Equiv.Perm (Fin 3),
          (tensorAlg ![eS3 a, eS3 b]).coeff y *
            if y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹ then (eS3 c).coeff π else 0) =
        (eS3 a).coeff (π⁻¹ * toS3 i) * (eS3 b).coeff (π⁻¹ * toS3 j) * (eS3 c).coeff π := by
      intro π
      have hite : ∀ y : Fin 2 → Equiv.Perm (Fin 3),
          ((tensorAlg ![eS3 a, eS3 b]).coeff y *
            if y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹ then (eS3 c).coeff π else 0) =
          if y = ![toS3 i, toS3 j] * (fun _ => π)⁻¹ then
            (tensorAlg ![eS3 a, eS3 b]).coeff (![toS3 i, toS3 j] * (fun _ => π)⁻¹) *
              (eS3 c).coeff π else 0 := by
        intro y; split_ifs with h
        · rw [h]
        · rw [mul_zero]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, if_pos True.intro,
        tensorAlg, Fin.prod_univ_two]
      change (eS3 a).coeff (toS3 i * π⁻¹) * (eS3 b).coeff (toS3 j * π⁻¹) * (eS3 c).coeff π = _
      rw [eS3_coeff_comm a (toS3 i) π⁻¹, eS3_coeff_comm b (toS3 j) π⁻¹]
    simp_rw [hinner, sum_S3, P3Z_eq_sum, P3Z_term, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← toS3_inv, ← toS3_mul, ← toS3_mul, eS3_coeff_toS3, eS3_coeff_toS3, eS3_coeff_toS3]
    push_cast; ring
  have hZ_vanish : ∀ (a b c : Fin 3) (r : Fin 11),
      adm3 a b c = false → P3Z a b c (s32Reps6 r).1 (s32Reps6 r).2 = 0 := by
    decide
  have hZ_nz : ∀ k : Fin 11,
      P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 ≠ 0 := by
    decide
  have hadm_iff : ∀ a b c : Fin 3,
      ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
       (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
       (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
       (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2)) ↔
      adm3 a b c = true := by
    decide
  let eval11 : invSubalg 3 2 → (Fin 11 → ℂ) := fun α r => α.1.coeff (s32Reps r)
  have heval11_inj : ∀ α : invSubalg 3 2, eval11 α = 0 → α = 0 := by
    intro α h0
    apply Subtype.ext
    apply ga_ext; intro σ
    obtain ⟨r, hr⟩ := s32_orbit_cover σ
    simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hr
    obtain ⟨π, rfl⟩ := hr
    rw [(part1_mem_iff_orbit 3 2 α.1).mp α.2 π (s32Reps r)]
    exact congrFun h0 r
  let P_adm : Fin 11 → invSubalg 3 2 := fun k =>
    P3 (admList k).1 (admList k).2.1 (admList k).2.2
  have hP_adm_ne : ∀ k : Fin 11, P_adm k ≠ 0 := by
    intro k hk
    have h0 := congrFun (congrArg GroupAlg.coeff (congrArg Subtype.val hk)) ![toS3 0, toS3 0]
    rw [Subring.coe_zero, hP3_coeff, coeff_zero] at h0
    have hnum : (P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ) = 0 := by
      calc (P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ)
          = ((P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ) / 216) * 216 := by ring
        _ = 0 := by rw [h0, zero_mul]
    exact hZ_nz k (Int.cast_eq_zero.mp hnum)
  have hP_adm_orth : ∀ k₁ k₂ : Fin 11, k₁ ≠ k₂ → P_adm k₁ * P_adm k₂ = 0 := by
    intro k₁ k₂ hne
    apply hP_orth
    intro heq
    apply hne
    have h1 : admList k₁ = admList k₂ := by
      have hidx := congrArg Prod.fst heq
      have hj := congrArg Prod.snd heq
      exact Prod.ext (congrFun hidx 0) (Prod.ext (congrFun hidx 1) hj)
    have hinj : Function.Injective admList := by decide
    exact hinj h1
  have hli11 : ∀ c : Fin 11 → ℂ, (∑ k : Fin 11, c k • eval11 (P_adm k)) = 0 → ∀ k, c k = 0 := by
    intro c hc k
    let α : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3)) := ∑ i : Fin 11, c i • (P_adm i).1
    have hα_mem : α ∈ invSubalg 3 2 := by
      apply Subring.sum_mem
      intro i _
      exact part1_smul_mem 3 2 (c i) (P_adm i).1 (P_adm i).2
    have hα_eval : eval11 ⟨α, hα_mem⟩ = 0 := by
      funext r
      change (∑ i : Fin 11, c i • (P_adm i).1).coeff (s32Reps r) = 0
      rw [coeff_sum]
      exact congrFun hc r
    have hα0 : α = 0 := congrArg Subtype.val (heval11_inj ⟨α, hα_mem⟩ hα_eval)
    have hmul0 : α * (P_adm k).1 = 0 := by rw [hα0, zero_mul]
    have hmul1 : α * (P_adm k).1 = c k • (P_adm k).1 := by
      simp only [α, Finset.sum_mul, smul_mul_ga]
      rw [Finset.sum_eq_single k]
      · have hid : (P_adm k).1 * (P_adm k).1 = (P_adm k).1 :=
          congrArg Subtype.val (hP_ci ![_, _] _).1
        rw [hid]
      · intro i _ hi
        have ho : (P_adm i).1 * (P_adm k).1 = 0 :=
          congrArg Subtype.val (hP_adm_orth i k hi)
        rw [ho, smul_zero_ga]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hmul1] at hmul0
    by_contra hck
    apply hP_adm_ne k
    apply Subtype.ext
    rw [← one_smul_ga (P_adm k).1]
    have hsm : ((c k)⁻¹ • (c k • (P_adm k).1)) = (1 : ℂ) • (P_adm k).1 := by
      apply ga_ext; intro σ
      simp [coeff_smul, ← mul_assoc, inv_mul_cancel₀ hck]
    rw [← hsm, hmul0]
    apply ga_ext; intro σ; simp [coeff_smul, coeff_zero]
  refine ⟨eS3_primitive, he_orth, eS3_sum_eq_one, P3, hP3_eq, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    rw [hadm_iff]
    constructor
    · intro hadm
      have hk_all : ∀ a b c : Fin 3, adm3 a b c = true → ∃ k : Fin 11, admList k = (a, b, c) := by
        decide
      have hk := hk_all a b c hadm
      obtain ⟨k, hk⟩ := hk
      have hPk : P3 a b c = P_adm k := by
        simp only [P_adm, hk]
      rw [hPk]
      refine ⟨hP_adm_ne k, hP_ci _ _, ?_⟩
      intro e₁ e₂ he₁ he₂ h12 hsum
      obtain ⟨c₁, hc₁⟩ := span_of_linIndep 11 (fun i => eval11 (P_adm i)) hli11 (eval11 e₁)
      obtain ⟨c₂, hc₂⟩ := span_of_linIndep 11 (fun i => eval11 (P_adm i)) hli11 (eval11 e₂)
      have he1_eq : e₁.1 = ∑ i : Fin 11, c₁ i • (P_adm i).1 := by
        let d : invSubalg 3 2 := ⟨e₁.1 - ∑ i : Fin 11, c₁ i • (P_adm i).1,
          (invSubalg 3 2).sub_mem e₁.2 (Subring.sum_mem _ fun i _ =>
            part1_smul_mem 3 2 (c₁ i) (P_adm i).1 (P_adm i).2)⟩
        have hd0 : eval11 d = 0 := by
          funext r
          change e₁.1.coeff (s32Reps r) - (∑ i : Fin 11, c₁ i • (P_adm i).1).coeff (s32Reps r) = 0
          rw [coeff_sum]
          have h := congrFun hc₁ r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval11, coeff_smul] at h ⊢
          rw [← h, sub_self]
        exact sub_eq_zero.mp (congrArg Subtype.val (heval11_inj d hd0))
      have he2_eq : e₂.1 = ∑ i : Fin 11, c₂ i • (P_adm i).1 := by
        let d : invSubalg 3 2 := ⟨e₂.1 - ∑ i : Fin 11, c₂ i • (P_adm i).1,
          (invSubalg 3 2).sub_mem e₂.2 (Subring.sum_mem _ fun i _ =>
            part1_smul_mem 3 2 (c₂ i) (P_adm i).1 (P_adm i).2)⟩
        have hd0 : eval11 d = 0 := by
          funext r
          change e₂.1.coeff (s32Reps r) - (∑ i : Fin 11, c₂ i • (P_adm i).1).coeff (s32Reps r) = 0
          rw [coeff_sum]
          have h := congrFun hc₂ r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval11, coeff_smul] at h ⊢
          rw [← h, sub_self]
        exact sub_eq_zero.mp (congrArg Subtype.val (heval11_inj d hd0))
      have hmul1 : e₁.1 = c₁ k • (P_adm k).1 := by
        have h1 : e₁ * P_adm k = e₁ := by
          calc e₁ * P_adm k = e₁ * (e₁ + e₂) := by rw [← hsum]
            _ = e₁ * e₁ + e₁ * e₂ := by rw [mul_add]
            _ = e₁ := by rw [he₁.1, h12, add_zero]
        have h1' := congrArg Subtype.val h1
        change e₁.1 * (P_adm k).1 = e₁.1 at h1'
        rw [← h1', he1_eq, Finset.sum_mul]
        simp_rw [smul_mul_ga]
        rw [Finset.sum_eq_single k]
        · have hid : (P_adm k).1 * (P_adm k).1 = (P_adm k).1 :=
            congrArg Subtype.val (hP_ci _ _).1
          rw [hid]
        · intro i _ hi
          have ho : (P_adm i).1 * (P_adm k).1 = 0 :=
            congrArg Subtype.val (hP_adm_orth i k hi)
          rw [ho, smul_zero_ga]
        · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
      have hmul2 : e₂.1 = c₂ k • (P_adm k).1 := by
        have h2 : e₂ * P_adm k = e₂ := by
          calc e₂ * P_adm k = e₂ * (e₁ + e₂) := by rw [← hsum]
            _ = e₂ * e₁ + e₂ * e₂ := by rw [mul_add]
            _ = e₂ := by rw [he₂.2 e₁, h12, zero_add, he₂.1]
        have h2' := congrArg Subtype.val h2
        change e₂.1 * (P_adm k).1 = e₂.1 at h2'
        rw [← h2', he2_eq, Finset.sum_mul]
        simp_rw [smul_mul_ga]
        rw [Finset.sum_eq_single k]
        · have hid : (P_adm k).1 * (P_adm k).1 = (P_adm k).1 :=
            congrArg Subtype.val (hP_ci _ _).1
          rw [hid]
        · intro i _ hi
          have ho : (P_adm i).1 * (P_adm k).1 = 0 :=
            congrArg Subtype.val (hP_adm_orth i k hi)
          rw [ho, smul_zero_ga]
        · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
      have hprod : (c₁ k * c₂ k) • (P_adm k).1 = 0 := by
        have h := congrArg Subtype.val h12
        change e₁.1 * e₂.1 = 0 at h
        have hid : (P_adm k).1 * (P_adm k).1 = (P_adm k).1 :=
          congrArg Subtype.val (hP_ci _ _).1
        rw [hmul1, hmul2, smul_mul_ga, mul_smul_ga, hid] at h
        rw [smul_smul_ga] at h; exact h
      have hcoeff0 := congrFun (congrArg GroupAlg.coeff hprod) ![toS3 0, toS3 0]
      simp only [coeff_smul, coeff_zero, mul_eq_zero] at hcoeff0
      rcases hcoeff0 with hc0 | hc0
      · rcases hc0 with hc10 | hc20
        · left; apply Subtype.ext; rw [hmul1, hc10, zero_smul_ga]; rfl
        · right; apply Subtype.ext; rw [hmul2, hc20, zero_smul_ga]; rfl
      · rw [hP3_coeff] at hc0
        have hnum : (P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ) = 0 := by
          calc (P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ)
              = ((P3Z (admList k).1 (admList k).2.1 (admList k).2.2 0 0 : ℂ) / 216) * 216 := by ring
            _ = 0 := by rw [hc0, zero_mul]
        exact absurd (Int.cast_eq_zero.mp hnum) (hZ_nz k)
    · intro hnadm
      have hfalse : adm3 a b c = false := Bool.eq_false_iff.mpr hnadm
      apply heval11_inj
      funext r
      change (P3 a b c).1.coeff ![toS3 (s32Reps6 r).1, toS3 (s32Reps6 r).2] = 0
      rw [hP3_coeff, hZ_vanish a b c r hfalse]
      simp
  · intro a₁ b₁ c₁ a₂ b₂ c₂ hne
    apply hP_orth
    intro heq
    apply hne
    have hidx := congrArg Prod.fst heq
    have hj := congrArg Prod.snd heq
    exact Prod.ext (congrFun hidx 0) (Prod.ext (congrFun hidx 1) hj)
  · rw [← hP_sum]
    have hfin2 : (∑ idx : Fin 2 → Fin 3, ∑ c : Fin 3, P idx c) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, P3 a b c := by
      let e2 : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun f => (f 0, f 1)
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun r => by fin_cases r <;> rfl }
      rw [← Fintype.sum_equiv e2
        (fun p => ∑ c : Fin 3, P ![p.1, p.2] c)
        (fun idx => ∑ c : Fin 3, P idx c) (fun _ => rfl),
        Fintype.sum_prod_type]
    exact hfin2.symm

end OMA.P_mo_409525

theorem OMA.solution : type_of% @OMA.S_mo_409525.main :=
  ⟨OMA.P_mo_409525.part1_proof,
   OMA.P_mo_409525.part2_proof,
   ⟨OMA.P_mo_409525.part3_comm_n1, OMA.P_mo_409525.part3_noncomm_3_3⟩,
   OMA.P_mo_409525.part4_proof⟩
