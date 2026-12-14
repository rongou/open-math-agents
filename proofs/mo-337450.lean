import OMAStatements.S_mo_337450

namespace OMA.P_mo_337450

open OMA.S_mo_337450

/-! ### Section 1: Elementary `ℤ`-Finset & Pairing Helpers -/

private theorem int_sum_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (h : ∀ i ∈ s, (0 : ℤ) ≤ f i) : (0 : ℤ) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    have h1 : (0 : ℤ) ≤ f x := h x (Finset.mem_insert_self x s)
    have h2 : (0 : ℤ) ≤ ∑ i ∈ s, f i := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

private theorem int_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (a : ℤ) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Int.mul_add, ih]

private theorem int_sum_mul {ι : Type*} (s : Finset ι) (f : ι → ℤ) (a : ℤ) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Int.add_mul, ih]

private theorem int_sum_neg {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, -f i) = -(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]
    omega

private theorem int_sum_sub {ι : Type*} (s : Finset ι) (f g : ι → ℤ) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih]
    omega

private theorem pairing_add_left {d : ℕ} (m₁ m₂ n : Fin d → ℤ) :
    pairing (fun i => m₁ i + m₂ i) n = pairing m₁ n + pairing m₂ n := by
  dsimp only [pairing]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Int.add_mul (m₁ i) (m₂ i) (n i))

private theorem pairing_sub_left {d : ℕ} (m₁ m₂ n : Fin d → ℤ) :
    pairing (fun i => m₁ i - m₂ i) n = pairing m₁ n - pairing m₂ n := by
  dsimp only [pairing]
  rw [← int_sum_sub]
  exact Finset.sum_congr rfl (fun i _ => Int.sub_mul (m₁ i) (m₂ i) (n i))

private theorem pairing_neg_left {d : ℕ} (m n : Fin d → ℤ) :
    pairing (fun i => -m i) n = -pairing m n := by
  dsimp only [pairing]
  rw [← int_sum_neg]
  exact Finset.sum_congr rfl (fun i _ => Int.neg_mul (m i) (n i))

private theorem pairing_smul_left {d : ℕ} (c : ℤ) (m n : Fin d → ℤ) :
    pairing (fun i => c * m i) n = c * pairing m n := by
  dsimp only [pairing]
  rw [int_mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Int.mul_assoc c (m i) (n i))

/-! ### Section 2: Part 1 — Algebraic Cocharacter Limit & Face Localization -/

private theorem part1a_cone_dual {d k : ℕ} (v : Fin k → (Fin d → ℤ))
    (w : Fin k → ℕ) (m : Fin d → ℤ) (hm : InDualMonoid v m) :
    0 ≤ pairing m (fun i => ∑ j : Fin k, (w j : ℤ) * v j i) := by
  have heq : pairing m (fun i => ∑ j : Fin k, (w j : ℤ) * v j i) =
      ∑ j : Fin k, (w j : ℤ) * pairing m (v j) := by
    dsimp only [pairing]
    calc ∑ i : Fin d, m i * ∑ j : Fin k, (w j : ℤ) * v j i
        = ∑ i : Fin d, ∑ j : Fin k, m i * ((w j : ℤ) * v j i) :=
          Finset.sum_congr rfl (fun i _ => int_mul_sum Finset.univ _ (m i))
      _ = ∑ j : Fin k, ∑ i : Fin d, m i * ((w j : ℤ) * v j i) := Finset.sum_comm
      _ = ∑ j : Fin k, ∑ i : Fin d, (w j : ℤ) * (m i * v j i) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          rw [← Int.mul_assoc, Int.mul_comm (m i) (w j : ℤ), Int.mul_assoc]
      _ = ∑ j : Fin k, (w j : ℤ) * ∑ i : Fin d, m i * v j i :=
          Finset.sum_congr rfl (fun j _ => (int_mul_sum Finset.univ _ (w j : ℤ)).symm)
  rw [heq]
  refine int_sum_nonneg (fun j _ => ?_)
  exact Int.mul_nonneg (Int.natCast_nonneg (w j)) (hm j)

private theorem part1b_face_localization {d k₁ k₂ : ℕ}
    (v₁ : Fin k₁ → (Fin d → ℤ)) (v₂ : Fin k₂ → (Fin d → ℤ)) (m₀ : Fin d → ℤ)
    (hm₀₁ : InDualMonoid v₁ m₀) (hm₀₂ : InDualMonoid v₂ (fun i => -m₀ i))
    (m : Fin d → ℤ) (s : ℕ) (hm : InDualMonoid v₁ m)
    (j₁ : Fin k₁) (j₂ : Fin k₂) (hv : v₁ j₁ = v₂ j₂) :
    0 ≤ pairing (fun i => m i - (s : ℤ) * m₀ i) (v₁ j₁) := by
  have h1 : 0 ≤ pairing m₀ (v₁ j₁) := hm₀₁ j₁
  have h2 : 0 ≤ -pairing m₀ (v₁ j₁) := by
    rw [← pairing_neg_left, hv]
    exact hm₀₂ j₂
  have h0 : pairing m₀ (v₁ j₁) = 0 := by omega
  rw [pairing_sub_left, pairing_smul_left, h0, Int.mul_zero, Int.sub_zero]
  exact hm j₁

/-! ### Section 3: Part 2 — Field-Independence of $\operatorname{Pic}(X_{\Sigma, K})$ & Exact Fan Sequence -/

private theorem part2a_field_independence {d r c : ℕ} (F : SmoothFan d r c)
    {K : Type*} [Field K] (u₁ u₂ : Fin c → Fin c → K)
    (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ))
    (h₁ : IsPicCocycle F u₁ g₁) (h₂ : IsPicCocycle F u₂ g₂) :
    PicCohomologous F u₁ g₁ u₂ g₂ ↔ g₂ = g₁ := by
  constructor
  · intro h; exact h.2.2.choose_spec.2.2
  · intro hg
    refine ⟨h₁, h₂, ?_⟩
    let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
    let b : Fin c → K := fun σ => (u₁ σ₀ σ)⁻¹ * u₂ σ₀ σ
    refine ⟨b, ?_, ?_, hg⟩
    · intro σ
      exact mul_ne_zero (inv_ne_zero (h₁.1.1 σ₀ σ)) (h₂.1.1 σ₀ σ)
    · intro σ τ
      dsimp only [b]
      have hu1_nz : u₁ σ₀ σ ≠ 0 := h₁.1.1 σ₀ σ
      have hu2_nz : u₂ σ₀ σ ≠ 0 := h₂.1.1 σ₀ σ
      have hu1_τ : u₁ σ₀ τ ≠ 0 := h₁.1.1 σ₀ τ
      have h1_coc : u₁ σ₀ σ * u₁ σ τ = u₁ σ₀ τ := h₁.1.2 σ₀ σ τ
      have h2_coc : u₂ σ₀ σ * u₂ σ τ = u₂ σ₀ τ := h₂.1.2 σ₀ σ τ
      calc u₂ σ τ
          = (u₂ σ₀ σ)⁻¹ * (u₂ σ₀ σ * u₂ σ τ) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu2_nz, one_mul]
        _ = (u₂ σ₀ σ)⁻¹ * u₂ σ₀ τ := by rw [h2_coc]
        _ = (u₂ σ₀ σ)⁻¹ * u₂ σ₀ τ * ((u₁ σ₀ τ)⁻¹ * (u₁ σ₀ σ * u₁ σ τ)) := by
            rw [h1_coc, inv_mul_cancel₀ hu1_τ, mul_one]
        _ = ((u₁ σ₀ σ)⁻¹ * u₂ σ₀ σ)⁻¹ * ((u₁ σ₀ τ)⁻¹ * u₂ σ₀ τ) * u₁ σ τ := by
            rw [mul_inv, inv_inv]
            ac_rfl

private theorem part2b_lift {d r c : ℕ} (F : SmoothFan d r c)
    {K : Type*} [Field K] (g : Fin c → Fin c → (Fin d → ℤ))
    (hg : IsMonomialCocycle F g) :
    ∃ u : Fin c → Fin c → K, IsPicCocycle F u g := by
  refine ⟨fun _ _ => 1, ⟨fun _ _ => one_ne_zero, fun _ _ _ => mul_one 1⟩, hg⟩

private theorem part2c_unique_cocycle {d r c : ℕ} (F : SmoothFan d r c) (a : Fin r → ℤ) :
    ∃! g : Fin c → Fin c → (Fin d → ℤ),
      AssociatedCocycle F a g ∧ IsMonomialCocycle F g := by
  let m : Fin c → (Fin d → ℤ) := fun σ => Classical.choose (F.smooth_basis σ a)
  have hm_spec : ∀ σ ρ, ρ ∈ F.coneRays σ → pairing (m σ) (F.ray ρ) = a ρ :=
    fun σ => (Classical.choose_spec (F.smooth_basis σ a)).1
  let g : Fin c → Fin c → (Fin d → ℤ) := fun σ τ i => m τ i - m σ i
  refine ⟨g, ⟨⟨m, hm_spec, fun _ _ _ => rfl⟩, ?_, ?_⟩, ?_⟩
  · intro σ τ ρ hρσ hρτ
    change pairing (fun i => m τ i - m σ i) (F.ray ρ) = 0
    rw [pairing_sub_left, hm_spec τ ρ hρτ, hm_spec σ ρ hρσ, Int.sub_self]
  · intro σ τ ω i
    dsimp only [g]
    omega
  · rintro g' ⟨⟨m', hm', hg'⟩, _⟩
    have hm_eq : ∀ σ, m' σ = m σ := by
      intro σ
      exact (Classical.choose_spec (F.smooth_basis σ a)).2 (m' σ) (hm' σ)
    funext σ τ i
    rw [hg' σ τ i, hm_eq τ, hm_eq σ]

private theorem part2c_additive {d r c : ℕ} (F : SmoothFan d r c)
    (a₁ a₂ : Fin r → ℤ) (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ))
    (h₁ : AssociatedCocycle F a₁ g₁) (h₂ : AssociatedCocycle F a₂ g₂) :
    AssociatedCocycle F (fun ρ => a₁ ρ + a₂ ρ) (fun σ τ i => g₁ σ τ i + g₂ σ τ i) := by
  rcases h₁ with ⟨m₁, hm₁, hg₁⟩
  rcases h₂ with ⟨m₂, hm₂, hg₂⟩
  refine ⟨fun σ i => m₁ σ i + m₂ σ i, ?_, ?_⟩
  · intro σ ρ hρ
    rw [pairing_add_left, hm₁ σ ρ hρ, hm₂ σ ρ hρ]
  · intro σ τ i
    dsimp only
    rw [hg₁ σ τ i, hg₂ σ τ i]
    omega

private theorem part2c_surjective {d r c : ℕ} (F : SmoothFan d r c)
    (g : Fin c → Fin c → (Fin d → ℤ)) (hg : IsMonomialCocycle F g) :
    ∃ a : Fin r → ℤ, AssociatedCocycle F a g := by
  let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
  let m : Fin c → (Fin d → ℤ) := fun σ => g σ₀ σ
  have hdiff : ∀ σ τ i, g σ τ i = m τ i - m σ i := by
    intro σ τ i
    have hcoc := hg.2 σ₀ σ τ i
    dsimp only [m]
    omega
  let a : Fin r → ℤ := fun ρ => pairing (m (Classical.choose (F.ray_covered ρ))) (F.ray ρ)
  refine ⟨a, m, ?_, hdiff⟩
  intro σ ρ hρσ
  let τ : Fin c := Classical.choose (F.ray_covered ρ)
  have hρτ : ρ ∈ F.coneRays τ := Classical.choose_spec (F.ray_covered ρ)
  have h0 : pairing (g σ τ) (F.ray ρ) = 0 := hg.1 σ τ ρ hρσ hρτ
  have hsub : pairing (g σ τ) (F.ray ρ) = pairing (m τ) (F.ray ρ) - pairing (m σ) (F.ray ρ) := by
    have heq : g σ τ = fun i => m τ i - m σ i := funext (fun i => hdiff σ τ i)
    rw [heq, pairing_sub_left]
  rw [hsub] at h0
  dsimp only [a]
  change pairing (m σ) (F.ray ρ) = pairing (m τ) (F.ray ρ)
  omega

private theorem part2c_kernel {d r c : ℕ} (F : SmoothFan d r c) (a : Fin r → ℤ) :
    AssociatedCocycle F a (fun _ _ _ => 0) ↔ ∃ m : Fin d → ℤ, divMap F m = a := by
  constructor
  · rintro ⟨m, hm, hg⟩
    let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨m σ₀, funext (fun ρ => ?_)⟩
    rcases F.ray_covered ρ with ⟨σ, hρσ⟩
    have hm_eq : m σ = m σ₀ := by
      funext i
      have h0 : (0 : ℤ) = m σ i - m σ₀ i := hg σ₀ σ i
      omega
    dsimp only [divMap]
    rw [← hm_eq]
    exact hm σ ρ hρσ
  · rintro ⟨m, rfl⟩
    refine ⟨fun _ => m, fun _ _ _ => rfl, fun _ _ _ => (Int.sub_self _).symm⟩

/-! ### Section 4: Part 3 — Concrete Smooth Fan Witnesses ($\mathbb{P}^n$ and $\mathcal{H}_r$) -/

private theorem pairing_projSpace_std {n : ℕ} (m : Fin n → ℤ) (k : Fin n) :
    pairing m (projSpaceRay n ⟨k.1, Nat.lt_succ_of_lt k.2⟩) = m k := by
  dsimp only [pairing, projSpaceRay]
  have hne : k.1 ≠ n := ne_of_lt k.2
  have hterm : ∀ i : Fin n,
      m i * (if k.1 = n then -1 else if i.1 = k.1 then 1 else 0) = if i = k then m k else 0 := by
    intro i
    rw [if_neg hne]
    by_cases hik : i = k
    · subst hik; simp
    · have hval : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      rw [if_neg hval, if_neg hik, Int.mul_zero]
  calc ∑ i : Fin n, m i * (if k.1 = n then -1 else if i.1 = k.1 then 1 else 0)
      = ∑ i : Fin n, if i = k then m k else 0 := Finset.sum_congr rfl (fun i _ => hterm i)
    _ = m k := by simp

private theorem pairing_projSpace_last {n : ℕ} (m : Fin n → ℤ) :
    pairing m (projSpaceRay n ⟨n, Nat.lt_succ_self n⟩) = -(∑ i : Fin n, m i) := by
  dsimp only [pairing, projSpaceRay]
  rw [← int_sum_neg]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

private theorem sum_fin_succ_int {n : ℕ} (f : Fin (n + 1) → ℤ) :
    ∑ ρ : Fin (n + 1), f ρ = (∑ i : Fin n, f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert ⟨n, Nat.lt_succ_self n⟩ (Finset.univ.image (fun i : Fin n => (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)))) := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases h : ρ.1 = n
    · left; exact Fin.ext h
    · right; exact ⟨⟨ρ.1, by omega⟩, Fin.ext rfl⟩
  have hnotmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉
      Finset.univ.image (fun i : Fin n => (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1))) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hval : i.1 = n := congrArg Fin.val hi
    omega
  rw [huniv, Finset.sum_insert hnotmem,
      Finset.sum_image (f := f) (g := fun i : Fin n => (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)))
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := n + 1)) h)),
      Int.add_comm]

private theorem part3a_projSpace (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : SmoothFan n (n + 1) (n + 1),
      F.ray = projSpaceRay n ∧ F.coneRays = projSpaceConeRays n ∧
      Function.Injective (divMap F) ∧
      (∀ a : Fin (n + 1) → ℤ,
        ((∑ ρ : Fin (n + 1), a ρ) = 0 ↔ ∃ m : Fin n → ℤ, divMap F m = a)) ∧
      (∀ k : ℤ, ∃ a : Fin (n + 1) → ℤ, (∑ ρ : Fin (n + 1), a ρ) = k) := by
  let F : SmoothFan n (n + 1) (n + 1) :=
    { ray := projSpaceRay n
      coneRays := projSpaceConeRays n
      nonempty_cones := Nat.succ_pos n
      ray_covered := by
        intro ρ
        by_cases h0 : ρ.1 = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have hval : ρ.1 = 1 := congrArg Fin.val h; omega
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have hval : ρ.1 = 0 := congrArg Fin.val h; omega
      smooth_basis := by
        intro σ a
        by_cases hσ : σ.1 = n
        · let m : Fin n → ℤ := fun i => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have hne : ρ ≠ σ := (Finset.mem_erase.mp hρ).1
            have hlt : ρ.1 < n := by
              have : ρ.1 ≠ n := fun h => hne (Fin.ext (h.trans hσ.symm))
              omega
            let k : Fin n := ⟨ρ.1, hlt⟩
            have hρeq : ρ = ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := Fin.ext rfl
            rw [hρeq, pairing_projSpace_std m k]
          · intro m' hm'
            funext i
            have hmem : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ∈ projSpaceConeRays n σ := by
              simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have hval : i.1 = σ.1 := congrArg Fin.val h; omega
            have h := hm' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hmem
            rw [pairing_projSpace_std] at h
            exact h
        · have hσlt : σ.1 < n := by omega
          let σ' : Fin n := ⟨σ.1, hσlt⟩
          let restSum : ℤ := ∑ i ∈ Finset.univ.erase σ', a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          let m : Fin n → ℤ := fun i =>
            if i = σ' then -(a ⟨n, Nat.lt_succ_self n⟩ + restSum)
            else a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          have hm_sum : ∑ i : Fin n, m i = -a ⟨n, Nat.lt_succ_self n⟩ := by
            rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ σ')]
            have h1 : m σ' = -(a ⟨n, Nat.lt_succ_self n⟩ + restSum) := by simp [m]
            have h2 : ∑ i ∈ Finset.univ.erase σ', m i = restSum := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hne : i ≠ σ' := (Finset.mem_erase.mp hi).1
              simp [m, hne]
            rw [h1, h2]
            omega
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have hne : ρ ≠ σ := (Finset.mem_erase.mp hρ).1
            by_cases hρn : ρ.1 = n
            · have hρeq : ρ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hρn
              rw [hρeq, pairing_projSpace_last, hm_sum, Int.neg_neg]
            · have hlt : ρ.1 < n := by omega
              let k : Fin n := ⟨ρ.1, hlt⟩
              have hk : k ≠ σ' := fun h => hne (Fin.ext (congrArg (Fin.val (n := n)) h))
              have hρeq : ρ = ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := Fin.ext rfl
              rw [hρeq, pairing_projSpace_std]
              simp [m, hk]
          · intro m' hm'
            have hother : ∀ i : Fin n, i ≠ σ' → m' i = a ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
              intro i hi
              have hmem : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ∈ projSpaceConeRays n σ := by
                simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
                intro h; exact hi (Fin.ext (congrArg (Fin.val (n := n + 1)) h))
              have h := hm' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hmem
              rw [pairing_projSpace_std] at h
              exact h
            have hlast_mem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ projSpaceConeRays n σ := by
              simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; exact hσ (congrArg Fin.val h).symm
            have hlast := hm' ⟨n, Nat.lt_succ_self n⟩ hlast_mem
            rw [pairing_projSpace_last] at hlast
            rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ σ')] at hlast
            have hrest : ∑ i ∈ Finset.univ.erase σ', m' i = restSum :=
              Finset.sum_congr rfl (fun i hi => hother i (Finset.mem_erase.mp hi).1)
            rw [hrest] at hlast
            funext i
            by_cases hi : i = σ'
            · subst hi; simp only [m, ↓reduceIte]; omega
            · simp only [m, if_neg hi]; exact hother i hi }
  refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
  · intro m₁ m₂ heq
    funext i
    have h := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    dsimp only [divMap, F] at h
    rw [pairing_projSpace_std, pairing_projSpace_std] at h
    exact h
  · intro a
    constructor
    · intro hsum
      let m : Fin n → ℤ := fun i => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      refine ⟨m, funext (fun ρ => ?_)⟩
      dsimp only [divMap, F]
      by_cases hρ : ρ.1 = n
      · have hρeq : ρ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hρ
        rw [hρeq, pairing_projSpace_last]
        rw [sum_fin_succ_int] at hsum
        dsimp only [m]
        omega
      · have hlt : ρ.1 < n := by omega
        let k : Fin n := ⟨ρ.1, hlt⟩
        have hρeq : ρ = ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := Fin.ext rfl
        rw [hρeq, pairing_projSpace_std m k]
    · rintro ⟨m, rfl⟩
      rw [sum_fin_succ_int]
      dsimp only [divMap, F]
      rw [pairing_projSpace_last]
      have hstd : (∑ i : Fin n, pairing m (projSpaceRay n ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
          ∑ i : Fin n, m i :=
        Finset.sum_congr rfl (fun i _ => pairing_projSpace_std m i)
      rw [hstd]
      omega
  · intro k
    let a : Fin (n + 1) → ℤ := fun ρ => if 0 = ρ then k else 0
    refine ⟨a, ?_⟩
    dsimp only [a]
    rw [Finset.sum_ite_eq]
    simp

private theorem pairing_fin2 (m v : Fin 2 → ℤ) :
    pairing m v = m 0 * v 0 + m 1 * v 1 := by
  dsimp only [pairing]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem hirzebruch_pairings (r : ℤ) (m : Fin 2 → ℤ) :
    pairing m (hirzebruchRay r 0) = m 0 ∧
    pairing m (hirzebruchRay r 1) = m 1 ∧
    pairing m (hirzebruchRay r 2) = -m 0 + r * m 1 ∧
    pairing m (hirzebruchRay r 3) = -m 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairing_fin2]; dsimp only [hirzebruchRay]; simp
  · rw [pairing_fin2]; dsimp only [hirzebruchRay]; simp
  · rw [pairing_fin2]; dsimp only [hirzebruchRay]; simp [Int.mul_comm]
  · rw [pairing_fin2]; dsimp only [hirzebruchRay]; simp

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  have hv2 : v = 0 ∨ v = 1 := by omega
  rcases hv2 with rfl | rfl
  · left; rfl
  · right; rfl

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem part3b_hirzebruch (r : ℤ) :
    ∃ F : SmoothFan 2 4 4,
      F.ray = hirzebruchRay r ∧ F.coneRays = hirzebruchConeRays ∧
      Function.Injective (divMap F) ∧
      (∀ a : Fin 4 → ℤ,
        ((a 0 + a 2 - r * a 1 = 0 ∧ a 1 + a 3 = 0) ↔ ∃ m : Fin 2 → ℤ, divMap F m = a)) ∧
      (∀ x y : ℤ, ∃ a : Fin 4 → ℤ, a 0 + a 2 - r * a 1 = x ∧ a 1 + a 3 = y) := by
  let F : SmoothFan 2 4 4 :=
    { ray := hirzebruchRay r
      coneRays := hirzebruchConeRays
      nonempty_cones := by omega
      ray_covered := by
        intro ρ
        rcases fin4_cases ρ with rfl | rfl | rfl | rfl
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      smooth_basis := by
        intro σ a
        rcases fin4_cases σ with rfl | rfl | rfl | rfl
        · let m : Fin 2 → ℤ := fun i => if i = 0 then a 0 else a 1
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have h01 : ρ = 0 ∨ ρ = 1 := by simpa [hirzebruchConeRays] using hρ
            rcases h01 with rfl | rfl
            · rw [(hirzebruch_pairings r m).1]; simp [m]
            · rw [(hirzebruch_pairings r m).2.1]; simp [m]
          · intro m' hm'
            have h0 := hm' 0 (by decide)
            have h1 := hm' 1 (by decide)
            rw [(hirzebruch_pairings r m').1] at h0
            rw [(hirzebruch_pairings r m').2.1] at h1
            funext i
            rcases fin2_cases i with rfl | rfl
            · exact h0
            · exact h1
        · let m : Fin 2 → ℤ := fun i => if i = 0 then r * a 1 - a 2 else a 1
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have h12 : ρ = 1 ∨ ρ = 2 := by simpa [hirzebruchConeRays] using hρ
            rcases h12 with rfl | rfl
            · rw [(hirzebruch_pairings r m).2.1]; simp [m]
            · rw [(hirzebruch_pairings r m).2.2.1]; simp [m]
          · intro m' hm'
            have h1 := hm' 1 (by decide)
            have h2 := hm' 2 (by decide)
            rw [(hirzebruch_pairings r m').2.1] at h1
            rw [(hirzebruch_pairings r m').2.2.1] at h2
            funext i
            rcases fin2_cases i with rfl | rfl
            · change m' 0 = r * a 1 - a 2; rw [h1] at h2; omega
            · exact h1
        · let m : Fin 2 → ℤ := fun i => if i = 0 then -r * a 3 - a 2 else -a 3
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have h23 : ρ = 2 ∨ ρ = 3 := by simpa [hirzebruchConeRays] using hρ
            rcases h23 with rfl | rfl
            · rw [(hirzebruch_pairings r m).2.2.1]
              change -(-r * a 3 - a 2) + r * -a 3 = a 2
              rw [Int.mul_neg, Int.neg_mul]
              omega
            · rw [(hirzebruch_pairings r m).2.2.2]; simp [m]
          · intro m' hm'
            have h2 := hm' 2 (by decide)
            have h3 := hm' 3 (by decide)
            rw [(hirzebruch_pairings r m').2.2.1] at h2
            rw [(hirzebruch_pairings r m').2.2.2] at h3
            have hm1 : m' 1 = -a 3 := by omega
            funext i
            rcases fin2_cases i with rfl | rfl
            · change m' 0 = -r * a 3 - a 2
              rw [hm1, Int.mul_neg] at h2
              rw [Int.neg_mul]
              omega
            · exact hm1
        · let m : Fin 2 → ℤ := fun i => if i = 0 then a 0 else -a 3
          refine ⟨m, ?_, ?_⟩
          · intro ρ hρ
            have h30 : ρ = 3 ∨ ρ = 0 := by simpa [hirzebruchConeRays] using hρ
            rcases h30 with rfl | rfl
            · rw [(hirzebruch_pairings r m).2.2.2]; simp [m]
            · rw [(hirzebruch_pairings r m).1]; simp [m]
          · intro m' hm'
            have h3 := hm' 3 (by decide)
            have h0 := hm' 0 (by decide)
            rw [(hirzebruch_pairings r m').2.2.2] at h3
            rw [(hirzebruch_pairings r m').1] at h0
            funext i
            rcases fin2_cases i with rfl | rfl
            · exact h0
            · change m' 1 = -a 3; omega }
  refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
  · intro m₁ m₂ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    dsimp only [divMap, F] at h0 h1
    rw [(hirzebruch_pairings r m₁).1, (hirzebruch_pairings r m₂).1] at h0
    rw [(hirzebruch_pairings r m₁).2.1, (hirzebruch_pairings r m₂).2.1] at h1
    funext i
    rcases fin2_cases i with rfl | rfl
    · exact h0
    · exact h1
  · intro a
    constructor
    · rintro ⟨h1, h2⟩
      let m : Fin 2 → ℤ := fun i => if i = 0 then a 0 else a 1
      refine ⟨m, funext (fun ρ => ?_)⟩
      dsimp only [divMap, F]
      rcases fin4_cases ρ with rfl | rfl | rfl | rfl
      · rw [(hirzebruch_pairings r m).1]; rfl
      · rw [(hirzebruch_pairings r m).2.1]; rfl
      · rw [(hirzebruch_pairings r m).2.2.1]; change -a 0 + r * a 1 = a 2; omega
      · rw [(hirzebruch_pairings r m).2.2.2]; change -a 1 = a 3; omega
    · rintro ⟨m, rfl⟩
      dsimp only [divMap, F]
      rw [(hirzebruch_pairings r m).1, (hirzebruch_pairings r m).2.1,
          (hirzebruch_pairings r m).2.2.1, (hirzebruch_pairings r m).2.2.2]
      omega
  · intro x y
    let a : Fin 4 → ℤ
      | ⟨0, _⟩ => x
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => y
    refine ⟨a, ?_, ?_⟩
    · change x + 0 - r * 0 = x; rw [Int.mul_zero]; omega
    · change 0 + y = y; omega

end OMA.P_mo_337450

open OMA.S_mo_337450 in
theorem OMA.solution : type_of% @OMA.S_mo_337450.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro d k v w m hm
    exact OMA.P_mo_337450.part1a_cone_dual v w m hm
  · intro d k₁ k₂ v₁ v₂ m₀ hm₀₁ hm₀₂ m s hm j₁ j₂ hv
    exact OMA.P_mo_337450.part1b_face_localization v₁ v₂ m₀ hm₀₁ hm₀₂ m s hm j₁ j₂ hv
  · intro d r c F
    exact ⟨fun u₁ u₂ g₁ g₂ h₁ h₂ => OMA.P_mo_337450.part2a_field_independence F u₁ u₂ g₁ g₂ h₁ h₂,
           fun g hg => OMA.P_mo_337450.part2b_lift F g hg,
           fun a => OMA.P_mo_337450.part2c_unique_cocycle F a,
           fun a₁ a₂ g₁ g₂ h₁ h₂ => OMA.P_mo_337450.part2c_additive F a₁ a₂ g₁ g₂ h₁ h₂,
           fun g hg => OMA.P_mo_337450.part2c_surjective F g hg,
           fun a => OMA.P_mo_337450.part2c_kernel F a⟩
  · exact OMA.P_mo_337450.part3a_projSpace
  · exact OMA.P_mo_337450.part3b_hirzebruch
