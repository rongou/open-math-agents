import OMAStatements.S_mo_88441

namespace OMA.P_mo_88441

open OMA.S_mo_88441

/-! ### Part 1: Galois / bicentralizer closure theory -/

private lemma le_bicentralizer {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hc
  exact (hc h hh).symm

private lemma centralizer_antitone {Γ : Type*} [Group Γ] {H K : Subgroup Γ} (hHK : H ≤ K) :
    Subgroup.centralizer (K : Set Γ) ≤ Subgroup.centralizer (H : Set Γ) := by
  intro c hc
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro h hh
  exact hc h (hHK hh)

private theorem part1 {Γ : Type} [Group Γ] (H : Subgroup Γ) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) ∧
    Subgroup.centralizer
      (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) : Set Γ) =
      Subgroup.centralizer (H : Set Γ) ∧
    (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) = H ↔
      ∃ K : Subgroup Γ, H = Subgroup.centralizer (K : Set Γ)) := by
  have h1 : H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) :=
    le_bicentralizer H
  have h3 : Subgroup.centralizer
      (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) : Set Γ) =
      Subgroup.centralizer (H : Set Γ) :=
    le_antisymm (centralizer_antitone h1) (le_bicentralizer (Subgroup.centralizer (H : Set Γ)))
  refine ⟨h1, h3, ?_⟩
  constructor
  · intro hEq
    exact ⟨Subgroup.centralizer (H : Set Γ), hEq.symm⟩
  · rintro ⟨K, rfl⟩
    exact le_antisymm
      (centralizer_antitone (le_bicentralizer K))
      (le_bicentralizer (Subgroup.centralizer (K : Set Γ)))

/-! ### Part 2: Regular action and bi-invariant automorphism subgroups -/

private lemma leftMulHom_injective {G : Type*} [Group G] :
    Function.Injective (leftMulHom G) := by
  intro g₁ g₂ h
  have h1 := Equiv.congr_fun h 1
  change g₁ * 1 = g₂ * 1 at h1
  rwa [mul_one, mul_one] at h1

private lemma centralizer_leftMul {G : Type*} [Group G] :
    Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) = rightMulSubgroup G := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hσ
    refine ⟨σ 1, ?_⟩
    ext x
    have hx := hσ (leftMulHom G x) ⟨x, rfl⟩
    have hx1 := Equiv.congr_fun hx 1
    change x * σ 1 = σ (x * 1) at hx1
    rw [mul_one] at hx1
    exact hx1.symm
  · rintro ⟨g, rfl⟩ τ ⟨h, rfl⟩
    ext x
    change h * (x * g) = (h * x) * g
    exact (mul_assoc h x g).symm

private lemma centralizer_rightMul {G : Type*} [Group G] :
    Subgroup.centralizer (rightMulSubgroup G : Set (Equiv.Perm G)) = (leftMulHom G).range := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hσ
    refine ⟨σ 1, ?_⟩
    ext x
    have hx := hσ (Equiv.mulRight x) ⟨x, rfl⟩
    have hx1 := Equiv.congr_fun hx 1
    change σ 1 * x = σ (1 * x) at hx1
    rw [one_mul] at hx1
    exact hx1
  · rintro ⟨g, rfl⟩ τ ⟨h, rfl⟩
    ext x
    change (g * x) * h = g * (x * h)
    exact mul_assoc g x h

private theorem part2 {G : Type} [Group G] :
    Function.Injective (leftMulHom G) ∧
    Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) = rightMulSubgroup G ∧
    Subgroup.centralizer (rightMulSubgroup G : Set (Equiv.Perm G)) = (leftMulHom G).range ∧
    Subgroup.centralizer
      (Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) : Set (Equiv.Perm G)) =
      (leftMulHom G).range ∧
    ∀ Aut : Subgroup (Equiv.Perm G),
      (leftMulHom G).range ≤ Aut → rightMulSubgroup G ≤ Aut →
      Aut ⊓ Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) =
        rightMulSubgroup G ∧
      Aut ⊓ Subgroup.centralizer
        ((Aut ⊓ Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) :
          Subgroup (Equiv.Perm G)) : Set (Equiv.Perm G)) =
        (leftMulHom G).range := by
  refine ⟨leftMulHom_injective, centralizer_leftMul, centralizer_rightMul, ?_, ?_⟩
  · rw [centralizer_leftMul, centralizer_rightMul]
  · intro Aut hL hR
    have h1 : Aut ⊓ Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) =
        rightMulSubgroup G := by
      rw [centralizer_leftMul]
      exact inf_eq_right.mpr hR
    refine ⟨h1, ?_⟩
    rw [h1, centralizer_rightMul]
    exact inf_eq_right.mpr hL

/-! ### Part 3: Simply transitive actions criterion -/

private theorem part3 {G X : Type} [Group G] (hX : Nonempty X) (φ : G →* Equiv.Perm X)
    (hst : ∀ x y : X, ∃! g : G, φ g x = y) :
    Function.Injective φ ∧
    Subgroup.centralizer (Subgroup.centralizer (φ.range : Set (Equiv.Perm X)) : Set (Equiv.Perm X)) =
      φ.range := by
  rcases hX with ⟨x₀⟩
  have hinj : Function.Injective φ := by
    intro g₁ g₂ h
    have h1 : φ g₁ x₀ = φ g₂ x₀ := Equiv.congr_fun h x₀
    exact (hst x₀ (φ g₂ x₀)).unique h1 rfl
  refine ⟨hinj, ?_⟩
  let e : G ≃ X :=
    { toFun := fun g => φ g x₀
      invFun := fun x => (hst x₀ x).choose
      left_inv := fun g =>
        (hst x₀ (φ g x₀)).unique (hst x₀ (φ g x₀)).choose_spec.1 rfl
      right_inv := fun x => (hst x₀ x).choose_spec.1 }
  let conj : Equiv.Perm G ≃* Equiv.Perm X :=
    { toFun := fun σ => (e.symm.trans σ).trans e
      invFun := fun τ => (e.trans τ).trans e.symm
      left_inv := fun σ => by ext g; simp
      right_inv := fun τ => by ext x; simp
      map_mul' := fun σ₁ σ₂ => by ext x; simp }
  have hconj_range : (leftMulHom G).range.map conj.toMonoidHom = φ.range := by
    ext τ
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨g, ?_⟩
      ext x
      have hx : φ (e.symm x) x₀ = x := e.apply_symm_apply x
      change φ g x = φ (g * e.symm x) x₀
      rw [map_mul]
      change φ g x = φ g (φ (e.symm x) x₀)
      rw [hx]
    · rintro ⟨g, rfl⟩
      refine ⟨leftMulHom G g, ⟨g, rfl⟩, ?_⟩
      ext x
      have hx : φ (e.symm x) x₀ = x := e.apply_symm_apply x
      change φ (g * e.symm x) x₀ = φ g x
      rw [map_mul]
      change φ g (φ (e.symm x) x₀) = φ g x
      rw [hx]
  have hconj_cent : ∀ H : Subgroup (Equiv.Perm G),
      Subgroup.centralizer ((H.map conj.toMonoidHom : Subgroup (Equiv.Perm X)) : Set (Equiv.Perm X)) =
      (Subgroup.centralizer (H : Set (Equiv.Perm G))).map conj.toMonoidHom := by
    intro H
    ext τ
    rw [Subgroup.mem_centralizer_iff]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_centralizer_iff]
    constructor
    · intro hτ
      refine ⟨conj.symm τ, fun σ hσ => ?_, conj.apply_symm_apply τ⟩
      apply conj.injective
      rw [map_mul, map_mul, conj.apply_symm_apply]
      exact hτ (conj σ) ⟨σ, hσ, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩ _ ⟨σ, hσ, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [← map_mul, ← map_mul, hρ σ hσ]
  rw [← hconj_range, hconj_cent, hconj_cent, centralizer_leftMul, centralizer_rightMul]

/-! ### Part 4: Finite counterexamples on `Fin 4` -/

private def swap01 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | x => x
  invFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | x => x
  left_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def swap23 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | x => x
  invFun
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | x => x
  left_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def H1 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ = 1 ∨ σ = swap01}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro σ τ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul swap01)
    · exact Or.inr (mul_one swap01)
    · left
      ext x
      rcases x with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  inv_mem' := by
    rintro σ (rfl | rfl)
    · exact Or.inl inv_one
    · right
      ext x
      rcases x with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private lemma swap23_mem_bicent_H1 :
    swap23 ∈ Subgroup.centralizer (Subgroup.centralizer (H1 : Set (Equiv.Perm (Fin 4))) :
      Set (Equiv.Perm (Fin 4))) := by
  rw [Subgroup.mem_centralizer_iff]
  intro ρ hρ
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hρ
  have hcomm : swap01 * ρ = ρ * swap01 := hρ swap01 (Or.inr rfl)
  have h2 : swap01 (ρ 2) = ρ 2 := Equiv.congr_fun hcomm 2
  have h3 : swap01 (ρ 3) = ρ 3 := Equiv.congr_fun hcomm 3
  have hfix : ∀ y : Fin 4, swap01 y = y → y = 2 ∨ y = 3 := by
    rintro ⟨n, hn⟩ hy
    match n, hn with
    | 0, _ => cases hy
    | 1, _ => cases hy
    | 2, _ => exact Or.inl rfl
    | 3, _ => exact Or.inr rfl
  have h2' := hfix (ρ 2) h2
  have h3' := hfix (ρ 3) h3
  have h23_ne : ρ 2 ≠ ρ 3 := fun h => absurd (ρ.injective h) (by decide)
  have h01 : ∀ x : Fin 4, x = 0 ∨ x = 1 → ρ x = 0 ∨ ρ x = 1 := by
    intro x hx
    rcases h : ρ x with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | 2, _ =>
      exfalso
      rcases h2' with h22 | h23
      · have := ρ.injective (h.trans h22.symm)
        rcases hx with rfl | rfl <;> exact absurd this (by decide)
      · rcases h3' with h32 | h33
        · have := ρ.injective (h.trans h32.symm)
          rcases hx with rfl | rfl <;> exact absurd this (by decide)
        · exact h23_ne (h23.trans h33.symm)
    | 3, _ =>
      exfalso
      rcases h2' with h22 | h23
      · rcases h3' with h32 | h33
        · exact h23_ne (h22.trans h32.symm)
        · have := ρ.injective (h.trans h33.symm)
          rcases hx with rfl | rfl <;> exact absurd this (by decide)
      · have := ρ.injective (h.trans h23.symm)
        rcases hx with rfl | rfl <;> exact absurd this (by decide)
  refine Equiv.ext fun x => ?_
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change ρ 0 = swap23 (ρ 0)
    rcases h01 0 (Or.inl rfl) with h0' | h0' <;> rw [h0'] <;> rfl
  | 1, _ =>
    change ρ 1 = swap23 (ρ 1)
    rcases h01 1 (Or.inr rfl) with h1' | h1' <;> rw [h1'] <;> rfl
  | 2, _ =>
    change ρ 3 = swap23 (ρ 2)
    rcases h2' with h22 | h23 <;> rcases h3' with h32 | h33
    · exact absurd (h22.trans h32.symm) h23_ne
    · rw [h22, h33]; rfl
    · rw [h23, h32]; rfl
    · exact absurd (h23.trans h33.symm) h23_ne
  | 3, _ =>
    change ρ 2 = swap23 (ρ 3)
    rcases h2' with h22 | h23 <;> rcases h3' with h32 | h33
    · exact absurd (h22.trans h32.symm) h23_ne
    · rw [h22, h33]; rfl
    · rw [h23, h32]; rfl
    · exact absurd (h23.trans h33.symm) h23_ne

private theorem part4a :
    ∃ H₁ : Subgroup (Equiv.Perm (Fin 4)),
      H₁ < Subgroup.centralizer (Subgroup.centralizer (H₁ : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) := by
  refine ⟨H1, lt_of_le_of_ne (le_bicentralizer H1) ?_⟩
  intro hEq
  have hmem : swap23 ∈ H1 := hEq ▸ swap23_mem_bicent_H1
  rcases hmem with h1 | h2
  · exact absurd (Equiv.congr_fun h1 2) (by decide)
  · exact absurd (Equiv.congr_fun h2 2) (by decide)

/-! ### Part 4b: Transitive faithful counterexample `A₄ ≤ Perm (Fin 4)` -/

private def cyc012 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | x => x
  invFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | x => x
  left_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def cyc013 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨0, by omega⟩
    | x => x
  invFun
    | ⟨0, _⟩ => ⟨3, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨1, by omega⟩
    | x => x
  left_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def cyc023 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨0, by omega⟩
    | x => x
  invFun
    | ⟨0, _⟩ => ⟨3, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | x => x
  left_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv x := by rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def A4 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure ({cyc012, cyc013, cyc023} : Set (Equiv.Perm (Fin 4)))

private def ev4 (a0 a1 a2 a3 : Fin 4) : Bool :=
  xor (decide (a1 < a0))
    (xor (decide (a2 < a0))
      (xor (decide (a3 < a0))
        (xor (decide (a2 < a1))
          (xor (decide (a3 < a1)) (decide (a3 < a2)))))) == false

private def isEvenPerm4 (σ : Equiv.Perm (Fin 4)) : Bool :=
  ev4 (σ 0) (σ 1) (σ 2) (σ 3)

private lemma decide_lt_swap {a b : Fin 4} (h : a ≠ b) :
    decide (a < b) = !decide (b < a) := by
  have hval : a.1 ≠ b.1 := fun hv => h (Fin.ext hv)
  by_cases hab : a.1 < b.1
  · have h1 : a < b := hab
    have h2 : ¬ b < a := by show ¬ b.1 < a.1; omega
    simp [h1, h2]
  · have h1 : ¬ a < b := hab
    have h2 : b < a := by show b.1 < a.1; omega
    simp [h1, h2]

private lemma ev4_cyc012 {a0 a1 a2 a3 : Fin 4} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) :
    ev4 a1 a2 a0 a3 = ev4 a0 a1 a2 a3 := by
  unfold ev4
  rw [decide_lt_swap h01, decide_lt_swap h02]
  generalize decide (a1 < a0) = b01
  generalize decide (a2 < a0) = b02
  generalize decide (a3 < a0) = b03
  generalize decide (a2 < a1) = b12
  generalize decide (a3 < a1) = b13
  generalize decide (a3 < a2) = b23
  revert b01 b02 b03 b12 b13 b23
  decide

private lemma ev4_cyc013 {a0 a1 a2 a3 : Fin 4}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h23 : a2 ≠ a3) :
    ev4 a1 a3 a2 a0 = ev4 a0 a1 a2 a3 := by
  unfold ev4
  rw [decide_lt_swap h01, decide_lt_swap h02, decide_lt_swap h03, decide_lt_swap h23]
  generalize decide (a1 < a0) = b01
  generalize decide (a2 < a0) = b02
  generalize decide (a3 < a0) = b03
  generalize decide (a2 < a1) = b12
  generalize decide (a3 < a1) = b13
  generalize decide (a3 < a2) = b23
  revert b01 b02 b03 b12 b13 b23
  decide

private lemma ev4_cyc023 {a0 a1 a2 a3 : Fin 4}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h12 : a1 ≠ a2) :
    ev4 a2 a1 a3 a0 = ev4 a0 a1 a2 a3 := by
  unfold ev4
  rw [decide_lt_swap h01, decide_lt_swap h02, decide_lt_swap h03, decide_lt_swap h12]
  generalize decide (a1 < a0) = b01
  generalize decide (a2 < a0) = b02
  generalize decide (a3 < a0) = b03
  generalize decide (a2 < a1) = b12
  generalize decide (a3 < a1) = b13
  generalize decide (a3 < a2) = b23
  revert b01 b02 b03 b12 b13 b23
  decide

private lemma isEvenPerm4_mul_of_mem_A4 {τ : Equiv.Perm (Fin 4)} (hτ : τ ∈ A4) :
    ∀ σ : Equiv.Perm (Fin 4), isEvenPerm4 (σ * τ) = isEvenPerm4 σ := by
  refine Subgroup.closure_induction (p := fun τ _ => ∀ σ, isEvenPerm4 (σ * τ) = isEvenPerm4 σ)
    ?_ ?_ ?_ ?_ hτ
  · intro g hg σ
    have hd : ∀ i j : Fin 4, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
    rcases hg with rfl | rfl | rfl
    · exact ev4_cyc012 (hd 0 1 (by decide)) (hd 0 2 (by decide))
    · exact ev4_cyc013 (hd 0 1 (by decide)) (hd 0 2 (by decide))
        (hd 0 3 (by decide)) (hd 2 3 (by decide))
    · exact ev4_cyc023 (hd 0 1 (by decide)) (hd 0 2 (by decide))
        (hd 0 3 (by decide)) (hd 1 2 (by decide))
  · intro σ; rw [mul_one]
  · intro x y _ _ hx hy σ
    rw [← mul_assoc, hy, hx]
  · intro x _ hx σ
    have h := hx (σ * x⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm

private lemma isEvenPerm4_of_mem_A4 {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ A4) :
    isEvenPerm4 σ = true := by
  have h := isEvenPerm4_mul_of_mem_A4 hσ 1
  rw [one_mul] at h
  exact h

private lemma A4_trans : ∀ x y : Fin 4, ∃ σ ∈ A4, σ x = y := by
  have h12 : cyc012 ∈ A4 := Subgroup.subset_closure (Or.inl rfl)
  have h13 : cyc013 ∈ A4 := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have h23 : cyc023 ∈ A4 := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have h0 : ∀ y : Fin 4, ∃ σ ∈ A4, σ 0 = y := by
    rintro ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact ⟨1, A4.one_mem, rfl⟩
    | 1, _ => exact ⟨cyc012, h12, rfl⟩
    | 2, _ => exact ⟨cyc023, h23, rfl⟩
    | 3, _ => exact ⟨cyc013⁻¹, A4.inv_mem h13, rfl⟩
  intro x y
  obtain ⟨σ, hσ, hσx⟩ := h0 x
  obtain ⟨τ, hτ, hτy⟩ := h0 y
  refine ⟨τ * σ⁻¹, A4.mul_mem hτ (A4.inv_mem hσ), ?_⟩
  change τ (σ.symm x) = y
  rw [← hσx, Equiv.symm_apply_apply, hτy]

private lemma A4_centralizer_eq_bot :
    Subgroup.centralizer (A4 : Set (Equiv.Perm (Fin 4))) = ⊥ := by
  have h12 : cyc012 ∈ A4 := Subgroup.subset_closure (Or.inl rfl)
  have h13 : cyc013 ∈ A4 := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have h23 : cyc023 ∈ A4 := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  rw [eq_bot_iff]
  intro ρ hρ
  rw [Subgroup.mem_centralizer_iff] at hρ
  have hc1 : cyc012 * ρ = ρ * cyc012 := hρ cyc012 h12
  have hc2 : cyc013 * ρ = ρ * cyc013 := hρ cyc013 h13
  have hc3 : cyc023 * ρ = ρ * cyc023 := hρ cyc023 h23
  have hfix3 : cyc012 (ρ 3) = ρ 3 := Equiv.congr_fun hc1 3
  have hfix2 : cyc013 (ρ 2) = ρ 2 := Equiv.congr_fun hc2 2
  have hfix1 : cyc023 (ρ 1) = ρ 1 := Equiv.congr_fun hc3 1
  have hρ3 : ρ 3 = 3 := by
    rcases h : ρ 3 with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rw [h] at hfix3; cases hfix3
    | 1, _ => rw [h] at hfix3; cases hfix3
    | 2, _ => rw [h] at hfix3; cases hfix3
    | 3, _ => rfl
  have hρ2 : ρ 2 = 2 := by
    rcases h : ρ 2 with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rw [h] at hfix2; cases hfix2
    | 1, _ => rw [h] at hfix2; cases hfix2
    | 2, _ => rfl
    | 3, _ => rw [h] at hfix2; cases hfix2
  have hρ1 : ρ 1 = 1 := by
    rcases h : ρ 1 with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rw [h] at hfix1; cases hfix1
    | 1, _ => rfl
    | 2, _ => rw [h] at hfix1; cases hfix1
    | 3, _ => rw [h] at hfix1; cases hfix1
  have hρ0 : ρ 0 = 0 := by
    rcases h : ρ 0 with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => exact absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
    | 2, _ => exact absurd (ρ.injective (h.trans hρ2.symm)) (by decide)
    | 3, _ => exact absurd (ρ.injective (h.trans hρ3.symm)) (by decide)
  change ρ = 1
  refine Equiv.ext fun x => ?_
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hρ0
  | 1, _ => exact hρ1
  | 2, _ => exact hρ2
  | 3, _ => exact hρ3

private theorem part4b :
    ∃ H₂ : Subgroup (Equiv.Perm (Fin 4)),
      (∀ x y : Fin 4, ∃ σ ∈ H₂, σ x = y) ∧
      Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
      Subgroup.centralizer (Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) = ⊤ ∧
      H₂ ≠ ⊤ := by
  refine ⟨A4, A4_trans, A4_centralizer_eq_bot, ?_, ?_⟩
  · rw [A4_centralizer_eq_bot]
    ext σ
    simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_top, iff_true]
    intro h hh
    have h1 : h = 1 := Subgroup.mem_bot.mp hh
    rw [h1, one_mul, mul_one]
  · intro htop
    have hmem : swap01 ∈ A4 := htop ▸ Subgroup.mem_top swap01
    have hev : isEvenPerm4 swap01 = true := isEvenPerm4_of_mem_A4 hmem
    cases hev

end OMA.P_mo_88441

theorem OMA.solution : type_of% @OMA.S_mo_88441.main :=
  ⟨OMA.P_mo_88441.part1,
   OMA.P_mo_88441.part2,
   OMA.P_mo_88441.part3,
   OMA.P_mo_88441.part4a,
   OMA.P_mo_88441.part4b⟩
