import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_242894

/-- A Čech-Dolbeault tricomplex `C p r s = C^p(U, A^{r,s})` over a commutative ring `R`,
equipped with Čech differential `δ` and Dolbeault differentials `del` (`∂`) and `dbar` (`∂̄`). -/
structure CechDolbeaultBicomplex (R : Type) [CommRing R]
    (C : ℕ → ℕ → ℕ → Type)
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)] where
  δ : ∀ p r s, C p r s →ₗ[R] C (p + 1) r s
  del : ∀ p r s, C p r s →ₗ[R] C p (r + 1) s
  dbar : ∀ p r s, C p r s →ₗ[R] C p r (s + 1)
  δ_sq : ∀ p r s (x : C p r s), δ (p + 1) r s (δ p r s x) = 0
  del_sq : ∀ p r s (x : C p r s), del p (r + 1) s (del p r s x) = 0
  dbar_sq : ∀ p r s (x : C p r s), dbar p r (s + 1) (dbar p r s x) = 0
  del_dbar_anticomm : ∀ p r s (x : C p r s),
    del p r (s + 1) (dbar p r s x) + dbar p (r + 1) s (del p r s x) = 0
  δ_del_comm : ∀ p r s (x : C p r s),
    δ p (r + 1) s (del p r s x) = del (p + 1) r s (δ p r s x)
  δ_dbar_comm : ∀ p r s (x : C p r s),
    δ p r (s + 1) (dbar p r s x) = dbar (p + 1) r s (δ p r s x)

/-- Total degrees 0, 1, 2, 3 of the Čech-de Rham complex. -/
abbrev TotDR0 (C : ℕ → ℕ → ℕ → Type) : Type := C 0 0 0

abbrev TotDR1 (C : ℕ → ℕ → ℕ → Type) : Type :=
  C 1 0 0 × C 0 1 0 × C 0 0 1

abbrev TotDR2 (C : ℕ → ℕ → ℕ → Type) : Type :=
  C 2 0 0 × C 1 1 0 × C 1 0 1 × C 0 2 0 × C 0 1 1 × C 0 0 2

abbrev TotDR3 (C : ℕ → ℕ → ℕ → Type) : Type :=
  C 3 0 0 × C 2 1 0 × C 2 0 1 × C 1 2 0 × C 1 1 1 × C 1 0 2 ×
    C 0 3 0 × C 0 2 1 × C 0 1 2 × C 0 0 3

/-- Total differential `D = δ + (-1)^p (∂ + ∂̄)` from degree 0 to degree 1. -/
def totDR01 {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    TotDR0 C →ₗ[R] TotDR1 C where
  toFun f := (B.δ 0 0 0 f, B.del 0 0 0 f, B.dbar 0 0 0 f)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Total differential `D = δ + (-1)^p (∂ + ∂̄)` from degree 1 to degree 2. -/
def totDR12 {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    TotDR1 C →ₗ[R] TotDR2 C where
  toFun v :=
    (B.δ 1 0 0 v.1,
     -B.del 1 0 0 v.1 + B.δ 0 1 0 v.2.1,
     -B.dbar 1 0 0 v.1 + B.δ 0 0 1 v.2.2,
     B.del 0 1 0 v.2.1,
     B.dbar 0 1 0 v.2.1 + B.del 0 0 1 v.2.2,
     B.dbar 0 0 1 v.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk]
    refine Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _)
      (Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext rfl
        (Prod.ext (add_add_add_comm _ _ _ _) rfl))))
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, smul_add, Prod.smul_mk,
      RingHom.id_apply]

/-- Total differential `D = δ + (-1)^p (∂ + ∂̄)` from degree 2 to degree 3. -/
def totDR23 {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    TotDR2 C →ₗ[R] TotDR3 C where
  toFun v :=
    (B.δ 2 0 0 v.1,
     B.del 2 0 0 v.1 + B.δ 1 1 0 v.2.1,
     B.dbar 2 0 0 v.1 + B.δ 1 0 1 v.2.2.1,
     -B.del 1 1 0 v.2.1 + B.δ 0 2 0 v.2.2.2.1,
     -B.dbar 1 1 0 v.2.1 - B.del 1 0 1 v.2.2.1 + B.δ 0 1 1 v.2.2.2.2.1,
     -B.dbar 1 0 1 v.2.2.1 + B.δ 0 0 2 v.2.2.2.2.2,
     B.del 0 2 0 v.2.2.2.1,
     B.dbar 0 2 0 v.2.2.2.1 + B.del 0 1 1 v.2.2.2.2.1,
     B.dbar 0 1 1 v.2.2.2.2.1 + B.del 0 0 2 v.2.2.2.2.2,
     B.dbar 0 0 2 v.2.2.2.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, sub_eq_add_neg, Prod.mk_add_mk]
    refine Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _)
      (Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_add_add_comm _ _ _ _)
        (Prod.ext ?_ (Prod.ext (add_add_add_comm _ _ _ _)
          (Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _)
            (Prod.ext (add_add_add_comm _ _ _ _) rfl))))))))
    dsimp only; rw [add_add_add_comm (-B.dbar 1 1 0 x.2.1), add_add_add_comm]
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, smul_add, smul_sub, Prod.smul_mk,
      RingHom.id_apply]

/-- Total degrees 0, 1, 2 of the `(1, •)` Čech-Dolbeault complex. -/
abbrev TotDbar0 (C : ℕ → ℕ → ℕ → Type) : Type := C 0 1 0

abbrev TotDbar1 (C : ℕ → ℕ → ℕ → Type) : Type := C 1 1 0 × C 0 1 1

abbrev TotDbar2 (C : ℕ → ℕ → ℕ → Type) : Type := C 2 1 0 × C 1 1 1 × C 0 1 2

/-- Total Dolbeault differential `D_{∂̄} = δ + (-1)^p ∂̄` from degree 0 to degree 1. -/
def totDbar01 {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    TotDbar0 C →ₗ[R] TotDbar1 C where
  toFun θ := (B.δ 0 1 0 θ, B.dbar 0 1 0 θ)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Total Dolbeault differential `D_{∂̄} = δ + (-1)^p ∂̄` from degree 1 to degree 2. -/
def totDbar12 {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    TotDbar1 C →ₗ[R] TotDbar2 C where
  toFun v := (B.δ 1 1 0 v.1, -B.dbar 1 1 0 v.1 + B.δ 0 1 1 v.2, B.dbar 0 1 1 v.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk]
    exact Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _) rfl)
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, smul_add, Prod.smul_mk,
      RingHom.id_apply]

/-- Degree-1 Čech-de Rham total cohomology `H^1(Tot_dR)`. -/
abbrev H1TotDR {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) : Type :=
  LinearMap.ker (totDR12 B) ⧸
    (LinearMap.range (totDR01 B)).comap (LinearMap.ker (totDR12 B)).subtype

/-- Degree-2 Čech-de Rham total cohomology `H^2(Tot_dR)`. -/
abbrev H2TotDR {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) : Type :=
  LinearMap.ker (totDR23 B) ⧸
    (LinearMap.range (totDR12 B)).comap (LinearMap.ker (totDR23 B)).subtype

/-- Degree-`(1,1)` Čech-Dolbeault total cohomology `H^1(Tot_{∂̄}^{1,•})`. -/
abbrev H11TotDbar {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) : Type :=
  LinearMap.ker (totDbar12 B) ⧸
    (LinearMap.range (totDbar01 B)).comap (LinearMap.ker (totDbar12 B)).subtype

/-- Main theorem for MO 242894:
1. Total differentials `D_dR = δ + (-1)^p(∂ + ∂̄)` and `D_{∂̄} = δ + (-1)^p ∂̄` square to zero.
2. Degree-1 sign discrepancy (Conrad's remark): for a global holomorphic 1-form `β = ∂f`
   (`∂̄f = 0`, `δβ = 0`) and connecting Čech 1-cocycle `c = δf`, `[β] = -[c]` in `H^1(Tot_dR)`.
3. Degree-2 sign cancellation (`c_1' = c_1`): for a line bundle logarithm cochain `ℓ` (`∂̄ℓ = 0`,
   `c = δℓ`, `α = ∂ℓ = dlog(g)`) and a `(1,0)`-connection `θ` (`δθ = α`, `∂θ = 0`) with curvature
   `(1,1)`-form `Ω = ∂̄θ`, `Ω` is global, `d`-closed, and `∂̄`-closed, and BOTH `[c] = -[Ω]` in
   `H^2(Tot_dR)` AND `[α] = -[Ω]` in `H^{1,1}(Tot_{∂̄})`, so `c_1` and `c_1'` agree with sign `+1`.
4. Over any field `K` with `2 ≠ 0`, explicit nontrivial bicomplexes witness BOTH the genuine
   degree-1 sign discrepancy (`[β] = -[c] ≠ [c]`) and the nontrivial degree-2 agreement
   (`[c] = -[Ω] ≠ 0` and `[α] = -[Ω] ≠ 0`). -/
theorem main :
    (∀ (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
        [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
        (B : CechDolbeaultBicomplex R C),
      (∀ f : TotDR0 C, totDR12 B (totDR01 B f) = 0) ∧
      (∀ v : TotDR1 C, totDR23 B (totDR12 B v) = 0) ∧
      (∀ θ : TotDbar0 C, totDbar12 B (totDbar01 B θ) = 0)) ∧
    (∀ (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
        [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
        (B : CechDolbeaultBicomplex R C) (f : C 0 0 0),
      B.dbar 0 0 0 f = 0 →
      B.δ 0 1 0 (B.del 0 0 0 f) = 0 →
      let c : C 1 0 0 := B.δ 0 0 0 f
      let β : C 0 1 0 := B.del 0 0 0 f
      ∃ (hc : (c, 0, 0) ∈ LinearMap.ker (totDR12 B))
        (hβ : (0, β, 0) ∈ LinearMap.ker (totDR12 B)),
        (Submodule.Quotient.mk ⟨(0, β, 0), hβ⟩ : H1TotDR B) =
          -(Submodule.Quotient.mk ⟨(c, 0, 0), hc⟩ : H1TotDR B)) ∧
    (∀ (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
        [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
        (B : CechDolbeaultBicomplex R C) (ℓ : C 1 0 0) (θ : C 0 1 0),
      B.dbar 1 0 0 ℓ = 0 →
      B.δ 0 1 0 θ = B.del 1 0 0 ℓ →
      B.del 0 1 0 θ = 0 →
      let c : C 2 0 0 := B.δ 1 0 0 ℓ
      let α : C 1 1 0 := B.del 1 0 0 ℓ
      let Ω : C 0 1 1 := B.dbar 0 1 0 θ
      (B.δ 0 1 1 Ω = 0 ∧ B.del 0 1 1 Ω = 0 ∧ B.dbar 0 1 1 Ω = 0) ∧
      (∃ (hc : (c, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B))
         (hΩ : (0, 0, 0, 0, Ω, 0) ∈ LinearMap.ker (totDR23 B)),
        (Submodule.Quotient.mk ⟨(c, 0, 0, 0, 0, 0), hc⟩ : H2TotDR B) =
          -(Submodule.Quotient.mk ⟨(0, 0, 0, 0, Ω, 0), hΩ⟩ : H2TotDR B)) ∧
      (∃ (hα : (α, 0) ∈ LinearMap.ker (totDbar12 B))
         (hΩ : (0, Ω) ∈ LinearMap.ker (totDbar12 B)),
        (Submodule.Quotient.mk ⟨(α, 0), hα⟩ : H11TotDbar B) =
          -(Submodule.Quotient.mk ⟨(0, Ω), hΩ⟩ : H11TotDbar B))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∃ (B1 : CechDolbeaultBicomplex K (fun _ _ _ => K)) (f : K),
        B1.dbar 0 0 0 f = 0 ∧
        B1.δ 0 1 0 (B1.del 0 0 0 f) = 0 ∧
        ∃ (hc : (B1.δ 0 0 0 f, 0, 0) ∈ LinearMap.ker (totDR12 B1))
          (hβ : (0, B1.del 0 0 0 f, 0) ∈ LinearMap.ker (totDR12 B1)),
          (Submodule.Quotient.mk ⟨(0, B1.del 0 0 0 f, 0), hβ⟩ : H1TotDR B1) ≠
            (Submodule.Quotient.mk ⟨(B1.δ 0 0 0 f, 0, 0), hc⟩ : H1TotDR B1)) ∧
      (∃ (B2 : CechDolbeaultBicomplex K (fun _ _ _ => K)) (ℓ : K) (θ : K),
        B2.dbar 1 0 0 ℓ = 0 ∧
        B2.δ 0 1 0 θ = B2.del 1 0 0 ℓ ∧
        B2.del 0 1 0 θ = 0 ∧
        (∃ hc : (B2.δ 1 0 0 ℓ, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B2),
          (Submodule.Quotient.mk ⟨(B2.δ 1 0 0 ℓ, 0, 0, 0, 0, 0), hc⟩ : H2TotDR B2) ≠ 0) ∧
        (∃ hα : (B2.del 1 0 0 ℓ, 0) ∈ LinearMap.ker (totDbar12 B2),
          (Submodule.Quotient.mk ⟨(B2.del 1 0 0 ℓ, 0), hα⟩ : H11TotDbar B2) ≠ 0))) := by
  sorry

end OMA.S_mo_242894
