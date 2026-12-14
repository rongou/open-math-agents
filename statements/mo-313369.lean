import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OMA.S_mo_313369

/-!
# Leray Spectral Sequence Degeneration at `E_2` over a Product of Curves

For a smooth projective curve `C` over a field `k` covered by two affine opens `U_0, U_1`,
the product `X = C × C` is covered by the four affine opens `U_i × U_j`. The Čech double
complex `K^{p,q}` (`p, q ∈ {0, 1}`) of any vector bundle (or quasi-coherent sheaf) `E` on `X`
computes both the total sheaf cohomology `H^*(X, E)` and the Leray spectral sequence
`E_2^{p,q} = H^p(C, R^q p_* E) ⇒ H^{p+q}(X, E)` for the projection `p : X → C`.

We formalize:
1. For any product-curve Čech bicomplex `B` over a field `k`:
   - Edge isomorphisms `H^0(X, E) ≃ₗ[k] H^0(C, p_* E)` and `H^2(X, E) ≃ₗ[k] H^1(C, R^1 p_* E)`.
   - The exact Leray short exact sequence
     `0 → H^1(C, p_* E) → H^1(X, E) → H^0(C, R^1 p_* E) → 0`.
   - The direct-sum splitting `H^1(X, E) ≃ₗ[k] H^1(C, p_* E) × H^0(C, R^1 p_* E)`.
2. Explicit instantiation on `X = ℙ¹_k × ℙ¹_k` for the line bundles `𝒪(a, b)` via two-variable
   Laurent polynomial sections (`ℤ × ℤ →₀ k`), verifying non-trivial witnesses `𝒪(-2, 0)`,
   `𝒪(0, -2)`, `𝒪(-2, -2)`, and the rank-2 vector bundle `𝒪(-2, 0) ⊕ 𝒪(0, -2)`.
-/

/-- The `2 × 2` Čech double complex of a sheaf on a product of two affine-2-covered curves. -/
structure CechBicomplex (k : Type) [Field k] where
  K00 : Type
  K10 : Type
  K01 : Type
  K11 : Type
  [add00 : AddCommGroup K00]
  [mod00 : Module k K00]
  [add10 : AddCommGroup K10]
  [mod10 : Module k K10]
  [add01 : AddCommGroup K01]
  [mod01 : Module k K01]
  [add11 : AddCommGroup K11]
  [mod11 : Module k K11]
  dh0 : K00 →ₗ[k] K10
  dh1 : K01 →ₗ[k] K11
  dv0 : K00 →ₗ[k] K01
  dv1 : K10 →ₗ[k] K11
  comm : dv1.comp dh0 = dh1.comp dv0

section Instances
variable {k : Type} [Field k] (B : CechBicomplex k)
instance : AddCommGroup B.K00 := B.add00
instance : Module k B.K00 := B.mod00
instance : AddCommGroup B.K10 := B.add10
instance : Module k B.K10 := B.mod10
instance : AddCommGroup B.K01 := B.add01
instance : Module k B.K01 := B.mod01
instance : AddCommGroup B.K11 := B.add11
instance : Module k B.K11 := B.mod11
end Instances

namespace CechBicomplex

variable {k : Type} [Field k] (B : CechBicomplex k)

/-- Degree-0 total differential `D^0(x) = (d_h(x), d_v(x))`. -/
def totD0 : B.K00 →ₗ[k] B.K10 × B.K01 :=
  B.dh0.prod B.dv0

/-- Degree-1 total differential `D^1(y, z) = d_v(y) - d_h(z)`. -/
def totD1 : B.K10 × B.K01 →ₗ[k] B.K11 :=
  B.dv1.comp (LinearMap.fst k B.K10 B.K01) - B.dh1.comp (LinearMap.snd k B.K10 B.K01)

/-- Total degree-0 cohomology `H^0(X, E) = ker(D^0)`. -/
abbrev H0Tot : Type := LinearMap.ker B.totD0

/-- Total degree-1 cohomology `H^1(X, E) = ker(D^1) / im(D^0)`. -/
abbrev H1Tot : Type :=
  (LinearMap.ker B.totD1) ⧸ ((LinearMap.range B.totD0).comap (LinearMap.ker B.totD1).subtype)

/-- Total degree-2 cohomology `H^2(X, E) = K^{1,1} / im(D^1)`. -/
abbrev H2Tot : Type := B.K11 ⧸ LinearMap.range B.totD1

/-- Leray `E_1^{0,0} = ker(d_v^0)` (sections of `p_* E` on `U_0 ⊔ U_1`). -/
abbrev E1_00 : Type := LinearMap.ker B.dv0

/-- Leray `E_1^{1,0} = ker(d_v^1)` (sections of `p_* E` on `U_{01}`). -/
abbrev E1_10 : Type := LinearMap.ker B.dv1

/-- Leray `E_1^{0,1} = coker(d_v^0)` (sections of `R^1 p_* E` on `U_0 ⊔ U_1`). -/
abbrev E1_01 : Type := B.K01 ⧸ LinearMap.range B.dv0

/-- Leray `E_1^{1,1} = coker(d_v^1)` (sections of `R^1 p_* E` on `U_{01}`). -/
abbrev E1_11 : Type := B.K11 ⧸ LinearMap.range B.dv1

/-- Induced horizontal differential `d_1^{0,0} : E_1^{0,0} → E_1^{1,0}`. -/
def d1_0 : B.E1_00 →ₗ[k] B.E1_10 where
  toFun x := ⟨B.dh0 x.1, by
    change B.dv1 (B.dh0 x.1) = 0
    have h := LinearMap.congr_fun B.comm x.1
    simp only [LinearMap.comp_apply] at h
    rw [h, x.2, map_zero]⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Induced horizontal differential `d_1^{0,1} : E_1^{0,1} → E_1^{1,1}`. -/
def d1_1 : B.E1_01 →ₗ[k] B.E1_11 :=
  Submodule.liftQ (LinearMap.range B.dv0) ((Submodule.mkQ (LinearMap.range B.dv1)).comp B.dh1) (by
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h := LinearMap.congr_fun B.comm x
    simp only [LinearMap.comp_apply] at h
    exact ⟨B.dh0 x, h⟩)

/-- Leray `E_2^{0,0} = H^0(C, p_* E)`. -/
abbrev E2_00 : Type := LinearMap.ker B.d1_0

/-- Leray `E_2^{1,0} = H^1(C, p_* E)`. -/
abbrev E2_10 : Type := B.E1_10 ⧸ LinearMap.range B.d1_0

/-- Leray `E_2^{0,1} = H^0(C, R^1 p_* E)`. -/
abbrev E2_01 : Type := LinearMap.ker B.d1_1

/-- Leray `E_2^{1,1} = H^1(C, R^1 p_* E)`. -/
abbrev E2_11 : Type := B.E1_11 ⧸ LinearMap.range B.d1_1

/-- Direct sum of two Čech bicomplexes (corresponding to `E_1 ⊕ E_2`). -/
def directSum (B₁ B₂ : CechBicomplex k) : CechBicomplex k where
  K00 := B₁.K00 × B₂.K00
  K10 := B₁.K10 × B₂.K10
  K01 := B₁.K01 × B₂.K01
  K11 := B₁.K11 × B₂.K11
  dh0 := B₁.dh0.prodMap B₂.dh0
  dh1 := B₁.dh1.prodMap B₂.dh1
  dv0 := B₁.dv0.prodMap B₂.dv0
  dv1 := B₁.dv1.prodMap B₂.dv1
  comm := LinearMap.ext fun ⟨x₁, x₂⟩ =>
    Prod.ext (LinearMap.congr_fun B₁.comm x₁) (LinearMap.congr_fun B₂.comm x₂)

end CechBicomplex

/-- Submodule of two-variable Laurent polynomials `ℤ × ℤ →₀ k` supported on `P`. -/
def laurentSub (k : Type) [Field k] (P : ℤ × ℤ → Prop) : Submodule k (ℤ × ℤ →₀ k) where
  carrier := { f | ∀ m ∈ f.support, P m }
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact hf m h
    · exact hg m h
  zero_mem' m hm := by simp at hm
  smul_mem' c {f} hf m hm := hf m (Finsupp.support_smul hm)

/-- Concrete Čech bicomplex of the line bundle `𝒪(a, b)` on `ℙ¹_k × ℙ¹_k` over the
    standard 4-open affine cover `{U_i × U_j}`. -/
noncomputable def lineBundleP1xP1 (k : Type) [Field k] (a b : ℤ) : CechBicomplex k where
  K00 := (laurentSub k (fun m => 0 ≤ m.1 ∧ 0 ≤ m.2) ×
          laurentSub k (fun m => 0 ≤ m.1 ∧ m.2 ≤ b)) ×
         (laurentSub k (fun m => m.1 ≤ a ∧ 0 ≤ m.2) ×
          laurentSub k (fun m => m.1 ≤ a ∧ m.2 ≤ b))
  K10 := laurentSub k (fun m => 0 ≤ m.2) × laurentSub k (fun m => m.2 ≤ b)
  K01 := laurentSub k (fun m => 0 ≤ m.1) × laurentSub k (fun m => m.1 ≤ a)
  K11 := ℤ × ℤ →₀ k
  dh0 :=
    { toFun := fun s =>
        (⟨s.2.1.1 - s.1.1.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (s.2.1.2 m h).2
            · exact (s.1.1.2 m h).2⟩,
         ⟨s.2.2.1 - s.1.2.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (s.2.2.2 m h).2
            · exact (s.1.2.2 m h).2⟩)
      map_add' := fun x y => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun c x => by ext <;> simp [smul_sub] }
  dv0 :=
    { toFun := fun s =>
        (⟨s.1.2.1 - s.1.1.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (s.1.2.2 m h).1
            · exact (s.1.1.2 m h).1⟩,
         ⟨s.2.2.1 - s.2.1.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (s.2.2.2 m h).1
            · exact (s.2.1.2 m h).1⟩)
      map_add' := fun x y => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun c x => by ext <;> simp [smul_sub] }
  dh1 :=
    { toFun := fun t => t.2.1 - t.1.1
      map_add' := fun x y => by simp [sub_add_sub_comm]
      map_smul' := fun c x => by simp [smul_sub] }
  dv1 :=
    { toFun := fun u => u.2.1 - u.1.1
      map_add' := fun x y => by simp [sub_add_sub_comm]
      map_smul' := fun c x => by simp [smul_sub] }
  comm := LinearMap.ext fun s => Finsupp.ext fun m => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.coe_sub, Pi.sub_apply]
    abel

theorem main :
    (∀ (k : Type) [Field k] (B : CechBicomplex k),
      Nonempty (B.H0Tot ≃ₗ[k] B.E2_00) ∧
      Nonempty (B.H2Tot ≃ₗ[k] B.E2_11) ∧
      (∃ (ι : B.E2_10 →ₗ[k] B.H1Tot) (π : B.H1Tot →ₗ[k] B.E2_01),
        Function.Injective ι ∧ Function.Surjective π ∧
        LinearMap.range ι = LinearMap.ker π) ∧
      Nonempty (B.H1Tot ≃ₗ[k] B.E2_10 × B.E2_01)) ∧
    (∀ (k : Type) [Field k],
      (let E := lineBundleP1xP1 k (-2) 0
       Nonempty (E.E2_10 ≃ₗ[k] k) ∧ Subsingleton E.E2_01 ∧ Nonempty (E.H1Tot ≃ₗ[k] k)) ∧
      (let E := lineBundleP1xP1 k 0 (-2)
       Subsingleton E.E2_10 ∧ Nonempty (E.E2_01 ≃ₗ[k] k) ∧ Nonempty (E.H1Tot ≃ₗ[k] k)) ∧
      (let E := lineBundleP1xP1 k (-2) (-2)
       Subsingleton E.H1Tot ∧ Nonempty (E.E2_11 ≃ₗ[k] k) ∧ Nonempty (E.H2Tot ≃ₗ[k] k)) ∧
      (let E := CechBicomplex.directSum (lineBundleP1xP1 k (-2) 0) (lineBundleP1xP1 k 0 (-2))
       Nonempty (E.E2_10 ≃ₗ[k] k) ∧ Nonempty (E.E2_01 ≃ₗ[k] k) ∧
       Nonempty (E.H1Tot ≃ₗ[k] k × k))) := by
  sorry

end OMA.S_mo_313369
