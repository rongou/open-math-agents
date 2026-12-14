import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_268459

/-- Standard filtration of an `R`-module `V` with subquotient weights listed in `L : List ι`,
    where `M : ι → Type` is the family of Verma modules `M(λ)`.
    - `[]` corresponds to the zero module (`Subsingleton V`);
    - `lam :: rest` means there exists a submodule `N ≤ V` with `N ≃ₗ[R] M lam`
      such that `V ⧸ N` admits a standard filtration with weights `rest`. -/
def HasStdFilt (R : Type) [Ring R] {ι : Type}
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    List ι → ∀ (V : Type) [AddCommGroup V] [Module R V], Prop
  | [], V, _, _ => Subsingleton V
  | lam :: rest, V, _, _ =>
      ∃ (N : Submodule R V), Nonempty (N ≃ₗ[R] M lam) ∧ HasStdFilt R M rest (V ⧸ N)

/-- Concrete `ℤ`-linear operator `a` on `V = P(-2) ⊕ M(0) ≅ ℤ⁵` in the principal block
    `O₀(sl₂)` quiver algebra `ℤQ/(ba)` (coordinates `(p_{-2}, p_0, p'_{-2}, e_0, e_{-2})`). -/
def sl2OpA : (Fin 5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun v i :=
    match i with
    | 2 => v 1
    | 4 => v 3
    | _ => 0
  map_add' u v := by
    funext i
    match i with
    | 0 | 1 | 3 => rfl
    | 2 | 4 => rfl
  map_smul' r v := by
    funext i
    match i with
    | 0 | 1 | 3 => simp
    | 2 | 4 => rfl

/-- Concrete `ℤ`-linear operator `b` on `V = P(-2) ⊕ M(0) ≅ ℤ⁵` in `O₀(sl₂)`. -/
def sl2OpB : (Fin 5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun v i :=
    match i with
    | 1 => v 0
    | _ => 0
  map_add' u v := by
    funext i
    match i with
    | 0 | 2 | 3 | 4 => rfl
    | 1 => rfl
  map_smul' r v := by
    funext i
    match i with
    | 0 | 2 | 3 | 4 => simp
    | 1 => rfl

/-- Operator `a` on the Verma module `M(0) ≅ ℤ²` in `O₀(sl₂)`. -/
def sl2M0OpA : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun w i :=
    match i with
    | 1 => w 0
    | _ => 0
  map_add' u v := by
    funext i
    match i with
    | 0 | 1 => rfl
  map_smul' r v := by
    funext i
    match i with
    | 0 => simp
    | 1 => rfl

/-- Surjective projection `φ : P(-2) ⊕ M(0) ↠ M(0)` onto the second summand. -/
def sl2Proj : (Fin 5 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v i :=
    match i with
    | 0 => v 3
    | 1 => v 4
  map_add' u v := by
    funext i
    match i with
    | 0 | 1 => rfl
  map_smul' r v := by
    funext i
    match i with
    | 0 | 1 => rfl

/-- Maximal-weight Verma submodule `N = M(0) ⊕ 0 ⊂ P(-2) ⊕ M(0)` (spanned by `p_0, p'_{-2}`). -/
def sl2SubN : Submodule ℤ (Fin 5 → ℤ) where
  carrier := {v | v 0 = 0 ∧ v 3 = 0 ∧ v 4 = 0}
  add_mem' := by
    rintro u v ⟨hu0, hu3, hu4⟩ ⟨hv0, hv3, hv4⟩
    exact ⟨by simp [hu0, hv0], by simp [hu3, hv3], by simp [hu4, hv4]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := by
    rintro r v ⟨hv0, hv3, hv4⟩
    exact ⟨by simp [hv0], by simp [hv3], by simp [hv4]⟩

/--
Humphreys Exercise 3.7(a) on standard filtrations in BGG Category `O`, together with the exact
dichotomy for `φ|_N` and a concrete `O₀(sl₂)` counterexample to the sub-claim `ker φ ≅ V/M(λ)`
when `μ = λ` and `φ|_N = 0`:

1. **General Standard-Filtration Kernel Theorem (Humphreys Ex. 3.7(a))**:
   Over any ring `R`, let `M : ι → Type` be a family of nontrivial `R`-modules (Verma modules)
   indexed by a poset `(ι, le)` satisfying:
   - `Hom(M λ, M μ) ≠ 0 → le λ μ`;
   - every nonzero endomorphism of `M μ` is bijective;
   - `Ext¹(M λ, M ν) = 0` whenever `¬ (le λ ν ∧ λ ≠ ν)` (short exact sequences split);
   - any surjection `V ↠ M μ` from a standardly filtered module `V` with weights `L`
     has `∃ ν ∈ L, le μ ν`.
   Then:
   (a) Every nonempty standard filtration admits a maximal weight `lam ∈ L` placed at the bottom:
       `∃ lam ∈ L, (∀ nu ∈ L, ¬ (le lam nu ∧ lam ≠ nu)) ∧ ∃ rest, rest.length + 1 = L.length ∧ HasStdFilt R M (lam :: rest) V`.
   (b) For every surjective `φ : V →ₗ[R] M mu` with `HasStdFilt R M L V`, `LinearMap.ker φ` admits a
       standard filtration of length `L.length - 1`.
   (c) For any maximal-weight Verma submodule `N ≤ V` (`N ≃ₗ[R] M lam`), if `lam ≠ mu` then
       `N ≤ LinearMap.ker φ`; if `¬ (N ≤ LinearMap.ker φ)` then `lam = mu` and
       `Nonempty (LinearMap.ker φ ≃ₗ[R] V ⧸ N)`.

2. **Explicit `O₀(sl₂)` Counterexample (`μ = λ = 0`, `φ|_N = 0`)**:
   On `V = P(-2) ⊕ M(0) ≅ ℤ⁵` with quiver-algebra operators `sl2OpA, sl2OpB` (`b ∘ a = 0`),
   maximal-weight submodule `sl2SubN ≅ M(0)`, and surjection `sl2Proj : V ↠ M(0)`:
   `sl2OpB ∘ sl2OpA = 0`, `sl2Proj` is surjective and intertwines `a` and `b`, `sl2SubN ≤ ker sl2Proj`,
   and there is NO `ℤ`-linear equivalence `e : ker sl2Proj ≃ₗ[ℤ] V ⧸ sl2SubN` intertwining `a` and `b`.
-/
theorem main :
    (∀ {R : Type} [Ring R] {ι : Type} (le : ι → ι → Prop)
       (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
       (∀ x y z, le x y → le y z → le x z) →
       (∀ x y, le x y → le y x → x = y) →
       (∀ i, Nontrivial (M i)) →
       (∀ lam mu (f : M lam →ₗ[R] M mu), f ≠ 0 → le lam mu) →
       (∀ mu (f : M mu →ₗ[R] M mu), f ≠ 0 → Function.Bijective f) →
       (∀ (lam nu : ι), ¬ (le lam nu ∧ lam ≠ nu) →
          ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
            Nonempty (A ≃ₗ[R] M nu) → Nonempty ((E ⧸ A) ≃ₗ[R] M lam) →
            ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M lam) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M nu)) →
       (∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (mu : ι) (φ : V →ₗ[R] M mu),
          HasStdFilt R M L V → Function.Surjective φ → ∃ nu ∈ L, le mu nu) →
       (∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V],
          L ≠ [] → HasStdFilt R M L V →
          ∃ lam ∈ L, (∀ nu ∈ L, ¬ (le lam nu ∧ lam ≠ nu)) ∧
            ∃ rest : List ι, rest.length + 1 = L.length ∧ HasStdFilt R M (lam :: rest) V) ∧
       (∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (mu : ι) (φ : V →ₗ[R] M mu),
          HasStdFilt R M L V → Function.Surjective φ →
          ∃ L' : List ι, L'.length + 1 = L.length ∧ HasStdFilt R M L' (LinearMap.ker φ)) ∧
       (∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (lam mu : ι)
          (N : Submodule R V) (φ : V →ₗ[R] M mu),
          HasStdFilt R M L V → Function.Surjective φ →
          lam ∈ L → (∀ nu ∈ L, ¬ (le lam nu ∧ lam ≠ nu)) →
          Nonempty (N ≃ₗ[R] M lam) →
          (lam ≠ mu → N ≤ LinearMap.ker φ) ∧
          (¬ (N ≤ LinearMap.ker φ) → lam = mu ∧ Nonempty (LinearMap.ker φ ≃ₗ[R] V ⧸ N)))) ∧
    ((∀ v : Fin 5 → ℤ, sl2OpB (sl2OpA v) = 0) ∧
     Function.Surjective sl2Proj ∧
     (∀ v : Fin 5 → ℤ, sl2Proj (sl2OpA v) = sl2M0OpA (sl2Proj v) ∧ sl2Proj (sl2OpB v) = 0) ∧
     sl2SubN ≤ LinearMap.ker sl2Proj ∧
     (∀ v ∈ sl2SubN, sl2OpA v ∈ sl2SubN ∧ sl2OpB v ∈ sl2SubN) ∧
     (∀ v ∈ LinearMap.ker sl2Proj, sl2OpA v ∈ LinearMap.ker sl2Proj ∧ sl2OpB v ∈ LinearMap.ker sl2Proj) ∧
     ¬ ∃ e : LinearMap.ker sl2Proj ≃ₗ[ℤ] (Fin 5 → ℤ) ⧸ sl2SubN,
         (∀ x : LinearMap.ker sl2Proj,
            e ⟨sl2OpA x.1, by
              have hx := x.2
              simp only [LinearMap.mem_ker, sl2Proj, sl2OpA, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
              funext i
              match i with
              | 0 => rfl
              | 1 => exact congrFun hx 0⟩ =
            Submodule.liftQ sl2SubN (sl2SubN.mkQ.comp sl2OpA) (by
              intro v hv
              simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero]
              rcases hv with ⟨_, hv3, _⟩
              exact ⟨rfl, rfl, hv3⟩) (e x)) ∧
         (∀ x : LinearMap.ker sl2Proj,
            e ⟨sl2OpB x.1, by
              simp only [LinearMap.mem_ker, sl2Proj, sl2OpB, LinearMap.coe_mk, AddHom.coe_mk]
              funext i
              match i with
              | 0 | 1 => rfl⟩ =
            Submodule.liftQ sl2SubN (sl2SubN.mkQ.comp sl2OpB) (by
              intro v hv
              simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero]
              exact ⟨rfl, rfl, rfl⟩) (e x))) := by
  sorry

end OMA.S_mo_268459
