import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! # Equivariant Ext and invariants for linearly reductive groups
Source: https://mathoverflow.net/questions/155491
Credit: @yhay81

For a linearly reductive group `G` (for instance a finite group `G` over a
field `k` with `(|G| : k) ≠ 0`, so taking `G`-invariants is exact via Reynolds
averaging), the equivariant `Ext` groups of `G`-equivariant sheaves/modules
satisfy `Ext^i_G(F, G') ≃ Ext^i(F, G')^G` for all `i ≥ 0`.
Applying this to a `G`-equivariant cochain complex `(C, d)` of `k`-vector
spaces (such as `C^n = Hom(F, I^n)` for an equivariant injective resolution
`I^•` of `G'`, where `(C^n)^G = Hom_G(F, I^n)`), we prove that taking
`G`-invariants commutes with cohomology in every degree:
`H^0(C^G) ≃ₗ[k] H^0(C)^G` and `H^{n+1}(C^G) ≃ₗ[k] H^{n+1}(C)^G` for all `n : ℕ`.
-/
namespace OMA.S_mo_155491

def invSub (k G M : Type) [Field k] [Group G] [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] : Submodule k M where
  carrier := {x : M | ∀ g : G, g • x = x}
  add_mem' hx hy g := by rw [smul_add, hx g, hy g]
  zero_mem' g := smul_zero g
  smul_mem' c x hx g := by rw [smul_comm, hx g]

def dInv {k G : Type} [Field k] [Group G]
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    [∀ n, DistribMulAction G (C n)] [∀ n, SMulCommClass G k (C n)]
    (d : ∀ n, C n →ₗ[k] C (n + 1))
    (hd_eq : ∀ n (g : G) (x : C n), d n (g • x) = g • d n x)
    (n : ℕ) : invSub k G (C n) →ₗ[k] invSub k G (C (n + 1)) where
  toFun x := ⟨d n x.1, fun g => by rw [← hd_eq, x.2 g]⟩
  map_add' x y := Subtype.ext (map_add (d n) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (d n) c x.1)

abbrev Cohom {k : Type} [Field k]
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    (d : ∀ n, C n →ₗ[k] C (n + 1)) (n : ℕ) : Type :=
  LinearMap.ker (d (n + 1)) ⧸
    (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype

def cohomAction {k G : Type} [Field k] [Group G]
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    [∀ n, DistribMulAction G (C n)] [∀ n, SMulCommClass G k (C n)]
    (d : ∀ n, C n →ₗ[k] C (n + 1))
    (hd_eq : ∀ n (g : G) (x : C n), d n (g • x) = g • d n x)
    (n : ℕ) (g : G) : Cohom C d n →ₗ[k] Cohom C d n :=
  Submodule.mapQ _ _
    { toFun := fun x => ⟨g • x.1, by
        rw [LinearMap.mem_ker, hd_eq, LinearMap.mem_ker.mp x.2, smul_zero]⟩
      map_add' := fun x y => Subtype.ext (smul_add g x.1 y.1)
      map_smul' := fun c x => Subtype.ext (smul_comm g c x.1) }
    (by
      intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      rcases hx with ⟨y, hy⟩
      refine ⟨g • y, ?_⟩
      change d n (g • y) = g • x.1
      rw [hd_eq, hy]
      rfl)

def cohomInvSub {k G : Type} [Field k] [Group G]
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    [∀ n, DistribMulAction G (C n)] [∀ n, SMulCommClass G k (C n)]
    (d : ∀ n, C n →ₗ[k] C (n + 1))
    (hd_eq : ∀ n (g : G) (x : C n), d n (g • x) = g • d n x)
    (n : ℕ) : Submodule k (Cohom C d n) where
  carrier := {q | ∀ g : G, cohomAction C d hd_eq n g q = q}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

def kerInvSub {k G : Type} [Field k] [Group G]
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    [∀ n, DistribMulAction G (C n)] [∀ n, SMulCommClass G k (C n)]
    (d : ∀ n, C n →ₗ[k] C (n + 1)) : Submodule k (LinearMap.ker (d 0)) where
  carrier := {x | ∀ g : G, g • x.1 = x.1}
  add_mem' {x y} hx hy g := by change g • (x.1 + y.1) = x.1 + y.1; rw [smul_add, hx g, hy g]
  zero_mem' g := smul_zero g
  smul_mem' c x hx g := by change g • (c • x.1) = c • x.1; rw [smul_comm, hx g]

theorem main :
    ∀ (k G : Type) [Field k] [Group G] [Fintype G],
      (Fintype.card G : k) ≠ 0 →
    ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
      [∀ n, DistribMulAction G (C n)] [∀ n, SMulCommClass G k (C n)]
      (d : ∀ n, C n →ₗ[k] C (n + 1))
      (hd_sq : ∀ n x, d (n + 1) (d n x) = 0)
      (hd_eq : ∀ n (g : G) (x : C n), d n (g • x) = g • d n x),
      (Nonempty (LinearMap.ker (dInv C d hd_eq 0) ≃ₗ[k] kerInvSub (G := G) C d)) ∧
      (∀ n : ℕ,
        Nonempty (Cohom (fun m => invSub k G (C m)) (dInv C d hd_eq) n ≃ₗ[k]
          cohomInvSub C d hd_eq n)) := by
  sorry

end OMA.S_mo_155491
