import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace OMA.S_mo_383152

open scoped TensorProduct

def FPS (A : Type*) := ℕ → A

instance {A : Type*} [Zero A] : Zero (FPS A) := ⟨fun _ => 0⟩

instance {A : Type*} [Add A] : Add (FPS A) := ⟨fun f g k => f k + g k⟩

instance {A : Type*} [Neg A] : Neg (FPS A) := ⟨fun f k => -f k⟩

instance {A : Type*} [Sub A] : Sub (FPS A) := ⟨fun f g k => f k - g k⟩

instance {A : Type*} [Zero A] [One A] : One (FPS A) := ⟨fun k => if k = 0 then 1 else 0⟩

instance {A : Type*} [Semiring A] : Mul (FPS A) :=
  ⟨fun f g k => ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2⟩

instance {K A : Type*} [SMul K A] : SMul K (FPS A) := ⟨fun c f k => c • f k⟩

instance {A : Type*} [Ring A] : Ring (FPS A) where
  add := (· + ·)
  add_assoc f g h := funext fun k => add_assoc (f k) (g k) (h k)
  zero := 0
  zero_add f := funext fun k => zero_add (f k)
  add_zero f := funext fun k => add_zero (f k)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg f g := funext fun k => sub_eq_add_neg (f k) (g k)
  zsmul := zsmulRec
  neg_add_cancel f := funext fun k => neg_add_cancel (f k)
  add_comm f g := funext fun k => add_comm (f k) (g k)
  mul := (· * ·)
  left_distrib f g h := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, f p.1 * (g p.2 + h p.2) =
      (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) + ∑ p ∈ Finset.antidiagonal k, f p.1 * h p.2
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, (f p.1 + g p.1) * h p.2 =
      (∑ p ∈ Finset.antidiagonal k, f p.1 * h p.2) + ∑ p ∈ Finset.antidiagonal k, g p.1 * h p.2
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul f := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, (0 : A) * f p.2 = 0
    simp
  mul_zero f := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, f p.1 * (0 : A) = 0
    simp
  one := 1
  one_mul f := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, (if p.1 = 0 then (1 : A) else 0) * f p.2 = f k
    rw [Finset.sum_eq_single (0, k)]
    · simp
    · intro p hp hne
      have h1 : p.1 ≠ 0 := by
        intro h0
        apply hne
        have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        ext <;> (simp [h0] at hsum ⊢; try omega)
      simp [h1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hmem
  mul_one f := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, f p.1 * (if p.2 = 0 then (1 : A) else 0) = f k
    rw [Finset.sum_eq_single (k, 0)]
    · simp
    · intro p hp hne
      have h2 : p.2 ≠ 0 := by
        intro h0
        apply hne
        have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        ext <;> (simp [h0] at hsum ⊢; try omega)
      simp [h2]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hmem
  mul_assoc f g h := funext fun k => by
    change ∑ p ∈ Finset.antidiagonal k, (∑ q ∈ Finset.antidiagonal p.1, f q.1 * g q.2) * h p.2 =
      ∑ p ∈ Finset.antidiagonal k, f p.1 * ∑ q ∈ Finset.antidiagonal p.2, g q.1 * h q.2
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun y => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, trivial⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp at hx ⊢
      congr 1
      exact Prod.ext (by omega) rfl
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp at hy ⊢
      congr 1
      exact Prod.ext rfl (by omega)
    · intro _ _; rfl

def mapFPS {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f : FPS A) : FPS B :=
  fun k => φ (f k)

def expFPS {K A : Type*} [Field K] [Ring A] [Algebra K A] (f : FPS A) : FPS A :=
  fun k => ∑ n ∈ Finset.range (k + 1), ((Nat.factorial n : K)⁻¹ • (f ^ n) k)

def logFPS {K A : Type*} [Field K] [Ring A] [Algebra K A] (g : FPS A) : FPS A :=
  fun k => ∑ n ∈ Finset.Icc 1 k, (((-1 : K) ^ (n - 1) * (n : K)⁻¹) • ((g - 1) ^ n) k)

def ueaComul (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    UniversalEnvelopingAlgebra K L →ₐ[K]
      (UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) :=
  let _ : LieRing (UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) :=
    LieRing.ofAssociativeRing
  let _ : LieAlgebra K (UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) :=
    LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift K
    { toFun := fun x =>
        UniversalEnvelopingAlgebra.ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] UniversalEnvelopingAlgebra.ι K x
      map_add' := fun x y => by
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
          RingHom.id_apply]
      map_lie' := fun {x y} => by
        simp only [Ring.lie_def, LieHom.map_lie, TensorProduct.sub_tmul, TensorProduct.tmul_sub, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        abel }

def tensorMulFPS {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (f g : FPS A) : FPS (A ⊗[K] A) :=
  fun k => ∑ p ∈ Finset.antidiagonal k, f p.1 ⊗ₜ[K] g p.2

def IsPrimitive {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (f : FPS (UniversalEnvelopingAlgebra K L)) : Prop :=
  f 0 = 0 ∧
  mapFPS (ueaComul K L).toRingHom f =
    tensorMulFPS (K := K) f 1 + tensorMulFPS (K := K) 1 f

def IsGroupLike {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (g : FPS (UniversalEnvelopingAlgebra K L)) : Prop :=
  g 0 = 1 ∧
  mapFPS (ueaComul K L).toRingHom g = tensorMulFPS (K := K) g g

def bchMul {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (X Y : FPS (UniversalEnvelopingAlgebra K L)) : FPS (UniversalEnvelopingAlgebra K L) :=
  logFPS (K := K) (expFPS (K := K) X * expFPS (K := K) Y)

def linearCurve {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (x : L) :
    FPS (UniversalEnvelopingAlgebra K L) :=
  fun k => if k = 1 then UniversalEnvelopingAlgebra.ι K x else 0

theorem main :
    ∀ (K : Type*) [Field K] [CharZero K]
      (L : Type*) [LieRing L] [LieAlgebra K L],
    (∀ f : FPS (UniversalEnvelopingAlgebra K L), f 0 = 0 →
      expFPS (K := K) f 0 = 1 ∧ logFPS (K := K) (expFPS (K := K) f) = f) ∧
    (∀ g : FPS (UniversalEnvelopingAlgebra K L), g 0 = 1 →
      logFPS (K := K) g 0 = 0 ∧ expFPS (K := K) (logFPS (K := K) g) = g) ∧
    (IsGroupLike (K := K) (L := L) 1 ∧
      (∀ g₁ g₂, IsGroupLike (K := K) (L := L) g₁ → IsGroupLike (K := K) (L := L) g₂ →
        IsGroupLike (K := K) (L := L) (g₁ * g₂)) ∧
      (∀ g, IsGroupLike (K := K) (L := L) g →
        ∃ g_inv, IsGroupLike (K := K) (L := L) g_inv ∧ g * g_inv = 1 ∧ g_inv * g = 1)) ∧
    ((∀ f, IsPrimitive (K := K) (L := L) f → IsGroupLike (K := K) (L := L) (expFPS (K := K) f)) ∧
      (∀ g, IsGroupLike (K := K) (L := L) g → IsPrimitive (K := K) (L := L) (logFPS (K := K) g))) ∧
    ((∀ X Y, IsPrimitive (K := K) (L := L) X → IsPrimitive (K := K) (L := L) Y →
        IsPrimitive (K := K) (L := L) (bchMul (K := K) X Y)) ∧
      (∀ x y : L,
        IsPrimitive (K := K) (L := L) (linearCurve (K := K) x) ∧
        bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 1 =
          UniversalEnvelopingAlgebra.ι K (x + y) ∧
        bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 2 =
          (2 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ ∧
        bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 3 =
          (12 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K (⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅y, x⁆⁆) ∧
        logFPS (K := K)
          (expFPS (K := K) (linearCurve (K := K) x) * expFPS (K := K) (linearCurve (K := K) y) *
           expFPS (K := K) (-linearCurve (K := K) x) * expFPS (K := K) (-linearCurve (K := K) y)) 2 =
          UniversalEnvelopingAlgebra.ι K ⁅x, y⁆)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V],
      let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
      let _ : LieAlgebra K (Module.End K V) := LieAlgebra.ofAssociativeAlgebra
      ∀ (ρ : L →ₗ⁅K⁆ Module.End K V),
      let Φ := (UniversalEnvelopingAlgebra.lift K ρ).toRingHom
      (∀ g₁ g₂, mapFPS Φ (g₁ * g₂) = mapFPS Φ g₁ * mapFPS Φ g₂) ∧
      (∀ f, mapFPS Φ (expFPS (K := K) f) = expFPS (K := K) (mapFPS Φ f)) ∧
      (∀ g, IsGroupLike (K := K) (L := L) g →
        ∃ h, mapFPS Φ g * h = 1 ∧ h * mapFPS Φ g = 1)) := by
  sorry

end OMA.S_mo_383152
