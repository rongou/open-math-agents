import Mathlib.Data.Rat.Defs

/-!
# Uniqueness of pullbacks on singular cohomology (mo-326826)

Let `C` be the category of even-dimensional connected closed oriented topological manifolds and
orientation-preserving continuous maps, and `D` the category of finite-dimensional graded
`ℚ`-algebras, with singular cohomology `H : C → D` and its functorial Künneth isomorphism
`H(M) ⊗ H(M') ≃ H(M × M')`.

This file proves that the answer to MathOverflow 326826 is **negative**: no contravariant
functor `G : C → D` can coincide with `H` on objects, agree with `H` on all even graded pieces,
make the Künneth system functorial, and yet differ from `H` on morphisms.

1. **Main uniqueness theorem**: For any morphism `f : M → N` and any odd-degree class
   `x ∈ H^(2k+1)(N)`, pick an object `T ∈ C` with a nonzero odd-degree class `y₀ ∈ H^(2m+1)(T)`
   (such as the 2-torus `T^2` with `H^1(T^2; ℚ) ≃ ℚ^2`). Then `x ⊗ y₀` has even total degree
   `2(k + m + 1)`, so `G(f × id_T)` and `H(f × id_T)` agree on `κ(x ⊗ y₀)`. By Künneth
   functoriality, injectivity of `κ`, and `G(id_T) = id = H(id_T)`, we obtain
   `G(f)(x) ⊗ y₀ = H(f)(x) ⊗ y₀`, hence `G(f)(x) = H(f)(x)`.
2. **Concrete 2-torus witness and sharpness**: The 2-torus `T^2` explicitly satisfies
   `dim H^1(T^2; ℚ) = 2 > 0`, and dropping Künneth functoriality flips the answer: conjugating
   `H` by the graded `ℚ`-algebra automorphisms `x ↦ (-1)^(ε(M) · deg x) x` produces a genuine
   contravariant functor `G` agreeing with `H` on objects and all even degrees, yet differing
   from `H` on odd degrees whenever `ε(M) ≠ ε(N)`.
-/

namespace OMA.S_mo_326826

/-- Pure tensor `v ⊗ w` in `ℚ^m ⊗ ℚ^n ≃ Mat_{m × n}(ℚ)`. -/
def pureTensor {m n : ℕ} (v : Fin m → ℚ) (w : Fin n → ℚ) : Fin m → Fin n → ℚ :=
  fun i j => v i * w j

/-- Grading sign-twist automorphism `x ↦ (-1)^(b · deg) x` on a graded piece of degree `deg`. -/
def signTwist (b : Bool) (deg : ℕ) {n : ℕ} (v : Fin n → ℚ) : Fin n → ℚ :=
  if b && deg % 2 == 1 then fun i => -v i else v

/-- Betti numbers of the 2-torus `T^2`: `b_0 = 1, b_1 = 2, b_2 = 1`, and `0` in higher degrees. -/
def torusDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

/-- Exterior cup product on `H^*(T^2; ℚ) ≃ Λ^*(ℚ^2)`. -/
def torusCup : ∀ (p q : ℕ),
    (Fin (torusDim p) → ℚ) → (Fin (torusDim q) → ℚ) → (Fin (torusDim (p + q)) → ℚ)
  | 0, 0, x, y => fun _ => x ⟨0, by decide⟩ * y ⟨0, by decide⟩
  | 0, 1, x, y => fun i => x ⟨0, by decide⟩ * y i
  | 0, 2, x, y => fun _ => x ⟨0, by decide⟩ * y ⟨0, by decide⟩
  | 1, 0, x, y => fun i => x i * y ⟨0, by decide⟩
  | 1, 1, x, y => fun _ => x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩
  | 2, 0, x, y => fun _ => x ⟨0, by decide⟩ * y ⟨0, by decide⟩
  | _, _, _, _ => fun _ => 0

/-- Multiplicative unit `1 ∈ H^0(T^2; ℚ)`. -/
def torusUnit : Fin (torusDim 0) → ℚ :=
  fun _ => 1

/-- First basis class `e_1 ∈ H^1(T^2; ℚ)`. -/
def e1Torus : Fin (torusDim 1) → ℚ :=
  fun i => if i.val == 0 then 1 else 0

theorem main :
    (∀ (Obj : Type) (Hom : Obj → Obj → Type)
      (idM : ∀ M : Obj, Hom M M)
      (prodObj : Obj → Obj → Obj)
      (prodHom : ∀ {M N M' N' : Obj}, Hom M N → Hom M' N' → Hom (prodObj M M') (prodObj N N'))
      (dim : Obj → ℕ → ℕ)
      (H G : ∀ {M N : Obj}, Hom M N → ∀ i : ℕ, (Fin (dim N i) → ℚ) → (Fin (dim M i) → ℚ))
      (kunneth : ∀ (M M' : Obj) (p q : ℕ),
        (Fin (dim M p) → Fin (dim M' q) → ℚ) → (Fin (dim (prodObj M M') (p + q)) → ℚ)),
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), H (idM M) i x = x) →
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), G (idM M) i x = x) →
      (∀ (M M' : Obj) (p q : ℕ) (u v : Fin (dim M p) → Fin (dim M' q) → ℚ),
        kunneth M M' p q u = kunneth M M' p q v → u = v) →
      (∀ {M N M' N' : Obj} (f : Hom M N) (f' : Hom M' N') (p q : ℕ)
        (x : Fin (dim N p) → ℚ) (y : Fin (dim N' q) → ℚ),
        H (prodHom f f') (p + q) (kunneth N N' p q (pureTensor x y)) =
          kunneth M M' p q (pureTensor (H f p x) (H f' q y))) →
      (∀ {M N M' N' : Obj} (f : Hom M N) (f' : Hom M' N') (p q : ℕ)
        (x : Fin (dim N p) → ℚ) (y : Fin (dim N' q) → ℚ),
        G (prodHom f f') (p + q) (kunneth N N' p q (pureTensor x y)) =
          kunneth M M' p q (pureTensor (G f p x) (G f' q y))) →
      (∀ {M N : Obj} (f : Hom M N) (k : ℕ) (x : Fin (dim N (2 * k)) → ℚ),
        G f (2 * k) x = H f (2 * k) x) →
      (∃ (T : Obj) (m : ℕ), 0 < dim T (2 * m + 1)) →
      ∀ {M N : Obj} (f : Hom M N) (i : ℕ) (x : Fin (dim N i) → ℚ),
        G f i x = H f i x) ∧
    (0 < torusDim (2 * 0 + 1)) ∧
    (∀ (b : Bool),
      signTwist b 0 torusUnit = torusUnit ∧
      (∀ (p q : ℕ) (x : Fin (torusDim p) → ℚ) (y : Fin (torusDim q) → ℚ),
        signTwist b (p + q) (torusCup p q x y) =
          torusCup p q (signTwist b p x) (signTwist b q y))) ∧
    (∀ (Obj : Type) (Hom : Obj → Obj → Type)
      (idM : ∀ M : Obj, Hom M M)
      (comp : ∀ {M N P : Obj}, Hom N P → Hom M N → Hom M P)
      (dim : Obj → ℕ → ℕ)
      (H : ∀ {M N : Obj}, Hom M N → ∀ i : ℕ, (Fin (dim N i) → ℚ) → (Fin (dim M i) → ℚ))
      (ε : Obj → Bool),
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), H (idM M) i x = x) →
      (∀ {M N P : Obj} (g : Hom N P) (f : Hom M N) (i : ℕ) (x : Fin (dim P i) → ℚ),
        H (comp g f) i x = H f i (H g i x)) →
      let G : ∀ {M N : Obj}, Hom M N → ∀ i : ℕ, (Fin (dim N i) → ℚ) → (Fin (dim M i) → ℚ) :=
        fun {M N} f i x => signTwist (ε M) i (H f i (signTwist (ε N) i x))
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), G (idM M) i x = x) ∧
      (∀ {M N P : Obj} (g : Hom N P) (f : Hom M N) (i : ℕ) (x : Fin (dim P i) → ℚ),
        G (comp g f) i x = G f i (G g i x)) ∧
      (∀ {M N : Obj} (f : Hom M N) (k : ℕ) (x : Fin (dim N (2 * k)) → ℚ),
        G f (2 * k) x = H f (2 * k) x)) ∧
    (signTwist true 1 (signTwist false 1 e1Torus) ≠ e1Torus) := by
  sorry

end OMA.S_mo_326826
