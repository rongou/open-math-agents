import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_476399

/-- Standard bilinear pairing on quadratic tensors `Fin 2 → Fin 2 → ℚ`
    (with `(0,0)=x², (0,1)=xy, (1,0)=yx, (1,1)=y²`). -/
def quadPair (u v : Fin 2 → Fin 2 → ℚ) : ℚ :=
  u 0 0 * v 0 0 + u 0 1 * v 0 1 + u 1 0 * v 1 0 + u 1 1 * v 1 1

/-- Orthogonal complement `R^⊥` of a subspace `R ≤ (Fin 2 → Fin 2 → ℚ)`. -/
def quadDual (R : Submodule ℚ (Fin 2 → Fin 2 → ℚ)) : Submodule ℚ (Fin 2 → Fin 2 → ℚ) where
  carrier := {w | ∀ r ∈ R, quadPair r w = 0}
  add_mem' := by
    intro a b ha hb r hr
    simp only [quadPair, Pi.add_apply] at ha hb ⊢
    have ha' := ha r hr
    have hb' := hb r hr
    calc
      r 0 0 * (a 0 0 + b 0 0) + r 0 1 * (a 0 1 + b 0 1) + r 1 0 * (a 1 0 + b 1 0) + r 1 1 * (a 1 1 + b 1 1)
          = (r 0 0 * a 0 0 + r 0 1 * a 0 1 + r 1 0 * a 1 0 + r 1 1 * a 1 1) +
            (r 0 0 * b 0 0 + r 0 1 * b 0 1 + r 1 0 * b 1 0 + r 1 1 * b 1 1) := by ring
      _ = 0 + 0 := by rw [ha', hb']
      _ = 0 := zero_add 0
  zero_mem' := by
    intro r _
    simp [quadPair]
  smul_mem' := by
    intro c a ha r hr
    simp only [quadPair, Pi.smul_apply, smul_eq_mul] at ha ⊢
    have ha' := ha r hr
    calc
      r 0 0 * (c * a 0 0) + r 0 1 * (c * a 0 1) + r 1 0 * (c * a 1 0) + r 1 1 * (c * a 1 1)
          = c * (r 0 0 * a 0 0 + r 0 1 * a 0 1 + r 1 0 * a 1 0 + r 1 1 * a 1 1) := by ring
      _ = c * 0 := by rw [ha']
      _ = 0 := mul_zero c

/-- Linear equivalence induced by an index equality `a = b` in a graded module `F`. -/
def idxCastEquiv (K : Type) [Ring K] (F : ℕ → Type)
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)] {a b : ℕ} (h : a = b) :
    F a ≃ₗ[K] F b := by
  subst h
  exact LinearEquiv.refl K (F a)

/-- Exactness of a 3-term cochain complex `C₀ → C₁ → C₂` at the middle term `C₁`. -/
def ExactAt {K A B C : Type} [Ring K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) : Prop :=
  LinearMap.range f = LinearMap.ker g

/-- Multiplication on the 4-dimensional quantum exterior algebra
    `A = ℚ⟨x, y⟩ / (x², y², 2xy + yx)` in basis `(1, x, y, xy)`. -/
def mulQExt (a b : Fin 4 → ℚ) : Fin 4 → ℚ
  | 0 => a 0 * b 0
  | 1 => a 0 * b 1 + a 1 * b 0
  | 2 => a 0 * b 2 + a 2 * b 0
  | 3 => a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - 2 * a 2 * b 1

/-- Multiplication on the 4-dimensional non-Gorenstein algebra
    `B = ℚ⟨x, y⟩ / (x², y², xy)` in basis `(1, x, y, yx)`. -/
def mulNonGor (a b : Fin 4 → ℚ) : Fin 4 → ℚ
  | 0 => a 0 * b 0
  | 1 => a 0 * b 1 + a 1 * b 0
  | 2 => a 0 * b 2 + a 2 * b 0
  | 3 => a 0 * b 3 + a 3 * b 0 + a 2 * b 1

/-- Quadratic relation subspace `R_A = span{x², y², 2xy + yx}` for `A`. -/
def relQExt : Submodule ℚ (Fin 2 → Fin 2 → ℚ) :=
  Submodule.span ℚ
    { fun i j => if i = 0 ∧ j = 0 then 1 else 0,
      fun i j => if i = 1 ∧ j = 1 then 1 else 0,
      fun i j => if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 1 else 0 }

/-- Quadratic relation subspace `R_B = span{x², y², xy}` for `B`. -/
def relNonGor : Submodule ℚ (Fin 2 → Fin 2 → ℚ) :=
  Submodule.span ℚ
    { fun i j => if i = 0 ∧ j = 0 then 1 else 0,
      fun i j => if i = 1 ∧ j = 1 then 1 else 0,
      fun i j => if i = 0 ∧ j = 1 then 1 else 0 }

/-- Degree-2 part of `A^! = ℚ⟨x, y⟩ / (yx - 2xy)` in basis `(x², xy, y²)`
    (with `yx = 2xy`). -/
def mulQExtDual11 (u v : Fin 2 → ℚ) : Fin 3 → ℚ
  | 0 => u 0 * v 0
  | 1 => u 0 * v 1 + 2 * u 1 * v 0
  | 2 => u 1 * v 1

/-- Degree-2 part of `B^! = ℚ⟨x, y⟩ / (yx)` in basis `(x², xy, y²)`
    (with `yx = 0`). -/
def mulNonGorDual11 (u v : Fin 2 → ℚ) : Fin 3 → ℚ
  | 0 => u 0 * v 0
  | 1 => u 0 * v 1
  | 2 => u 1 * v 1

/--
Characterization of Finite-Dimensional Gorenstein Koszul Algebras via their Koszul Dual,
together with explicit non-commutative examples over `ℚ`:

1. **General Self-Duality & Gorenstein–AS-Regular Equivalence for Graded Koszul Algebras**:
   Over any commutative ring `K`, let `d = m + 1` be the socle degree, `C : ℕ → Type` be a cochain
   complex with differentials `δ p : C(p) →ₗ[K] C(p+1)` representing `Hom_{A^!}(P_•, A^!)`,
   and `Kcx : ℕ → Type` be the Koszul complex with differentials `del q : Kcx(q+1) →ₗ[K] Kcx(q)`.
   If `A` is graded Frobenius of socle degree `d` — i.e. `pair p : A_p →ₗ[K] (A_{d-p} →ₗ[K] K)`
   is bijective for all `p ≤ d` and induces a chain isomorphism `e p : C(p) ≃ₗ[K] Kcx(d - p)`
   intertwining `δ p` with `del (d - (p + 1))` for `p < d`:
   - `(a)` **(Poincaré Duality)** `A_p ≃ₗ[K] (A_{d-p} →ₗ[K] K)` for all `p ≤ d`.
   - `(b)` **(Koszul ↔ AS-Gorenstein Equivalence)** `C` satisfies the Artin–Schelter Gorenstein
     condition (`δ 0` injective, `ExactAt (δ p) (δ (p+1))` for `p + 1 < d`, and
     `C(d) ⧸ range(δ m) ≃ₗ[K] K`) if and only if `Kcx` is a resolution of `K`
     (`del m` injective, `ExactAt (del (q+1)) (del q)` for `q + 1 < d`, and `Kcx 0 ⧸ range(del 0) ≃ₗ[K] K`).

2. **Non-Commutative Gorenstein Koszul Algebra `A = ℚ⟨x, y⟩ / (x², y², 2xy + yx)`**:
   `mulQExt` is associative and unital on `ℚ⁴`, has nondegenerate Frobenius pairing `A_1 × A_1 → ℚ`,
   has 1-dimensional left socle (`v 0 = v 1 = v 2 = 0`), satisfies `(relQExt^⊥)^⊥ = relQExt`,
   and its Koszul dual `A^! = ℚ⟨x,y⟩/(yx - 2xy)` has vanishing `Ext^0` and `Ext^1` in degree `0`.

3. **Non-Gorenstein Counterexample `B = ℚ⟨x, y⟩ / (x², y², xy)` (same Hilbert series `(1, 2, 1)`)**:
   `mulNonGor` is associative and unital on `ℚ⁴` and satisfies `(relNonGor^⊥)^⊥ = relNonGor`,
   yet its left socle is 2-dimensional (`y` and `yx` are both annihilated on the left by `x, y`),
   the pairing `B_1 × B_1 → B_2` is degenerate (`x · y = 0` and `y · y = 0`), and `B^! = ℚ⟨x,y⟩/(yx)`
   fails the Gorenstein condition (`Ext^1(ℚ, B^!) ≠ 0` via the non-coboundary `(0, y)`).
-/
theorem main :
    (∀ {K : Type} [CommRing K] (m : ℕ)
       (A : ℕ → Type) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
       (pair : ∀ p, p ≤ m + 1 → A p →ₗ[K] (A (m + 1 - p) →ₗ[K] K))
       (C : ℕ → Type) [∀ p, AddCommGroup (C p)] [∀ p, Module K (C p)]
       (δ : ∀ p, C p →ₗ[K] C (p + 1))
       (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
       (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q)
       (e : ∀ p, p ≤ m + 1 → C p ≃ₗ[K] Kcx (m + 1 - p)),
       (∀ p (hp : p ≤ m + 1), Function.Bijective (pair p hp)) →
       (∀ p (hp : p < m + 1),
          (e (p + 1) hp).toLinearMap.comp (δ p) =
            ((del (m + 1 - (p + 1))).comp
              (idxCastEquiv K Kcx (by omega : m + 1 - p = m + 1 - (p + 1) + 1)).toLinearMap).comp
              (e p (by omega)).toLinearMap) →
       (∀ p (hp : p ≤ m + 1), Nonempty (A p ≃ₗ[K] (A (m + 1 - p) →ₗ[K] K))) ∧
       ((Function.Injective (del m) ∧
         (∀ q, q + 1 < m + 1 → ExactAt (del (q + 1)) (del q)) ∧
         Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K)) ↔
        (Function.Injective (δ 0) ∧
         (∀ p, p + 1 < m + 1 → ExactAt (δ p) (δ (p + 1))) ∧
         Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K)))) ∧
    ((∀ a b c : Fin 4 → ℚ, mulQExt (mulQExt a b) c = mulQExt a (mulQExt b c)) ∧
     (∀ a : Fin 4 → ℚ,
        mulQExt (fun | 0 => 1 | _ => 0) a = a ∧ mulQExt a (fun | 0 => 1 | _ => 0) = a) ∧
     (∀ v : Fin 4 → ℚ,
        (mulQExt (fun | 1 => 1 | _ => 0) v = 0 ∧ mulQExt (fun | 2 => 1 | _ => 0) v = 0) ↔
          (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)) ∧
     (∀ u : Fin 2 → ℚ, (∀ v : Fin 2 → ℚ,
        mulQExt (fun | 1 => u 0 | 2 => u 1 | _ => 0)
                (fun | 1 => v 0 | 2 => v 1 | _ => 0) 3 = 0) → u = 0) ∧
     quadDual (quadDual relQExt) = relQExt ∧
     (∀ f : Fin 2 → ℚ,
        (fun g : Fin 2 → ℚ => mulQExtDual11 f g) = 0 → f = 0) ∧
     (∀ g₁ g₂ : Fin 2 → ℚ,
        (fun i : Fin 3 => mulQExtDual11 g₁ (fun | 0 => 0 | 1 => -2) i +
          mulQExtDual11 g₂ (fun | 0 => 1 | 1 => 0) i) = 0 →
        ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                   g₂ = (fun i => f * (if i = 1 then 1 else 0)))) ∧
    ((∀ a b c : Fin 4 → ℚ, mulNonGor (mulNonGor a b) c = mulNonGor a (mulNonGor b c)) ∧
     (∀ a : Fin 4 → ℚ,
        mulNonGor (fun | 0 => 1 | _ => 0) a = a ∧ mulNonGor a (fun | 0 => 1 | _ => 0) = a) ∧
     quadDual (quadDual relNonGor) = relNonGor ∧
     (∀ v : Fin 4 → ℚ,
        (mulNonGor (fun | 1 => 1 | _ => 0) v = 0 ∧ mulNonGor (fun | 2 => 1 | _ => 0) v = 0) ↔
          (v 0 = 0 ∧ v 1 = 0)) ∧
     (∃ y : Fin 2 → ℚ, y ≠ 0 ∧ ∀ x : Fin 2 → ℚ,
        mulNonGor (fun | 1 => x 0 | 2 => x 1 | _ => 0)
                  (fun | 1 => y 0 | 2 => y 1 | _ => 0) 3 = 0) ∧
     (∃ g₁ g₂ : Fin 2 → ℚ,
        (∀ i : Fin 3, mulNonGorDual11 g₂ (fun | 0 => 1 | 1 => 0) i = 0) ∧
        ¬ ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                   g₂ = (fun i => f * (if i = 1 then 1 else 0)))) := by
  sorry

end OMA.S_mo_476399
