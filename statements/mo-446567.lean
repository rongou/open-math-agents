import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Matrix.Mul

/-!
# dg-Künneth Formula for Perfect Complexes (mo-446567)

We formalize the affine/local dg-Künneth theorem for bounded complexes of finite
free modules over commutative $k$-algebras $R, S$ (representing perfect complexes
on affine schemes $X = \mathrm{Spec}\,R$, $Y = \mathrm{Spec}\,S$, and
$X \times_k Y = \mathrm{Spec}(R \otimes_k S)$), together with the necessity of
finite generation (perfectness):

1. **Cochain Complex Axioms ($d^2 = 0$)**: The external box tensor product
   $F \boxtimes_k G$ over $R \otimes_k S$ and the internal dg-Hom complex
   $\mathrm{Hom}^\bullet_R(F, F')$ both satisfy $d^2 = 0$.
2. **Exact dg-Künneth Isomorphism**: The Koszul-signed $k$-linear map
   $$\kappa : \mathrm{Hom}^\bullet_R(F, F') \otimes_k \mathrm{Hom}^\bullet_S(G, G')
     \longrightarrow \mathrm{Hom}^\bullet_{R \otimes_k S}(F \boxtimes_k G, F' \boxtimes_k G')$$
   is a strict $k$-linear isomorphism (`Function.Bijective`), preserves total
   grading, and commutes strictly with the Koszul-signed dg-differentials on all
   homogeneous cochains.
3. **dg-Functoriality (Graded Composition Law)**: $\kappa$ respects graded
   composition up to the exact Koszul sign $(-1)^{q_1 p_2}$.
4. **Necessity of Perfectness**: Over every nontrivial commutative ring $k$,
   dropping finite generation breaks surjectivity of the Künneth map:
   $\mathrm{Hom}_k(\bigoplus_{\mathbb{N}} k, k) \otimes_k (\bigoplus_{\mathbb{N}} k)
   \to \mathrm{End}_k(\bigoplus_{\mathbb{N}} k)$ misses the identity map.
-/

namespace OMA.S_mo_446567

open TensorProduct

/-- The Koszul sign $(-1)^n \in \mathbb{Z}$. -/
def ksign (n : ℤ) : ℤ :=
  if Even n then 1 else -1

/-- A graded cochain complex on a finite degree index type `I` with degree function
`deg : I → ℕ` and matrix differential `d`: supported on degree $+1$ and satisfying
$d^2 = 0$. -/
def IsCochainComplex {T : Type*} [CommRing T] {I : Type*} [Fintype I]
    (deg : I → ℕ) {α : I → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i j : I, Matrix (α j) (α i) T) : Prop :=
  (∀ i j : I, deg j ≠ deg i + 1 → d i j = 0) ∧
  (∀ i l : I, ∑ j : I, d j l * d i j = 0)

/-- A graded map family `φ` is homogeneous of degree `p : ℤ` if every block
`(i, i')` with `deg i' ≠ deg i + p` vanishes. -/
def IsHomog {T : Type*} [Zero T] {I : Type*} (deg : I → ℕ)
    {α β : I → Type*} (φ : ∀ i i' : I, Matrix (β i') (α i) T) (p : ℤ) : Prop :=
  ∀ i i' : I, (deg i' : ℤ) ≠ (deg i : ℤ) + p → φ i i' = 0

/-- Kronecker tensor product of matrices $A \in \mathrm{Mat}_{a' \times a}(R)$ and
$B \in \mathrm{Mat}_{b' \times b}(S)$ valued in $R \otimes_k S$. -/
noncomputable def kronMat (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {a a' b b' : ℕ}
    (A : Matrix (Fin a') (Fin a) R) (B : Matrix (Fin b') (Fin b) S) :
    Matrix (Fin a' × Fin b') (Fin a × Fin b) (R ⊗[k] S) :=
  Matrix.of fun p q => A p.1 q.1 ⊗ₜ[k] B p.2 q.2

/-- Differential on the external box tensor product complex $F \boxtimes_k G$ of
bounded complexes of finite free modules over $R$ and $S$, with Koszul sign
$(-1)^i$ on the second factor. -/
noncomputable def dBox (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {N M : ℕ} {r : Fin N → ℕ} {s : Fin M → ℕ}
    (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
    (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S)
    (p p' : Fin N × Fin M) :
    Matrix (Fin (r p'.1) × Fin (s p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S) :=
  Matrix.of fun u v =>
    (if p.2 = p'.2 ∧ u.2.1 = v.2.1 then dF p.1 p'.1 u.1 v.1 ⊗ₜ[k] (1 : S) else 0) +
    (if p.1 = p'.1 ∧ u.1.1 = v.1.1 then
      ksign (p.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG p.2 p'.2 u.2 v.2)
    else 0)

/-- The internal dg-Hom differential $d_{\mathrm{Hom}}(\phi) = d_2 \circ \phi -
(-1)^{|\phi|} \phi \circ d_1$. -/
def dgHomDiff {T : Type*} [CommRing T] {I : Type*} [Fintype I]
    (deg : I → ℕ) {α β : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (d₁ : ∀ i j : I, Matrix (α j) (α i) T)
    (d₂ : ∀ i j : I, Matrix (β j) (β i) T)
    (φ : ∀ i i' : I, Matrix (β i') (α i) T) :
    ∀ i i' : I, Matrix (β i') (α i) T :=
  fun i i' =>
    (∑ j : I, d₂ j i' * φ i j) -
    ksign ((deg i' : ℤ) - (deg i : ℤ) - 1) • (∑ j : I, φ j i' * d₁ i j)

/-- Graded composition of internal dg-Hom cochains. -/
def dgHomComp {T : Type*} [CommRing T] {I : Type*} [Fintype I]
    {α β γ : I → Type*} [∀ i, Fintype (β i)]
    (φ₁ : ∀ i i' : I, Matrix (γ i') (β i) T)
    (φ₂ : ∀ i i' : I, Matrix (β i') (α i) T) :
    ∀ i i' : I, Matrix (γ i') (α i) T :=
  fun i i' => ∑ j : I, φ₁ j i' * φ₂ i j

/-- The Koszul-signed dg-Künneth map
$\mathrm{Hom}^\bullet_R(F, F') \otimes_k \mathrm{Hom}^\bullet_S(G, G') \to
\mathrm{Hom}^\bullet_{R \otimes_k S}(F \boxtimes_k G, F' \boxtimes_k G')$. -/
noncomputable def dgKunneth (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ} :
    ((∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) ⊗[k]
     (∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)) →ₗ[k]
    (∀ p p' : Fin N × Fin M,
      Matrix (Fin (r' p'.1) × Fin (s' p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S)) :=
  TensorProduct.lift
    { toFun := fun φ =>
        { toFun := fun ψ p p' =>
            ksign (((p'.2.1 : ℤ) - (p.2.1 : ℤ)) * (p.1.1 : ℤ)) •
              kronMat k R S (φ p.1 p'.1) (ψ p.2 p'.2)
          map_add' := fun ψ₁ ψ₂ => by
            funext p p'
            ext x y
            simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, kronMat,
              Matrix.of_apply, tmul_add, smul_add]
          map_smul' := fun c ψ => by
            funext p p'
            ext x y
            simp only [Pi.smul_apply, Matrix.smul_apply, kronMat, Matrix.of_apply,
              RingHom.id_apply, tmul_smul]
            exact smul_comm (M := ℤ) (N := k) (α := R ⊗[k] S) _ _ _ }
      map_add' := fun φ₁ φ₂ => by
        ext ψ p p' x y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          Matrix.add_apply, Matrix.smul_apply, kronMat, Matrix.of_apply, add_tmul, smul_add]
      map_smul' := fun c φ => by
        ext ψ p p' x y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          Matrix.smul_apply, kronMat, Matrix.of_apply, RingHom.id_apply, smul_tmul']
        rw [smul_comm (M := ℤ) (N := k) (α := R)] }

/-- Canonical Künneth map for the non-finitely-generated free $k$-module
$\bigoplus_{\mathbb{N}} k$: sends $f \otimes v$ to the rank-one endomorphism
$w \mapsto f(w) \cdot v$. -/
noncomputable def nonPerfectKunneth (k : Type*) [CommRing k] :
    (((ℕ →₀ k) →ₗ[k] k) ⊗[k] (ℕ →₀ k)) →ₗ[k] ((ℕ →₀ k) →ₗ[k] (ℕ →₀ k)) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun v =>
            { toFun := fun w => f w • v
              map_add' := fun w₁ w₂ => by
                rw [map_add, add_smul]
              map_smul' := fun c w => by
                rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
          map_add' := fun v₁ v₂ => by
            apply LinearMap.ext; intro w
            exact smul_add (f w) v₁ v₂
          map_smul' := fun c v => by
            apply LinearMap.ext; intro w
            exact smul_comm (f w) c v }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro v
        apply LinearMap.ext; intro w
        exact add_smul (f₁ w) (f₂ w) v
      map_smul' := fun c f => by
        apply LinearMap.ext; intro v
        apply LinearMap.ext; intro w
        exact mul_smul c (f w) v }

theorem main :
    -- Part 1: Box tensor product and internal dg-Hom are cochain complexes (d² = 0).
    (∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
        [Algebra k R] [Algebra k S]
        (N M : ℕ) (r : Fin N → ℕ) (s : Fin M → ℕ)
        (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
        (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S),
      IsCochainComplex (fun i : Fin N => i.1) dF →
      IsCochainComplex (fun j : Fin M => j.1) dG →
        IsCochainComplex (fun p : Fin N × Fin M => p.1.1 + p.2.1) (dBox k R S dF dG)) ∧
    (∀ (T : Type) [CommRing T] (I : Type) [Fintype I]
        (deg : I → ℕ) (α β : I → Type)
        [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
        (d₁ : ∀ i j : I, Matrix (α j) (α i) T)
        (d₂ : ∀ i j : I, Matrix (β j) (β i) T),
      IsCochainComplex deg d₁ →
      IsCochainComplex deg d₂ →
        ∀ φ : ∀ i i' : I, Matrix (β i') (α i) T,
          dgHomDiff deg d₁ d₂ (dgHomDiff deg d₁ d₂ φ) = 0) ∧
    -- Part 2: Exact dg-Künneth isomorphism for bounded complexes of finite free modules.
    (∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
        [Algebra k R] [Algebra k S]
        (N M : ℕ) (r r' : Fin N → ℕ) (s s' : Fin M → ℕ)
        (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
        (dF' : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r' i)) R)
        (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S)
        (dG' : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s' j)) S),
      IsCochainComplex (fun i : Fin N => i.1) dF →
      IsCochainComplex (fun i : Fin N => i.1) dF' →
      IsCochainComplex (fun j : Fin M => j.1) dG →
      IsCochainComplex (fun j : Fin M => j.1) dG' →
        -- (2a) Strict k-linear isomorphism
        Function.Bijective (dgKunneth k R S (r := r) (r' := r') (s := s) (s' := s')) ∧
        -- (2b) Preserves total grading and commutes strictly with dg-differentials
        (∀ (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
           (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
           (p q : ℤ),
          IsHomog (fun i : Fin N => i.1) φ p →
          IsHomog (fun j : Fin M => j.1) ψ q →
            IsHomog (fun u : Fin N × Fin M => u.1.1 + u.2.1)
              (dgKunneth k R S (φ ⊗ₜ[k] ψ)) (p + q) ∧
            dgHomDiff (fun u : Fin N × Fin M => u.1.1 + u.2.1)
              (dBox k R S dF dG) (dBox k R S dF' dG')
              (dgKunneth k R S (φ ⊗ₜ[k] ψ)) =
            dgKunneth k R S
              ((dgHomDiff (fun i : Fin N => i.1) dF dF' φ) ⊗ₜ[k] ψ +
               ksign p • (φ ⊗ₜ[k] (dgHomDiff (fun j : Fin M => j.1) dG dG' ψ))))) ∧
    -- Part 3: dg-functoriality (Koszul-signed graded composition law).
    (∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
        [Algebra k R] [Algebra k S]
        (N M : ℕ) (r r' r'' : Fin N → ℕ) (s s' s'' : Fin M → ℕ)
        (φ₁ : ∀ i i' : Fin N, Matrix (Fin (r'' i')) (Fin (r' i)) R)
        (φ₂ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
        (ψ₁ : ∀ j j' : Fin M, Matrix (Fin (s'' j')) (Fin (s' j)) S)
        (ψ₂ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
        (p₂ q₁ : ℤ),
      IsHomog (fun i : Fin N => i.1) φ₂ p₂ →
      IsHomog (fun j : Fin M => j.1) ψ₁ q₁ →
        dgHomComp (dgKunneth k R S (φ₁ ⊗ₜ[k] ψ₁)) (dgKunneth k R S (φ₂ ⊗ₜ[k] ψ₂)) =
        ksign (q₁ * p₂) • dgKunneth k R S ((dgHomComp φ₁ φ₂) ⊗ₜ[k] (dgHomComp ψ₁ ψ₂))) ∧
    -- Part 4: Necessity of perfectness (finite generation) — fails for ⨁_ℕ k.
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      ¬ Function.Surjective (nonPerfectKunneth k)) := by
  sorry

end OMA.S_mo_446567
