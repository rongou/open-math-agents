import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Twisting the 2-dimensional $D_4$ Galois representation of $G_{\mathbb{Q}_2}$ (MathOverflow 480512)

Let $F = \mathbb{Q}_2$ and let $E = \mathbb{Q}_2(\sqrt[4]{2}, i)$ be the splitting field of
$x^4 - 2$ over $\mathbb{Q}_2$, with Galois group $G = \operatorname{Gal}(E/F) \cong D_4$ and
upper numbering ramification subgroup $G^3 = [D_4, D_4] = Z(D_4) = \{1, r^2\}$. Let
$\rho : D_4 \to \mathrm{GL}_2(\mathbb{C})$ be the faithful irreducible $2$-dimensional standard
representation of $D_4$.

Because $\rho(r^2) = -I_2$ while $r^2 = [r, s]$ lies in the commutator subgroup $[D_4, D_4]$,
no $1$-dimensional character $\chi : D_4 \to \mathbb{C}^\times$ factoring through $G$ can make
$\rho \otimes \chi$ trivial on $G^3$. Passing to the cyclotomic extension
$F' = \mathbb{Q}_2(\mu_{16})$ with $H' = \operatorname{Gal}(F'/F) \cong (\mathbb{Z}/16\mathbb{Z})^\times$
and $(H')^3 = \langle 9 \bmod 16 \rangle \cong (1 + 8\mathbb{Z}_2)/(1 + 16\mathbb{Z}_2)$, the
intersection $E \cap F' = \mathbb{Q}_2(\mu_8)$ has Galois group $(\mathbb{Z}/8\mathbb{Z})^\times$,
and the compositum Galois group $G' = \operatorname{Gal}(E'/F) = D_4 \times_{(\mathbb{Z}/8\mathbb{Z})^\times}
(\mathbb{Z}/16\mathbb{Z})^\times$ has order $16$. Its upper ramification subgroup $(G')^3$ is the
unique order-$2$ subgroup of $G'$ projecting surjectively onto both $G^3$ and $(H')^3$, namely
$\{(1, 1), (r^2, 9)\}$. Consequently, a character $\chi : H' \to \mathbb{C}^\times$ trivializes
$\rho \otimes \chi$ on $(G')^3$ (and hence on $\tilde{G}^3$ for any Weil group surjection
$\tilde{G} \twoheadrightarrow G'$ with $\tilde{G}^3 \twoheadrightarrow (G')^3$) if and only if
$\chi(9) \ne 1$ (equivalently $\chi(9) = -1$, equivalently $\chi(5) = \pm i$, which excludes all
real-valued characters).
-/

namespace OMA.S_mo_480512

/-- The standard 2-dimensional complex representation `ρ : D₄ →* GL₂(ℂ)` sending the rotation `r`
to `[[0, -1], [1, 0]]` and the reflection `s` to `[[1, 0], [0, -1]]`. -/
def stdRepD4 : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g :=
    (match g with
      | .r i => match i.val with
        | 0 => Matrix.of ![![(1 : ℤ), 0], ![0, 1]]
        | 1 => Matrix.of ![![0, -1], ![1, 0]]
        | 2 => Matrix.of ![![-1, 0], ![0, -1]]
        | _ => Matrix.of ![![0, 1], ![-1, 0]]
      | .sr i => match i.val with
        | 0 => Matrix.of ![![(1 : ℤ), 0], ![0, -1]]
        | 1 => Matrix.of ![![0, -1], ![-1, 0]]
        | 2 => Matrix.of ![![-1, 0], ![0, 1]]
        | _ => Matrix.of ![![0, 1], ![1, 0]]).map (Int.castRingHom ℂ)
  map_one' := by
    change (Matrix.of ![![(1 : ℤ), 0], ![0, 1]]).map (Int.castRingHom ℂ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    rw [← (Int.castRingHom ℂ).mapMatrix_apply, ← (Int.castRingHom ℂ).mapMatrix_apply,
      ← (Int.castRingHom ℂ).mapMatrix_apply, ← map_mul]
    congr 1
    revert x y
    decide

/-- The Galois restriction homomorphism `Gal(ℚ₂(⁴√2, i)/ℚ₂) ↠ Gal(ℚ₂(μ₈)/ℚ₂) ≅ (ℤ/8ℤ)ˣ`,
sending `r ↦ 5 mod 8` (negating `√2`, fixing `i`) and `s ↦ 7 mod 8` (fixing `√2`, negating `i`). -/
def piG : DihedralGroup 4 →* (ZMod 8)ˣ where
  toFun
    | .r i => if i.val % 2 = 0 then 1 else ⟨5, 5, by decide, by decide⟩
    | .sr i => if i.val % 2 = 0 then ⟨7, 7, by decide, by decide⟩ else ⟨3, 3, by decide, by decide⟩
  map_one' := by decide
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;> decide

/-- The cyclotomic restriction homomorphism `Gal(ℚ₂(μ₁₆)/ℚ₂) ↠ Gal(ℚ₂(μ₈)/ℚ₂)`, given by
reduction modulo 8 from `(ℤ/16ℤ)ˣ` to `(ℤ/8ℤ)ˣ`. -/
def piH' : (ZMod 16)ˣ →* (ZMod 8)ˣ :=
  Units.map (ZMod.castHom ⟨2, rfl⟩ (ZMod 8)).toMonoidHom

/-- The element `5 mod 16` of order 4 in `(ℤ/16ℤ)ˣ`, satisfying `5² = 9 mod 16`. -/
def unit5 : (ZMod 16)ˣ := ⟨5, 13, by decide, by decide⟩

/-- The generator `9 mod 16` of the upper ramification subgroup
`(H')³ = Gal(ℚ₂(μ₁₆)/ℚ₂(μ₈)) ≅ (1 + 8ℤ₂)/(1 + 16ℤ₂)` inside `(ℤ/16ℤ)ˣ`. -/
def unit9 : (ZMod 16)ˣ := ⟨9, 9, by decide, by decide⟩

/-- The Galois group `G' = Gal(ℚ₂(⁴√2, μ₁₆)/ℚ₂) = D₄ ×_{(ℤ/8ℤ)ˣ} (ℤ/16ℤ)ˣ` of the compositum
`E' = E · F'`, of order 16. -/
def compositumGal : Subgroup (DihedralGroup 4 × (ZMod 16)ˣ) where
  carrier := { p | piG p.1 = piH' p.2 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change piG (a.1 * b.1) = piH' (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change piG a.1⁻¹ = piH' a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- The order-2 upper numbering ramification subgroup `(G')³ = {(1, 1), (r², 9)}` of `G'`. -/
def ramSubgroup3 : Subgroup compositumGal where
  carrier := { p | p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9) }
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left
      change (a.1.1 * b.1.1, a.1.2 * b.1.2) = (1, 1)
      rw [ha, hb]; simp
    · right
      change (a.1.1 * b.1.1, a.1.2 * b.1.2) = (DihedralGroup.r 2, unit9)
      rw [ha, hb]; simp
    · right
      change (a.1.1 * b.1.1, a.1.2 * b.1.2) = (DihedralGroup.r 2, unit9)
      rw [ha, hb]; simp
    · left
      change (a.1.1 * b.1.1, a.1.2 * b.1.2) = (1, 1)
      rw [ha, hb]
      exact Prod.ext (by decide) (by decide)
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · left
      change (a.1.1⁻¹, a.1.2⁻¹) = (1, 1)
      rw [ha]; simp
    · right
      change (a.1.1⁻¹, a.1.2⁻¹) = (DihedralGroup.r 2, unit9)
      rw [ha]
      exact Prod.ext (by decide) (by decide)

/-- Main theorem for MathOverflow 480512:
1. `stdRepD4` is faithful and irreducible over `ℂ`, maps the central commutator
   `r² = [r, s] ∈ G³ = Z(D₄)` to `-I₂`, and no character `χ : D₄ →* ℂˣ` factoring through `D₄`
   can trivialize `ρ ⊗ χ` on `G³`.
2. The Galois restriction maps `piG` and `piH'` are surjective with kernels `G³ = {1, r²}` and
   `(H')³ = {1, 9}`; the compositum Galois group `G'` has order 16; and `(G')³ = {(1, 1), (r², 9)}`
   is central of order 2 and is the unique order-2 subgroup of `G'` surjecting onto both `G³`
   and `(H')³`.
3. There exists a character `χ : (ℤ/16ℤ)ˣ →* ℂˣ` with `χ(9) ≠ 1`; for any `χ : (ℤ/16ℤ)ˣ →* ℂˣ`,
   `ρ ⊗ χ` is trivial on `(G')³` iff `χ(9) ≠ 1` iff `χ(9) = -1` iff `χ(5) = ±i`; no real-valued
   character `χ : (ℤ/16ℤ)ˣ →* ℝˣ` satisfies `χ(9) = -1`; and for any Weil-group surjection
   `q : W →* G'` with `W³.map q = (G')³`, the pullback `(ρ ⊗ χ) ∘ q` is trivial on `W³` iff
   `χ(9) ≠ 1`. -/
theorem main :
    (Function.Injective stdRepD4 ∧
      (∀ v : Fin 2 → ℂ,
        (∃ c₁ : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.r 1)) v = c₁ • v) →
        (∃ c₂ : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.sr 0)) v = c₂ • v) →
        v = 0) ∧
      (DihedralGroup.r 2 : DihedralGroup 4) =
        DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ ∧
      (∀ g : DihedralGroup 4, g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = DihedralGroup.r 2) ∧
      stdRepD4 (DihedralGroup.r 2) = -1 ∧
      (∀ χ : DihedralGroup 4 →* ℂˣ,
        χ (DihedralGroup.r 2) = 1 ∧
        (χ (DihedralGroup.r 2) : ℂ) • stdRepD4 (DihedralGroup.r 2) ≠ 1)) ∧
    (Function.Surjective piG ∧
      (∀ g : DihedralGroup 4, piG g = 1 ↔ g = 1 ∨ g = DihedralGroup.r 2) ∧
      Function.Surjective piH' ∧
      (∀ u : (ZMod 16)ˣ, piH' u = 1 ↔ u = 1 ∨ u = unit9) ∧
      Nat.card compositumGal = 16 ∧
      Nat.card ramSubgroup3 = 2 ∧
      ramSubgroup3 ≤ Subgroup.center compositumGal ∧
      (∀ K : Subgroup compositumGal,
        (∃ a : compositumGal, a ≠ 1 ∧ ∀ p : compositumGal, p ∈ K ↔ p = 1 ∨ p = a) →
        (∃ p ∈ K, p.1.1 = DihedralGroup.r 2) →
        (∃ p ∈ K, p.1.2 = unit9) →
        K = ramSubgroup3)) ∧
    ((∃ χ : (ZMod 16)ˣ →* ℂˣ, χ unit9 ≠ 1) ∧
      (∀ χ : (ZMod 16)ˣ →* ℂˣ,
        ((∀ p : compositumGal, p ∈ ramSubgroup3 →
            (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔ χ unit9 ≠ 1) ∧
        (χ unit9 ≠ 1 ↔ χ unit9 = -1) ∧
        (χ unit9 = -1 ↔ (χ unit5 : ℂ) = Complex.I ∨ (χ unit5 : ℂ) = -Complex.I)) ∧
      (¬ ∃ χ : (ZMod 16)ˣ →* ℝˣ, χ unit9 = -1) ∧
      (∀ {W : Type*} [Group W] (q : W →* compositumGal) (W3 : Subgroup W),
        W3.map q = ramSubgroup3 →
        ∀ χ : (ZMod 16)ˣ →* ℂˣ,
          (∀ w ∈ W3, (χ (q w).1.2 : ℂ) • stdRepD4 (q w).1.1 = 1) ↔ χ unit9 ≠ 1)) := by
  sorry

end OMA.S_mo_480512
