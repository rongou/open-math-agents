import Mathlib.Logic.Basic

/-!
# On the definition of Tor over differential graded algebras (MO-331413)

Let `R` be a differential graded algebra, `M` a left DG `R`-module, `N` a right DG `R`-module,
and `P` a proper projective (semi-free / K-projective) resolution of `M`. Why is `Tor_R(N, M)`
defined using the **total differential** `d_tot = d_ext + d_int` of the double complex `N ⊗_R P`,
rather than taking homology only with respect to the external resolution differential `d_ext`?

We formalize four bridged theorems answering this question:

1. **Double Complex Totalization & Graded Leibniz Well-Definedness on `N ⊗_R M`**:
   - For any abelian group `(A, +, -, 0)` with two anticommuting differentials `d_h, d_v : A → A`
     (`d_h² = 0`, `d_v² = 0`, `d_h ∘ d_v + d_v ∘ d_h = 0`), the total differential
     `d_tot = d_h + d_v` satisfies `d_tot² = 0`, and when `d_v = 0` it reduces to `d_tot = d_h`
     (recovering classical ungraded `Tor`); moreover, for any commuting bigraded double complex
     (`d_h ∘ d_v = d_v ∘ d_h`), the Koszul-signed vertical differential `(-1)^p d_v` anticommutes
     with `d_h`.
   - For a DGA `(R, d_R)`, right DG `R`-module `(N, d_N)`, and left DG `R`-module `(M, d_M)`,
     the graded Leibniz tensor differential `d(n ⊗ m) = d_N(n) ⊗ m + (-1)^|n| n ⊗ d_M(m)` is
     compatible with `R`-bilinearity (`d(n·r ⊗ m) = d(n ⊗ r·m)` in any `R`-balanced target).
2. **Failure of External-Only Homology under Quasi-Isomorphism & Resolution Choice**:
   - Over `R = ℤ` and `N = ℤ`, both `P₁ = 0` and `P₂ = Cone(id_ℤ) = (ℤ →[id] ℤ)` are proper
     projective (acyclic) resolutions of `M = 0` (`P₂ → 0` is a surjective quasi-isomorphism).
   - Total homology gives `H_tot(N ⊗ P₁) = 0 = H_tot(N ⊗ P₂)` (resolution-independent),
     whereas external-only homology (`d_ext = 0`) gives `H_ext(N ⊗ P₁) = 0 ≠ H_ext(N ⊗ P₂)`.
3. **Exact `Tor^ℤ(ℤ/2ℤ, ℤ/2ℤ)` Comparison: Total vs. External-Only Homology**:
   - Tensoring `N = ℤ/2ℤ` with `P_{×2} = (ℤ →[×2] ℤ)` vs. `P_id = (ℤ →[id] ℤ)`:
     - Under `d_tot`, `N ⊗ P_{×2}` has nontrivial homology in degrees `0` and `1` (recovering
       `Tor_0 = N ⊗ M = ℤ/2ℤ` and `Tor_1 = ℤ/2ℤ`), while `N ⊗ P_id` is acyclic (`H_tot = 0`).
     - Under `d_ext = 0` alone (with `P_{×2}, P_id` in external degree `0`), both complexes yield
       identical nonzero groups in degrees `0` and `1`, failing to distinguish `ℤ/2ℤ` from `0`.
4. **Homotopy Invariance & the Mapping Cone Quasi-Isomorphism Theorem**:
   - Chain-homotopic maps induce identical maps on homology (`ker d / im d`).
   - For any chain map `f : (A, d_A) → (B, d_B)` between `ℕ`-graded chain complexes of abelian
     groups, the mapping cone total differential `d_cone` satisfies `d_cone² = 0`, and `f` is a
     **quasi-isomorphism** iff `Cone(f)` is **acyclic**.
-/

namespace OMA.S_mo_331413

/-- Abelian group axioms on a type `A` with operations `(add, neg, zero)`. -/
def IsAbGroup (A : Type) (add : A → A → A) (neg : A → A) (zero : A) : Prop :=
  (∀ x y z, add (add x y) z = add x (add y z)) ∧
  (∀ x y, add x y = add y x) ∧
  (∀ x, add zero x = x) ∧
  (∀ x, add (neg x) x = zero)

/-- Homomorphism between two abelian groups. -/
def IsAbHom {A B : Type} (addA : A → A → A) (addB : B → B → B) (f : A → B) : Prop :=
  ∀ x y, f (addA x y) = addB (f x) (f y)

/-- Sign action `(-1)^k • x` in an abelian group. -/
def signAct {A : Type} (neg : A → A) (k : Nat) (x : A) : A :=
  if k % 2 = 0 then x else neg x

/-- `ℕ`-graded chain complex of abelian groups with differential `d n : C (n + 1) → C n`. -/
def IsChainComplex (C : Nat → Type) (add : ∀ n, C n → C n → C n)
    (neg : ∀ n, C n → C n) (zero : ∀ n, C n) (d : ∀ n, C (n + 1) → C n) : Prop :=
  (∀ n, IsAbGroup (C n) (add n) (neg n) (zero n)) ∧
  (∀ n, IsAbHom (add (n + 1)) (add n) (d n)) ∧
  (∀ n (x : C (n + 2)), d n (d (n + 1) x) = zero n)

/-- Chain map `f : A → B` commuting with differentials. -/
def IsChainMap {A B : Nat → Type}
    (addA : ∀ n, A n → A n → A n) (addB : ∀ n, B n → B n → B n)
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  (∀ n, IsAbHom (addA n) (addB n) (f n)) ∧
  (∀ n (x : A (n + 1)), f n (dA n x) = dB n (f (n + 1) x))

/-- Chain homotopy `s n : A n → B (n + 1)` witnessing `f - g = d_B ∘ s + s ∘ d_A`. -/
def IsChainHomotopy {A B : Nat → Type}
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n)
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f g : ∀ n, A n → B n) (s : ∀ n, A n → B (n + 1)) : Prop :=
  (∀ x : A 0, addB 0 (f 0 x) (negB 0 (g 0 x)) = dB 0 (s 0 x)) ∧
  (∀ n (x : A (n + 1)),
    addB (n + 1) (f (n + 1) x) (negB (n + 1) (g (n + 1) x)) =
      addB (n + 1) (dB (n + 1) (s (n + 1) x)) (s n (dA n x)))

/-- Quasi-isomorphism condition (injective and surjective on `H_n` for every `n : Nat`). -/
def IsQuasiIso {A B : Nat → Type}
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n)
    (zeroA : ∀ n, A n) (zeroB : ∀ n, B n)
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  (∀ a : A 0, (∃ b : B 1, f 0 a = dB 0 b) → ∃ a' : A 1, a = dA 0 a') ∧
  (∀ n (a : A (n + 1)), dA n a = zeroA n →
    (∃ b : B (n + 2), f (n + 1) a = dB (n + 1) b) →
    ∃ a' : A (n + 2), a = dA (n + 1) a') ∧
  (∀ b : B 0, ∃ (a : A 0) (b' : B 1), addB 0 b (negB 0 (f 0 a)) = dB 0 b') ∧
  (∀ n (b : B (n + 1)), dB n b = zeroB n →
    ∃ (a : A (n + 1)) (b' : B (n + 2)),
      dA n a = zeroA n ∧ addB (n + 1) b (negB (n + 1) (f (n + 1) a)) = dB (n + 1) b')

/-- Objects of the mapping cone `Cone(f)`: `B 0` in degree `0`, `A n × B (n + 1)` in degree `n + 1`. -/
def coneObj (A B : Nat → Type) : Nat → Type
  | 0 => B 0
  | n + 1 => A n × B (n + 1)

/-- Zero element of `Cone(f)` in degree `n`. -/
def coneZero {A B : Nat → Type} (zeroA : ∀ n, A n) (zeroB : ∀ n, B n) : (n : Nat) → coneObj A B n
  | 0 => zeroB 0
  | n + 1 => (zeroA n, zeroB (n + 1))

/-- Mapping cone total differential `d_cone n : Cone(f)_{n+1} → Cone(f)_n`. -/
def coneDiff {A B : Nat → Type}
    (addB : ∀ n, B n → B n → B n) (negA : ∀ n, A n → A n)
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : (n : Nat) → coneObj A B (n + 1) → coneObj A B n
  | 0, x => addB 0 (f 0 x.1) (dB 0 x.2)
  | n + 1, x => (negA n (dA n x.1), addB (n + 1) (f (n + 1) x.1) (dB (n + 1) x.2))

/-- Acyclicity of an `ℕ`-graded chain complex: `d_0` is surjective and `ker d_n = im d_{n+1}`. -/
def IsAcyclic {C : Nat → Type} (zero : ∀ n, C n) (d : ∀ n, C (n + 1) → C n) : Prop :=
  (∀ x : C 0, ∃ y : C 1, d 0 y = x) ∧
  (∀ n (x : C (n + 1)), d n x = zero n → ∃ y : C (n + 2), d (n + 1) y = x)

/-- Two-term complex `(G →[φ] G)` concentrated in degrees `1` and `0`. -/
def twoTerm (G : Type) : Nat → Type
  | 0 => G
  | 1 => G
  | _ + 2 => Unit

/-- Zero element of `twoTerm G n`. -/
def twoTermZero {G : Type} (gzero : G) : (n : Nat) → twoTerm G n
  | 0 => gzero
  | 1 => gzero
  | _ + 2 => ()

/-- Differential of the two-term complex `(G →[φ] G)`: `φ` from degree `1` to `0`, else `0`. -/
def twoTermDiff {G : Type} (gzero : G) (phi : G → G) : (n : Nat) → twoTerm G (n + 1) → twoTerm G n
  | 0, x => phi x
  | 1, _ => gzero
  | _ + 2, _ => ()

/-- Main theorem for MO-331413:
(1) Total differential `d_tot = d_h + d_v` satisfies `d_tot² = 0` (and equals `d_h` when `d_v = 0`),
    Koszul sign twist turns commuting bicomplexes into anticommuting ones, and the graded Leibniz
    tensor differential `d_{N ⊗_R M}` respects `R`-bilinearity;
(2) Resolution-independence failure of external-only homology on `P₁ = 0` vs. `P₂ = Cone(id_ℤ)`;
(3) Exact `Tor^ℤ(ℤ/2ℤ, ℤ/2ℤ)` comparison showing total homology distinguishes `P_{×2}` from `P_id`
    whereas external-only homology conflates them;
(4) Chain homotopy invariance on homology and the Mapping Cone Quasi-Isomorphism Theorem
    (`f` is a quasi-isomorphism iff `Cone(f)` is acyclic). -/
theorem main :
    -- Part 1: Double complex totalization, Koszul sign anticommutation, & graded Leibniz R-bilinearity
    ((∀ {A : Type} (add : A → A → A) (neg : A → A) (zero : A) (dh dv : A → A),
        IsAbGroup A add neg zero →
        IsAbHom add add dh →
        IsAbHom add add dv →
        (∀ x, dh (dh x) = zero) →
        (∀ x, dv (dv x) = zero) →
        (∀ x, add (dh (dv x)) (dv (dh x)) = zero) →
        let dtot := fun x => add (dh x) (dv x)
        (∀ x, dtot (dtot x) = zero) ∧
        ((∀ x, dv x = zero) → ∀ x, dtot x = dh x)) ∧
     (∀ (C : Nat → Nat → Type)
        (add : ∀ p q, C p q → C p q → C p q)
        (neg : ∀ p q, C p q → C p q)
        (zero : ∀ p q, C p q)
        (dh : ∀ p q, C (p + 1) q → C p q)
        (dv : ∀ p q, C p (q + 1) → C p q),
        (∀ p q, IsAbGroup (C p q) (add p q) (neg p q) (zero p q)) →
        (∀ p q, IsAbHom (add (p + 1) q) (add p q) (dh p q)) →
        (∀ p q x, dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x)) →
        ∀ p q x,
          add p q
            (dh p q (signAct (neg (p + 1) q) (p + 1) (dv (p + 1) q x)))
            (signAct (neg p q) p (dv p q (dh p (q + 1) x))) =
          zero p q) ∧
     (∀ {R N M T : Type}
        (tadd : T → T → T) (tneg : T → T) (tzero : T)
        (actR : N → R → N) (actL : R → M → M)
        (dR : R → R) (dN : N → N) (dM : M → M)
        (degN : N → Nat) (degR : R → Nat)
        (tens : N → M → T),
        IsAbGroup T tadd tneg tzero →
        (∀ n r m, tens (actR n r) m = tens n (actL r m)) →
        (∀ n r m,
          tens (dN (actR n r)) m =
            tadd (tens (actR (dN n) r) m) (signAct tneg (degN n) (tens (actR n (dR r)) m))) →
        (∀ n r m,
          tens n (dM (actL r m)) =
            tadd (tens n (actL (dR r) m)) (signAct tneg (degR r) (tens n (actL r (dM m))))) →
        (∀ n r, degN (actR n r) = degN n + degR r) →
        ∀ n r m,
          tadd (tens (dN (actR n r)) m) (signAct tneg (degN (actR n r)) (tens (actR n r) (dM m))) =
          tadd (tens (dN n) (actL r m)) (signAct tneg (degN n) (tens n (dM (actL r m)))))) ∧
    -- Part 2: Failure of external-only homology on acyclic projective resolution Cone(id_ℤ)
    (IsAcyclic (twoTermZero (0 : Int)) (twoTermDiff (0 : Int) (fun x => x)) ∧
     (∃ x : twoTerm Int 0, x ≠ twoTermZero (0 : Int) 0) ∧
     (∃ x : twoTerm Int 1, x ≠ twoTermZero (0 : Int) 1)) ∧
    -- Part 3: Exact Tor^ℤ(ℤ/2ℤ, ℤ/2ℤ) comparison (×2 vs id on Fin 2)
    (IsAcyclic (twoTermZero (0 : Fin 2)) (twoTermDiff (0 : Fin 2) (fun x => x)) ∧
     (∀ n (x : twoTerm (Fin 2) (n + 1)), twoTermDiff (0 : Fin 2) (fun _ => 0) n x = twoTermZero (0 : Fin 2) n) ∧
     (∃ x : twoTerm (Fin 2) 0,
        ∀ y : twoTerm (Fin 2) 1, twoTermDiff (0 : Fin 2) (fun _ => 0) 0 y ≠ x) ∧
     (∃ x : twoTerm (Fin 2) 1,
        twoTermDiff (0 : Fin 2) (fun _ => 0) 0 x = twoTermZero (0 : Fin 2) 0 ∧
        ∀ y : twoTerm (Fin 2) 2, twoTermDiff (0 : Fin 2) (fun _ => 0) 1 y ≠ x)) ∧
    -- Part 4: Chain homotopy invariance & Mapping Cone Quasi-Isomorphism Theorem
    ((∀ (A B : Nat → Type)
        (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n) (dA : ∀ n, A (n + 1) → A n)
        (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n) (dB : ∀ n, B (n + 1) → B n)
        (f g : ∀ n, A n → B n) (s : ∀ n, A n → B (n + 1)),
        (∀ n, IsAbGroup (A n) (addA n) (negA n) (zeroA n)) →
        (∀ n, IsAbGroup (B n) (addB n) (negB n) (zeroB n)) →
        IsChainHomotopy addB negB dA dB f g s →
        (∀ n, IsAbHom (addA n) (addB (n + 1)) (s n)) →
        (∀ x : A 0, ∃ y : B 1, addB 0 (f 0 x) (negB 0 (g 0 x)) = dB 0 y) ∧
        (∀ n (x : A (n + 1)), dA n x = zeroA n →
          ∃ y : B (n + 2), addB (n + 1) (f (n + 1) x) (negB (n + 1) (g (n + 1) x)) = dB (n + 1) y)) ∧
     (∀ (A B : Nat → Type)
        (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n) (dA : ∀ n, A (n + 1) → A n)
        (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n) (dB : ∀ n, B (n + 1) → B n)
        (f : ∀ n, A n → B n),
        IsChainComplex A addA negA zeroA dA →
        IsChainComplex B addB negB zeroB dB →
        IsChainMap addA addB dA dB f →
        (∀ n (x : coneObj A B (n + 2)),
          coneDiff addB negA dA dB f n (coneDiff addB negA dA dB f (n + 1) x) =
            coneZero zeroA zeroB n) ∧
        (IsQuasiIso addB negB zeroA zeroB dA dB f ↔
          IsAcyclic (coneZero zeroA zeroB) (coneDiff addB negA dA dB f)))) := by
  sorry

end OMA.S_mo_331413
