import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Galois / Group Actions on Cohomology and Inverse Systems of Cochain Complexes (MO 68839)

We formalize the equivariant homological algebra underlying the well-definedness of
`RΓ(X, F)` in the derived category of `G`-equivariant `l`-adic sheaves:
1. A `G`-equivariant cochain complex induces a canonical group action on cohomology.
2. `G`-equivariant cochain maps induce `G`-equivariant cohomology maps that are invariant
   under arbitrary chain homotopies, and the inverse of any `G`-equivariant quasi-isomorphism
   is automatically `G`-equivariant.
3. The `G`-fixed subcomplex `(C^•)^G` maps canonically into `G`-invariant cohomology classes.
4. For any `G`-equivariant inverse system of cochain complexes `(C_k^•, π_k)` (modeling an
   `l`-adic sheaf), the inverse limit `lim_k C_k^•` inherits a `G`-equivariant cochain complex
   structure with compatible `G`-equivariant projections `H^{n+1}(lim_k C_k^•) → H^{n+1}(C_m^•)`.
-/

namespace OMA.S_mo_68839

/-- A `G`-equivariant cochain complex of abelian groups indexed by `ℕ`. -/
def IsEquivComplex {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n) : Prop :=
  (∀ n x, d (n + 1) (d n x) = 0) ∧
  (∀ n x, act n 1 x = x) ∧
  (∀ n g h x, act n (g * h) x = act n g (act n h x)) ∧
  (∀ n g x, d n (act n g x) = act (n + 1) g (d n x))

/-- Degree `n + 1` cocycles of a cochain complex `(C, d)`. -/
def Cocycles {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) : Type _ :=
  { x : C (n + 1) // d (n + 1) x = 0 }

/-- Coboundary equivalence relation on degree `n + 1` cocycles. -/
def CohomRel {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) (x y : Cocycles d n) : Prop :=
  ∃ z : C n, d n z = x.1 - y.1

/-- Degree `n + 1` cohomology `H^{n+1}(C)` as the quotient of cocycles by coboundaries. -/
def Cohom {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) : Type _ :=
  Quot (CohomRel d n)

/-- A `G`-equivariant cochain map between two `G`-equivariant cochain complexes. -/
def IsEquivCochainMap {G : Type*} [Group G]
    {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (dC : ∀ n, C n →+ C (n + 1)) (actC : ∀ n, G → C n →+ C n)
    (dD : ∀ n, D n →+ D (n + 1)) (actD : ∀ n, G → D n →+ D n)
    (f : ∀ n, C n →+ D n) : Prop :=
  (∀ n x, dD n (f n x) = f (n + 1) (dC n x)) ∧
  (∀ n g x, f n (actC n g x) = actD n g (f n x))

/-- The inverse limit of a countable inverse system of cochain groups `(C_k^n, π_k)`. -/
def InvLim (C : ℕ → ℕ → Type*) [∀ k n, AddCommGroup (C k n)]
    (π : ∀ k n, C (k + 1) n →+ C k n) (n : ℕ) : Type _ :=
  { s : ∀ k, C k n // ∀ k, π k n (s (k + 1)) = s k }

/-- Main theorem for MO 68839:
1. For any `G`-equivariant cochain complex `(C, d, act)`, coboundary equivalence is an
   equivalence relation and `G` acts canonically on `Cohom d n`.
2. Every `G`-equivariant cochain map induces a `G`-equivariant map on cohomology, invariant
   under arbitrary chain homotopies; if the induced cohomology map has a two-sided inverse
   (a `G`-equivariant quasi-isomorphism), that inverse is automatically `G`-equivariant.
3. The differential preserves `G`-invariants, and `G`-invariant cocycles project to
   `G`-invariant cohomology classes.
4. For any `G`-equivariant inverse system `(C_k, d_k, act_k, π_k)`, `InvLim C π` inherits a
   coordinatewise `G`-equivariant differential satisfying `d^2 = 0`, group action laws, and
   compatible `G`-equivariant projections to each level `Cohom (d m) n`. -/
theorem main :
    (∀ {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
      (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n),
      IsEquivComplex C d act → ∀ n : ℕ,
        Equivalence (CohomRel d n) ∧
        ∃ Hact : G → Cohom d n → Cohom d n,
          (∀ g (x : Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
            Hact g (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩) ∧
          (∀ c, Hact 1 c = c) ∧
          (∀ g h c, Hact (g * h) c = Hact g (Hact h c))) ∧
    (∀ {G : Type*} [Group G]
      (C D : ℕ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
      (dC : ∀ n, C n →+ C (n + 1)) (actC : ∀ n, G → C n →+ C n)
      (dD : ∀ n, D n →+ D (n + 1)) (actD : ∀ n, G → D n →+ D n),
      IsEquivComplex C dC actC → IsEquivComplex D dD actD →
      ∀ (f : ∀ n, C n →+ D n), IsEquivCochainMap dC actC dD actD f →
      ∀ (n : ℕ) (HactC : G → Cohom dC n → Cohom dC n) (HactD : G → Cohom dD n → Cohom dD n),
        (∀ g (x : Cocycles dC n) (hx : dC (n + 1) (actC (n + 1) g x.1) = 0),
          HactC g (Quot.mk _ x) = Quot.mk _ ⟨actC (n + 1) g x.1, hx⟩) →
        (∀ g (y : Cocycles dD n) (hy : dD (n + 1) (actD (n + 1) g y.1) = 0),
          HactD g (Quot.mk _ y) = Quot.mk _ ⟨actD (n + 1) g y.1, hy⟩) →
        ∃ Hf : Cohom dC n → Cohom dD n,
          (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f (n + 1) x.1) = 0),
            Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hx⟩) ∧
          (∀ g c, Hf (HactC g c) = HactD g (Hf c)) ∧
          (∀ (f' : ∀ n, C n →+ D n) (Hf' : Cohom dC n → Cohom dD n),
            (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f' (n + 1) x.1) = 0),
              Hf' (Quot.mk _ x) = Quot.mk _ ⟨f' (n + 1) x.1, hx⟩) →
            (∀ (x : Cocycles dC n), dD (n + 1) (f' (n + 1) x.1) = 0) →
            (∃ (h : ∀ m, C (m + 1) →+ D m),
              ∀ x : C (n + 1), f (n + 1) x - f' (n + 1) x =
                dD n (h n x) + h (n + 1) (dC (n + 1) x)) →
            ∀ c, Hf c = Hf' c) ∧
          (∀ Hinv : Cohom dD n → Cohom dC n,
            (∀ c, Hinv (Hf c) = c) → (∀ c, Hf (Hinv c) = c) →
            ∀ g c, Hinv (HactD g c) = HactC g (Hinv c))) ∧
    (∀ {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
      (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n),
      IsEquivComplex C d act →
      (∀ n (x : C n), (∀ g, act n g x = x) → ∀ g, act (n + 1) g (d n x) = d n x) ∧
      (∀ n (Hact : G → Cohom d n → Cohom d n),
        (∀ g (x : Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
          Hact g (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩) →
        ∀ (x : Cocycles d n), (∀ g, act (n + 1) g x.1 = x.1) →
          ∀ g, Hact g (Quot.mk _ x) = Quot.mk _ x)) ∧
    (∀ {G : Type*} [Group G] (C : ℕ → ℕ → Type*) [∀ k n, AddCommGroup (C k n)]
      (d : ∀ k n, C k n →+ C k (n + 1))
      (act : ∀ k n, G → C k n →+ C k n)
      (π : ∀ k n, C (k + 1) n →+ C k n),
      (∀ k, IsEquivComplex (C k) (d k) (act k)) →
      (∀ k, IsEquivCochainMap (d (k + 1)) (act (k + 1)) (d k) (act k) (π k)) →
      ∃ (dLim : ∀ n, InvLim C π n → InvLim C π (n + 1))
        (actLim : ∀ n, G → InvLim C π n → InvLim C π n),
        (∀ n s k, (dLim n s).1 k = d k n (s.1 k)) ∧
        (∀ n g s k, (actLim n g s).1 k = act k n g (s.1 k)) ∧
        (∀ n s k, (dLim (n + 1) (dLim n s)).1 k = 0) ∧
        (∀ n s, actLim n 1 s = s) ∧
        (∀ n g h s, actLim n (g * h) s = actLim n g (actLim n h s)) ∧
        (∀ n g s, dLim n (actLim n g s) = actLim (n + 1) g (dLim n s)) ∧
        (∀ m n (Hactm : G → Cohom (d m) n → Cohom (d m) n),
          (∀ g (x : Cocycles (d m) n) (hx : d m (n + 1) (act m (n + 1) g x.1) = 0),
            Hactm g (Quot.mk _ x) = Quot.mk _ ⟨act m (n + 1) g x.1, hx⟩) →
          ∀ (s : InvLim C π (n + 1)) (hs : ∀ k, d k (n + 1) (s.1 k) = 0) (g : G)
            (hgs : d m (n + 1) ((actLim (n + 1) g s).1 m) = 0),
            Hactm g (Quot.mk _ ⟨s.1 m, hs m⟩) =
              Quot.mk _ ⟨(actLim (n + 1) g s).1 m, hgs⟩)) := by
  sorry

end OMA.S_mo_68839
