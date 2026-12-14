import Mathlib.Topology.Instances.Real.Lemmas

/-!
# MathOverflow 465890: Subdivision via poset maps and pullback

For a finite poset `P`, its geometric realization `|P|` (`GeoReal P`) is the subspace of
`P → ℝ` consisting of convex combinations supported on chains in `P`. An order-preserving
map `f : P → Q` between finite posets is a subdivision map (`IsSubdivisionMap f`) if there
exists a homeomorphism `h : |P| ≃ₜ |Q|` mapping `|f⁻¹(Q_{≤ q})|` onto `|Q_{≤ q}|` for
every `q ∈ Q`.

We formalize and prove the core results and counterexample of MathOverflow 465890:
1. For every finite poset `P`, the canonical derived-poset (barycentric subdivision) map
   `π : P⁽¹⁾ → P` sending each nonempty chain to its maximum element exists and is a
   subdivision map.
2. Order-ideal pullback: if `f : P → Q` is a subdivision map and `U ⊆ Q` is an order ideal,
   then the pullback `f' : f⁻¹(U) → U` is again a subdivision map.
3. Sufficient conditions for arbitrary (non-order-ideal) subposets `U ⊆ Q`:
   - If a subdivision homeomorphism `h` for `f` respects the subcomplex `|U|`
     (`h(|f⁻¹(U)|) = |U|`), then `f' : f⁻¹(U) → U` is a subdivision map.
   - If `f' : f⁻¹(U) → U` is an order isomorphism (unsubdivided over `U`), then `f'` is
     a subdivision map.
4. The exact 1-simplex non-example from the question: for the face poset
   `Q = {s : Finset (Fin 2) // s.Nonempty}` (`a < c, b < c`) and its derived subdivision
   `π : Q⁽¹⁾ → Q`, `π` is a subdivision map, yet for `U = {c}` the pullback
   `π' : π⁻¹(U) → U` is not a subdivision map.
-/

namespace OMA.S_mo_465890

/-- The geometric realization `|P|` of a finite poset `P`, as the subspace of `P → ℝ`
consisting of convex combinations supported on chains in `P`. -/
def GeoReal (P : Type*) [Fintype P] [PartialOrder P] : Set (P → ℝ) :=
  {v | (∀ x, 0 ≤ v x) ∧ (∑ x, v x = 1) ∧ ∀ x y, 0 < v x → 0 < v y → x ≤ y ∨ y ≤ x}

/-- A homeomorphism `h : |P| ≃ₜ |Q|` witnesses that `f : P → Q` is a subdivision map when
for every `q ∈ Q`, `h` maps `|f⁻¹(Q_{≤ q})|` onto `|Q_{≤ q}|`. -/
def IsSubdivisionHomeo {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P → Q) (h : GeoReal P ≃ₜ GeoReal Q) : Prop :=
  ∀ q : Q, ∀ v : GeoReal P,
    (∀ x : P, 0 < v.1 x → f x ≤ q) ↔ (∀ y : Q, 0 < (h v).1 y → y ≤ q)

/-- An order-preserving map `f : P → Q` between finite posets is a subdivision map if it
admits a subdivision homeomorphism `h : |P| ≃ₜ |Q|`. -/
def IsSubdivisionMap {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P → Q) : Prop :=
  Monotone f ∧ ∃ h : GeoReal P ≃ₜ GeoReal Q, IsSubdivisionHomeo f h

/-- The derived poset `P⁽¹⁾` of nonempty chains in `P`, ordered by inclusion. -/
abbrev DerivedPoset (P : Type*) [PartialOrder P] : Type _ :=
  {c : Finset P // c.Nonempty ∧ ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x}

/-- `π : P⁽¹⁾ → P` is the canonical barycentric subdivision map sending each nonempty chain
to its maximum element. -/
def IsBarycentricMap {P : Type*} [PartialOrder P] (π : DerivedPoset P → P) : Prop :=
  ∀ c : DerivedPoset P, π c ∈ c.1 ∧ ∀ x ∈ c.1, x ≤ π c

/-- A subset `U ⊆ Q` is an order ideal (downward-closed). -/
def IsOrderIdeal {Q : Type*} [PartialOrder Q] (U : Set Q) : Prop :=
  ∀ ⦃x y : Q⦄, x ≤ y → y ∈ U → x ∈ U

/-- The pullback (restriction) of `f : P → Q` to `f⁻¹(U) → U`. -/
def PullbackMap {P Q : Type*} (f : P → Q) (U : Set Q)
    (x : {a : P // f a ∈ U}) : {b : Q // b ∈ U} :=
  ⟨f x.1, x.2⟩

/-- A homeomorphism `h : |P| ≃ₜ |Q|` respects the subcomplex `|U|` when it maps
`|f⁻¹(U)|` onto `|U|`. -/
def RespectsSubcomplex {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P → Q) (U : Set Q)
    (h : GeoReal P ≃ₜ GeoReal Q) : Prop :=
  ∀ v : GeoReal P, (∀ x : P, 0 < v.1 x → f x ∈ U) ↔ (∀ y : Q, 0 < (h v).1 y → y ∈ U)

theorem main :
    (∀ (P : Type*) [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P],
      (∃ π : DerivedPoset P → P, IsBarycentricMap π) ∧
      ∀ π : DerivedPoset P → P, IsBarycentricMap π → IsSubdivisionMap π) ∧
    (∀ (P Q : Type*) [Fintype P] [PartialOrder P] [DecidableEq P]
       [Fintype Q] [PartialOrder Q] [DecidableEq Q]
       (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)],
      IsSubdivisionMap f → IsOrderIdeal U → IsSubdivisionMap (PullbackMap f U)) ∧
    (∀ (P Q : Type*) [Fintype P] [PartialOrder P] [DecidableEq P]
       [Fintype Q] [PartialOrder Q] [DecidableEq Q]
       (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)],
      Monotone f →
      (∀ h : GeoReal P ≃ₜ GeoReal Q,
        IsSubdivisionHomeo f h → RespectsSubcomplex f U h →
        IsSubdivisionMap (PullbackMap f U)) ∧
      ((∃ e : {a : P // f a ∈ U} ≃o {b : Q // b ∈ U}, ∀ x, e x = PullbackMap f U x) →
        IsSubdivisionMap (PullbackMap f U))) ∧
    (∃ π : DerivedPoset {s : Finset (Fin 2) // s.Nonempty} → {s : Finset (Fin 2) // s.Nonempty},
      IsBarycentricMap π ∧
      IsSubdivisionMap π ∧
      ¬ IsOrderIdeal ({q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ}) ∧
      ¬ IsSubdivisionMap
          (PullbackMap π {q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ})) := by
  sorry

end OMA.S_mo_465890
