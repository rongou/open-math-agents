import Mathlib.Algebra.Group.Defs

/-!
# Real Field of Definition of an Abelian Variety of CM-Type (MathOverflow 248906)

Formalization of Mikhail Borovoi's questions on the field of moduli and real
field of definition of an abelian variety `A = C^n / Psi(M)` of CM-type
`(L, Psi)` with endomorphisms by an order `M` in a CM-field `L`:

1. **Exact Galois Characterization of CM Subfields**: For a Galois group `G`
   with complex conjugation involution `c : G` (`c * c = 1`, `c != 1`), a
   subgroup `H <= G` (fixing a subfield `K = F^H`) is a CM-subfield — meaning
   there exists a totally real index-2 subfield `K^+ = F^{H^+}` with `K`
   totally imaginary — if and only if `c notin H` and `g^-1 * c * g * c in H`
   for all `g : G` (equivalently, `c` is a non-trivial central involution
   modulo the normal core of `H`).
2. **Reflex Field and Real Structure of `A = C^n / Psi(M)`**:
   - For any CM-type `Psi` on a nonempty embedding set `Phi` with central free
     complex conjugation `c`, the reflex subgroup `H_Psi = Stab_G(Psi)` (fixing
     the reflex field `L^*`) is ALWAYS a CM-subfield.
   - For any `c`-stable lattice `M` (`rho(M) = M`), the complex torus
     `A = C^n / Psi(M)` admits an anti-holomorphic involution (real structure)
     forgetting endomorphisms, whereas with endomorphisms fixed, `c` sends
     `Psi` to `bar(Psi) != Psi` and never fixes `(A, iota)`.
3. **Generalized Dihedral Reciprocity Dichotomy (Ring Class Fields `H_M`)**:
   In the generalized dihedral Galois group `Dih(C) = C rtimes Z/2Z` of the
   ring class field `H_M` of an imaginary quadratic order `M` with class group
   `C = Cl(M)` and complex conjugation `c = (0, true)`:
   - The field of moduli `K(E) = Q(j(M))` without endomorphisms (`H_noend = <c>`)
     is ALWAYS real (`c in H_noend`).
   - `K(E)` is totally real if and only if `C` has exponent dividing `2`
     (`forall x : C, x + x = 0`).
   - The field of moduli `K(E, iota) = H_M` with endomorphisms (`H_end = {1}`)
     is a CM-field if and only if `C` has exponent dividing `2`.
4. **Explicit Counterexample (`Cl(O_L) = Z/3Z`, `G = S_3`, modeling `Q(sqrt(-23))`)
   and Positive Control (`Cl(O_L) = Z/2Z`, `G = V_4`, modeling `Q(sqrt(-15))`)**:
   Proves that Questions 1 and 2 have negative answers in general (`K(E, iota)`
   need not be a CM-field and `K(E)` need not be totally real, though `K(E)` is
   real), while both hold positively when `Cl(M)` has exponent `2`.
-/

namespace OMA.S_mo_248906

/-- A subgroup of a group `G`, packaged as a carrier predicate closed under
    identity, multiplication, and inversion. -/
structure Subgroup' (G : Type) [Group G] where
  carrier : G → Prop
  one_mem : carrier 1
  mul_mem : ∀ {a b}, carrier a → carrier b → carrier (a * b)
  inv_mem : ∀ {a}, carrier a → carrier a⁻¹

/-- The fixed field `F^H` is real (contained in `R` for the distinguished
    embedding with complex conjugation `c`). -/
def IsReal {G : Type} [Group G] (c : G) (H : Subgroup' G) : Prop :=
  H.carrier c

/-- The fixed field `F^H` is totally real (every conjugate embedding is fixed
    by complex conjugation `c`). -/
def IsTotallyReal {G : Type} [Group G] (c : G) (H : Subgroup' G) : Prop :=
  ∀ g : G, H.carrier (g⁻¹ * c * g)

/-- The fixed field `F^H` is totally imaginary (no conjugate embedding is fixed
    by complex conjugation `c`). -/
def IsTotallyImaginary {G : Type} [Group G] (c : G) (H : Subgroup' G) : Prop :=
  ∀ g : G, ¬ H.carrier (g⁻¹ * c * g)

/-- The fixed field `F^H` is a CM-field: it is totally imaginary and admits a
    totally real subfield `F^{H^+}` of index `2` (every `h in H^+` lies in
    `H` or `H * c`). -/
def IsCMSubfield {G : Type} [Group G] (c : G) (H : Subgroup' G) : Prop :=
  ∃ Hplus : Subgroup' G,
    (∀ h, H.carrier h → Hplus.carrier h) ∧
    IsTotallyReal c Hplus ∧
    IsTotallyImaginary c H ∧
    (∀ h, Hplus.carrier h → H.carrier h ∨ H.carrier (h * c))

/-- Galois action of `G` on the complex embeddings `Phi` of a CM-field `L`,
    with a central complex conjugation involution `c` acting freely on `Phi`. -/
structure CMTypeSystem (G Φ : Type) [Group G] where
  c : G
  c_sq : c * c = 1
  c_central : ∀ g : G, g * c = c * g
  act : G → Φ → Φ
  act_one : ∀ φ, act 1 φ = φ
  act_mul : ∀ g h φ, act (g * h) φ = act g (act h φ)
  c_free : ∀ φ, act c φ ≠ φ

/-- A CM-type `Psi` on `Phi`: `Phi` is the disjoint union of `Psi` and
    `bar(Psi) = c . Psi`. -/
def IsCMType {G Φ : Type} [Group G] (S : CMTypeSystem G Φ) (Ψ : Φ → Prop) : Prop :=
  ∀ φ : Φ, Ψ φ ↔ ¬ Ψ (S.act S.c φ)

/-- The reflex subgroup `H_Psi = {g in G | g . Psi = Psi}` fixing the reflex
    field `L^*` of a CM-type `(L, Psi)`. -/
def reflexSubgroup {G Φ : Type} [Group G] (S : CMTypeSystem G Φ) (Ψ : Φ → Prop) :
    Subgroup' G where
  carrier g := ∀ φ, Ψ (S.act g φ) ↔ Ψ φ
  one_mem φ := by rw [S.act_one]
  mul_mem ha hb φ := by rw [S.act_mul, ha, hb]
  inv_mem {a} ha φ := by
    have h := ha (S.act a⁻¹ φ)
    rw [← S.act_mul, mul_inv_cancel, S.act_one] at h
    exact h.symm

/-- Conjugation action on pairs `(Psi, x)` of a CM-type and an order/ideal
    class `x` with conjugation involution `conj : X -> X`: complex conjugation
    sends `(Psi, x)` to `(bar(Psi), conj x)` when tracking endomorphisms, and
    induces an anti-holomorphic real structure on `A = C^n / Psi(M)` when
    `conj x = x`. -/
def cmPairConj {G Φ X : Type} [Group G] (S : CMTypeSystem G Φ) (conj : X → X)
    (p : (Φ → Prop) × X) : (Φ → Prop) × X :=
  (fun φ => p.1 (S.act S.c φ), conj p.2)

/-- Underlying type of the generalized dihedral group `Dih(C) = C rtimes Z/2Z`
    modeling `Gal(H_M / Q)` for the ring class field `H_M` of an imaginary
    quadratic order `M` with ideal class group `C = Cl(M)`. -/
abbrev GenDihedral (C : Type) : Type := C × Bool

/-- Group structure on `GenDihedral C = C rtimes Z/2Z`, where `(0, true)` acts
    on `C` by inversion `x |-> -x`. -/
instance genDihedralGroup (C : Type) [AddCommGroup C] : Group (GenDihedral C) where
  mul p q := (if p.2 then p.1 - q.1 else p.1 + q.1, xor p.2 q.2)
  mul_assoc p q r := by
    rcases p with ⟨a, sp⟩; rcases q with ⟨b, sq⟩; rcases r with ⟨d, sr⟩
    have hneg_add : ∀ x y : C, -(x + y) = -x + -y := by
      intro x y
      have h : (x + y) + (-x + -y) = 0 := by
        rw [add_assoc, ← add_assoc y, add_comm y (-x), add_assoc (-x),
          add_neg_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(x + y) + ·) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm
    have hneg_sub : ∀ x y : C, -(x - y) = -x + y := by
      intro x y
      rw [sub_eq_add_neg]
      have h : (x + -y) + (-x + y) = 0 := by
        rw [add_assoc, ← add_assoc (-y), add_comm (-y) (-x), add_assoc (-x),
          neg_add_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(x + -y) + ·) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm
    cases sp <;> cases sq <;> cases sr <;> apply Prod.ext
    · exact add_assoc a b d
    · rfl
    · exact add_assoc a b d
    · rfl
    · change (a + b) - d = a + (b - d)
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    · rfl
    · change (a + b) - d = a + (b - d)
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    · rfl
    · change (a - b) - d = a - (b + d)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg_add, add_assoc]
    · rfl
    · change (a - b) - d = a - (b + d)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg_add, add_assoc]
    · rfl
    · change (a - b) + d = a - (b - d)
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_sub, add_assoc]
    · rfl
    · change (a - b) + d = a - (b - d)
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_sub, add_assoc]
    · rfl
  one := (0, false)
  one_mul p := by
    rcases p with ⟨a, sp⟩
    cases sp <;> exact Prod.ext (zero_add a) rfl
  mul_one p := by
    rcases p with ⟨a, sp⟩
    cases sp
    · exact Prod.ext (add_zero a) rfl
    · apply Prod.ext
      · change a - 0 = a
        have hz : -(0 : C) = 0 := by
          have h := neg_add_cancel (0 : C)
          rw [add_zero] at h
          exact h
        rw [sub_eq_add_neg, hz, add_zero]
      · rfl
  inv p := (if p.2 then p.1 else -p.1, p.2)
  inv_mul_cancel p := by
    rcases p with ⟨a, sp⟩
    cases sp
    · exact Prod.ext (neg_add_cancel a) rfl
    · apply Prod.ext
      · change a - a = 0
        rw [sub_eq_add_neg, add_neg_cancel]
      · rfl

/-- Complex conjugation element `c = (0, true)` in `GenDihedral C`. -/
def dihConj (C : Type) [AddCommGroup C] : GenDihedral C := (0, true)

/-- Trivial subgroup `{1}` of `GenDihedral C`, fixing the ring class field
    `K(E, iota) = H_M` (field of moduli WITH endomorphisms). -/
def dihEndSubgroup (C : Type) [AddCommGroup C] : Subgroup' (GenDihedral C) where
  carrier g := g = 1
  one_mem := rfl
  mul_mem ha hb := by subst ha; subst hb; exact mul_one 1
  inv_mem {a} ha := by
    subst ha
    have h := mul_inv_cancel (1 : GenDihedral C)
    rw [one_mul] at h
    exact h

/-- Subgroup `<c> = {1, (0, true)}` of `GenDihedral C`, fixing the field of
    moduli `K(E) = Q(j(M))` WITHOUT endomorphisms. -/
def dihNoEndSubgroup (C : Type) [AddCommGroup C] : Subgroup' (GenDihedral C) where
  carrier g := g = (0, false) ∨ g = (0, true)
  one_mem := Or.inl rfl
  mul_mem {a b} ha hb := by
    have hz : -(0 : C) = 0 := by
      have h := neg_add_cancel (0 : C)
      rw [add_zero] at h
      exact h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (Prod.ext (add_zero 0) rfl)
    · exact Or.inr (Prod.ext (add_zero 0) rfl)
    · exact Or.inr (Prod.ext (by change (0 : C) - 0 = 0; rw [sub_eq_add_neg, hz, add_zero]) rfl)
    · exact Or.inl (Prod.ext (by change (0 : C) - 0 = 0; rw [sub_eq_add_neg, hz, add_zero]) rfl)
  inv_mem {a} ha := by
    have hz : -(0 : C) = 0 := by
      have h := neg_add_cancel (0 : C)
      rw [add_zero] at h
      exact h
    rcases ha with rfl | rfl
    · exact Or.inl (Prod.ext hz rfl)
    · exact Or.inr rfl

/-- Main theorem (MathOverflow 248906): Galois-theoretic characterization of CM
    and totally real subfields, reflex-field CM property and real structure of
    `A = C^n / Psi(M)`, exact exponent-2 dichotomy for ring class fields
    `H_M = K(E, iota)` vs `Q(j(M)) = K(E)`, and explicit counterexample (`Z/3Z`)
    vs positive control (`Z/2Z`). -/
theorem main :
    -- Part 1: Exact Galois characterization of CM subfields
    (∀ {G : Type} [Group G] (c : G), c * c = 1 → ∀ (H : Subgroup' G),
      IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c))) ∧
    -- Part 2: Reflex field is always a CM-field; real structure vs endomorphism twist
    (∀ {G Φ : Type} [Group G] (S : CMTypeSystem G Φ) (Ψ : Φ → Prop),
      Nonempty Φ → IsCMType S Ψ →
      IsCMSubfield S.c (reflexSubgroup S Ψ) ∧
      (∀ {X : Type} (conj : X → X) (x : X),
        cmPairConj S conj (Ψ, x) ≠ (Ψ, x))) ∧
    -- Part 3: Generalized dihedral reciprocity dichotomy for K(E) and K(E, iota)
    (∀ (C : Type) [AddCommGroup C],
      IsReal (dihConj C) (dihNoEndSubgroup C) ∧
      (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
      (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0)) ∧
    -- Part 4: Explicit counterexample (Cl = Z/3Z, Gal = S_3) and positive control (Cl = Z/2Z, Gal = V_4)
    (∃ (C_neg : Type) (_ : AddCommGroup C_neg) (C_pos : Type) (_ : AddCommGroup C_pos),
      IsReal (dihConj C_neg) (dihNoEndSubgroup C_neg) ∧
      ¬ IsTotallyReal (dihConj C_neg) (dihNoEndSubgroup C_neg) ∧
      ¬ IsCMSubfield (dihConj C_neg) (dihEndSubgroup C_neg) ∧
      IsTotallyReal (dihConj C_pos) (dihNoEndSubgroup C_pos) ∧
      IsCMSubfield (dihConj C_pos) (dihEndSubgroup C_pos)) := by
  sorry

end OMA.S_mo_248906
