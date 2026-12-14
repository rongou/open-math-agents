import Mathlib.Data.Nat.Basic

/-!
# MO 281762: Blow-up, strict transform, and Gysin map

Let `X` be a non-singular projective variety, `Y ⊂ X` a non-singular projective subvariety,
`π : W → X` the blow-up of `X` along `Y`, and `Y₁ ⊂ W` a non-singular codimension-1 subvariety
intersecting the exceptional divisor `E` properly such that `π : Y₁ → π(Y₁)` is an isomorphism.
With `j₁ : Y₁ ↪ W` and `j₂ : π(Y₁) ↪ X`, the question asks whether the Gysin pushforward
`j₁* : H²(Y₁) → H⁴(W)` equals the composite
`H²(Y₁) ≅ H²(π(Y₁)) --(j₂*)--> H⁴(X) --(π*)--> H⁴(W)`.

The answer is **NO**:
1. **General excess-intersection obstruction**: In any graded even-cohomology blow-up system
   with strict transform class `π*[Z] = [Y₁] + m [E]` in `H²(W)` and injective blow-up
   decomposition `π* + j_E* ∘ p_E* : H⁴(X) ⊕ H²(Y) ↪ H⁴(W)`, for every `β ∈ H²(X)`,
   `π*(j₂*(j₂* β)) = j₁*(π₁*(j₂* β)) + j_E*(p_E*(m · i_Y* β))`.
   Hence whenever `m · i_Y* β ≠ 0` in `H²(Y)`, the two maps `H²(Y₁) → H⁴(W)` differ on `π₁*(j₂* β)`.
2. **Concrete projective realization (`Bl_L(ℙ³)`)**: Over any field `k`, for `X = ℙ³_k`,
   the line `L = {x₂ = x₃ = 0} ⊂ ℙ³_k`, the hyperplane `H = {x₃ = 0} ⊃ L`, the concrete blow-up
   `W = Bl_L(ℙ³_k) = {([x₀:x₁:x₂:x₃], [u₀:u₁]) ∈ ℙ³_k × ℙ¹_k | x₂ u₁ = x₃ u₀}`, and the strict
   transform `Y₁ = {([x₀:x₁:x₂:0], [1:0])}`, all geometric hypotheses hold: `π` is a bijection
   outside `E = L × ℙ¹_k`, `π|_{Y₁} : Y₁ → H` is a bijection, `Y₁` meets `E` properly
   (`Y₁ ∩ E` is nonempty and strictly contained in `E`), and `π⁻¹(H) = Y₁ ∪ E`.
3. **Explicit integral cohomology refutation**: The exact integral cohomology rings
   `H^{2*}(ℙ³; ℤ)`, `H^{2*}(L; ℤ)`, `H^{2*}(H; ℤ)`, `H^{2*}(E; ℤ)`, `H^{2*}(Bl_L(ℙ³); ℤ)`,
   and `H^{2*}(Y₁; ℤ)` form a `BlowUpCohomologyData` with multiplicity `m = 1` in which
   `j₁*(α) ≠ π*(j₂*((π₁*)⁻¹(α)))` on the hyperplane generator `α ∈ H²(Y₁)`.
-/

namespace OMA.S_mo_281762

/-- A field `k` for constructing concrete projective varieties `ℙⁿ_k` and `Bl_L(ℙ³_k)`. -/
structure BaseField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- Nonzero homogeneous coordinate vectors in `k^{n+1}`. -/
def NonzeroVec (k : BaseField) (n : Nat) : Type :=
  { v : Fin (n + 1) → k.carrier // ∃ i, v i ≠ k.zero }

/-- Projective equivalence relation on nonzero `(n+1)`-tuples over `k`. -/
def projSetoid (k : BaseField) (n : Nat) : Setoid (NonzeroVec k n) where
  r v w := ∃ c : k.carrier, c ≠ k.zero ∧ ∀ i, w.1 i = k.mul c (v.1 i)
  iseqv := {
    refl := fun v => ⟨k.one, fun h => k.zero_ne_one h.symm, fun i => (k.one_mul (v.1 i)).symm⟩
    symm := fun {v w} ⟨c, hc, hvw⟩ =>
      ⟨k.inv c, fun h0 => by
        have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
          have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
            rw [← k.left_distrib, k.zero_add]
          have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
          rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
          exact h1
        have h1 := k.mul_inv_cancel c hc
        rw [h0, hmz] at h1
        exact k.zero_ne_one h1,
      fun i => by
        rw [hvw i, ← k.mul_assoc, k.mul_comm (k.inv c) c, k.mul_inv_cancel c hc, k.one_mul]⟩
    trans := fun {u v w} ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ =>
      ⟨k.mul c₂ c₁, fun hab => by
        have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
          have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
            rw [← k.left_distrib, k.zero_add]
          have h' := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
          rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h'
          exact h'
        have hm := congrArg (k.mul (k.inv c₂)) hab
        rw [← k.mul_assoc, k.mul_comm (k.inv c₂) c₂, k.mul_inv_cancel c₂ hc₂, k.one_mul, hmz] at hm
        exact hc₁ hm,
      fun i => by
        rw [h2 i, h1 i, ← k.mul_assoc]⟩
  }

/-- Projective `n`-space `ℙⁿ_k` over a field `k`. -/
def ProjSpace (k : BaseField) (n : Nat) : Type :=
  Quotient (projSetoid k n)

/-- The smooth line `L = {x₂ = x₃ = 0} ⊂ ℙ³_k`. -/
def lineP3 (k : BaseField) : ProjSpace k 3 → Prop :=
  Quotient.lift (s := projSetoid k 3)
    (fun x => x.1 ⟨2, by decide⟩ = k.zero ∧ x.1 ⟨3, by decide⟩ = k.zero)
    (fun _ _ ⟨c, hc, h⟩ => by
      have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
        have h0 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
          rw [← k.left_distrib, k.zero_add]
        have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h0
        rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
        exact h1
      exact propext ⟨
        fun ⟨h2, h3⟩ => ⟨by rw [h ⟨2, by decide⟩, h2, hmz],
                         by rw [h ⟨3, by decide⟩, h3, hmz]⟩,
        fun ⟨h2, h3⟩ => ⟨by
          have h2' := h ⟨2, by decide⟩
          rw [h2] at h2'
          have hmul := congrArg (k.mul (k.inv c)) h2'.symm
          rw [← k.mul_assoc, k.mul_comm (k.inv c) c, k.mul_inv_cancel c hc, k.one_mul, hmz] at hmul
          exact hmul,
          by
          have h3' := h ⟨3, by decide⟩
          rw [h3] at h3'
          have hmul := congrArg (k.mul (k.inv c)) h3'.symm
          rw [← k.mul_assoc, k.mul_comm (k.inv c) c, k.mul_inv_cancel c hc, k.one_mul, hmz] at hmul
          exact hmul⟩⟩)

/-- The smooth hyperplane `H = {x₃ = 0} ⊂ ℙ³_k` containing the line `L`. -/
def hyperplaneP3 (k : BaseField) : ProjSpace k 3 → Prop :=
  Quotient.lift (s := projSetoid k 3)
    (fun x => x.1 ⟨3, by decide⟩ = k.zero)
    (fun _ _ ⟨c, hc, h⟩ => by
      have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
        have h0 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
          rw [← k.left_distrib, k.zero_add]
        have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h0
        rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
        exact h1
      exact propext ⟨
        fun h3 => by rw [h ⟨3, by decide⟩, h3, hmz],
        fun h3 => by
          have h3' := h ⟨3, by decide⟩
          rw [h3] at h3'
          have hmul := congrArg (k.mul (k.inv c)) h3'.symm
          rw [← k.mul_assoc, k.mul_comm (k.inv c) c, k.mul_inv_cancel c hc, k.one_mul, hmz] at hmul
          exact hmul⟩)

/-- The bilinear incidence equation `x₂ u₁ = x₃ u₀` defining `Bl_L(ℙ³_k) ⊂ ℙ³_k × ℙ¹_k`. -/
def blowUpEq (k : BaseField) : ProjSpace k 3 → ProjSpace k 1 → Prop :=
  Quotient.lift₂ (s₁ := projSetoid k 3) (s₂ := projSetoid k 1)
    (fun x u => k.mul (x.1 ⟨2, by decide⟩) (u.1 ⟨1, by decide⟩) =
                k.mul (x.1 ⟨3, by decide⟩) (u.1 ⟨0, by decide⟩))
    (fun _ _ _ _ ⟨cx, hcx, hx⟩ ⟨cu, hcu, hu⟩ => by
      have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
        have h0 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
          rw [← k.left_distrib, k.zero_add]
        have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h0
        rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
        exact h1
      have rearr : ∀ a b : k.carrier,
          k.mul (k.mul cx a) (k.mul cu b) = k.mul (k.mul cx cu) (k.mul a b) := fun a b => by
        rw [k.mul_assoc, ← k.mul_assoc a cu b, k.mul_comm a cu, k.mul_assoc cu a b, ← k.mul_assoc]
      exact propext ⟨
        fun heq => by
          rw [hx ⟨2, by decide⟩, hu ⟨1, by decide⟩, hx ⟨3, by decide⟩, hu ⟨0, by decide⟩,
              rearr, rearr, heq],
        fun heq => by
          rw [hx ⟨2, by decide⟩, hu ⟨1, by decide⟩, hx ⟨3, by decide⟩, hu ⟨0, by decide⟩,
              rearr, rearr] at heq
          have hc : k.mul cx cu ≠ k.zero := fun hab => by
            have hm := congrArg (k.mul (k.inv cx)) hab
            rw [← k.mul_assoc, k.mul_comm (k.inv cx) cx, k.mul_inv_cancel cx hcx, k.one_mul, hmz] at hm
            exact hcu hm
          have hcancel := congrArg (k.mul (k.inv (k.mul cx cu))) heq
          have hl : ∀ z, k.mul (k.inv (k.mul cx cu)) (k.mul (k.mul cx cu) z) = z := fun z => by
            rw [← k.mul_assoc, k.mul_comm (k.inv (k.mul cx cu)) (k.mul cx cu),
                k.mul_inv_cancel _ hc, k.one_mul]
          rw [hl, hl] at hcancel
          exact hcancel⟩)

/-- The concrete blow-up `W = Bl_L(ℙ³_k) ⊂ ℙ³_k × ℙ¹_k` of `ℙ³_k` along the line `L`. -/
def BlowUpP3Line (k : BaseField) : Type :=
  { p : ProjSpace k 3 × ProjSpace k 1 // blowUpEq k p.1 p.2 }

/-- The blow-up projection `π : Bl_L(ℙ³_k) → ℙ³_k`. -/
def blowUpProj (k : BaseField) (p : BlowUpP3Line k) : ProjSpace k 3 :=
  p.1.1

/-- The exceptional divisor `E = π⁻¹(L) ⊂ Bl_L(ℙ³_k)`. -/
def excDivisor (k : BaseField) (p : BlowUpP3Line k) : Prop :=
  lineP3 k p.1.1

/-- The strict transform `Y₁ = H̃ = {([x₀:x₁:x₂:0], [1:0])} ⊂ Bl_L(ℙ³_k)` of `H`. -/
def strictTransformH (k : BaseField) (p : BlowUpP3Line k) : Prop :=
  hyperplaneP3 k p.1.1 ∧
    Quotient.lift (s := projSetoid k 1)
      (fun u => u.1 ⟨1, by decide⟩ = k.zero)
      (fun _ _ ⟨c, hc, h⟩ => by
        have hmz : ∀ a, k.mul a k.zero = k.zero := fun a => by
          have h0 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
            rw [← k.left_distrib, k.zero_add]
          have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h0
          rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
          exact h1
        exact propext ⟨
          fun h1 => by rw [h ⟨1, by decide⟩, h1, hmz],
          fun h1 => by
            have h1' := h ⟨1, by decide⟩
            rw [h1] at h1'
            have hmul := congrArg (k.mul (k.inv c)) h1'.symm
            rw [← k.mul_assoc, k.mul_comm (k.inv c) c, k.mul_inv_cancel c hc, k.one_mul, hmz] at hmul
            exact hmul⟩)
      p.1.2

/-- A graded commutative even-degree cohomology ring `H^{2*}(X)` (indexed by `k : Nat` for `H^{2k}`). -/
structure EvenCohomRing where
  H : Nat → Type
  zero : ∀ k, H k
  add : ∀ k, H k → H k → H k
  neg : ∀ k, H k → H k
  one : H 0
  cup : ∀ {i j}, H i → H j → H (i + j)
  add_assoc : ∀ k (a b c : H k), add k (add k a b) c = add k a (add k b c)
  zero_add : ∀ k (a : H k), add k (zero k) a = a
  add_comm : ∀ k (a b : H k), add k a b = add k b a
  add_left_neg : ∀ k (a : H k), add k (neg k a) a = zero k
  cup_one : ∀ {k} (a : H k), cup a one = a
  cup_add_right : ∀ {i j} (a : H i) (b c : H j),
    cup a (add j b c) = add (i + j) (cup a b) (cup a c)

/-- Scalar multiplication by a natural number `n` in degree `2k` of an `EvenCohomRing`. -/
def nsmulCohom (A : EvenCohomRing) (k : Nat) : Nat → A.H k → A.H k
  | 0, _ => A.zero k
  | n + 1, x => A.add k (nsmulCohom A k n x) x

/-- A degree-preserving graded ring homomorphism `f* : H^{2*}(B) → H^{2*}(A)`. -/
structure GradedRingHom (B A : EvenCohomRing) where
  map : ∀ k, B.H k → A.H k
  map_zero : ∀ k, map k (B.zero k) = A.zero k
  map_add : ∀ k (x y : B.H k), map k (B.add k x y) = A.add k (map k x) (map k y)
  map_one : map 0 B.one = A.one
  map_cup : ∀ {i j} (x : B.H i) (y : B.H j),
    map (i + j) (B.cup x y) = A.cup (map i x) (map j y)

/-- A closed immersion's pullback `j* : H^{2*}(B) → H^{2*}(A)` together with its codimension-1
    Gysin pushforward `j* : H^{2k}(A) → H^{2k+2}(B)` satisfying the projection formula. -/
structure GysinMap (A B : EvenCohomRing) where
  pull : GradedRingHom B A
  push : ∀ {k}, A.H k → B.H (k + 1)
  push_zero : ∀ {k}, push (A.zero k) = B.zero (k + 1)
  push_add : ∀ {k} (x y : A.H k), push (A.add k x y) = B.add (k + 1) (push x) (push y)
  proj_formula : ∀ {i j} (b : B.H i) (a : A.H j),
    push (A.cup (pull.map i b) a) = B.cup b (push a)

/-- Cohomological blow-up diagram for `π : W = Bl_Y(X) → X` with exceptional divisor `E → Y`,
    a smooth codimension-1 subvariety `Y₁ ⊂ W` isomorphic via `π₁ : Y₁ ≅ Z = π(Y₁) ⊂ X`,
    strict transform relation `π*[Z] = [Y₁] + m [E]` in `H²(W)`, and injective blow-up
    decomposition `π* + j_E* ∘ p_E* : H⁴(X) ⊕ H²(Y) ↪ H⁴(W)` (Voisin Thm. 7.31 / Fulton 6.7). -/
structure BlowUpCohomologyData where
  HX : EvenCohomRing
  HY : EvenCohomRing
  HZ : EvenCohomRing
  HW : EvenCohomRing
  HE : EvenCohomRing
  HY1 : EvenCohomRing
  pi_pull : GradedRingHom HX HW
  iY_pull : GradedRingHom HX HY
  pE_pull : GradedRingHom HY HE
  pi1_pull : GradedRingHom HZ HY1
  pi1_pull_inv : GradedRingHom HY1 HZ
  pi1_left_inv : ∀ k (x : HZ.H k), pi1_pull_inv.map k (pi1_pull.map k x) = x
  pi1_right_inv : ∀ k (y : HY1.H k), pi1_pull.map k (pi1_pull_inv.map k y) = y
  j1 : GysinMap HY1 HW
  j2 : GysinMap HZ HX
  jE : GysinMap HE HW
  sq_strict : ∀ k (x : HX.H k), j1.pull.map k (pi_pull.map k x) = pi1_pull.map k (j2.pull.map k x)
  sq_exc : ∀ k (x : HX.H k), jE.pull.map k (pi_pull.map k x) = pE_pull.map k (iY_pull.map k x)
  mult : Nat
  strict_transform_class :
    pi_pull.map 1 (j2.push HZ.one) =
      HW.add 1 (j1.push HY1.one) (nsmulCohom HW 1 mult (jE.push HE.one))
  blowup_h4_inj : ∀ (a₁ a₂ : HX.H 2) (b₁ b₂ : HY.H 1),
    HW.add 2 (pi_pull.map 2 a₁) (jE.push (pE_pull.map 1 b₁)) =
      HW.add 2 (pi_pull.map 2 a₂) (jE.push (pE_pull.map 1 b₂)) →
    a₁ = a₂ ∧ b₁ = b₂

/-- Main theorem (MO 281762):
    The Gysin map `j₁* : H²(Y₁) → H⁴(W)` does **not** in general agree with
    `π* ∘ j₂* ∘ (π₁*)⁻¹ : H²(Y₁) → H⁴(W)`.
    1. **General excess-intersection formula & obstruction**: In any `BlowUpCohomologyData`,
       for every `β ∈ H²(X)`, `π*(j₂*(j₂* β)) = j₁*(π₁*(j₂* β)) + j_E*(p_E*(m · i_Y* β))`;
       consequently, whenever `m · i_Y* β ≠ 0` in `H²(Y)`, the two maps disagree on `π₁*(j₂* β)`.
    2. **Concrete projective geometry of `Bl_L(ℙ³_k)`**: Over every field `k`, the blow-up
       `π : Bl_L(ℙ³_k) → ℙ³_k` along the line `L = {x₂ = x₃ = 0}` and the strict transform
       `Y₁ = H̃` of the hyperplane `H = {x₃ = 0}` satisfy all geometric hypotheses of the question:
       `π` is bijective outside `E`, `π|_{Y₁} : Y₁ → H` is bijective, `Y₁` meets `E` properly
       (`Y₁ ∩ E` is nonempty and strictly contained in `E`), and `π⁻¹(H) = Y₁ ∪ E`.
    3. **Explicit integral cohomology counterexample**: There exists a `BlowUpCohomologyData`
       with multiplicity `m = 1` (realizing `H^{2*}(Bl_L(ℙ³); ℤ)`) and `α ∈ H²(Y₁)` such that
       `j₁*(α) ≠ π*(j₂*((π₁*)⁻¹(α)))`. -/
theorem main :
    (∀ (D : BlowUpCohomologyData) (β : D.HX.H 1),
      D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)) =
        D.HW.add 2
          (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))
          (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)))) ∧
      (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β) ≠ D.HY.zero 1 →
        D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)) ≠
          D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))))) ∧
    (∀ k : BaseField,
      (∀ p₁ p₂ : BlowUpP3Line k, ¬ excDivisor k p₁ → ¬ excDivisor k p₂ →
        blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
      (∀ x : ProjSpace k 3, ¬ lineP3 k x → ∃ p : BlowUpP3Line k, ¬ excDivisor k p ∧ blowUpProj k p = x) ∧
      (∀ p₁ p₂ : BlowUpP3Line k, strictTransformH k p₁ → strictTransformH k p₂ →
        blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
      (∀ x : ProjSpace k 3, hyperplaneP3 k x → ∃ p : BlowUpP3Line k, strictTransformH k p ∧ blowUpProj k p = x) ∧
      (∃ p : BlowUpP3Line k, strictTransformH k p ∧ excDivisor k p) ∧
      (∃ p : BlowUpP3Line k, excDivisor k p ∧ ¬ strictTransformH k p) ∧
      (∀ p : BlowUpP3Line k, hyperplaneP3 k (blowUpProj k p) ↔ strictTransformH k p ∨ excDivisor k p)) ∧
    (∃ (D : BlowUpCohomologyData) (α : D.HY1.H 1),
      D.mult = 1 ∧
      D.j1.push α ≠ D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 α))) := by
  sorry

end OMA.S_mo_281762
