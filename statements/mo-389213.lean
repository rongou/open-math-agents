import Mathlib.Init

namespace OMA.S_mo_389213

/-!
# Cohomology of a Finite Birational Morphism (MO-389213)

Let `f : Y → X` be a finite birational morphism of complex projective varieties with `Y`
non-singular, and let `Z ⊂ X` be the closed locus over which `f` is not an isomorphism, with
conductor preimage `E = f^{-1}(Z) ⊂ Y` and induced finite map `g = f|_E : E → Z`.

Because `f` is finite (`R^p f_* ℚ_Y = 0` for `p > 0`), the short exact sequence of sheaves
`0 → ℚ_X → f_* ℚ_Y → Q → 0` (with `Q` supported on `Z`) yields the long exact sequence
`H^q(X) → H^q(Y) → H^q(X, Q) → H^{q+1}(X) → H^{q+1}(Y)`,
and the conductor Cartesian square `(E → Z, Y → X)` yields the Mayer-Vietoris exact sequence
`H^q(X) → H^q(Y) ⊕ H^q(Z) → H^q(E) → H^{q+1}(X)`.

We formalize:
1. **Exact cokernel identification and vanishing criteria from the long exact sequence
   (`part1_les_cokernel_characterization`)**:
   - **(1A)** The canonical map `coker(f^*_q) = H^q(Y) / im(f^*_q) → ker(δ_q) ⊆ H^q(X, Q)`
     is a bijective homomorphism of abelian groups.
   - **(1B)** `f^*_q : H^q(X) → H^q(Y)` is surjective (vanishing cokernel) if and only if
     the connecting homomorphism `δ_q : H^q(X, Q) → H^{q+1}(X)` is injective.
   - **(1C)** In particular, whenever `H^q(X, Q) = 0` (e.g. `q > 2 dim Z`, isolated
     singularities in degrees `q ≥ 1`, or a universal homeomorphism), `f^*_q` is surjective.
2. **Exact Mayer-Vietoris descent criterion (`part2_mayer_vietoris_descent_criterion`)**:
   In the conductor Mayer-Vietoris exact sequence, `f^*_q : H^q(X) → H^q(Y)` is surjective
   if and only if `im(j^*_q : H^q(Y) → H^q(E)) ⊆ im(g^*_q : H^q(Z) → H^q(E))`. In particular,
   if `g^*_q : H^q(Z) → H^q(E)` is surjective (or `H^q(E) = 0`), then `coker(f^*_q) = 0`.
3. **Concrete vanishing and non-vanishing witnesses
   (`part3_concrete_vanishing_and_nonvanishing_witnesses`)**:
   - **(3A)** Nodal-curve normalization witness (`dim Z = 0`, `H^0(X, Q) = ℤ ↪ H^1(X) = ℤ`):
     exact LES with vanishing cokernel in degree `0` (`f^*_0` surjective) and nonzero `H^0(X, Q)`.
   - **(3B)** Curve-gluing witness (`dim Z = 1`, `H^1(Y) = ℤ → H^1(E) = ℤ`, `H^1(Z) = 0`):
     exact Mayer-Vietoris sequence with strictly non-vanishing cokernel (`f^*_1` not surjective).
-/

/-! ## Abelian Groups, Homomorphisms, Kernels, and Cokernels -/

structure AbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  add_assoc : ∀ x y z : car, add (add x y) z = add x (add y z)
  zero_add : ∀ x : car, add zero x = x
  add_zero : ∀ x : car, add x zero = x
  add_comm : ∀ x y : car, add x y = add y x
  add_left_neg : ∀ x : car, add (neg x) x = zero

structure AbHom (G H : AbGrp) where
  fn : G.car → H.car
  map_zero : fn G.zero = H.zero
  map_add : ∀ x y : G.car, fn (G.add x y) = H.add (fn x) (fn y)

def subAb (G : AbGrp) (x y : G.car) : G.car :=
  G.add x (G.neg y)

def IsSubsingletonAb (G : AbGrp) : Prop :=
  ∀ x : G.car, x = G.zero

def IsInjectiveAb {G H : AbGrp} (f : AbHom G H) : Prop :=
  ∀ x y : G.car, f.fn x = f.fn y → x = y

def IsSurjectiveAb {G H : AbGrp} (f : AbHom G H) : Prop :=
  ∀ y : H.car, ∃ x : G.car, f.fn x = y

def KerSub {G H : AbGrp} (f : AbHom G H) : Type :=
  { x : G.car // f.fn x = H.zero }

def InIm {G H : AbGrp} (f : AbHom G H) (y : H.car) : Prop :=
  ∃ x : G.car, f.fn x = y

def CokerRel {G H : AbGrp} (f : AbHom G H) (y1 y2 : H.car) : Prop :=
  InIm f (subAb H y1 y2)

def Coker {G H : AbGrp} (f : AbHom G H) : Type :=
  Quot (CokerRel f)

/-! ## Exact Sequences of Cohomology Groups -/

/-- The 4-term exact segment `HXq → HYq → HQq → HXq1` from `0 → Q_X → f_* Q_Y → Q → 0`. -/
structure FiniteBirationalLES where
  HXq : AbGrp
  HYq : AbGrp
  HQq : AbGrp
  HXq1 : AbGrp
  fPull : AbHom HXq HYq
  alpha : AbHom HYq HQq
  delta : AbHom HQq HXq1
  -- Exactness at HYq: im(fPull) = ker(alpha)
  exact_Y_comp : ∀ x : HXq.car, alpha.fn (fPull.fn x) = HQq.zero
  exact_Y_ker : ∀ y : HYq.car, alpha.fn y = HQq.zero → ∃ x : HXq.car, fPull.fn x = y
  -- Exactness at HQq: im(alpha) = ker(delta)
  exact_Q_comp : ∀ y : HYq.car, delta.fn (alpha.fn y) = HXq1.zero
  exact_Q_ker : ∀ q : HQq.car, delta.fn q = HXq1.zero → ∃ y : HYq.car, alpha.fn y = q

/-- The Mayer-Vietoris exact segment `HXq → HYq ⊕ HZq → HEq` of the conductor square. -/
structure ConductorMV where
  HXq : AbGrp
  HYq : AbGrp
  HZq : AbGrp
  HEq : AbGrp
  fPull : AbHom HXq HYq
  iPull : AbHom HXq HZq
  jPull : AbHom HYq HEq
  gPull : AbHom HZq HEq
  -- Complex condition: j^* ∘ f^* = g^* ∘ i^*
  sq_comm : ∀ x : HXq.car, jPull.fn (fPull.fn x) = gPull.fn (iPull.fn x)
  -- Exactness at HYq ⊕ HZq: j^*(y) = g^*(z) implies ∃ x, f^*(x) = y ∧ i^*(x) = z
  exact_YZ : ∀ (y : HYq.car) (z : HZq.car),
    jPull.fn y = gPull.fn z → ∃ x : HXq.car, fPull.fn x = y ∧ iPull.fn x = z

/-! ## Main Theorem Statement -/

def part1_les_cokernel_characterization : Prop :=
  -- (1A) Canonical bijective map coker(fPull) → ker(delta)
  (∀ L : FiniteBirationalLES,
    ∃ φ : Coker L.fPull → KerSub L.delta,
      (∀ y : L.HYq.car, (φ (Quot.mk (CokerRel L.fPull) y)).1 = L.alpha.fn y) ∧
      (∀ c1 c2 : Coker L.fPull, φ c1 = φ c2 → c1 = c2) ∧
      (∀ k : KerSub L.delta, ∃ c : Coker L.fPull, φ c = k)) ∧
  -- (1B) Exact vanishing criterion: fPull is surjective iff delta is injective
  (∀ L : FiniteBirationalLES,
    IsSurjectiveAb L.fPull ↔ IsInjectiveAb L.delta) ∧
  -- (1C) Support/dimension vanishing: HQq = 0 implies fPull is surjective
  (∀ L : FiniteBirationalLES,
    IsSubsingletonAb L.HQq → IsSurjectiveAb L.fPull)

def part2_mayer_vietoris_descent_criterion : Prop :=
  -- Exact geometric criterion: f^*_q is surjective iff im(j^*_q) ⊆ im(g^*_q)
  (∀ M : ConductorMV,
    IsSurjectiveAb M.fPull ↔
      ∀ y : M.HYq.car, ∃ z : M.HZq.car, M.jPull.fn y = M.gPull.fn z) ∧
  -- Corollary: if g^*_q : H^q(Z) → H^q(E) is surjective, then f^*_q is surjective
  (∀ M : ConductorMV,
    IsSurjectiveAb M.gPull → IsSurjectiveAb M.fPull)

def part3_concrete_vanishing_and_nonvanishing_witnesses : Prop :=
  -- (3A) Nodal-curve normalization witness (vanishing cokernel with nonzero HQq)
  (∃ L : FiniteBirationalLES,
    ¬ IsSubsingletonAb L.HQq ∧ IsSurjectiveAb L.fPull) ∧
  -- (3B) Curve-gluing witness (strictly non-vanishing cokernel in degree 1)
  (∃ M : ConductorMV,
    ¬ IsSurjectiveAb M.fPull)

theorem main :
    part1_les_cokernel_characterization ∧
    part2_mayer_vietoris_descent_criterion ∧
    part3_concrete_vanishing_and_nonvanishing_witnesses := by
  sorry

end OMA.S_mo_389213
