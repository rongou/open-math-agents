import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_333571

/-!
Formalization of MathOverflow 333571:
"Definition of integrable representation of Kac-Moody algebra"

We formalize the first-principles equivalence and distinctions between the
definitions of an integrable representation of a Kac-Moody algebra `g` over `ℚ`:

1. **Exponential one-parameter group law**: for any locally nilpotent linear
   operator `x ∈ End_ℚ(V)`, the finite-sum exponential `exp(t x)` is uniquely
   defined, linear, and satisfies `exp(0·x) = id`, `exp((s + t)x) = exp(sx) ∘ exp(tx)`,
   giving an invertible automorphism with inverse `exp(-tx)`.
2. **Kac's Weyl reflection operator on an `sl₂`-triple**: if `(e, f, h)` is an
   `sl₂`-triple in `End_ℚ(V)` with `e, f` locally nilpotent, then the triple
   exponential `r = exp(f) ∘ exp(-e) ∘ exp(f)` is a well-defined invertible
   automorphism satisfying `r e r⁻¹ = -f`, `r f r⁻¹ = -e`, and `r h r⁻¹ = -h`.
3. **Kac-Moody intertwining & equivalence of Definitions 1 and 2 on all real roots**:
   for any Kac-Moody Lie algebra `g` (with `ad(e_i), ad(f_i)` locally nilpotent)
   and any representation `ρ : g → End_ℚ(V)`, `ρ(e_i), ρ(f_i)` are locally
   nilpotent for all simple indices `i` (Definition 1) if and only if for every
   Weyl-group word `w` and every simple index `j`, the real-root generators
   `ρ(w(e_j)), ρ(w(f_j))` are locally nilpotent on `V` (and hence integrate to
   one-parameter `SL₂(ℚ)` root subgroups via `exp(t ρ(w(e_j)))`, Definition 2).
4. **Concrete untwisted affine `sl₂`-loop representation `V = ℚ[t, t⁻¹] ⊗ ℚ²`**:
   - satisfies the affine `sl₂` Chevalley/Serre relations with loop shift `T = t · id`
     (`e₀ = T ∘ f₁`, `T ∘ f₀ = e₁`, `[T, e₁] = 0`);
   - `e₀, f₀, e₁, f₁` are locally nilpotent (in fact square-zero), whereas
     `h₀, h₁` are NOT locally nilpotent (`h_i² = id`), refuting the conjecture
     that local nilpotency of `e_i, f_i` implies local nilpotency of `h_i`;
   - every real root operator `e_{α + nδ} = tⁿ e₁` (`n ∈ ℤ`) is nonzero and
     locally nilpotent;
   - the positive loop shift `T = t · id` is NOT locally nilpotent on any nonzero
     vector, separating minimal-group integrability from maximal-group /
     highest-weight integrability.
-/

/-- Factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- A `ℚ`-vector space. -/
structure QVec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Rat → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_zero : ∀ r, smul r zero = zero
  zero_smul : ∀ a, smul 0 a = zero
  one_smul : ∀ a, smul 1 a = a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)

/-- `ℚ`-linear endomorphisms of a `ℚ`-vector space `V`. -/
structure LinEnd (V : QVec) where
  fn : V.Carrier → V.Carrier
  map_zero : fn V.zero = V.zero
  map_add : ∀ a b, fn (V.add a b) = V.add (fn a) (fn b)
  map_smul : ∀ r a, fn (V.smul r a) = V.smul r (fn a)

/-- Composition of linear endomorphisms. -/
def compEnd {V : QVec} (A B : LinEnd V) : LinEnd V where
  fn := fun v => A.fn (B.fn v)
  map_zero := by rw [B.map_zero, A.map_zero]
  map_add := fun a b => by rw [B.map_add, A.map_add]
  map_smul := fun r a => by rw [B.map_smul, A.map_smul]

/-- Addition of linear endomorphisms. -/
def addEnd {V : QVec} (A B : LinEnd V) : LinEnd V where
  fn := fun v => V.add (A.fn v) (B.fn v)
  map_zero := by rw [A.map_zero, B.map_zero, V.zero_add]
  map_add := fun a b => by
    rw [A.map_add, B.map_add, V.add_assoc, V.add_assoc]
    congr 1
    rw [← V.add_assoc (A.fn b), V.add_comm (A.fn b), V.add_assoc]
  map_smul := fun r a => by rw [A.map_smul, B.map_smul, V.smul_add]

/-- Negation of a linear endomorphism. -/
def negEnd {V : QVec} (A : LinEnd V) : LinEnd V where
  fn := fun v => V.neg (A.fn v)
  map_zero := by
    rw [A.map_zero]
    have h : V.add (V.neg V.zero) V.zero = V.zero := V.add_left_neg V.zero
    rw [V.add_comm, V.zero_add] at h
    exact h
  map_add := fun a b => by
    rw [A.map_add]
    have h1 : V.add (V.add (V.neg (A.fn a)) (V.neg (A.fn b))) (V.add (A.fn a) (A.fn b)) = V.zero := by
      rw [V.add_assoc, ← V.add_assoc (V.neg (A.fn b)), V.add_comm (V.neg (A.fn b)) (A.fn a),
        V.add_assoc (A.fn a), V.add_left_neg, V.add_comm (A.fn a), V.zero_add, V.add_left_neg]
    calc V.neg (V.add (A.fn a) (A.fn b))
        = V.add V.zero (V.neg (V.add (A.fn a) (A.fn b))) := (V.zero_add _).symm
      _ = V.add (V.add (V.add (V.neg (A.fn a)) (V.neg (A.fn b))) (V.add (A.fn a) (A.fn b)))
            (V.neg (V.add (A.fn a) (A.fn b))) := by rw [h1]
      _ = V.add (V.add (V.neg (A.fn a)) (V.neg (A.fn b)))
            (V.add (V.add (A.fn a) (A.fn b)) (V.neg (V.add (A.fn a) (A.fn b)))) := V.add_assoc _ _ _
      _ = V.add (V.add (V.neg (A.fn a)) (V.neg (A.fn b))) V.zero := by
            rw [V.add_comm (V.add (A.fn a) (A.fn b)), V.add_left_neg]
      _ = V.add (V.neg (A.fn a)) (V.neg (A.fn b)) := by rw [V.add_comm, V.zero_add]
  map_smul := fun r a => by
    rw [A.map_smul]
    have h1 : V.add (V.smul r (V.neg (A.fn a))) (V.smul r (A.fn a)) = V.zero := by
      rw [← V.smul_add, V.add_left_neg, V.smul_zero]
    calc V.neg (V.smul r (A.fn a))
        = V.add V.zero (V.neg (V.smul r (A.fn a))) := (V.zero_add _).symm
      _ = V.add (V.add (V.smul r (V.neg (A.fn a))) (V.smul r (A.fn a)))
            (V.neg (V.smul r (A.fn a))) := by rw [h1]
      _ = V.add (V.smul r (V.neg (A.fn a)))
            (V.add (V.smul r (A.fn a)) (V.neg (V.smul r (A.fn a)))) := V.add_assoc _ _ _
      _ = V.add (V.smul r (V.neg (A.fn a))) V.zero := by
            rw [V.add_comm (V.smul r (A.fn a)), V.add_left_neg]
      _ = V.smul r (V.neg (A.fn a)) := by rw [V.add_comm, V.zero_add]

/-- Scalar multiple of a linear endomorphism. -/
def smulEnd {V : QVec} (c : Rat) (A : LinEnd V) : LinEnd V where
  fn := fun v => V.smul c (A.fn v)
  map_zero := by rw [A.map_zero, V.smul_zero]
  map_add := fun a b => by rw [A.map_add, V.smul_add]
  map_smul := fun r a => by rw [A.map_smul, ← V.mul_smul, Rat.mul_comm c r, V.mul_smul]

/-- Commutator bracket `[A, B] = A ∘ B - B ∘ A` on `End_ℚ(V)`. -/
def commEnd {V : QVec} (A B : LinEnd V) : LinEnd V :=
  addEnd (compEnd A B) (negEnd (compEnd B A))

/-- `n`-fold iteration `x^n(v)` of a linear endomorphism. -/
def iterEnd {V : QVec} (x : LinEnd V) : Nat → V.Carrier → V.Carrier
  | 0, v => v
  | n + 1, v => x.fn (iterEnd x n v)

/-- Local nilpotency of a linear endomorphism: `∀ v, ∃ n, x^n(v) = 0`. -/
def IsLocNilp {V : QVec} (x : LinEnd V) : Prop :=
  ∀ v : V.Carrier, ∃ n : Nat, iterEnd x n v = V.zero

/-- `Rat` power `t^j`. -/
def ratPow (t : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => t * ratPow t n

/-- Truncated exponential sum `∑_{j=0}^{n-1} (t^j / j!) • x^j(v)`. -/
def truncExp {V : QVec} (x : LinEnd V) (t : Rat) : Nat → V.Carrier → V.Carrier
  | 0, _ => V.zero
  | n + 1, v =>
    V.add (truncExp x t n v) (V.smul (ratPow t n * ((fact n : Rat)⁻¹)) (iterEnd x n v))

/-- Relational graph of `w = exp(t x)(v)` for a locally nilpotent operator `x`. -/
def IsExp {V : QVec} (x : LinEnd V) (t : Rat) (v w : V.Carrier) : Prop :=
  ∃ n : Nat, iterEnd x n v = V.zero ∧ w = truncExp x t n v

/-- An `sl₂`-triple `(e, f, h)` in `End_ℚ(V)`. -/
def IsSl2Triple {V : QVec} (e f h : LinEnd V) : Prop :=
  (∀ v, (commEnd h e).fn v = (smulEnd 2 e).fn v) ∧
  (∀ v, (commEnd h f).fn v = (smulEnd (-2) f).fn v) ∧
  (∀ v, (commEnd e f).fn v = h.fn v)

/-- Kac's Weyl reflection operator `r = exp(f) ∘ exp(-e) ∘ exp(f)` as a relation on `V`. -/
def IsWeyl {V : QVec} (e f : LinEnd V) (v w : V.Carrier) : Prop :=
  ∃ v₁ v₂ : V.Carrier, IsExp f 1 v v₁ ∧ IsExp e (-1) v₁ v₂ ∧ IsExp f 1 v₂ w

/-- A Lie algebra over `ℚ`. -/
structure QLieAlg where
  vec : QVec
  br : vec.Carrier → vec.Carrier → vec.Carrier
  br_add_left : ∀ x y z, br (vec.add x y) z = vec.add (br x z) (br y z)
  br_smul_left : ∀ c x y, br (vec.smul c x) y = vec.smul c (br x y)
  br_self : ∀ x, br x x = vec.zero
  br_anticomm : ∀ x y, br x y = vec.neg (br y x)
  jacobi : ∀ x y z, vec.add (br x (br y z)) (vec.add (br y (br z x)) (br z (br x y))) = vec.zero

/-- Adjoint endomorphism `ad(x) : y ↦ [x, y]` of a `ℚ`-Lie algebra. -/
def adEnd (g : QLieAlg) (x : g.vec.Carrier) : LinEnd g.vec where
  fn := fun y => g.br x y
  map_zero := by
    have h1 : g.br x g.vec.zero = g.vec.neg (g.br g.vec.zero x) := g.br_anticomm x g.vec.zero
    have h2 : g.br g.vec.zero x = g.vec.zero := by
      have hz := g.br_smul_left 0 x x
      rw [g.vec.zero_smul, g.vec.zero_smul] at hz
      exact hz
    rw [h1, h2]
    have h0 : g.vec.add (g.vec.neg g.vec.zero) g.vec.zero = g.vec.zero := g.vec.add_left_neg g.vec.zero
    rw [g.vec.add_comm, g.vec.zero_add] at h0
    exact h0
  map_add := fun a b => by
    rw [g.br_anticomm, g.br_add_left, g.br_anticomm a x, g.br_anticomm b x]
    have hneg : ∀ u v : g.vec.Carrier,
        g.vec.neg (g.vec.add (g.vec.neg u) (g.vec.neg v)) = g.vec.add u v := by
      intro u v
      have hs : g.vec.add (g.vec.add u v) (g.vec.add (g.vec.neg u) (g.vec.neg v)) = g.vec.zero := by
        rw [g.vec.add_assoc, ← g.vec.add_assoc v, g.vec.add_comm v (g.vec.neg u),
          g.vec.add_assoc (g.vec.neg u), g.vec.add_comm v, g.vec.add_left_neg,
          g.vec.add_comm (g.vec.neg u), g.vec.zero_add, g.vec.add_comm u, g.vec.add_left_neg]
      calc g.vec.neg (g.vec.add (g.vec.neg u) (g.vec.neg v))
          = g.vec.add g.vec.zero (g.vec.neg (g.vec.add (g.vec.neg u) (g.vec.neg v))) := (g.vec.zero_add _).symm
        _ = g.vec.add (g.vec.add (g.vec.add u v) (g.vec.add (g.vec.neg u) (g.vec.neg v)))
              (g.vec.neg (g.vec.add (g.vec.neg u) (g.vec.neg v))) := by rw [hs]
        _ = g.vec.add (g.vec.add u v)
              (g.vec.add (g.vec.add (g.vec.neg u) (g.vec.neg v))
                (g.vec.neg (g.vec.add (g.vec.neg u) (g.vec.neg v)))) := g.vec.add_assoc _ _ _
        _ = g.vec.add (g.vec.add u v) g.vec.zero := by
              rw [g.vec.add_comm (g.vec.add (g.vec.neg u) (g.vec.neg v)), g.vec.add_left_neg]
        _ = g.vec.add u v := by rw [g.vec.add_comm, g.vec.zero_add]
    exact hneg (g.br x a) (g.br x b)
  map_smul := fun r a => by
    rw [g.br_anticomm, g.br_smul_left, g.br_anticomm a x]
    have hneg_smul : ∀ u : g.vec.Carrier, g.vec.neg (g.vec.smul r (g.vec.neg u)) = g.vec.smul r u := by
      intro u
      have hs : g.vec.add (g.vec.smul r u) (g.vec.smul r (g.vec.neg u)) = g.vec.zero := by
        rw [← g.vec.smul_add, g.vec.add_comm u, g.vec.add_left_neg, g.vec.smul_zero]
      calc g.vec.neg (g.vec.smul r (g.vec.neg u))
          = g.vec.add g.vec.zero (g.vec.neg (g.vec.smul r (g.vec.neg u))) := (g.vec.zero_add _).symm
        _ = g.vec.add (g.vec.add (g.vec.smul r u) (g.vec.smul r (g.vec.neg u)))
              (g.vec.neg (g.vec.smul r (g.vec.neg u))) := by rw [hs]
        _ = g.vec.add (g.vec.smul r u)
              (g.vec.add (g.vec.smul r (g.vec.neg u)) (g.vec.neg (g.vec.smul r (g.vec.neg u)))) :=
              g.vec.add_assoc _ _ _
        _ = g.vec.add (g.vec.smul r u) g.vec.zero := by
              rw [g.vec.add_comm (g.vec.smul r (g.vec.neg u)), g.vec.add_left_neg]
        _ = g.vec.smul r u := by rw [g.vec.add_comm, g.vec.zero_add]
    exact hneg_smul (g.br x a)

/-- A representation `ρ : g → End_ℚ(V)` of a `ℚ`-Lie algebra `g`. -/
structure QLieRep (g : QLieAlg) (V : QVec) where
  act : g.vec.Carrier → LinEnd V
  map_zero : ∀ v, (act g.vec.zero).fn v = V.zero
  map_add : ∀ x y v, (act (g.vec.add x y)).fn v = (addEnd (act x) (act y)).fn v
  map_smul : ∀ c x v, (act (g.vec.smul c x)).fn v = (smulEnd c (act x)).fn v
  map_br : ∀ x y v, (act (g.br x y)).fn v = (commEnd (act x) (act y)).fn v

/-- Kac-Moody Lie algebra data: a `ℚ`-Lie algebra `g` with Chevalley generators
`(e_i, f_i, h_i)` whose adjoint actions `ad(e_i), ad(f_i)` are locally nilpotent. -/
structure KacMoodyData where
  g : QLieAlg
  I : Type
  e : I → g.vec.Carrier
  f : I → g.vec.Carrier
  h : I → g.vec.Carrier
  ad_e_locNilp : ∀ i, IsLocNilp (adEnd g (e i))
  ad_f_locNilp : ∀ i, IsLocNilp (adEnd g (f i))

/-- Action of a Weyl-group word `w = [i₁, ..., iₖ]` on `g` via `r_i^g = exp(ad f_i) exp(-ad e_i) exp(ad f_i)`. -/
def IsWeylWordAct (K : KacMoodyData) : List K.I → K.g.vec.Carrier → K.g.vec.Carrier → Prop
  | [], x, y => y = x
  | i :: w, x, z => ∃ y, IsWeylWordAct K w x y ∧ IsWeyl (adEnd K.g (K.e i)) (adEnd K.g (K.f i)) y z

theorem main :
    -- (1) Exponential one-parameter group law for locally nilpotent operators
    (∀ (V : QVec) (x : LinEnd V), IsLocNilp x →
      (∀ t v, ∃ w, IsExp x t v w) ∧
      (∀ t v w₁ w₂, IsExp x t v w₁ → IsExp x t v w₂ → w₁ = w₂) ∧
      (∀ v, IsExp x 0 v v) ∧
      (∀ s t v w u, IsExp x t v w → IsExp x s w u → IsExp x (s + t) v u)) ∧
    -- (2) Kac's Weyl reflection r = exp(f) exp(-e) exp(f) on any integrable sl₂-triple
    (∀ (V : QVec) (e f h : LinEnd V),
      IsSl2Triple e f h → IsLocNilp e → IsLocNilp f →
      (∀ v, ∃ w, IsWeyl e f v w) ∧
      (∀ v w, IsWeyl e f v w →
        IsWeyl e f (e.fn v) ((negEnd f).fn w) ∧
        IsWeyl e f (f.fn v) ((negEnd e).fn w) ∧
        IsWeyl e f (h.fn v) ((negEnd h).fn w))) ∧
    -- (3) Equivalence of Definitions 1 and 2 on all real roots via Weyl-group intertwining
    (∀ (K : KacMoodyData) (V : QVec) (ρ : QLieRep K.g V),
      (∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i))) ↔
      (∀ (w : List K.I) (j : K.I) (x y : K.g.vec.Carrier),
        IsWeylWordAct K w (K.e j) x → IsWeylWordAct K w (K.f j) y →
        IsLocNilp (ρ.act x) ∧ IsLocNilp (ρ.act y))) ∧
    -- (4) Concrete untwisted affine sl₂ loop representation V = ℚ[t, t⁻¹] ⊗ ℚ²:
    --     integrable (e_i, f_i locally nilpotent; every real root e_{α + nδ} = tⁿ e₁ nonzero & locally nilpotent),
    --     yet h_i is NOT locally nilpotent (h_i² = id), and positive loop shift T = t·id is NOT locally nilpotent
    (∃ (V : QVec) (e₀ f₀ h₀ e₁ f₁ h₁ T : LinEnd V) (eReal : Int → LinEnd V),
      IsSl2Triple e₀ f₀ h₀ ∧ IsSl2Triple e₁ f₁ h₁ ∧
      (∀ v, (commEnd h₁ e₀).fn v = (smulEnd (-2) e₀).fn v) ∧
      (∀ v, (commEnd h₀ e₁).fn v = (smulEnd (-2) e₁).fn v) ∧
      (∀ v, (commEnd e₁ f₀).fn v = V.zero) ∧
      (∀ v, (commEnd e₀ f₁).fn v = V.zero) ∧
      (∀ v, e₀.fn v = (compEnd T f₁).fn v) ∧
      (∀ v, (compEnd T f₀).fn v = e₁.fn v) ∧
      (∀ v, (commEnd T e₁).fn v = V.zero) ∧
      (∀ v, (eReal 0).fn v = e₁.fn v) ∧
      (∀ n v, (eReal (n + 1)).fn v = (compEnd T (eReal n)).fn v) ∧
      IsLocNilp e₀ ∧ IsLocNilp f₀ ∧ IsLocNilp e₁ ∧ IsLocNilp f₁ ∧
      ¬IsLocNilp h₀ ∧ ¬IsLocNilp h₁ ∧
      (∀ n : Int, IsLocNilp (eReal n) ∧ ∃ v, (eReal n).fn v ≠ V.zero) ∧
      (∃ v : V.Carrier, v ≠ V.zero ∧ ∀ n : Nat, iterEnd T n v ≠ V.zero)) := by
  sorry

end OMA.S_mo_333571
