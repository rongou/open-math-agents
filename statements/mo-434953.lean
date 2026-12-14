import Mathlib.Init

/-!
# Computing `δ₂(χ̂(V)) = χ(V)` in Cheeger–Simons Differential Cohomology

In Cheeger and Simons, *Differential Characters and Geometric Invariants* (pp. 53, 62),
for an oriented `2n`-dimensional real vector bundle `π : V → M` with connection `θ`,
curvature `Ω`, Pfaffian form `P_χ(Ω)`, sphere bundle `π : SV → M`, and canonical
`(2n-1)`-form `Q` on `SV` satisfying `π*(P_χ(Ω)) = dQ` and `∫_{S^{2n-1}} Q = 1`,
the differential Euler character `χ̂(V) ∈ Ĥ^{2n-1}(M, ℝ/ℤ)` is defined on any cycle
`z ∈ Z_{2n-1}(M)` written as `z = π_*(y) + ∂w` (`y ∈ Z_{2n-1}(SV)`, `w ∈ C_{2n}(M)`) by
`χ̂(V)(z) = Q(y) + P_χ(Ω)(w) (mod ℤ)`.

MathOverflow question `mo-434953` asks:
1. How to construct an explicit real-valued cochain `T ∈ C^{2n-1}(M, ℝ)` such that
   `T|_{Z_{2n-1}(M)} ≡ χ̂(V) (mod ℤ)`;
2. How to compute `δ₂(χ̂(V)) = [c] ∈ H^{2n}(M, ℤ)` from `δT = α - c` and show
   `δ₂(χ̂(V)) = χ(V)`.

We formalize the complete chain-level resolution over any abelian coefficient group
`R` with an injective integer embedding `ι : ℤ ↪ R` (modeling `ℤ ↪ ℝ`):

1. **Well-Definedness of `χ̂(V)`**: Given `δQ = π*P`, the integral transgression
   `δu = π*e` (where `e ∈ Z^{2n}(M, ℤ)` represents the integral Euler class `χ(V)`),
   and fiber normalization `Q(v) = ι(u(v))` for vertical cycles `v ∈ Z_{2n-1}(SV) ∩ ker π_*`,
   any two decompositions `z = π_*(y₁) + ∂w₁ = π_*(y₂) + ∂w₂` yield
   `Q(y₁) + P(w₁) ≡ Q(y₂) + P(w₂) (mod ι(ℤ))`.
2. **Explicit Real Cochain `T₁ = s*Q - ι(s*u)`**: Using a `(2n-1)`-skeleton section
   chain lift `s_* : C_{2n-1}(M) → C_{2n-1}(SV)` (`π_* ∘ s_* = id`, preserving cycles),
   `T₁` lifts `χ̂(V)` on `Z_{2n-1}(M)` and satisfies the exact coboundary identity
   `δT₁ = P - ι ∘ e`, directly giving `δ₂(χ̂(V)) = [e] = χ(V)`.
3. **Minimal Section Lift `T₀ = s*Q`**: Even without subtracting `ι(s*u)`, `T₀` lifts
   `χ̂(V)` and satisfies `δT₀ = P - ι(e - δ(s*u))`, so `[e - δ(s*u)] = [e] = χ(V)`
   in `H^{2n}(M, ℤ)`.
4. **Independence of the Lift `T` (`δ₂(χ̂(V)) = χ(V)`)**: Using a cycle retraction
   `r : C_{2n-1}(M) → Z_{2n-1}(M)` (which exists because `C_{2n-1}/Z_{2n-1} ≅ B_{2n-2}`
   is free), any other real cochain `T` lifting `χ̂(V)` with `δT = P - ι ∘ c` satisfies
   `c - e = δk` for an explicit integral cochain `k ∈ C^{2n-1}(M, ℤ)`, proving
   `[c] = [e] = χ(V)` in `H^{2n}(M, ℤ)`.
5. **Non-Degenerate Witness**: An explicit sphere-bundle chain model (modeling a
   non-trivial Euler class `e = 1` with half-integral differential character
   `χ̂(V) = 1/2 ∈ ℝ/ℤ`) instantiating all hypotheses.
-/

namespace OMA.S_mo_434953

/-- Additive abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Subtraction in an abelian group. -/
def abSub {A : AbGroup} (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

/-- Group homomorphism between abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- The additive abelian group `ℤ`. -/
def intGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

/-- Coefficient abelian group `R` equipped with an injective embedding `ι : ℤ ↪ R`
(modeling `ℤ ↪ ℝ`). -/
structure RealWithInt where
  R : AbGroup
  iota : AbHom intGroup R
  iota_inj : ∀ m n : Int, iota.toFun m = iota.toFun n → m = n

/-- Congruence modulo `ι(ℤ)` in `R` (equality in `R / ι(ℤ)`, modeling `ℝ / ℤ`). -/
def ModInt (RI : RealWithInt) (x y : RI.R.Carrier) : Prop :=
  ∃ k : Int, abSub x y = RI.iota.toFun k

/-- Cohomologous integral `2n`-cochains on `C_{2n}(M)`: `c₁` and `c₂` differ by
the coboundary `δk = k ∘ ∂_M` of an integral `(2n-1)`-cochain `k`. -/
def IntCohomologous {C2n C2n1 : AbGroup} (dM : AbHom C2n C2n1)
    (c1 c2 : AbHom C2n intGroup) : Prop :=
  ∃ k : AbHom C2n1 intGroup,
    ∀ w : C2n.Carrier, abSub (c1.toFun w) (c2.toFun w) = k.toFun (dM.toFun w)

/-- Chain-level data for an oriented `2n`-dimensional sphere bundle `π : SV → M`
with Cheeger–Simons transgression form `Q`, Pfaffian form `P`, integral
transgression `u`, integral Euler cocycle `e`, and `(2n-1)`-skeleton section lift `s_*`. -/
structure SphereBundleData (RI : RealWithInt) where
  C2nM : AbGroup
  C2n1M : AbGroup
  C2n2M : AbGroup
  d2M : AbHom C2nM C2n1M
  d1M : AbHom C2n1M C2n2M
  dM_sq : ∀ w : C2nM.Carrier, d1M.toFun (d2M.toFun w) = C2n2M.zero
  C2nS : AbGroup
  C2n1S : AbGroup
  C2n2S : AbGroup
  d2S : AbHom C2nS C2n1S
  d1S : AbHom C2n1S C2n2S
  dS_sq : ∀ τ : C2nS.Carrier, d1S.toFun (d2S.toFun τ) = C2n2S.zero
  pi2 : AbHom C2nS C2nM
  pi1 : AbHom C2n1S C2n1M
  pi0 : AbHom C2n2S C2n2M
  pi_comm2 : ∀ τ : C2nS.Carrier, pi1.toFun (d2S.toFun τ) = d2M.toFun (pi2.toFun τ)
  pi_comm1 : ∀ y : C2n1S.Carrier, pi0.toFun (d1S.toFun y) = d1M.toFun (pi1.toFun y)
  /-- Canonical `(2n-1)`-form `Q` on `SV` integrated over `(2n-1)`-chains. -/
  Q : AbHom C2n1S RI.R
  /-- Pfaffian curvature `2n`-form `P_χ(Ω)` on `M` integrated over `2n`-chains. -/
  P : AbHom C2nM RI.R
  /-- Transgression identity `δQ = π*P` (`Q(∂τ) = P(π_* τ)`). -/
  dQ_eq_piP : ∀ τ : C2nS.Carrier, Q.toFun (d2S.toFun τ) = P.toFun (pi2.toFun τ)
  /-- Integral transgression `(2n-1)`-cochain `u` on `SV`. -/
  u : AbHom C2n1S intGroup
  /-- Integral Euler `2n`-cocycle `e` on `M` representing `χ(V) ∈ H^{2n}(M, ℤ)`. -/
  e : AbHom C2nM intGroup
  /-- Integral transgression identity `δu = π*e` (`u(∂τ) = e(π_* τ)`). -/
  du_eq_pie : ∀ τ : C2nS.Carrier, u.toFun (d2S.toFun τ) = e.toFun (pi2.toFun τ)
  /-- Fiber normalization: on vertical cycles `v ∈ Z_{2n-1}(SV) ∩ ker π_*`,
  `Q(v) = ι(u(v))` (reflecting `∫_{S^{2n-1}} Q = 1 = ⟨u, [S^{2n-1}]⟩`). -/
  fiber_norm : ∀ v : C2n1S.Carrier,
    d1S.toFun v = C2n2S.zero → pi1.toFun v = C2n1M.zero →
    Q.toFun v = RI.iota.toFun (u.toFun v)
  /-- `(2n-1)`-skeleton section chain lift `s_* : C_{2n-1}(M) → C_{2n-1}(SV)`. -/
  s1 : AbHom C2n1M C2n1S
  /-- Section condition `π_* ∘ s_* = id`. -/
  pi1_s1 : ∀ x : C2n1M.Carrier, pi1.toFun (s1.toFun x) = x
  /-- `s_*` sends `(2n-1)`-cycles of `M` to `(2n-1)`-cycles of `SV`. -/
  s1_cycle : ∀ z : C2n1M.Carrier, d1M.toFun z = C2n2M.zero → d1S.toFun (s1.toFun z) = C2n2S.zero
  /-- Surjectivity of `π_* : C_{2n}(SV) → C_{2n}(M)` (chain lifting). -/
  pi2_surj : ∀ w : C2nM.Carrier, ∃ τ : C2nS.Carrier, pi2.toFun τ = w
  /-- Cycle retraction `r : C_{2n-1}(M) → Z_{2n-1}(M)` (splitting of `Z_{2n-1} ↪ C_{2n-1}`). -/
  cycleRetract : AbHom C2n1M C2n1M
  retract_cycle : ∀ x : C2n1M.Carrier, d1M.toFun (cycleRetract.toFun x) = C2n2M.zero
  retract_id_on_cycle : ∀ z : C2n1M.Carrier, d1M.toFun z = C2n2M.zero → cycleRetract.toFun z = z

/-- Real-valued cochain `T₁ := s*Q - ι(s*u) ∈ C^{2n-1}(M, R)`. -/
def liftT1 {RI : RealWithInt} (D : SphereBundleData RI) : AbHom D.C2n1M RI.R where
  toFun x := abSub (D.Q.toFun (D.s1.toFun x)) (RI.iota.toFun (D.u.toFun (D.s1.toFun x)))
  map_add x y := by
    simp only [abSub, D.s1.map_add, D.Q.map_add, D.u.map_add, RI.iota.map_add]
    have hneg : ∀ a b : RI.R.Carrier,
        RI.R.neg (RI.R.add a b) = RI.R.add (RI.R.neg a) (RI.R.neg b) := by
      intro a b
      have h1 : RI.R.add (RI.R.add a b) (RI.R.add (RI.R.neg a) (RI.R.neg b)) = RI.R.zero := by
        rw [RI.R.add_assoc, ← RI.R.add_assoc b (RI.R.neg a) (RI.R.neg b),
            RI.R.add_comm b (RI.R.neg a), RI.R.add_assoc (RI.R.neg a) b (RI.R.neg b),
            RI.R.add_comm b (RI.R.neg b), RI.R.add_left_neg,
            RI.R.add_comm (RI.R.neg a) RI.R.zero, RI.R.zero_add,
            RI.R.add_comm a (RI.R.neg a), RI.R.add_left_neg]
      have h2 : RI.R.add (RI.R.neg (RI.R.add a b))
          (RI.R.add (RI.R.add a b) (RI.R.add (RI.R.neg a) (RI.R.neg b))) =
          RI.R.add (RI.R.neg (RI.R.add a b)) RI.R.zero := by rw [h1]
      rw [← RI.R.add_assoc, RI.R.add_left_neg, RI.R.zero_add,
          RI.R.add_comm _ RI.R.zero, RI.R.zero_add] at h2
      exact h2.symm
    rw [hneg, RI.R.add_assoc, RI.R.add_assoc,
        ← RI.R.add_assoc (D.Q.toFun (D.s1.toFun y)),
        RI.R.add_comm (D.Q.toFun (D.s1.toFun y)) (RI.R.neg (RI.iota.toFun (D.u.toFun (D.s1.toFun x)))),
        RI.R.add_assoc]

/-- Minimal section lift `T₀ := s*Q ∈ C^{2n-1}(M, R)`. -/
def liftT0 {RI : RealWithInt} (D : SphereBundleData RI) : AbHom D.C2n1M RI.R where
  toFun x := D.Q.toFun (D.s1.toFun x)
  map_add x y := by rw [D.s1.map_add, D.Q.map_add]

/-- Adjusted integral cocycle `c₀ := e - δ(s*u) ∈ C^{2n}(M, ℤ)` for `T₀ = s*Q`. -/
def cocycleC0 {RI : RealWithInt} (D : SphereBundleData RI) : AbHom D.C2nM intGroup where
  toFun w := abSub (D.e.toFun w) (D.u.toFun (D.s1.toFun (D.d2M.toFun w)))
  map_add w1 w2 := by
    simp only [abSub, D.e.map_add, D.d2M.map_add, D.s1.map_add, D.u.map_add]
    have h1 : ∀ a b c d : Int,
        Int.add (Int.add a b) (Int.neg (Int.add c d)) =
        Int.add (Int.add a (Int.neg c)) (Int.add b (Int.neg d)) := by
      intro a b c d; change (a + b) + -(c + d) = (a + -c) + (b + -d); omega
    exact h1 _ _ _ _

/-- Cheeger–Simons raw value `Q(y) + P(w)` for a decomposition `z = π_*(y) + ∂w`. -/
def csRaw {RI : RealWithInt} (D : SphereBundleData RI)
    (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier) : RI.R.Carrier :=
  RI.R.add (D.Q.toFun y) (D.P.toFun w)

/-- Main theorem for `mo-434953`:
1. Well-definedness of `χ̂(V)(z) = Q(y) + P(w) (mod ℤ)` independent of `z = π_*(y) + ∂w`.
2. Explicit real cochain `T₁ = s*Q - ι(s*u)` lifts `χ̂(V)` on `Z_{2n-1}(M)` and satisfies
   the exact coboundary identity `δT₁ = P - ι(e)`.
3. Minimal lift `T₀ = s*Q` lifts `χ̂(V)` on `Z_{2n-1}(M)` and satisfies `δT₀ = P - ι(c₀)`
   with `[c₀] = [e] = χ(V)` in `H^{2n}(M, ℤ)`.
4. For ANY real cochain `T` lifting `χ̂(V)` on `Z_{2n-1}(M)` with `δT = P - ι(c)`,
   we have `[c] = [e] = χ(V)` in `H^{2n}(M, ℤ)` (computing `δ₂(χ̂(V)) = χ(V)`).
5. Non-degenerate sphere-bundle witness with non-zero integral Euler class `e ≠ 0`
   and non-trivial half-integral differential character `χ̂(V) ∉ ℤ`. -/
theorem main :
    (∀ (RI : RealWithInt) (D : SphereBundleData RI),
      (∀ z : D.C2n1M.Carrier, D.d1M.toFun z = D.C2n2M.zero →
        ∃ y : D.C2n1S.Carrier, ∃ w : D.C2nM.Carrier,
          D.d1S.toFun y = D.C2n2S.zero ∧
          z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w)) ∧
      (∀ (z : D.C2n1M.Carrier) (y1 y2 : D.C2n1S.Carrier) (w1 w2 : D.C2nM.Carrier),
        D.d1S.toFun y1 = D.C2n2S.zero →
        D.d1S.toFun y2 = D.C2n2S.zero →
        z = D.C2n1M.add (D.pi1.toFun y1) (D.d2M.toFun w1) →
        z = D.C2n1M.add (D.pi1.toFun y2) (D.d2M.toFun w2) →
        ModInt RI (csRaw D y1 w1) (csRaw D y2 w2)) ∧
      ((∀ (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier),
          D.d1M.toFun z = D.C2n2M.zero →
          D.d1S.toFun y = D.C2n2S.zero →
          z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w) →
          ModInt RI ((liftT1 D).toFun z) (csRaw D y w)) ∧
       (∀ w : D.C2nM.Carrier,
          (liftT1 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (D.e.toFun w)))) ∧
      ((∀ (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier),
          D.d1M.toFun z = D.C2n2M.zero →
          D.d1S.toFun y = D.C2n2S.zero →
          z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w) →
          ModInt RI ((liftT0 D).toFun z) (csRaw D y w)) ∧
       (∀ w : D.C2nM.Carrier,
          (liftT0 D).toFun (D.d2M.toFun w) =
            abSub (D.P.toFun w) (RI.iota.toFun ((cocycleC0 D).toFun w))) ∧
       IntCohomologous D.d2M (cocycleC0 D) D.e) ∧
      (∀ (T : AbHom D.C2n1M RI.R) (c : AbHom D.C2nM intGroup)
         (diffInt : D.C2n1M.Carrier → Int),
        (∀ z : D.C2n1M.Carrier, D.d1M.toFun z = D.C2n2M.zero →
          abSub (T.toFun z) ((liftT1 D).toFun z) = RI.iota.toFun (diffInt z)) →
        (∀ w : D.C2nM.Carrier,
          T.toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (c.toFun w))) →
        IntCohomologous D.d2M c D.e)) ∧
    (∃ (RI : RealWithInt) (D : SphereBundleData RI) (w0 : D.C2nM.Carrier) (z0 : D.C2n1M.Carrier),
      D.e.toFun w0 ≠ intGroup.zero ∧
      D.d1M.toFun z0 = D.C2n2M.zero ∧
      ¬ ModInt RI ((liftT0 D).toFun z0) RI.R.zero) := by
  sorry

end OMA.S_mo_434953
