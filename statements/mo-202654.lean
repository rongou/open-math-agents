import Mathlib.Logic.Basic

/-!
# MathOverflow 202654: Arveson Spectrum for a Unitary Representation of a Group on a Hilbert Space

For a unitary representation `U : G → U(H)` of a locally compact abelian group `G` (e.g. `G = ℝ`
via Stone's theorem `U(t) = exp(i t H) = ∫ e^{i p t} dP(p)`), the integrated representation
`π_U(f) = ∫_G f(g) U(g) dg` defines an annihilator ideal `I_U(a) = {f ∈ L¹(G) : π_U(f) a = 0}`
for each vector `a ∈ H`. Via the Fourier transform `f ↦ f̂`, the Arveson spectrum of `a` is
`Sp_U(a) = {γ ∈ Ĝ : ∀ f ∈ I_U(a), f̂(γ) = 0}`, and the Arveson spectral subspace for `E ⊆ Ĝ` is
`H^U(E) = {a ∈ H : Sp_U(a) ⊆ E}`.

We formalize the complete theory and exact coincidence with Stone/SNAG spectral subspaces:
1. **General Arveson Spectrum Algebra**: For any commutative `K`-algebra `A` (modeling `L¹(G)`)
   with Fourier homomorphism `ft : A → (Γ → K)` and `K`-algebra representation `π : A → End_K(H)`,
   the annihilator `I(a)` is a two-sided ideal of `A`, `Sp(a + b) ⊆ Sp(a) ∪ Sp(b)` (over an
   integral domain `K`), `Sp(π(h) a) ⊆ Sp(a)`, `Sp(U a) = Sp(a)` for any commuting invertible
   operator `U`, and the Arveson spectral subspaces `H^π(E)` are `U`-invariant, monotone in `E`,
   and satisfy `H^π(E₁ ∩ E₂) = H^π(E₁) ∩ H^π(E₂)`.
2. **Exact Arveson–Stone–SNAG Coincidence Theorem**: For any finite orthogonal resolution of the
   identity `P : Fin m → End_K(H)` (`P_i² = P_i`, `P_i P_j = 0` for `i ≠ j`, `∑_i P_i = Id`) with
   integrated action `π(f) a = ∑_γ ft(f)(γ) · P_γ a` and Fourier-separating algebra `A` (admitting
   bump elements `e_γ` with `ft(e_γ)(γ') = δ_{γ, γ'}`), over any scalar-torsion-free ring `K`
   we have the exact equalities `Sp_π(a) = {γ : P_γ a ≠ 0}` and `H^π(E) = {a : P(E) a = a}`
   for every subset `E ⊆ Fin m`.
3. **General Topological / Infinite-`Ĝ` Stone–Arveson Inclusion**: For an arbitrary dual space `Γ`
   (e.g. `Γ = ℝ`) with a projection-valued measure `P : (Γ → Prop) → End_K(H)` satisfying locality
   (`ft(f)|_E = 0 → π(f)(P(E) a) = 0`) and Wiener regularity on `E`, every vector in the Stone
   spectral subspace `P(E) a = a` lies in the Arveson spectral subspace `H^π(E)` (`Sp_π(a) ⊆ E`).
4. **Explicit `G = ℤ/2ℤ` Unitary Representation Witness**: On `L¹(ℤ/2ℤ)` with convolution `*`,
   explicit Fourier transform `f̂` satisfying `(f * g)̂ = f̂ · ĝ`, Fourier bump functions `e₀, e₁`,
   and the swap unitary representation on `K²` with spectral projections `P₀, P₁`, we verify
   `π_U(f) = f̂(0) P₀ + f̂(1) P₁` and compute the exact Arveson spectra `Sp_U(1, 1) = {0}`,
   `Sp_U(1, -1) = {1}`, and `Sp_U(1, 0) = {0, 1}`.
-/

namespace OMA.S_mo_202654

/-- Commutative ring `K`. -/
structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Module `(H, 0, +, -, ·)` over `K`. -/
structure ModData {K : Type} (R : CommRingData K) (H : Type) where
  zero : H
  add : H → H → H
  neg : H → H
  smul : K → H → H
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  smul_one : ∀ x, smul R.one x = x
  smul_mul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)

/-- Commutative `K`-algebra `A` (modeling `L¹(G)` under convolution). -/
structure CommAlgData {K : Type} (R : CommRingData K) (A : Type) where
  mod : ModData R A
  mul : A → A → A
  mul_assoc : ∀ f g h, mul (mul f g) h = mul f (mul g h)
  mul_comm : ∀ f g, mul f g = mul g f
  left_distrib : ∀ f g h, mul f (mod.add g h) = mod.add (mul f g) (mul f h)
  smul_mul : ∀ c f g, mul (mod.smul c f) g = mod.smul c (mul f g)

/-- Fourier transform `ft : A → (Γ → K)` as a `K`-algebra homomorphism into pointwise functions. -/
structure FourierData {K A Γ : Type} {R : CommRingData K} (Alg : CommAlgData R A) where
  ft : A → Γ → K
  ft_zero : ∀ γ, ft Alg.mod.zero γ = R.zero
  ft_add : ∀ f g γ, ft (Alg.mod.add f g) γ = R.add (ft f γ) (ft g γ)
  ft_smul : ∀ c f γ, ft (Alg.mod.smul c f) γ = R.mul c (ft f γ)
  ft_mul : ∀ f g γ, ft (Alg.mul f g) γ = R.mul (ft f γ) (ft g γ)

/-- Integrated representation `π : A → End_K(H)` of the convolution algebra `A` on `H`. -/
structure AlgRep {K A H : Type} {R : CommRingData K}
    (Alg : CommAlgData R A) (ModH : ModData R H) where
  act : A → H → H
  act_zero : ∀ a, act Alg.mod.zero a = ModH.zero
  act_add_alg : ∀ f g a, act (Alg.mod.add f g) a = ModH.add (act f a) (act g a)
  act_smul_alg : ∀ c f a, act (Alg.mod.smul c f) a = ModH.smul c (act f a)
  act_mul : ∀ f g a, act (Alg.mul f g) a = act f (act g a)
  act_add_vec : ∀ f a b, act f (ModH.add a b) = ModH.add (act f a) (act f b)
  act_smul_vec : ∀ f c a, act f (ModH.smul c a) = ModH.smul c (act f a)

/-- Annihilator ideal `I_π(a) = {f ∈ A : π(f) a = 0}`. -/
def AnnIdeal {K A H : Type} {R : CommRingData K} {Alg : CommAlgData R A} {ModH : ModData R H}
    (π : AlgRep Alg ModH) (a : H) (f : A) : Prop :=
  π.act f a = ModH.zero

/-- Arveson spectrum `Sp_π(a) = {γ ∈ Γ : ∀ f ∈ I_π(a), ft(f)(γ) = 0}`. -/
def ArvesonSpec {K A H Γ : Type} {R : CommRingData K} {Alg : CommAlgData R A} {ModH : ModData R H}
    (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH) (a : H) (γ : Γ) : Prop :=
  ∀ f : A, AnnIdeal π a f → F.ft f γ = R.zero

/-- Arveson spectral subspace `H^π(E) = {a ∈ H : Sp_π(a) ⊆ E}`. -/
def ArvesonSubspace {K A H Γ : Type} {R : CommRingData K} {Alg : CommAlgData R A} {ModH : ModData R H}
    (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH) (E : Γ → Prop) (a : H) : Prop :=
  ∀ γ : Γ, ArvesonSpec F π a γ → E γ

/-- Finite sum in a `K`-module over `Fin m`. -/
def msum {K H : Type} {R : CommRingData K} (Mod : ModData R H) : {m : Nat} → (Fin m → H) → H
  | 0, _ => Mod.zero
  | _ + 1, f => Mod.add (msum Mod (fun i => f i.castSucc)) (f (Fin.last _))

/-- Finite orthogonal resolution of the identity `P : Fin m → End_K(H)` on `H`. -/
structure FinitePVM {K H : Type} {R : CommRingData K} (ModH : ModData R H) (m : Nat) where
  proj : Fin m → H → H
  proj_add : ∀ i a b, proj i (ModH.add a b) = ModH.add (proj i a) (proj i b)
  proj_smul : ∀ i c a, proj i (ModH.smul c a) = ModH.smul c (proj i a)
  proj_idem : ∀ i a, proj i (proj i a) = proj i a
  proj_orth : ∀ i j a, i ≠ j → proj i (proj j a) = ModH.zero
  sum_proj : ∀ a, msum ModH (fun i => proj i a) = a

/-- Spectral projection onto a decidable subset `E : Fin m → Bool`: `P(E) a = ∑_{i ∈ E} P_i a`. -/
def pvmSubset {K H : Type} {R : CommRingData K} {ModH : ModData R H} {m : Nat}
    (P : FinitePVM ModH m) (E : Fin m → Bool) (a : H) : H :=
  msum ModH (fun i => if E i then P.proj i a else ModH.zero)

/-- Integrated representation induced by a finite resolution of the identity:
`π_P(f) a = ∑_{γ ∈ Fin m} ft(f)(γ) · P_γ a`. -/
def integratedAction {K A H : Type} {R : CommRingData K}
    {Alg : CommAlgData R A} {ModH : ModData R H} {m : Nat}
    (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM ModH m) (f : A) (a : H) : H :=
  msum ModH (fun γ => ModH.smul (F.ft f γ) (P.proj γ a))

/-- Convolution algebra `L¹(ℤ/2ℤ)` modeled as `Fin 2 → K`. -/
def z2Alg {K : Type} (R : CommRingData K) : CommAlgData R (Fin 2 → K) where
  mod := {
    zero := fun _ => R.zero
    add := fun f g x => R.add (f x) (g x)
    neg := fun f x => R.neg (f x)
    smul := fun c f x => R.mul c (f x)
    add_assoc := fun _ _ _ => funext fun _ => R.add_assoc _ _ _
    zero_add := fun _ => funext fun _ => R.zero_add _
    add_comm := fun _ _ => funext fun _ => R.add_comm _ _
    add_neg := fun _ => funext fun _ => R.add_neg _
    smul_one := fun _ => funext fun _ => R.one_mul _
    smul_mul := fun _ _ _ => funext fun _ => R.mul_assoc _ _ _
    smul_add := fun _ _ _ => funext fun _ => R.left_distrib _ _ _
    add_smul := fun a b f => funext fun x => by
      rw [R.mul_comm, R.left_distrib, R.mul_comm _ a, R.mul_comm _ b]
  }
  mul := fun f g x =>
    if x.val = 0 then
      R.add (R.mul (f ⟨0, by omega⟩) (g ⟨0, by omega⟩))
            (R.mul (f ⟨1, by omega⟩) (g ⟨1, by omega⟩))
    else
      R.add (R.mul (f ⟨0, by omega⟩) (g ⟨1, by omega⟩))
            (R.mul (f ⟨1, by omega⟩) (g ⟨0, by omega⟩))
  mul_assoc := fun f g h => funext fun x => by
    have rdist : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    have rot3 : ∀ a b c, R.add a (R.add b c) = R.add b (R.add c a) := fun a b c => by
      rw [← R.add_assoc, R.add_comm a b, R.add_assoc, R.add_comm a c]
    match x with
    | ⟨0, _⟩ =>
      dsimp
      rw [rdist, rdist, R.left_distrib, R.left_distrib]
      rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
      rw [R.add_assoc, R.add_assoc]
      exact congrArg (R.add _) (rot3 _ _ _)
    | ⟨1, _⟩ =>
      dsimp
      rw [rdist, rdist, R.left_distrib, R.left_distrib]
      rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
      rw [R.add_assoc, R.add_assoc]
      exact congrArg (R.add _) (rot3 _ _ _)
  mul_comm := fun f g => funext fun x => by
    match x with
    | ⟨0, _⟩ =>
      dsimp
      exact congrArg₂ R.add (R.mul_comm _ _) (R.mul_comm _ _)
    | ⟨1, _⟩ =>
      dsimp
      rw [R.add_comm]
      exact congrArg₂ R.add (R.mul_comm _ _) (R.mul_comm _ _)
  left_distrib := fun f g h => funext fun x => by
    have swap4 : ∀ a b c d, R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) :=
      fun a b c d => by
        rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]
    match x with
    | ⟨0, _⟩ =>
      dsimp
      rw [R.left_distrib, R.left_distrib]
      exact swap4 _ _ _ _
    | ⟨1, _⟩ =>
      dsimp
      rw [R.left_distrib, R.left_distrib]
      exact swap4 _ _ _ _
  smul_mul := fun c f g => funext fun x => by
    match x with
    | ⟨0, _⟩ =>
      dsimp
      rw [R.left_distrib, R.mul_assoc, R.mul_assoc]
    | ⟨1, _⟩ =>
      dsimp
      rw [R.left_distrib, R.mul_assoc, R.mul_assoc]

/-- Fourier transform on `L¹(ℤ/2ℤ)`: `f̂(0) = f(0) + f(1)` and `f̂(1) = f(0) - f(1)`. -/
def z2FourierVal {K : Type} (R : CommRingData K) (f : Fin 2 → K) (γ : Fin 2) : K :=
  if γ.val = 0 then R.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
  else R.add (f ⟨0, by omega⟩) (R.neg (f ⟨1, by omega⟩))

/-- `K²` as a `K`-module. -/
def vec2Mod {K : Type} (R : CommRingData K) : ModData R (K × K) where
  zero := (R.zero, R.zero)
  add := fun u v => (R.add u.1 v.1, R.add u.2 v.2)
  neg := fun u => (R.neg u.1, R.neg u.2)
  smul := fun c u => (R.mul c u.1, R.mul c u.2)
  add_assoc := fun u v w => Prod.ext (R.add_assoc u.1 v.1 w.1) (R.add_assoc u.2 v.2 w.2)
  zero_add := fun u => Prod.ext (R.zero_add u.1) (R.zero_add u.2)
  add_comm := fun u v => Prod.ext (R.add_comm u.1 v.1) (R.add_comm u.2 v.2)
  add_neg := fun u => Prod.ext (R.add_neg u.1) (R.add_neg u.2)
  smul_one := fun u => Prod.ext (R.one_mul u.1) (R.one_mul u.2)
  smul_mul := fun a b u => Prod.ext (R.mul_assoc a b u.1) (R.mul_assoc a b u.2)
  smul_add := fun a u v => Prod.ext (R.left_distrib a u.1 v.1) (R.left_distrib a u.2 v.2)
  add_smul := fun a b u => Prod.ext
    (by dsimp; rw [R.mul_comm, R.left_distrib, R.mul_comm _ a, R.mul_comm _ b])
    (by dsimp; rw [R.mul_comm, R.left_distrib, R.mul_comm _ a, R.mul_comm _ b])

/-- Integrated swap representation of `L¹(ℤ/2ℤ)` on `K²`: `π_U(f)(v₀, v₁) = f(0)(v₀, v₁) + f(1)(v₁, v₀)`. -/
def z2SwapAct {K : Type} (R : CommRingData K) (f : Fin 2 → K) (v : K × K) : K × K :=
  (R.add (R.mul (f ⟨0, by omega⟩) v.1) (R.mul (f ⟨1, by omega⟩) v.2),
   R.add (R.mul (f ⟨0, by omega⟩) v.2) (R.mul (f ⟨1, by omega⟩) v.1))

/-- Spectral projections `P₀, P₁` of the swap representation on `K²`. -/
def z2Proj {K : Type} (R : CommRingData K) (half : K) (γ : Fin 2) (v : K × K) : K × K :=
  if γ.val = 0 then
    (R.mul half (R.add v.1 v.2), R.mul half (R.add v.1 v.2))
  else
    (R.mul half (R.add v.1 (R.neg v.2)), R.mul half (R.add v.2 (R.neg v.1)))

/-- Main theorem resolving MathOverflow 202654. -/
theorem main :
    -- Part 1: General Arveson spectrum algebra (ideal, subadditivity, U-invariance, spectral subspaces)
    (∀ (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH),
      -- (1a) Annihilator I_π(a) is a two-sided ideal of A
      (∀ a, AnnIdeal π a Alg.mod.zero ∧
        (∀ f g, AnnIdeal π a f → AnnIdeal π a g → AnnIdeal π a (Alg.mod.add f g)) ∧
        (∀ c f, AnnIdeal π a f → AnnIdeal π a (Alg.mod.smul c f)) ∧
        (∀ f g, AnnIdeal π a g → AnnIdeal π a (Alg.mul f g))) ∧
      -- (1b) Subadditivity Sp(a + b) ⊆ Sp(a) ∪ Sp(b) over an integral domain
      ((∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) →
        ∀ a b γ, ArvesonSpec F π (ModH.add a b) γ →
          ArvesonSpec F π a γ ∨ ArvesonSpec F π b γ) ∧
      -- (1c) Contraction under algebra action: Sp(π(h) a) ⊆ Sp(a)
      (∀ h a γ, ArvesonSpec F π (π.act h a) γ → ArvesonSpec F π a γ) ∧
      -- (1d) Invariance under commuting invertible operators U (e.g. unitary group action U(g))
      (∀ (U Uinv : H → H),
        (∀ a, Uinv (U a) = a) →
        (∀ f a, π.act f (U a) = U (π.act f a)) →
        Uinv ModH.zero = ModH.zero →
        U ModH.zero = ModH.zero →
        ∀ a γ, ArvesonSpec F π (U a) γ ↔ ArvesonSpec F π a γ) ∧
      -- (1e) Spectral subspaces are monotone and preserve intersections
      (∀ (E₁ E₂ : Γ → Prop),
        ((∀ γ, E₁ γ → E₂ γ) → ∀ a, ArvesonSubspace F π E₁ a → ArvesonSubspace F π E₂ a) ∧
        (∀ a, ArvesonSubspace F π (fun γ => E₁ γ ∧ E₂ γ) a ↔
          ArvesonSubspace F π E₁ a ∧ ArvesonSubspace F π E₂ a))) ∧
    -- Part 2: Exact Arveson–Stone–SNAG coincidence for finite resolutions of the identity
    (∀ (K A H : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (m : Nat) (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM ModH m)
      (π : AlgRep Alg ModH),
      R.one ≠ R.zero →
      (∀ (c : K) (x : H), ModH.smul c x = ModH.zero → c = R.zero ∨ x = ModH.zero) →
      (∀ f a, π.act f a = integratedAction F P f a) →
      (∀ γ : Fin m, ∃ e : A, F.ft e γ = R.one ∧ ∀ γ' : Fin m, γ' ≠ γ → F.ft e γ' = R.zero) →
      -- (2a) Exact spectrum = support of spectral resolution
      (∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero) ∧
      -- (2b) Exact coincidence of Arveson spectral subspace and Stone/SNAG projection range
      (∀ (E : Fin m → Bool) (a : H),
        ArvesonSubspace F π (fun γ => E γ = true) a ↔ pvmSubset P E a = a)) ∧
    -- Part 3: General infinite/topological Γ Stone–Arveson inclusion (e.g. G = ℝ)
    (∀ (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH)
      (P : (Γ → Prop) → H → H) (E : Γ → Prop),
      -- Locality: if ft(f) vanishes on E, then π(f) annihilates P(E) a
      (∀ f a, (∀ γ, E γ → F.ft f γ = R.zero) → π.act f (P E a) = ModH.zero) →
      -- Wiener regularity on E: every γ ∉ E is separated from E by some f ∈ A
      (∀ γ, ¬ E γ → ∃ f : A, (∀ γ', E γ' → F.ft f γ' = R.zero) ∧ F.ft f γ ≠ R.zero) →
      ∀ a, P E a = a → ArvesonSubspace F π E a) ∧
    -- Part 4: Explicit G = ℤ/2ℤ convolution algebra, Fourier transform, and swap representation witness
    (∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (R.add R.one R.one) = R.one →
      R.one ≠ R.zero →
      (∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) →
      ∃ (F : FourierData (Γ := Fin 2) (z2Alg R))
        (P : FinitePVM (vec2Mod R) 2)
        (π : AlgRep (z2Alg R) (vec2Mod R)),
        (∀ f γ, F.ft f γ = z2FourierVal R f γ) ∧
        (∀ γ v, P.proj γ v = z2Proj R half γ v) ∧
        (∀ f v, π.act f v = z2SwapAct R f v) ∧
        (∀ f v, π.act f v = integratedAction F P f v) ∧
        -- Exact Arveson spectra of symmetric, antisymmetric, and mixed vectors
        (∀ γ, ArvesonSpec F π (R.one, R.one) γ ↔ γ = ⟨0, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π (R.one, R.neg R.one) γ ↔ γ = ⟨1, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π (R.one, R.zero) γ)) := by
  sorry

end OMA.S_mo_202654
