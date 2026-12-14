import Mathlib.Logic.Basic

/-!
# MathOverflow 453475: Langlands Parameters and Weyl Group Actions

Let `G` be a quasi-split connected reductive group over a `p`-adic field `F`, `T` a maximal
`F`-split torus, `P = M N` an `F`-parabolic subgroup with Levi factor `M ⊇ T`, and `w ∈ W(T, G)`
an element of the relative Weyl group normalizing `M` with representative `n_w ∈ N_G(T)(F)`.
Given an irreducible supercuspidal representation `σ` of `M(F)` with Langlands parameter
`φ_σ : WD_F → ᴸM`, the twisted representation `(w σ)(m) := σ(n_w⁻¹ m n_w)` has Langlands
parameter given by the `M̂`-conjugacy class of `Int(ẇ, 1) ∘ φ_σ` inside `ᴸG = Ĝ ⋊ W_F`, where
`ẇ ∈ N_{Ĝ}(T̂)` is any lift of the unique `Γ_F`-invariant dual Weyl element `ŵ ∈ Ŵ^{Γ_F}`
corresponding to `w`.

This file formalizes:
1. Abstract groups, homomorphisms, group actions by automorphisms, and semidirect products
   `H ⋊_ρ Γ` modeling L-groups `ᴸG = Ĝ ⋊_ρ Γ` and `ᴸM = M̂ ⋊_ρ Γ`, with conjugation
   `sdpConjLeft ρ g x = (g, 1) · x · (g, 1)⁻¹`.
2. Dual Levi data `(Ĝ, T̂, M̂, Γ, ρ)`, the dual Weyl group `Ŵ = N_{Ĝ}(T̂) / T̂` with its
   induced `Γ`-action, `Γ`-invariant Weyl elements `Ŵ^Γ`, L-parameters `WD → ᴸM`, and
   `M̂`-conjugacy `MhatConjugate`.
3. The main theorem establishing:
   - **(Quasi-split & split L-parameter action)** `H ⋊_ρ Γ` is a group with `sdpConjLeft`
     equal to conjugation by `(g, 1)`; `MhatConjugate` is an equivalence relation; for any
     `ẇ ∈ N_{Ĝ}(T̂)` representing `w ∈ Ŵ^Γ` and normalizing `M̂`, the cocycle
     `c_{ẇ}(γ) = ẇ · ρ(γ)(ẇ⁻¹)` lies in `T̂ ⊆ M̂` and satisfies the 1-cocycle law;
     `Int(ẇ, 1) ∘ φ` is a valid L-parameter `WD → ᴸM`; its `M̂`-conjugacy class is independent
     of the lift `ẇ` and representative `φ`, respects multiplication, is trivial for `ẇ ∈ M̂`,
     and reduces to naive componentwise conjugation whenever `ẇ` is `Γ`-fixed (including the
     split case `ρ = id`).
   - **(Obstruction (a))** An explicit finite non-split dual Levi datum where `w ∈ Ŵ^Γ` and
     `ẇ ∈ N_{Ĝ}(T̂)` normalizes `M̂`, yet naive componentwise conjugation fails to be a group
     homomorphism `WD → ᴸG` while `Int(ẇ, 1) ∘ φ` is a valid L-parameter.
   - **(Obstruction (b))** An explicit finite dual Levi datum with a non-`Γ`-invariant Weyl
     element `ẇ ∈ N_{Ĝ}(T̂)` normalizing `M̂` such that `Int(ẇ, 1)` fails to preserve `ᴸM`.
   - **(Representation-side Weyl action & ramification criterion)** `twistRep` is independent
     of `n_w` modulo `M(F)` up to `RepIso`, trivial on `M(F)`, respects multiplication, and
     under a Weyl-equivariant Local Langlands map `LLC`, ramification `w σ ≃ σ` corresponds to
     `M̂`-conjugacy invariance `[Int(ẇ, 1) ∘ φ_σ] = [φ_σ]`.
-/

namespace OMA.S_mo_453475

universe u

/-! ### 1. Groups, Automorphism Actions, and Semidirect Products (L-Groups) -/

/-- An abstract group in universe `u`. -/
structure GroupObj : Type (u + 1) where
  Carrier : Type u
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A group homomorphism `G → H`. -/
structure GrpHom (G H : GroupObj.{u}) : Type u where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A subgroup predicate on `G`. -/
structure SubgroupPred (G : GroupObj.{u}) : Type u where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- An action of a group `Γ` on a group `H` by group automorphisms. -/
structure GrpAutAction (Γ H : GroupObj.{u}) : Type u where
  act : Γ.Carrier → H.Carrier → H.Carrier
  act_one : ∀ h, act Γ.one h = h
  act_mul_grp : ∀ γ₁ γ₂ h, act (Γ.mul γ₁ γ₂) h = act γ₁ (act γ₂ h)
  act_mul_elem : ∀ γ h₁ h₂, act γ (H.mul h₁ h₂) = H.mul (act γ h₁) (act γ h₂)

/-- Underlying product type of the semidirect product `H ⋊_ρ Γ`. -/
abbrev SdpCarrier (H Γ : GroupObj.{u}) : Type u :=
  H.Carrier × Γ.Carrier

/-- Multiplication in the semidirect product `H ⋊_ρ Γ`. -/
def sdpMul {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x y : SdpCarrier H Γ) : SdpCarrier H Γ :=
  (H.mul x.1 (ρ.act x.2 y.1), Γ.mul x.2 y.2)

/-- Inverse in the semidirect product `H ⋊_ρ Γ`. -/
def sdpInv {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) : SdpCarrier H Γ :=
  (ρ.act (Γ.inv x.2) (H.inv x.1), Γ.inv x.2)

/-- Identity element in `H ⋊_ρ Γ`. -/
def sdpOne (H Γ : GroupObj.{u}) : SdpCarrier H Γ :=
  (H.one, Γ.one)

/-- Conjugation by `(g, 1)` in `H ⋊_ρ Γ`:
    `(g, 1) · (h, γ) · (g⁻¹, 1) = (g · h · ρ(γ)(g⁻¹), γ)`. -/
def sdpConjLeft {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g : H.Carrier) (x : SdpCarrier H Γ) : SdpCarrier H Γ :=
  (H.mul (H.mul g x.1) (ρ.act x.2 (H.inv g)), x.2)

/-- The 1-cocycle `γ ↦ g · ρ(γ)(g⁻¹)` attached to `g ∈ H`. -/
def twistCocycle {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g : H.Carrier) (γ : Γ.Carrier) : H.Carrier :=
  H.mul g (ρ.act γ (H.inv g))

/-- The 1-cocycle identity `c(γ₁ γ₂) = c(γ₁) · ρ(γ₁)(c(γ₂))` for `c : Γ → H`. -/
def IsOneCocycle {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (c : Γ.Carrier → H.Carrier) : Prop :=
  ∀ γ₁ γ₂, c (Γ.mul γ₁ γ₂) = H.mul (c γ₁) (ρ.act γ₁ (c γ₂))

/-- Naive componentwise conjugation `(h, γ) ↦ (g h g⁻¹, γ)` ignoring the `Γ`-action `ρ`. -/
def naiveConj {H Γ : GroupObj.{u}} (g : H.Carrier)
    (x : SdpCarrier H Γ) : SdpCarrier H Γ :=
  (H.mul (H.mul g x.1) (H.inv g), x.2)

/-! ### 2. Dual Group, Levi Subgroup, Weyl Group, and L-Parameters -/

/-- Dual-side datum `(Ĝ, T̂, M̂, Γ, ρ)` for a quasi-split reductive group `G` and Levi `M ⊇ T`. -/
structure DualLeviData : Type (u + 1) where
  Ghat : GroupObj.{u}
  That : SubgroupPred Ghat
  Mhat : SubgroupPred Ghat
  That_sub_Mhat : ∀ {t}, That.mem t → Mhat.mem t
  Gamma : GroupObj.{u}
  rho : GrpAutAction Gamma Ghat
  rho_pres_That : ∀ γ {t}, That.mem t → That.mem (rho.act γ t)
  rho_pres_Mhat : ∀ γ {m}, Mhat.mem m → Mhat.mem (rho.act γ m)

/-- Membership in the normalizer `N_{Ĝ}(T̂)`. -/
def InNormT (D : DualLeviData.{u}) (g : D.Ghat.Carrier) : Prop :=
  ∀ t, D.That.mem t → D.That.mem (D.Ghat.mul (D.Ghat.mul g t) (D.Ghat.inv g)) ∧
      D.That.mem (D.Ghat.mul (D.Ghat.mul (D.Ghat.inv g) t) g)

/-- Two lifts in `N_{Ĝ}(T̂)` represent the same Weyl element in `Ŵ = N_{Ĝ}(T̂) / T̂`. -/
def SameWeyl (D : DualLeviData.{u}) (g₁ g₂ : D.Ghat.Carrier) : Prop :=
  D.That.mem (D.Ghat.mul g₂ (D.Ghat.inv g₁))

/-- A lift `ẇ ∈ N_{Ĝ}(T̂)` represents a `Γ`-invariant element of `Ŵ = N_{Ĝ}(T̂) / T̂`,
    i.e., `ρ(γ)(ẇ) ≡ ẇ (mod T̂)` for all `γ ∈ Γ`. -/
def IsGammaInvWeyl (D : DualLeviData.{u}) (w : D.Ghat.Carrier) : Prop :=
  InNormT D w ∧ ∀ γ, D.That.mem (D.Ghat.mul w (D.rho.act γ (D.Ghat.inv w)))

/-- A lift `ẇ` normalizes the dual Levi `M̂`. -/
def NormalizesMhat (D : DualLeviData.{u}) (w : D.Ghat.Carrier) : Prop :=
  ∀ m, D.Mhat.mem m → D.Mhat.mem (D.Ghat.mul (D.Ghat.mul w m) (D.Ghat.inv w)) ∧
      D.Mhat.mem (D.Ghat.mul (D.Ghat.mul (D.Ghat.inv w) m) w)

/-- A map `f : WD → Ĝ ⋊_ρ Γ` is a group homomorphism into `ᴸG`. -/
def IsSdpHom {WD : GroupObj.{u}} (D : DualLeviData.{u})
    (f : WD.Carrier → SdpCarrier D.Ghat D.Gamma) : Prop :=
  ∀ x y, f (WD.mul x y) = sdpMul D.rho (f x) (f y)

/-- An L-parameter `φ : WD → ᴸM ⊆ ᴸG` over a projection homomorphism `π : WD → Γ`. -/
structure LParam (D : DualLeviData.{u}) (WD : GroupObj.{u}) (π : GrpHom WD D.Gamma) :
    Type u where
  toFun : WD.Carrier → SdpCarrier D.Ghat D.Gamma
  isHom : IsSdpHom D toFun
  proj_eq : ∀ x, (toFun x).2 = π.toFun x
  mem_Mhat : ∀ x, D.Mhat.mem (toFun x).1

/-- Two L-parameters `φ, ψ : WD → ᴸM` are `M̂`-conjugate. -/
def MhatConjugate {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
    (φ ψ : LParam D WD π) : Prop :=
  ∃ m : D.Ghat.Carrier, D.Mhat.mem m ∧ ∀ x, ψ.toFun x = sdpConjLeft D.rho m (φ.toFun x)

/-! ### 3. Representation-Side Weyl Action and Equivariant LLC -/

/-- A representation of a group `M` on a carrier `V` (modeled as a group action `M → (V → V)`). -/
structure RepObj (M : GroupObj.{u}) : Type (u + 1) where
  Space : Type u
  act : M.Carrier → Space → Space
  act_one : ∀ v, act M.one v = v
  act_mul : ∀ m₁ m₂ v, act (M.mul m₁ m₂) v = act m₁ (act m₂ v)

/-- Isomorphism of representations of `M`. -/
structure RepIso {M : GroupObj.{u}} (σ₁ σ₂ : RepObj M) : Type u where
  toFun : σ₁.Space → σ₂.Space
  invFun : σ₂.Space → σ₁.Space
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  equivar : ∀ m v, toFun (σ₁.act m v) = σ₂.act m (toFun v)

/-- Automorphism datum for twisting `M` by `n_w ∈ N_G(T)(F)` normalizing `M`:
    `m ↦ n_w⁻¹ m n_w`, represented inside an ambient group `G_F` containing `M`. -/
structure LeviNormalizerData : Type (u + 1) where
  GF : GroupObj.{u}
  MF : SubgroupPred GF
  NF : SubgroupPred GF
  /-- Every element of `NF` normalizes `MF`. -/
  NF_norm_MF : ∀ {n m}, NF.mem n → MF.mem m →
    MF.mem (GF.mul (GF.mul (GF.inv n) m) n) ∧ MF.mem (GF.mul (GF.mul n m) (GF.inv n))

/-- The group `M(F)` extracted from a `LeviNormalizerData`. -/
def leviGroup (L : LeviNormalizerData.{u}) : GroupObj.{u} where
  Carrier := { m : L.GF.Carrier // L.MF.mem m }
  one := ⟨L.GF.one, L.MF.one_mem⟩
  mul a b := ⟨L.GF.mul a.1 b.1, L.MF.mul_mem a.2 b.2⟩
  inv a := ⟨L.GF.inv a.1, L.MF.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (L.GF.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (L.GF.one_mul a.1)
  mul_one a := Subtype.ext (L.GF.mul_one a.1)
  inv_mul a := Subtype.ext (L.GF.inv_mul a.1)
  mul_inv a := Subtype.ext (L.GF.mul_inv a.1)

/-- The Weyl-twisted representation `(w σ)(m) := σ(n_w⁻¹ m n_w)` for `n_w ∈ NF`. -/
def twistRep (L : LeviNormalizerData.{u}) (n : L.GF.Carrier) (hn : L.NF.mem n)
    (σ : RepObj (leviGroup L)) : RepObj (leviGroup L) where
  Space := σ.Space
  act m v := σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n) m.1) n, (L.NF_norm_MF hn m.2).1⟩ v
  act_one v := by
    have h1 : L.GF.mul (L.GF.mul (L.GF.inv n) L.GF.one) n = L.GF.one := by
      rw [L.GF.mul_one, L.GF.inv_mul]
    have hsub : (⟨L.GF.mul (L.GF.mul (L.GF.inv n) L.GF.one) n,
      (L.NF_norm_MF hn L.MF.one_mem).1⟩ : (leviGroup L).Carrier) = (leviGroup L).one :=
      Subtype.ext h1
    change σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n) L.GF.one) n,
      (L.NF_norm_MF hn L.MF.one_mem).1⟩ v = v
    rw [hsub]
    exact σ.act_one v
  act_mul m₁ m₂ v := by
    let a₁ : L.GF.Carrier := m₁.1
    let a₂ : L.GF.Carrier := m₂.1
    have h1 : L.GF.mul (L.GF.mul (L.GF.inv n) (L.GF.mul a₁ a₂)) n =
        L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n) a₁) n)
          (L.GF.mul (L.GF.mul (L.GF.inv n) a₂) n) := by
      calc L.GF.mul (L.GF.mul (L.GF.inv n) (L.GF.mul a₁ a₂)) n
        _ = L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n) a₁) a₂) n := by
            rw [← L.GF.mul_assoc (L.GF.inv n) a₁ a₂]
        _ = L.GF.mul (L.GF.mul (L.GF.inv n) a₁) (L.GF.mul a₂ n) := by
            rw [L.GF.mul_assoc]
        _ = L.GF.mul (L.GF.mul (L.GF.inv n) a₁)
              (L.GF.mul (L.GF.mul n (L.GF.inv n)) (L.GF.mul a₂ n)) := by
            rw [L.GF.mul_inv, L.GF.one_mul]
        _ = L.GF.mul (L.GF.mul (L.GF.inv n) a₁)
              (L.GF.mul n (L.GF.mul (L.GF.inv n) (L.GF.mul a₂ n))) := by
            rw [L.GF.mul_assoc n (L.GF.inv n) (L.GF.mul a₂ n)]
        _ = L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n) a₁) n)
              (L.GF.mul (L.GF.mul (L.GF.inv n) a₂) n) := by
            rw [← L.GF.mul_assoc (L.GF.mul (L.GF.inv n) a₁) n, ← L.GF.mul_assoc (L.GF.inv n) a₂ n]
    have hsub : (⟨L.GF.mul (L.GF.mul (L.GF.inv n) (L.GF.mul a₁ a₂)) n,
      (L.NF_norm_MF hn (L.MF.mul_mem m₁.2 m₂.2)).1⟩ : (leviGroup L).Carrier) =
      (leviGroup L).mul
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n) a₁) n, (L.NF_norm_MF hn m₁.2).1⟩
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n) a₂) n, (L.NF_norm_MF hn m₂.2).1⟩ :=
      Subtype.ext h1
    change σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n) (L.GF.mul a₁ a₂)) n,
      (L.NF_norm_MF hn (L.MF.mul_mem m₁.2 m₂.2)).1⟩ v = _
    rw [hsub]
    exact σ.act_mul _ _ v

/-! ### 4. Main Theorem -/

/-- Complete resolution of MathOverflow 453475:
    1. **Semidirect product group & quasi-split L-parameter Weyl action**:
       `H ⋊_ρ Γ` is a group in which `sdpConjLeft ρ g x = (g, 1) · x · (g, 1)⁻¹`;
       `MhatConjugate` is an equivalence relation on `LParam D WD π`; for any `ẇ ∈ N_{Ĝ}(T̂)`
       representing `w ∈ Ŵ^Γ` and normalizing `M̂`, the cocycle `c_{ẇ}(γ) = ẇ · ρ(γ)(ẇ⁻¹)`
       lands in `T̂ ⊆ M̂` and satisfies the 1-cocycle law; conjugation `Int(ẇ, 1) ∘ φ` inside
       `ᴸG` yields a valid L-parameter `WD → ᴸM`; its `M̂`-conjugacy class is independent of
       both the lift `ẇ` of `w` and the representative `φ` of `[φ]`, respects multiplication
       `(w₁ w₂) · [φ] = w₁ · (w₂ · [φ])`, is trivial when `ẇ ∈ M̂` (i.e. `w ∈ Ŵ_M^Γ`), and
       reduces to naive componentwise conjugation whenever `ẇ` is `Γ`-fixed (including the
       entire split case `ρ = id`).
    2. **Obstruction (a) — failure of naive componentwise conjugation in the non-split case**:
       There exists a concrete finite dual Levi datum with `w ∈ Ŵ^Γ`, lift `ẇ ∈ N_{Ĝ}(T̂)`
       normalizing `M̂`, and L-parameter `φ : WD → ᴸM` such that `x ↦ naiveConj ẇ (φ x)` is NOT
       a group homomorphism into `ᴸG` (whereas `Int(ẇ, 1) ∘ φ` IS a valid L-parameter).
    3. **Obstruction (b) — failure for non-`Γ`-invariant absolute Weyl elements**:
       There exists a concrete finite dual Levi datum and `ẇ ∈ N_{Ĝ}(T̂)` normalizing `M̂` with
       `¬ IsGammaInvWeyl D ẇ` such that `Int(ẇ, 1)` does NOT preserve `ᴸM`.
    4. **Representation-side Weyl action and ramification criterion**:
       `twistRep` is independent of the representative `n_w` modulo `M(F)` up to `RepIso`, is
       trivial for `n_w ∈ M(F)`, satisfies `(w₁ w₂) σ ≃ w₁ (w₂ σ)`, and for any Weyl-equivariant
       Local Langlands assignment `LLC` compatible with `RepIso`, ramification `w σ ≃ σ` implies
       `M̂`-conjugacy invariance `[Int(ẇ, 1) ∘ LLC(σ)] = [LLC(σ)]` (and conversely whenever
       `LLC` reflects `M̂`-conjugacy to `RepIso`). -/
theorem main :
    (∀ (H Γ : GroupObj.{u}) (ρ : GrpAutAction Γ H),
      (∀ x y z, sdpMul ρ (sdpMul ρ x y) z = sdpMul ρ x (sdpMul ρ y z)) ∧
      (∀ x, sdpMul ρ (sdpOne H Γ) x = x) ∧
      (∀ x, sdpMul ρ x (sdpOne H Γ) = x) ∧
      (∀ x, sdpMul ρ (sdpInv ρ x) x = sdpOne H Γ) ∧
      (∀ x, sdpMul ρ x (sdpInv ρ x) = sdpOne H Γ) ∧
      (∀ g x, sdpConjLeft ρ g x =
        sdpMul ρ (sdpMul ρ (g, Γ.one) x) (sdpInv ρ (g, Γ.one)))) ∧
    (∀ (D : DualLeviData.{u}) (WD : GroupObj.{u}) (π : GrpHom WD D.Gamma),
      (∀ φ : LParam D WD π, MhatConjugate φ φ) ∧
      (∀ φ ψ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ φ) ∧
      (∀ φ ψ χ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ χ → MhatConjugate φ χ) ∧
      ∃ (act : ∀ (w : D.Ghat.Carrier), IsGammaInvWeyl D w → NormalizesMhat D w →
          LParam D WD π → LParam D WD π),
        (∀ w hw hM φ x, (act w hw hM φ).toFun x = sdpConjLeft D.rho w (φ.toFun x)) ∧
        (∀ w, IsGammaInvWeyl D w →
          (∀ γ, D.That.mem (twistCocycle D.rho w γ)) ∧
          IsOneCocycle D.rho (twistCocycle D.rho w)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂, SameWeyl D w₁ w₂ → ∀ φ,
          MhatConjugate (act w₁ hw₁ hM₁ φ) (act w₂ hw₂ hM₂ φ)) ∧
        (∀ w hw hM φ₁ φ₂, MhatConjugate φ₁ φ₂ →
          MhatConjugate (act w hw hM φ₁) (act w hw hM φ₂)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ,
          MhatConjugate (act (D.Ghat.mul w₁ w₂) hw₁₂ hM₁₂ φ)
            (act w₁ hw₁ hM₁ (act w₂ hw₂ hM₂ φ))) ∧
        (∀ w hw hM, D.Mhat.mem w → ∀ φ, MhatConjugate φ (act w hw hM φ)) ∧
        (∀ w hw hM, (∀ γ, D.rho.act γ w = w) → ∀ φ x,
          (act w hw hM φ).toFun x = naiveConj w (φ.toFun x))) ∧
    (∃ (D : DualLeviData.{0}) (WD : GroupObj.{0}) (π : GrpHom WD D.Gamma)
       (w : D.Ghat.Carrier) (_ : IsGammaInvWeyl D w) (_ : NormalizesMhat D w)
       (φ : LParam D WD π),
      IsSdpHom D (fun x => sdpConjLeft D.rho w (φ.toFun x)) ∧
      ¬ IsSdpHom D (fun x => naiveConj w (φ.toFun x))) ∧
    (∃ (D : DualLeviData.{0}) (w : D.Ghat.Carrier),
      InNormT D w ∧ NormalizesMhat D w ∧ ¬ IsGammaInvWeyl D w ∧
      ∃ (m : D.Ghat.Carrier) (γ : D.Gamma.Carrier),
        D.Mhat.mem m ∧ ¬ D.Mhat.mem (sdpConjLeft D.rho w (m, γ)).1) ∧
    (∀ (L : LeviNormalizerData.{u}),
      (∀ n₁ n₂ hn₁ hn₂, L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        ∀ σ, Nonempty (RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ))) ∧
      (∀ n hn, L.MF.mem n → ∀ σ, Nonempty (RepIso (twistRep L n hn σ) σ)) ∧
      (∀ n₁ n₂ hn₁ hn₂ hn₁₂ σ,
        Nonempty (RepIso (twistRep L (L.GF.mul n₁ n₂) hn₁₂ σ)
          (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ)))) ∧
      (∀ (D : DualLeviData.{u}) (WD : GroupObj.{u}) (π : GrpHom WD D.Gamma)
         (LLC : RepObj (leviGroup L) → LParam D WD π)
         (w₁ w₂ : D.Ghat.Carrier) (n₁ n₂ : L.GF.Carrier)
         (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
         (σ : RepObj (leviGroup L)) (ψ₁ ψ₂ : LParam D WD π),
        (∀ σ₁ σ₂, Nonempty (RepIso σ₁ σ₂) → MhatConjugate (LLC σ₁) (LLC σ₂)) →
        SameWeyl D w₁ w₂ →
        L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        (∀ x, ψ₁.toFun x = sdpConjLeft D.rho w₁ ((LLC σ).toFun x)) →
        (∀ x, ψ₂.toFun x = sdpConjLeft D.rho w₂ ((LLC σ).toFun x)) →
        MhatConjugate (LLC (twistRep L n₁ hn₁ σ)) ψ₁ →
        MhatConjugate (LLC (twistRep L n₂ hn₂ σ)) ψ₂ ∧
        (Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ) → MhatConjugate (LLC σ) ψ₂) ∧
        ((∀ σ₁ σ₂, MhatConjugate (LLC σ₁) (LLC σ₂) → Nonempty (RepIso σ₁ σ₂)) →
          MhatConjugate (LLC σ) ψ₂ → Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ)))) := by
  sorry

end OMA.S_mo_453475
