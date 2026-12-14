import Mathlib.Tactic.Ring

namespace OMA.S_mo_412058

/-!
# Koszul Complex of a Right D-Module (mo-412058)

For a smooth variety `X` with structure sheaf `R = O_X`, differential operators `D = D_X`,
tangent sheaf `Θ = Θ_X`, and a right `D_X`-module `M`, the Koszul complex
`Kos(M) = M ⊗_{O_X} dR(D_X) ⊗_{O_X} K_X^{-1} ≅ M ⊗_{O_X} ∧^• Θ_X ⊗_{O_X} D_X`
has an explicit Chevalley-Eilenberg-Spencer differential commuting with the right `D_X`-action
(by right multiplication on the `D_X` factor) and with any commuting left action on `M`, and
forms an exact resolution of `M` in every dimension `n`.
-/

/-- A Lie-Rinehart algebra of derivations `Θ` over a commutative ring `R` embedded into an
associative ring of differential operators `D`. -/
structure DiffOpAlg (R D Θ : Type) [CommRing R] [Ring D] [AddCommGroup Θ] where
  ι : R → D
  ι_one : ι 1 = 1
  ι_add : ∀ f g, ι (f + g) = ι f + ι g
  ι_mul : ∀ f g, ι (f * g) = ι f * ι g
  smulΘ : R → Θ → Θ
  smulΘ_one : ∀ ξ, smulΘ 1 ξ = ξ
  smulΘ_add_left : ∀ f g ξ, smulΘ (f + g) ξ = smulΘ f ξ + smulΘ g ξ
  smulΘ_add_right : ∀ f ξ η, smulΘ f (ξ + η) = smulΘ f ξ + smulΘ f η
  smulΘ_mul : ∀ f g ξ, smulΘ (f * g) ξ = smulΘ f (smulΘ g ξ)
  actR : Θ → R → R
  actR_add_left : ∀ ξ η f, actR (ξ + η) f = actR ξ f + actR η f
  actR_smul_left : ∀ f ξ g, actR (smulΘ f ξ) g = f * actR ξ g
  actR_add_right : ∀ ξ f g, actR ξ (f + g) = actR ξ f + actR ξ g
  actR_leibniz : ∀ ξ f g, actR ξ (f * g) = actR ξ f * g + f * actR ξ g
  bracket : Θ → Θ → Θ
  bracket_antisymm : ∀ ξ η, bracket ξ η = -bracket η ξ
  bracket_self : ∀ ξ, bracket ξ ξ = 0
  bracket_add_left : ∀ ξ₁ ξ₂ η, bracket (ξ₁ + ξ₂) η = bracket ξ₁ η + bracket ξ₂ η
  bracket_add_right : ∀ ξ η₁ η₂, bracket ξ (η₁ + η₂) = bracket ξ η₁ + bracket ξ η₂
  emb : Θ → D
  emb_add : ∀ ξ η, emb (ξ + η) = emb ξ + emb η
  emb_smul : ∀ f ξ, emb (smulΘ f ξ) = ι f * emb ξ
  emb_comm_R : ∀ ξ f, emb ξ * ι f - ι f * emb ξ = ι (actR ξ f)
  emb_bracket : ∀ ξ η, emb ξ * emb η - emb η * emb ξ = emb (bracket ξ η)

/-- A right `D`-module `M`. -/
structure RightDMod (D M : Type) [Ring D] [AddCommGroup M] where
  rmul : M → D → M
  rmul_one : ∀ m, rmul m 1 = m
  rmul_mul : ∀ m P Q, rmul m (P * Q) = rmul (rmul m P) Q
  rmul_add_left : ∀ m₁ m₂ P, rmul (m₁ + m₂) P = rmul m₁ P + rmul m₂ P
  rmul_add_right : ∀ m P Q, rmul m (P + Q) = rmul m P + rmul m Q
  rmul_zero_left : ∀ P, rmul 0 P = 0
  rmul_zero_right : ∀ m, rmul m 0 = 0

/-- An `R`-balanced biadditive pairing out of `M ⊗_R D`. -/
structure Balanced0 {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] (A : DiffOpAlg R D Θ) (MM : RightDMod D M) where
  eval : M → D → G
  add_left : ∀ m₁ m₂ P, eval (m₁ + m₂) P = eval m₁ P + eval m₂ P
  add_right : ∀ m P Q, eval m (P + Q) = eval m P + eval m Q
  zero_left : ∀ P, eval 0 P = 0
  zero_right : ∀ m, eval m 0 = 0
  balanced : ∀ m f P, eval (MM.rmul m (A.ι f)) P = eval m (A.ι f * P)

/-- An `R`-balanced triadditive pairing out of `M ⊗_R Θ ⊗_R D`. -/
structure Balanced1 {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] (A : DiffOpAlg R D Θ) (MM : RightDMod D M) where
  eval : M → Θ → D → G
  add_m : ∀ m₁ m₂ ξ P, eval (m₁ + m₂) ξ P = eval m₁ ξ P + eval m₂ ξ P
  add_ξ : ∀ m ξ₁ ξ₂ P, eval m (ξ₁ + ξ₂) P = eval m ξ₁ P + eval m ξ₂ P
  add_P : ∀ m ξ P Q, eval m ξ (P + Q) = eval m ξ P + eval m ξ Q
  zero_ξ : ∀ m P, eval m 0 P = 0
  bal_left : ∀ m f ξ P, eval (MM.rmul m (A.ι f)) ξ P = eval m (A.smulΘ f ξ) P
  bal_right : ∀ m f ξ P, eval m (A.smulΘ f ξ) P = eval m ξ (A.ι f * P)

/-- Degree-1 Koszul differential parameterized by sign `s : Int`:
`δ₁^(s)(m ⊗ ξ ⊗ P) = (m · ξ) ⊗ P + s · (m ⊗ (ξ · P))`. -/
def kosDiff1Sign {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] (A : DiffOpAlg R D Θ) (MM : RightDMod D M)
    (F : Balanced0 A MM (G := G)) (s : Int) (m : M) (ξ : Θ) (P : D) : G :=
  F.eval (MM.rmul m (A.emb ξ)) P + s • F.eval m (A.emb ξ * P)

/-- Canonical degree-1 Koszul differential (`s = -1`):
`δ₁(m ⊗ ξ ⊗ P) = (m · ξ) ⊗ P - m ⊗ (ξ · P)`. -/
def kosDiff1 {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] (A : DiffOpAlg R D Θ) (MM : RightDMod D M)
    (F : Balanced0 A MM (G := G)) (m : M) (ξ : Θ) (P : D) : G :=
  F.eval (MM.rmul m (A.emb ξ)) P - F.eval m (A.emb ξ * P)

/-- Canonical degree-2 Koszul differential:
`δ₂(m ⊗ (ξ₁ ∧ ξ₂) ⊗ P) = (m·ξ₁)⊗ξ₂⊗P - m⊗ξ₂⊗(ξ₁P) - (m·ξ₂)⊗ξ₁⊗P + m⊗ξ₁⊗(ξ₂P) - m⊗[ξ₁,ξ₂]⊗P`. -/
def kosDiff2 {R D Θ M G : Type} [CommRing R] [Ring D] [AddCommGroup Θ]
    [AddCommGroup M] [AddCommGroup G] (A : DiffOpAlg R D Θ) (MM : RightDMod D M)
    (F : Balanced1 A MM (G := G)) (m : M) (ξ₁ ξ₂ : Θ) (P : D) : G :=
  F.eval (MM.rmul m (A.emb ξ₁)) ξ₂ P - F.eval m ξ₂ (A.emb ξ₁ * P)
    - F.eval (MM.rmul m (A.emb ξ₂)) ξ₁ P + F.eval m ξ₁ (A.emb ξ₂ * P)
    - F.eval m (A.bracket ξ₁ ξ₂) P

/-- Augmentation `ε : M ⊗_R D → M`, `ε(m ⊗ P) = m · P`. -/
def kosAug0 {D M : Type} [Ring D] [AddCommGroup M] (MM : RightDMod D M) (m : M) (P : D) : M :=
  MM.rmul m P

/-- Part 1 (Question 1 in the general Lie-Rinehart setting):
(a) `kosDiff1` is `R`-balanced across `M ⊗_R Θ ⊗_R D`, and for a general sign `s`, the
    right `R`-balancing defect equals `(1 + s) • F(m, ι(ξ(f)) · P)`, uniquely singling out `s = -1`.
(b) `ε ∘ δ₁ = 0`.
(c) `δ₂` is alternating (`δ₂(m, ξ, ξ, P) = 0`) and satisfies `δ₁ ∘ δ₂ = 0` for arbitrary
    non-commuting vector fields `[ξ₁, ξ₂]`. -/
def Part1 : Prop :=
  ∀ (R D Θ M G : Type) [CommRing R] [Ring D] [AddCommGroup Θ] [AddCommGroup M] [AddCommGroup G]
    (A : DiffOpAlg R D Θ) (MM : RightDMod D M)
    (F : Balanced0 A MM (G := G)) (F1 : Balanced1 A MM (G := G)),
    (∀ m f ξ P s,
      kosDiff1Sign A MM F s m ξ (A.ι f * P) - kosDiff1Sign A MM F s m (A.smulΘ f ξ) P =
        (1 + s) • F.eval m (A.ι (A.actR ξ f) * P)) ∧
    (∀ m f ξ P,
      kosDiff1 A MM F (MM.rmul m (A.ι f)) ξ P = kosDiff1 A MM F m (A.smulΘ f ξ) P ∧
      kosDiff1 A MM F m (A.smulΘ f ξ) P = kosDiff1 A MM F m ξ (A.ι f * P)) ∧
    (∀ m ξ P,
      kosAug0 MM (MM.rmul m (A.emb ξ)) P - kosAug0 MM m (A.emb ξ * P) = 0) ∧
    (∀ m ξ P, kosDiff2 A MM F1 m ξ ξ P = 0) ∧
    (∀ m ξ₁ ξ₂ P,
      kosDiff1 A MM F (MM.rmul m (A.emb ξ₁)) ξ₂ P - kosDiff1 A MM F m ξ₂ (A.emb ξ₁ * P)
        - kosDiff1 A MM F (MM.rmul m (A.emb ξ₂)) ξ₁ P + kosDiff1 A MM F m ξ₁ (A.emb ξ₂ * P)
        - kosDiff1 A MM F m (A.bracket ξ₁ ξ₂) P = 0)

/-- Part 2 (Question 2 — Right `D`-module structure and commuting left-action compatibility):
Right multiplication on the `D` factor commutes with `ε`, `δ₁`, and `δ₂`; and any commuting
left action `lact` on `M` (as for a `(D', D)`-bimodule) also commutes with `ε`, `δ₁`, and `δ₂`. -/
def Part2 : Prop :=
  ∀ (R D Θ M G : Type) [CommRing R] [Ring D] [AddCommGroup Θ] [AddCommGroup M] [AddCommGroup G]
    (A : DiffOpAlg R D Θ) (MM : RightDMod D M)
    (F0 : Balanced0 A MM (G := G)) (F1 : Balanced1 A MM (G := G))
    (actG : G → D → G),
    (∀ g₁ g₂ Q, actG (g₁ + g₂) Q = actG g₁ Q + actG g₂ Q) →
    (∀ g₁ g₂ Q, actG (g₁ - g₂) Q = actG g₁ Q - actG g₂ Q) →
    (∀ m P Q, actG (F0.eval m P) Q = F0.eval m (P * Q)) →
    (∀ m ξ P Q, actG (F1.eval m ξ P) Q = F1.eval m ξ (P * Q)) →
    (∀ m P Q, kosAug0 MM m (P * Q) = MM.rmul (kosAug0 MM m P) Q) ∧
    (∀ m ξ P Q, actG (kosDiff1 A MM F0 m ξ P) Q = kosDiff1 A MM F0 m ξ (P * Q)) ∧
    (∀ m ξ₁ ξ₂ P Q, actG (kosDiff2 A MM F1 m ξ₁ ξ₂ P) Q = kosDiff2 A MM F1 m ξ₁ ξ₂ (P * Q))

/-! ### All-degree `n`-dimensional coordinate/Weyl Koszul complex and exactness -/

/-- A right module over `n` commuting derivations `∂_0, ..., ∂_{n-1}`. -/
structure CommDerivMod (n : Nat) (M : Type) [AddCommGroup M] where
  act : M → Fin n → M
  act_add : ∀ m₁ m₂ k, act (m₁ + m₂) k = act m₁ k + act m₂ k
  act_zero : ∀ k, act 0 k = 0
  act_comm : ∀ m i j, act (act m i) j = act (act m j) i

/-- Sum over `Fin n` in an `AddCommGroup`. -/
def sumFin {G : Type} [AddCommGroup G] : (n : Nat) → (Fin n → G) → G
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)

/-- Number of `true` entries in `I : Fin n → Bool` (exterior degree). -/
def popcount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, I => (if I ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + popcount (fun i => I i.succ)

/-- Number of `true` entries of `I` strictly before `k`. -/
def countBefore : {n : Nat} → (Fin n → Bool) → Fin n → Nat
  | 0, _, k => Fin.elim0 k
  | _ + 1, _, ⟨0, _⟩ => 0
  | _ + 1, I, ⟨j + 1, hj⟩ =>
    (if I ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
      countBefore (fun i => I i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Koszul sign `(-1)^{countBefore I k}` as an integer. -/
def kosSign {n : Nat} (I : Fin n → Bool) (k : Fin n) : Int :=
  if countBefore I k % 2 = 0 then 1 else -1

/-- Set bit `k` of `I` to `b`. -/
def setBit {n : Nat} (I : Fin n → Bool) (k : Fin n) (b : Bool) : Fin n → Bool :=
  fun i => if i = k then b else I i

/-- Decrement coordinate `k` of a multi-index `α : Fin n → Nat`. -/
def decCoord {n : Nat} (α : Fin n → Nat) (k : Fin n) : Fin n → Nat :=
  fun i => if i = k then α k - 1 else α i

/-- A chain in the `n`-dimensional Koszul complex `Kos_n(M)`:
`c I α` is the coefficient of `e_I ⊗ ∂^α` in `M`. -/
abbrev KosChain (n : Nat) (M : Type) := (Fin n → Bool) → (Fin n → Nat) → M

/-- The all-degree Koszul differential `δ : Kos_n(M) → Kos_n(M)`. -/
def kosDiffAll {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (c : KosChain n M) : KosChain n M :=
  fun I α =>
    sumFin n (fun k =>
      if I k then 0
      else
        kosSign I k •
          (CM.act (c (setBit I k true) α) k -
            (if α k = 0 then 0 else c (setBit I k true) (decCoord α k))))

/-- Right action of `∂_r` on `Kos_n(M)` (right multiplication on the `D`-factor). -/
def kosRmulDeriv {n : Nat} {M : Type} [AddCommGroup M] (c : KosChain n M) (r : Fin n) :
    KosChain n M :=
  fun I α => if α r = 0 then 0 else c I (decCoord α r)

/-- Complement map `I ↦ ¬I` realizing the contraction isomorphism
`∧^p Θ ≅ Ω^{n-p} ⊗ K_X^{-1}`. -/
def deRhamDual {n : Nat} (I : Fin n → Bool) : Fin n → Bool :=
  fun k => !(I k)

/-- Twisted de Rham differential on `M ⊗ dR(D) ⊗ K^{-1}` (indexed by form subsets `J`). -/
def twistedDRDiff {n : Nat} {M : Type} [AddCommGroup M] (CM : CommDerivMod n M)
    (ω : KosChain n M) : KosChain n M :=
  fun J α =>
    sumFin n (fun k =>
      if J k then
        kosSign (deRhamDual J) k •
          (CM.act (ω (setBit J k false) α) k -
            (if α k = 0 then 0 else ω (setBit J k false) (decCoord α k)))
      else 0)

/-- Multi-index degree bound `B`: `c I α = 0` whenever some coordinate `α k ≥ B`. -/
def HasBound {n : Nat} {M : Type} [AddCommGroup M] (c : KosChain n M) (B : Nat) : Prop :=
  ∀ I α, (∃ k : Fin n, B ≤ α k) → c I α = 0

/-- Chain `c` is concentrated in exterior degree `p`. -/
def InDegree {n : Nat} {M : Type} [AddCommGroup M] (c : KosChain n M) (p : Nat) : Prop :=
  ∀ I α, popcount I ≠ p → c I α = 0

/-- Part 3 (All-degree complex properties, de Rham–`K_X^{-1}` identification, and right `D`-linearity):
(a) `δ ∘ δ = 0` in all dimensions `n` and all degrees.
(b) `δ` lowers exterior degree by `1`.
(c) `δ` commutes strictly with the right `D`-action `kosRmulDeriv` (and with any commuting
    additive left action on `M`).
(d) Contraction `deRhamDual` is an involution with `popcount (deRhamDual I) + popcount I = n`
    that intertwines `kosDiffAll` with `twistedDRDiff`. -/
def Part3 : Prop :=
  ∀ (n : Nat) (M : Type) [AddCommGroup M] (CM : CommDerivMod n M) (c : KosChain n M),
    (∀ I α, kosDiffAll CM (kosDiffAll CM c) I α = 0) ∧
    (∀ p, InDegree c (p + 1) → InDegree (kosDiffAll CM c) p) ∧
    (∀ r I α, kosDiffAll CM (kosRmulDeriv c r) I α = kosRmulDeriv (kosDiffAll CM c) r I α) ∧
    (∀ (L : M → M), (∀ x y, L (x + y) = L x + L y) → (∀ x k, L (CM.act x k) = CM.act (L x) k) →
      ∀ I α, kosDiffAll CM (fun I' α' => L (c I' α')) I α = L (kosDiffAll CM c I α)) ∧
    (∀ (I : Fin n → Bool), deRhamDual (deRhamDual I) = I ∧ popcount (deRhamDual I) + popcount I = n) ∧
    (∀ J α, twistedDRDiff CM (fun J' α' => c (deRhamDual J') α') J α =
      kosDiffAll CM c (deRhamDual J) α)

/-- Part 4 (Exactness / Quasi-isomorphism `Kos_n(M) ≃ M` in all dimensions `n`):
For every dimension `n`, commuting-derivation module `M`, and bound `B`, there exist an
augmentation `ε`, a section `s`, and a contracting homotopy `H` such that on all chains
bounded by `B`:
(a) `ε (s m) = m`,
(b) `ε (δ c) = 0`,
(c) `δ (H c) + H (δ c) = c - s (ε c)`,
and hence every positive-degree cycle (`p ≥ 1`) is a boundary and `ε` identifies
`H^0(Kos_n(M))` with `M`. -/
def Part4 : Prop :=
  ∀ (n : Nat) (M : Type) [AddCommGroup M] (CM : CommDerivMod n M) (B : Nat),
    ∃ (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M),
      (∀ m, ε (s m) = m) ∧
      (∀ c, HasBound c B → ε (kosDiffAll CM c) = 0) ∧
      (∀ c, HasBound c B → ∀ I α,
        kosDiffAll CM (H c) I α + H (kosDiffAll CM c) I α = c I α - s (ε c) I α) ∧
      (∀ c p, HasBound c B → InDegree c (p + 1) →
        (∀ I α, kosDiffAll CM c I α = 0) →
        ∃ b : KosChain n M, ∀ I α, kosDiffAll CM b I α = c I α)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_412058
