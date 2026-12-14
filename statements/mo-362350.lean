import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_362350

/-!
# Nakajima reflection functors and the flavour/framing group and C*-actions (mo-362350)

For an arbitrary finite loopless quiver `Q` (not restricted to ADE types), we formalize:
1. Framed doubled-quiver representations over `ℚ` and the complex moment map
   `μ_k(B, i, j) = ∑_{in(h)=k} ε(h) B_h B_{h̄} + i_k j_k`.
2. Gauge equivalence (`GaugeIso`), the flavour/framing group `GL(w)` (`FramingAuto`) acting
   by `(B, i, j) ↦ (B, i ∘ g⁻¹, g ∘ j)`, the weight-1 dilating `ℚˣ`-action on all edges of
   the doubled framed quiver `(B, i, j) ↦ (t B, t i, t j)` (scaling `ζ ↦ t² ζ`), and the
   asymmetric `ℚˣ`-action `(B, i, j) ↦ (t B, i, t² j)`.
3. The Nakajima–Maffei reflection functor `IsReflectionStep` / `ReflectedByWord` along any
   Weyl group word `σ`, transforming `ζ ↦ σ · ζ`.
4. Existence, moment-map preservation, gauge well-definedness, strict `GL(w)`-equivariance,
   strict `ℚˣ`-equivariance (both symmetric weight-1 and asymmetric conventions),
   invertibility/involution for valid reflection words, and an explicit finite-dimensional
   `A₂` quiver witness verifying the dimension formula `v'_k = w_k + ∑ v_{out(h)} - v_k`.
-/

/-- A vector space over `ℚ`. -/
structure QSpace where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : ℚ → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x

/-- A `ℚ`-linear map between `QSpace`s. -/
structure QLin (V W : QSpace) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

/-- A `ℚ`-linear isomorphism between `QSpace`s. -/
structure QIso (V W : QSpace) where
  toFun : V.Carrier → W.Carrier
  invFun : W.Carrier → V.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Transport a vector along an equality of indices. -/
def qTransport {m : Nat} (V : Fin m → QSpace) {a b : Fin m} (h : a = b)
    (v : (V a).Carrier) : (V b).Carrier :=
  h ▸ v

/-- A finite loopless quiver. -/
structure Quiver where
  numVerts : Nat
  numEdges : Nat
  src : Fin numEdges → Fin numVerts
  tgt : Fin numEdges → Fin numVerts
  no_loop : ∀ e, src e ≠ tgt e

/-- An oriented edge in the doubled quiver `Q̄`: `(e, false)` is forward, `(e, true)` is opposite. -/
abbrev DirEdge (n : Nat) := Fin n × Bool

/-- Opposite arrow in `Q̄`. -/
def DirEdge.opp {n : Nat} : DirEdge n → DirEdge n
  | (e, b) => (e, !b)

/-- Orientation sign `ε(h) ∈ {+1, -1}` in `Q̄`. -/
def DirEdge.eps {n : Nat} : DirEdge n → ℚ
  | (_, false) => 1
  | (_, true) => -1

/-- Source vertex `out(h)` of an arrow in `Q̄`. -/
def Quiver.out (Q : Quiver) : DirEdge Q.numEdges → Fin Q.numVerts
  | (e, false) => Q.src e
  | (e, true) => Q.tgt e

/-- Target vertex `in(h)` of an arrow in `Q̄`. -/
def Quiver.inV (Q : Quiver) : DirEdge Q.numEdges → Fin Q.numVerts
  | (e, false) => Q.tgt e
  | (e, true) => Q.src e

/-- All arrows of the doubled quiver `Q̄`. -/
def allDirEdges (n : Nat) : List (DirEdge n) :=
  (List.finRange n).flatMap (fun e => [(e, false), (e, true)])

/-- Arrows of `Q̄` with target `k`. -/
abbrev IncEdge (Q : Quiver) (k : Fin Q.numVerts) :=
  { h : DirEdge Q.numEdges // Q.inV h = k }

/-- Exhaustive duplicate-free list of arrows of `Q̄` ending at `k`. -/
def incEdges (Q : Quiver) (k : Fin Q.numVerts) : List (IncEdge Q k) :=
  (allDirEdges Q.numEdges).filterMap (fun h =>
    if heq : Q.inV h = k then some ⟨h, heq⟩ else none)

/-- Number of arrows in `Q̄` from `ℓ` to `k`. -/
def adjCount (Q : Quiver) (ℓ k : Fin Q.numVerts) : Nat :=
  ((incEdges Q k).filter (fun h => decide (Q.out h.1 = ℓ))).length

/-- Simple Weyl reflection `s_k · ζ` on deformation parameters `ζ : Fin m → ℚ`. -/
def weylReflectParam (Q : Quiver) (k : Fin Q.numVerts)
    (zeta : Fin Q.numVerts → ℚ) (ℓ : Fin Q.numVerts) : ℚ :=
  if ℓ = k then -zeta k else zeta ℓ + (adjCount Q ℓ k : ℚ) * zeta k

/-- Iterated Weyl word action `σ · ζ` (applying reflections from head to tail). -/
def weylWordAct (Q : Quiver) : List (Fin Q.numVerts) → (Fin Q.numVerts → ℚ) → (Fin Q.numVerts → ℚ)
  | [], zeta => zeta
  | k :: rest, zeta => weylWordAct Q rest (weylReflectParam Q k zeta)

/-- Non-vanishing condition along a reflection word `σ` (required for invertibility). -/
def ValidWord (Q : Quiver) : (Fin Q.numVerts → ℚ) → List (Fin Q.numVerts) → Prop
  | _, [] => True
  | zeta, k :: rest => zeta k ≠ 0 ∧ ValidWord Q (weylReflectParam Q k zeta) rest

/-- A framed representation `(B, i, j)` of the doubled quiver `Q̄` on spaces `V, W`. -/
structure FramedRep (Q : Quiver) (V W : Fin Q.numVerts → QSpace) where
  B : (h : DirEdge Q.numEdges) → QLin (V (Q.out h)) (V (Q.inV h))
  i : (k : Fin Q.numVerts) → QLin (W k) (V k)
  j : (k : Fin Q.numVerts) → QLin (V k) (W k)

/-- Combined neighbor-and-framing space `U_k = (⨁_{in(h)=k} V_{out(h)}) ⊕ W_k`. -/
def USpace (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts) : QSpace where
  Carrier := ((h : IncEdge Q k) → (V (Q.out h.1)).Carrier) × (W k).Carrier
  zero := (fun h => (V (Q.out h.1)).zero, (W k).zero)
  add u₁ u₂ := (fun h => (V (Q.out h.1)).add (u₁.1 h) (u₂.1 h), (W k).add u₁.2 u₂.2)
  neg u := (fun h => (V (Q.out h.1)).neg (u.1 h), (W k).neg u.2)
  smul a u := (fun h => (V (Q.out h.1)).smul a (u.1 h), (W k).smul a u.2)
  add_assoc _ _ _ := Prod.ext (funext fun _ => (V _).add_assoc _ _ _) ((W k).add_assoc _ _ _)
  zero_add _ := Prod.ext (funext fun _ => (V _).zero_add _) ((W k).zero_add _)
  add_zero _ := Prod.ext (funext fun _ => (V _).add_zero _) ((W k).add_zero _)
  add_comm _ _ := Prod.ext (funext fun _ => (V _).add_comm _ _) ((W k).add_comm _ _)
  add_neg _ := Prod.ext (funext fun _ => (V _).add_neg _) ((W k).add_neg _)
  smul_add _ _ _ := Prod.ext (funext fun _ => (V _).smul_add _ _ _) ((W k).smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (funext fun _ => (V _).add_smul _ _ _) ((W k).add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (funext fun _ => (V _).mul_smul _ _ _) ((W k).mul_smul _ _ _)
  one_smul _ := Prod.ext (funext fun _ => (V _).one_smul _) ((W k).one_smul _)

/-- Single summand `ε(h) B_h(x)` in the map `a_k : U_k → V_k`. -/
def aMapTerm (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts)
    (h : IncEdge Q k) (x : (V (Q.out h.1)).Carrier) : (V k).Carrier :=
  (V k).smul (DirEdge.eps h.1) (qTransport V h.2 ((rep.B h.1).toFun x))

/-- Linear map `a_k : U_k → V_k`, `((x_h), w) ↦ ∑_{in(h)=k} ε(h) B_h(x_h) + i_k(w)`. -/
def aMap (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts)
    (u : (USpace Q V W k).Carrier) : (V k).Carrier :=
  (V k).add
    ((incEdges Q k).foldr (fun h acc => (V k).add (aMapTerm Q rep k h (u.1 h)) acc) (V k).zero)
    ((rep.i k).toFun u.2)

/-- Coordinate `B_{h̄}(v)` of `b_k : V_k → U_k` at `h : IncEdge Q k`. -/
def bMapCoord (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts)
    (h : IncEdge Q k) (v : (V k).Carrier) : (V (Q.out h.1)).Carrier :=
  have hout : Q.out (DirEdge.opp h.1) = k := by
    cases hb : h.1 with
    | mk e b => cases b <;> simpa [DirEdge.opp, Quiver.out, Quiver.inV, hb] using h.2
  have hin : Q.inV (DirEdge.opp h.1) = Q.out h.1 := by
    cases hb : h.1 with
    | mk e b => cases b <;> rfl
  qTransport V hin ((rep.B (DirEdge.opp h.1)).toFun (qTransport V hout.symm v))

/-- Linear map `b_k : V_k → U_k`, `v ↦ ((B_{h̄}(v))_{in(h)=k}, j_k(v))`. -/
def bMap (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts)
    (v : (V k).Carrier) : (USpace Q V W k).Carrier :=
  (fun h => bMapCoord Q rep k h v, (rep.j k).toFun v)

/-- Complex moment map `μ_k(B, i, j) = a_k ∘ b_k = ∑_{in(h)=k} ε(h) B_h B_{h̄} + i_k j_k`. -/
def momentMap (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (v : (V k).Carrier) : (V k).Carrier :=
  aMap Q rep k (bMap Q rep k v)

/-- The moment map equation `μ_k(B, i, j) = ζ_k · id_{V_k}` at every vertex `k`. -/
def SatisfiesMomentMap (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (zeta : Fin Q.numVerts → ℚ) : Prop :=
  ∀ (k : Fin Q.numVerts) (v : (V k).Carrier), momentMap Q rep k v = (V k).smul (zeta k) v

/-- Gauge isomorphism `φ ∈ ∏_k GL(V_k)` between framed representations with fixed framing `W`. -/
structure GaugeIso {Q : Quiver} {V₁ V₂ W : Fin Q.numVerts → QSpace}
    (rep₁ : FramedRep Q V₁ W) (rep₂ : FramedRep Q V₂ W) where
  φ : (k : Fin Q.numVerts) → QIso (V₁ k) (V₂ k)
  comm_B : ∀ (h : DirEdge Q.numEdges) (v : (V₁ (Q.out h)).Carrier),
    (φ (Q.inV h)).toFun ((rep₁.B h).toFun v) = (rep₂.B h).toFun ((φ (Q.out h)).toFun v)
  comm_i : ∀ (k : Fin Q.numVerts) (w : (W k).Carrier),
    (φ k).toFun ((rep₁.i k).toFun w) = (rep₂.i k).toFun w
  comm_j : ∀ (k : Fin Q.numVerts) (v : (V₁ k).Carrier),
    (rep₁.j k).toFun v = (rep₂.j k).toFun ((φ k).toFun v)

/-- Element of the flavour/framing group `GL(w) = ∏_k GL(W_k)`. -/
abbrev FramingAuto (Q : Quiver) (W : Fin Q.numVerts → QSpace) :=
  (k : Fin Q.numVerts) → QIso (W k) (W k)

/-- Action of `g ∈ GL(w)` on framed representations: `(B, i, j) ↦ (B, i ∘ g⁻¹, g ∘ j)`. -/
def framingAct {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (g : FramingAuto Q W) (rep : FramedRep Q V W) : FramedRep Q V W where
  B := rep.B
  i k := {
    toFun := fun w => (rep.i k).toFun ((g k).invFun w)
    map_add := fun x y => by
      have hinv : (g k).invFun ((W k).add x y) = (W k).add ((g k).invFun x) ((g k).invFun y) := by
        rw [← (g k).left_inv ((W k).add ((g k).invFun x) ((g k).invFun y))]
        congr 1
        rw [(g k).map_add, (g k).right_inv, (g k).right_inv]
      rw [hinv, (rep.i k).map_add]
    map_smul := fun a x => by
      have hinv : (g k).invFun ((W k).smul a x) = (W k).smul a ((g k).invFun x) := by
        rw [← (g k).left_inv ((W k).smul a ((g k).invFun x))]
        congr 1
        rw [(g k).map_smul, (g k).right_inv]
      rw [hinv, (rep.i k).map_smul]
  }
  j k := {
    toFun := fun v => (g k).toFun ((rep.j k).toFun v)
    map_add := fun x y => by rw [(rep.j k).map_add, (g k).map_add]
    map_smul := fun a x => by rw [(rep.j k).map_smul, (g k).map_smul]
  }

/-- Symmetric weight-1 `ℚˣ`-action on all edges of the doubled framed quiver:
    `(B, i, j) ↦ (t B, t i, t j)`, scaling `ζ ↦ t² ζ`. -/
def scaleAct {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (rep : FramedRep Q V W) : FramedRep Q V W where
  B h := {
    toFun := fun v => (V (Q.inV h)).smul t ((rep.B h).toFun v)
    map_add := fun x y => by rw [(rep.B h).map_add, (V _).smul_add]
    map_smul := fun a x => by
      rw [(rep.B h).map_smul, ← (V _).mul_smul, ← (V _).mul_smul, Rat.mul_comm]
  }
  i k := {
    toFun := fun w => (V k).smul t ((rep.i k).toFun w)
    map_add := fun x y => by rw [(rep.i k).map_add, (V k).smul_add]
    map_smul := fun a x => by
      rw [(rep.i k).map_smul, ← (V k).mul_smul, ← (V k).mul_smul, Rat.mul_comm]
  }
  j k := {
    toFun := fun v => (W k).smul t ((rep.j k).toFun v)
    map_add := fun x y => by rw [(rep.j k).map_add, (W k).smul_add]
    map_smul := fun a x => by
      rw [(rep.j k).map_smul, ← (W k).mul_smul, ← (W k).mul_smul, Rat.mul_comm]
  }

/-- Asymmetric weight-1 `ℚˣ`-action on quiver edges (`B ↦ t B`, `i ↦ i`, `j ↦ t² j`),
    differing from `scaleAct t` by the central element `t · id_W ∈ GL(w)`. -/
def asymScaleAct {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (rep : FramedRep Q V W) : FramedRep Q V W where
  B h := (scaleAct t rep).B h
  i k := rep.i k
  j k := {
    toFun := fun v => (W k).smul (t * t) ((rep.j k).toFun v)
    map_add := fun x y => by rw [(rep.j k).map_add, (W k).smul_add]
    map_smul := fun a x => by
      rw [(rep.j k).map_smul, ← (W k).mul_smul, ← (W k).mul_smul, Rat.mul_comm]
  }

/-- Coordinate injection of `V_{out(h₀)}` into `U_k`. -/
def injEdge (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (h₀ : IncEdge Q k) (v : (V (Q.out h₀.1)).Carrier) : (USpace Q V W k).Carrier :=
  (fun h => if heq : h = h₀ then
      qTransport V (congrArg (fun x => Q.out x.1) heq.symm) v
    else (V (Q.out h.1)).zero,
   (W k).zero)

/-- Framing injection of `W_k` into `U_k`. -/
def injFraming (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (w : (W k).Carrier) : (USpace Q V W k).Carrier :=
  (fun h => (V (Q.out h.1)).zero, w)

/-- Single-step Nakajima–Maffei reflection relation at vertex `k` with parameter `ζ`:
    `V'_ℓ ≅ V_ℓ` for `ℓ ≠ k`, `ι : V'_k ≅ ker(a_k) ⊆ U_k`, `b'_k = ι`, and
    `ι ∘ a'_k = -ζ_k · id_{U_k} + b_k ∘ a_k`. -/
def IsReflectionStep (Q : Quiver) {V V' W : Fin Q.numVerts → QSpace}
    (k : Fin Q.numVerts) (zeta : Fin Q.numVerts → ℚ)
    (rep : FramedRep Q V W) (rep' : FramedRep Q V' W) : Prop :=
  ∃ (ψ : (ℓ : Fin Q.numVerts) → ℓ ≠ k → QIso (V ℓ) (V' ℓ))
    (ι : QLin (V' k) (USpace Q V W k)),
    (∀ v'₁ v'₂, ι.toFun v'₁ = ι.toFun v'₂ → v'₁ = v'₂) ∧
    (∀ u, aMap Q rep k u = (V k).zero ↔ ∃ v', ι.toFun v' = u) ∧
    (∀ (h : IncEdge Q k) (hne : Q.out h.1 ≠ k) (v' : (V' k).Carrier),
      bMapCoord Q rep' k h v' = (ψ (Q.out h.1) hne).toFun ((ι.toFun v').1 h)) ∧
    (∀ v' : (V' k).Carrier, (rep'.j k).toFun v' = (ι.toFun v').2) ∧
    (∀ (h : IncEdge Q k) (hne : Q.out h.1 ≠ k) (v : (V (Q.out h.1)).Carrier),
      ι.toFun (qTransport V' h.2 ((rep'.B h.1).toFun ((ψ (Q.out h.1) hne).toFun v))) =
      (USpace Q V W k).smul (DirEdge.eps h.1)
        ((USpace Q V W k).add
          ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k h v))
          (bMap Q rep k (aMap Q rep k (injEdge Q V W k h v))))) ∧
    (∀ w : (W k).Carrier,
      ι.toFun ((rep'.i k).toFun w) =
      (USpace Q V W k).add
        ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k w))
        (bMap Q rep k (aMap Q rep k (injFraming Q V W k w)))) ∧
    (∀ (h : DirEdge Q.numEdges) (ho : Q.out h ≠ k) (hi : Q.inV h ≠ k)
      (v : (V (Q.out h)).Carrier),
      (ψ (Q.inV h) hi).toFun ((rep.B h).toFun v) = (rep'.B h).toFun ((ψ (Q.out h) ho).toFun v)) ∧
    (∀ (ℓ : Fin Q.numVerts) (hℓ : ℓ ≠ k) (w : (W ℓ).Carrier),
      (ψ ℓ hℓ).toFun ((rep.i ℓ).toFun w) = (rep'.i ℓ).toFun w) ∧
    (∀ (ℓ : Fin Q.numVerts) (hℓ : ℓ ≠ k) (v : (V ℓ).Carrier),
      (rep.j ℓ).toFun v = (rep'.j ℓ).toFun ((ψ ℓ hℓ).toFun v))

/-- Iterated Nakajima reflection along a Weyl group word `σ`. -/
inductive ReflectedByWord (Q : Quiver) (W : Fin Q.numVerts → QSpace) :
    List (Fin Q.numVerts) → (Fin Q.numVerts → ℚ) →
    (Σ V, FramedRep Q V W) → (Σ V', FramedRep Q V' W) → Prop where
  | nil (zeta : Fin Q.numVerts → ℚ) (x y : Σ V, FramedRep Q V W) :
      Nonempty (GaugeIso x.2 y.2) →
      ReflectedByWord Q W [] zeta x y
  | cons (k : Fin Q.numVerts) (rest : List (Fin Q.numVerts)) (zeta : Fin Q.numVerts → ℚ)
      (x y z : Σ V, FramedRep Q V W) :
      IsReflectionStep Q k zeta x.2 y.2 →
      ReflectedByWord Q W rest (weylReflectParam Q k zeta) y z →
      ReflectedByWord Q W (k :: rest) zeta x z

/-- Standard 1-dimensional `ℚ`-vector space. -/
def ratSpace : QSpace where
  Carrier := ℚ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_comm := Rat.add_comm
  add_neg := Rat.add_neg_cancel
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul
  mul_smul := Rat.mul_assoc
  one_smul := Rat.one_mul

/-- Standard 2-dimensional `ℚ`-vector space `ℚ × ℚ`. -/
def rat2Space : QSpace where
  Carrier := ℚ × ℚ
  zero := (0, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  neg p := (-p.1, -p.2)
  smul a p := (a * p.1, a * p.2)
  add_assoc _ _ _ := Prod.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  zero_add _ := Prod.ext (Rat.zero_add _) (Rat.zero_add _)
  add_zero _ := Prod.ext (Rat.add_zero _) (Rat.add_zero _)
  add_comm _ _ := Prod.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  add_neg _ := Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
  smul_add _ _ _ := Prod.ext (Rat.mul_add _ _ _) (Rat.mul_add _ _ _)
  add_smul _ _ _ := Prod.ext (Rat.add_mul _ _ _) (Rat.add_mul _ _ _)
  mul_smul _ _ _ := Prod.ext (Rat.mul_assoc _ _ _) (Rat.mul_assoc _ _ _)
  one_smul _ := Prod.ext (Rat.one_mul _) (Rat.one_mul _)

/-- The `A₂` quiver: two vertices `0, 1` and one edge `0 → 1`. -/
def a2Quiver : Quiver where
  numVerts := 2
  numEdges := 1
  src _ := ⟨0, by decide⟩
  tgt _ := ⟨1, by decide⟩
  no_loop _ h := by cases h

/-- Main theorem answering mo-362350 for arbitrary finite loopless quivers `Q`:
    (1) Existence and moment-map transformation `ζ ↦ σ · ζ` for any Weyl word `σ`;
    (2) Gauge well-definedness (uniqueness up to `GaugeIso`, descending to quiver varieties);
    (3) Strict `GL(w)`-equivariance of the Nakajima reflection functor `Φ_σ`;
    (4) Strict `ℚˣ`-equivariance for the weight-1 action on all edges (`ζ ↦ t² ζ`);
    (5) Strict `ℚˣ`-equivariance for the asymmetric convention `(t B, i, t² j)`;
    (6) Invertibility/involution along `σ.reverse` whenever `ValidWord Q zeta σ`;
    (7) Explicit finite-dimensional `A₂` quiver witness (`v = (1, 1)`, `w = (2, 1)`,
        `ζ = (1, 1)`) reflected at vertex `0` to `v'_0 = 2`, `s_0 · ζ = (-1, 2)`. -/
theorem main :
    (∀ (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (rep : FramedRep Q V W)
       (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       SatisfiesMomentMap Q rep zeta →
       ∃ (V' : Fin Q.numVerts → QSpace) (rep' : FramedRep Q V' W),
         ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ ∧
         SatisfiesMomentMap Q rep' (weylWordAct Q σ zeta)) ∧
    (∀ (Q : Quiver) (V₁ V₂ V'₁ V'₂ W : Fin Q.numVerts → QSpace)
       (rep₁ : FramedRep Q V₁ W) (rep₂ : FramedRep Q V₂ W)
       (rep'₁ : FramedRep Q V'₁ W) (rep'₂ : FramedRep Q V'₂ W)
       (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       Nonempty (GaugeIso rep₁ rep₂) →
       ReflectedByWord Q W σ zeta ⟨V₁, rep₁⟩ ⟨V'₁, rep'₁⟩ →
       ReflectedByWord Q W σ zeta ⟨V₂, rep₂⟩ ⟨V'₂, rep'₂⟩ →
       Nonempty (GaugeIso rep'₁ rep'₂)) ∧
    (∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
       (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
       (g : FramingAuto Q W) (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       (SatisfiesMomentMap Q rep zeta → SatisfiesMomentMap Q (framingAct g rep) zeta) ∧
       (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
        ReflectedByWord Q W σ zeta ⟨V, framingAct g rep⟩ ⟨V', framingAct g rep'⟩)) ∧
    (∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
       (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
       (t : ℚ) (ht : t ≠ 0) (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       (SatisfiesMomentMap Q rep zeta →
        SatisfiesMomentMap Q (scaleAct t rep) (fun k => (t * t) * zeta k)) ∧
       (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
        ReflectedByWord Q W σ (fun k => (t * t) * zeta k)
          ⟨V, scaleAct t rep⟩ ⟨V', scaleAct t rep'⟩)) ∧
    (∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
       (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
       (t : ℚ) (ht : t ≠ 0) (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       (SatisfiesMomentMap Q rep zeta →
        SatisfiesMomentMap Q (asymScaleAct t rep) (fun k => (t * t) * zeta k)) ∧
       (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
        ReflectedByWord Q W σ (fun k => (t * t) * zeta k)
          ⟨V, asymScaleAct t rep⟩ ⟨V', asymScaleAct t rep'⟩)) ∧
    (∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
       (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
       (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
       SatisfiesMomentMap Q rep zeta →
       ValidWord Q zeta σ →
       ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
       ReflectedByWord Q W σ.reverse (weylWordAct Q σ zeta) ⟨V', rep'⟩ ⟨V, rep⟩) ∧
    (let V : Fin a2Quiver.numVerts → QSpace := fun _ => ratSpace
     let W : Fin a2Quiver.numVerts → QSpace := fun k => if k.1 = 0 then rat2Space else ratSpace
     let zeta : Fin a2Quiver.numVerts → ℚ := fun _ => 1
     ∃ (rep : FramedRep a2Quiver V W) (V' : Fin a2Quiver.numVerts → QSpace)
       (rep' : FramedRep a2Quiver V' W),
       SatisfiesMomentMap a2Quiver rep zeta ∧
       ReflectedByWord a2Quiver W [⟨0, by decide⟩] zeta ⟨V, rep⟩ ⟨V', rep'⟩ ∧
       SatisfiesMomentMap a2Quiver rep' (weylReflectParam a2Quiver ⟨0, by decide⟩ zeta) ∧
       weylReflectParam a2Quiver ⟨0, by decide⟩ zeta ⟨0, by decide⟩ = -1 ∧
       weylReflectParam a2Quiver ⟨0, by decide⟩ zeta ⟨1, by decide⟩ = 2 ∧
       Nonempty (QIso (V' ⟨0, by decide⟩) rat2Space)) := by
  sorry

end OMA.S_mo_362350
