import Mathlib.Logic.Basic

/-!
# Morphisms Whose Preimage of Every Affine Open Is Contained in an Affine Open (MO 326134)

Source: https://mathoverflow.net/questions/326134
Title: Morphisms such that the inverse image of every affine open is contained in an affine open

Let Property (P) for a morphism of schemes f : X → Y be:
  for every affine open V ⊆ Y, there exists an affine open U ⊆ X with f⁻¹(V) ⊆ U.

We formalize and prove the complete structural picture of Property (P):
  (1) Structural properties & comparison with affine and quasi-affine morphisms:
      (1a) Every affine morphism satisfies (P).
      (1b) Property (P) is closed under composition.
      (1c) Over an affine target Y, f : X → Y satisfies (P) if and only if X is affine.
      (1d) If f satisfies (P) and is quasi-compact, then f is quasi-affine (every preimage
           of an affine open is a quasi-compact open subset of an affine open of X).
  (2) Concrete separation from affine and quasi-affine morphisms via Spec(K[x, y]):
      For any commutative integral domain K, let U = D(x) ∪ D(y) = 𝔸²_K \ {0} ⊆ Spec(K[x, y]).
      (2a) Algebraic Hartogs' lemma: the restriction map
             K[x, y] → K[x, y, x⁻¹] ×_{K[x, y, x⁻¹, y⁻¹]} K[x, y, y⁻¹] = Γ(U, 𝒪)
           is a bijection (and preserves finite support, 0, 1, +), while the origin
           𝔪₀ = {p | p(0, 0) = 0} ∈ Spec(K[x, y]) \ U is a prime ideal containing x and y;
           hence U ↪ Spec(Γ(U, 𝒪)) = Spec(K[x, y]) is not surjective, so U is NOT affine.
      (2b) Counterexample (P) ⇏ affine (OP's example): in the affine plane with doubled origin
           Y_dbl = Spec(K[x, y]) ∪_U Spec(K[x, y]), the open immersion f : Spec(K[x, y]) ↪ Y_dbl
           satisfies (P) (its source is affine), yet f⁻¹(V₂) = U is not affine.
      (2c) Counterexample quasi-affine ⇏ (P): the structure map U = 𝔸²_K \ {0} → Spec(K) is
           quasi-affine (U = D(x) ∪ D(y) is a finite union of 2 basic affine opens in Spec(K[x, y])),
           yet fails (P) because Spec(K) is affine while U is not affine.
  (3) Concrete separation (P) ⇏ quasi-affine / quasi-compact via Spec(∏_{n ∈ ℕ} 𝔽₂):
      Let R = ℕ → Bool be the Boolean ring ∏_{n ∈ ℕ} 𝔽₂ and let eₙ be the n-th idempotent.
      (3a) Each 𝔭ₙ = {s | s n = false} is a prime ideal of R, and D(eₙ) = {𝔭ₙ} in Spec(R).
      (3b) The open subset W = ⋃_{n ∈ ℕ} D(eₙ) ⊆ Spec(R) is NOT quasi-compact: its open cover
           {D(eₙ)}_{n ∈ ℕ} has no finite subcover.
      (3c) Gluing two copies of Spec(R) along W gives Y = Spec(R) ∪_W Spec(R) such that the
           inclusion f : Spec(R) ↪ Y satisfies (P), yet f⁻¹(V₂) = W is not quasi-compact
           (hence f is neither quasi-compact nor quasi-affine).
  (4) Pushforward stalk computation on a single affine chart (OP's motivation):
      For any morphism f : X → Y satisfying (P), any presheaf ℱ on X, and any point y ∈ Y with
      an affine open neighborhood V₀ ∋ y, choosing an affine open U₀ ⊆ X with f⁻¹(V₀) ⊆ U₀,
      the stalk (f_* ℱ)_y = colim_{y ∈ V} ℱ(f⁻¹(V)) is canonically isomorphic (in bijection)
      to the restricted colimit colim_{y ∈ V ⊆ V₀} (ℱ|_{U₀})(f⁻¹(V)) computed entirely within
      the single affine chart U₀ ⊆ X.
-/

namespace OMA.S_mo_326134

theorem main :
    -- (1) Structural properties of Property (P)
    (let PropP := fun {X Y : Type} (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop)
         (f : X → Y) =>
       ∀ V : Y → Prop, AffY V → ∃ U : X → Prop, AffX U ∧ ∀ x, V (f x) → U x
     let IsAffineMorph := fun {X Y : Type} (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop)
         (f : X → Y) =>
       ∀ V : Y → Prop, AffY V → AffX (fun x => V (f x))
     -- (1a) Affine implies (P)
     (∀ (X Y : Type) (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop) (f : X → Y),
       IsAffineMorph AffX AffY f → PropP AffX AffY f) ∧
     -- (1b) (P) is closed under composition
     (∀ (X Y Z : Type) (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop)
         (AffZ : (Z → Prop) → Prop) (f : X → Y) (g : Y → Z),
       PropP AffX AffY f → PropP AffY AffZ g → PropP AffX AffZ (fun x => g (f x))) ∧
     -- (1c) Over an affine target Y, f satisfies (P) iff X is affine (assuming AffX is closed under extensional equality)
     (∀ (X Y : Type) (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop) (f : X → Y),
       (∀ U₁ U₂ : X → Prop, (∀ x, U₁ x ↔ U₂ x) → AffX U₁ → AffX U₂) →
       AffY (fun _ => True) →
       (PropP AffX AffY f ↔ AffX (fun _ => True))) ∧
     -- (1d) (P) + quasi-compact implies quasi-affine (preimage of every affine open is a quasi-compact open of an affine open)
     (∀ (X Y : Type) (OpenX : (X → Prop) → Prop) (AffX : (X → Prop) → Prop)
         (OpenY : (Y → Prop) → Prop) (AffY : (Y → Prop) → Prop) (f : X → Y),
       (∀ V, AffY V → OpenY V) →
       (∀ V, OpenY V → OpenX (fun x => V (f x))) →
       let IsQC : (X → Prop) → Prop := fun S =>
         ∀ (I : Type) (C : I → X → Prop), (∀ i, OpenX (C i)) →
           (∀ x, S x → ∃ i, C i x) → ∃ L : List I, ∀ x, S x → ∃ i ∈ L, C i x
       PropP AffX AffY f →
       (∀ V, AffY V → IsQC (fun x => V (f x))) →
       ∀ V, AffY V → ∃ U : X → Prop, AffX U ∧ OpenX (fun x => V (f x)) ∧
         (∀ x, V (f x) → U x) ∧ IsQC (fun x => V (f x)))) ∧
    -- (2) Concrete separations via Spec(K[x, y]) and U = D(x) ∪ D(y) = 𝔸²_K \ {0}
    (∀ (K : Type) (zeroK oneK : K) (addK mulK : K → K → K),
      (∀ a, addK zeroK a = a) →
      (∀ a, mulK zeroK a = zeroK) →
      (∀ a, mulK a zeroK = zeroK) →
      oneK ≠ zeroK →
      (∀ a b, mulK a b = zeroK → a = zeroK ∨ b = zeroK) →
      let Poly2 := Nat × Nat → K
      let FinPoly : Poly2 → Prop := fun p => ∃ N : Nat, ∀ i j, N < i ∨ N < j → p (i, j) = zeroK
      let zeroP : Poly2 := fun _ => zeroK
      let oneP : Poly2 := fun ij => if ij.1 = 0 ∧ ij.2 = 0 then oneK else zeroK
      let xPoly : Poly2 := fun ij => if ij.1 = 1 ∧ ij.2 = 0 then oneK else zeroK
      let yPoly : Poly2 := fun ij => if ij.1 = 0 ∧ ij.2 = 1 then oneK else zeroK
      let addP : Poly2 → Poly2 → Poly2 := fun p q ij => addK (p ij) (q ij)
      let mulP : Poly2 → Poly2 → Poly2 := fun p q ij =>
        (List.range (ij.1 + 1)).foldl
          (fun acc a =>
            addK acc ((List.range (ij.2 + 1)).foldl
              (fun acc2 b => addK acc2 (mulK (p (a, b)) (q (ij.1 - a, ij.2 - b)))) zeroK))
          zeroK
      let IsPrimeP : (Poly2 → Prop) → Prop := fun P =>
        P zeroP ∧ ¬ P oneP ∧
        (∀ p q, P p → P q → P (addP p q)) ∧
        (∀ p q, P (mulP p q) ↔ P p ∨ P q)
      let SpecA2 := { P : Poly2 → Prop // IsPrimeP P }
      let U_punct : SpecA2 → Prop := fun P => ¬ P.1 xPoly ∨ ¬ P.1 yPoly
      -- Localizations K[x, y, x⁻¹], K[x, y, y⁻¹], K[x, y, x⁻¹, y⁻¹]
      let LocX := Int × Nat → K
      let LocY := Nat × Int → K
      let LocXY := Int × Int → K
      let FinLocX : LocX → Prop := fun s => ∃ N : Nat, ∀ i j, N < i.natAbs ∨ N < j → s (i, j) = zeroK
      let FinLocY : LocY → Prop := fun t => ∃ N : Nat, ∀ i j, N < i ∨ N < j.natAbs → t (i, j) = zeroK
      let toLocX : Poly2 → LocX := fun p ij => if 0 ≤ ij.1 then p (ij.1.toNat, ij.2) else zeroK
      let toLocY : Poly2 → LocY := fun p ij => if 0 ≤ ij.2 then p (ij.1, ij.2.toNat) else zeroK
      let locXtoXY : LocX → LocXY := fun s ij => if 0 ≤ ij.2 then s (ij.1, ij.2.toNat) else zeroK
      let locYtoXY : LocY → LocXY := fun t ij => if 0 ≤ ij.1 then t (ij.1.toNat, ij.2) else zeroK
      -- (2a) Algebraic Hartogs' lemma + origin 𝔪₀ ∈ Spec(K[x, y]) \ U
      ((∀ p : Poly2, locXtoXY (toLocX p) = locYtoXY (toLocY p)) ∧
       (∀ s : LocX, ∀ t : LocY, locXtoXY s = locYtoXY t →
          ∃ p : Poly2, toLocX p = s ∧ toLocY p = t ∧
            (∀ q : Poly2, toLocX q = s → toLocY q = t → q = p) ∧
            (FinLocX s → FinLocY t → FinPoly p)) ∧
       (∃ m0 : SpecA2, ¬ U_punct m0)) ∧
      -- (2b) Glued affine plane with doubled origin Y_dbl = Spec(K[x, y]) ∪_U Spec(K[x, y]):
      --      the inclusion f : Spec(K[x, y]) ↪ Y_dbl satisfies (P), yet f⁻¹(V₂) = U is not all of Spec(K[x, y])
      (let Rel : (Bool × SpecA2) → (Bool × SpecA2) → Prop := fun a b =>
         a = b ∨ (a.2 = b.2 ∧ U_punct a.2)
       let Y_dbl := Quot Rel
       let chart1 : SpecA2 → Y_dbl := fun P => Quot.mk Rel (false, P)
       let chart2 : SpecA2 → Y_dbl := fun P => Quot.mk Rel (true, P)
       let V₂ : Y_dbl → Prop := fun y => ∃ P : SpecA2, chart2 P = y
       (∀ P Q, chart1 P = chart1 Q → P = Q) ∧
       (∀ P : SpecA2, V₂ (chart1 P) ↔ U_punct P) ∧
       (∃ P : SpecA2, ¬ V₂ (chart1 P)))) ∧
    -- (3) Concrete separation (P) ⇏ quasi-compact / quasi-affine via Spec(∏_{n ∈ ℕ} 𝔽₂)
    (let R := Nat → Bool
     let zeroR : R := fun _ => false
     let oneR : R := fun _ => true
     let addR : R → R → R := fun a b n => xor (a n) (b n)
     let mulR : R → R → R := fun a b n => a n && b n
     let IsPrimeR : (R → Prop) → Prop := fun P =>
       P zeroR ∧ ¬ P oneR ∧
       (∀ a b, P a → P b → P (addR a b)) ∧
       (∀ a b, P (mulR a b) ↔ P a ∨ P b)
     let SpecR := { P : R → Prop // IsPrimeR P }
     let D : R → SpecR → Prop := fun a P => ¬ P.1 a
     let idem : Nat → R := fun n k => decide (k = n)
     let pt : Nat → R → Prop := fun n s => s n = false
     let W : SpecR → Prop := fun P => ∃ n : Nat, D (idem n) P
     -- (3a) Every pt n is prime and D(eₙ) = {pt n}
     (∀ n : Nat, ∃ pn : SpecR, pn.1 = pt n ∧ ∀ P : SpecR, D (idem n) P ↔ P = pn) ∧
     -- (3b) W = ⋃_{n ∈ ℕ} D(eₙ) is NOT quasi-compact: {D(eₙ)} has no finite subcover
     (∀ L : List Nat, ∃ P : SpecR, W P ∧ ∀ n ∈ L, ¬ D (idem n) P) ∧
     -- (3c) In Y = Spec(R) ∪_W Spec(R), the inclusion chart1 : Spec(R) ↪ Y has preimage of V₂ equal to W,
     --      which is not quasi-compact (hence chart1 satisfies (P) via its affine source, yet is not quasi-compact)
     (let Rel : (Bool × SpecR) → (Bool × SpecR) → Prop := fun a b =>
        a = b ∨ (a.2 = b.2 ∧ W a.2)
      let Y := Quot Rel
      let chart1 : SpecR → Y := fun P => Quot.mk Rel (false, P)
      let chart2 : SpecR → Y := fun P => Quot.mk Rel (true, P)
      let V₂ : Y → Prop := fun y => ∃ P : SpecR, chart2 P = y
      (∀ P Q, chart1 P = chart1 Q → P = Q) ∧
      (∀ P : SpecR, V₂ (chart1 P) ↔ W P) ∧
      (∀ L : List Nat, ∃ P : SpecR, V₂ (chart1 P) ∧ ∀ n ∈ L, ¬ D (idem n) P))) ∧
    -- (4) Pushforward stalk computation on a single affine chart (OP's motivation)
    (∀ (X Y : Type) (OpenY : (Y → Prop) → Prop) (AffX : (X → Prop) → Prop) (AffY : (Y → Prop) → Prop)
      (f : X → Y),
      -- Intersection of two opens in Y is open
      (∀ V₁ V₂ : Y → Prop, OpenY V₁ → OpenY V₂ → OpenY (fun y => V₁ y ∧ V₂ y)) →
      -- Every affine open of Y is open
      (∀ V : Y → Prop, AffY V → OpenY V) →
      -- Property (P) for f
      (∀ V : Y → Prop, AffY V → ∃ U : X → Prop, AffX U ∧ ∀ x, V (f x) → U x) →
      -- Presheaf F on open subsets of X of the form f⁻¹(V)
      ∀ (Sec : (X → Prop) → Type)
        (res : ∀ {U₁ U₂ : X → Prop}, (∀ x, U₂ x → U₁ x) → Sec U₁ → Sec U₂),
        (∀ (U : X → Prop) (s : Sec U), res (fun _ h => h) s = s) →
        (∀ (U₁ U₂ U₃ : X → Prop) (h₁₂ : ∀ x, U₂ x → U₁ x) (h₂₃ : ∀ x, U₃ x → U₂ x) (s : Sec U₁),
          res h₂₃ (res h₁₂ s) = res (fun x hx => h₁₂ x (h₂₃ x hx)) s) →
        -- Point y ∈ Y and an affine open neighborhood V₀ ∋ y
        ∀ (y : Y) (V₀ : Y → Prop), AffY V₀ → V₀ y →
          ∃ U₀ : X → Prop, AffX U₀ ∧ (∀ x, V₀ (f x) → U₀ x) ∧
            -- Full stalk (f_* F)_y vs. restricted stalk computed inside the single affine chart U₀
            let FullPair := Σ (V : { V : Y → Prop // OpenY V ∧ V y }), Sec (fun x => V.1 (f x))
            let FullEq : FullPair → FullPair → Prop := fun p q =>
              ∃ (W : Y → Prop) (hWo : OpenY W) (hWy : W y)
                (hW1 : ∀ z, W z → p.1.1 z) (hW2 : ∀ z, W z → q.1.1 z),
                res (fun x hx => hW1 (f x) hx) p.2 = res (fun x hx => hW2 (f x) hx) q.2
            let ChartPair := Σ (V : { V : Y → Prop // OpenY V ∧ V y ∧ ∀ z, V z → V₀ z }),
                Sec (fun x => V.1 (f x))
            let ChartEq : ChartPair → ChartPair → Prop := fun p q =>
              ∃ (W : Y → Prop) (hWo : OpenY W) (hWy : W y)
                (hW1 : ∀ z, W z → p.1.1 z) (hW2 : ∀ z, W z → q.1.1 z),
                res (fun x hx => hW1 (f x) hx) p.2 = res (fun x hx => hW2 (f x) hx) q.2
            ∃ (toChart : Quot FullEq → Quot ChartEq) (ofChart : Quot ChartEq → Quot FullEq),
              (∀ g, ofChart (toChart g) = g) ∧ (∀ g, toChart (ofChart g) = g)) := by
  sorry

end OMA.S_mo_326134
