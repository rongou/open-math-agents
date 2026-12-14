import Mathlib.Logic.Basic

/-!
# Crossed Products of A by ℤ: Non-Stably Isomorphic Examples (MO 410220)

Source: https://mathoverflow.net/questions/410220
Title: Crossed products of A by ℤ: non-stably isomorphic examples

We exhibit the simplest base *-algebra / C*-algebra A = K × K (e.g., A = ℂ² = C({0, 1}))
equipped with two explicit *-automorphisms:
  • φ = id_A : (a, b) ↦ (a, b),
  • ψ = flip : (a, b) ↦ (b, a),
and prove:
  (1) Exact *-algebra isomorphisms of the crossed products:
        A ⋊_φ ℤ ≅_* K[t, t⁻¹] × K[t, t⁻¹],
        A ⋊_ψ ℤ ≅_* M₂(K[z, z⁻¹]),
      together with the *-algebra involution laws on A ⋊_φ ℤ and A ⋊_ψ ℤ.
  (2) For any commutative integral domain K with decidable equality, the Laurent
      polynomial ring K[z, z⁻¹] has no nontrivial idempotents (e² = e → e = 0 ∨ e = 1).
  (3) Algebraic stabilization obstruction: for any unital semiring R (1 ≠ 0) with no
      nontrivial central idempotents (in particular R = K[z, z⁻¹] or R = C(𝕋)),
      (R × R) ⊗ M_∞ splits as a nontrivial direct sum of two nonzero two-sided ideals,
      whereas M₂(R) ⊗ M_∞ is indecomposable as a direct sum of two-sided ideals; hence
      there is no ring isomorphism (R × R) ⊗ M_∞ ≅ M₂(R) ⊗ M_∞. In particular,
      (A ⋊_φ ℤ) ⊗ M_∞ ≇ (A ⋊_ψ ℤ) ⊗ M_∞.
  (4) Topological / C*-algebraic stabilization obstruction: any topological algebra S
      (such as M₂(C(𝕋)) ⊗ 𝕂 ≅ C(𝕋) ⊗ 𝕂) containing an idempotent e₀ whose corner
      e₀ S e₀ has no nontrivial central idempotents and whose generated two-sided ideal
      is dense in S admits no nontrivial decomposition S = I ⊕ J into closed two-sided
      ideals, and therefore cannot be topologically isomorphic to any nontrivial direct
      sum S₁ ⊕ S₂ (such as (C(𝕋) ⊕ C(𝕋)) ⊗ 𝕂 ≅ (C(𝕋) ⊗ 𝕂) ⊕ (C(𝕋) ⊗ 𝕂)).
-/

namespace OMA.S_mo_410220

theorem main :
    -- (1) & (2): Explicit crossed products over A = K × K with φ = id and ψ = flip
    (∀ (K : Type) [DecidableEq K]
      (zeroK oneK : K) (addK mulK : K → K → K) (negK starK : K → K),
      (∀ a b c, addK (addK a b) c = addK a (addK b c)) →
      (∀ a b, addK a b = addK b a) →
      (∀ a, addK a zeroK = a) →
      (∀ a, addK a (negK a) = zeroK) →
      (∀ a b, mulK a b = mulK b a) →
      (∀ a, mulK a oneK = a) →
      (∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c)) →
      (∀ a, starK (starK a) = a) →
      (∀ a b, starK (addK a b) = addK (starK a) (starK b)) →
      (∀ a b, starK (mulK a b) = mulK (starK a) (starK b)) →
      let sumRange : {R : Type} → R → (R → R → R) → Nat → (Int → R) → R :=
        fun z a N h =>
          (List.range (2 * N + 1)).foldl (fun acc (k : Nat) => a acc (h (Int.ofNat k - Int.ofNat N))) z
      let zeroA : K × K := (zeroK, zeroK)
      let oneA : K × K := (oneK, oneK)
      let addA : (K × K) → (K × K) → (K × K) := fun x y => (addK x.1 y.1, addK x.2 y.2)
      let mulA : (K × K) → (K × K) → (K × K) := fun x y => (mulK x.1 y.1, mulK x.2 y.2)
      let starA : (K × K) → (K × K) := fun x => (starK x.1, starK x.2)
      -- Automorphisms φ = id and ψ = flip on A = K × K
      let actPhi : Int → (K × K) → (K × K) := fun _ x => x
      let actPsi : Int → (K × K) → (K × K) := fun m x => if m % 2 = 0 then x else (x.2, x.1)
      -- Finite-support predicate on ℤ → R
      let FinSupp : {R : Type} → R → (Int → R) → Prop :=
        fun z f => ∃ N : Nat, ∀ n : Int, N < n.natAbs → f n = z
      -- Crossed-product operations on finite-support functions ℤ → A
      let zeroCP : Int → K × K := fun _ => zeroA
      let oneCP : Int → K × K := fun n => if n = 0 then oneA else zeroA
      let addCP : (Int → K × K) → (Int → K × K) → (Int → K × K) :=
        fun f g n => addA (f n) (g n)
      let IsMulCP : (Int → (K × K) → (K × K)) →
          (Int → K × K) → (Int → K × K) → (Int → K × K) → Prop :=
        fun act f g h =>
          ∃ N : Nat, (∀ n : Int, N < n.natAbs → f n = zeroA) ∧
            ∀ k : Int, h k = sumRange zeroA addA N (fun m => mulA (f m) (act m (g (k - m))))
      let starCP : (Int → (K × K) → (K × K)) → (Int → K × K) → (Int → K × K) :=
        fun act f k => act k (starA (f (-k)))
      -- Laurent ring K[t, t⁻¹] operations on finite-support functions ℤ → K
      let zeroL : Int → K := fun _ => zeroK
      let oneL : Int → K := fun n => if n = 0 then oneK else zeroK
      let addL : (Int → K) → (Int → K) → (Int → K) := fun p q n => addK (p n) (q n)
      let IsMulL : (Int → K) → (Int → K) → (Int → K) → Prop :=
        fun p q r =>
          ∃ N : Nat, (∀ n : Int, N < n.natAbs → p n = zeroK) ∧
            ∀ k : Int, r k = sumRange zeroK addK N (fun m => mulK (p m) (q (k - m)))
      let starL : (Int → K) → (Int → K) := fun p k => starK (p (-k))
      -- 2×2 matrix algebra M₂(K[z, z⁻¹]) = (L × L) × (L × L)
      let L := Int → K
      let M2 := (L × L) × (L × L)
      let FinSuppM2 : M2 → Prop := fun M =>
        FinSupp zeroK M.1.1 ∧ FinSupp zeroK M.1.2 ∧ FinSupp zeroK M.2.1 ∧ FinSupp zeroK M.2.2
      let zeroM2 : M2 := ((zeroL, zeroL), (zeroL, zeroL))
      let oneM2 : M2 := ((oneL, zeroL), (zeroL, oneL))
      let addM2 : M2 → M2 → M2 := fun X Y =>
        ((addL X.1.1 Y.1.1, addL X.1.2 Y.1.2), (addL X.2.1 Y.2.1, addL X.2.2 Y.2.2))
      let IsMulM2 : M2 → M2 → M2 → Prop := fun X Y Z =>
        ∃ p11a p11b p12a p12b p21a p21b p22a p22b : L,
          IsMulL X.1.1 Y.1.1 p11a ∧ IsMulL X.1.2 Y.2.1 p11b ∧ Z.1.1 = addL p11a p11b ∧
          IsMulL X.1.1 Y.1.2 p12a ∧ IsMulL X.1.2 Y.2.2 p12b ∧ Z.1.2 = addL p12a p12b ∧
          IsMulL X.2.1 Y.1.1 p21a ∧ IsMulL X.2.2 Y.2.1 p21b ∧ Z.2.1 = addL p21a p21b ∧
          IsMulL X.2.1 Y.1.2 p22a ∧ IsMulL X.2.2 Y.2.2 p22b ∧ Z.2.2 = addL p22a p22b
      let starM2 : M2 → M2 := fun X =>
        ((starL X.1.1, starL X.2.1), (starL X.1.2, starL X.2.2))
      -- (1a) *-algebra involution laws on both crossed products A ⋊_φ ℤ and A ⋊_ψ ℤ
      ((∀ f : Int → K × K, starCP actPhi (starCP actPhi f) = f ∧
          starCP actPsi (starCP actPsi f) = f) ∧
       (∀ f g : Int → K × K,
          starCP actPhi (addCP f g) = addCP (starCP actPhi f) (starCP actPhi g) ∧
          starCP actPsi (addCP f g) = addCP (starCP actPsi f) (starCP actPsi g)) ∧
       (∀ f g h : Int → K × K,
          (FinSupp zeroA g → IsMulCP actPhi f g h →
            IsMulCP actPhi (starCP actPhi g) (starCP actPhi f) (starCP actPhi h)) ∧
          (FinSupp zeroA g → IsMulCP actPsi f g h →
            IsMulCP actPsi (starCP actPsi g) (starCP actPsi f) (starCP actPsi h)))) ∧
      -- (1b) Explicit *-algebra isomorphism A ⋊_φ ℤ ≅_* K[t, t⁻¹] × K[t, t⁻¹]
      (∃ (toProd : (Int → K × K) → L × L) (ofProd : L × L → (Int → K × K)),
        (∀ f, FinSupp zeroA f → FinSupp zeroK (toProd f).1 ∧ FinSupp zeroK (toProd f).2) ∧
        (∀ p, FinSupp zeroK p.1 → FinSupp zeroK p.2 → FinSupp zeroA (ofProd p)) ∧
        (∀ f, ofProd (toProd f) = f) ∧
        (∀ p, toProd (ofProd p) = p) ∧
        toProd zeroCP = (zeroL, zeroL) ∧
        toProd oneCP = (oneL, oneL) ∧
        (∀ f g, toProd (addCP f g) = (addL (toProd f).1 (toProd g).1, addL (toProd f).2 (toProd g).2)) ∧
        (∀ f g h, IsMulCP actPhi f g h →
          IsMulL (toProd f).1 (toProd g).1 (toProd h).1 ∧
          IsMulL (toProd f).2 (toProd g).2 (toProd h).2) ∧
        (∀ f, toProd (starCP actPhi f) = (starL (toProd f).1, starL (toProd f).2))) ∧
      -- (1c) Explicit *-algebra isomorphism A ⋊_ψ ℤ ≅_* M₂(K[z, z⁻¹])
      (∃ (toM2 : (Int → K × K) → M2) (ofM2 : M2 → (Int → K × K)),
        (∀ f, FinSupp zeroA f → FinSuppM2 (toM2 f)) ∧
        (∀ M, FinSuppM2 M → FinSupp zeroA (ofM2 M)) ∧
        (∀ f, ofM2 (toM2 f) = f) ∧
        (∀ M, toM2 (ofM2 M) = M) ∧
        toM2 zeroCP = zeroM2 ∧
        toM2 oneCP = oneM2 ∧
        (∀ f g, toM2 (addCP f g) = addM2 (toM2 f) (toM2 g)) ∧
        (∀ f g h, IsMulCP actPsi f g h →
          IsMulM2 (toM2 f) (toM2 g) (toM2 h)) ∧
        (∀ f, toM2 (starCP actPsi f) = starM2 (toM2 f))) ∧
      -- (2) Integral-domain / connectedness property of K[z, z⁻¹]
      ((∀ a b, mulK a b = zeroK → a = zeroK ∨ b = zeroK) →
       ∀ e : L, IsMulL e e e → e = zeroL ∨ e = oneL)) ∧
    -- (3) Algebraic stabilization obstruction: (R × R) ⊗ M_∞ ≇ M₂(R) ⊗ M_∞
    (∀ (R : Type) (zeroR oneR : R) (addR mulR : R → R → R),
      (∀ a b c, addR (addR a b) c = addR a (addR b c)) →
      (∀ a b, addR a b = addR b a) →
      (∀ a, addR a zeroR = a) →
      (∀ a, mulR oneR a = a) →
      (∀ a, mulR a oneR = a) →
      (∀ a, mulR zeroR a = zeroR) →
      (∀ a, mulR a zeroR = zeroR) →
      (∀ a b c, mulR a (addR b c) = addR (mulR a b) (mulR a c)) →
      (∀ a b c, mulR (addR a b) c = addR (mulR a c) (mulR b c)) →
      oneR ≠ zeroR →
      (∀ e : R, mulR e e = e → (∀ c, mulR e c = mulR c e) → e = zeroR ∨ e = oneR) →
      let sumNat : {B : Type} → B → (B → B → B) → Nat → (Nat → B) → B :=
        fun z a N h => (List.range N).foldl (fun acc k => a acc (h k)) z
      let FinMat : {B : Type} → B → (Nat → Nat → B) → Prop :=
        fun z M => ∃ N : Nat, ∀ i j : Nat, N ≤ i ∨ N ≤ j → M i j = z
      let IsMatMul : {B : Type} → B → (B → B → B) → (B → B → B) →
          (Nat → Nat → B) → (Nat → Nat → B) → (Nat → Nat → B) → Prop :=
        fun z a m X Y Z =>
          ∃ N : Nat, (∀ i j : Nat, N ≤ i ∨ N ≤ j → X i j = z) ∧
            ∀ i j : Nat, Z i j = sumNat z a N (fun k => m (X i k) (Y k j))
      -- Ring B₁ = R × R
      let zeroP : R × R := (zeroR, zeroR)
      let addP : (R × R) → (R × R) → (R × R) := fun x y => (addR x.1 y.1, addR x.2 y.2)
      let mulP : (R × R) → (R × R) → (R × R) := fun x y => (mulR x.1 y.1, mulR x.2 y.2)
      -- Ring B₂ = M₂(R) = (R × R) × (R × R)
      let M2R := (R × R) × (R × R)
      let zeroM : M2R := ((zeroR, zeroR), (zeroR, zeroR))
      let addM : M2R → M2R → M2R := fun X Y =>
        ((addR X.1.1 Y.1.1, addR X.1.2 Y.1.2), (addR X.2.1 Y.2.1, addR X.2.2 Y.2.2))
      let mulM : M2R → M2R → M2R := fun X Y =>
        ((addR (mulR X.1.1 Y.1.1) (mulR X.1.2 Y.2.1), addR (mulR X.1.1 Y.1.2) (mulR X.1.2 Y.2.2)),
         (addR (mulR X.2.1 Y.1.1) (mulR X.2.2 Y.2.1), addR (mulR X.2.1 Y.1.2) (mulR X.2.2 Y.2.2)))
      -- No ring isomorphism between (R × R) ⊗ M_∞ and M₂(R) ⊗ M_∞
      ¬ ∃ (Φ : (Nat → Nat → R × R) → (Nat → Nat → M2R))
          (Ψ : (Nat → Nat → M2R) → (Nat → Nat → R × R)),
          (∀ X, FinMat zeroP X → FinMat zeroM (Φ X)) ∧
          (∀ Y, FinMat zeroM Y → FinMat zeroP (Ψ Y)) ∧
          (∀ X, FinMat zeroP X → Ψ (Φ X) = X) ∧
          (∀ Y, FinMat zeroM Y → Φ (Ψ Y) = Y) ∧
          Φ (fun _ _ => zeroP) = (fun _ _ => zeroM) ∧
          (∀ X Y, FinMat zeroP X → FinMat zeroP Y →
            Φ (fun i j => addP (X i j) (Y i j)) = fun i j => addM (Φ X i j) (Φ Y i j)) ∧
          (∀ X Y Z, FinMat zeroP X → FinMat zeroP Y → FinMat zeroP Z →
            IsMatMul zeroP addP mulP X Y Z → IsMatMul zeroM addM mulM (Φ X) (Φ Y) (Φ Z))) ∧
    -- (4) Topological / C*-algebraic stabilization obstruction (e.g., (C(𝕋) ⊕ C(𝕋)) ⊗ 𝕂 ≇ M₂(C(𝕋)) ⊗ 𝕂)
    (∀ (S : Type) (zeroS : S) (addS mulS : S → S → S) (IsClosed : (S → Prop) → Prop) (e₀ : S),
      (∀ a, addS a zeroS = a) →
      (∀ a, addS zeroS a = a) →
      (∀ a b c, mulS (mulS a b) c = mulS a (mulS b c)) →
      (∀ a b c, mulS a (addS b c) = addS (mulS a b) (mulS a c)) →
      (∀ a b c, mulS (addS a b) c = addS (mulS a c) (mulS b c)) →
      mulS e₀ e₀ = e₀ →
      -- Corner e₀ S e₀ has no nontrivial central idempotents
      (∀ a : S, mulS e₀ a = a → mulS a e₀ = a → mulS a a = a →
        (∀ c : S, mulS e₀ c = c → mulS c e₀ = c → mulS a c = mulS c a) →
        a = zeroS ∨ a = e₀) →
      -- Two-sided ideal generated by e₀ is dense in S
      (∀ I : S → Prop, IsClosed I →
        (∀ x y, I x → I (mulS x y) ∧ I (mulS y x)) →
        I e₀ → ∀ x : S, I x) →
      -- Then S admits no nontrivial direct-sum decomposition into two nonzero closed two-sided ideals
      ∀ I J : S → Prop,
        IsClosed I → IsClosed J →
        (∀ x y, I x → I (mulS x y) ∧ I (mulS y x)) →
        (∀ x y, J x → J (mulS x y) ∧ J (mulS y x)) →
        (∀ x, I x → J x → x = zeroS) →
        (∀ x, ∃ a b, I a ∧ J b ∧ x = addS a b) →
        (∀ x, I x → x = zeroS) ∨ (∀ x, J x → x = zeroS)) := by
  sorry

end OMA.S_mo_410220
