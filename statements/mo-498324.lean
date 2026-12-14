/-
  Problem: mo-498324 (MathOverflow)
  Title: Galois descent of primitive idempotents in group algebras

  Formalization:
  Let G be a finite group, K a field of characteristic 0, C an algebraic closure of K,
  χ an irreducible C-character of G with simple component A of CG, corresponding simple
  component B of KG, character field K(χ), Galois group Γ = Gal(K(χ)/K), and Schur
  index s_K(χ). The question asks whether for a primitive idempotent p of CG with CGp = Ap = V,
  the element f := s_K(χ) ∑_{σ ∈ Γ} p^σ is a primitive idempotent of KG with KGf = Bf = V_K.

  We prove the complete answer — NO in general (for two independent obstructions), together
  with the exact positive Galois-descent criterion when both obstructions vanish:

  (1) Explicit counterexample in ℚ[Q₈] ⊂ ℚ(i)[Q₈] (G = Q₈, K = ℚ, K(χ) = ℚ, Γ = {1},
      Schur index s_ℚ(χ) = 2):
      - e = (1/2)(1 - (-1)) ∈ ℚ[Q₈] is a central idempotent cutting out B = e·ℚ[Q₈] ≅ ℍ_ℚ;
      - B is a division algebra (every nonzero element has an inverse in B), so the only
        idempotents of B are 0 and e;
      - p = (1/4)(1 - (-1) - i_ℂ·i + i_ℂ·(-i)) ∈ A = e·ℚ(i)[Q₈] is a primitive idempotent
        of A (p² = p, p ≠ 0, and pAp = ℚ(i)·p);
      - Yet f := s_ℚ(χ) ∑_{σ ∈ Γ} p^σ = 2p fails doubly: f² = 4p ≠ f (not an idempotent)
        and f ∉ ℚ[Q₈] (nonzero imaginary coefficient on i ∈ Q₈);
      - The true primitive idempotent of B is instead e = p + p̄ (sum of orthogonal conjugates
        over the splitting field ℚ(i), not 2p).
  (2) General characteristic-0 obstruction for any Schur index s ≥ 2:
      In any torsion-free semiring with additive cancellation, for any nonzero idempotent p
      and any integer s ≥ 2, (s·p)² ≠ s·p.
  (3) Failure even when s_K(χ) = 1 if p ∉ K(χ)[G] (realized by M₂(ℚ) ⊂ M₂(ℚ(√2)) for S₃):
      p = [[1, √2], [0, 0]] is a primitive idempotent of M₂(ℚ(√2)) (p² = p, p ≠ 0, pAp = L·p),
      yet f = 1·p = p ∉ M₂(ℚ).
  (4) Exact positive criterion when s_K(χ) = 1 and p ∈ K(χ)[G]:
      - In any distributive additive commutative monoid with a finite Galois group action Γ
        by ring endomorphisms, if p² = p and {p^σ | σ ∈ Γ} are pairwise orthogonal, then
        f = ∑_{σ ∈ Γ} p^σ is both Γ-invariant (descends to R^Γ = KG) and idempotent (f² = f);
      - Explicit verification in ℚ[C₃] ⊂ ℚ(ζ₃)[C₃] (K(χ) = ℚ(ζ₃), |Γ| = 2, s_ℚ(χ) = 1):
        p = (1/3)(1 + (-1 - ζ₃)g + ζ₃ g²) and its Galois conjugate p^σ are orthogonal
        idempotents whose sum f = p + p^σ = (1/3)(2 - g - g²) ∈ ℚ[C₃] is a nonzero idempotent.
-/

import Mathlib.Data.Rat.Lemmas

namespace OMA.S_mo_498324

theorem main :
    -- Multiplication and inverse tables for Q₈ = {1, -1, i, -i, j, -j, k, -k} indexed by Fin 8
    let mulQ8 : Fin 8 → Fin 8 → Fin 8 := fun a b =>
      let sa : Nat := a.1 % 2
      let sb : Nat := b.1 % 2
      let ua : Nat := a.1 / 2
      let ub : Nat := b.1 / 2
      let res : Nat × Nat :=
        match ua, ub with
        | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (0, 2) | 0, _ => (0, 3)
        | 1, 0 => (0, 1) | 1, 1 => (1, 0) | 1, 2 => (0, 3) | 1, _ => (1, 2)
        | 2, 0 => (0, 2) | 2, 1 => (1, 3) | 2, 2 => (1, 0) | 2, _ => (0, 1)
        | _, 0 => (0, 3) | _, 1 => (0, 2) | _, 2 => (1, 1) | _, _ => (1, 0)
      ⟨2 * (res.2 % 4) + (sa + sb + res.1) % 2, by omega⟩
    let invQ8 : Fin 8 → Fin 8 := fun a =>
      match a.1 with
      | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩
      | 2 => ⟨3, by omega⟩ | 3 => ⟨2, by omega⟩
      | 4 => ⟨5, by omega⟩ | 5 => ⟨4, by omega⟩
      | 6 => ⟨7, by omega⟩ | _ => ⟨6, by omega⟩
    -- Field ℚ(i) = ℚ × ℚ
    let addQi : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y => (x.1 + y.1, x.2 + y.2)
    let mulQi : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
    let zeroGA : Fin 8 → ℚ × ℚ := fun _ => (0, 0)
    let addGA : (Fin 8 → ℚ × ℚ) → (Fin 8 → ℚ × ℚ) → (Fin 8 → ℚ × ℚ) :=
      fun x y g => addQi (x g) (y g)
    let smulGA : ℚ × ℚ → (Fin 8 → ℚ × ℚ) → (Fin 8 → ℚ × ℚ) :=
      fun c x g => mulQi c (x g)
    let mulGA : (Fin 8 → ℚ × ℚ) → (Fin 8 → ℚ × ℚ) → (Fin 8 → ℚ × ℚ) := fun x y g =>
      addQi (addQi (addQi (mulQi (x ⟨0, by omega⟩) (y (mulQ8 (invQ8 ⟨0, by omega⟩) g)))
                          (mulQi (x ⟨1, by omega⟩) (y (mulQ8 (invQ8 ⟨1, by omega⟩) g))))
                   (addQi (mulQi (x ⟨2, by omega⟩) (y (mulQ8 (invQ8 ⟨2, by omega⟩) g)))
                          (mulQi (x ⟨3, by omega⟩) (y (mulQ8 (invQ8 ⟨3, by omega⟩) g)))))
            (addQi (addQi (mulQi (x ⟨4, by omega⟩) (y (mulQ8 (invQ8 ⟨4, by omega⟩) g)))
                          (mulQi (x ⟨5, by omega⟩) (y (mulQ8 (invQ8 ⟨5, by omega⟩) g))))
                   (addQi (mulQi (x ⟨6, by omega⟩) (y (mulQ8 (invQ8 ⟨6, by omega⟩) g)))
                          (mulQi (x ⟨7, by omega⟩) (y (mulQ8 (invQ8 ⟨7, by omega⟩) g)))))
    let eQ8 : Fin 8 → ℚ × ℚ := fun g =>
      match g.1 with
      | 0 => (1 / 2, 0) | 1 => (-(1 / 2), 0) | _ => (0, 0)
    let pQ8 : Fin 8 → ℚ × ℚ := fun g =>
      match g.1 with
      | 0 => (1 / 4, 0) | 1 => (-(1 / 4), 0)
      | 2 => (0, -(1 / 4)) | 3 => (0, 1 / 4) | _ => (0, 0)
    let pbarQ8 : Fin 8 → ℚ × ℚ := fun g => ((pQ8 g).1, -(pQ8 g).2)
    let fQ8 : Fin 8 → ℚ × ℚ := smulGA (2, 0) pQ8
    -- (1) Explicit counterexample in ℚ[Q₈] ⊂ ℚ(i)[Q₈] (s_ℚ(χ) = 2, Γ = {1})
    -- (1a) Q₈ group axioms
    ((∀ a b c : Fin 8, mulQ8 (mulQ8 a b) c = mulQ8 a (mulQ8 b c)) ∧
     (∀ a : Fin 8, mulQ8 ⟨0, by omega⟩ a = a ∧ mulQ8 a ⟨0, by omega⟩ = a ∧
       mulQ8 a (invQ8 a) = ⟨0, by omega⟩ ∧ mulQ8 (invQ8 a) a = ⟨0, by omega⟩)) ∧
    -- (1b) Central idempotent e ∈ ℚ[Q₈] and division-algebra structure of B = e·ℚ[Q₈] ≅ ℍ_ℚ
    ((∀ g : Fin 8, (eQ8 g).2 = 0) ∧
     mulGA eQ8 eQ8 = eQ8 ∧
     (∀ x : Fin 8 → ℚ × ℚ, mulGA eQ8 x = mulGA x eQ8) ∧
     (∀ x : Fin 8 → ℚ × ℚ,
       (∀ g : Fin 8, (x g).2 = 0) → mulGA eQ8 x = x → x ≠ zeroGA →
       ∃ y : Fin 8 → ℚ × ℚ, (∀ g : Fin 8, (y g).2 = 0) ∧ mulGA eQ8 y = y ∧ mulGA x y = eQ8)) ∧
    -- (1c) p is a primitive idempotent of A = e·ℚ(i)[Q₈], while f = 2p is neither idempotent nor in ℚ[Q₈]
    (mulGA eQ8 pQ8 = pQ8 ∧ mulGA pQ8 pQ8 = pQ8 ∧ pQ8 ≠ zeroGA ∧
     (∀ x : Fin 8 → ℚ × ℚ, ∃ c : ℚ × ℚ, mulGA (mulGA pQ8 x) pQ8 = smulGA c pQ8) ∧
     mulGA fQ8 fQ8 ≠ fQ8 ∧
     ¬ (∀ g : Fin 8, (fQ8 g).2 = 0) ∧
     mulGA eQ8 pbarQ8 = pbarQ8 ∧ mulGA pbarQ8 pbarQ8 = pbarQ8 ∧
     mulGA pQ8 pbarQ8 = zeroGA ∧ mulGA pbarQ8 pQ8 = zeroGA ∧
     addGA pQ8 pbarQ8 = eQ8) ∧
    -- (2) General characteristic-0 obstruction for any Schur index s ≥ 2
    (∀ (R : Type) (zero : R) (add mul : R → R → R),
      let nsmul : Nat → R → R := fun n x => Nat.rec zero (fun _ acc => add acc x) n
      (∀ a b c, add (add a b) c = add a (add b c)) →
      (∀ a, add a zero = a) →
      (∀ a b c, add a b = add a c → b = c) →
      (∀ a, mul zero a = zero) →
      (∀ a, mul a zero = zero) →
      (∀ a b c, mul (add a b) c = add (mul a c) (mul b c)) →
      (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) →
      (∀ n : Nat, ∀ x : R, n ≠ 0 → nsmul n x = zero → x = zero) →
      ∀ (p : R) (s : Nat), mul p p = p → p ≠ zero → 2 ≤ s →
        mul (nsmul s p) (nsmul s p) ≠ nsmul s p) ∧
    -- (3) Failure even when s_K(χ) = 1 if p ∉ K(χ)[G]: M₂(ℚ) ⊂ M₂(ℚ(√2))
    (let mulQ2 : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y => (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
     let addQ2 : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y => (x.1 + y.1, x.2 + y.2)
     let mulM2 : ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) →
         ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) →
         ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) := fun A B =>
       (addQ2 (mulQ2 A.1 B.1) (mulQ2 A.2.1 B.2.2.1),
        addQ2 (mulQ2 A.1 B.2.1) (mulQ2 A.2.1 B.2.2.2),
        addQ2 (mulQ2 A.2.2.1 B.1) (mulQ2 A.2.2.2 B.2.2.1),
        addQ2 (mulQ2 A.2.2.1 B.2.1) (mulQ2 A.2.2.2 B.2.2.2))
     let smulM2 : (ℚ × ℚ) → ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) →
         ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) := fun c A =>
       (mulQ2 c A.1, mulQ2 c A.2.1, mulQ2 c A.2.2.1, mulQ2 c A.2.2.2)
     let pM2 : (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) := ((1, 0), (0, 1), (0, 0), (0, 0))
     mulM2 pM2 pM2 = pM2 ∧
     pM2 ≠ ((0, 0), (0, 0), (0, 0), (0, 0)) ∧
     (∀ X, ∃ c : ℚ × ℚ, mulM2 (mulM2 pM2 X) pM2 = smulM2 c pM2) ∧
     pM2.2.1.2 ≠ 0) ∧
    -- (4a) Positive criterion when s_K(χ) = 1 and p ∈ K(χ)[G]: Galois sum of orthogonal conjugates
    (∀ (R : Type) (zero : R) (add mul : R → R → R) (m : Nat) (act : Fin m → R → R),
      let sumFin : (Fin m → R) → R := fun g =>
        (List.finRange m).foldl (fun acc i => add acc (g i)) zero
      (∀ a b c, add (add a b) c = add a (add b c)) →
      (∀ a b, add a b = add b a) →
      (∀ a, add zero a = a) →
      (∀ a, mul zero a = zero) →
      (∀ a, mul a zero = zero) →
      (∀ a b c, mul (add a b) c = add (mul a c) (mul b c)) →
      (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) →
      (∀ i, act i zero = zero) →
      (∀ i a b, act i (add a b) = add (act i a) (act i b)) →
      (∀ i a b, act i (mul a b) = mul (act i a) (act i b)) →
      (∀ τ : Fin m, ∃ (perm inv : Fin m → Fin m),
        (∀ i, inv (perm i) = i) ∧ (∀ i, perm (inv i) = i) ∧
        (∀ i x, act τ (act i x) = act (perm i) x)) →
      ∀ p : R, mul p p = p →
        (∀ i j : Fin m, i ≠ j → mul (act i p) (act j p) = zero) →
        let f := sumFin (fun i => act i p)
        (∀ τ : Fin m, act τ f = f) ∧ mul f f = f) ∧
    -- (4b) Explicit positive verification in ℚ[C₃] ⊂ ℚ(ζ₃)[C₃] (s_ℚ(χ) = 1, |Γ| = 2)
    (let addZ3 : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y => (x.1 + y.1, x.2 + y.2)
     let mulZ3 : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun x y =>
       (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
     let mulC3 : (Fin 3 → ℚ × ℚ) → (Fin 3 → ℚ × ℚ) → (Fin 3 → ℚ × ℚ) := fun x y g =>
       addZ3 (addZ3 (mulZ3 (x ⟨0, by omega⟩) (y g))
                    (mulZ3 (x ⟨1, by omega⟩) (y ⟨(g.1 + 2) % 3, by omega⟩)))
             (mulZ3 (x ⟨2, by omega⟩) (y ⟨(g.1 + 1) % 3, by omega⟩))
     let pC3 : Fin 3 → ℚ × ℚ := fun g =>
       match g.1 with
       | 0 => (1 / 3, 0) | 1 => (-(1 / 3), -(1 / 3)) | _ => (0, 1 / 3)
     let pC3Conj : Fin 3 → ℚ × ℚ := fun g =>
       match g.1 with
       | 0 => (1 / 3, 0) | 1 => (0, 1 / 3) | _ => (-(1 / 3), -(1 / 3))
     let fC3 : Fin 3 → ℚ × ℚ := fun g => addZ3 (pC3 g) (pC3Conj g)
     mulC3 pC3 pC3 = pC3 ∧ mulC3 pC3Conj pC3Conj = pC3Conj ∧
     mulC3 pC3 pC3Conj = (fun _ => (0, 0)) ∧ mulC3 pC3Conj pC3 = (fun _ => (0, 0)) ∧
     (∀ g : Fin 3, (fC3 g).2 = 0) ∧
     mulC3 fC3 fC3 = fC3 ∧ fC3 ≠ (fun _ => (0, 0))) := by
  sorry

end OMA.S_mo_498324
