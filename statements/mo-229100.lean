import Mathlib.Algebra.Ring.Defs

/-!
# Koszul Dual of a Rational Normal Curve and Its Center (MO 229100)

Source: https://mathoverflow.net/questions/229100
Title: What is Koszul dual of a curve?

Let X ⊂ ℙ^d be a curve cut out by quadrics (in particular, the rational normal curve C_d ⊂ ℙ^d
of degree d ≥ 2). Its homogeneous coordinate ring A = T(V)/(R_A) is a quadratic algebra on
V = span(x_0, ..., x_d) whose quadratic relation space R_A ⊂ V ⊗ V is the kernel of the Hankel
sum map μ(x_i ⊗ x_j) = e_{i+j} (spanned by all x_i ⊗ x_j - x_k ⊗ x_l with i + j = k + l).

We compute and formalize the Koszul dual A^! = T(V^*)/(R_A^⊥) and its center:
  (1) General rational normal curve C_d ⊂ ℙ^d (arbitrary d ≥ 1, any CommRing K):
      Under the canonical pairing ⟨b, a⟩ = ∑_{i, j} b_{ij} a_{ij} between V^* ⊗ V^* and V ⊗ V,
      a quadratic tensor b ∈ V^* ⊗ V^* lies in the Koszul dual relation space R_A^⊥ if and only
      if b is Hankel (b_{ij} = b_{kl} whenever i + j = k + l), i.e., b lies in the K-span of
      the 2d + 1 Hankel-sum relations r_s = ∑_{i + j = s} y_i ⊗ y_j (0 ≤ s ≤ 2d).
  (2) Concrete graded matrix realization and exact center of A^! for the conic C_2 ⊂ ℙ^2
      (x_0 x_2 = x_1^2):
      Consider the graded subalgebra B = ⊕_{n ≥ 0} B_n of M_2(K)[u] with
          B_0 = K · I_2,   B_1 = sl_2(K) · u,   B_n = M_2(K) · u^n  (n ≥ 2),
      and the three degree-1 generators
          Y_0 = u · E_{21},   Y_1 = u · (E_{11} - E_{22}),   Y_2 = u · (-E_{12}).
      (2a) Y_0, Y_1, Y_2 satisfy all five Koszul dual relations of C_2:
           Y_0^2 = 0, Y_0 Y_1 + Y_1 Y_0 = 0, Y_0 Y_2 + Y_1^2 + Y_2 Y_0 = 0,
           Y_1 Y_2 + Y_2 Y_1 = 0, Y_2^2 = 0.
      (2b) Y_0, Y_1, Y_2 generate every homogeneous component B_n (n ≥ 0) as a K-algebra
           (in particular dim B_0 = 1, dim B_1 = 3, dim B_n = 4 for n ≥ 2, matching the
           Koszul dual Hilbert series (1 + t)^2 / (1 - t)).
      (2c) Exact center Z(B): whenever K has no 2-torsion (∀ a : K, a + a = 0 → a = 0),
           a homogeneous element M ∈ B_n commutes with Y_0, Y_1, Y_2 if and only if
           M ∈ K · I_2 (n = 0), M = 0 (n = 1), or M ∈ K · u^n I_2 (n ≥ 2).
           In particular, z = Y_1^2 ∈ Z(B)_2 and w = Y_2 Y_1 Y_0 - Y_0 Y_1 Y_2 ∈ Z(B)_3 are
           central generators satisfying w^2 = z^3 (so Z(B) ≅ K[u^2, u^3] ≅ K[z, w]/(w^2 - z^3)).
-/

namespace OMA.S_mo_229100

theorem main :
    -- (1) Exact Koszul dual relations R_A^⊥ for every rational normal curve C_d ⊂ ℙ^d
    (∀ (K : Type) [CommRing K] (d : Nat) (b : Fin (d + 1) → Fin (d + 1) → K),
      let sumPairs : (Fin (d + 1) → Fin (d + 1) → K) → K := fun M =>
        (List.finRange (d + 1)).foldl
          (fun acc i => acc + (List.finRange (d + 1)).foldl (fun acc' j => acc' + M i j) 0) 0
      let sumDiag : (Fin (d + 1) → Fin (d + 1) → K) → Nat → K := fun M s =>
        (List.finRange (d + 1)).foldl
          (fun acc i => acc + (List.finRange (d + 1)).foldl
            (fun acc' j => acc' + if i.1 + j.1 = s then M i j else 0) 0) 0
      -- R_A = ker(μ : V ⊗ V → K^{2d+1})
      let InRA : (Fin (d + 1) → Fin (d + 1) → K) → Prop := fun a =>
        ∀ s : Nat, sumDiag a s = 0
      -- Canonical pairing ⟨b, a⟩ = ∑_{i, j} b_{ij} a_{ij}
      let InRAperp : Prop := ∀ a, InRA a → sumPairs (fun i j => b i j * a i j) = 0
      -- Hankel-sum basis r_s = ∑_{i + j = s} y_i ⊗ y_j (0 ≤ s ≤ 2d)
      let IsHankelSpan : Prop := ∃ c : Nat → K, ∀ i j : Fin (d + 1), b i j = c (i.1 + j.1)
      InRAperp ↔ IsHankelSpan) ∧
    -- (2) Concrete graded matrix realization and exact center of A^! for the conic C_2 ⊂ ℙ^2
    (∀ (K : Type) [CommRing K],
      let Mat2 := (K × K) × (K × K)
      let zeroM : Mat2 := ((0, 0), (0, 0))
      let idM : Mat2 := ((1, 0), (0, 1))
      let addM : Mat2 → Mat2 → Mat2 := fun A B =>
        ((A.1.1 + B.1.1, A.1.2 + B.1.2), (A.2.1 + B.2.1, A.2.2 + B.2.2))
      let negM : Mat2 → Mat2 := fun A =>
        ((-A.1.1, -A.1.2), (-A.2.1, -A.2.2))
      let smulM : K → Mat2 → Mat2 := fun c A =>
        ((c * A.1.1, c * A.1.2), (c * A.2.1, c * A.2.2))
      let mulM : Mat2 → Mat2 → Mat2 := fun A B =>
        ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
         (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))
      let powM : Mat2 → Nat → Mat2 := fun A n =>
        Nat.rec idM (fun _ acc => mulM acc A) n
      -- Degree-1 generators Y_0 = E_{21}, Y_1 = E_{11} - E_{22}, Y_2 = -E_{12}
      let Y0 : Mat2 := ((0, 0), (1, 0))
      let Y1 : Mat2 := ((1, 0), (0, -1))
      let Y2 : Mat2 := ((0, -1), (0, 0))
      -- Homogeneous components B_n ⊆ M_2(K) (coefficient of u^n):
      -- B_0 = K · I_2, B_1 = sl_2(K), B_n = M_2(K) for n ≥ 2
      let InB : Nat → Mat2 → Prop := fun n M =>
        match n with
        | 0 => ∃ c : K, M = smulM c idM
        | 1 => M.1.1 + M.2.2 = 0
        | _ + 2 => True
      -- (2a) All five Koszul dual relations of the conic C_2 hold
      (mulM Y0 Y0 = zeroM ∧
       addM (mulM Y0 Y1) (mulM Y1 Y0) = zeroM ∧
       addM (addM (mulM Y0 Y2) (mulM Y1 Y1)) (mulM Y2 Y0) = zeroM ∧
       addM (mulM Y1 Y2) (mulM Y2 Y1) = zeroM ∧
       mulM Y2 Y2 = zeroM) ∧
      -- (2b) Y_0, Y_1, Y_2 generate every homogeneous component B_n (n ≥ 0)
      ((∀ M, InB 1 M → ∃ a b c : K, M = addM (addM (smulM c Y0) (smulM a Y1)) (smulM b Y2)) ∧
       (∀ m : Nat, ∀ M : Mat2,
         ∃ c11 c12 c21 c22 : K,
           M = addM (addM (smulM c11 (mulM (mulM Y2 Y0) (powM Y1 m)))
                          (smulM c12 (mulM (mulM Y1 Y2) (powM Y1 m))))
                    (addM (smulM c21 (mulM (mulM Y0 Y1) (powM Y1 m)))
                          (smulM c22 (mulM (mulM Y0 Y2) (powM Y1 m)))))) ∧
      -- (2c) Exact center Z(B) ≅ K[u^2, u^3] when K has no 2-torsion
      (let z : Mat2 := mulM Y1 Y1
       let w : Mat2 := addM (mulM (mulM Y2 Y1) Y0) (negM (mulM (mulM Y0 Y1) Y2))
       (z = idM ∧ w = idM ∧ mulM w w = mulM (mulM z z) z) ∧
       ((∀ a : K, a + a = 0 → a = 0) →
        ∀ n : Nat, ∀ M : Mat2, InB n M →
          ((mulM M Y0 = mulM Y0 M ∧ mulM M Y1 = mulM Y1 M ∧ mulM M Y2 = mulM Y2 M) ↔
           match n with
           | 0 => ∃ c : K, M = smulM c idM
           | 1 => M = zeroM
           | _ + 2 => ∃ c : K, M = smulM c idM)))) := by
  sorry

end OMA.S_mo_229100
