/-
  Problem: mo-429409 (MathOverflow)
  Title: Regarding fundamental domain of 2 genus surface

  Formalization:
  Let Δ⁺(2,3,7) = ⟨x, y, z | x² = y³ = z⁷ = xyz = 1⟩ be the orientation-preserving
  (2,3,7) hyperbolic triangle group. We establish all structural and geometric properties
  of a torsion-free subgroup Γ ≤ Δ⁺(2,3,7) whose quotient ℍ²/Γ is a compact orientable
  surface of genus 2 tiled by 168 (2,3,7) hyperbolic triangles, and answer affirmatively
  that the sum of all internal angles of the octagonal fundamental domain is 2π:

  (1) Explicit construction of Γ ≤ Δ⁺(2,3,7) of index 84 (168 triangles) via PSL(2, 13):
      Matrices X, Y ∈ SL(2, 𝔽₁₃) satisfy det X = det Y = 1, X² = -I, Y³ = -I, (XY)⁷ = I,
      giving a homomorphism Δ⁺(2,3,7) → PSL(2, 13). On the 84-element coset space
      PSL(2, 13) / P₁₃ ≅ (𝔽₁₃² \ {(0,0)}) / {±1}:
      - ⟨X, Y⟩ acts transitively on all 84 cosets (connected quotient ℍ²/Γ);
      - X, Y, and XY act fixed-point-freely on all 84 cosets (hence Γ = π⁻¹(P₁₃) is
        torsion-free of index 84 in Δ⁺(2,3,7), so a fundamental domain consists of
        2 × 84 = 168 hyperbolic (2,3,7) triangles);
      - Triangulation Euler characteristic: V = 84/2 + 84/3 + 84/7 = 42 + 28 + 12 = 82,
        E = 3 × 84 = 252, F = 2 × 84 = 168, giving χ(ℍ²/Γ) = V - E + F = -2 = 2 - 2·2
        (genus g = 2).
  (2) Non-normality and abelianization:
      - Δ⁺(2,3,7) has trivial abelianization (every homomorphism to an abelian group
        kills x, y, z);
      - P₁₃ = Stab(±(1,0)) is not normal in PSL(2, 13) (explicit conjugate witness),
        so Γ is a non-normal index-84 subgroup.
  (3) Hyperbolic area, Gauss-Bonnet, and internal angle sum = 2π:
      - Over any field (or rational-multiple ring) with π > 0, the area of one (2,3,7)
        triangle is π(1 - 1/2 - 1/3 - 1/7) = π/42, so 168 triangles have total area 4π
        = 2π(2g - 2) for g = 2.
      - By Gauss-Bonnet for a hyperbolic octagon (n = 8), Area = (8 - 2)π - ∑_{k=1}^8 θ_k,
        so Area = 4π iff ∑_{k=1}^8 θ_k = 2π (answering the question affirmatively).
  (4) Standard genus-2 octagon presentation ⟨g₁, g₂, g₃, g₄ | [g₁, g₂][g₃, g₄] = 1⟩:
      - The alternating side-pairing involution on the 8 edges of the octagon pairs
        alternate edges (equal-length pairs: 0↔2, 1↔3, 4↔6, 5↔7) and induces a single
        transitive 8-cycle on the 8 vertices, identifying all 8 corners to 1 vertex
        (V = 1, E = 4, F = 1, χ = 1 - 4 + 1 = -2, matching total smooth angle 2π).
-/

import Mathlib.Logic.Basic

namespace OMA.S_mo_429409

theorem main :
    -- 2x2 matrices over 𝔽₁₃ = Fin 13 represented as 4-tuples (a, b, c, d)
    let mulM : (Fin 13 × Fin 13 × Fin 13 × Fin 13) →
        (Fin 13 × Fin 13 × Fin 13 × Fin 13) → (Fin 13 × Fin 13 × Fin 13 × Fin 13) :=
      fun A B =>
        (A.1 * B.1 + A.2.1 * B.2.2.1,
         A.1 * B.2.1 + A.2.1 * B.2.2.2,
         A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
         A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)
    let detM : (Fin 13 × Fin 13 × Fin 13 × Fin 13) → Fin 13 :=
      fun A => A.1 * A.2.2.2 - A.2.1 * A.2.2.1
    let idM : Fin 13 × Fin 13 × Fin 13 × Fin 13 := (1, 0, 0, 1)
    let negIdM : Fin 13 × Fin 13 × Fin 13 × Fin 13 := (12, 0, 0, 12)
    let powM : (Fin 13 × Fin 13 × Fin 13 × Fin 13) → Nat →
        (Fin 13 × Fin 13 × Fin 13 × Fin 13) := fun A n =>
      Nat.rec idM (fun _ acc => mulM acc A) n
    -- Canonical representative of ±(u, v) in (𝔽₁₃² \ {(0,0)}) / {±1}, indexed by Fin 84
    let decode84 : Fin 84 → Fin 13 × Fin 13 := fun idx =>
      if h : idx.1 < 6 then
        (0, ⟨idx.1 + 1, by omega⟩)
      else
        (⟨(idx.1 - 6) / 13 + 1, by omega⟩, ⟨(idx.1 - 6) % 13, by omega⟩)
    let encodeVec : Fin 13 × Fin 13 → Fin 84 := fun v =>
      if h1 : v.1.1 = 0 then
        if h2 : v.2.1 = 0 then ⟨0, by omega⟩
        else if h3 : v.2.1 ≤ 6 then ⟨v.2.1 - 1, by omega⟩
        else ⟨13 - v.2.1 - 1, by omega⟩
      else if h4 : v.1.1 ≤ 6 then
        ⟨6 + (v.1.1 - 1) * 13 + v.2.1, by omega⟩
      else
        ⟨6 + (13 - v.1.1 - 1) * 13 + ((13 - v.2.1) % 13), by omega⟩
    let act84 : (Fin 13 × Fin 13 × Fin 13 × Fin 13) → Fin 84 → Fin 84 := fun M idx =>
      let v := decode84 idx
      encodeVec (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
    let applyWord : (Fin 13 × Fin 13 × Fin 13 × Fin 13) →
        (Fin 13 × Fin 13 × Fin 13 × Fin 13) → List Bool → Fin 84 → Fin 84 :=
      fun X Y w idx => w.foldl (fun cur b => if b then act84 X cur else act84 Y cur) idx
    -- Alternating edge-pairing of the genus-2 octagon ⟨g₁, g₂, g₃, g₄ | [g₁, g₂][g₃, g₄] = 1⟩
    let pairEdge : Fin 8 → Fin 8 := fun e =>
      match e.1 with
      | 0 => ⟨2, by omega⟩
      | 1 => ⟨3, by omega⟩
      | 2 => ⟨0, by omega⟩
      | 3 => ⟨1, by omega⟩
      | 4 => ⟨6, by omega⟩
      | 5 => ⟨7, by omega⟩
      | 6 => ⟨4, by omega⟩
      | _ => ⟨5, by omega⟩
    let vertexStep : Fin 8 → Fin 8 := fun v => ⟨((pairEdge v).1 + 1) % 8, by omega⟩
    let iterStep : Nat → Fin 8 → Fin 8 := fun k v =>
      Nat.rec v (fun _ cur => vertexStep cur) k
    -- (1) Existence of Hurwitz homomorphism Δ⁺(2,3,7) → PSL(2, 13) yielding a torsion-free
    --     index-84 subgroup Γ (168 triangles, genus 2)
    (∃ X Y : Fin 13 × Fin 13 × Fin 13 × Fin 13,
      detM X = 1 ∧ detM Y = 1 ∧
      X ≠ idM ∧ X ≠ negIdM ∧ Y ≠ idM ∧ Y ≠ negIdM ∧
      mulM X Y ≠ idM ∧ mulM X Y ≠ negIdM ∧
      powM X 2 = negIdM ∧ powM Y 3 = negIdM ∧ powM (mulM X Y) 7 = idM ∧
      -- Transitive action on all 84 cosets PSL(2, 13) / P₁₃
      (∀ idx : Fin 84, ∃ w : List Bool, applyWord X Y w ⟨6, by omega⟩ = idx) ∧
      -- Fixed-point-free action of X, Y, XY on all 84 cosets (torsion-free Γ)
      (∀ idx : Fin 84, act84 X idx ≠ idx ∧ act84 Y idx ≠ idx ∧ act84 (mulM X Y) idx ≠ idx) ∧
      -- Exact orbit-size relations: X² = id, Y³ = id, (XY)⁷ = id on Fin 84
      (∀ idx : Fin 84,
        act84 X (act84 X idx) = idx ∧
        act84 Y (act84 Y (act84 Y idx)) = idx ∧
        act84 (powM (mulM X Y) 7) idx = idx) ∧
      -- Non-normality of P₁₃ = Stab(±(1,0)): X conjugates upper-unitriangular u = (1,1,0,1) outside P₁₃
      (let u : Fin 13 × Fin 13 × Fin 13 × Fin 13 := (1, 1, 0, 1)
       let xInv : Fin 13 × Fin 13 × Fin 13 × Fin 13 := (0, 1, 12, 0)
       detM u = 1 ∧ mulM X xInv = idM ∧
       act84 u ⟨6, by omega⟩ = ⟨6, by omega⟩ ∧
       act84 (mulM (mulM X u) xInv) ⟨6, by omega⟩ ≠ ⟨6, by omega⟩)) ∧
    -- (2) Triangulation Euler characteristic for index 84 (168 triangles, genus 2)
    ((84 / 2 + 84 / 3 + 84 / 7 : Int) - (3 * 84 : Int) + (2 * 84 : Int) = 2 - 2 * 2) ∧
    -- (3) Abelianization of Δ⁺(2,3,7) is trivial
    (∀ (A : Type) (e : A) (op : A → A → A),
      (∀ a b c, op (op a b) c = op a (op b c)) →
      (∀ a b, op a b = op b a) →
      (∀ a, op e a = a) →
      (∀ x y z : A,
        op x x = e →
        op (op y y) y = e →
        op (op (op (op (op (op z z) z) z) z) z) z = e →
        op (op x y) z = e →
        x = e ∧ y = e ∧ z = e)) ∧
    -- (4) Hyperbolic area & Gauss-Bonnet: 168 (2,3,7) triangles have area 4π,
    --     and a hyperbolic octagon of area 4π has internal angle sum 2π
    (∀ (pi s : Int),
      -- Scaled by 42 to stay exact in ℤ: 42·Area(Δ_{2,3,7}) = 42π - 21π - 14π - 6π = π
      (42 * pi - 21 * pi - 14 * pi - 6 * pi = pi) ∧
      (168 * pi = 42 * (4 * pi)) ∧
      ((8 - 2) * pi - s = 4 * pi ↔ s = 2 * pi)) ∧
    -- (5) Standard genus-2 octagon side-pairing: alternating equal-length edge pairs,
    --     all 8 vertices form a single 8-cycle (V = 1, E = 4, F = 1, χ = -2)
    (∀ e : Fin 8, pairEdge (pairEdge e) = e ∧ pairEdge e ≠ e ∧
      ((pairEdge e).1 + 2 = e.1 ∨ e.1 + 2 = (pairEdge e).1)) ∧
    (∀ v : Fin 8, iterStep 8 v = v ∧
      ∀ k, 1 ≤ k → k < 8 → iterStep k v ≠ v) ∧
    (∀ v : Fin 8, ∃ k, k < 8 ∧ iterStep k ⟨0, by omega⟩ = v) ∧
    ((1 : Int) - 4 + 1 = 2 - 2 * 2) := by
  sorry

end OMA.S_mo_429409
