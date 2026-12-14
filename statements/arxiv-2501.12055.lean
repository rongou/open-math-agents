import Mathlib

namespace OMA.S_arxiv_2501_12055

open Polynomial

noncomputable def advance (k order : ℕ) (f : ℤ[X]) : ℤ[X] :=
  (1 + (k : ℤ[X]) * (order : ℤ[X]) * X) * f + (k : ℤ[X]) * X * (1 - X) * derivative f

noncomputable def eulerian (k : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => advance k n (eulerian k n)

structure Vertex where
  second : Bool
  pairs : ℕ
  singles : ℕ
deriving DecidableEq

def Vertex.degree (v : Vertex) : ℕ :=
  2 * v.pairs + v.singles + (if v.second then 1 else 0)

noncomputable def Vertex.weight (v : Vertex) : ℤ[X] :=
  (if v.second then X else 1) * X ^ v.pairs * (1 + X) ^ v.singles

structure Walk where
  endpoint : Vertex
  edges : List (Fin 3 × ℕ)
deriving DecidableEq

def choices (p : Walk) (kind : Fin 3) (count : ℕ) (v : Vertex) : List Walk :=
  (List.range count).map fun c => ⟨v, (kind, c) :: p.edges⟩

def extensions (k : ℕ) (p : Walk) : List Walk :=
  let v := p.endpoint
  choices p 0 (if v.second then k * (v.pairs + 1) else k * v.pairs + 1)
      ⟨v.second, v.pairs, v.singles + 1⟩ ++
  choices p 1 (2 * k * v.singles)
      ⟨v.second, v.pairs + 1, v.singles - 1⟩ ++
  choices p 2 (if v.second then 1 else k - 1)
      ⟨!v.second, if v.second then v.pairs + 1 else v.pairs, v.singles⟩

def walks (k : ℕ) : ℕ → List Walk
  | 0 => [⟨⟨false, 0, 0⟩, []⟩]
  | n + 1 => (walks k n).flatMap (extensions k)

theorem main : ∀ k : ℕ, 0 < k → ∀ n : ℕ,
    (∀ p ∈ walks k n, p.endpoint.degree = n) ∧
    eulerian k (n + 1) = ((walks k n).map fun p => p.endpoint.weight).sum := by sorry

end OMA.S_arxiv_2501_12055
