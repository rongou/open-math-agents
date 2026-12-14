import Mathlib
/-! # s-arc transitivity and the Moore bound
https://mathoverflow.net/questions/213032

We test the proposed necessary local conditions even in the case of equality in the Moore bound. Finite vertex sets are labelled by `Fin m`.
-/
namespace OMA.S_mo_213032
/-- Reachable in at most the specified number of edges. -/
def near {m} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] : ℕ → Fin m → Fin m → Bool
  | 0, x, y => decide (x = y)
  | k+1, x, y => near G k x y || (List.finRange m).any (fun z => decide (G.Adj x z) && near G k z y)

def ball {m} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (k : ℕ) (x : Fin m) : Finset (Fin m) := Finset.univ.filter (fun y => near G k x y = true)

def arc {V : Type} (G : SimpleGraph V) {n : ℕ} (a : Fin (n+1) → V) : Prop :=
  (∀ i : Fin n, G.Adj (a i.castSucc) (a i.succ)) ∧
  ∀ i j : Fin (n+1), i.val + 2 = j.val → a i ≠ a j

theorem main : ∀ (m d n : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
  (∀ x, (Finset.univ.filter (G.Adj x)).card = d) →
  (∀ x y, near G (n+1) x y = true) → (∃ x y, near G n x y = false) →
  m = 1 + d * ∑ i ∈ Finset.range (n+1), (d-1)^i →
  ∀ x, let B := ball G n x; let H := G.induce (B : Set (Fin m));
    (∀ y, Nonempty (H ≃g G.induce (ball G n y : Set (Fin m)))) ∧
    m ≤ 2 * B.card ∧
    ∀ a b : Fin (n+1) → (B : Set (Fin m)), (a 0).val = x → (b 0).val = x →
      arc H a → arc H b → ∃ e : H ≃g H, ∀ i, e (a i) = b i := by sorry
end OMA.S_mo_213032
