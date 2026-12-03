import Mathlib

/-!
# Orientable genus of Johnson graphs

Source: https://mathoverflow.net/questions/106746
Credit: @evstki

The author asks about J(n,2) and general J(n,k) and explicitly welcomes bounds
in the comments. The bounds below apply uniformly in k. The lower bound comes
from triangular faces, and the upper bound joins complete graphs on the sets
with a common (t-1)-subset, with t the smaller of k and n-k. The k=2 instance
includes the first graph for which the triangular lower bound is not attained.
-/

namespace OMA.S_mo_106746

abbrev Vertex (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

def johnson (n k : ℕ) : SimpleGraph (Vertex n k) where
  Adj S T := S ≠ T ∧ (S.val ∩ T.val).card + 1 = k
  symm := ⟨by intro S T h; exact ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun S h ↦ h.1 rfl⟩

variable {V : Type*} (G : SimpleGraph V)

def reverseDart : Equiv.Perm G.Dart where
  toFun d := d.symm
  invFun d := d.symm
  left_inv d := d.symm_symm
  right_inv d := d.symm_symm

def isRotation (r : Equiv.Perm G.Dart) : Prop :=
  ∀ d e, r.SameCycle d e ↔ d.fst = e.fst

noncomputable def faces (r : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (r * reverseDart G)))

/-- For a connected graph with edges, orientable cellular embeddings are the
rotation systems. Their Euler characteristic determines the genus. -/
noncomputable def orientableGenus : ℕ :=
  if Nat.card G.Dart = 0 then 0 else
    sInf {g : ℕ | ∃ r : Equiv.Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r}

noncomputable def genus (n k : ℕ) := orientableGenus (johnson n k)

/-- The complete-graph orientable genus, including small complete graphs. -/
def completeGenus (s : ℕ) := ((s-3)*(s-4)+11)/12

theorem main :
    genus 5 2 = 2 ∧
    ∀ n k : ℕ, k ≤ n →
      let t := min k (n-k)
      let v := n.choose t
      let b := n.choose (t-1)
      (t = 0 → genus n k = 0) ∧
      (3 ≤ n → 0 < t → 12 + v*t*(n-t) ≤ 12*genus n k + 6*v) ∧
      (0 < t → genus n k + b ≤
        b * completeGenus (n-t+1) + (t-1)*v + 1) := by
  sorry

end OMA.S_mo_106746
