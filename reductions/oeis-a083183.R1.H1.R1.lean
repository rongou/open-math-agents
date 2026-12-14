import OMAReductions.R_oeis_a083183_R1
import Mathlib

/-! A modular sieve for the two-digit blocks in @julianibarz's A083183 reduction.
There is a candidate avoiding 7, 11 and 13 in every group of eight completions.
Among these candidates it remains to improve the least prime factor whenever
the current candidate is composite. A maximum over the finite set gives a prime. -/

namespace OMA.R_oeis_a083183_R1_H1_R1

/-- Three innermost blocks suffice to pass the sieve for every fixed outer word. -/
def H1 : Prop := ∀ (frontBits : List Bool) (d c : ℕ), ∃ w : List Bool, w.length = 3 ∧
    let half := d :: (frontBits ++ w).flatMap (fun b => if b then [2,3] else [3,2])
    (Nat.ofDigits 10 (half ++ [c] ++ half.reverse)).Coprime 1001

/-- A composite candidate surviving the sieve can be replaced, at the same length,
by another survivor with a strictly larger least prime factor. -/
def H2 : Prop := ∀ m d c : ℕ,
    (d = 3 ∧ (c = 3 ∨ c = 5 ∨ c = 7) ∨ d = 7 ∧ c = 3) →
    (10*m+2*d+c).Prime → 41 < 10*m+2*d+c →
    let value := fun (w : List Bool) =>
      let h := d :: w.flatMap (fun b => if b then [2,3] else [3,2])
      Nat.ofDigits 10 (h ++ [c] ++ h.reverse)
    ∀ w : List Bool, w.length = m → (value w).Coprime 1001 → ¬ (value w).Prime →
      ∃ z : List Bool, z.length = m ∧ (value z).Coprime 1001 ∧
        (value w).minFac < (value z).minFac

theorem main : H1 → H2 → OMA.R_oeis_a083183_R1.H1 := by
  intro seed improve m d c hd hp hl
  classical
  let value := fun (w : List Bool) =>
    let h := d :: w.flatMap (fun b => if b then [2,3] else [3,2])
    Nat.ofDigits 10 (h ++ [c] ++ h.reverse)
  have hm : 3 ≤ m := by
    rcases hd with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  let s : Set (List Bool) := {w | w.length = m ∧ (value w).Coprime 1001}
  have finite : s.Finite := by
    refine (Set.finite_range (List.ofFn : (Fin m → Bool) → List Bool)).subset ?_
    intro w hw
    obtain ⟨len, _⟩ := hw
    subst m
    exact ⟨w.get, by simp⟩
  obtain ⟨v, hv, good⟩ := seed (List.replicate (m-3) false) d c
  have nonempty : s.Nonempty := by
    refine ⟨List.replicate (m-3) false ++ v, ?_, good⟩
    simp only [List.length_append, List.length_replicate, hv]
    omega
  obtain ⟨w, hw, maximal⟩ := Set.exists_max_image s (fun z => (value z).minFac) finite nonempty
  refine ⟨w, hw.1, ?_⟩
  change (value w).Prime
  by_contra h
  obtain ⟨z, hz, rough, larger⟩ := improve m d c hd hp hl w hw.1 hw.2 h
  exact (maximal z ⟨hz, rough⟩).not_gt larger

end OMA.R_oeis_a083183_R1_H1_R1
