import OMAStatements.S_oeis_a389638
import Mathlib

open OMA.S_oeis_a389638
private theorem pair_mem (n x : ℕ) : x ∈ pairs n ↔ ∃ a b : ℕ, (a ≤ n.sqrt ∧ a.Prime) ∧ (b ≤ n.sqrt ∧ b.Prime) ∧ a^2 + b^2 = x := by
  simp [pairs, Finset.mem_image, Prod.exists, Nat.lt_succ_iff, and_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k
  simp only [member, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hle, hy⟩
    obtain ⟨a,b,ha,hb,hab⟩ := (pair_mem _ _).mp hx
    obtain ⟨c,d,hc,hd,hcd⟩ := (pair_mem _ _).mp hy
    exact ⟨a,b,c,d,ha.2,hb.2,hc.2,hd.2,by omega⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
    have bound (z : ℕ) (hz : z^2 ≤ 2*k) : z ≤ (2*k).sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hz)
    refine ⟨a^2+b^2, (pair_mem _ _).mpr ⟨a,b,⟨bound a (by omega),ha⟩,⟨bound b (by omega),hb⟩,rfl⟩, by omega, ?_⟩
    exact (pair_mem _ _).mpr ⟨c,d,⟨bound c (by omega),hc⟩,⟨bound d (by omega),hd⟩,by omega⟩
