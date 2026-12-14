import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1

/-! A two-colouring criterion for the triple Ramsey tower lower bound. -/
-- Source: reductions/Erdos562.erdos_562.R1.H2.R1.lean

namespace OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1

open Combinatorics Filter Real

/-- Open construction: colour triples while bounding every monochromatic clique. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ m : ℕ in atTop,
    ∃ c : Finset (Fin ⌈2 * exp (exp m)⌉₊) → Bool,
      ∀ S b, (∀ e ⊆ S, e.card = 3 → c e = b) → S.card < A * m

/-- Finite Ramsey existence, needed to use the infimum's defining property. -/
def H2 : Prop :=
  ∀ n : ℕ, { k : ℕ | ∀ c : Finset (Fin k) → Bool,
    ∃ S : Finset (Fin k), S.card = n ∧
      ∃ b : Bool, ∀ e ⊆ S, e.card = 3 → c e = b }.Nonempty

theorem main : H1 → H2 → OMA.R_Erdos562_erdos_562_R1_H2_R1.H1 := by
  intro h hu
  obtain ⟨A, hA, hm⟩ := h
  refine ⟨A, hA, ?_⟩
  filter_upwards [hm] with m hcolor
  intro n hn
  obtain ⟨c, hc⟩ := hcolor
  let k := ⌈2 * exp (exp m)⌉₊
  have hk : k < hypergraphRamsey 3 n := by
    by_contra! hle
    let i := Fin.castLEEmb hle
    obtain ⟨S, hS, b, hb⟩ :=
      Nat.sInf_mem (hu n) (fun e => c (e.map i))
    have hlt := hc (S.map i) b (by
      intro e he he3
      let T := S.filter (fun x => i x ∈ e)
      have hmap : T.map i = e := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp hy).2
        · intro hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (he hx)
          exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩
      have hT : T.card = 3 := by
        have h := Finset.card_map i (s := T)
        rw [hmap, he3] at h
        exact h.symm
      simpa only [hmap] using hb T (Finset.filter_subset _ _) hT)
    have size : (S.map i).card = n := (Finset.card_map i (s := S)).trans hS
    exact (not_lt_of_ge hn) (lt_of_eq_of_lt size.symm hlt)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hk.le)

end OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1
