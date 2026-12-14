import OMAStatements.S_mo_160400
open Finset

open OMA.S_mo_160400

private def m0 (z : Sym2 (Fin 5)) : ℕ :=
  if z = s(0, 1) then 1 else if z = s(0, 2) ∨ z = s(0, 3) then 2 else if z = s(0, 4) then 3 else 0

theorem OMA.solution : type_of% @OMA.S_mo_160400.main := by
  classical
  intro h
  obtain ⟨N, H, C, φ, hC, -, hmap, hsum⟩ :=
    h 5 m0 3 (by decide) (by decide) ⟨s(0, 4), by decide⟩ ⟨s(0, 1), by decide⟩
  let E := H.edgeSet.toFinset
  let cnt (c : Fin C) (f : Sym2 (Fin N)) (v : ℕ) :=
    ((univ.filter (m0 · = v)).filter (Sym2.map (φ c) · = f)).card
  have hsp (c : Fin C) (f : Sym2 (Fin N)) :
      ∑ e ∈ univ.filter (Sym2.map (φ c) · = f), m0 e = cnt c f 1 + 2 * cnt c f 2 + 3 * cnt c f 3 := by
    have hp : ∀ e : Sym2 (Fin 5), m0 e = (if m0 e = 1 then 1 else 0) + 2 * (if m0 e = 2 then 1 else 0) + 3 * (if m0 e = 3 then 1 else 0) := by decide
    simp only [sum_congr rfl fun e _ => hp e, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, cnt, filter_comm]
  have hf (c : Fin C) (v : ℕ) (hv : v ≠ 0) : ∑ f ∈ E, cnt c f v = (univ.filter (m0 · = v)).card :=
    (card_eq_sum_card_fiberwise fun e he => by simpa [E] using hmap c e (by rw [mem_filter.1 he |>.2]; exact hv)).symm
  have hle : ∑ f ∈ E, ∑ c, cnt c f 2 ≤ ∑ f ∈ E, ∑ c, cnt c f 1 := sum_le_sum fun f hf => by
    have := hsum f (by simpa [E] using hf)
    simp only [hsp, sum_add_distrib, ← mul_sum] at this; omega
  rw [sum_comm, sum_comm (s := E)] at hle
  simp only [hf _ 2 (by decide), hf _ 1 (by decide), show (univ.filter (m0 · = 2)).card = 2 by decide,
    show (univ.filter (m0 · = 1)).card = 1 by decide, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

