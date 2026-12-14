import FormalConjectures.Paper.ClaudesCycles
import Mathlib

/-! Encode vertices as three-bit integers and a cycle by the outgoing
coordinate at each vertex. The twelve tables making an eight-step orbit
cannot be chosen three at a time without sharing an arc. The enumeration
approach follows the existing project proof and @TheWaler's PR #224. -/

namespace OMA.CubeArc
open ClaudesCycles

private def vertex (x : Fin 8) (b : Fin 3) : ZMod 2 := (x.val / 2 ^ b.val : ℕ)

private def step (x : Fin 8) (b : Fin 3) : Fin 8 := Fin.ofNat 8 (x.val ^^^ 2 ^ b.val)

private theorem step_vertex : ∀ x b, vertex (step x b) = bumpAt b (vertex x) := by decide

private theorem vertex_injective : Function.Injective vertex := by
  intro x y
  exact (by decide : ∀ x y, vertex x = vertex y → x = y) x y

private def tables : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange 3).flatMap fun b => (tables n).map (Fin.cons b)

private theorem mem_tables (t : Fin n → Fin 3) : t ∈ tables n := by
  induction n with
  | zero => simp [tables, Subsingleton.elim t Fin.elim0]
  | succ n ih =>
    simp [tables]
    exact ⟨t 0, Fin.tail t, ih _, Fin.cons_self_tail t⟩

private def cycles := (tables 8).filter fun t =>
  let move := fun x => step x (t x)
  decide ((move^[8]) 0 = 0 ∧ (move^[4]) 0 ≠ 0)

private def listed : List (Fin 8 → Fin 3) :=
  [3792, 2370, 4470, 5532, 1270, 5392, 1168, 4588, 1730, 4268, 2768, 2012].map
    fun code x => Fin.ofNat 3 (code / 3 ^ x.val)

set_option maxRecDepth 4096 in
private theorem cycles_eq : cycles = listed := by decide +kernel

private theorem overlap {a b c : Fin 8 → Fin 3} (ha : a ∈ cycles) (hb : b ∈ cycles)
    (hc : c ∈ cycles) : ∃ x, a x = b x ∨ a x = c x ∨ b x = c x := by
  rw [cycles_eq] at ha hb hc
  have check : listed.all (fun a => listed.all fun b => listed.all fun c =>
      decide (∃ x, a x = b x ∨ a x = c x ∨ b x = c x)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check a ha) b hb) c hc)

private theorem mem_cycles {σ : Equiv.Perm (Vertex 2)} (t : Fin 8 → Fin 3)
    (h : ∀ x, σ (vertex x) = bumpAt (t x) (vertex x))
    (hσ : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) : t ∈ cycles := by
  let move := fun x => step x (t x)
  have commute : Function.Semiconj vertex move σ := fun x => (step_vertex x _).trans (h x).symm
  have order : orderOf σ = 8 := by
    rw [hσ.2.1.orderOf, hσ.2.2, Finset.card_univ]
    decide
  have h4 : vertex 0 ∈ (σ ^ 4).support := by
    rw [hσ.2.1.support_pow_of_pos_of_lt_orderOf (by decide) (by omega), hσ.2.2]
    exact Finset.mem_univ _
  refine List.mem_filter.mpr ⟨mem_tables t, decide_eq_true ⟨vertex_injective ?_, ?_⟩⟩
  · have h8 : σ ^ 8 = 1 := order ▸ pow_orderOf_eq_one σ
    rw [commute.iterate_right 8 0, ← Equiv.Perm.coe_pow, h8]
    rfl
  · intro ret
    change (move^[4]) 0 = 0 at ret
    exact Equiv.Perm.mem_support.mp h4 (by
      rw [Equiv.Perm.coe_pow, ← commute.iterate_right 4 0, ret])

end OMA.CubeArc

open ClaudesCycles OMA.CubeArc in
theorem OMA.solution : type_of% @ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2 := by
  rintro ⟨σ, hσ, cover⟩
  let t (i : Fin 3) (x : Fin 8) := ((hσ i).1 (vertex x)).choose
  have step_eq i x : σ i (vertex x) = bumpAt (t i x) (vertex x) :=
    ((hσ i).1 (vertex x)).choose_spec.symm
  have mem i := mem_cycles (t i) (step_eq i) (hσ i)
  have distinct {i j} (x) (e : t i x = t j x) : i = j :=
    (cover (vertex x) (t i x)).unique (step_eq i x) (e ▸ step_eq j x)
  obtain ⟨x, h | h | h⟩ := overlap (mem 0) (mem 1) (mem 2) <;>
    have := distinct x h <;> omega
