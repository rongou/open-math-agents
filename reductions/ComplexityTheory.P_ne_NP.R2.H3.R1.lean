import OMAReductions.R_ComplexityTheory_P_ne_NP_R2

-- Credit: @NotoriousPyro

/-!
Fix an explicit evaluator for the existential language in the streaming lower bound.
A gate description is two fixed-width binary pointers and means NAND. Wires start
with false, true, and the address bits. Each gate adds one wire, and the last wire
is returned. Out-of-range pointers read false. An incomplete gate block gives false.
The polynomial-time evaluation problem and the uniform streaming lower bound for
this single concrete encoding are independent proof obligations.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1

open ComplexityTheory

/-- Compile the bit-list NAND evaluator in the pinned polynomial-time model. -/
def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  IsPolyTime eval

/-- A lower bound for the short-code language of this particular evaluator. -/
def H2 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  ¬ (∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  intro time lower
  exact ⟨_, time, lower⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1
