import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1

-- Credit: @NotoriousPyro

/-!
An update circuit has one input per padded state bit and one for the next table
bit. Its output is the next padded state. At each arity the same update block
is used at every position. H1 asks for the compiler for any bounded update and
readout. H2 asks for a lower bound against the resulting layered circuits.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1

open ComplexityTheory

def H1 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let valid := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ output ∈ c.2, output < n+c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let budget := fun (n k : ℕ) => (n+1)^k+k
  ∀ (initial : List Bool → List Bool) (step : List Bool × Bool → List Bool)
    (out : List Bool → Bool) (k : ℕ),
    IsPolyTime step → IsPolyTime out →
    (∀ (n : ℕ) (input : List Bool), input.length ≤ 2^n →
      (input.foldl (fun s b => step (s,b)) (initial (List.replicate n false))).length ≤ budget n k) →
    ∃ d : ℕ, ∀ n : ℕ, ∃ start : List Bool, ∃ upd read : MultiCircuit,
      let m := 2*budget n k+1
      start.length = m ∧ valid (m+1) upd ∧ upd.2.length = m ∧ upd.1.length ≤ budget n d ∧
      valid m read ∧ read.2.length = 1 ∧ read.1.length ≤ budget n d ∧
      ∀ table : List Bool, table.length = 2^n →
        run read (table.foldl (fun s b => run upd (s ++ [b])) start) =
          [out (table.foldl (fun s b => step (s,b)) (initial (List.replicate n false)))]

def H2 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let valid := fun (n : ℕ) (c : MultiCircuit) =>
    (∀ output ∈ c.2, output < n+c.1.length) ∧
    ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let budget := fun (n k : ℕ) => (n+1)^k+k
  let eval := fun (input : List Bool × List Bool) =>
    let bits := input.1
    let addr := input.2
    let w := 4*(addr.length+1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j+cond b 1 0) 0
    let wires := (List.range (bits.length/(2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  ¬ (∃ k d : ℕ, ∀ n : ℕ, ∃ start : List Bool, ∃ upd read : MultiCircuit,
    let m := 2*budget n k+1
    start.length = m ∧ valid (m+1) upd ∧ upd.2.length = m ∧ upd.1.length ≤ budget n d ∧
    valid m read ∧ read.2.length = 1 ∧ read.1.length ≤ budget n d ∧
    ∀ table : List Bool, table.length = 2^n →
      (run read (table.foldl (fun s b => run upd (s ++ [b])) start) = [true] ↔
        ∃ code : List Bool, code.length ≤ (n+1)^4 ∧
          ∀ addr : List Bool, addr.length = n →
            eval (code,addr) = table[addr.foldl (fun j b => 2*j+cond b 1 0) 0]?.getD false))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1.H2 := by
  intro compile lower
  rintro ⟨init,step,out,k,_,ts,tout,space,correct⟩
  obtain ⟨d,family⟩ := compile init step out k ts tout space
  apply lower
  refine ⟨k,d,fun n => ?_⟩
  obtain ⟨start,upd,read,width,uv,uw,uc,rv,rw',rc,eval⟩ := family n
  refine ⟨start,upd,read,width,uv,uw,uc,rv,rw',rc,fun table len => ?_⟩
  rw [eval table len]
  simpa using correct n table len

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1
