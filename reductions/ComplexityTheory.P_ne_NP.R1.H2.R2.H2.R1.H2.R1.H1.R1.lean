import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1

-- Credit: @NotoriousPyro

/- Separate the edge parser and emitter from the positive vertex clauses.
The interface passes a unary vertex count so the expansion stays polynomial. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
  let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
  ∀ vertex : List Bool → List Bool, IsPolyTime vertex →
  let col3ToNae : List Bool → List Bool := fun x =>
    match edges x.length x with
    | none => [false]
    | some es =>
      let V := es.foldl (fun m e => max m (max e.1 e.2 + 1)) 0
      let eClauses : List Clause := es.flatMap fun e =>
        [ ((false, 1 + 3 * e.1), (false, 1 + 3 * e.2), (true, 0)),
          ((false, 2 + 3 * e.1), (false, 2 + 3 * e.2), (true, 0)),
          ((false, 3 + 3 * e.1), (false, 3 + 3 * e.2), (true, 0)) ]
      vertex (List.replicate V true) ++ encF eClauses
  IsPolyTime col3ToNae

def H2 : Prop :=
  IsPolyTime (fun word : List Bool =>
    let encL := fun (l : Bool × ℕ) => l.1 :: List.replicate l.2 true ++ [false]
    let cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
      (List.range word.length).map fun u =>
        ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u))
    cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro parse vertices
  let vertex := fun word : List Bool =>
    let encL := fun (l : Bool × ℕ) => l.1 :: List.replicate l.2 true ++ [false]
    let cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
      (List.range word.length).map fun u =>
        ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u))
    cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
  have timed := parse vertex vertices
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1.H1
  dsimp only
  convert timed using 1
  funext x
  simp only [vertex, List.length_replicate, List.flatMap_append]
  <;> rfl

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1


