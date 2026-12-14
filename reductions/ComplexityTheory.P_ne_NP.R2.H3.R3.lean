import OMAReductions.R_ComplexityTheory_P_ne_NP_R2

/-! A uniform time lower bound for padded dense 3-SAT suffices for streaming
hardness. With t positive, the mask covers all ordered signed 3-clauses
on t^4 variables. The input supplies t in unary and an explicit pad of 2^(4*t^3+12) bits.
Its presence pays for writing and reading a complete truth table. -/

-- Credit: @davidNbreslauer
-- The streaming target is due to @NotoriousPyro. Gearashi PR 194520
-- introduced a related common-prefix reduction using unrestricted advice.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3

open ComplexityTheory

/-- No ordinary polynomial-time procedure decides dense 3-SAT on the specified
padded inputs. All other inputs are outside the promise. -/
def H1 : Prop :=
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
    ∀ t : Nat, 0<t → ∀ mask : List Bool, mask.length=(2*t^4)^3 →
      (test ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),mask)=true ↔ sat (t^4) mask)

/-- A fixed evaluator and a polynomial-time encoder of full tables on the
padded domain. The output pair contains a width word and the explicit table.
Only the length of the width word is used. -/
def H2 : Prop :=
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  ∃ (eval : (List Bool × List Bool) → Bool)
    (encode : ((List Bool × List Bool) × List Bool) → List Bool × List Bool),
    IsPolyTime eval ∧ IsPolyTime encode ∧
    ∀ t : Nat, 0<t → ∀ mask : List Bool, mask.length=(2*t^4)^3 →
      let z := encode ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),mask)
      let n := z.1.length
      z.2.length=2^n ∧ (sat (t^4) mask ↔
        ∃ code : List Bool, code.length≤(n+1)^4 ∧ ∀ addr : List Bool, addr.length=n →
          eval (code,addr)=(z.2[addr.foldl (fun j bit => 2*j+cond bit 1 0) 0]?).getD false)

/-- Simulate a bounded one-pass machine on a full table supplied by an
ordinary polynomial-time encoder. The returned procedure is total. Its
specified answers only require that the producer emitted a full table. -/
def H3 : Prop :=
  ∀ (encode : ((List Bool × List Bool) × List Bool) → List Bool × List Bool)
    (init : List Bool → List Bool) (step : List Bool × Bool → List Bool)
    (out : List Bool → Bool) (e : Nat),
    IsPolyTime encode → IsPolyTime init → IsPolyTime step → IsPolyTime out →
    (∀ (n : Nat) (pre : List Bool), pre.length≤2^n →
      (pre.foldl (fun s b => step (s,b)) (init (List.replicate n false))).length≤(n+1)^e+e) →
    ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ p : ((List Bool × List Bool) × List Bool), let z := encode p
        z.2.length=2^z.1.length → test p =
          out (z.2.foldl (fun s b => step (s,b)) (init (List.replicate z.1.length false)))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  intro hard reduction simulate
  obtain ⟨eval,encode,evalTime,encodeTime,embed⟩ := reduction
  refine ⟨eval,evalTime,?_⟩
  rintro ⟨init,step,out,e,initTime,stepTime,outTime,bounded,correct⟩
  obtain ⟨test,testTime,run⟩ :=
    simulate encode init step out e encodeTime initTime stepTime outTime bounded
  apply hard
  refine ⟨test,testTime,?_⟩
  intro t positive mask fits
  let p := ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),mask)
  obtain ⟨length,describes⟩ := embed t positive mask fits
  change test p=true ↔ _
  rw [run p length]
  exact (correct (encode p).1.length (encode p).2 length).trans describes.symm

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3
