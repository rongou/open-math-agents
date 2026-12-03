import OMAStatements.S_oeis_a338124

/- The directions are represented on a circle of 12n angle units. A proper
intersection between two unbounded rays is determined by the signs of three
sines. For a triple, equilateral rotation symmetry gives the six-root relation.
The finite boundary correction at multiples of twelve includes the three
segments joining the origins. -/
namespace OMA.R_oeis_a338124_R1
open OMA.S_oeis_a338124

/- Graph subdivision in terms of the proper pair and triple crossings. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let P := Nat.card {ij : Fin n × Fin n // hit 0 ij.1.val 1 ij.2.val}
  let u := fun i : Fin n => turn i.val n ^ 2
  let T := Nat.card {ijk : Fin n × Fin n × Fin n //
    let (i,j,k) := ijk
    hit 0 i.val 1 j.val ∧ hit 0 i.val 2 k.val ∧ hit 1 j.val 2 k.val ∧
      u i+u j+u k=u i*u j+u j*u k+u k*u i}
  (edgeCount n : ℤ) = (if n%12=0 then 7*(n:ℤ)-15 else 6*(n:ℤ)) + 6*(P:ℤ)-3*(T:ℤ)

/- Pair crossings between the first two pencils of unbounded rays. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let P := Nat.card {ij : Fin n × Fin n // hit 0 ij.1.val 1 ij.2.val}
  12*(P:ℤ) = (let x : ℤ := n
   match n%12 with
   | 0 => 3*x^2-26*x+60
   | 1 | 11 => 3*x^2-3
   | 3 | 9 => 3*x^2-6*x+3
   | 5 | 7 => 3*x^2+9
   | 6 => 3*x^2-6*x
   | _ => 3*x^2)

/- Exact triple crossings from three ray pencils, with the unbounded directions selected. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let u := fun i : Fin n => turn i.val n ^ 2
  let T := Nat.card {ijk : Fin n × Fin n × Fin n //
    let (i,j,k) := ijk
    hit 0 i.val 1 j.val ∧ hit 0 i.val 2 k.val ∧ hit 1 j.val 2 k.val ∧
      u i+u j+u k=u i*u j+u j*u k+u k*u i}
  4*(T:ℤ) = (let x : ℤ := n
   match n%12 with
   | 1 => x-1
   | 2 | 10 => 6*x-8
   | 3 => x-3
   | 5 => x+7
   | 6 => 8*x-32
   | 7 => x-7
   | 9 => x-9
   | 11 => x+1
   | 4 | 8 => if n%24=4 ∨ n%24=20 then 12*x-32 else 12*x-56
   | _ => match n%120 with
      | 0 => 14*x+28
      | 12 | 36 | 84 | 108 => 14*x-140
      | 60 => 14*x+52
      | _ => 14*x-164)

section

set_option maxHeartbeats 5000000 in
private lemma counts_to_row (n : ℕ) (E P T : ℤ)
    (edges : E = (if n%12=0 then 7*(n:ℤ)-15 else 6*(n:ℤ)) + 6*(P:ℤ)-3*(T:ℤ))
    (pairs : 12*P = (let x : ℤ := n
   match n%12 with
   | 0 => 3*x^2-26*x+60
   | 1 | 11 => 3*x^2-3
   | 3 | 9 => 3*x^2-6*x+3
   | 5 | 7 => 3*x^2+9
   | 6 => 3*x^2-6*x
   | _ => 3*x^2))
    (triples : 4*T = (let x : ℤ := n
   match n%12 with
   | 1 => x-1
   | 2 | 10 => 6*x-8
   | 3 => x-3
   | 5 => x+7
   | 6 => 8*x-32
   | 7 => x-7
   | 9 => x-9
   | 11 => x+1
   | 4 | 8 => if n%24=4 ∨ n%24=20 then 12*x-32 else 12*x-56
   | _ => match n%120 with
      | 0 => 14*x+28
      | 12 | 36 | 84 | 108 => 14*x-140
      | 60 => 14*x+52
      | _ => 14*x-164)) :
    (quadraticRow n).2 * E = (quadraticRow n).1 := by
  have hz12 : n%12=(n%120)%12 := by omega
  have hz24 : n%24=(n%120)%24 := by omega
  unfold quadraticRow
  simp only [hz12,hz24] at edges pairs triples ⊢
  generalize hz : n%120=j at edges pairs triples ⊢
  have bounded : j < 120 := hz ▸ Nat.mod_lt n (by decide)
  interval_cases j <;> norm_num at edges pairs triples ⊢ <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
private lemma recurrence_of_rows (f : ℕ → ℕ)
    (data : ∀ n, 3 ≤ n → (quadraticRow n).2 * (f n : ℤ) = (quadraticRow n).1) (n : ℕ) (hn : 78 < n) :
    f n + f (n-4) + f (n-72) + f (n-76) =
    4320 + f (n-12) + f (n-16) + f (n-60) + f (n-64) := by
  let scaled := fun n : ℕ => (4 / (quadraticRow n).2) * (quadraticRow n).1
  have scale_iff (n v : ℕ) :
      (quadraticRow n).2 * (v : ℤ) = (quadraticRow n).1 ↔ 4*(v : ℤ) = scaled n := by
    unfold scaled quadraticRow
    repeat' first | split | (norm_num <;> omega)
  have third_difference (n : ℕ) :
      scaled (n+360) - 3*scaled (n+240) + 3*scaled (n+120) - scaled n = 0 := by
    unfold scaled quadraticRow
    simp only [show (n+120)%12=n%12 by omega,
      show (n+120)%24=n%24 by omega,
      show (n+120)%120=n%120 by omega,
      show (n+240)%12=n%12 by omega,
      show (n+240)%24=n%24 by omega,
      show (n+240)%120=n%120 by omega,
      show (n+360)%12=n%12 by omega,
      show (n+360)%24=n%24 by omega,
      show (n+360)%120=n%120 by omega, Nat.cast_add, Nat.cast_ofNat]
    repeat' first | split | (norm_num <;> ring)
  let defect := fun j : ℕ =>
    scaled (j+79) + scaled (j+75) + scaled (j+7) + scaled (j+3) -
        scaled (j+67) - scaled (j+63) - scaled (j+19) - scaled (j+15) - 17280
  have defect_difference (j : ℕ) :
      defect (j+360) - 3*defect (j+240) + 3*defect (j+120) - defect j = 0 := by
    have a := third_difference (j+79)
    have b := third_difference (j+75)
    have c := third_difference (j+7)
    have d := third_difference (j+3)
    have e := third_difference (j+67)
    have f := third_difference (j+63)
    have g := third_difference (j+19)
    have h := third_difference (j+15)
    unfold defect
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    linear_combination a + b + c + d - e - f - g - h
  have initial_defects: (List.range 360).all (fun j => decide (defect j = 0)) = true := by
    dsimp only [defect,scaled]
    decide +kernel
  have defect_zero (j : ℕ) : defect j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases small : j < 360
      · exact of_decide_eq_true (List.all_eq_true.mp initial_defects j (List.mem_range.mpr small))
      · have h := defect_difference (j-360)
        rw [show j-360+360=j by omega, ih (j-360+240) (by omega), ih (j-360+120) (by omega),
          ih (j-360) (by omega)] at h
        omega
  obtain ⟨j,rfl⟩ : ∃ j, n=j+79 := ⟨n-79, by omega⟩
  have zeros := defect_zero j
  unfold defect at zeros
  have s79 := (scale_iff (j+79) (f (j+79))).1 (data (j+79) (by omega))
  have s75 := (scale_iff (j+75) (f (j+75))).1 (data (j+75) (by omega))
  have s7 := (scale_iff (j+7) (f (j+7))).1 (data (j+7) (by omega))
  have s3 := (scale_iff (j+3) (f (j+3))).1 (data (j+3) (by omega))
  have s67 := (scale_iff (j+67) (f (j+67))).1 (data (j+67) (by omega))
  have s63 := (scale_iff (j+63) (f (j+63))).1 (data (j+63) (by omega))
  have s19 := (scale_iff (j+19) (f (j+19))).1 (data (j+19) (by omega))
  have s15 := (scale_iff (j+15) (f (j+15))).1 (data (j+15) (by omega))
  simp only [show j+79-4=j+75 by omega, show j+79-72=j+7 by omega, show j+79-76=j+3 by omega, show j+79-12=j+67 by omega, show j+79-16=j+63 by omega, show j+79-60=j+19 by omega, show j+79-64=j+15 by omega]
  exact_mod_cast (show (f (j+79) : ℤ) + f (j+75) + f (j+7) + f (j+3) =
      4320 + f (j+67) + f (j+63) + f (j+19) + f (j+15) by linarith)

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338124.main := by
  intro h₁ h₂ h₃
  have rows (n : ℕ) (hn : 3 ≤ n) :
      (quadraticRow n).2*(edgeCount n : ℤ)=(quadraticRow n).1 :=
    counts_to_row n _ _ _ (h₁ n hn) (h₂ n hn) (h₃ n hn)
  exact ⟨recurrence_of_rows edgeCount rows, fun n hn _ => rows n hn⟩

end OMA.R_oeis_a338124_R1
