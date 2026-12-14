import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Cover one interval of the profile-267 tree at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm1471.Covers Profile267Arm1471.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5),
    (207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6),
    (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5),
    (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 Profile267Arm1471.table boundary
  46441331277134272879656960 29017002557998933611398155 [3061, 1471, 127, 73, 43, 31] 3061 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5),
    (207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6),
    (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5),
    (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5),
    (207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6),
    (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5),
    (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := (f1 ++ f2) ++ (f3 ++ f4)
  have covers : ∀ st ∈ frontier, Profile267Arm1471.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with (i1 | i2) | (i3 | i4)
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
    · exact g3 p prime high mod3 far T allowed balance s i3 seen
    · exact g4 p prime high mod3 far T allowed balance s i4 seen
  have boundaryCover : ∀ s ∈ boundary, Profile267Arm1471.Covers s := by
    intro s listed
    change s ∈ frontier at listed
    exact covers s listed
  have root : Profile267Arm1471.Covers (46441331277134272879656960,29017002557998933611398155,[3061, 1471, 127, 73, 43, 31],3061,4) :=
    Profile267Arm1471.of_check (st := (46441331277134272879656960,29017002557998933611398155,[3061, 1471, 127, 73, 43, 31],3061,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1
