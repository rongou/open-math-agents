import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Cover one interval of the profile-267 tree at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5),
    (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4),
    (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4),
    (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4),
    (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 Profile267Arm991.table boundary
  31297418904155705636290560 19548504102635583418691755 [3061, 991, 127, 73, 43, 23] 3061 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5),
    (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4),
    (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4),
    (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4),
    (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5),
    (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4),
    (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4),
    (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4),
    (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := (f1 ++ f2) ++ (f3 ++ f4)
  have covers : ∀ st ∈ frontier, Profile267Arm991.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with (i1 | i2) | (i3 | i4)
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
    · exact g3 p prime high mod3 far T allowed balance s i3 seen
    · exact g4 p prime high mod3 far T allowed balance s i4 seen
  have boundaryCover : ∀ s ∈ boundary, Profile267Arm991.Covers s := by
    intro s listed
    change s ∈ frontier at listed
    exact covers s listed
  have root : Profile267Arm991.Covers (31297418904155705636290560,19548504102635583418691755,[3061, 991, 127, 73, 43, 23],3061,4) :=
    Profile267Arm991.of_check (st := (31297418904155705636290560,19548504102635583418691755,[3061, 991, 127, 73, 43, 23],3061,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H1 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
