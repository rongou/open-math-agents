import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

/- References:
Finite branching pattern from reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean, in this repository.
-/

/-! A finite certificate for the branch through 19, 31, and 47. -/

open Finset

namespace Erdos1052Branch47

private def states : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) :=
  {(46, 47, 1, 67108864, {11, 13, 19, 31, 47}),
   (45, 103, 1, 536870912, {11, 19, 31, 47, 103}),
   (44, 127, 1, 68719476736, {11, 19, 31, 47, 103, 127}),
   (44, 113, 0, 1073741824, {11, 31, 47, 103, 113}),
   (45, 113, 0, 134217728, {11, 13, 31, 47, 113}),
   (45, 61, 1, 134217728, {11, 13, 19, 47, 61}),
   (44, 127, 1, 17179869184, {11, 13, 19, 47, 61, 127}),
   (43, 131, 0, 68719476736, {13, 19, 47, 61, 127, 131}),
   (43, 151, 1, 137438953472, {11, 13, 47, 61, 127, 151}),
   (44, 103, 1, 1073741824, {11, 19, 47, 61, 103}),
   (43, 127, 1, 137438953472, {11, 19, 47, 61, 103, 127}),
   (42, 131, 0, 549755813888, {19, 47, 61, 103, 127, 131}),
   (41, 151, 0, 4398046511104, {47, 61, 103, 127, 131, 151}),
   (40, 487, 0, 35184372088832, {47, 103, 127, 131, 151, 487}),
   (39, 523, 0, 140737488355328, {47, 103, 127, 151, 487, 523}),
   (42, 151, 1, 1099511627776, {11, 47, 61, 103, 127, 151}),
   (41, 191, 0, 70368744177664, {11, 47, 61, 103, 127, 151, 191}),
   (43, 131, 0, 4294967296, {19, 47, 61, 103, 131}),
   (42, 151, 0, 34359738368, {47, 61, 103, 131, 151}),
   (43, 151, 1, 8589934592, {11, 47, 61, 103, 151}),
   (43, 113, 0, 2147483648, {11, 47, 61, 103, 113}),
   (42, 127, 0, 274877906944, {11, 47, 61, 103, 113, 127}),
   (44, 113, 0, 268435456, {11, 13, 47, 61, 113})}

private def Witness (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l, b, c, D, X) ∈ states

private def v (k j : ℕ) (U : Finset ℕ) : ℕ :=
  2^k*3^j*(∏ f ∈ U, f)-1

private def Step (l b c D : ℕ) (X : Finset ℕ) : Prop :=
    let K := 3^(c+1)*(∏f∈X,f)
    2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
    2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
    (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
     2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
     ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
    ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
     1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
     Witness l y (c-j.val) (D*2^k.val) (insert y (X \ U))

set_option maxRecDepth 12000 in
private theorem row0 : Step 45 47 1 67108864 {11, 13, 19, 31, 47} := by
  refine Or.inr ⟨114, 912, 7, (fun f => if f = 19 then (1 / 75 : ℚ) else if f = 47 then (1 / 375 : ℚ) else (2 / 911 : ℚ)), (781 / 59215 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row1 : Step 44 103 1 536870912 {11, 19, 31, 47, 103} := by
  refine Or.inr ⟨128, 384, 13, (fun f => if f = 19 then (1 / 75 : ℚ) else (2 / 383 : ℚ)), (1 / 95 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row2 : Step 43 127 1 68719476736 {11, 19, 31, 47, 103, 127} := by
  refine Or.inr ⟨128, 640, 13, (fun f => if f = 19 then (1 / 75 : ℚ) else (2 / 639 : ℚ)), (509 / 41535 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row3 : Step 43 113 0 1073741824 {11, 31, 47, 103, 113} := by
  refine Or.inr ⟨64, 768, 7, (fun f => if f = 47 then (1 / 375 : ℚ) else (2 / 767 : ℚ)), (2 / 767 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row4 : Step 44 113 0 134217728 {11, 13, 31, 47, 113} := by
  refine Or.inr ⟨64, 1024, 7, (fun f => if f = 13 then (1 / 51 : ℚ) else if f = 31 then (1 / 495 : ℚ) else if f = 47 then (1 / 375 : ℚ) else (2 / 1023 : ℚ)), (2 / 1023 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row5 : Step 44 61 1 134217728 {11, 13, 19, 47, 61} := by
  refine Or.inr ⟨128, 512, 13, (fun f => if f = 19 then (1 / 75 : ℚ) else if f = 61 then (1 / 243 : ℚ) else (2 / 511 : ℚ)), (381 / 33215 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row6 : Step 43 127 1 17179869184 {11, 13, 19, 47, 61, 127} := by
  refine Or.inr ⟨191, 573, 13, (fun f => if f = 61 then (1 / 243 : ℚ) else (1 / 286 : ℚ)), (1 / 95 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row7 : Step 42 131 0 68719476736 {13, 19, 47, 61, 127, 131} := by
  refine Or.inr ⟨128, 1536, 13, (fun f => if f = 19 then (1 / 75 : ℚ) else if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 131 then (1 / 261 : ℚ) else (2 / 1535 : ℚ)), (2 / 1535 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row8 : Step 42 151 1 137438953472 {11, 13, 47, 61, 127, 151} := by
  refine Or.inr ⟨128, 1024, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else (2 / 1023 : ℚ)), (893 / 66495 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row9 : Step 43 103 1 1073741824 {11, 19, 47, 61, 103} := by
  refine Or.inr ⟨191, 573, 13, (fun f => if f = 61 then (1 / 243 : ℚ) else (1 / 286 : ℚ)), (1 / 95 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row10 : Step 42 127 1 137438953472 {11, 19, 47, 61, 103, 127} := by
  refine Or.inr ⟨191, 2292, 13, (fun f => if f = 19 then (1 / 303 : ℚ) else if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 2291 : ℚ)), (1 / 95 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row11 : Step 41 131 0 549755813888 {19, 47, 61, 103, 127, 131} := by
  refine Or.inr ⟨256, 1280, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 127 then (2 / 1279 : ℚ) else if f = 131 then (1 / 261 : ℚ) else (1 / 303 : ℚ)), (2 / 1279 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row12 : Step 40 151 0 4398046511104 {47, 61, 103, 127, 131, 151} := by
  refine Or.inr ⟨512, 2560, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 975 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 131 then (1 / 261 : ℚ) else (2 / 2559 : ℚ)), (2 / 2559 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row13 : Step 39 487 0 35184372088832 {47, 103, 127, 131, 151, 487} := by
  refine Or.inr ⟨751, 2253, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (1 / 1126 : ℚ)), (1 / 1126 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row14 : Step 38 523 0 140737488355328 {47, 103, 127, 151, 487, 523} := by
  refine Or.inr ⟨256, 4096, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 4095 : ℚ)), (2 / 4095 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row15 : Step 41 151 1 1099511627776 {11, 47, 61, 103, 127, 151} := by
  refine Or.inr ⟨256, 2048, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 2047 : ℚ)), (1785 / 268157 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row16 : Step 40 191 0 70368744177664 {11, 47, 61, 103, 127, 151, 191} := by
  refine Or.inr ⟨128, 2048, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 2047 : ℚ)), (2 / 2047 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row17 : Step 42 131 0 4294967296 {19, 47, 61, 103, 131} := by
  refine Or.inr ⟨256, 512, 13, (fun f => if f = 61 then (1 / 243 : ℚ) else (2 / 511 : ℚ)), (2 / 511 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row18 : Step 41 151 0 34359738368 {47, 61, 103, 131, 151} := by
  refine Or.inr ⟨128, 640, 13, (fun f => if f = 61 then (1 / 243 : ℚ) else if f = 131 then (1 / 261 : ℚ) else (2 / 639 : ℚ)), (2 / 639 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row19 : Step 42 151 1 8589934592 {11, 47, 61, 103, 151} := by
  refine Or.inr ⟨128, 1024, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 1023 : ℚ)), (893 / 66495 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row20 : Step 42 113 0 2147483648 {11, 47, 61, 103, 113} := by
  refine Or.inr ⟨128, 512, 13, (fun f => if f = 61 then (1 / 243 : ℚ) else (2 / 511 : ℚ)), (2 / 511 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row21 : Step 41 127 0 274877906944 {11, 47, 61, 103, 113, 127} := by
  refine Or.inr ⟨128, 1024, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 1023 : ℚ)), (2 / 1023 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

set_option maxRecDepth 12000 in
private theorem row22 : Step 43 113 0 268435456 {11, 13, 47, 61, 113} := by
  refine Or.inr ⟨104, 1248, 7, (fun f => if f = 11 then (677 / 355395 : ℚ) else if f = 47 then (1 / 375 : ℚ) else if f = 61 then (1 / 243 : ℚ) else (2 / 1247 : ℚ)), (2 / 1247 : ℚ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (simp only [Witness]; decide +kernel)

end Erdos1052Branch47

open Erdos1052Branch47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H3
  refine ⟨Witness, by simp only [Witness]; decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp only [Witness, states, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  · suffices ∀ l b c D X, Witness (l+1) b c D X → Step l b c D X from this
    intro l b c D X h
    simp only [Witness, states, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 45 := by omega
      exact row0
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 44 := by omega
      exact row1
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 43 := by omega
      exact row2
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 43 := by omega
      exact row3
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 44 := by omega
      exact row4
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 44 := by omega
      exact row5
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 43 := by omega
      exact row6
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row7
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row8
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 43 := by omega
      exact row9
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row10
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 41 := by omega
      exact row11
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 40 := by omega
      exact row12
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 39 := by omega
      exact row13
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 38 := by omega
      exact row14
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 41 := by omega
      exact row15
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 40 := by omega
      exact row16
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row17
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 41 := by omega
      exact row18
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row19
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 42 := by omega
      exact row20
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 41 := by omega
      exact row21
    · obtain ⟨hl, rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : l = 43 := by omega
      exact row22
