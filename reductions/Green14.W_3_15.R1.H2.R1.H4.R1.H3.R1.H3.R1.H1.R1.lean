import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-!
If 136, 138 and 142 are red in an endpoint counterexample, then 30, 36, 52, 103, 126,
154, 186, 198 and 210 are all blue. Each extra red cell gives a contradiction by applying
explicit forbidden three- and fifteen-term progressions, without guessing any further colors.
The extension at 217 follows Michael Siebert's merged sibling proof for first red point 117.
The parent reduction is by @minimumnz.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

private theorem blue {v : Bool} (h : v = true → False) : v = false := by
  cases v <;> simp_all

private theorem red {v : Bool} (h : v = false → False) : v = true := by
  cases v <;> simp_all

private theorem forbid3 {c : Nat → Bool} (h : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b) (a d : Nat) (hd : 0 < d) (hn : a + 2*d < 218) : c (a + 0*d) = true → c (a + 1*d) = true → c (a + 2*d) = true → False := by
  intro p0 p1 p2
  apply h
  refine ⟨true,a,d,hd,hn,?_⟩
  intro t ht
  fin_cases t <;> first | assumption | norm_num at ht

private theorem forbid15 {c : Nat → Bool} (h : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b) (a d : Nat) (hd : 0 < d) (hn : a + 14*d < 218) : c (a + 0*d) = false → c (a + 1*d) = false → c (a + 2*d) = false → c (a + 3*d) = false → c (a + 4*d) = false → c (a + 5*d) = false → c (a + 6*d) = false → c (a + 7*d) = false → c (a + 8*d) = false → c (a + 9*d) = false → c (a + 10*d) = false → c (a + 11*d) = false → c (a + 12*d) = false → c (a + 13*d) = false → c (a + 14*d) = false → False := by
  intro p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  apply h
  refine ⟨false,a,d,hd,hn,?_⟩
  intro t ht
  fin_cases t <;> assumption

private theorem u3_0 {z0 z1 z2 : Bool} (k : z0 = true → z1 = true → z2 = true → False) (p1 : z1 = true) (p2 : z2 = true) : z0 = false :=
  blue (fun h => k h p1 p2)

private theorem u3_1 {z0 z1 z2 : Bool} (k : z0 = true → z1 = true → z2 = true → False) (p0 : z0 = true) (p2 : z2 = true) : z1 = false :=
  blue (fun h => k p0 h p2)

private theorem u3_2 {z0 z1 z2 : Bool} (k : z0 = true → z1 = true → z2 = true → False) (p0 : z0 = true) (p1 : z1 = true) : z2 = false :=
  blue (fun h => k p0 p1 h)

private theorem u15_0 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z0 = true :=
  red (fun h => k h p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_1 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z1 = true :=
  red (fun h => k p0 h p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_2 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z2 = true :=
  red (fun h => k p0 p1 h p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_3 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z3 = true :=
  red (fun h => k p0 p1 p2 h p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_4 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z4 = true :=
  red (fun h => k p0 p1 p2 p3 h p5 p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_5 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z5 = true :=
  red (fun h => k p0 p1 p2 p3 p4 h p6 p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_6 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z6 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 h p7 p8 p9 p10 p11 p12 p13 p14)

private theorem u15_7 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z7 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 h p8 p9 p10 p11 p12 p13 p14)

private theorem u15_8 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z8 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 h p9 p10 p11 p12 p13 p14)

private theorem u15_9 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z9 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 h p10 p11 p12 p13 p14)

private theorem u15_10 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z10 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 h p11 p12 p13 p14)

private theorem u15_11 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p12 : z12 = false) (p13 : z13 = false) (p14 : z14 = false) : z11 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 h p12 p13 p14)

private theorem u15_12 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p13 : z13 = false) (p14 : z14 = false) : z12 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 h p13 p14)

private theorem u15_13 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p14 : z14 = false) : z13 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 h p14)

private theorem u15_14 {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : Bool} (k : z0 = false → z1 = false → z2 = false → z3 = false → z4 = false → z5 = false → z6 = false → z7 = false → z8 = false → z9 = false → z10 = false → z11 = false → z12 = false → z13 = false → z14 = false → False) (p0 : z0 = false) (p1 : z1 = false) (p2 : z2 = false) (p3 : z3 = false) (p4 : z4 = false) (p5 : z5 = false) (p6 : z6 = false) (p7 : z7 = false) (p8 : z8 = false) (p9 : z9 = false) (p10 : z10 = false) (p11 : z11 = false) (p12 : z12 = false) (p13 : z13 = false) : z14 = true :=
  red (fun h => k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 h)

private theorem impossible30 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p30 : c 30 = true)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6690 := forbid3 hn 30 38 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k8940 := forbid3 hn 30 56 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p68 := u3_1 k6690 p30 p106
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p140 := u3_2 k352 p136 p138
  have p146 := u3_2 k780 p138 p142
  have p86 := u3_1 k8940 p30 p142
  have p80 := u15_2 k12720 p68 p74 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  exact k6882 p80 p119 p158

private theorem impossible36 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p36 : c 36 = true)
    (p108 : c 108 = false)
    (p109 : c 109 = false)
    (p110 : c 110 = false)
    (p113 : c 113 = false)
    (p114 : c 114 = false)
    (p116 : c 116 = false)
    (p117 : c 117 = false)
    (p118 : c 118 = false) : False := by
  have k278 := forbid3 hn 62 2 (by decide) (by decide)
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k492 := forbid3 hn 62 3 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1196 := forbid3 hn 136 6 (by decide) (by decide)
  have k1321 := forbid3 hn 55 7 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k1727 := forbid3 hn 55 9 (by decide) (by decide)
  have k2515 := forbid3 hn 55 13 (by decide) (by decide)
  have k2524 := forbid3 hn 64 13 (by decide) (by decide)
  have k2553 := forbid3 hn 93 13 (by decide) (by decide)
  have k2566 := forbid3 hn 106 13 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k2948 := forbid3 hn 106 15 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3156 := forbid3 hn 126 16 (by decide) (by decide)
  have k3318 := forbid3 hn 102 17 (by decide) (by decide)
  have k3506 := forbid3 hn 106 18 (by decide) (by decide)
  have k3520 := forbid3 hn 120 18 (by decide) (by decide)
  have k3682 := forbid3 hn 100 19 (by decide) (by decide)
  have k4004 := forbid3 hn 64 21 (by decide) (by decide)
  have k4162 := forbid3 hn 46 22 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k4252 := forbid3 hn 136 22 (by decide) (by decide)
  have k4386 := forbid3 hn 96 23 (by decide) (by decide)
  have k4409 := forbid3 hn 119 23 (by decide) (by decide)
  have k4557 := forbid3 hn 95 24 (by decide) (by decide)
  have k4868 := forbid3 hn 68 26 (by decide) (by decide)
  have k5164 := forbid3 hn 34 28 (by decide) (by decide)
  have k5353 := forbid3 hn 61 29 (by decide) (by decide)
  have k5354 := forbid3 hn 62 29 (by decide) (by decide)
  have k5528 := forbid3 hn 76 30 (by decide) (by decide)
  have k5643 := forbid3 hn 33 31 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6192 := forbid3 hn 120 34 (by decide) (by decide)
  have k6290 := forbid3 hn 68 35 (by decide) (by decide)
  have k6440 := forbid3 hn 70 36 (by decide) (by decide)
  have k6578 := forbid3 hn 62 37 (by decide) (by decide)
  have k6580 := forbid3 hn 64 37 (by decide) (by decide)
  have k6584 := forbid3 hn 68 37 (by decide) (by decide)
  have k6690 := forbid3 hn 30 38 (by decide) (by decide)
  have k6728 := forbid3 hn 68 38 (by decide) (by decide)
  have k6742 := forbid3 hn 82 38 (by decide) (by decide)
  have k6780 := forbid3 hn 120 38 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k7252 := forbid3 hn 36 42 (by decide) (by decide)
  have k7784 := forbid3 hn 44 46 (by decide) (by decide)
  have k8268 := forbid3 hn 36 50 (by decide) (by decide)
  have k8320 := forbid3 hn 88 50 (by decide) (by decide)
  have k8504 := forbid3 hn 38 52 (by decide) (by decide)
  have k8520 := forbid3 hn 54 52 (by decide) (by decide)
  have k8534 := forbid3 hn 68 52 (by decide) (by decide)
  have k8550 := forbid3 hn 84 52 (by decide) (by decide)
  have k8616 := forbid3 hn 36 53 (by decide) (by decide)
  have k9456 := forbid3 hn 36 61 (by decide) (by decide)
  have k10072 := forbid3 hn 22 68 (by decide) (by decide)
  have k10248 := forbid3 hn 36 70 (by decide) (by decide)
  have k11040 := forbid3 hn 24 82 (by decide) (by decide)
  have k11158 := forbid3 hn 36 84 (by decide) (by decide)
  have k11863 := forbid15 hn 91 1 (by decide) (by decide)
  have k12050 := forbid15 hn 74 2 (by decide) (by decide)
  have k12403 := forbid15 hn 61 4 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have k12928 := forbid15 hn 22 8 (by decide) (by decide)
  have k12998 := forbid15 hn 92 8 (by decide) (by decide)
  have k13128 := forbid15 hn 24 10 (by decide) (by decide)
  have k13204 := forbid15 hn 22 11 (by decide) (by decide)
  have p93 := u3_0 k2553 p106 p119
  have p132 := u3_2 k2566 p106 p119
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p121 := u3_1 k2948 p106 p136
  have p122 := u3_1 k3136 p106 p138
  have p124 := u3_1 k3506 p106 p142
  have p76 := u3_0 k5528 p106 p136
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p70 := u3_0 k6440 p106 p142
  have p176 := u3_2 k10248 p36 p106
  have p102 := u3_0 k3318 p119 p136
  have p100 := u3_0 k3682 p119 p138
  have p96 := u3_0 k4386 p119 p142
  have p165 := u3_2 k4409 p119 p142
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p156 := u3_2 k3520 p120 p138
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p78 := u3_1 k7252 p36 p120
  have p204 := u3_2 k11158 p36 p120
  have p140 := u3_2 k352 p136 p138
  have p148 := u3_2 k1196 p136 p142
  have p86 := u3_1 k8268 p36 p136
  have p146 := u3_2 k780 p138 p142
  have p89 := u3_1 k8616 p36 p142
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  have p126 := u3_0 k3156 p142 p158
  have p180 := u3_2 k4252 p136 p158
  have p82 := u3_0 k6742 p120 p158
  have p196 := u3_2 k6780 p120 p158
  have p80 := u3_0 k6882 p119 p158
  have p54 := u3_0 k8520 p106 p158
  have p97 := u3_1 k9456 p36 p158
  have p68 := u15_0 k12720 p74 p80 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p94 := u3_1 k4868 p68 p120
  have p103 := u3_1 k6290 p68 p138
  have p105 := u3_1 k6584 p68 p142
  have p30 := u3_0 k6690 p68 p106
  have p144 := u3_2 k6728 p68 p106
  have p172 := u3_2 k8534 p68 p120
  have p188 := u15_12 k12998 p92 p100 p108 p116 p124 p132 p140 p148 p156 p164 p172 p180 p196 p204
  have p154 := u3_1 k6192 p120 p188
  have p88 := u3_0 k8320 p138 p188
  have p84 := u3_0 k8550 p136 p188
  have p24 := u3_0 k11040 p106 p188
  have p90 := u15_8 k12050 p74 p76 p78 p80 p82 p84 p86 p88 p92 p94 p96 p98 p100 p102
  have p46 := u3_0 k4162 p68 p90
  have p61 := u3_0 k5353 p90 p119
  have p44 := u3_0 k7784 p90 p136
  have p38 := u3_0 k8504 p90 p142
  have p22 := u3_0 k10072 p90 p158
  have p62 := u15_5 k12928 p22 p30 p38 p46 p54 p70 p78 p86 p94 p102 p110 p118 p126 p134
  have p65 := u3_1 k492 p62 p68
  have p34 := u3_0 k5164 p62 p90
  have p91 := u3_1 k5354 p62 p120
  have p99 := u3_1 k6578 p62 p136
  have p64 := u15_4 k13128 p24 p34 p44 p54 p74 p84 p94 p104 p114 p124 p134 p144 p154 p164
  have p66 := u3_2 k278 p62 p64
  have p77 := u3_1 k2524 p64 p90
  have p85 := u3_1 k4004 p64 p106
  have p101 := u3_1 k6580 p64 p138
  have p95 := u15_4 k11863 p91 p92 p93 p94 p96 p97 p98 p99 p100 p101 p102 p103 p104 p105
  have p143 := u3_2 k4557 p95 p119
  have p33 := u3_0 k5643 p64 p95
  have p55 := u15_3 k13204 p22 p33 p44 p66 p77 p88 p99 p110 p121 p132 p143 p154 p165 p176
  have p69 := u3_2 k1321 p55 p62
  have p73 := u3_2 k1727 p55 p64
  have p81 := u3_2 k2515 p55 p68
  exact k12403 p61 p65 p69 p73 p77 p81 p85 p89 p93 p97 p101 p105 p109 p113 p117

private theorem impossible52 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p52 : c 52 = true)
    (p108 : c 108 = false)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1196 := forbid3 hn 136 6 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2566 := forbid3 hn 106 13 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3082 := forbid3 hn 52 16 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3506 := forbid3 hn 106 18 (by decide) (by decide)
  have k3520 := forbid3 hn 120 18 (by decide) (by decide)
  have k3682 := forbid3 hn 100 19 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k4252 := forbid3 hn 136 22 (by decide) (by decide)
  have k5528 := forbid3 hn 76 30 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6124 := forbid3 hn 52 34 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k8534 := forbid3 hn 68 52 (by decide) (by decide)
  have k10102 := forbid3 hn 52 68 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have k12982 := forbid15 hn 76 8 (by decide) (by decide)
  have p132 := u3_2 k2566 p106 p119
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p124 := u3_1 k3506 p106 p142
  have p76 := u3_0 k5528 p106 p136
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p100 := u3_0 k3682 p119 p138
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p156 := u3_2 k3520 p120 p138
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p86 := u3_1 k6124 p52 p120
  have p188 := u3_2 k10102 p52 p120
  have p140 := u3_2 k352 p136 p138
  have p148 := u3_2 k1196 p136 p142
  have p146 := u3_2 k780 p138 p142
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  have p180 := u3_2 k4252 p136 p158
  have p80 := u3_0 k6882 p119 p158
  have p68 := u15_0 k12720 p74 p80 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p84 := u3_2 k3082 p52 p68
  have p172 := u3_2 k8534 p68 p120
  exact k12982 p76 p84 p92 p100 p108 p116 p124 p132 p140 p148 p156 p164 p172 p180 p188

private theorem impossible103 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p103 : c 103 = true)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3302 := forbid3 hn 86 17 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6290 := forbid3 hn 68 35 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p86 := u3_0 k3302 p103 p120
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p140 := u3_2 k352 p136 p138
  have p146 := u3_2 k780 p138 p142
  have p68 := u3_0 k6290 p103 p138
  have p80 := u15_2 k12720 p68 p74 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  exact k6882 p80 p119 p158

private theorem impossible126 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p126 : c 126 = true)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3156 := forbid3 hn 126 16 (by decide) (by decide)
  have k3848 := forbid3 hn 86 20 (by decide) (by decide)
  have k3868 := forbid3 hn 106 20 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p86 := u3_0 k3848 p106 p126
  have p146 := u3_2 k3868 p106 p126
  have p170 := u3_2 k5872 p106 p138
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p140 := u3_2 k352 p136 p138
  have p158 := u3_2 k3156 p126 p142
  exact k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p158 p164 p170

private theorem impossible154 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p154 : c 154 = true)
    (p108 : c 108 = false)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1196 := forbid3 hn 136 6 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2566 := forbid3 hn 106 13 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3506 := forbid3 hn 106 18 (by decide) (by decide)
  have k3520 := forbid3 hn 120 18 (by decide) (by decide)
  have k3536 := forbid3 hn 136 18 (by decide) (by decide)
  have k3682 := forbid3 hn 100 19 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k4252 := forbid3 hn 136 22 (by decide) (by decide)
  have k5528 := forbid3 hn 76 30 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6158 := forbid3 hn 86 34 (by decide) (by decide)
  have k6192 := forbid3 hn 120 34 (by decide) (by decide)
  have k6306 := forbid3 hn 84 35 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have k12982 := forbid15 hn 76 8 (by decide) (by decide)
  have p132 := u3_2 k2566 p106 p119
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p124 := u3_1 k3506 p106 p142
  have p76 := u3_0 k5528 p106 p136
  have p170 := u3_2 k5872 p106 p138
  have p100 := u3_0 k3682 p119 p138
  have p84 := u3_0 k6306 p119 p154
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p156 := u3_2 k3520 p120 p138
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p86 := u3_0 k6158 p120 p154
  have p188 := u3_2 k6192 p120 p154
  have p140 := u3_2 k352 p136 p138
  have p148 := u3_2 k1196 p136 p142
  have p172 := u3_2 k3536 p136 p154
  have p146 := u3_2 k780 p138 p142
  have p180 := u15_13 k12982 p76 p84 p92 p100 p108 p116 p124 p132 p140 p148 p156 p164 p172 p188
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  exact k4252 p136 p158 p180

private theorem impossible186 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p186 : c 186 = true)
    (p108 : c 108 = false)
    (p110 : c 110 = false)
    (p114 : c 114 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k400 := forbid3 hn 184 2 (by decide) (by decide)
  have k1196 := forbid3 hn 136 6 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2566 := forbid3 hn 106 13 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k2810 := forbid3 hn 158 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k3172 := forbid3 hn 142 16 (by decide) (by decide)
  have k3318 := forbid3 hn 102 17 (by decide) (by decide)
  have k3506 := forbid3 hn 106 18 (by decide) (by decide)
  have k3520 := forbid3 hn 120 18 (by decide) (by decide)
  have k3682 := forbid3 hn 100 19 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k4252 := forbid3 hn 136 22 (by decide) (by decide)
  have k4386 := forbid3 hn 96 23 (by decide) (by decide)
  have k4868 := forbid3 hn 68 26 (by decide) (by decide)
  have k5288 := forbid3 hn 158 28 (by decide) (by decide)
  have k5528 := forbid3 hn 76 30 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6192 := forbid3 hn 120 34 (by decide) (by decide)
  have k6728 := forbid3 hn 68 38 (by decide) (by decide)
  have k6742 := forbid3 hn 82 38 (by decide) (by decide)
  have k6780 := forbid3 hn 120 38 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k7048 := forbid3 hn 106 40 (by decide) (by decide)
  have k8080 := forbid3 hn 90 48 (by decide) (by decide)
  have k8318 := forbid3 hn 86 50 (by decide) (by decide)
  have k8320 := forbid3 hn 88 50 (by decide) (by decide)
  have k8550 := forbid3 hn 84 52 (by decide) (by decide)
  have k9198 := forbid3 hn 78 58 (by decide) (by decide)
  have k10118 := forbid3 hn 68 68 (by decide) (by decide)
  have k12050 := forbid15 hn 74 2 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have k12998 := forbid15 hn 92 8 (by decide) (by decide)
  have k13178 := forbid15 hn 74 10 (by decide) (by decide)
  have p132 := u3_2 k2566 p106 p119
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p124 := u3_1 k3506 p106 p142
  have p76 := u3_0 k5528 p106 p136
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p146 := u3_1 k7048 p106 p186
  have p102 := u3_0 k3318 p119 p136
  have p100 := u3_0 k3682 p119 p138
  have p96 := u3_0 k4386 p119 p142
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p156 := u3_2 k3520 p120 p138
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p140 := u3_2 k352 p136 p138
  have p148 := u3_2 k1196 p136 p142
  have p86 := u3_0 k8318 p136 p186
  have p90 := u3_0 k8080 p138 p186
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  have p172 := u3_1 k2810 p158 p186
  have p174 := u3_2 k3172 p142 p158
  have p180 := u3_2 k4252 p136 p158
  have p214 := u3_2 k5288 p158 p186
  have p82 := u3_0 k6742 p120 p158
  have p196 := u3_2 k6780 p120 p158
  have p80 := u3_0 k6882 p119 p158
  have p68 := u15_0 k12720 p74 p80 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p94 := u3_1 k4868 p68 p120
  have p144 := u3_2 k6728 p68 p106
  have p204 := u3_2 k10118 p68 p136
  have p188 := u15_12 k12998 p92 p100 p108 p116 p124 p132 p140 p148 p156 p164 p172 p180 p196 p204
  have p184 := u3_0 k400 p186 p188
  have p154 := u3_1 k6192 p120 p188
  have p88 := u3_0 k8320 p138 p188
  have p84 := u3_0 k8550 p136 p188
  have p194 := u15_12 k13178 p74 p84 p94 p104 p114 p124 p134 p144 p154 p164 p174 p184 p204 p214
  have p78 := u15_2 k12050 p74 p76 p80 p82 p84 p86 p88 p90 p92 p94 p96 p98 p100 p102
  exact k9198 p78 p136 p194

private theorem impossible198 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p119 : c 119 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p198 : c 198 = true)
    (p108 : c 108 = false)
    (p110 : c 110 = false)
    (p112 : c 112 = false)
    (p114 : c 114 = false)
    (p116 : c 116 = false)
    (p118 : c 118 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1116 := forbid3 hn 56 6 (by decide) (by decide)
  have k1196 := forbid3 hn 136 6 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2566 := forbid3 hn 106 13 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3156 := forbid3 hn 126 16 (by decide) (by decide)
  have k3172 := forbid3 hn 142 16 (by decide) (by decide)
  have k3318 := forbid3 hn 102 17 (by decide) (by decide)
  have k3506 := forbid3 hn 106 18 (by decide) (by decide)
  have k3520 := forbid3 hn 120 18 (by decide) (by decide)
  have k3682 := forbid3 hn 100 19 (by decide) (by decide)
  have k4162 := forbid3 hn 46 22 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k4252 := forbid3 hn 136 22 (by decide) (by decide)
  have k4386 := forbid3 hn 96 23 (by decide) (by decide)
  have k4868 := forbid3 hn 68 26 (by decide) (by decide)
  have k5528 := forbid3 hn 76 30 (by decide) (by decide)
  have k5590 := forbid3 hn 138 30 (by decide) (by decide)
  have k5840 := forbid3 hn 74 32 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6192 := forbid3 hn 120 34 (by decide) (by decide)
  have k6440 := forbid3 hn 70 36 (by decide) (by decide)
  have k6690 := forbid3 hn 30 38 (by decide) (by decide)
  have k6728 := forbid3 hn 68 38 (by decide) (by decide)
  have k6742 := forbid3 hn 82 38 (by decide) (by decide)
  have k6780 := forbid3 hn 120 38 (by decide) (by decide)
  have k6882 := forbid3 hn 80 39 (by decide) (by decide)
  have k7830 := forbid3 hn 90 46 (by decide) (by decide)
  have k7846 := forbid3 hn 106 46 (by decide) (by decide)
  have k8320 := forbid3 hn 88 50 (by decide) (by decide)
  have k8504 := forbid3 hn 38 52 (by decide) (by decide)
  have k8520 := forbid3 hn 54 52 (by decide) (by decide)
  have k8534 := forbid3 hn 68 52 (by decide) (by decide)
  have k8550 := forbid3 hn 84 52 (by decide) (by decide)
  have k8556 := forbid3 hn 90 52 (by decide) (by decide)
  have k8996 := forbid3 hn 86 56 (by decide) (by decide)
  have k9400 := forbid3 hn 78 60 (by decide) (by decide)
  have k10050 := forbid3 hn 0 68 (by decide) (by decide)
  have k10072 := forbid3 hn 22 68 (by decide) (by decide)
  have k10118 := forbid3 hn 68 68 (by decide) (by decide)
  have k10712 := forbid3 hn 62 76 (by decide) (by decide)
  have k10808 := forbid3 hn 28 78 (by decide) (by decide)
  have k10822 := forbid3 hn 42 78 (by decide) (by decide)
  have k11480 := forbid3 hn 14 92 (by decide) (by decide)
  have k12050 := forbid15 hn 74 2 (by decide) (by decide)
  have k12720 := forbid15 hn 68 6 (by decide) (by decide)
  have k12738 := forbid15 hn 86 6 (by decide) (by decide)
  have k12920 := forbid15 hn 14 8 (by decide) (by decide)
  have k12998 := forbid15 hn 92 8 (by decide) (by decide)
  have k13178 := forbid15 hn 74 10 (by decide) (by decide)
  have k13332 := forbid15 hn 0 14 (by decide) (by decide)
  have p132 := u3_2 k2566 p106 p119
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p124 := u3_1 k3506 p106 p142
  have p76 := u3_0 k5528 p106 p136
  have p74 := u3_0 k5840 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p70 := u3_0 k6440 p106 p142
  have p152 := u3_1 k7846 p106 p198
  have p14 := u3_0 k11480 p106 p198
  have p102 := u3_0 k3318 p119 p136
  have p100 := u3_0 k3682 p119 p138
  have p96 := u3_0 k4386 p119 p142
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p156 := u3_2 k3520 p120 p138
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p42 := u3_0 k10822 p120 p198
  have p140 := u3_2 k352 p136 p138
  have p148 := u3_2 k1196 p136 p142
  have p146 := u3_2 k780 p138 p142
  have p168 := u3_1 k5590 p138 p198
  have p78 := u3_0 k9400 p138 p198
  have p86 := u3_0 k8996 p142 p198
  have p158 := u15_12 k12738 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p164 p170
  have p126 := u3_0 k3156 p142 p158
  have p174 := u3_2 k3172 p142 p158
  have p180 := u3_2 k4252 p136 p158
  have p82 := u3_0 k6742 p120 p158
  have p196 := u3_2 k6780 p120 p158
  have p80 := u3_0 k6882 p119 p158
  have p54 := u3_0 k8520 p106 p158
  have p68 := u15_0 k12720 p74 p80 p86 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152
  have p94 := u3_1 k4868 p68 p120
  have p30 := u3_0 k6690 p68 p106
  have p144 := u3_2 k6728 p68 p106
  have p172 := u3_2 k8534 p68 p120
  have p0 := u3_0 k10050 p68 p136
  have p204 := u3_2 k10118 p68 p136
  have p188 := u15_12 k12998 p92 p100 p108 p116 p124 p132 p140 p148 p156 p164 p172 p180 p196 p204
  have p154 := u3_1 k6192 p120 p188
  have p88 := u3_0 k8320 p138 p188
  have p84 := u3_0 k8550 p136 p188
  have p90 := u15_8 k12050 p74 p76 p78 p80 p82 p84 p86 p88 p92 p94 p96 p98 p100 p102
  have p46 := u3_0 k4162 p68 p90
  have p182 := u3_2 k7830 p90 p136
  have p38 := u3_0 k8504 p90 p142
  have p194 := u3_2 k8556 p90 p142
  have p22 := u3_0 k10072 p90 p158
  have p62 := u15_6 k12920 p14 p22 p30 p38 p46 p54 p70 p78 p86 p94 p102 p110 p118 p126
  have p56 := u3_0 k1116 p62 p68
  have p214 := u3_2 k10712 p62 p138
  have p28 := u15_2 k13332 p0 p14 p42 p56 p70 p84 p98 p112 p126 p140 p154 p168 p182 p196
  have p184 := u15_11 k13178 p74 p84 p94 p104 p114 p124 p134 p144 p154 p164 p174 p194 p204 p214
  exact k10808 p28 p106 p184

private theorem impossible210 (c : Nat → Bool) (hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b)
    (p106 : c 106 = true)
    (p120 : c 120 = true)
    (p136 : c 136 = true)
    (p138 : c 138 = true)
    (p142 : c 142 = true)
    (p210 : c 210 = true)
    (p110 : c 110 = false)
    (p116 : c 116 = false) : False := by
  have k352 := forbid3 hn 136 2 (by decide) (by decide)
  have k780 := forbid3 hn 138 4 (by decide) (by decide)
  have k1590 := forbid3 hn 120 8 (by decide) (by decide)
  have k2744 := forbid3 hn 92 14 (by decide) (by decide)
  have k2758 := forbid3 hn 106 14 (by decide) (by decide)
  have k3134 := forbid3 hn 104 16 (by decide) (by decide)
  have k3136 := forbid3 hn 106 16 (by decide) (by decide)
  have k3150 := forbid3 hn 120 16 (by decide) (by decide)
  have k4214 := forbid3 hn 98 22 (by decide) (by decide)
  have k4236 := forbid3 hn 120 22 (by decide) (by decide)
  have k5872 := forbid3 hn 106 32 (by decide) (by decide)
  have k6214 := forbid3 hn 142 34 (by decide) (by decide)
  have k8572 := forbid3 hn 106 52 (by decide) (by decide)
  have k12744 := forbid15 hn 92 6 (by decide) (by decide)
  have p92 := u3_0 k2744 p106 p120
  have p134 := u3_2 k2758 p106 p120
  have p122 := u3_1 k3136 p106 p138
  have p170 := u3_2 k5872 p106 p138
  have p158 := u3_1 k8572 p106 p210
  have p128 := u3_1 k1590 p120 p136
  have p104 := u3_0 k3134 p120 p136
  have p152 := u3_2 k3150 p120 p136
  have p98 := u3_0 k4214 p120 p142
  have p164 := u3_2 k4236 p120 p142
  have p140 := u3_2 k352 p136 p138
  have p146 := u3_2 k780 p138 p142
  have p176 := u3_1 k6214 p142 p210
  exact k12744 p92 p98 p104 p110 p116 p122 p128 p134 p140 p146 p152 p158 p164 p170 p176

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = true →
    (r (Fin.ofNat 217 136) = false ∨ r (Fin.ofNat 217 138) = false ∨ r (Fin.ofNat 217 142) = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = true →
    r (Fin.ofNat 217 136) = true →
    r (Fin.ofNat 217 138) = true →
    r (Fin.ofNat 217 142) = true →
    (∀ x ∈ ([30, 36, 52, 103, 126, 154, 186, 198, 210] : List Nat), r (Fin.ofNat 217 x) = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro a b r h108 h119 hmid h106 h120 h3 h15
  by_cases h136 : r (Fin.ofNat 217 136) = false
  · exact a r h108 h119 hmid h106 h120 (Or.inl h136) h3 h15
  by_cases h138 : r (Fin.ofNat 217 138) = false
  · exact a r h108 h119 hmid h106 h120 (Or.inr (Or.inl h138)) h3 h15
  by_cases h142 : r (Fin.ofNat 217 142) = false
  · exact a r h108 h119 hmid h106 h120 (Or.inr (Or.inr h142)) h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  have b30 : r (Fin.ofNat 217 30) = false := blue (fun h30 => by
    apply impossible30 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h30
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b36 : r (Fin.ofNat 217 36) = false := blue (fun h36 => by
    apply impossible36 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h36
    · exact h108
    · exact hmid (Fin.ofNat 217 109) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 113) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 114) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 117) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 118) (by decide) (by decide))
  have b52 : r (Fin.ofNat 217 52) = false := blue (fun h52 => by
    apply impossible52 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h52
    · exact h108
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b103 : r (Fin.ofNat 217 103) = false := blue (fun h103 => by
    apply impossible103 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h103
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b126 : r (Fin.ofNat 217 126) = false := blue (fun h126 => by
    apply impossible126 c hn
    · exact h106
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h126
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b154 : r (Fin.ofNat 217 154) = false := blue (fun h154 => by
    apply impossible154 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h154
    · exact h108
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b186 : r (Fin.ofNat 217 186) = false := blue (fun h186 => by
    apply impossible186 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h186
    · exact h108
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 114) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  have b198 : r (Fin.ofNat 217 198) = false := blue (fun h198 => by
    apply impossible198 c hn
    · exact h106
    · exact h119
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h198
    · exact h108
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 112) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 114) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 118) (by decide) (by decide))
  have b210 : r (Fin.ofNat 217 210) = false := blue (fun h210 => by
    apply impossible210 c hn
    · exact h106
    · exact h120
    · exact red h136
    · exact red h138
    · exact red h142
    · exact h210
    · exact hmid (Fin.ofNat 217 110) (by decide) (by decide)
    · exact hmid (Fin.ofNat 217 116) (by decide) (by decide))
  apply hno
  apply b r h108 h119 hmid h106 h120 (red h136) (red h138) (red h142) _ h3 h15
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
