import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1
import Mathlib

-- Step Erdos151.erdos_151.R2.H2.R1.H1. Its statement is step Erdos151.erdos_151.variants.cliqueFree_four.R2.H1 up to the name of a bound variable;
-- the merged proof (proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H1.lean) is reused below, only the target namespace changed.

/-! Erdős 151 for four-clique-free graphs with independence threshold at most nine.
Finite certificates as in the merged proof. A triangle-free colored link on at
most seven vertices always extends over its center. A minimal triangle-Ramsey
subgraph therefore has minimum positive degree eight. At order at least 26,
a weighted incidence count extends one such core neighborhood to nine vertices
unless a larger ambient neighborhood already supplies the bound. At smaller
orders an explicit 25-vertex triangle-free circulant gives threshold at most eight. -/


namespace Erdos151Research.ThresholdNine
open SimpleGraph

/-- The extremal size in the definition of H is attained. -/
theorem independent_at_threshold (n : ℕ) (F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3) :
    ∃ T, F.IsNIndepSet (Erdos151.H n) T := by
  let sizes : Set ℕ := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ T, G.IsNIndepSet k T}
  have zero : 0 ∈ sizes := fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have limited : sizes ⊆ Set.Iic n := by
    intro k hk
    obtain ⟨T,hT⟩ := hk F tf
    simpa [hT.card_eq] using Finset.card_le_univ T
  have member : Erdos151.H n ∈ sizes := (show sizes.Nonempty from ⟨0,zero⟩).csSup_mem ((Set.finite_Iic n).subset limited)
  exact member F tf

/-- An independent set in the hitting graph avoids every prohibited clique. -/
theorem bound_of_hitting (n : ℕ) (G F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3)
    (hit : ∀ Q, G.IsBigMaximalClique Q → ∃ x ∈ Q, ∃ y ∈ Q, F.Adj x y) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨T,chosen⟩ := independent_at_threshold n F tf
  have cover : G.IsCliqueTransversal Tᶜ := by
    intro Q maximal
    obtain ⟨x,hx,y,hy,edge⟩ := hit Q maximal
    by_cases xT : x ∈ T
    · exact ⟨y,hy,Finset.mem_compl.mpr (fun yT => chosen.isIndepSet xT yT edge.ne edge)⟩
    · exact ⟨x,hx,Finset.mem_compl.mpr xT⟩
  exact csInf_le' ⟨Tᶜ,cover,by rw [Finset.card_compl,Fintype.card_fin,chosen.card_eq]⟩

end Erdos151Research.ThresholdNine


/-! A kernel-checked certificate for seven-vertex triangle-free edge-coloured links. -/
namespace Erdos151Local.Link7

def pairs : Array (Fin 7 × Fin 7) := #[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]
def triples : Array (Fin 7 × Fin 7 × Fin 7) := #[(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]
def X6 : Array Nat := #[67, 133, 265, 529, 1057, 2054, 4106, 8210, 16418, 32780, 65556, 131108, 262168, 524328, 1048624, 2240, 4416, 8768, 17472, 33152, 66176, 132224, 262912, 525568, 1050112, 38912, 75776, 149504, 274432, 544768, 1073152, 360448, 688128, 1245184, 1835008]
def X3 : Array Nat := #[0, 0, 0, 1, 0, 2, 64, 67, 0, 4, 128, 133, 2048, 2054, 2240, 2247, 0, 8, 256, 265, 4096, 4106, 4416, 4427, 32768, 32780, 33152, 33165, 38912, 38926, 39360, 39375, 0, 16, 512, 529, 8192, 8210, 8768, 8787, 65536, 65556, 66176, 66197, 75776, 75798, 76480, 76503, 262144, 262168, 262912, 262937, 274432, 274458, 275264, 275291, 360448, 360476, 361344, 361373, 374784, 374814, 375744, 375775, 0, 32, 1024, 1057, 16384, 16418, 17472, 17507, 131072, 131108, 132224, 132261, 149504, 149542, 150720, 150759, 524288, 524328, 525568, 525609, 544768, 544810, 546112, 546155, 688128, 688172, 689536, 689581, 710656, 710702, 712128, 712175, 1048576, 1048624, 1050112, 1050161, 1073152, 1073202, 1074752, 1074803, 1245184, 1245236, 1246848, 1246901, 1271808, 1271862, 1273536, 1273591, 1835008, 1835064, 1836800, 1836857, 1863680, 1863738, 1865536, 1865595, 2064384, 2064444, 2066304, 2066365, 2095104, 2095166, 2097088, 2097151]

inductive X0 where
  | triangle (index : Nat)
  | witness (vertices : Nat)
  | edge (index : Nat) (yes no : X0)
  | color (index : Nat) (yes no : X0)

def X7 (s t : Nat) : Bool := s &&& t == s

def check (tree : X0) (edges nonedges reds blues : Nat) : Bool :=
  match tree with
  | .triangle j => decide (j < 35) && X7 X6[j]! edges
  | .witness c => decide (c < 128) && X7 X3[c]! (nonedges ||| blues) &&
      X7 X3[127 ^^^ c]! (nonedges ||| reds)
  | .edge i yes no => check yes (edges ||| 2^i) nonedges reds blues &&
      check no edges (nonedges ||| 2^i) reds blues
  | .color i yes no => check yes edges nonedges (reds ||| 2^i) blues &&
      check no edges nonedges reds (blues ||| 2^i)

def Holds (s : Nat) (f : Nat → Bool) (b : Bool) : Prop :=
  ∀ i, s.testBit i = true → f i = b

lemma subset_sound {s t : Nat} (h : X7 s t = true) {i : Nat}
    (hi : s.testBit i = true) : t.testBit i = true := by
  have e : s &&& t = s := by simpa [X7] using h
  have := congrArg (fun n : Nat => n.testBit i) e
  simpa [hi] using this

lemma hold_or {s : Nat} {f : Nat → Bool} {b : Bool} (h : Holds s f b)
    (i : Nat) (hi : f i = b) : Holds (s ||| 2^i) f b := by
  intro j hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  obtain hj | hj := hj
  · exact h j hj
  · have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
    simpa [← hij] using hi

def Good (g red : Nat → Bool) (c : Nat) : Prop :=
  (∀ i, X3[c]!.testBit i = true → g i = true → red i = false) ∧
  (∀ i, X3[127 ^^^ c]!.testBit i = true → g i = true → red i = true)

def TriangleFree (g : Nat → Bool) : Prop :=
  ∀ j : Fin 35, ¬ Holds X6[j.val]! g true

lemma check_sound (tree : X0) (g red : Nat → Bool)
    (ht : TriangleFree g) (edges nonedges reds blues : Nat)
    (hp : Holds edges g true) (ha : Holds nonedges g false)
    (hr : Holds reds red true) (hb : Holds blues red false)
    (h : check tree edges nonedges reds blues = true) :
    ∃ c : Fin 128, Good g red c.val := by
  induction tree generalizing edges nonedges reds blues with
  | triangle j =>
    obtain ⟨hj, hsub⟩ := Bool.and_eq_true_iff.mp h
    apply False.elim (ht ⟨j, of_decide_eq_true hj⟩ ?_)
    intro i hi
    exact hp i (subset_sound hsub hi)
  | witness c =>
    obtain ⟨h1, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hpairs⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨⟨c, of_decide_eq_true hc⟩, ?_, ?_⟩
    · intro i hm hg
      have hi := subset_sound hpairs hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (fun h0 => by simp [ha i h0] at hg) (hb i)
    · intro i hm hg
      have hi := subset_sound hn hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (fun h0 => by simp [ha i h0] at hg) (hr i)
  | edge i yes no y n =>
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp h
    cases e : g i with
    | false => exact n _ _ _ _ hp (hold_or ha i e) hr hb hn
    | true => exact y _ _ _ _ (hold_or hp i e) ha hr hb hy
  | color i yes no y n =>
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp h
    cases e : red i with
    | false => exact n _ _ _ _ hp ha hr (hold_or hb i e) hn
    | true => exact y _ _ _ _ hp ha (hold_or hr i e) hb hy

def n2 : X0 := (.triangle 5)
def n3 : X0 := (.triangle 2)
def n4 : X0 := (.triangle 6)
def n5 : X0 := (.triangle 9)
def n6 : X0 := (.triangle 3)
def n7 : X0 := (.triangle 7)
def n8 : X0 := (.triangle 10)
def n9 : X0 := (.triangle 12)
def n10 : X0 := (.triangle 4)
def n11 : X0 := (.triangle 8)
def n12 : X0 := (.triangle 11)
def n13 : X0 := (.witness 62)
def n18 : X0 := (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 5 n13 (.witness 65)))))
def n24 : X0 := (.witness 78)
def n28 : X0 := (.color 18 n24 (.color 19 (.witness 33) (.witness 94)))
def n29 : X0 := (.witness 49)
def n30 : X0 := (.color 18 (.color 19 (.witness 33) (.witness 94)) n29)
def n35 : X0 := (.triangle 24)
def n36 : X0 := (.triangle 30)
def n37 : X0 := (.witness 30)
def n38 : X0 := (.witness 97)
def n39 : X0 := (.color 20 (.witness 30) (.witness 97))
def n43 : X0 := (.edge 14 n36 (.color 17 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94))))
def n44 : X0 := (.triangle 33)
def n47 : X0 := (.color 18 (.witness 65) n39)
def n48 : X0 := (.color 18 n39 n13)
def n50 : X0 := (.edge 16 (.edge 17 n44 (.color 14 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94)))) (.color 9 n47 n48))
def n56 : X0 := (.edge 16 (.edge 17 n44 (.color 10 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94)))) (.color 13 n47 n48))
def n65 : X0 := (.edge 12 n4 (.edge 15 n5 (.edge 4 (.edge 9 n6 (.edge 13 n7 (.edge 16 n8 (.edge 18 n9 (.edge 5 n18 n13))))) (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 3 n28 n30)))) (.edge 20 (.edge 9 (.edge 10 n35 (.edge 13 n43 n50)) (.edge 13 (.edge 14 n36 n56) (.color 16 n47 n48))) n37)))))
def n70 : X0 := (.color 18 n24 (.color 20 (.witness 17) (.witness 110)))
def n71 : X0 := (.color 18 (.color 20 (.witness 17) (.witness 110)) n29)
def n76 : X0 := (.triangle 23)
def n77 : X0 := (.triangle 29)
def n78 : X0 := (.witness 46)
def n79 : X0 := (.witness 81)
def n80 : X0 := (.color 19 (.witness 46) (.witness 81))
def n82 : X0 := (.edge 14 n77 (.color 17 n80 n80))
def n83 : X0 := (.triangle 32)
def n86 : X0 := (.color 18 (.witness 65) n80)
def n87 : X0 := (.color 18 n80 n13)
def n89 : X0 := (.edge 15 (.edge 17 n83 (.color 14 n80 n80)) (.color 8 n86 n87))
def n95 : X0 := (.edge 15 (.edge 17 n83 (.color 10 n80 n80)) (.color 12 n86 n87))
def n104 : X0 := (.edge 9 n6 (.edge 13 n7 (.edge 16 n8 (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 4 n70 n71)))) (.edge 19 (.edge 8 (.edge 10 n76 (.edge 12 n82 n89)) (.edge 12 (.edge 14 n77 n95) (.color 15 n86 n87))) n78)))))
def n105 : X0 := (.triangle 22)
def n106 : X0 := (.triangle 28)
def n107 : X0 := (.color 18 (.witness 78) (.witness 49))
def n109 : X0 := (.edge 13 n106 (.color 16 n107 n107))
def n110 : X0 := (.triangle 31)
def n114 : X0 := (.edge 15 (.edge 16 n110 (.color 13 n107 n107)) (.color 8 n107 n107))
def n120 : X0 := (.edge 15 (.edge 16 n110 (.color 9 n107 n107)) (.color 12 n107 n107))
def n129 : X0 := (.triangle 34)
def n138 : X0 := (.color 2 (.witness 102) (.witness 25))
def n145 : X0 := (.edge 13 n106 (.edge 14 n77 (.edge 15 (.edge 16 n110 (.color 2 (.color 15 (.witness 102) (.color 17 (.witness 17) (.witness 110))) (.color 15 (.color 17 (.witness 17) (.witness 110)) (.witness 25)))) (.color 0 (.color 1 (.witness 24) n138) (.color 1 n138 (.witness 103))))))
def n148 : X0 := (.color 1 (.witness 106) (.witness 21))
def n152 : X0 := (.witness 28)
def n153 : X0 := (.witness 99)
def n154 : X0 := (.color 0 (.witness 28) (.witness 99))
def n155 : X0 := (.edge 15 (.edge 16 n110 (.edge 17 n83 (.color 0 n148 n148))) n154)
def n161 : X0 := (.color 0 (.witness 108) (.witness 19))
def n163 : X0 := (.edge 16 n110 (.edge 17 n83 n161))
def n164 : X0 := (.witness 26)
def n165 : X0 := (.witness 101)
def n166 : X0 := (.color 1 (.witness 26) (.witness 101))
def n168 : X0 := (.edge 15 n163 (.color 0 n166 n166))
def n171 : X0 := (.color 15 (.witness 97) (.witness 30))
def n175 : X0 := (.witness 86)
def n178 : X0 := (.witness 41)
def n182 : X0 := (.witness 40)
def n183 : X0 := (.color 2 (.witness 86) (.witness 41))
def n185 : X0 := (.witness 87)
def n190 : X0 := (.edge 12 n106 (.edge 14 n36 (.edge 16 (.edge 15 n110 (.color 2 (.color 16 n175 (.color 17 (.witness 33) (.witness 94))) (.color 16 (.color 17 (.witness 33) (.witness 94)) n178))) (.color 0 (.color 1 n182 n183) (.color 1 n183 n185)))))
def n193 : X0 := (.color 1 (.witness 90) (.witness 37))
def n199 : X0 := (.color 0 (.witness 44) (.witness 83))
def n200 : X0 := (.edge 16 (.edge 15 n110 (.edge 17 n44 (.color 0 n193 n193))) n199)
def n205 : X0 := (.color 18 (.witness 14) (.witness 113))
def n211 : X0 := (.witness 92)
def n212 : X0 := (.witness 35)
def n215 : X0 := (.edge 14 n36 (.edge 17 n44 (.color 0 n211 n212)))
def n216 : X0 := (.color 8 (.witness 97) (.witness 30))
def n217 : X0 := (.color 0 n216 n216)
def n218 : X0 := (.edge 20 n215 n217)
def n220 : X0 := (.color 13 n79 n78)
def n224 : X0 := (.color 16 (.witness 81) (.witness 46))
def n229 : X0 := (.color 2 (.color 16 (.witness 65) n13) (.color 16 (.witness 65) n13))
def n232 : X0 := (.witness 54)
def n233 : X0 := (.witness 73)
def n234 : X0 := (.color 2 (.witness 54) (.witness 73))
def n241 : X0 := (.edge 12 n77 (.edge 13 n36 (.edge 17 (.edge 15 n83 n229) (.color 0 (.color 1 (.witness 72) n234) (.color 1 n234 (.witness 55))))))
def n242 : X0 := (.witness 58)
def n243 : X0 := (.witness 69)
def n244 : X0 := (.color 1 (.witness 58) (.witness 69))
def n250 : X0 := (.color 0 (.witness 76) (.witness 51))
def n251 : X0 := (.edge 17 (.edge 15 n83 (.edge 16 n44 (.color 0 n244 n244))) n250)
def n254 : X0 := (.color 19 (.witness 14) (.witness 113))
def n255 : X0 := (.color 15 n38 n254)
def n256 : X0 := (.color 15 n254 n37)
def n260 : X0 := (.witness 60)
def n261 : X0 := (.witness 67)
def n264 : X0 := (.edge 13 n36 (.edge 16 n44 (.color 0 n260 n261)))
def n265 : X0 := (.edge 20 n264 n217)
def n267 : X0 := (.witness 74)
def n269 : X0 := (.color 13 n267 (.color 14 n29 n24))
def n270 : X0 := (.witness 53)
def n271 : X0 := (.color 13 (.color 14 n29 n24) n270)
def n275 : X0 := (.color 17 (.witness 49) (.witness 78))
def n278 : X0 := (.color 20 (.witness 14) (.witness 113))
def n285 : X0 := (.color 13 (.color 16 (.witness 81) n278) (.color 16 n278 (.witness 46)))
def n290 : X0 := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.edge 18 (.edge 8 (.edge 9 n105 (.edge 12 n109 n114)) (.edge 12 (.edge 13 n106 n120) (.color 15 n107 n107))) (.witness 49))))) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 12 n145 n155))) (.edge 12 (.edge 13 n106 (.edge 14 n77 n168)) n171))) (.edge 9 (.edge 8 n105 (.edge 20 (.edge 10 n35 (.edge 13 n190 n200)) (.color 12 (.color 15 n38 n205) (.color 15 n205 n37)))) (.edge 13 (.edge 12 n106 (.edge 16 (.edge 15 n110 n218) (.color 1 n220 n220))) n224))) (.edge 19 (.edge 10 (.edge 8 n76 (.edge 20 (.edge 9 n35 (.edge 14 n241 n251)) (.color 12 n255 n256))) (.edge 14 (.edge 12 n77 (.edge 17 (.edge 15 n83 n265) (.color 1 n269 n271))) n275)) (.edge 20 (.edge 9 (.edge 10 n35 (.color 14 (.color 17 n29 n278) (.color 17 n278 n24))) n285) (.witness 14)))))
def n295 : X0 := (.triangle 13)
def n299 : X0 := (.color 16 n175 (.color 20 (.witness 9) (.witness 118)))
def n300 : X0 := (.color 16 (.color 20 (.witness 9) (.witness 118)) n178)
def n305 : X0 := (.triangle 21)
def n306 : X0 := (.triangle 27)
def n307 : X0 := (.color 17 (.witness 54) (.witness 73))
def n308 : X0 := (.edge 14 n306 n307)
def n311 : X0 := (.color 16 (.witness 65) n307)
def n312 : X0 := (.color 16 n307 n13)
def n314 : X0 := (.edge 15 (.edge 19 n83 (.color 14 n307 n307)) (.color 7 n311 n312))
def n320 : X0 := (.edge 15 (.edge 19 n83 (.color 10 n307 n307)) (.color 11 n311 n312))
def n329 : X0 := (.edge 9 n6 (.edge 13 n7 (.edge 18 n9 (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 19 n295 (.color 4 n299 n300)))) (.edge 17 (.edge 7 (.edge 10 n305 (.edge 11 n308 n314)) (.edge 11 (.edge 14 n306 n320) (.color 15 n311 n312))) n232)))))
def n330 : X0 := (.triangle 20)
def n331 : X0 := (.triangle 26)
def n332 : X0 := (.color 16 (.witness 86) (.witness 41))
def n333 : X0 := (.edge 13 n331 n332)
def n337 : X0 := (.edge 15 (.edge 18 n110 (.color 13 n332 n332)) (.color 7 n332 n332))
def n343 : X0 := (.edge 15 (.edge 18 n110 (.color 9 n332 n332)) (.color 11 n332 n332))
def n356 : X0 := (.edge 18 n110 (.color 3 (.color 15 (.witness 102) (.color 19 (.witness 9) (.witness 118))) (.color 15 (.color 19 (.witness 9) (.witness 118)) (.witness 25))))
def n357 : X0 := (.color 3 (.witness 102) (.witness 25))
def n363 : X0 := (.edge 13 n331 (.edge 14 n306 (.edge 15 n356 (.color 0 (.color 1 (.witness 24) n357) (.color 1 n357 (.witness 103))))))
def n364 : X0 := (.witness 114)
def n365 : X0 := (.witness 13)
def n366 : X0 := (.color 1 (.witness 114) (.witness 13))
def n370 : X0 := (.edge 15 (.edge 18 n110 (.edge 19 n83 (.color 0 n366 n366))) n154)
def n379 : X0 := (.edge 15 (.edge 18 n110 (.edge 19 n83 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n166 n166))
def n386 : X0 := (.witness 48)
def n387 : X0 := (.color 3 (.witness 78) (.witness 49))
def n389 : X0 := (.witness 79)
def n394 : X0 := (.edge 11 n331 (.edge 14 n36 (.edge 18 (.edge 15 n110 (.color 3 n28 n30)) (.color 0 (.color 1 n386 n387) (.color 1 n387 n389)))))
def n399 : X0 := (.color 0 (.witness 52) (.witness 75))
def n400 : X0 := (.edge 18 (.edge 15 n110 (.edge 19 n129 (.color 0 n193 n193))) n399)
def n405 : X0 := (.color 16 (.witness 22) (.witness 105))
def n413 : X0 := (.color 7 (.witness 97) (.witness 30))
def n414 : X0 := (.color 0 n413 n413)
def n415 : X0 := (.edge 20 (.edge 14 n36 (.edge 19 n129 (.color 0 n211 n212))) n414)
def n417 : X0 := (.color 13 (.witness 73) (.witness 54))
def n418 : X0 := (.color 1 n417 n417)
def n421 : X0 := (.color 18 (.witness 73) (.witness 54))
def n426 : X0 := (.color 18 (.witness 65) (.witness 62))
def n429 : X0 := (.witness 80)
def n430 : X0 := (.color 3 (.witness 46) (.witness 81))
def n432 : X0 := (.witness 47)
def n437 : X0 := (.edge 11 n306 (.edge 13 n36 (.edge 19 (.edge 15 n83 (.color 3 n426 n426)) (.color 0 (.color 1 n429 n430) (.color 1 n430 n432)))))
def n440 : X0 := (.witness 84)
def n441 : X0 := (.witness 43)
def n442 : X0 := (.color 0 (.witness 84) (.witness 43))
def n443 : X0 := (.edge 19 (.edge 15 n83 (.edge 18 n129 (.color 0 n244 n244))) n442)
def n447 : X0 := (.color 15 n38 (.color 17 (.witness 22) (.witness 105)))
def n448 : X0 := (.color 15 (.color 17 (.witness 22) (.witness 105)) n37)
def n452 : X0 := (.edge 18 n129 (.color 0 n260 n261))
def n454 : X0 := (.edge 20 (.edge 13 n36 n452) n414)
def n456 : X0 := (.witness 82)
def n457 : X0 := (.color 14 (.witness 41) (.witness 86))
def n459 : X0 := (.witness 45)
def n461 : X0 := (.color 1 (.color 13 n456 n457) (.color 13 n457 n459))
def n464 : X0 := (.color 19 (.witness 41) (.witness 86))
def n468 : X0 := (.color 20 (.witness 22) (.witness 105))
def n480 : X0 := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 19 n295 (.edge 16 (.edge 7 (.edge 9 n330 (.edge 11 n333 n337)) (.edge 11 (.edge 13 n331 n343) (.color 15 n332 n332))) (.witness 41))))) (.edge 16 (.edge 17 (.edge 20 n44 (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 11 n363 n370))) (.edge 11 (.edge 13 n331 (.edge 14 n306 n379)) n171))) (.edge 9 (.edge 7 n330 (.edge 20 (.edge 10 n35 (.edge 13 n394 n400)) (.color 11 (.color 15 n38 n405) (.color 15 n405 n37)))) (.edge 13 (.edge 11 n331 (.edge 18 (.edge 15 n110 n415) n418)) (.color 16 n421 n421)))) (.edge 17 (.edge 10 (.edge 7 n305 (.edge 20 (.edge 9 n35 (.edge 14 n437 n443)) (.color 11 n447 n448))) (.edge 14 (.edge 11 n306 (.edge 19 (.edge 15 n83 n454) n461)) (.color 17 n464 n464))) (.edge 20 (.edge 9 (.edge 10 n35 (.color 14 (.color 19 n178 n468) (.color 19 n468 n175))) (.color 13 (.color 18 n233 n468) (.color 18 n468 n232))) (.witness 22)))))
def n484 : X0 := (.triangle 14)
def n485 : X0 := (.triangle 19)
def n486 : X0 := (.triangle 25)
def n487 : X0 := (.color 15 (.witness 102) (.witness 25))
def n488 : X0 := (.edge 12 n486 n487)
def n492 : X0 := (.edge 16 (.edge 18 n110 (.color 12 n487 n487)) (.color 7 n487 n487))
def n498 : X0 := (.edge 16 (.edge 18 n110 (.color 8 n487 n487)) (.color 11 n487 n487))
def n507 : X0 := (.color 4 (.witness 86) (.witness 41))
def n513 : X0 := (.edge 12 n486 (.edge 14 n306 (.edge 16 (.edge 18 n110 (.color 4 n299 n300)) (.color 0 (.color 1 n182 n507) (.color 1 n507 n185)))))
def n516 : X0 := (.edge 16 (.edge 18 n110 (.edge 20 n44 (.color 0 n366 n366))) n199)
def n524 : X0 := (.color 1 (.witness 42) (.witness 85))
def n526 : X0 := (.edge 16 (.edge 18 n110 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n524 n524))
def n534 : X0 := (.color 4 (.witness 78) (.witness 49))
def n540 : X0 := (.edge 11 n486 (.edge 14 n77 (.edge 18 (.edge 16 n110 (.color 4 n70 n71)) (.color 0 (.color 1 n386 n534) (.color 1 n534 n389)))))
def n543 : X0 := (.edge 18 (.edge 16 n110 (.edge 20 n129 (.color 0 n148 n148))) n399)
def n548 : X0 := (.color 15 (.witness 38) (.witness 89))
def n554 : X0 := (.color 7 (.witness 81) (.witness 46))
def n555 : X0 := (.color 0 n554 n554)
def n556 : X0 := (.edge 19 (.edge 14 n77 (.edge 20 n129 n161)) n555)
def n558 : X0 := (.color 12 (.witness 73) (.witness 54))
def n567 : X0 := (.witness 96)
def n568 : X0 := (.color 4 (.witness 30) (.witness 97))
def n570 : X0 := (.witness 31)
def n575 : X0 := (.edge 11 n306 (.edge 12 n77 (.edge 20 (.edge 16 n44 n426) (.color 0 (.color 1 n567 n568) (.color 1 n568 n570)))))
def n577 : X0 := (.witness 100)
def n578 : X0 := (.witness 27)
def n579 : X0 := (.color 0 (.witness 100) (.witness 27))
def n580 : X0 := (.edge 20 (.edge 16 n44 (.edge 18 n129 (.color 0 n244 n244))) n579)
def n583 : X0 := (.color 17 (.witness 38) (.witness 89))
def n584 : X0 := (.color 16 n79 n583)
def n585 : X0 := (.color 16 n583 n78)
def n586 : X0 := (.color 11 (.color 16 (.witness 81) n583) (.color 16 n583 (.witness 46)))
def n589 : X0 := (.edge 16 n44 n452)
def n590 : X0 := (.witness 98)
def n591 : X0 := (.witness 29)
def n592 : X0 := (.color 1 (.witness 98) (.witness 29))
def n594 : X0 := (.edge 20 n589 (.color 0 n592 n592))
def n599 : X0 := (.color 20 (.witness 25) (.witness 102))
def n605 : X0 := (.color 19 (.witness 38) (.witness 89))
def n615 : X0 := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 20 n484 (.edge 15 (.edge 7 (.edge 8 n485 (.edge 11 n488 n492)) (.edge 11 (.edge 12 n486 n498) n487)) (.witness 25))))) (.edge 15 (.edge 17 (.edge 19 n83 (.edge 7 (.edge 8 n485 (.edge 10 n305 (.edge 11 n513 n516))) (.edge 11 (.edge 12 n486 (.edge 14 n306 n526)) (.color 15 n224 n224)))) (.edge 8 (.edge 7 n485 (.edge 19 (.edge 10 n76 (.edge 12 n540 n543)) (.color 11 n548 n548))) (.edge 12 (.edge 11 n486 (.edge 18 (.edge 16 n110 n556) (.color 1 n558 n558))) (.color 15 n421 n421)))) (.edge 17 (.edge 10 (.edge 7 n305 (.edge 19 (.edge 8 n76 (.edge 14 n575 n580)) n586)) (.edge 14 (.edge 11 n306 (.edge 19 (.edge 12 n77 n594) (.color 7 n584 n585))) (.color 17 (.color 19 (.witness 38) n599) (.color 19 n599 (.witness 89))))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 14 n605 n605)) (.color 12 (.color 18 n233 n605) (.color 18 n605 n232))) (.witness 38)))))
def n619 : X0 := (.color 5 (.witness 54) (.witness 73))
def n625 : X0 := (.edge 12 n486 (.edge 13 n331 (.edge 17 (.edge 19 n83 n332) (.color 0 (.color 1 (.witness 72) n619) (.color 1 n619 (.witness 55))))))
def n627 : X0 := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 n366 n366))) n250)
def n632 : X0 := (.color 1 (.witness 74) (.witness 53))
def n634 : X0 := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n632 n632))
def n637 : X0 := (.witness 70)
def n639 : X0 := (.witness 57)
def n646 : X0 := (.color 5 (.witness 46) (.witness 81))
def n652 : X0 := (.edge 11 n486 (.edge 13 n106 (.edge 19 (.edge 17 n83 n107) (.color 0 (.color 1 n429 n646) (.color 1 n646 n432)))))
def n654 : X0 := (.edge 19 (.edge 17 n83 (.edge 20 n129 (.color 0 n148 n148))) n442)
def n657 : X0 := (.color 15 (.witness 70) (.witness 57))
def n662 : X0 := (.color 1 (.witness 82) (.witness 45))
def n664 : X0 := (.edge 19 (.edge 17 n83 (.edge 20 n129 n161)) (.color 0 n662 n662))
def n669 : X0 := (.color 18 n637 n464)
def n670 : X0 := (.color 18 n464 n639)
def n676 : X0 := (.color 5 (.witness 30) (.witness 97))
def n682 : X0 := (.edge 11 n331 (.edge 12 n106 (.edge 20 (.edge 17 n44 n107) (.color 0 (.color 1 n567 n676) (.color 1 n676 n570)))))
def n684 : X0 := (.edge 20 (.edge 17 n44 (.edge 19 n129 (.color 0 n193 n193))) n579)
def n687 : X0 := (.color 16 (.witness 70) (.witness 57))
def n691 : X0 := (.edge 17 n44 (.edge 19 n129 (.color 0 n211 n212)))
def n692 : X0 := (.edge 20 n691 (.color 0 n592 n592))
def n697 : X0 := (.color 18 n637 n599)
def n698 : X0 := (.color 18 n599 n639)
def n702 : X0 := (.color 18 (.witness 70) (.witness 57))
def n705 : X0 := (.color 12 n702 n702)
def n710 : X0 := (.edge 14 n11 (.edge 15 (.edge 16 (.edge 18 n110 (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 11 n625 n627))) (.edge 11 (.edge 12 n486 (.edge 13 n331 n634)) (.color 15 (.color 16 n637 n275) (.color 16 n275 n639))))) (.edge 8 (.edge 7 n485 (.edge 18 (.edge 9 n105 (.edge 12 n652 n654)) (.color 11 n657 n657))) (.edge 12 (.edge 11 n486 (.edge 18 (.edge 13 n106 n664) (.color 7 n657 n657))) (.color 15 (.color 18 n637 n464) (.color 18 n464 n639))))) (.edge 16 (.edge 9 (.edge 7 n330 (.edge 18 (.edge 8 n105 (.edge 13 n682 n684)) (.color 11 n687 n687))) (.edge 13 (.edge 11 n331 (.edge 18 (.edge 12 n106 n692) (.color 7 n687 n687))) (.color 16 (.color 18 n637 n599) (.color 18 n599 n639)))) (.edge 18 (.edge 8 (.edge 9 n105 (.color 13 n702 n702)) n705) n639))))
def n722 : X0 := (.edge 10 n305 (.edge 11 (.edge 12 n486 (.edge 13 n331 (.color 1 (.color 11 n364 (.color 14 (.witness 9) (.witness 118))) (.color 11 (.color 14 (.witness 9) (.witness 118)) n365)))) (.color 0 (.witness 12) (.witness 115))))
def n725 : X0 := (.color 11 (.witness 113) (.witness 14))
def n727 : X0 := (.edge 13 n331 (.color 1 n725 n725))
def n734 : X0 := (.color 7 (.witness 113) (.witness 14))
def n739 : X0 := (.edge 12 (.edge 19 n77 (.edge 13 (.edge 20 n36 (.color 0 n734 n734)) (.color 1 n558 n558))) n418)
def n745 : X0 := (.color 8 (.witness 73) (.witness 54))
def n749 : X0 := (.color 9 (.witness 73) (.witness 54))
def n751 : X0 := (.edge 8 (.edge 19 n76 (.edge 9 (.edge 20 n35 (.color 1 n725 n725)) (.color 0 n745 n745))) (.color 0 n749 n749))
def n762 : X0 := (.edge 14 (.edge 12 n77 (.edge 20 (.edge 9 n35 n418) n171)) (.color 0 (.color 9 (.witness 76) (.color 10 n29 n24)) (.color 9 (.color 10 n29 n24) (.witness 51))))
def n764 : X0 := (.color 14 n29 n278)
def n765 : X0 := (.color 14 n278 n24)
def n775 : X0 := (.edge 11 n486 (.edge 18 (.edge 9 n105 (.color 13 n107 n107)) n29))
def n777 : X0 := (.color 8 (.witness 105) (.witness 22))
def n778 : X0 := (.color 0 n777 n777)
def n779 : X0 := (.edge 20 n129 n778)
def n781 : X0 := (.color 11 (.witness 49) (.witness 78))
def n782 : X0 := (.color 1 n781 n781)
def n784 : X0 := (.edge 13 (.edge 14 (.edge 20 n36 n778) n782) n399)
def n789 : X0 := (.color 12 (.witness 105) (.witness 22))
def n791 : X0 := (.edge 20 n129 (.color 1 n789 n789))
def n793 : X0 := (.color 7 (.witness 49) (.witness 78))
def n794 : X0 := (.color 0 n793 n793)
def n796 : X0 := (.edge 9 (.edge 10 (.edge 20 n35 (.color 1 n789 n789)) n794) n250)
def n800 : X0 := (.color 13 n233 n468)
def n801 : X0 := (.color 13 n468 n232)
def n813 : X0 := (.edge 13 (.edge 18 n106 (.edge 20 (.edge 9 n35 (.edge 14 n36 n250)) n734)) (.edge 9 (.edge 20 n35 (.color 1 n789 n789)) n555))
def n815 : X0 := (.color 14 n178 n468)
def n816 : X0 := (.color 14 n468 n175)
def n821 : X0 := (.color 12 (.witness 41) (.witness 86))
def n824 : X0 := (.edge 18 n106 (.edge 14 (.edge 20 n36 (.color 0 n734 n734)) (.color 1 n821 n821)))
def n836 : X0 := (.color 11 (.witness 81) (.witness 46))
def n839 : X0 := (.edge 13 n36 (.edge 9 (.edge 10 n35 (.edge 8 (.edge 18 n105 n399) (.color 1 (.color 11 n456 n457) (.color 11 n457 n459)))) (.color 1 n836 n836)))
def n842 : X0 := (.color 8 (.witness 41) (.witness 86))
def n845 : X0 := (.edge 18 n105 (.edge 10 (.edge 20 n35 (.color 1 n725 n725)) (.color 0 n842 n842)))
def n849 : X0 := (.color 0 (.color 9 n440 (.color 10 n178 n175)) (.color 9 (.color 10 n178 n175) n441))
def n856 : X0 := (.edge 12 n106 (.edge 20 (.edge 10 n35 n461) n171))
def n857 : X0 := (.color 9 (.witness 81) (.witness 46))
def n858 : X0 := (.color 0 n857 n857)
def n869 : X0 := (.edge 16 (.edge 18 n110 (.edge 17 (.edge 19 n83 (.edge 20 n44 (.edge 7 (.edge 8 n485 (.edge 9 n330 n722)) (.edge 11 (.edge 12 n486 n727) (.witness 14))))) (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 11 (.edge 12 n486 n417) (.edge 14 n739 n250)))) (.edge 11 (.edge 12 n486 (.edge 13 n331 (.edge 10 n751 n399))) (.edge 10 (.edge 19 (.edge 8 n76 n762) (.color 10 n764 n765)) (.color 14 n29 n24)))))) (.edge 19 (.edge 17 n83 (.edge 8 (.edge 10 n76 (.edge 7 n485 (.edge 12 (.edge 14 n77 n775) (.edge 18 n779 n784)))) (.edge 12 (.edge 14 n77 (.edge 11 n486 (.edge 18 n791 n796))) (.edge 20 (.edge 18 n129 (.color 9 n800 n801)) (.witness 22))))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 (.edge 12 (.edge 11 n486 n813) (.color 10 n815 n816))) (.edge 11 (.edge 12 n486 n457) (.edge 13 (.edge 12 n824 n461) n199)))) (.edge 11 (.edge 12 n486 (.edge 14 (.edge 17 n306 (.edge 20 n839 n777)) (.edge 9 (.edge 8 n845 n849) n442))) (.edge 9 (.edge 18 (.edge 8 n105 (.edge 13 n856 n858)) (.color 9 (.color 13 n79 n278) (.color 13 n278 n78))) n220)))))
def n872 : X0 := (.edge 11 n331 (.edge 18 (.edge 8 n105 (.color 12 n107 n107)) n29))
def n875 : X0 := (.color 9 (.witness 89) (.witness 38))
def n880 : X0 := (.edge 19 n129 (.color 0 (.color 8 (.witness 36) n875) (.color 8 n875 (.witness 91))))
def n883 : X0 := (.edge 12 (.edge 14 (.edge 19 n77 (.color 0 (.color 8 (.witness 36) n875) (.color 8 n875 (.witness 91)))) n782) n399)
def n888 : X0 := (.edge 14 n36 n821)
def n897 : X0 := (.edge 11 (.edge 14 (.edge 17 n306 (.color 0 (.color 7 (.witness 36) n875) (.color 7 n875 (.witness 91)))) (.color 1 (.color 11 n456 n821) (.color 11 n821 n459))) n199)
def n901 : X0 := (.color 14 (.witness 57) (.witness 70))
def n902 : X0 := (.edge 17 n306 n901)
def n903 : X0 := (.witness 66)
def n905 : X0 := (.witness 61)
def n907 : X0 := (.color 1 (.color 12 n903 n901) (.color 12 n901 n905))
def n915 : X0 := (.color 13 (.witness 89) (.witness 38))
def n920 : X0 := (.edge 19 n129 (.color 1 (.color 12 (.witness 34) n915) (.color 12 n915 (.witness 93))))
def n923 : X0 := (.edge 8 (.edge 10 (.edge 19 n76 (.color 1 (.color 12 (.witness 34) n915) (.color 12 n915 (.witness 93)))) n794) n250)
def n935 : X0 := (.edge 7 (.edge 10 (.edge 17 n305 (.color 1 (.color 11 (.witness 34) n915) (.color 11 n915 (.witness 93)))) (.color 0 (.color 7 n440 n842) (.color 7 n842 n441))) n442)
def n938 : X0 := (.color 10 (.witness 57) (.witness 70))
def n939 : X0 := (.edge 17 n305 n938)
def n944 : X0 := (.color 0 (.color 8 (.witness 68) n938) (.color 8 n938 (.witness 59)))
def n956 : X0 := (.edge 7 n305 (.edge 8 n76 (.edge 14 (.edge 11 n306 (.color 1 (.color 12 (.witness 65) n13) (.color 12 (.witness 65) n13))) (.color 0 (.witness 68) (.witness 59)))))
def n958 : X0 := (.edge 14 (.edge 11 n306 n907) n639)
def n979 : X0 := (.color 8 (.color 12 (.witness 105) (.color 19 (.witness 6) (.witness 121))) (.color 12 (.color 19 (.witness 6) (.witness 121)) (.witness 22)))
def n987 : X0 := (.edge 11 n306 (.edge 12 (.edge 19 n77 (.edge 13 (.edge 18 n106 (.color 0 n734 n734)) n199)) n414))
def n999 : X0 := (.color 10 (.witness 25) (.witness 102))
def n1004 : X0 := (.edge 14 n77 (.edge 13 (.edge 18 n106 (.edge 11 (.edge 16 n331 (.color 0 (.color 7 (.witness 68) n938) (.color 7 n938 (.witness 59)))) n250)) (.color 0 (.color 7 n577 n999) (.color 7 n999 n578))))
def n1007 : X0 := (.color 7 (.color 11 n38 n405) (.color 11 n405 n37))
def n1012 : X0 := (.edge 18 n106 n901)
def n1019 : X0 := (.color 13 (.witness 25) (.witness 102))
def n1022 : X0 := (.color 1 (.color 11 (.witness 98) n1019) (.color 11 n1019 (.witness 29)))
def n1023 : X0 := (.edge 14 (.edge 17 n306 (.color 0 (.color 7 (.witness 20) n777) (.color 7 n777 (.witness 107)))) n1022)
def n1026 : X0 := (.color 14 (.witness 25) (.witness 102))
def n1032 : X0 := (.edge 14 (.edge 19 n77 (.color 0 n734 n734)) (.color 1 (.color 12 n590 n1019) (.color 12 n1019 n591)))
def n1034 : X0 := (.color 12 n590 n1026)
def n1035 : X0 := (.color 12 n1026 n591)
def n1045 : X0 := (.edge 14 n77 (.color 0 (.color 8 n577 n999) (.color 8 n999 n578)))
def n1052 : X0 := (.edge 11 (.edge 13 (.edge 16 n331 (.edge 14 (.edge 17 n306 n778) n442)) n586) n217)
def n1061 : X0 := (.edge 13 (.edge 16 n331 (.edge 14 (.edge 17 n306 (.color 0 (.witness 20) (.witness 107))) n1022)) (.color 1 (.color 11 n590 n1026) (.color 11 n1026 n591)))
def n1069 : X0 := (.edge 11 (.edge 17 n306 (.edge 13 (.edge 16 n331 n778) n399)) n217)
def n1076 : X0 := (.color 9 (.witness 68) n938)
def n1077 : X0 := (.color 9 n938 (.witness 59))
def n1079 : X0 := (.edge 14 (.edge 17 n306 n789) (.color 0 n1076 n1077))
def n1081 : X0 := (.color 11 (.witness 97) (.witness 30))
def n1085 : X0 := (.edge 19 n77 (.color 0 n875 n875))
def n1086 : X0 := (.color 1 n1081 n1081)
def n1091 : X0 := (.color 12 (.witness 97) (.witness 30))
def n1095 : X0 := (.edge 20 (.edge 9 (.edge 10 n35 (.edge 16 (.edge 17 n44 (.edge 7 n330 (.edge 13 (.edge 14 n36 n872) (.edge 18 n880 n883)))) (.edge 18 (.edge 19 n129 (.edge 8 n105 (.edge 13 n888 n897))) (.edge 14 (.edge 13 n36 (.edge 11 n902 n907)) (.witness 57))))) (.edge 13 (.edge 14 n36 (.edge 16 (.edge 17 n44 (.edge 11 n331 (.edge 18 n920 n923))) (.edge 18 (.edge 19 n129 (.edge 12 n106 n935)) (.edge 10 (.edge 7 n939 n944) (.witness 57))))) (.edge 17 (.edge 16 n44 (.edge 19 (.edge 18 n129 (.edge 10 n956 n958)) (.color 7 (.color 11 n79 n583) (.color 11 n583 n78)))) (.edge 19 (.edge 18 n129 (.color 8 (.color 12 n233 n605) (.color 12 n605 n232))) (.witness 38))))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 17 n305 n979) n901)) (.edge 17 (.edge 10 n305 (.edge 14 n987 n705)) n789))) (.edge 10 (.edge 17 n305 (.edge 19 (.edge 8 n76 (.edge 12 n1004 n1007)) n915)) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 n1012 n1023)) n1026) (.edge 12 (.edge 13 (.edge 18 n106 n1032) (.color 1 n1034 n1035)) n154)))) (.edge 8 (.edge 18 (.edge 9 n105 (.edge 12 (.edge 13 n106 (.edge 19 n1045 n586)) (.edge 10 (.edge 19 n76 n1052) (.edge 11 n1061 n154)))) (.edge 19 (.edge 10 n76 (.edge 14 (.edge 12 n77 n1069) (.color 11 n687 n687))) n725)) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 (.edge 18 n106 n1079) n1081)) (.edge 14 (.edge 17 n306 (.edge 12 n1085 n1086)) n579)) n1091))))
def n1102 : X0 := (.triangle 15)
def n1103 : X0 := (.triangle 16)
def n1107 : X0 := (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.color 6 (.witness 121) (.witness 6)))) (.witness 6))
def n1112 : X0 := (.color 13 n903 n905)
def n1118 : X0 := (.color 13 n903 n901)
def n1119 : X0 := (.color 13 n901 n905)
def n1121 : X0 := (.edge 12 (.edge 19 n77 (.color 5 n901 n901)) (.color 11 n1118 n1119))
def n1130 : X0 := (.edge 16 n330 (.edge 18 n105 (.edge 4 n6 (.edge 10 (.edge 17 n305 (.edge 19 n76 (.edge 20 n35 (.edge 5 n10 n1107)))) (.edge 6 (.edge 11 n1102 (.edge 12 (.triangle 16) (.color 6 n1112 n1112))) (.edge 14 (.edge 11 (.edge 17 n306 n1121) (.color 12 n1118 n1119)) (.witness 57)))))))
def n1132 : X0 := (.color 13 (.witness 89) (.color 14 (.witness 34) (.witness 93)))
def n1133 : X0 := (.color 13 (.color 14 (.witness 34) (.witness 93)) (.witness 38))
def n1140 : X0 := (.edge 12 (.edge 18 n106 (.color 4 n915 n915)) (.color 11 n915 n915))
def n1149 : X0 := (.color 20 (.witness 29) (.witness 98))
def n1153 : X0 := (.edge 14 n36 (.color 17 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93))))
def n1156 : X0 := (.color 18 n903 n1149)
def n1157 : X0 := (.color 18 n1149 n905)
def n1159 : X0 := (.edge 16 (.edge 17 n44 (.color 14 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.color 4 n1156 n1157))
def n1165 : X0 := (.edge 16 (.edge 17 n44 (.color 5 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.color 13 n1156 n1157))
def n1176 : X0 := (.color 8 (.witness 77) (.witness 50))
def n1177 : X0 := (.color 7 n386 n1176)
def n1178 : X0 := (.color 7 n1176 n389)
def n1182 : X0 := (.edge 18 (.edge 12 n106 (.color 5 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.edge 4 (.edge 5 n484 (.color 0 n1177 n1178)) n794))
def n1185 : X0 := (.color 7 (.witness 85) (.witness 42))
def n1189 : X0 := (.edge 19 n129 (.edge 4 (.edge 5 n484 (.color 0 n1185 n1185)) (.color 0 (.color 7 n440 n842) (.color 7 n842 n441))))
def n1191 : X0 := (.color 4 (.witness 70) (.witness 57))
def n1192 : X0 := (.color 0 n1191 n1191)
def n1198 : X0 := (.color 8 (.witness 45) (.witness 82))
def n1203 : X0 := (.edge 19 (.edge 12 n77 (.color 4 n1156 n1157)) (.edge 4 (.edge 5 n484 n555) (.color 0 (.color 7 n429 n1198) (.color 7 n1198 n432))))
def n1208 : X0 := (.edge 5 n484 (.color 8 (.color 12 n233 n605) (.color 12 n605 n232)))
def n1213 : X0 := (.color 7 (.witness 53) (.witness 74))
def n1215 : X0 := (.edge 12 (.edge 14 n77 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 0 n1213 n1213))
def n1218 : X0 := (.witness 88)
def n1219 : X0 := (.color 5 (.witness 38) (.witness 89))
def n1221 : X0 := (.witness 39)
def n1223 : X0 := (.color 0 (.color 4 (.witness 88) (.color 5 (.witness 38) (.witness 89))) (.color 4 (.color 5 (.witness 38) (.witness 89)) (.witness 39)))
def n1232 : X0 := (.edge 14 (.edge 17 n306 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7)))) n1192)
def n1234 : X0 := (.color 11 (.witness 98) (.witness 29))
def n1239 : X0 := (.color 12 (.witness 98) (.witness 29))
def n1243 : X0 := (.edge 10 (.edge 17 n305 (.edge 19 n76 (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.color 6 n1132 n1133))) (.edge 13 (.edge 11 (.edge 16 n331 n1140) (.color 12 n915 n915)) (.witness 38)))))) (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.edge 20 (.edge 4 (.edge 5 n484 (.edge 13 n1153 n1159)) (.edge 13 (.edge 14 n36 n1165) (.color 16 n1156 n1157))) n591))) (.edge 20 (.edge 13 (.edge 14 n36 (.edge 16 (.edge 11 n331 (.edge 17 n44 n1182)) (.edge 18 (.edge 12 n106 n1189) n1192))) (.edge 17 (.edge 16 n44 (.edge 14 (.edge 11 n306 n1203) (.color 4 n697 n698))) (.edge 19 (.edge 18 n129 (.edge 4 n1208 n1215)) n1223))) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 (.edge 18 n106 n1232) n1234)) (.color 11 n1034 n1035)) n1239))))
def n1247 : X0 := (.triangle 17)
def n1251 : X0 := (.color 12 (.witness 105) (.color 14 (.witness 18) (.witness 109)))
def n1252 : X0 := (.color 12 (.color 14 (.witness 18) (.witness 109)) (.witness 22))
def n1259 : X0 := (.edge 13 (.edge 18 n106 (.color 3 n789 n789)) (.color 11 n789 n789))
def n1267 : X0 := (.color 19 (.witness 45) (.witness 82))
def n1269 : X0 := (.edge 14 n77 (.color 17 n1267 n1267))
def n1272 : X0 := (.color 18 n903 n1267)
def n1273 : X0 := (.color 18 n1267 n905)
def n1275 : X0 := (.edge 15 (.edge 17 n83 (.color 14 n1267 n1267)) (.color 3 n1272 n1273))
def n1281 : X0 := (.edge 15 (.edge 17 n83 (.color 5 n1267 n1267)) (.color 12 n1272 n1273))
def n1290 : X0 := (.color 9 (.witness 77) (.witness 50))
def n1296 : X0 := (.edge 18 (.edge 13 n106 (.color 5 n1267 n1267)) (.edge 3 (.edge 5 n295 (.color 0 (.color 7 n386 n1290) (.color 7 n1290 n389))) n794))
def n1299 : X0 := (.color 7 (.witness 101) (.witness 26))
def n1302 : X0 := (.color 9 (.witness 25) (.witness 102))
def n1307 : X0 := (.edge 20 n129 (.edge 3 (.edge 5 n295 (.color 0 n1299 n1299)) (.color 0 (.color 7 n577 n1302) (.color 7 n1302 n578))))
def n1309 : X0 := (.color 3 (.witness 70) (.witness 57))
def n1310 : X0 := (.color 0 n1309 n1309)
def n1316 : X0 := (.color 9 (.witness 29) (.witness 98))
def n1321 : X0 := (.edge 20 (.edge 13 n36 (.color 3 n1272 n1273)) (.edge 3 (.edge 5 n295 n414) (.color 0 (.color 7 n567 n1316) (.color 7 n1316 n570))))
def n1326 : X0 := (.edge 5 n295 (.color 9 n800 n801))
def n1331 : X0 := (.edge 13 (.edge 14 n36 (.color 7 (.color 11 n29 n657) (.color 11 n657 n24))) (.color 0 n1213 n1213))
def n1334 : X0 := (.witness 104)
def n1335 : X0 := (.color 5 (.witness 22) (.witness 105))
def n1337 : X0 := (.witness 23)
def n1339 : X0 := (.color 0 (.color 3 n1334 n1335) (.color 3 n1335 n1337))
def n1345 : X0 := (.edge 14 (.edge 17 n306 (.edge 20 n36 (.color 0 (.witness 120) (.witness 7)))) n1310)
def n1347 : X0 := (.color 11 (.witness 82) (.witness 45))
def n1352 : X0 := (.color 13 (.witness 82) (.witness 45))
def n1357 : X0 := (.edge 10 (.edge 17 n305 (.edge 20 n35 (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 13 n1247 (.color 6 n1251 n1252))) (.edge 12 (.edge 11 (.edge 15 n486 n1259) n789) (.witness 22)))))) (.edge 6 (.edge 11 n1102 (.edge 13 n1247 (.edge 19 (.edge 3 (.edge 5 n295 (.edge 12 n1269 n1275)) (.edge 12 (.edge 14 n77 n1281) (.color 15 n1272 n1273))) n459))) (.edge 19 (.edge 12 (.edge 14 n77 (.edge 15 (.edge 11 n486 (.edge 17 n83 n1296)) (.edge 18 (.edge 13 n106 n1307) n1310))) (.edge 17 (.edge 15 n83 (.edge 14 (.edge 11 n306 n1321) (.color 3 n669 n670))) (.edge 20 (.edge 18 n129 (.edge 3 n1326 n1331)) n1339))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 18 n106 n1345) n1347)) (.color 11 (.color 13 n456 n457) (.color 13 n457 n459))) (.color 12 n1352 n1352)))))
def n1360 : X0 := (.triangle 18)
def n1361 : X0 := (.color 18 (.witness 77) (.witness 50))
def n1363 : X0 := (.edge 13 n106 (.color 16 n1361 n1361))
def n1367 : X0 := (.edge 15 (.edge 16 n110 (.color 13 n1361 n1361)) (.color 3 n1361 n1361))
def n1373 : X0 := (.edge 15 (.edge 16 n110 (.color 4 n1361 n1361)) (.color 12 n1361 n1361))
def n1382 : X0 := (.color 10 (.witness 45) (.witness 82))
def n1388 : X0 := (.edge 19 (.edge 14 n77 (.color 4 n1361 n1361)) (.edge 3 (.edge 4 n9 (.color 0 (.color 7 n429 n1382) (.color 7 n1382 n432))) n555))
def n1393 : X0 := (.edge 20 n129 (.edge 3 (.edge 4 n9 (.color 0 n1299 n1299)) (.color 0 (.color 7 n577 n999) (.color 7 n999 n578))))
def n1395 : X0 := (.color 3 (.witness 38) (.witness 89))
def n1402 : X0 := (.color 10 (.witness 29) (.witness 98))
def n1407 : X0 := (.edge 20 (.edge 14 n36 (.color 3 n1361 n1361)) (.edge 3 (.edge 4 n9 n414) (.color 0 (.color 7 n567 n1402) (.color 7 n1402 n570))))
def n1412 : X0 := (.edge 4 n9 (.color 13 (.color 18 n233 n468) (.color 18 n468 n232)))
def n1416 : X0 := (.color 7 (.color 11 (.witness 81) n548) (.color 11 n548 (.witness 46)))
def n1417 : X0 := (.edge 13 (.edge 14 n36 (.color 0 n1185 n1185)) n1416)
def n1420 : X0 := (.color 4 (.witness 22) (.witness 105))
def n1430 : X0 := (.edge 14 (.edge 19 n77 (.edge 20 n36 (.color 0 (.witness 120) (.witness 7)))) (.color 0 (.color 7 n243 n242) (.color 7 n243 n242)))
def n1437 : X0 := (.color 14 (.witness 50) (.witness 77))
def n1438 : X0 := (.color 13 n233 n1437)
def n1439 : X0 := (.color 13 n1437 n232)
def n1444 : X0 := (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 14 n1360 (.edge 18 (.edge 3 (.edge 4 n9 (.edge 12 n1363 n1367)) (.edge 12 (.edge 13 n106 n1373) (.color 15 n1361 n1361))) (.witness 50)))) (.edge 18 (.edge 12 (.edge 13 n106 (.edge 15 (.edge 11 n486 (.edge 16 n110 n1388)) (.edge 19 (.edge 14 n77 n1393) (.color 0 n1395 n1395)))) (.edge 16 (.edge 15 n110 (.edge 13 (.edge 11 n331 n1407) (.color 3 n421 n421))) (.edge 20 (.edge 19 n129 (.edge 3 n1412 n1417)) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 16 n331 n1430) (.color 11 n558 n558))) (.color 11 n417 n417)) (.color 12 n1438 n1439)))))
def n1446 : X0 := (.color 11 (.witness 114) (.witness 13))
def n1448 : X0 := (.edge 20 n36 (.color 7 n1446 n1446))
def n1453 : X0 := (.edge 3 (.edge 19 n295 (.edge 4 (.edge 20 n484 n1446) n1310)) n1192)
def n1454 : X0 := (.witness 56)
def n1455 : X0 := (.witness 71)
def n1456 : X0 := (.color 0 (.witness 56) (.witness 71))
def n1463 : X0 := (.edge 3 (.edge 18 n9 (.edge 5 (.edge 20 n484 n1446) (.color 0 n1395 n1395))) n1223)
def n1464 : X0 := (.color 0 (.witness 88) (.witness 39))
def n1469 : X0 := (.color 11 (.witness 50) (.witness 77))
def n1472 : X0 := (.edge 18 (.edge 3 n9 (.color 17 (.color 19 (.witness 38) n599) (.color 19 n599 (.witness 89)))) (.edge 16 (.edge 17 n44 n1469) n1456))
def n1476 : X0 := (.edge 18 n129 (.edge 3 (.edge 5 n295 (.edge 16 (.edge 17 n44 n1469) n1456)) n687))
def n1478 : X0 := (.edge 16 (.edge 17 n44 n1464) n1347)
def n1481 : X0 := (.edge 18 n9 n357)
def n1482 : X0 := (.color 0 n357 n357)
def n1494 : X0 := (.edge 4 n9 (.edge 19 (.edge 5 n295 (.color 3 n421 n421)) n1464))
def n1496 : X0 := (.edge 20 (.edge 19 n129 n1223) n1234)
def n1499 : X0 := (.edge 19 n295 n619)
def n1500 : X0 := (.color 4 (.witness 72) n619)
def n1501 : X0 := (.color 4 n619 (.witness 55))
def n1502 : X0 := (.color 0 n1500 n1501)
def n1509 : X0 := (.edge 5 n484 (.color 4 n421 n421))
def n1514 : X0 := (.edge 19 (.edge 18 n129 (.color 0 (.color 3 (.witness 72) n619) (.color 3 n619 (.witness 55)))) n1347)
def n1519 : X0 := (.edge 18 n9 (.edge 5 (.edge 19 n295 n1446) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))
def n1521 : X0 := (.color 0 (.witness 104) (.witness 23))
def n1525 : X0 := (.edge 4 n9 (.color 17 n464 n464))
def n1527 : X0 := (.edge 15 (.edge 17 n83 n1469) n1456)
def n1531 : X0 := (.edge 4 (.edge 5 n484 n1527) n657)
def n1533 : X0 := (.edge 17 n83 n1521)
def n1545 : X0 := (.edge 6 n1102 (.edge 12 (.edge 15 (.triangle 25) (.edge 13 (.edge 18 n106 (.edge 16 (.triangle 26) (.edge 14 (.edge 19 n77 n1448) (.edge 5 n1453 n1456)))) (.edge 14 (.edge 19 n77 (.edge 17 n306 (.edge 4 n1463 n1464))) (.edge 20 (.edge 4 (.edge 5 n484 n1472) (.edge 19 n1476 n1478)) (.edge 3 (.edge 4 n1481 n1482) (.witness 25)))))) (.edge 16 (.edge 13 (.triangle 26) (.edge 17 (.edge 20 (.triangle 33) (.edge 14 n306 (.edge 15 n356 n357))) (.edge 18 (.edge 15 (.triangle 31) (.edge 3 n1494 n1496)) (.edge 5 (.edge 3 n1499 n1502) (.witness 54))))) (.edge 14 (.edge 17 n306 (.edge 20 (.edge 13 (.triangle 30) (.edge 4 n1509 n1514)) (.edge 3 (.edge 4 n1519 n1339) n1521))) (.edge 19 (.edge 3 (.edge 5 n295 (.edge 18 n1525 n1527)) (.edge 20 (.edge 18 n129 n1531) (.edge 15 n1533 n1234))) (.edge 4 (.edge 3 (.edge 18 n9 n507) (.color 0 n507 n507)) (.witness 41)))))))
def n1555 : X0 := (.edge 14 n77 (.edge 15 (.edge 16 n110 (.color 7 (.color 15 n165 (.color 17 (.witness 18) (.witness 109))) (.color 15 (.color 17 (.witness 18) (.witness 109)) n164))) (.color 0 (.color 6 (.witness 24) n1299) (.color 6 n1299 (.witness 103)))))
def n1557 : X0 := (.color 6 (.witness 105) (.witness 22))
def n1558 : X0 := (.color 0 n1557 n1557)
def n1560 : X0 := (.edge 16 n110 (.edge 17 n83 n1558))
def n1565 : X0 := (.color 6 (.witness 25) (.witness 102))
def n1566 : X0 := (.color 0 n1565 n1565)
def n1570 : X0 := (.color 15 (.witness 98) (.witness 29))
def n1583 : X0 := (.edge 14 n36 (.edge 16 (.edge 15 n110 (.color 7 (.color 16 (.witness 85) (.color 17 (.witness 34) (.witness 93))) (.color 16 (.color 17 (.witness 34) (.witness 93)) (.witness 42)))) (.color 0 (.color 6 n182 n1185) (.color 6 n1185 n185))))
def n1585 : X0 := (.color 6 (.witness 89) (.witness 38))
def n1588 : X0 := (.edge 15 n110 (.edge 17 n44 (.color 0 n1585 n1585)))
def n1598 : X0 := (.color 3 (.witness 98) (.witness 29))
def n1599 : X0 := (.color 0 n1598 n1598)
def n1602 : X0 := (.color 6 n1352 n1352)
def n1605 : X0 := (.color 16 (.witness 82) (.witness 45))
def n1616 : X0 := (.edge 13 n36 (.edge 17 (.edge 15 n83 (.color 7 (.color 16 n903 n905) (.color 16 n903 n905))) (.color 0 (.color 6 (.witness 72) n1213) (.color 6 n1213 (.witness 55)))))
def n1618 : X0 := (.color 6 (.witness 57) (.witness 70))
def n1619 : X0 := (.color 0 n1618 n1618)
def n1621 : X0 := (.edge 15 n83 (.edge 16 n44 n1619))
def n1636 : X0 := (.color 17 (.witness 50) (.witness 77))
def n1639 : X0 := (.color 20 (.witness 13) (.witness 114))
def n1650 : X0 := (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 (.edge 4 n9 (.edge 5 n295 (.edge 12 (.edge 13 n106 n1555) (.edge 15 n1560 n154)))) (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 15 n163 n1566))) n1570))) (.edge 4 (.edge 3 n9 (.edge 20 (.edge 5 n484 (.edge 13 (.edge 12 n106 n1583) (.edge 16 n1588 n199))) (.color 12 (.color 15 (.witness 98) (.color 18 n365 n364)) (.color 15 (.color 18 n365 n364) (.witness 29))))) (.edge 13 (.edge 12 n106 (.edge 16 (.edge 15 n110 (.edge 20 n215 n1599)) n1602)) n1605))) (.edge 19 (.edge 5 (.edge 3 n295 (.edge 20 (.edge 4 n484 (.edge 14 (.edge 12 n77 n1616) (.edge 17 n1621 n250))) (.color 12 (.color 15 (.witness 98) (.color 19 n365 n364)) (.color 15 (.color 19 n365 n364) (.witness 29))))) (.edge 14 (.edge 12 n77 (.edge 17 (.edge 15 n83 (.edge 20 n264 n1599)) (.color 6 (.color 13 n233 n1437) (.color 13 n1437 n232)))) n1636)) (.edge 20 (.edge 4 (.edge 5 n484 (.color 14 (.color 17 (.witness 50) n1639) (.color 17 n1639 (.witness 77)))) (.color 13 (.color 16 n456 n1639) (.color 16 n1639 n459))) n365)))
def n1659 : X0 := (.color 11 n364 (.color 17 (.witness 5) (.witness 122)))
def n1660 : X0 := (.color 11 (.color 17 (.witness 5) (.witness 122)) n365)
def n1665 : X0 := (.edge 16 n331 n1446)
def n1666 : X0 := (.color 6 n1446 n1446)
def n1674 : X0 := (.color 14 (.witness 58) (.witness 69))
def n1675 : X0 := (.edge 17 n306 n1674)
def n1677 : X0 := (.color 13 (.witness 65) n1674)
def n1678 : X0 := (.color 13 n1674 n13)
def n1680 : X0 := (.edge 12 (.edge 19 n77 n1674) (.color 6 n1677 n1678))
def n1686 : X0 := (.edge 12 (.edge 19 n77 (.color 10 n1674 n1674)) (.color 11 n1677 n1678))
def n1695 : X0 := (.color 4 (.witness 90) (.witness 37))
def n1701 : X0 := (.edge 13 (.edge 16 n331 (.color 10 n1674 n1674)) (.edge 6 (.edge 10 n1360 (.color 0 (.color 3 (.witness 36) n1695) (.color 3 n1695 (.witness 91)))) (.color 0 n1395 n1395)))
def n1704 : X0 := (.color 3 (.witness 106) (.witness 21))
def n1708 : X0 := (.edge 20 n36 (.edge 6 (.edge 10 n1360 (.color 0 n1704 n1704)) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))
def n1710 : X0 := (.color 6 (.witness 73) (.witness 54))
def n1711 : X0 := (.color 0 n1710 n1710)
def n1724 : X0 := (.edge 20 (.edge 13 n36 (.edge 16 n44 (.color 0 (.color 6 (.witness 65) n13) (.color 6 (.witness 65) n13)))) (.edge 6 (.edge 10 n1360 n1599) (.color 0 (.color 3 n567 n568) (.color 3 n568 n570))))
def n1729 : X0 := (.edge 10 n1360 (.color 4 (.color 16 n456 n1639) (.color 16 n1639 n459)))
def n1732 : X0 := (.edge 16 (.edge 17 n44 n558) (.color 0 n430 n430))
def n1735 : X0 := (.witness 112)
def n1736 : X0 := (.color 10 n365 n364)
def n1738 : X0 := (.witness 15)
def n1740 : X0 := (.color 0 (.color 6 n1735 n1736) (.color 6 n1736 n1738))
def n1744 : X0 := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) n1711)
def n1746 : X0 := (.color 15 (.witness 69) (.witness 58))
def n1750 : X0 := (.color 16 (.witness 69) (.witness 58))
def n1759 : X0 := (.edge 5 (.edge 19 n295 (.edge 20 n484 (.edge 10 n10 (.edge 2 (.edge 15 n5 (.edge 16 n8 (.color 2 n1659 n1660))) (.edge 11 (.edge 12 (.edge 15 n486 n1446) (.edge 13 n1665 n1666)) n365))))) (.edge 2 (.edge 15 n5 (.edge 16 n8 (.edge 14 (.edge 6 (.edge 10 n1360 (.edge 11 n1675 n1680)) (.edge 11 (.edge 17 n306 n1686) (.color 12 n1677 n1678))) (.witness 58)))) (.edge 14 (.edge 11 (.edge 17 n306 (.edge 12 (.edge 15 n486 (.edge 19 n77 n1701)) (.edge 13 (.edge 16 n331 n1708) n1711))) (.edge 19 (.edge 12 n77 (.edge 17 (.edge 15 n83 n1724) (.color 6 n1438 n1439))) (.edge 20 (.edge 13 n36 (.edge 6 n1729 n1732)) (.color 0 (.color 6 n1735 n1736) (.color 6 n1736 n1738))))) (.edge 11 (.edge 15 (.edge 12 n486 (.edge 16 (.edge 13 n331 n1744) (.color 11 n1746 n1746))) (.color 11 n1750 n1750)) (.color 15 (.color 16 (.witness 69) n1636) (.color 16 n1636 (.witness 58)))))))
def n1762 : X0 := (.color 13 (.witness 90) (.witness 37))
def n1763 : X0 := (.edge 16 n331 n1762)
def n1766 : X0 := (.edge 12 (.edge 18 n106 n1762) (.color 6 n1762 n1762))
def n1772 : X0 := (.edge 12 (.edge 18 n106 (.color 9 n1762 n1762)) (.color 11 n1762 n1762))
def n1781 : X0 := (.color 5 (.witness 58) (.witness 69))
def n1787 : X0 := (.edge 14 (.edge 17 n306 (.color 9 n1762 n1762)) (.edge 6 (.edge 9 n1247 (.color 0 (.color 3 (.witness 68) n1781) (.color 3 n1781 (.witness 59)))) n1310))
def n1792 : X0 := (.edge 20 n36 (.edge 6 (.edge 9 n1247 (.color 0 n1704 n1704)) n1339))
def n1794 : X0 := (.color 6 (.witness 41) (.witness 86))
def n1808 : X0 := (.edge 20 (.edge 14 n36 (.edge 17 n44 (.color 0 (.color 6 (.witness 33) (.witness 94)) (.color 6 (.witness 33) (.witness 94))))) (.edge 6 (.edge 9 n1247 n1599) (.color 0 (.color 3 n567 n676) (.color 3 n676 n570))))
def n1812 : X0 := (.edge 9 n1247 (.color 13 (.color 16 n456 n1639) (.color 16 n1639 n459)))
def n1815 : X0 := (.edge 16 (.edge 17 n44 (.color 0 n387 n387)) n821)
def n1818 : X0 := (.color 9 (.witness 13) (.witness 114))
def n1826 : X0 := (.color 3 (.witness 74) (.witness 53))
def n1828 : X0 := (.edge 17 (.edge 14 n306 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n1826 n1826))
def n1830 : X0 := (.color 6 n1347 n1347)
def n1833 : X0 := (.color 17 (.witness 37) (.witness 90))
def n1842 : X0 := (.edge 10 n10 (.edge 2 (.edge 15 n5 (.edge 17 n12 (.edge 13 (.edge 6 (.edge 9 n1247 (.edge 11 n1763 n1766)) (.edge 11 (.edge 16 n331 n1772) (.color 12 n1762 n1762))) (.witness 37)))) (.edge 13 (.edge 11 (.edge 16 n331 (.edge 12 (.edge 15 n486 (.edge 18 n106 n1787)) (.edge 14 (.edge 17 n306 n1792) (.color 0 n1794 n1794)))) (.edge 18 (.edge 12 n106 (.edge 16 (.edge 15 n110 n1808) n1602)) (.edge 20 (.edge 14 n36 (.edge 6 n1812 n1815)) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738))))) (.edge 11 (.edge 15 (.edge 12 n486 (.edge 16 (.edge 18 n110 n1828) n1830)) (.color 11 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.color 15 n1605 n1605)))))
def n1844 : X0 := (.color 15 (.witness 101) (.witness 26))
def n1846 : X0 := (.edge 20 n44 (.color 3 n1844 n1844))
def n1852 : X0 := (.edge 6 (.edge 14 n1360 (.edge 9 (.edge 20 n35 (.color 11 n1844 n1844)) n1711)) (.color 0 n749 n749))
def n1859 : X0 := (.edge 6 (.edge 13 n1247 (.edge 10 (.edge 20 n35 (.color 11 n1844 n1844)) (.color 0 n1794 n1794))) n849)
def n1866 : X0 := (.edge 13 (.edge 6 n1247 (.color 14 (.color 19 n178 n468) (.color 19 n468 n175))) (.edge 18 (.edge 19 n129 n1830) n399))
def n1870 : X0 := (.edge 13 n36 (.edge 6 (.edge 10 n1360 (.edge 18 (.edge 19 n129 n1830) n399)) n421))
def n1872 : X0 := (.color 6 n1469 n1469)
def n1873 : X0 := (.edge 18 (.edge 19 n129 n442) n1872)
def n1876 : X0 := (.edge 13 n1247 n1557)
def n1883 : X0 := (.edge 13 n106 (.color 6 n1251 n1252))
def n1889 : X0 := (.edge 9 n1247 (.edge 14 (.edge 10 n1360 n1602) n442))
def n1891 : X0 := (.edge 20 (.edge 14 n36 n849) n171)
def n1894 : X0 := (.edge 14 n1360 n1382)
def n1897 : X0 := (.color 0 (.color 9 n429 n1382) (.color 9 n1382 n432))
def n1904 : X0 := (.edge 10 n35 (.color 9 n1352 n1352))
def n1909 : X0 := (.edge 14 (.edge 13 n36 (.color 0 (.color 6 n429 n1382) (.color 6 n1382 n432))) n1746)
def n1914 : X0 := (.edge 13 n1247 (.edge 10 (.edge 14 n1360 n1844) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738))))
def n1916 : X0 := (.color 0 (.witness 112) (.witness 15))
def n1920 : X0 := (.edge 9 n1247 n1437)
def n1921 : X0 := (.color 15 (.witness 37) (.witness 90))
def n1923 : X0 := (.edge 12 (.edge 19 n77 n1921) n399)
def n1927 : X0 := (.edge 9 (.edge 10 n35 n1923) n558)
def n1929 : X0 := (.edge 19 n77 n1916)
def n1941 : X0 := (.edge 2 n5 (.edge 11 (.edge 12 n486 (.edge 16 (.edge 13 n331 (.edge 18 n110 (.edge 17 (.edge 14 n306 n1846) (.edge 10 n1852 n399)))) (.edge 17 (.edge 14 n306 (.edge 19 n83 (.edge 9 n1859 n442))) (.edge 20 (.edge 9 (.edge 10 n35 n1866) (.edge 14 n1870 n1873)) (.edge 6 (.edge 9 n1876 n1558) (.witness 22)))))) (.edge 18 (.edge 16 n110 (.edge 19 (.edge 20 n129 (.edge 17 n83 (.edge 12 n1883 n1557))) (.edge 13 (.edge 12 n106 (.edge 6 n1889 n1891)) (.edge 10 (.edge 6 n1894 n1897) n459)))) (.edge 17 (.edge 19 n83 (.edge 20 (.edge 16 n44 (.edge 9 n1904 n1909)) (.edge 6 (.edge 9 n1914 n1740) n1916))) (.edge 14 (.edge 6 (.edge 10 n1360 (.edge 13 n1920 n1923)) (.edge 20 (.edge 13 n36 n1927) (.edge 12 n1929 n171))) (.edge 9 (.edge 6 (.edge 13 n1247 n1290) (.color 0 n1290 n1290)) (.witness 50)))))))
def n1951 : X0 := (.edge 17 n306 (.edge 12 (.edge 18 n106 (.color 3 (.color 12 (.witness 106) (.color 19 (.witness 5) (.witness 122))) (.color 12 (.color 19 (.witness 5) (.witness 122)) (.witness 21)))) (.color 0 (.color 2 (.witness 20) n1704) (.color 2 n1704 (.witness 107)))))
def n1953 : X0 := (.color 2 (.witness 114) (.witness 13))
def n1954 : X0 := (.color 0 n1953 n1953)
def n1956 : X0 := (.edge 18 n106 (.edge 19 n77 n1954))
def n1961 : X0 := (.edge 18 n106 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7))))
def n1962 : X0 := (.color 2 (.witness 22) (.witness 105))
def n1963 : X0 := (.color 0 n1962 n1962)
def n1975 : X0 := (.edge 17 n44 (.edge 18 (.edge 12 n106 (.color 3 n28 n30)) (.color 0 (.color 2 n386 n387) (.color 2 n387 n389))))
def n1977 : X0 := (.color 0 n183 n183)
def n1979 : X0 := (.edge 12 n106 (.edge 19 n129 n1977))
def n1983 : X0 := (.color 13 (.witness 26) (.witness 101))
def n1989 : X0 := (.color 6 (.witness 97) (.witness 30))
def n1990 : X0 := (.color 0 n1989 n1989)
def n1996 : X0 := (.color 18 (.witness 69) (.witness 58))
def n2006 : X0 := (.edge 16 n44 (.edge 19 (.edge 12 n77 (.color 3 n426 n426)) (.color 0 (.color 2 n429 n430) (.color 2 n430 n432))))
def n2009 : X0 := (.edge 18 n129 (.color 0 n234 n234))
def n2010 : X0 := (.edge 12 n77 n2009)
def n2014 : X0 := (.color 14 (.witness 26) (.witness 101))
def n2015 : X0 := (.color 12 n38 n2014)
def n2016 : X0 := (.color 12 n2014 n37)
def n2025 : X0 := (.color 19 (.witness 37) (.witness 90))
def n2029 : X0 := (.color 20 (.witness 26) (.witness 101))
def n2034 : X0 := (.color 18 n243 n2029)
def n2035 : X0 := (.color 18 n2029 n242)
def n2036 : X0 := (.color 16 n2034 n2035)
def n2040 : X0 := (.edge 13 (.edge 14 (.edge 20 n36 (.edge 6 (.edge 9 n1247 (.edge 10 n1360 (.edge 11 (.edge 16 n331 n1951) (.edge 12 n1956 n154)))) (.edge 11 (.edge 16 n331 (.edge 17 n306 (.edge 12 n1961 n1963))) n1091))) (.edge 9 (.edge 6 n1247 (.edge 20 (.edge 10 n35 (.edge 16 (.edge 11 n331 n1975) (.edge 18 n1979 n1456))) (.color 11 (.color 12 n38 n1983) (.color 12 n1983 n37)))) (.edge 16 (.edge 11 n331 (.edge 18 (.edge 12 n106 (.edge 20 n691 n1990)) (.color 2 n1750 n1750))) (.color 13 n1996 n1996)))) (.edge 14 (.edge 10 (.edge 6 n1360 (.edge 20 (.edge 9 n35 (.edge 17 (.edge 11 n306 n2006) (.edge 19 n2010 n1464))) (.color 11 n2015 n2016))) (.edge 17 (.edge 11 n306 (.edge 19 (.edge 12 n77 (.edge 20 n589 n1990)) (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459)))) (.color 14 n2025 n2025))) (.edge 20 (.edge 9 (.edge 10 n35 (.color 17 (.color 19 (.witness 37) n2029) (.color 19 n2029 (.witness 90)))) n2036) n164)))
def n2048 : X0 := (.color 15 n165 (.color 19 (.witness 10) (.witness 117)))
def n2049 : X0 := (.color 15 (.color 19 (.witness 10) (.witness 117)) n164)
def n2055 : X0 := (.edge 18 n110 (.color 12 n1844 n1844))
def n2056 : X0 := (.color 2 n1844 n1844)
def n2065 : X0 := (.edge 13 (.edge 16 n331 (.color 2 n725 n725)) n725)
def n2071 : X0 := (.color 9 (.witness 69) (.witness 58))
def n2074 : X0 := (.edge 18 n106 (.edge 14 (.edge 17 n306 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7)))) (.color 0 n2071 n2071)))
def n2079 : X0 := (.color 10 (.witness 53) (.witness 74))
def n2080 : X0 := (.color 9 (.witness 72) n2079)
def n2081 : X0 := (.color 9 n2079 (.witness 55))
def n2084 : X0 := (.edge 18 n110 (.edge 17 (.edge 14 n306 n1844) (.color 0 n2080 n2081)))
def n2087 : X0 := (.color 9 (.witness 85) (.witness 42))
def n2090 : X0 := (.edge 15 (.edge 19 n83 (.color 0 n2087 n2087)) n1081)
def n2097 : X0 := (.edge 16 n110 (.edge 19 (.edge 14 n77 n2056) n858))
def n2105 : X0 := (.edge 5 n10 (.edge 6 (.edge 13 (.triangle 17) (.edge 14 (.triangle 18) (.edge 8 (.edge 12 (.triangle 16) (.edge 18 n105 (.color 8 n2048 n2049))) (.edge 15 (.edge 11 (.edge 12 n486 n1844) (.edge 16 n2055 n2056)) (.witness 26))))) (.edge 8 (.edge 18 n105 (.edge 19 (.triangle 23) (.edge 11 (.edge 12 (.edge 15 n486 n2065) n725) (.witness 14)))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 16 n331 n2074) (.color 11 n2015 n2016))) (.edge 16 (.edge 13 n331 (.edge 15 n2084 n1081)) (.edge 17 (.edge 14 n306 n2090) n1521))) (.edge 12 (.edge 18 (.edge 13 n106 (.edge 15 n2097 n1091)) (.color 12 (.color 15 n38 n254) (.color 15 n254 n37))) n171)))))
def n2108 : X0 := (.edge 17 n44 (.edge 14 n36 n107))
def n2111 : X0 := (.color 0 (.color 2 n567 n676) (.color 2 n676 n570))
def n2120 : X0 := (.color 2 n171 n171)
def n2122 : X0 := (.edge 5 n12 (.edge 11 (.edge 14 n306 (.edge 15 (.edge 19 n83 (.color 0 n182 n185)) n1081)) n2120))
def n2127 : X0 := (.edge 11 (.edge 14 n306 (.color 15 n669 n670)) (.edge 15 (.edge 19 n83 n1352) (.color 0 n567 n570)))
def n2134 : X0 := (.edge 15 n486 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7))))
def n2135 : X0 := (.color 9 (.witness 21) (.witness 106))
def n2138 : X0 := (.color 0 (.color 8 n1334 n2135) (.color 8 n2135 n1337))
def n2147 : X0 := (.edge 19 n83 (.edge 2 (.edge 5 n12 (.color 0 (.color 8 n182 n2087) (.color 8 n2087 n185))) (.color 0 n842 n842)))
def n2150 : X0 := (.color 2 (.witness 70) (.witness 57))
def n2160 : X0 := (.edge 15 n83 (.edge 2 (.edge 5 n12 n217) (.color 0 (.color 8 n567 n1316) (.color 8 n1316 n570))))
def n2161 : X0 := (.color 13 (.witness 74) (.witness 53))
def n2164 : X0 := (.color 5 (.witness 14) (.witness 113))
def n2176 : X0 := (.edge 6 n1247 (.edge 18 (.edge 12 n106 (.edge 8 n105 (.edge 16 (.edge 11 n331 (.edge 15 n110 (.edge 20 n2108 n2111))) (.edge 20 (.edge 14 n36 (.edge 19 n129 n1977)) (.edge 17 (.edge 2 n2122 n2127) n1521))))) (.edge 11 (.edge 16 n331 (.edge 14 (.edge 17 n306 (.edge 20 n36 (.edge 12 n2134 n2138))) (.edge 15 (.edge 12 n486 (.edge 17 n2147 n781)) (.color 0 n2150 n2150)))) (.edge 14 (.edge 20 n36 (.edge 19 (.edge 12 n77 (.edge 17 n2160 n2161)) (.color 0 (.color 2 n1735 n2164) (.color 2 n2164 n1738)))) (.edge 17 (.edge 2 (.edge 5 n12 n275) (.color 15 (.color 16 n637 n275) (.color 16 n275 n639))) (.witness 49))))))
def n2178 : X0 := (.edge 11 n486 (.edge 14 n77 n161))
def n2181 : X0 := (.color 0 (.color 6 n1334 n2135) (.color 6 n2135 n1337))
def n2190 : X0 := (.edge 14 n306 (.edge 2 (.edge 5 n12 (.color 0 (.color 6 n182 n2087) (.color 6 n2087 n185))) (.color 0 n1794 n1794)))
def n2193 : X0 := (.color 2 (.color 11 n456 n1921) (.color 11 n1921 n459))
def n2196 : X0 := (.color 2 (.witness 82) (.witness 45))
def n2206 : X0 := (.edge 11 n306 (.edge 2 (.edge 5 n12 n1990) (.color 0 (.color 6 n567 n1316) (.color 6 n1316 n570))))
def n2207 : X0 := (.color 18 (.witness 74) (.witness 53))
def n2210 : X0 := (.color 5 (.witness 26) (.witness 101))
def n2223 : X0 := (.color 17 (.witness 53) (.witness 74))
def n2227 : X0 := (.color 8 (.witness 101) (.witness 26))
def n2228 : X0 := (.edge 20 n44 n2227)
def n2237 : X0 := (.edge 6 (.edge 8 (.edge 12 n1103 (.color 2 (.color 11 n903 n2223) (.color 11 n2223 n905))) (.color 0 (.color 6 n1454 n2071) (.color 6 n2071 n1455))) n1456)
def n2248 : X0 := (.edge 6 (.edge 8 (.edge 12 n1103 (.color 11 (.color 16 n903 n2223) (.color 16 n2223 n905))) n579) (.color 0 (.color 8 n577 n1302) (.color 8 n1302 n578)))
def n2260 : X0 := (.edge 5 n12 (.edge 6 (.edge 8 n1103 (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242))) (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))))
def n2264 : X0 := (.edge 6 (.edge 8 n1103 (.edge 16 (.edge 20 n44 n579) n1619)) n687)
def n2270 : X0 := (.color 6 (.witness 113) (.witness 14))
def n2276 : X0 := (.edge 8 (.edge 12 n1103 (.color 2 (.color 15 n903 n2223) (.color 15 n2223 n905))) n199)
def n2279 : X0 := (.color 0 (.color 8 (.witness 44) n857) (.color 8 n857 (.witness 83)))
def n2285 : X0 := (.edge 8 (.edge 12 n1103 (.color 15 (.color 16 n903 n2223) (.color 16 n2223 n905))) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738)))
def n2292 : X0 := (.color 12 (.witness 74) (.witness 53))
def n2298 : X0 := (.edge 18 (.edge 8 n105 (.edge 15 (.edge 16 n110 (.edge 19 (.edge 17 n83 (.edge 20 n129 (.edge 12 n2178 n2181))) (.edge 11 (.edge 12 n486 (.edge 17 n2190 n2193)) (.color 0 n2196 n2196)))) (.edge 19 (.edge 20 n129 (.edge 14 (.edge 12 n77 (.edge 17 n2206 n2207)) (.color 0 (.color 2 n577 n2210) (.color 2 n2210 n578)))) (.edge 17 (.edge 2 (.edge 5 n12 (.color 14 n1833 n1833)) (.color 11 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.witness 37))))) (.edge 17 (.edge 11 (.edge 14 n306 (.edge 15 (.edge 12 n486 (.edge 19 n83 (.color 5 n2223 n2223))) (.edge 2 (.edge 5 n12 (.edge 16 n2228 n2237)) (.edge 16 (.edge 20 n44 n2248) n1618)))) (.edge 19 (.edge 15 n83 (.edge 12 (.edge 14 n77 (.edge 2 n2260 n2264)) (.color 2 (.color 16 n903 n2223) (.color 16 n2223 n905)))) (.edge 2 (.edge 5 n12 (.edge 16 (.edge 20 n44 n2270) (.edge 6 n2276 n2279))) (.edge 16 (.edge 20 n44 (.edge 6 n2285 n1916)) n1198)))) (.edge 12 (.edge 6 (.edge 8 n1103 n2292) (.color 11 n2292 n2292)) (.witness 53))))
def n2305 : X0 := (.edge 12 n77 (.edge 15 n83 (.color 8 (.color 18 n903 n905) (.color 18 n903 n905))))
def n2308 : X0 := (.color 0 (.color 6 n429 n1198) (.color 6 n1198 n432))
def n2319 : X0 := (.color 6 (.color 12 n178 n1352) (.color 12 n1352 n175))
def n2321 : X0 := (.edge 8 n1103 (.edge 11 (.edge 15 n486 (.edge 13 (.edge 18 n106 (.color 0 (.witness 68) (.witness 59))) n1830)) n2319))
def n2329 : X0 := (.edge 11 (.edge 15 n486 (.color 8 (.color 12 n178 n702) (.color 12 n702 n175))) (.edge 13 (.edge 18 n106 n657) (.color 0 n429 n432)))
def n2337 : X0 := (.edge 13 n331 (.edge 18 n110 (.color 0 (.witness 116) (.witness 11))))
def n2338 : X0 := (.color 5 (.witness 42) (.witness 85))
def n2341 : X0 := (.color 0 (.color 4 n440 n2338) (.color 4 n2338 n441))
def n2345 : X0 := (.color 4 (.witness 68) n1781)
def n2346 : X0 := (.color 4 n1781 (.witness 59))
def n2350 : X0 := (.edge 18 n106 (.edge 6 (.edge 8 n1103 (.color 0 n2345 n2346)) n1192))
def n2351 : X0 := (.color 6 n1234 n1234)
def n2357 : X0 := (.color 4 (.witness 82) (.witness 45))
def n2360 : X0 := (.color 4 n429 n646)
def n2361 : X0 := (.color 4 n646 n432)
def n2364 : X0 := (.edge 13 n106 (.edge 6 (.edge 8 n1103 (.color 0 n2357 n2357)) (.color 0 n2360 n2361)))
def n2367 : X0 := (.color 8 n365 n364)
def n2379 : X0 := (.edge 2 n12 (.edge 20 (.edge 16 n44 (.edge 4 n484 (.edge 14 (.edge 11 n306 (.edge 13 n36 (.edge 19 n2305 n2308))) (.edge 19 (.edge 15 n83 (.edge 18 n129 n1619)) (.edge 12 (.edge 6 n2321 n2329) n442))))) (.edge 11 (.edge 14 n306 (.edge 15 (.edge 12 n486 (.edge 19 n83 (.edge 16 n2337 n2341))) (.edge 13 (.edge 16 n331 (.edge 12 n2350 n2351)) n1566))) (.edge 15 (.edge 19 n83 (.edge 18 (.edge 16 n110 (.edge 12 n2364 n1570)) (.color 0 (.color 6 n1735 n2367) (.color 6 n2367 n1738)))) (.edge 12 (.edge 6 (.edge 8 n1103 n1239) n1239) n591)))))
def n2381 : X0 := (.edge 11 n331 (.edge 15 n110 (.color 0 n211 n212)))
def n2384 : X0 := (.color 0 (.color 2 n440 n2338) (.color 2 n2338 n441))
def n2393 : X0 := (.edge 15 n486 (.edge 6 (.edge 8 n1103 (.color 0 (.color 2 (.witness 68) n1781) (.color 2 n1781 (.witness 59)))) (.color 0 n2150 n2150)))
def n2396 : X0 := (.color 6 (.color 11 n29 n2161) (.color 11 n2161 n24))
def n2409 : X0 := (.edge 11 n486 (.edge 6 (.edge 8 n1103 (.color 0 n2196 n2196)) (.color 0 (.color 2 n429 n646) (.color 2 n646 n432))))
def n2412 : X0 := (.color 8 (.color 15 (.witness 37) n2207) (.color 15 n2207 (.witness 90)))
def n2415 : X0 := (.color 8 (.witness 37) (.witness 90))
def n2424 : X0 := (.color 12 (.witness 106) (.witness 21))
def n2428 : X0 := (.edge 19 n77 n1695)
def n2434 : X0 := (.edge 2 (.edge 4 (.edge 16 n8 (.color 6 (.color 11 (.witness 17) n2424) (.color 11 n2424 (.witness 110)))) (.color 0 (.color 2 n577 n2210) (.color 2 n2210 n578))) n579)
def n2440 : X0 := (.edge 2 (.edge 4 (.edge 16 n8 (.color 11 n2424 n2424)) n1464) n1223)
def n2454 : X0 := (.edge 4 n8 (.edge 6 (.edge 8 n1103 (.color 12 (.color 18 n267 n2025) (.color 18 n2025 n270))) (.edge 14 (.edge 19 n77 n1464) (.color 0 n138 n138))))
def n2455 : X0 := (.color 6 n1239 n1239)
def n2463 : X0 := (.edge 4 (.edge 16 n8 (.color 6 n2424 n2424)) n250)
def n2465 : X0 := (.color 4 (.witness 76) (.color 5 (.witness 50) (.witness 77)))
def n2466 : X0 := (.color 4 (.color 5 (.witness 50) (.witness 77)) (.witness 51))
def n2467 : X0 := (.color 0 n2465 n2466)
def n2472 : X0 := (.edge 4 (.edge 16 n8 n2424) (.color 0 (.color 2 n1735 n2164) (.color 2 n2164 n1738)))
def n2479 : X0 := (.color 16 (.witness 21) (.witness 106))
def n2488 : X0 := (.edge 20 (.edge 4 n484 (.edge 13 (.edge 14 n36 (.edge 18 (.edge 12 n106 (.edge 19 n129 (.edge 16 n2381 n2384))) (.edge 11 (.edge 16 n331 (.edge 12 n2393 n2396)) (.color 0 (.color 6 n29 n24) (.color 6 n29 n24))))) (.edge 18 (.edge 19 n129 (.edge 15 (.edge 16 n110 (.edge 12 n2409 n2412)) (.color 0 (.color 6 n1218 n2415) (.color 6 n2415 n1221)))) (.edge 12 (.edge 6 (.edge 8 n1103 n2292) (.color 11 n2292 n2292)) (.witness 53))))) (.edge 12 (.edge 11 (.edge 15 n486 (.edge 13 (.edge 16 n331 (.edge 18 n106 (.color 8 n2424 n2424))) (.edge 6 (.edge 8 n1103 (.edge 14 n2428 n2434)) (.edge 14 (.edge 19 n77 n2440) n138)))) (.edge 18 (.edge 13 n106 (.edge 16 (.edge 15 n110 (.edge 2 n2454 n2455)) (.color 6 n2424 n2424))) (.edge 6 (.edge 8 n1103 (.edge 14 (.edge 19 n77 n1953) (.edge 2 n2463 n2467))) (.edge 14 (.edge 19 n77 (.edge 2 n2472 n1916)) n534)))) (.edge 16 (.edge 2 (.edge 4 n8 (.color 13 n2479 n2479)) (.color 11 (.color 15 n590 n2479) (.color 15 n2479 n591))) (.witness 21))))
def n2496 : X0 := (.edge 6 (.edge 8 n1103 (.color 0 (.color 6 (.witness 120) (.color 10 (.witness 5) (.witness 122))) (.color 6 (.color 10 (.witness 5) (.witness 122)) (.witness 7)))) (.color 0 (.witness 120) (.witness 7)))
def n2502 : X0 := (.color 0 (.color 2 (.witness 36) n1695) (.color 2 n1695 (.witness 91)))
def n2505 : X0 := (.color 2 (.witness 38) (.witness 89))
def n2518 : X0 := (.edge 4 n8 (.edge 15 (.edge 18 n110 (.edge 17 (.edge 20 n44 (.color 0 (.witness 12) (.witness 115))) (.color 6 n2292 n2292))) (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459))))
def n2523 : X0 := (.edge 15 (.edge 18 n110 (.color 4 (.color 16 n456 n1639) (.color 16 n1639 n459))) (.edge 17 (.edge 20 n44 n2455) (.color 0 (.witness 36) (.witness 91))))
def n2529 : X0 := (.color 4 (.witness 14) (.witness 113))
def n2541 : X0 := (.edge 19 n77 (.edge 11 (.edge 15 n486 (.edge 17 n306 (.edge 13 (.edge 16 n331 (.edge 18 n106 (.edge 20 n36 n2496))) (.edge 6 (.edge 8 n1103 (.edge 10 n1360 n2502)) (.color 0 n2505 n2505))))) (.edge 6 (.edge 8 n1103 (.edge 10 n1360 (.edge 13 (.edge 18 n106 (.edge 20 n36 n1954)) (.edge 16 (.edge 2 n2518 n2523) n199)))) (.edge 13 (.edge 18 n106 (.edge 20 n36 (.color 0 (.color 2 n1735 n2529) (.color 2 n2529 n1738)))) (.edge 16 (.edge 2 (.edge 4 n8 n224) (.color 15 n224 n224)) n78)))))
def n2547 : X0 := (.edge 8 (.edge 6 n1103 (.color 0 (.color 8 (.witness 108) (.color 10 (.witness 17) (.witness 110))) (.color 8 (.color 10 (.witness 17) (.witness 110)) (.witness 19)))) n161)
def n2550 : X0 := (.color 6 (.witness 81) (.witness 46))
def n2554 : X0 := (.color 2 n386 n534)
def n2555 : X0 := (.color 2 n534 n389)
def n2556 : X0 := (.color 0 n2554 n2555)
def n2559 : X0 := (.edge 4 n8 n285)
def n2562 : X0 := (.edge 17 (.edge 20 n44 n1916) (.color 0 n1176 n1176))
def n2564 : X0 := (.color 12 (.witness 42) (.witness 85))
def n2570 : X0 := (.edge 2 (.edge 4 n8 (.color 0 n2270 n2270)) n1740)
def n2575 : X0 := (.color 2 (.witness 50) (.witness 77))
def n2583 : X0 := (.edge 4 n8 (.edge 10 (.edge 19 n76 n285) (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))))
def n2588 : X0 := (.edge 10 (.edge 19 n76 n2562) (.edge 17 (.edge 20 n44 n1239) (.color 0 n386 n389)))
def n2591 : X0 := (.color 8 (.witness 69) (.witness 58))
def n2598 : X0 := (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 n781) (.color 8 (.color 12 n233 n605) (.color 12 n605 n232)))) n1456)
def n2604 : X0 := (.edge 17 (.edge 20 n44 (.color 0 n2227 n2227)) n1464)
def n2615 : X0 := (.edge 19 n129 (.color 0 n1585 n1585))
def n2619 : X0 := (.color 4 (.witness 26) (.witness 101))
def n2628 : X0 := (.edge 15 (.edge 11 n486 (.edge 18 (.edge 16 (.triangle 31) (.edge 13 n106 (.edge 19 (.edge 17 (.triangle 32) (.edge 20 n129 n2547)) n2550))) (.edge 8 (.edge 6 (.triangle 16) (.edge 19 (.edge 17 (.triangle 32) (.edge 10 n76 n2556)) (.edge 16 (.edge 2 n2559 n2562) n2564))) (.edge 17 (.edge 19 (.triangle 32) (.edge 16 (.edge 20 n44 n2570) (.color 6 n2564 n2564))) (.color 0 n2575 n2575))))) (.edge 8 (.edge 6 (.triangle 16) (.edge 13 (.edge 18 n106 (.edge 16 (.edge 11 n331 (.edge 2 n2583 n2588)) (.color 0 n2591 n2591))) (.edge 19 (.edge 10 n76 (.edge 20 (.edge 18 n129 n2598) (.color 0 n138 n138))) (.edge 16 (.edge 2 (.edge 4 n8 n2604) n586) n836)))) (.edge 13 (.edge 18 n106 (.edge 16 (.edge 11 n331 (.color 2 n1750 n1750)) (.witness 58))) (.edge 16 (.edge 20 (.edge 17 n44 (.edge 2 (.edge 4 n8 n2036) (.edge 18 n2615 n1872))) (.color 0 (.color 2 (.witness 100) n2619) (.color 2 n2619 (.witness 27)))) (.color 12 n1996 n1996)))))
def n2630 : X0 := (.color 16 (.witness 85) (.witness 42))
def n2636 : X0 := (.edge 10 (.edge 19 n76 (.color 11 n2630 n2630)) n1566)
def n2645 : X0 := (.edge 10 (.edge 14 n1360 (.color 15 n2630 n2630)) (.color 0 (.color 6 n1735 n2367) (.color 6 n2367 n1738)))
def n2653 : X0 := (.edge 14 n1360 (.edge 8 (.edge 19 n76 (.color 2 n2630 n2630)) n1990))
def n2658 : X0 := (.color 8 n567 n1402)
def n2659 : X0 := (.color 8 n1402 n570)
def n2670 : X0 := (.edge 4 n8 (.edge 8 (.edge 19 n76 (.color 8 (.color 15 n38 n205) (.color 15 n205 n37))) n2120))
def n2676 : X0 := (.edge 8 (.edge 19 n76 (.edge 15 (.edge 18 n110 n1916) (.color 0 n2658 n2659))) (.edge 15 (.edge 18 n110 n417) (.color 0 n567 n570)))
def n2689 : X0 := (.edge 2 (.edge 4 n8 (.edge 8 (.edge 10 n76 n154) n1990)) (.color 8 (.color 18 (.witness 77) (.color 19 (.witness 34) (.witness 93))) (.color 18 (.color 19 (.witness 34) (.witness 93)) (.witness 50))))
def n2691 : X0 := (.color 2 (.witness 34) (.witness 93))
def n2699 : X0 := (.edge 10 (.edge 19 n76 (.color 2 (.color 15 (.witness 34) n2630) (.color 15 n2630 (.witness 93)))) (.color 0 (.color 6 n29 n24) (.color 6 n29 n24)))
def n2708 : X0 := (.color 6 (.color 11 (.witness 97) n2014) (.color 11 n2014 (.witness 30)))
def n2712 : X0 := (.edge 2 (.edge 4 n8 n2708) (.edge 6 (.edge 14 n1360 n579) n421))
def n2714 : X0 := (.color 11 n590 n2479)
def n2715 : X0 := (.color 11 n2479 n591)
def n2723 : X0 := (.edge 10 (.edge 14 n1360 (.color 2 (.color 11 (.witness 34) n2630) (.color 11 n2630 (.witness 93)))) (.color 0 (.color 6 n1218 n2415) (.color 6 n2415 n1221)))
def n2730 : X0 := (.color 8 (.witness 72) n2079)
def n2731 : X0 := (.color 8 n2079 (.witness 55))
def n2737 : X0 := (.edge 19 n76 (.color 11 (.color 15 (.witness 34) n2630) (.color 15 n2630 (.witness 93))))
def n2745 : X0 := (.edge 17 (.edge 20 n44 (.edge 11 (.edge 14 n306 (.edge 13 n331 (.edge 15 (.edge 19 n83 (.color 4 n2630 n2630)) (.edge 2 (.edge 4 n8 n2227) (.edge 8 n2636 n579))))) (.edge 15 (.edge 19 n83 (.edge 18 n110 (.edge 2 (.edge 4 n8 n2270) (.edge 6 n2645 n1916)))) (.edge 2 (.edge 4 n8 (.edge 10 (.edge 6 n2653 n217) n154)) (.edge 10 (.edge 6 (.edge 14 n1360 n1402) (.color 0 n2658 n2659)) (.witness 29)))))) (.edge 13 (.edge 11 n331 (.edge 14 (.edge 20 n36 (.edge 10 (.edge 6 n1360 (.edge 2 n2670 n2676)) (.color 2 (.color 15 n590 n2479) (.color 15 n2479 n591)))) (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 n2689) (.color 0 n2691 n2691))) (.edge 2 (.edge 4 n8 (.edge 8 n2699 n250)) n1176)))) (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 (.edge 10 (.edge 8 n76 n2712) (.color 2 n2714 n2715))) (.edge 2 (.edge 4 n8 (.edge 6 n2723 n1464)) n1585))) (.edge 2 (.edge 4 n8 (.edge 10 (.edge 6 (.edge 14 n1360 n2079) (.color 0 n2730 n2731)) (.witness 53))) (.edge 10 (.edge 6 (.edge 14 n1360 (.edge 8 n2737 n1711)) (.color 0 n745 n745)) n399)))))
def n2750 : X0 := (.edge 20 (.edge 13 n36 n426) (.color 0 (.color 2 n567 n568) (.color 2 n568 n570)))
def n2757 : X0 := (.color 14 (.witness 42) (.witness 85))
def n2758 : X0 := (.color 13 n79 n2757)
def n2759 : X0 := (.color 13 n2757 n78)
def n2763 : X0 := (.color 2 (.witness 98) (.witness 29))
def n2770 : X0 := (.color 20 (.witness 21) (.witness 106))
def n2776 : X0 := (.color 19 (.witness 42) (.witness 85))
def n2784 : X0 := (.edge 14 (.edge 10 (.edge 6 n1360 (.edge 19 (.edge 8 n76 (.edge 17 (.edge 11 n306 (.edge 15 n83 n2750)) (.edge 20 (.edge 13 n36 n2009) n1521))) (.color 11 (.color 13 n79 n2757) (.color 13 n2757 n78)))) (.edge 17 (.edge 11 n306 (.edge 19 (.edge 15 n83 (.edge 20 (.edge 13 n36 n452) (.color 0 n2763 n2763))) (.color 6 (.color 13 n79 n2757) (.color 13 n2757 n78)))) (.color 14 (.color 19 (.witness 42) n2770) (.color 19 n2770 (.witness 85))))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 17 n2776 n2776)) (.color 15 (.color 18 (.witness 69) n2776) (.color 18 n2776 (.witness 58)))) (.witness 42)))
def n2794 : X0 := (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 (.witness 121) (.witness 6)))) (.witness 6))
def n2799 : X0 := (.color 6 (.witness 120) (.witness 7))
def n2806 : X0 := (.edge 17 n306 (.edge 19 n77 (.edge 20 n36 (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 4 n7 (.edge 5 n11 n2794)))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 n2799)) (.witness 7))))))
def n2807 : X0 := (.color 9 (.witness 68) (.witness 59))
def n2814 : X0 := (.edge 8 (.edge 19 n76 (.color 5 n938 n938)) (.color 7 n1076 n1077))
def n2825 : X0 := (.edge 3 (.edge 19 n295 n1781) (.color 2 n2345 n2346))
def n2834 : X0 := (.color 13 (.witness 27) (.witness 100))
def n2840 : X0 := (.edge 3 n295 (.edge 8 n76 (.edge 20 (.edge 4 n484 n2807) (.color 11 (.color 12 n567 n2834) (.color 12 n2834 n570)))))
def n2841 : X0 := (.color 12 (.witness 43) (.witness 84))
def n2845 : X0 := (.color 11 (.witness 112) (.witness 15))
def n2846 : X0 := (.edge 20 (.edge 4 n484 (.edge 9 n35 (.color 11 n2841 n2841))) n2845)
def n2849 : X0 := (.color 5 (.witness 56) (.witness 71))
def n2850 : X0 := (.color 4 n637 n2849)
def n2851 : X0 := (.color 4 n2849 n639)
def n2852 : X0 := (.color 3 n2850 n2851)
def n2855 : X0 := (.color 11 (.witness 51) (.witness 76))
def n2858 : X0 := (.color 12 (.witness 104) (.witness 23))
def n2860 : X0 := (.edge 20 (.edge 4 n484 (.edge 9 n35 n2855)) (.color 11 n2858 n2858))
def n2862 : X0 := (.color 2 n2850 n2851)
def n2865 : X0 := (.color 20 (.witness 7) (.witness 120))
def n2871 : X0 := (.color 10 (.witness 56) (.witness 71))
def n2880 : X0 := (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 4 n7 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 n2807 n2807))) (.edge 10 (.edge 7 (.edge 17 n305 n2814) (.color 8 n1076 n1077)) n639))))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 9 n1247 (.edge 5 (.edge 2 (.edge 17 n12 n2825) (.color 3 n2345 n2346)) n242)))) (.edge 5 (.edge 17 (.edge 2 n12 (.edge 10 (.edge 7 n305 (.edge 19 n2840 n2846)) (.color 3 (.color 4 n637 n2849) (.color 4 n2849 n639)))) (.edge 19 (.edge 3 n295 (.edge 10 (.edge 8 n76 n2860) (.color 2 n2850 n2851))) (.color 5 (.color 10 n1454 n2865) (.color 10 n2865 n1455)))) (.edge 10 (.edge 7 (.edge 17 n305 n2871) (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1454))))
def n2885 : X0 := (.color 9 (.witness 89) (.color 10 (.witness 36) (.witness 91)))
def n2886 : X0 := (.color 9 (.color 10 (.witness 36) (.witness 91)) (.witness 38))
def n2887 : X0 := (.color 6 n2885 n2886)
def n2893 : X0 := (.edge 8 (.edge 18 n105 (.color 4 n875 n875)) (.color 7 n875 n875))
def n2904 : X0 := (.edge 3 (.edge 18 n9 n1695) (.color 2 n1695 n1695))
def n2913 : X0 := (.color 14 (.witness 27) (.witness 100))
def n2919 : X0 := (.edge 3 n9 (.edge 8 n105 (.edge 20 (.edge 5 n484 n875) (.color 11 (.color 12 n567 n2913) (.color 12 n2913 n570)))))
def n2920 : X0 := (.color 12 (.witness 75) (.witness 52))
def n2924 : X0 := (.edge 20 (.edge 5 n484 (.edge 10 n35 (.color 11 n2920 n2920))) n2845)
def n2927 : X0 := (.color 4 (.witness 88) (.witness 39))
def n2928 : X0 := (.color 3 n2927 n2927)
def n2931 : X0 := (.color 11 (.witness 83) (.witness 44))
def n2934 : X0 := (.edge 20 (.edge 5 n484 (.edge 10 n35 n2931)) (.color 11 n2858 n2858))
def n2944 : X0 := (.color 9 (.witness 88) (.witness 39))
def n2946 : X0 := (.color 8 n2944 n2944)
def n2951 : X0 := (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 5 n11 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 n2885 n2886))) (.edge 9 (.edge 7 (.edge 16 n330 n2893) (.color 8 n875 n875)) (.witness 38)))))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 10 n1360 (.edge 4 (.edge 2 (.edge 16 n8 n2904) (.color 3 n1695 n1695)) (.witness 37))))) (.edge 4 (.edge 16 (.edge 2 n8 (.edge 9 (.edge 7 n330 (.edge 18 n2919 n2924)) n2928)) (.edge 18 (.edge 3 n9 (.edge 9 (.edge 8 n105 n2934) (.color 2 n2927 n2927))) (.color 4 (.color 9 n1218 n2865) (.color 9 n2865 n1221)))) (.edge 9 (.edge 7 (.edge 16 n330 n2944) n2946) n1221))))
def n2954 : X0 := (.color 20 (.witness 27) (.witness 100))
def n2958 : X0 := (.edge 10 n35 (.color 17 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91))))
def n2961 : X0 := (.color 18 (.witness 68) n2954)
def n2962 : X0 := (.color 18 n2954 (.witness 59))
def n2964 : X0 := (.edge 16 (.edge 17 n44 (.color 10 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.color 4 n2961 n2962))
def n2970 : X0 := (.edge 16 (.edge 17 n44 (.color 5 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.color 9 n2961 n2962))
def n2984 : X0 := (.edge 18 (.edge 8 n105 (.color 5 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.edge 4 (.edge 5 n484 (.color 1 (.color 11 n386 n2920) (.color 11 n2920 n389))) n782))
def n2990 : X0 := (.edge 19 n129 (.edge 4 (.edge 5 n484 (.color 1 n2931 n2931)) (.color 1 (.color 11 n456 n821) (.color 11 n821 n459))))
def n2992 : X0 := (.color 1 n1191 n1191)
def n3002 : X0 := (.edge 19 (.edge 8 n76 (.color 4 n2961 n2962)) (.edge 4 (.edge 5 n484 (.color 1 n836 n836)) (.color 1 (.color 11 n429 n2841) (.color 11 n2841 n432))))
def n3008 : X0 := (.edge 8 (.edge 10 n76 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 1 n2855 n2855))
def n3015 : X0 := (.color 1 (.witness 120) (.witness 7))
def n3018 : X0 := (.edge 10 (.edge 17 n305 (.edge 19 n76 n3015)) n2992)
def n3020 : X0 := (.color 7 (.witness 100) (.witness 27))
def n3023 : X0 := (.color 7 (.color 8 (.witness 100) n999) (.color 8 n999 (.witness 27)))
def n3025 : X0 := (.color 8 (.witness 100) (.witness 27))
def n3029 : X0 := (.edge 3 n4 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 20 (.edge 4 (.edge 5 n484 (.edge 9 n2958 n2964)) (.edge 9 (.edge 10 n35 n2970) (.color 16 n2961 n2962))) n578))) (.edge 20 (.edge 9 (.edge 10 n35 (.edge 16 (.edge 7 n330 (.edge 17 n44 n2984)) (.edge 18 (.edge 8 n105 n2990) n2992))) (.edge 17 (.edge 16 n44 (.edge 10 (.edge 7 n305 n3002) (.color 4 n697 n698))) (.edge 19 (.edge 18 n129 (.edge 4 n1208 n3008)) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 n3018) n3020)) n3023) n3025))))
def n3035 : X0 := (.edge 18 (.edge 3 n9 (.color 10 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.edge 9 (.edge 10 n35 (.color 6 (.color 11 n386 n2920) (.color 11 n2920 n389))) n1872))
def n3044 : X0 := (.edge 19 n129 (.edge 9 (.edge 10 n35 (.color 6 n2931 n2931)) (.color 6 (.color 11 n79 n2564) (.color 11 n2564 n78))))
def n3054 : X0 := (.edge 19 (.edge 3 n295 (.color 9 n2961 n2962)) (.edge 9 (.edge 10 n35 n1830) (.color 6 (.color 11 n429 n2841) (.color 11 n2841 n432))))
def n3059 : X0 := (.edge 5 n295 (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242)))
def n3065 : X0 := (.edge 9 (.edge 10 n35 (.color 6 (.color 11 n29 n2292) (.color 11 n2292 n24))) (.color 6 n2855 n2855))
def n3071 : X0 := (.color 6 (.color 9 (.witness 88) (.color 10 (.witness 37) (.witness 90))) (.color 9 (.color 10 (.witness 37) (.witness 90)) (.witness 39)))
def n3079 : X0 := (.color 2 (.color 3 n577 n2619) (.color 3 n2619 n578))
def n3080 : X0 := (.edge 5 (.edge 17 n12 (.edge 19 n295 n2799)) n3079)
def n3082 : X0 := (.color 2 (.witness 100) (.witness 27))
def n3089 : X0 := (.color 3 (.witness 100) (.witness 27))
def n3093 : X0 := (.edge 7 n1102 (.edge 8 (.triangle 16) (.edge 20 (.edge 4 (.edge 5 n484 (.edge 16 (.edge 2 n8 (.edge 17 n44 n3035)) (.edge 18 (.edge 3 n9 n3044) (.color 6 n2071 n2071)))) (.edge 17 (.edge 16 n44 (.edge 5 (.edge 2 n12 n3054) (.color 9 n2034 n2035))) (.edge 19 (.edge 18 n129 (.edge 3 n3059 n3065)) n3071))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 3 (.edge 18 n9 n3080) n3082)) (.color 2 (.color 3 (.witness 100) n2210) (.color 3 n2210 (.witness 27)))) n3089))))
def n3102 : X0 := (.edge 7 n330 (.edge 18 (.edge 3 n9 (.edge 8 n105 (.color 12 (.color 18 (.witness 75) (.color 19 (.witness 36) (.witness 91))) (.color 18 (.color 19 (.witness 36) (.witness 91)) (.witness 52))))) (.color 11 n386 n389)))
def n3104 : X0 := (.edge 19 n129 n1395)
def n3106 : X0 := (.color 16 (.witness 71) (.witness 56))
def n3111 : X0 := (.edge 8 (.edge 10 (.edge 19 n76 n1395) (.color 7 (.color 11 n386 n3106) (.color 11 n3106 n389))) n1469)
def n3116 : X0 := (.color 18 (.witness 71) (.witness 56))
def n3120 : X0 := (.edge 10 n35 (.color 8 (.color 12 n182 n3116) (.color 12 n3116 n185)))
def n3123 : X0 := (.edge 7 (.edge 10 (.edge 17 n305 n2505) (.color 8 (.color 12 n182 n3116) (.color 12 n3116 n185))) n836)
def n3127 : X0 := (.color 8 n243 n2871)
def n3128 : X0 := (.color 8 n2871 n242)
def n3129 : X0 := (.color 7 n3127 n3128)
def n3135 : X0 := (.edge 19 n129 n2415)
def n3139 : X0 := (.edge 3 (.edge 5 (.edge 19 n295 n2415) (.color 2 (.color 11 n386 n3106) (.color 11 n3106 n389))) n781)
def n3147 : X0 := (.edge 2 (.edge 5 (.edge 17 n12 (.color 7 (.witness 37) (.witness 90))) (.color 3 (.color 12 n182 n3116) (.color 12 n3116 n185))) n1347)
def n3158 : X0 := (.edge 2 n12 (.edge 3 n295 (.color 7 (.color 8 (.witness 68) n938) (.color 8 n938 (.witness 59)))))
def n3161 : X0 := (.color 17 (.witness 39) (.witness 88))
def n3162 : X0 := (.color 10 n3161 n3161)
def n3164 : X0 := (.color 11 n429 n3161)
def n3165 : X0 := (.color 11 n3161 n432)
def n3170 : X0 := (.color 19 (.witness 39) (.witness 88))
def n3171 : X0 := (.color 10 n3170 n3170)
def n3173 : X0 := (.color 12 (.witness 72) n3170)
def n3174 : X0 := (.color 12 n3170 (.witness 55))
def n3182 : X0 := (.color 19 (.witness 7) (.witness 120))
def n3185 : X0 := (.color 5 (.color 10 n1454 n3182) (.color 10 n3182 n1455))
def n3193 : X0 := (.edge 7 n305 (.edge 8 (.edge 19 n76 (.edge 9 (.edge 18 n105 (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n836)) n3082))
def n3196 : X0 := (.color 4 (.color 9 (.witness 24) n3116) (.color 9 n3116 (.witness 103)))
def n3201 : X0 := (.color 8 (.color 12 n1334 n3182) (.color 12 n3182 n1337))
def n3202 : X0 := (.edge 18 n105 n3201)
def n3204 : X0 := (.edge 10 (.edge 19 n76 (.color 2 n2927 n2927)) n138)
def n3206 : X0 := (.color 11 (.witness 19) (.witness 108))
def n3215 : X0 := (.edge 10 n76 (.edge 9 (.edge 18 n105 (.edge 7 (.edge 16 n330 n2150) n781)) n138))
def n3217 : X0 := (.color 18 (.witness 72) n3170)
def n3218 : X0 := (.color 18 n3170 (.witness 55))
def n3221 : X0 := (.edge 7 (.edge 9 (.edge 16 n330 n3206) (.color 12 n3217 n3218)) n3082)
def n3226 : X0 := (.edge 18 n105 n2871)
def n3229 : X0 := (.color 10 (.witness 24) (.witness 103))
def n3237 : X0 := (.edge 10 n76 n357)
def n3240 : X0 := (.color 5 (.color 10 (.witness 24) n3161) (.color 10 n3161 (.witness 103)))
def n3248 : X0 := (.edge 7 (.edge 9 (.edge 16 n330 (.edge 10 (.edge 17 n305 (.color 7 n2944 n2944)) n1347)) n3240) n3089)
def n3257 : X0 := (.edge 7 (.edge 17 n305 (.edge 9 (.edge 16 n330 (.color 7 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1469)) n3089)
def n3259 : X0 := (.color 9 (.witness 24) n3106)
def n3260 : X0 := (.color 9 n3106 (.witness 103))
def n3267 : X0 := (.color 7 (.color 11 n1735 (.color 17 (.witness 7) (.witness 120))) (.color 11 (.color 17 (.witness 7) (.witness 120)) n1738))
def n3269 : X0 := (.edge 17 n305 n2928)
def n3276 : X0 := (.edge 10 (.edge 17 n305 n3201) n1191)
def n3284 : X0 := (.edge 20 (.edge 4 (.edge 5 n484 (.edge 16 (.edge 17 n44 (.edge 2 n8 (.edge 9 (.edge 10 n35 n3102) (.edge 18 n3104 n3111)))) (.edge 18 (.edge 19 n129 (.edge 3 n9 (.edge 9 n3120 n3123))) (.edge 10 (.edge 9 n35 (.color 7 n3127 n3128)) n1454)))) (.edge 9 (.edge 10 n35 (.edge 16 (.edge 17 n44 (.edge 7 n330 (.edge 18 n3135 n3139))) (.edge 18 (.edge 19 n129 (.edge 8 n105 n3147)) (.color 2 (.color 3 n637 n2849) (.color 3 n2849 n639))))) (.edge 17 (.edge 16 n44 (.edge 19 (.edge 18 n129 (.edge 5 n3158 n3129)) (.edge 2 (.edge 5 n12 n3162) (.color 7 n3164 n3165)))) (.edge 19 (.edge 18 n129 (.edge 3 (.edge 5 n295 n3171) (.color 8 n3173 n3174))) (.witness 39))))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 17 n12 n3185) n2871)) (.edge 17 (.edge 5 n12 (.edge 10 n3193 n3196)) (.edge 8 (.edge 9 n3202 n3204) n3206)))) (.edge 5 (.edge 17 n12 (.edge 19 (.edge 3 n295 (.edge 8 n3215 n3221)) n2944)) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 n3226 n1299)) (.color 7 (.color 8 n165 n3229) (.color 8 n3229 n164))) n2227))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 (.edge 19 n3237 n3240)) (.edge 5 (.edge 19 n295 n3248) n1299))) (.edge 19 (.edge 5 n295 (.edge 10 (.edge 8 n76 n3257) (.color 4 n3259 n3260))) (.edge 7 (.edge 9 (.edge 16 n330 n3267) (.edge 10 n3269 n357)) n2845))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 n3276) n3020)) n3023) n3025))))
def n3293 : X0 := (.edge 15 (.edge 3 n5 (.edge 8 n485 (.color 15 (.witness 103) (.witness 24)))) (.witness 24))
def n3297 : X0 := (.color 2 (.witness 116) (.witness 11))
def n3301 : X0 := (.edge 18 n105 (.color 3 n2227 n2227))
def n3302 : X0 := (.color 6 n2227 n2227)
def n3310 : X0 := (.color 7 (.witness 116) (.witness 11))
def n3313 : X0 := (.color 1 n357 n357)
def n3322 : X0 := (.color 11 (.witness 99) (.witness 28))
def n3328 : X0 := (.color 16 (.witness 84) (.witness 43))
def n3330 : X0 := (.edge 19 (.edge 5 n295 (.edge 10 n76 (.color 1 (.color 6 (.witness 24) n3322) (.color 6 n3322 (.witness 103))))) (.color 11 n3328 n3328))
def n3332 : X0 := (.color 1 n3089 n3089)
def n3335 : X0 := (.color 19 (.witness 11) (.witness 116))
def n3343 : X0 := (.edge 2 (.edge 4 n8 (.edge 5 n12 (.edge 1 n2 (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 6 n1102 n3293))) (.edge 15 (.edge 18 n110 (.edge 19 n83 n3297)) (.edge 8 (.edge 9 n3301 n3302) n164)))))) (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 6 n1102 (.edge 15 (.edge 18 n110 (.edge 19 n83 n3310)) (.edge 3 (.edge 4 n1481 n3313) (.witness 25)))))) (.edge 15 (.edge 18 n110 (.edge 19 n83 (.witness 11))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 n3330) n3332)) (.color 3 (.color 8 n577 n3335) (.color 8 n3335 n578))) n3025))))
def n3346 : X0 := (.color 18 (.witness 72) (.witness 55))
def n3353 : X0 := (.edge 8 (.edge 10 n76 (.color 14 n3170 n3170)) (.color 3 n3217 n3218))
def n3364 : X0 := (.edge 8 (.edge 19 n76 (.color 5 n2079 n2079)) (.color 6 n2080 n2081))
def n3379 : X0 := (.edge 18 n129 (.edge 3 (.edge 5 n295 (.edge 6 (.edge 14 n1360 (.color 2 (.color 11 (.witness 50) n1750) (.color 11 n1750 (.witness 77)))) n234)) (.color 6 (.witness 72) (.witness 55))))
def n3381 : X0 := (.edge 5 n295 n2708)
def n3383 : X0 := (.color 16 (.witness 23) (.witness 104))
def n3387 : X0 := (.edge 6 (.edge 14 n1360 n3082) (.color 2 (.color 11 n567 n3383) (.color 11 n3383 n570)))
def n3393 : X0 := (.edge 14 n1360 (.edge 8 (.edge 18 n105 n3297) (.color 2 (.color 3 n577 n2210) (.color 3 n2210 n578))))
def n3396 : X0 := (.color 6 (.witness 88) (.witness 39))
def n3402 : X0 := (.edge 5 n295 (.edge 8 (.edge 9 n105 (.color 6 n3322 n3322)) n2708))
def n3403 : X0 := (.color 8 n2207 n2207)
def n3406 : X0 := (.color 6 n2415 n2415)
def n3408 : X0 := (.color 2 n1826 n1826)
def n3413 : X0 := (.edge 1 n2 (.edge 7 (.edge 9 n330 (.edge 6 n1102 (.edge 15 (.edge 3 n5 (.edge 8 n485 (.color 15 n3346 n3346))) (.edge 19 (.edge 3 (.edge 5 n295 n3353) (.color 8 n3217 n3218)) n1221)))) (.edge 15 (.edge 18 n110 (.edge 3 n5 (.edge 10 (.edge 6 (.edge 14 n1360 n3364) (.color 8 n2080 n2081)) (.witness 53)))) (.edge 10 (.edge 19 (.edge 8 n76 (.edge 20 (.edge 9 n35 n3379) (.edge 3 n3381 n3387))) (.edge 9 (.edge 20 n35 (.edge 6 n3393 n2946)) n3396)) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 n3402 n3403)) n3406) n3408)))))
def n3416 : X0 := (.edge 3 n1499 (.color 1 n1500 n1501))
def n3427 : X0 := (.color 7 (.color 8 (.witness 72) (.witness 55)) (.color 8 (.witness 72) (.witness 55)))
def n3429 : X0 := (.edge 18 n129 (.edge 1 (.edge 14 n11 (.edge 8 (.edge 10 n76 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 1 (.witness 72) (.witness 55)))) n3427))
def n3431 : X0 := (.edge 14 n11 n3023)
def n3434 : X0 := (.edge 8 (.edge 10 n76 n1234) (.color 7 (.color 11 n567 n3383) (.color 11 n3383 n570)))
def n3440 : X0 := (.edge 14 n11 (.edge 3 (.edge 18 n9 n3310) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))
def n3443 : X0 := (.color 1 (.witness 88) (.witness 39))
def n3449 : X0 := (.edge 4 n9 (.edge 8 (.edge 10 n76 (.color 1 n3322 n3322)) n1007))
def n3450 : X0 := (.color 8 (.color 18 n233 n605) (.color 18 n605 n232))
def n3453 : X0 := (.color 1 n1395 n1395)
def n3460 : X0 := (.edge 9 n330 (.edge 6 n1102 (.edge 15 (.edge 18 n110 (.edge 8 n485 (.edge 5 (.edge 1 (.edge 14 n11 n3416) (.color 3 n1500 n1501)) n232))) (.edge 5 (.edge 19 (.edge 3 n295 (.edge 20 (.edge 4 n484 n3429) (.edge 1 n3431 n3434))) (.edge 4 (.edge 20 n484 (.edge 1 n3440 n2928)) n3443)) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 n3449 n3450)) n3453) (.color 7 n745 n745))))))
def n3461 : X0 := (.color 18 (.witness 75) (.witness 52))
def n3465 : X0 := (.edge 10 n76 (.color 9 (.color 16 (.witness 20) n3461) (.color 16 n3461 (.witness 107))))
def n3469 : X0 := (.edge 6 (.edge 10 (.edge 14 n1360 n166) (.color 3 n3461 n3461)) n1086)
def n3476 : X0 := (.edge 1 (.edge 5 (.edge 14 n11 n1565) (.color 8 n3461 n3461)) n2351)
def n3480 : X0 := (.edge 5 n11 (.color 10 n2913 n2913))
def n3483 : X0 := (.color 6 (.color 11 n567 n2913) (.color 11 n2913 n570))
def n3496 : X0 := (.edge 1 n11 (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 9 n105 n2351) n1695)) (.edge 8 (.edge 9 n105 n2927) (.color 11 n567 n570))))
def n3506 : X0 := (.edge 14 (.edge 6 n1360 (.edge 1 (.edge 5 n11 n1086) n2944)) n3332)
def n3514 : X0 := (.edge 6 (.edge 10 n1360 (.color 3 (.color 8 (.witness 36) n3461) (.color 8 n3461 (.witness 91)))) n3443)
def n3517 : X0 := (.color 11 (.witness 35) (.witness 92))
def n3532 : X0 := (.edge 8 n76 (.edge 20 (.edge 4 n484 (.color 9 (.witness 72) (.witness 55))) (.color 11 (.color 15 n567 n3383) (.color 15 n3383 n570))))
def n3534 : X0 := (.color 15 (.witness 39) (.witness 88))
def n3537 : X0 := (.edge 4 n484 (.edge 9 n35 (.color 11 n3534 n3534)))
def n3541 : X0 := (.color 5 (.witness 52) (.witness 75))
def n3544 : X0 := (.color 3 (.color 4 n267 n3541) (.color 4 n3541 n270))
def n3551 : X0 := (.edge 4 n484 (.edge 9 n35 (.color 1 (.color 6 (.witness 72) n2855) (.color 6 n2855 (.witness 55)))))
def n3552 : X0 := (.color 15 (.witness 100) (.witness 27))
def n3553 : X0 := (.color 11 n3552 n3552)
def n3559 : X0 := (.color 20 (.witness 11) (.witness 116))
def n3569 : X0 := (.color 8 (.color 9 n233 (.color 10 (.witness 52) (.witness 75))) (.color 9 (.color 10 (.witness 52) (.witness 75)) n232))
def n3573 : X0 := (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 (.edge 3 (.edge 5 n295 (.edge 4 n9 (.edge 8 n3465 n3469))) (.edge 8 (.edge 10 n76 (.edge 9 n105 n3476)) (.edge 14 (.edge 1 n3480 n3483) n578)))) (.edge 4 (.edge 3 n9 (.edge 5 (.edge 20 n484 (.edge 14 n3496 n3025)) (.edge 9 (.edge 8 n105 n2887) n1585))) (.edge 9 (.edge 8 n105 (.edge 10 (.edge 20 n35 n3506) n193)) (.edge 14 (.edge 1 (.edge 5 n11 n3514) n3396) (.color 1 (.color 6 n1218 n3517) (.color 6 n3517 n1221))))))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 10 (.edge 6 n1360 (.edge 19 (.edge 3 n295 n3532) (.edge 20 n3537 n2845))) n3544)) (.edge 19 (.edge 3 n295 (.edge 10 (.edge 8 n76 (.edge 20 n3551 n3553)) (.color 1 (.color 4 n267 n3541) (.color 4 n3541 n270)))) (.color 5 (.color 10 (.witness 52) n3559) (.color 10 n3559 (.witness 75))))) (.edge 10 (.edge 6 (.edge 14 n1360 (.color 10 (.witness 52) (.witness 75))) n3569) (.witness 52))))
def n3579 : X0 := (.color 18 (.witness 75) (.color 20 (.witness 20) (.witness 107)))
def n3580 : X0 := (.color 18 (.color 20 (.witness 20) (.witness 107)) (.witness 52))
def n3584 : X0 := (.color 9 n3461 n3461)
def n3587 : X0 := (.edge 9 n105 (.color 4 n3461 n3461))
def n3588 : X0 := (.color 15 n3461 n3461)
def n3598 : X0 := (.edge 9 (.edge 18 n105 (.color 3 n777 n777)) (.color 7 n777 n777))
def n3609 : X0 := (.edge 20 n129 (.edge 3 (.edge 4 n9 (.color 7 (.witness 20) (.witness 107))) (.edge 7 (.edge 15 n485 (.color 1 (.color 11 n590 n1026) (.color 11 n1026 n591))) n148)))
def n3612 : X0 := (.color 14 (.witness 43) (.witness 84))
def n3617 : X0 := (.edge 4 n9 (.edge 7 (.edge 15 n485 n3443) (.color 1 (.color 11 n429 n3612) (.color 11 n3612 n432))))
def n3621 : X0 := (.edge 20 n35 n3015)
def n3623 : X0 := (.edge 15 n485 (.edge 9 n3621 n3453))
def n3626 : X0 := (.color 7 (.witness 52) (.witness 75))
def n3630 : X0 := (.edge 4 n9 (.color 9 (.color 18 n233 n468) (.color 18 n468 n232)))
def n3632 : X0 := (.edge 9 (.edge 10 n35 (.color 1 n2931 n2931)) n1416)
def n3635 : X0 := (.color 1 (.color 3 n1334 n1420) (.color 3 n1420 n1337))
def n3642 : X0 := (.edge 2 n2 (.edge 6 (.edge 10 n1360 (.edge 7 n1102 (.edge 13 (.edge 4 n7 (.edge 9 (.triangle 17) (.color 13 n3579 n3580))) (.edge 18 (.edge 3 (.edge 4 n9 n3584) (.edge 8 n3587 n3588)) (.witness 52))))) (.edge 13 (.edge 20 (.triangle 30) (.edge 4 n7 (.edge 8 (.edge 7 (.edge 15 n485 n3598) n777) (.witness 22)))) (.edge 8 (.edge 18 (.edge 9 n105 (.edge 19 (.edge 10 n76 n3609) (.edge 3 n3617 n1416))) (.edge 10 (.edge 19 n76 (.edge 7 n3623 n3569)) n3626)) (.edge 18 (.edge 20 (.edge 19 n129 (.edge 3 n3630 n3632)) (.color 1 (.color 3 n1334 n1420) (.color 3 n1420 n1337))) (.color 7 n749 n749))))))
def n3646 : X0 := (.edge 4 (.edge 18 n9 n1704) (.color 2 n1704 n1704))
def n3661 : X0 := (.edge 20 n129 (.edge 2 (.edge 15 n5 (.edge 8 (.edge 9 n105 (.color 2 (.witness 20) (.witness 107))) n2708)) (.color 6 (.color 8 (.witness 105) (.color 9 (.witness 20) (.witness 107))) (.color 8 (.color 9 (.witness 20) (.witness 107)) (.witness 22)))))
def n3663 : X0 := (.edge 15 n5 n3406)
def n3666 : X0 := (.edge 8 (.edge 9 n105 (.color 6 (.color 11 n429 n3612) (.color 11 n3612 n432))) n1830)
def n3672 : X0 := (.edge 15 n5 (.edge 4 (.edge 20 n484 n2799) n3408))
def n3675 : X0 := (.color 2 (.witness 52) (.witness 75))
def n3683 : X0 := (.edge 5 n484 (.edge 8 (.edge 9 n105 (.color 6 (.color 11 n79 n2757) (.color 11 n2757 n78))) (.color 6 n2931 n2931)))
def n3686 : X0 := (.color 6 (.color 8 n1334 n2135) (.color 8 n2135 n1337))
def n3694 : X0 := (.edge 10 n1360 (.edge 7 n1102 (.edge 13 (.edge 20 n36 (.edge 9 n1247 (.edge 3 (.edge 2 (.edge 15 n5 n3646) n1704) (.witness 21)))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 19 (.edge 5 n295 n3661) (.edge 2 n3663 n3666))) (.edge 5 (.edge 19 n295 (.edge 2 n3672 n3544)) n3675)) (.edge 18 (.edge 20 (.edge 19 n129 (.edge 4 n3683 n2412)) (.color 6 (.color 8 n1334 n2135) (.color 8 n2135 n1337))) (.color 2 (.color 4 (.witness 74) (.witness 53)) (.color 4 (.witness 74) (.witness 53))))))))
def n3695 : X0 := (.color 20 (.witness 23) (.witness 104))
def n3699 : X0 := (.edge 8 n105 (.color 10 (.color 14 n182 n3695) (.color 14 n3695 n185)))
def n3701 : X0 := (.color 18 (.witness 72) n3695)
def n3702 : X0 := (.color 18 n3695 (.witness 55))
def n3705 : X0 := (.edge 7 (.edge 8 (.edge 15 n485 n2505) (.color 4 n3701 n3702)) n836)
def n3712 : X0 := (.edge 2 (.edge 3 (.edge 15 n5 (.color 7 (.witness 37) (.witness 90))) (.color 9 n3701 n3702)) n1347)
def n3716 : X0 := (.edge 3 n5 (.color 8 n3534 n3534))
def n3719 : X0 := (.color 7 (.color 11 n429 n3534) (.color 11 n3534 n432))
def n3733 : X0 := (.edge 2 n5 (.edge 7 (.edge 8 n485 (.edge 9 (.edge 10 n35 n1347) (.color 3 (.witness 72) (.witness 55)))) (.edge 9 (.edge 10 n35 n1826) (.color 11 n429 n432))))
def n3746 : X0 := (.edge 15 (.edge 7 n485 (.edge 2 (.edge 3 n5 n836) n745)) (.color 2 (.color 3 (.witness 38) n2927) (.color 3 n2927 (.witness 89))))
def n3754 : X0 := (.edge 7 (.edge 8 n485 (.color 4 (.color 9 (.witness 72) n3695) (.color 9 n3695 (.witness 55)))) n3675)
def n3764 : X0 := (.color 13 n429 n3612)
def n3765 : X0 := (.color 13 n3612 n432)
def n3768 : X0 := (.edge 9 n105 (.edge 19 (.edge 5 n295 n777) (.color 11 n3764 n3765)))
def n3770 : X0 := (.color 13 (.witness 75) (.witness 52))
def n3773 : X0 := (.edge 5 n295 (.edge 10 n76 (.color 11 n3770 n3770)))
def n3777 : X0 := (.color 3 (.witness 104) (.witness 23))
def n3781 : X0 := (.edge 5 n295 (.edge 10 n76 n3322))
def n3782 : X0 := (.color 13 (.witness 88) (.witness 39))
def n3783 : X0 := (.color 11 n3782 n3782)
def n3786 : X0 := (.color 2 n3777 n3777)
def n3794 : X0 := (.color 8 (.witness 104) (.witness 23))
def n3799 : X0 := (.edge 20 (.edge 13 n36 (.edge 18 (.edge 19 n129 (.edge 4 (.edge 3 n9 (.edge 5 n484 (.edge 9 n3699 n3705))) (.edge 9 (.edge 8 n105 (.edge 10 n35 n3712)) (.edge 15 (.edge 2 n3716 n3719) (.witness 39))))) (.edge 5 (.edge 4 n484 (.edge 3 (.edge 19 n295 (.edge 15 n3733 n2944)) (.edge 10 (.edge 9 n35 n3427) n1213))) (.edge 10 (.edge 9 n35 (.edge 8 (.edge 19 n76 n3746) n234)) (.edge 15 (.edge 2 (.edge 3 n5 n3754) n3626) (.color 11 n261 n260)))))) (.edge 3 (.edge 15 (.edge 2 n5 (.edge 8 (.edge 7 n485 (.edge 18 (.edge 4 n9 n3768) (.edge 19 n3773 n2845))) n3777)) (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 (.edge 19 n3781 n3783)) n3786)) (.color 3 (.color 8 n1334 n3182) (.color 8 n3182 n1337)))) (.edge 8 (.edge 7 (.edge 15 n485 n3794) n3794) n1337)))
def n3808 : X0 := (.edge 13 n1247 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 20 n35 n3297) n3408)) n3071))
def n3809 : X0 := (.color 2 n440 n441)
def n3814 : X0 := (.color 9 (.color 13 n1218 n2865) (.color 13 n2865 n1221))
def n3815 : X0 := (.edge 18 n105 n3814)
def n3817 : X0 := (.edge 10 (.edge 20 n35 n3786) n183)
def n3824 : X0 := (.edge 13 n1247 (.color 9 n2034 n2035))
def n3827 : X0 := (.edge 10 n35 (.color 3 n3116 n3116))
def n3830 : X0 := (.edge 7 (.edge 10 (.edge 17 n305 n1962) (.color 3 n3116 n3116)) n1081)
def n3837 : X0 := (.edge 17 n305 (.edge 19 (.edge 8 n76 (.edge 20 n129 n1962)) n3517))
def n3838 : X0 := (.color 13 n3116 n3116)
def n3845 : X0 := (.edge 8 (.edge 10 n76 (.color 6 n3322 n3322)) (.color 6 (.color 11 n38 n1983) (.color 11 n1983 n37)))
def n3853 : X0 := (.edge 20 n35 (.edge 8 (.edge 19 n76 n3297) n3079))
def n3854 : X0 := (.color 6 (.witness 56) (.witness 71))
def n3863 : X0 := (.edge 15 n5 (.edge 5 (.edge 19 n295 (.edge 17 n12 (.edge 4 (.edge 18 n9 (.edge 20 n484 n2799)) (.edge 6 (.edge 7 n1102 (.edge 9 n3808 n3809)) (.edge 9 (.edge 8 n3815 n3817) n3517))))) (.edge 18 (.edge 4 n9 (.edge 9 (.edge 8 n105 (.edge 6 (.edge 7 n1102 n3824) (.edge 20 n3827 n3830))) (.edge 7 (.edge 6 n1102 (.edge 10 n3837 n3838)) (.edge 19 (.edge 20 n129 n3845) n3809)))) (.edge 6 (.edge 7 n1102 (.edge 9 (.edge 13 n1247 (.edge 10 n3853 n3854)) (.color 6 n2591 n2591))) (.edge 10 (.edge 7 (.edge 17 n305 n2871) (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1454)))))
def n3865 : X0 := (.color 18 n1455 (.color 19 n182 n185))
def n3866 : X0 := (.color 18 (.color 19 n182 n185) n1454)
def n3873 : X0 := (.edge 20 n35 n3794)
def n3878 : X0 := (.edge 20 (.edge 18 n129 n2862) (.color 7 (.witness 21) (.witness 106)))
def n3880 : X0 := (.color 7 n3794 n3794)
def n3882 : X0 := (.edge 5 (.edge 20 n484 n3880) n1185)
def n3887 : X0 := (.color 19 n182 n3695)
def n3888 : X0 := (.color 19 n3695 n185)
def n3891 : X0 := (.color 5 n3887 n3888)
def n3903 : X0 := (.edge 8 n105 (.edge 19 n129 (.edge 6 (.edge 13 n1247 n2193) n183)))
def n3907 : X0 := (.edge 8 (.edge 10 n76 n2396) (.color 6 n2855 n2855))
def n3913 : X0 := (.edge 13 n1247 (.edge 10 (.edge 19 n76 n3297) (.color 2 (.color 4 n267 n270) (.color 4 n267 n270))))
def n3916 : X0 := (.color 10 (.witness 21) (.witness 106))
def n3919 : X0 := (.color 6 (.color 8 n1334 n3916) (.color 8 n3916 n1337))
def n3921 : X0 := (.color 6 (.witness 104) (.witness 23))
def n3925 : X0 := (.color 4 n2087 n2087)
def n3931 : X0 := (.edge 15 (.edge 17 (.edge 19 n83 (.color 6 (.color 8 n182 n2087) (.color 8 n2087 n185))) n3675) n3854)
def n3933 : X0 := (.color 15 (.witness 71) (.witness 56))
def n3941 : X0 := (.edge 6 (.edge 13 n1247 (.edge 15 (.edge 17 n83 n3675) n3854)) n3933)
def n3948 : X0 := (.edge 17 (.edge 19 n83 (.color 6 n2087 n2087)) n3921)
def n3951 : X0 := (.color 17 (.witness 23) (.witness 104))
def n3958 : X0 := (.edge 7 (.edge 6 n1102 (.edge 17 (.edge 10 n305 (.edge 5 n12 (.edge 15 (.edge 8 n485 (.color 15 n3865 n3866)) (.color 8 n3116 n3116)))) (.edge 8 (.edge 15 n485 (.edge 9 (.edge 18 n105 (.edge 10 n3873 n2862)) (.edge 19 (.edge 10 n76 n3878) (.edge 4 n3882 n3517)))) (.edge 20 (.edge 4 (.edge 5 n484 (.color 10 n3887 n3888)) (.edge 9 (.edge 10 n35 n3891) (.color 13 n3701 n3702))) n1337)))) (.edge 5 (.edge 17 n12 (.edge 20 (.edge 4 n484 (.edge 9 (.edge 10 n35 (.edge 18 n3903 n2396)) (.edge 19 (.edge 18 n129 n3907) n3809))) (.edge 8 (.edge 9 (.edge 18 n105 (.edge 6 n3913 n3794)) (.color 6 (.color 8 n1334 n3916) (.color 8 n3916 n1337))) n3921))) (.edge 9 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 19 n76 (.edge 20 n35 n3925)) (.edge 6 (.edge 13 n1247 n3931) (.color 8 n3933 n3933)))) (.edge 20 (.edge 10 n35 (.edge 19 (.edge 18 n129 n3941) (.color 6 n182 n185))) (.edge 6 (.edge 13 n1247 (.edge 15 n3948 n3082)) (.color 10 n3951 n3951)))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 17 n2776 n2776)) (.color 15 (.color 18 n243 n2776) (.color 18 n2776 n242))) (.witness 42)))))
def n3966 : X0 := (.edge 13 n7 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 20 n484 n3310) n3453)) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))
def n3967 : X0 := (.color 4 (.color 13 n1218 n2865) (.color 13 n2865 n1221))
def n3969 : X0 := (.edge 3 (.edge 18 n9 n3967) n3882)
def n3971 : X0 := (.color 7 (.witness 84) (.witness 43))
def n3979 : X0 := (.edge 5 n484 (.edge 19 n129 (.edge 1 (.edge 13 n7 (.color 7 (.color 11 n79 n583) (.color 11 n583 n78))) n1185)))
def n3983 : X0 := (.edge 3 (.edge 5 n295 (.color 1 n3322 n3322)) n1022)
def n3990 : X0 := (.edge 13 n7 (.edge 3 (.edge 19 n295 n3310) n2992))
def n3993 : X0 := (.color 1 (.witness 56) (.witness 71))
def n4003 : X0 := (.edge 3 n9 (.edge 19 n129 (.edge 1 (.edge 13 n7 n1416) n1185)))
def n4006 : X0 := (.color 1 (.color 11 (.witness 50) n417) (.color 11 n417 (.witness 77)))
def n4010 : X0 := (.edge 3 (.edge 5 n295 n4006) (.color 1 n2855 n2855))
def n4016 : X0 := (.edge 13 n7 (.edge 5 (.edge 19 n295 n3310) n3635))
def n4021 : X0 := (.color 1 (.witness 104) (.witness 23))
def n4032 : X0 := (.edge 15 (.edge 17 (.edge 19 n83 (.color 1 (.color 3 n182 n507) (.color 3 n507 n185))) n3626) n3993)
def n4041 : X0 := (.edge 1 (.edge 13 n7 (.edge 15 (.edge 17 n83 n3626) n3993)) n3933)
def n4048 : X0 := (.edge 17 (.edge 19 n83 (.color 1 n507 n507)) n4021)
def n4060 : X0 := (.edge 8 (.edge 15 n485 (.edge 10 (.edge 19 n76 (.edge 17 n305 (.edge 9 (.edge 18 n105 n3621) (.edge 4 (.edge 1 n3966 n3969) n3971)))) (.edge 18 (.edge 9 n105 (.edge 4 (.edge 3 n9 (.edge 20 n3979 n1022)) (.edge 19 (.edge 20 n129 n3983) n3971))) (.edge 4 (.edge 5 (.edge 20 n484 (.edge 1 n3990 n2852)) n3993) (.color 1 n1309 n1309))))) (.edge 10 (.edge 17 n305 (.edge 20 (.edge 9 n35 (.edge 4 (.edge 5 n484 (.edge 18 n4003 n4006)) (.edge 19 (.edge 18 n129 n4010) n3971))) (.edge 3 (.edge 4 (.edge 18 n9 (.edge 1 n4016 n3777)) (.color 1 (.color 3 n1334 n1335) (.color 3 n1335 n1337))) n4021))) (.edge 4 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 19 n295 (.edge 20 n484 n507)) (.edge 1 (.edge 13 n7 n4032) (.color 3 n3933 n3933)))) (.edge 20 (.edge 5 n484 (.edge 19 (.edge 18 n129 n4041) (.color 1 n182 n185))) (.edge 1 (.edge 13 n7 (.edge 15 n4048 n3020)) (.color 5 n3951 n3951)))) (.edge 19 (.edge 3 (.edge 5 n295 (.color 17 n464 n464)) (.color 15 n669 n670)) (.witness 41)))))
def n4062 : X0 := (.color 19 (.witness 43) (.witness 84))
def n4063 : X0 := (.color 17 (.witness 20) n4062)
def n4064 : X0 := (.color 17 n4062 (.witness 107))
def n4072 : X0 := (.edge 9 (.edge 13 n1247 n166) (.color 3 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59))))
def n4081 : X0 := (.edge 4 (.edge 13 n7 n1565) (.color 8 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59))))
def n4089 : X0 := (.edge 4 n7 (.edge 6 (.edge 9 n1247 (.color 15 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59)))) n4021))
def n4091 : X0 := (.color 6 n1334 n3206)
def n4092 : X0 := (.color 6 n3206 n1337)
def n4096 : X0 := (.color 9 n2834 n2834)
def n4097 : X0 := (.edge 4 n7 n4096)
def n4098 : X0 := (.color 11 n567 n2834)
def n4099 : X0 := (.color 11 n2834 n570)
def n4116 : X0 := (.edge 9 n1247 (.edge 8 (.edge 10 n76 (.color 11 (.color 15 n590 (.color 17 (.witness 21) (.witness 106))) (.color 15 (.color 17 (.witness 21) (.witness 106)) n591))) (.edge 15 (.edge 17 n83 n3921) (.color 4 (.witness 68) (.witness 59)))))
def n4123 : X0 := (.edge 8 (.edge 10 n76 (.edge 15 (.edge 17 n83 n3794) n1191)) (.color 11 (.color 15 n567 n3951) (.color 15 n3951 n570)))
def n4128 : X0 := (.color 8 (.color 15 n577 n3335) (.color 15 n3335 n578))
def n4134 : X0 := (.edge 6 (.edge 13 n1247 n3553) (.edge 15 (.edge 17 n83 n4021) n2807))
def n4136 : X0 := (.color 15 (.witness 68) (.witness 59))
def n4144 : X0 := (.edge 9 (.edge 13 n1247 n632) (.color 8 (.color 15 (.witness 68) n4062) (.color 15 n4062 (.witness 59))))
def n4154 : X0 := (.edge 1 (.edge 4 n7 (.color 11 n447 n448)) (.edge 15 (.edge 17 n83 n3777) n2071))
def n4156 : X0 := (.color 3 (.color 15 n577 n3335) (.color 15 n3335 n578))
def n4161 : X0 := (.edge 4 (.edge 13 n7 n1710) (.color 3 (.color 15 (.witness 68) n4062) (.color 15 n4062 (.witness 59))))
def n4167 : X0 := (.color 9 n3770 n3770)
def n4169 : X0 := (.color 11 n386 n3770)
def n4170 : X0 := (.color 11 n3770 n389)
def n4178 : X0 := (.edge 9 n1247 (.color 3 (.color 8 (.witness 68) n4062) (.color 8 n4062 (.witness 59))))
def n4189 : X0 := (.edge 18 (.edge 20 n129 (.edge 3 (.edge 4 n9 (.edge 5 n295 (.edge 8 (.edge 9 n105 (.color 10 n4063 n4064)) (.edge 15 (.edge 17 n83 n1557) (.edge 6 n4072 n1086))))) (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 15 (.edge 17 n83 n148) (.edge 1 n4081 n2351)))) (.edge 15 (.edge 17 n83 (.edge 13 (.edge 1 n4089 n3921) (.color 1 n4091 n4092))) (.edge 13 (.edge 1 (.edge 4 n7 n4096) (.color 6 n4098 n4099)) (.witness 27)))))) (.edge 5 (.edge 3 n295 (.edge 4 (.edge 20 n484 (.edge 13 (.edge 1 n7 (.edge 6 n4116 n4123)) (.color 8 (.color 15 n577 n3335) (.color 15 n3335 n578)))) (.edge 10 (.edge 8 n76 (.edge 9 (.edge 20 n35 n4134) (.color 11 n4136 n4136))) (.edge 15 (.edge 17 n83 (.edge 6 n4144 n782)) n1618)))) (.edge 10 (.edge 8 n76 (.edge 9 (.edge 20 n35 (.edge 13 (.edge 6 n1247 n4154) n4156)) (.edge 15 (.edge 17 n83 (.edge 1 n4161 n1872)) n244))) (.edge 15 (.edge 17 n83 (.edge 13 (.edge 1 (.edge 4 n7 n4167) (.color 6 n4169 n4170)) (.witness 52))) (.edge 13 (.edge 1 (.edge 4 n7 (.edge 6 n4178 n3993)) n3854) (.color 1 (.color 6 (.witness 56) (.color 11 n261 n260)) (.color 6 (.color 11 n261 n260) (.witness 71))))))))
def n4191 : X0 := (.edge 20 (.edge 5 n484 n2087) (.color 11 (.color 15 n567 n3951) (.color 15 n3951 n570)))
def n4195 : X0 := (.edge 10 n35 (.color 11 n3933 n3933))
def n4200 : X0 := (.color 4 (.witness 84) (.witness 43))
def n4207 : X0 := (.edge 10 n35 (.color 1 (.color 6 n182 n2931) (.color 6 n2931 n185)))
def n4219 : X0 := (.color 9 (.witness 84) (.witness 43))
def n4224 : X0 := (.edge 4 (.edge 13 (.edge 1 n7 (.edge 9 (.edge 6 n1247 (.edge 18 (.edge 3 n9 (.edge 8 n105 n4191)) (.edge 20 (.edge 5 n484 n4195) n2845))) (.color 3 n4200 n4200))) (.edge 18 (.edge 3 n9 (.edge 9 (.edge 8 n105 (.edge 20 (.edge 5 n484 n4207) (.color 11 n3552 n3552))) (.color 1 n4200 n4200))) (.color 4 (.color 9 (.witness 84) n3559) (.color 9 n3559 (.witness 43))))) (.edge 9 (.edge 6 (.edge 13 n1247 n4219) (.color 8 n4219 n4219)) (.witness 43)))
def n4233 : X0 := (.edge 15 (.edge 2 n5 (.edge 7 n485 (.color 15 (.witness 103) (.witness 24)))) (.witness 24))
def n4237 : X0 := (.color 2 (.witness 18) (.witness 109))
def n4241 : X0 := (.edge 16 n330 (.color 2 n1299 n1299))
def n4242 : X0 := (.color 6 n1299 n1299)
def n4250 : X0 := (.color 6 (.color 7 (.witness 20) (.witness 107)) (.color 7 (.witness 20) (.witness 107)))
def n4254 : X0 := (.edge 13 n1247 (.color 1 n1557 n1557))
def n4263 : X0 := (.color 3 (.witness 108) (.witness 19))
def n4273 : X0 := (.edge 10 (.edge 14 n1360 (.edge 17 n305 (.color 1 (.color 2 (.witness 18) n4263) (.color 2 n4263 (.witness 109))))) (.color 6 (.color 7 n38 (.color 9 n152 n153)) (.color 7 (.color 9 n152 n153) n37)))
def n4277 : X0 := (.color 10 n152 n153)
def n4285 : X0 := (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 1 n4 (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 6 n1103 n4233))) (.edge 15 (.edge 16 n110 (.edge 17 n83 n4237)) (.edge 7 (.edge 9 n4241 n4242) (.witness 26))))))) (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 2 n5 (.edge 8 (.edge 9 n105 (.edge 10 n76 n4250)) (.edge 6 (.edge 9 n4254 n1557) (.witness 22)))))) (.edge 8 (.edge 9 n105 (.edge 10 n76 (.witness 28))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 16 n330 n4273) n1989)) (.color 6 (.color 7 n38 (.color 10 n152 n153)) (.color 7 (.color 10 n152 n153) n37))) n413))))
def n4288 : X0 := (.color 7 (.witness 17) (.witness 110))
def n4291 : X0 := (.edge 16 n8 n138)
def n4292 : X0 := (.color 1 n138 n138)
def n4299 : X0 := (.edge 13 n7 n148)
def n4305 : X0 := (.color 8 (.witness 108) (.witness 19))
def n4311 : X0 := (.color 4 (.witness 28) (.witness 99))
def n4315 : X0 := (.edge 5 (.edge 14 n11 (.edge 17 n12 (.color 6 (.color 7 (.witness 17) n4305) (.color 7 n4305 (.witness 110))))) (.color 1 (.color 2 n590 n4311) (.color 2 n4311 n591)))
def n4319 : X0 := (.color 5 (.witness 28) (.witness 99))
def n4327 : X0 := (.edge 10 n76 (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 6 n1103 (.edge 15 (.edge 16 n110 (.edge 17 n83 n4288)) (.edge 2 (.edge 4 n4291 n4292) (.witness 25)))))) (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 7 n485 (.edge 1 (.edge 4 n4299 n148) (.witness 21))))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 n4315) n592)) (.color 1 (.color 2 n590 n4319) (.color 2 n4319 n591))) n2763))))
def n4331 : X0 := (.color 12 (.witness 99) (.witness 28))
def n4341 : X0 := (.edge 17 (.edge 5 n12 (.edge 10 n305 (.color 1 (.color 6 (.witness 24) n4331) (.color 6 n4331 (.witness 103))))) (.color 2 (.color 7 n577 (.color 16 (.witness 19) (.witness 108))) (.color 7 (.color 16 (.witness 19) (.witness 108)) n578)))
def n4346 : X0 := (.color 17 (.witness 19) (.witness 108))
def n4349 : X0 := (.color 2 (.color 7 n577 n4346) (.color 7 n4346 n578))
def n4354 : X0 := (.edge 13 n106 (.edge 14 n77 (.edge 15 (.edge 16 n110 (.edge 17 n83 (.witness 19))) (.edge 2 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 9 n330 n4341) (.color 1 n3082 n3082))) (.color 2 (.color 7 n577 n4346) (.color 7 n4346 n578))) n3020))))
def n4355 : X0 := (.color 15 (.witness 99) (.witness 28))
def n4365 : X0 := (.edge 14 (.edge 5 n11 (.edge 10 n1360 (.color 2 (.color 7 (.witness 20) n4355) (.color 7 n4355 (.witness 107))))) (.color 1 (.color 6 n1334 (.color 13 (.witness 19) (.witness 108))) (.color 6 (.color 13 (.witness 19) (.witness 108)) n1337)))
def n4369 : X0 := (.color 14 (.witness 19) (.witness 108))
def n4382 : X0 := (.edge 6 (.edge 14 n1360 n4349) (.edge 7 (.edge 17 n305 n4021) (.color 1 (.color 2 n567 n568) (.color 2 n568 n570))))
def n4383 : X0 := (.color 18 n261 n260)
def n4392 : X0 := (.edge 6 n1360 (.edge 7 (.edge 17 n305 (.edge 9 (.edge 16 n330 n4021) n421)) (.color 1 n567 n570)))
def n4398 : X0 := (.edge 7 (.edge 9 (.edge 16 n330 n4383) n592) (.color 1 (.color 6 n567 n2913) (.color 6 n2913 n570)))
def n4404 : X0 := (.color 6 n3020 n3020)
def n4409 : X0 := (.edge 10 n305 (.edge 9 (.edge 16 n330 (.edge 6 (.edge 13 n1247 n4404) n702)) n592))
def n4412 : X0 := (.color 1 (.color 6 n567 n2834) (.color 6 n2834 n570))
def n4415 : X0 := (.edge 13 n1247 (.color 2 (.color 7 n577 (.color 16 (.witness 19) (.witness 108))) (.color 7 (.color 16 (.witness 19) (.witness 108)) n578)))
def n4417 : X0 := (.edge 7 (.edge 16 n330 n4021) (.color 1 (.color 2 n567 n676) (.color 2 n676 n570)))
def n4419 : X0 := (.color 18 (.witness 76) (.witness 51))
def n4424 : X0 := (.edge 16 n330 (.edge 10 (.edge 14 n1360 n4349) (.color 6 (.color 7 n38 (.color 9 n152 n153)) (.color 7 (.color 9 n152 n153) n37))))
def n4431 : X0 := (.edge 10 n305 n2763)
def n4437 : X0 := (.edge 6 (.edge 10 (.edge 14 n1360 n4419) n2763) (.color 2 (.color 7 n567 n3383) (.color 7 n3383 n570)))
def n4444 : X0 := (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 10 (.edge 14 n1360 n3082) n2207)) (.edge 10 (.edge 14 n1360 n4419) n2763)) (.color 2 n567 n570))
def n4452 : X0 := (.edge 6 (.edge 14 n1360 (.edge 9 (.edge 13 n1247 n3082) n1996)) (.color 2 n567 n570))
def n4455 : X0 := (.edge 9 (.edge 13 n1247 n4383) n2763)
def n4458 : X0 := (.color 2 (.color 7 n567 n3951) (.color 7 n3951 n570))
def n4466 : X0 := (.edge 10 (.edge 14 n1360 n3020) (.color 6 (.color 7 n567 n1316) (.color 7 n1316 n570)))
def n4477 : X0 := (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 1 (.edge 13 (.edge 4 n7 (.edge 6 (.edge 9 n1247 n4365) n4021)) (.color 1 (.color 6 n1334 n4369) (.color 6 n4369 n1337))) n3921))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 (.edge 5 (.edge 14 n11 n4349) (.edge 10 n4382 n4383))) (.edge 14 (.edge 5 n11 (.edge 10 n4392 n4398)) n3020))) (.edge 5 (.edge 14 n11 (.edge 17 (.edge 2 n12 (.edge 7 n4409 n4412)) (.edge 9 (.edge 6 n4415 n4417) n4419))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 n4424 n1989)) (.color 6 (.color 7 n38 n4277) (.color 7 n4277 n37))) n413))) (.edge 2 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.edge 17 n4431 n4437)) (.edge 5 (.edge 17 n12 n4444) n1989))) (.edge 17 (.edge 5 n12 (.edge 10 (.edge 7 n305 n4452) (.edge 6 n4455 n4458))) n3921)) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 16 n330 n4466) (.color 6 n567 n570))) (.color 6 (.color 7 n567 n1402) (.color 7 n1402 n570))) (.color 7 n567 n570)))))
def n4483 : X0 := (.color 20 (.witness 31) (.witness 96))
def n4490 : X0 := (.edge 20 (.edge 5 n484 (.edge 10 n35 (.color 14 (.color 17 (.witness 32) n4483) (.color 17 n4483 (.witness 95))))) n570)
def n4494 : X0 := (.color 13 (.witness 83) (.witness 44))
def n4500 : X0 := (.edge 5 n12 (.color 10 (.color 14 n182 n3951) (.color 14 n3951 n185)))
def n4501 : X0 := (.color 7 (.color 15 n567 n3951) (.color 15 n3951 n570))
def n4508 : X0 := (.color 4 (.witness 92) (.witness 35))
def n4512 : X0 := (.edge 14 n1360 (.color 5 n1402 n1402))
def n4513 : X0 := (.color 7 n2658 n2659)
def n4520 : X0 := (.edge 15 n485 (.color 2 n1185 n1185))
def n4521 : X0 := (.color 6 n1185 n1185)
def n4529 : X0 := (.edge 14 n1360 (.edge 8 (.edge 15 n485 (.color 2 n4508 n4508)) n3921))
def n4535 : X0 := (.edge 5 (.edge 17 n12 n3921) (.color 6 n4494 n4494))
def n4536 : X0 := (.color 7 n1570 n1570)
def n4542 : X0 := (.edge 14 n1360 n4200)
def n4544 : X0 := (.color 18 (.witness 15) (.witness 112))
def n4545 : X0 := (.color 15 n567 n4544)
def n4546 : X0 := (.color 15 n4544 n570)
def n4554 : X0 := (.edge 12 n106 (.edge 9 (.edge 6 n1247 (.edge 8 n105 (.edge 16 (.edge 2 n8 (.edge 7 n330 (.edge 15 n110 n4490))) (.edge 20 (.edge 5 n484 (.edge 10 n35 n4494)) (.edge 17 (.edge 2 n4500 n4501) n1337))))) (.edge 16 (.edge 2 n8 (.edge 15 n110 (.edge 20 (.edge 14 n36 (.edge 17 n44 n4508)) (.edge 10 (.edge 6 n4512 n4513) n591)))) (.edge 20 (.edge 5 n484 (.edge 14 n36 (.edge 7 (.edge 8 n4520 n4521) (.witness 42)))) (.edge 7 (.edge 10 (.edge 17 n305 (.edge 6 n4529 n3880)) (.edge 8 (.edge 15 n485 n2763) (.edge 2 n4535 n4536))) (.edge 2 (.edge 5 (.edge 17 n12 n3919) (.color 6 n2758 n2759)) (.edge 6 (.edge 10 n4542 n1570) (.color 8 n4545 n4546))))))))
def n4556 : X0 := (.color 16 (.witness 83) (.witness 44))
def n4559 : X0 := (.color 6 (.color 12 n567 n2913) (.color 12 n2913 n570))
def n4566 : X0 := (.edge 12 n1103 (.color 1 n1585 n1585))
def n4574 : X0 := (.edge 17 n305 (.edge 8 (.edge 12 n1103 (.color 1 n4508 n4508)) n4404))
def n4575 : X0 := (.color 6 n3025 n3025)
def n4580 : X0 := (.edge 5 (.edge 14 n11 n1565) (.color 7 n4556 n4556))
def n4585 : X0 := (.edge 17 n305 n2927)
def n4587 : X0 := (.color 12 n567 n4544)
def n4588 : X0 := (.color 12 n4544 n570)
def n4596 : X0 := (.edge 2 n8 (.edge 15 n110 (.edge 9 (.edge 7 n330 (.edge 8 n105 (.edge 20 (.edge 5 n484 (.edge 10 n35 n4556)) (.edge 14 (.edge 1 n3480 n4559) n578)))) (.edge 20 (.edge 5 n484 (.edge 17 n44 (.edge 6 (.edge 8 n4566 n1585) (.witness 38)))) (.edge 6 (.edge 10 (.edge 14 n1360 (.edge 7 n4574 n4575)) (.edge 8 (.edge 12 n1103 n592) (.edge 1 n4580 n2455))) (.edge 1 (.edge 5 n3431 (.color 7 n584 n585)) (.edge 7 (.edge 10 n4585 n1239) (.color 8 n4587 n4588))))))))
def n4600 : X0 := (.edge 1 n11 (.edge 2 (.edge 17 n12 (.color 6 (.color 7 (.witness 21) (.witness 106)) (.color 7 (.witness 21) (.witness 106)))) n4536))
def n4605 : X0 := (.edge 15 n485 (.edge 17 (.edge 2 n12 (.edge 10 n305 n592)) n4305))
def n4608 : X0 := (.edge 2 (.edge 17 n12 (.color 6 n4305 n4305)) (.color 1 n4200 n4200))
def n4613 : X0 := (.edge 2 n12 (.edge 10 n305 (.color 1 n1034 n1035)))
def n4616 : X0 := (.edge 1 (.edge 14 n11 (.color 7 n4305 n4305)) (.color 2 n2927 n2927))
def n4627 : X0 := (.edge 2 n12 (.edge 7 n305 (.color 12 n4545 n4546)))
def n4630 : X0 := (.color 5 (.witness 44) (.witness 83))
def n4646 : X0 := (.edge 14 n1360 (.edge 17 n305 (.color 1 (.color 2 (.witness 34) n4508) (.color 2 n4508 (.witness 93)))))
def n4647 : X0 := (.color 8 (.witness 44) (.witness 83))
def n4650 : X0 := (.color 6 (.color 7 n79 n4647) (.color 7 n4647 n78))
def n4657 : X0 := (.color 10 (.witness 44) (.witness 83))
def n4661 : X0 := (.color 7 (.color 9 n79 n4657) (.color 9 n4657 n78))
def n4665 : X0 := (.edge 5 (.edge 20 n484 (.edge 8 (.edge 9 n105 (.edge 6 (.edge 12 (.triangle 16) (.edge 14 (.edge 10 n1360 n4600) (.edge 7 n4605 n4608))) (.edge 7 (.edge 15 n485 (.edge 17 n4613 n4616)) (.edge 1 (.edge 14 n11 n646) (.color 2 n2360 n2361))))) (.edge 14 (.edge 1 n11 (.edge 10 (.edge 6 n1360 (.edge 17 n4627 n2858)) (.color 2 (.color 4 n456 n4630) (.color 4 n4630 n459)))) (.color 5 (.color 10 (.witness 44) n4346) (.color 10 n4346 (.witness 83)))))) (.edge 8 (.edge 9 n105 (.edge 6 (.edge 12 (.triangle 16) (.edge 7 (.edge 15 n485 (.edge 10 n4646 n4650)) n2550)) n554)) (.edge 10 (.edge 6 (.edge 14 n1360 n4657) (.color 7 (.color 9 (.witness 81) n4657) (.color 9 n4657 (.witness 46)))) (.witness 44))))
def n4669 : X0 := (.color 9 (.witness 92) (.witness 35))
def n4672 : X0 := (.edge 14 n11 n676)
def n4673 : X0 := (.color 2 (.color 3 n567 n676) (.color 3 n676 n570))
def n4679 : X0 := (.edge 15 n5 n183)
def n4680 : X0 := (.color 1 n183 n183)
def n4688 : X0 := (.edge 14 n11 (.edge 3 (.edge 15 n5 (.color 7 n4669 n4669)) n4021))
def n4693 : X0 := (.edge 10 (.edge 17 n305 n4021) (.color 1 n4494 n4494))
def n4697 : X0 := (.color 7 (.color 9 n440 (.color 10 n178 n175)) (.color 9 (.color 10 n178 n175) n441))
def n4701 : X0 := (.edge 17 n305 n3777)
def n4710 : X0 := (.edge 6 n1247 (.edge 12 n106 (.edge 16 (.edge 7 n330 (.edge 15 (.triangle 31) (.edge 20 (.edge 14 n36 (.edge 17 n44 n4669)) (.edge 5 (.edge 1 n4672 n4673) n37)))) (.edge 20 (.edge 10 n35 (.edge 14 n36 (.edge 2 (.edge 3 n4679 n4680) (.witness 41)))) (.edge 2 (.edge 5 (.edge 17 n12 (.edge 1 n4688 n3786)) (.edge 3 (.edge 15 n5 n413) (.edge 7 n4693 n2120))) (.edge 1 (.edge 5 (.edge 14 n11 n4697) (.color 7 n447 n448)) (.edge 7 (.edge 10 n4701 n1352) (.color 3 n4545 n4546))))))))
def n4711 : X0 := (.edge 12 n4 n193)
def n4719 : X0 := (.edge 17 n12 (.edge 3 (.edge 12 n4 (.color 6 n4669 n4669)) (.color 1 n3082 n3082)))
def n4724 : X0 := (.edge 10 (.edge 14 n1360 n166) (.color 2 n4556 n4556))
def n4725 : X0 := (.color 1 n1091 n1091)
def n4732 : X0 := (.edge 14 n1360 n3089)
def n4742 : X0 := (.edge 12 n4 (.edge 2 (.edge 15 n5 n413) (.color 7 n447 n448)))
def n4749 : X0 := (.edge 2 (.edge 5 n12 (.edge 3 (.edge 15 n5 n1091) n857)) (.color 9 n429 n432))
def n4752 : X0 := (.edge 3 (.edge 15 n5 (.color 7 n2944 n2944)) n2858)
def n4753 : X0 := (.color 7 (.color 9 n429 n1382) (.color 9 n1382 n432))
def n4760 : X0 := (.edge 3 (.edge 15 n5 n166) (.color 6 (.color 9 n79 n4657) (.color 9 n4657 n78)))
def n4764 : X0 := (.edge 3 (.edge 12 n4 (.color 6 n4219 n4219)) n3552)
def n4765 : X0 := (.color 6 (.color 9 n429 n1382) (.color 9 n1382 n432))
def n4769 : X0 := (.edge 12 n4 n4263)
def n4770 : X0 := (.color 2 n4263 n4263)
def n4780 : X0 := (.edge 14 n11 (.edge 17 n12 (.color 6 (.color 7 (.witness 33) n4669) (.color 7 n4669 (.witness 94)))))
def n4781 : X0 := (.color 3 (.witness 44) (.witness 83))
def n4784 : X0 := (.color 1 (.color 2 n456 n4781) (.color 2 n4781 n459))
def n4795 : X0 := (.edge 16 (.edge 7 n330 (.edge 15 n110 (.edge 20 (.edge 10 n35 (.edge 17 n44 (.edge 1 (.edge 3 n4711 n193) (.witness 37)))) (.edge 1 (.edge 5 (.edge 14 n11 (.edge 2 n4719 n3332)) (.edge 3 (.edge 12 n4 n1989) (.edge 6 n4724 n4725))) (.edge 2 (.edge 5 (.edge 17 n12 n3071) (.color 6 n2015 n2016)) (.edge 6 (.edge 10 n4732 n1605) (.color 3 n4587 n4588))))))) (.edge 10 (.edge 20 n35 (.edge 14 (.edge 6 n1360 (.edge 1 (.edge 5 n11 (.edge 3 n4742 n4661)) (.edge 17 (.edge 7 n305 n4749) (.edge 2 n4752 n4753)))) (.edge 17 (.edge 7 n305 (.edge 2 (.edge 5 n12 n4760) (.edge 1 n4764 n4765))) (.edge 3 (.edge 1 n4769 n4770) (.witness 19))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 5 n4780 n4784)) n662)) (.color 1 (.color 2 n456 n4630) (.color 2 n4630 n459))) n2196)))
def n4812 : X0 := (.edge 6 n1360 (.edge 17 (.edge 2 n12 (.color 7 n429 n432)) (.color 2 (.color 7 n429 n3534) (.color 7 n3534 n432))))
def n4819 : X0 := (.edge 7 (.edge 10 n305 n662) (.color 1 (.color 6 n429 n2841) (.color 6 n2841 n432)))
def n4821 : X0 := (.color 15 n212 n4419)
def n4822 : X0 := (.color 15 n4419 n211)
def n4837 : X0 := (.edge 8 n1103 (.edge 7 (.edge 10 n305 (.edge 16 (.edge 20 n44 n1565) n662)) (.color 16 n2961 n2962)))
def n4842 : X0 := (.edge 7 (.edge 10 n305 (.color 16 n697 n698)) (.edge 16 (.edge 20 n44 n3025) (.color 1 n429 n432)))
def n4845 : X0 := (.color 12 (.witness 35) (.witness 92))
def n4854 : X0 := (.edge 17 (.edge 7 n305 (.edge 16 (.edge 20 n44 n166) n2550)) (.color 1 (.color 6 n1218 n4845) (.color 6 n4845 n1221)))
def n4860 : X0 := (.edge 16 (.edge 20 n44 (.color 1 n4331 n4331)) n554)
def n4872 : X0 := (.edge 2 (.edge 5 n12 n2036) (.edge 16 (.edge 20 n44 n3089) (.color 6 n429 n432)))
def n4877 : X0 := (.edge 20 n44 (.color 6 n4331 n4331))
def n4878 : X0 := (.edge 16 n4877 n2196)
def n4885 : X0 := (.color 14 n3161 n3161)
def n4887 : X0 := (.color 16 n429 n3161)
def n4888 : X0 := (.color 16 n3161 n432)
def n4897 : X0 := (.edge 15 (.edge 16 n110 (.edge 3 (.edge 1 n4 (.edge 2 n5 (.edge 8 (.edge 6 n1103 (.color 7 n429 n432)) (.color 6 (.color 7 n429 n1382) (.color 7 n1382 n432))))) (.edge 8 (.edge 6 n1103 (.edge 7 n485 (.color 1 (.color 2 n429 n646) (.color 2 n646 n432)))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 10 n4812 n2196)) (.edge 17 (.edge 2 n12 n4819) (.color 12 n4821 n4822))) (.color 6 (.color 7 n79 n4657) (.color 7 n4657 n78)))))) (.edge 1 (.edge 3 n4 (.edge 5 (.edge 14 n11 (.edge 17 (.edge 2 n12 (.edge 6 n4837 n4842)) (.color 1 (.color 6 n1218 n4845) (.color 6 n4845 n1221)))) (.edge 6 (.edge 8 n1103 (.edge 10 (.edge 14 n1360 n4854) n4556)) (.edge 17 (.edge 7 (.edge 10 n305 n4860) (.color 2 n224 n224)) n3443)))) (.edge 6 (.edge 8 n1103 (.edge 10 (.edge 14 n1360 (.edge 17 (.edge 7 n305 n4872) n3396)) (.edge 17 (.edge 2 (.edge 5 n12 n4878) (.color 7 n1605 n1605)) n3396))) (.edge 17 (.edge 2 (.edge 5 n12 (.edge 7 (.edge 10 n305 n4885) (.color 2 n4887 n4888))) (.color 7 n4887 n4888)) n1221))))
def n4906 : X0 := (.edge 10 n1360 (.edge 7 (.edge 8 n485 (.edge 13 (.edge 20 n36 n3921) n2196)) (.color 13 (.color 18 n267 n2770) (.color 18 n2770 n270))))
def n4911 : X0 := (.edge 7 (.edge 8 n485 (.color 13 n3701 n3702)) (.edge 13 (.edge 20 n36 n3794) (.color 2 n429 n432)))
def n4914 : X0 := (.color 15 n212 n211)
def n4923 : X0 := (.edge 14 (.edge 6 n1360 (.edge 13 (.edge 20 n36 n4021) n554)) (.color 2 (.color 7 n440 n4914) (.color 7 n4914 n441)))
def n4929 : X0 := (.edge 13 (.edge 20 n36 (.color 2 n4355 n4355)) n2550)
def n4939 : X0 := (.edge 1 (.edge 5 n11 (.color 13 (.color 18 n233 n468) (.color 18 n468 n232))) (.edge 13 (.edge 20 n36 n3777) (.color 7 n429 n432)))
def n4941 : X0 := (.color 6 n3971 n3971)
def n4946 : X0 := (.edge 13 (.edge 20 n36 (.color 7 n4355 n4355)) n662)
def n4961 : X0 := (.edge 16 n110 (.edge 2 (.edge 3 n5 (.edge 5 (.edge 17 n12 (.edge 14 (.edge 1 n11 (.edge 6 n4906 n4911)) (.color 2 (.color 7 n440 n4914) (.color 7 n4914 n441)))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 n4923) n4494)) (.edge 14 (.edge 6 (.edge 10 n1360 n4929) (.color 1 n220 n220)) n524)))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 (.edge 14 (.edge 6 n1360 n4939) n4941)) (.edge 14 (.edge 1 (.edge 5 n11 n4946) n1602) n1794))) (.edge 14 (.edge 1 (.edge 5 n11 (.edge 6 (.edge 10 n1360 n3612) (.color 1 n3764 n3765))) (.color 6 n3764 n3765)) n441))))
def n4967 : X0 := (.edge 20 (.edge 13 n36 (.color 16 n429 n432)) (.color 3 (.color 8 n567 n4544) (.color 8 n4544 n570)))
def n4971 : X0 := (.edge 16 n44 (.color 6 (.color 7 n429 n1198) (.color 7 n1198 n432)))
def n4983 : X0 := (.edge 16 n44 (.color 1 (.color 2 n429 n430) (.color 2 n430 n432)))
def n4987 : X0 := (.color 1 (.color 13 n1218 (.color 14 n212 n211)) (.color 13 (.color 14 n212 n211) n1221))
def n4996 : X0 := (.color 17 (.witness 35) (.witness 92))
def n5004 : X0 := (.edge 14 (.edge 5 (.edge 1 n11 (.edge 17 (.edge 2 n12 (.edge 10 (.edge 6 n1360 (.edge 7 n305 n4967)) (.edge 20 (.edge 13 n36 n4971) n1598))) (.color 6 (.color 13 n1218 (.color 14 n212 n211)) (.color 13 (.color 14 n212 n211) n1221)))) (.edge 10 (.edge 6 n1360 (.edge 17 (.edge 7 n305 (.edge 20 (.edge 13 n36 n4983) n216)) n4987)) (.color 14 (.color 17 n212 (.color 20 n152 n153)) (.color 17 (.color 20 n152 n153) n211)))) (.edge 17 (.edge 2 (.edge 5 n12 (.color 10 n4996 n4996)) (.color 7 (.color 16 n440 n4996) (.color 16 n4996 n441))) n212))
def n5017 : X0 := (.edge 20 (.edge 4 n484 (.edge 9 n35 (.color 13 (.color 16 (.witness 64) n4483) (.color 16 n4483 (.witness 63))))) n570)
def n5021 : X0 := (.color 13 (.witness 72) (.witness 55))
def n5027 : X0 := (.edge 4 n8 (.color 9 (.color 13 (.witness 72) n3383) (.color 13 n3383 (.witness 55))))
def n5028 : X0 := (.color 7 (.color 15 n567 n3383) (.color 15 n3383 n570))
def n5035 : X0 := (.color 4 n903 n905)
def n5039 : X0 := (.edge 13 n1247 (.color 4 n1316 n1316))
def n5040 : X0 := (.color 7 (.color 8 n567 n1316) (.color 8 n1316 n570))
def n5047 : X0 := (.edge 15 n485 (.color 2 n1213 n1213))
def n5048 : X0 := (.color 6 n1213 n1213)
def n5053 : X0 := (.color 5 (.witness 60) (.witness 67))
def n5059 : X0 := (.edge 13 n1247 (.edge 8 (.edge 15 n485 (.color 2 (.color 4 n903 n5053) (.color 4 n5053 n905))) n3921))
def n5063 : X0 := (.color 14 (.witness 51) (.witness 76))
def n5064 : X0 := (.color 13 (.witness 72) n5063)
def n5065 : X0 := (.color 13 n5063 (.witness 55))
def n5067 : X0 := (.edge 4 (.edge 16 n8 n3921) (.color 6 n5064 n5065))
def n5074 : X0 := (.edge 13 n1247 (.color 4 n267 n270))
def n5076 : X0 := (.color 19 (.witness 15) (.witness 112))
def n5077 : X0 := (.color 15 n567 n5076)
def n5078 : X0 := (.color 15 n5076 n570)
def n5086 : X0 := (.edge 12 n77 (.edge 10 (.edge 6 n1360 (.edge 8 n76 (.edge 17 (.edge 2 n12 (.edge 7 n305 (.edge 15 n83 n5017))) (.edge 20 (.edge 4 n484 (.edge 9 n35 n5021)) (.edge 16 (.edge 2 n5027 n5028) n1337))))) (.edge 17 (.edge 2 n12 (.edge 15 n83 (.edge 20 (.edge 13 n36 (.edge 16 n44 n5035)) (.edge 9 (.edge 6 n5039 n5040) n591)))) (.edge 20 (.edge 4 n484 (.edge 13 n36 (.edge 7 (.edge 8 n5047 n5048) (.witness 53)))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 6 n5059 n3880)) (.edge 8 (.edge 15 n485 n2763) (.edge 2 n5067 n4536))) (.edge 2 (.edge 4 (.edge 16 n8 n3686) (.color 6 n2161 n2161)) (.edge 6 (.edge 9 n5074 n1570) (.color 8 n5077 n5078))))))))
def n5088 : X0 := (.color 15 (.color 16 n429 n432) (.color 16 n429 n432))
def n5094 : X0 := (.edge 3 n5 (.color 8 (.color 12 (.witness 72) n3534) (.color 12 n3534 (.witness 55))))
def n5095 : X0 := (.color 7 n3534 n3534)
def n5102 : X0 := (.edge 12 n1103 (.color 3 n1198 n1198))
def n5103 : X0 := (.color 7 n1198 n1198)
def n5113 : X0 := (.edge 12 n1103 (.edge 9 (.edge 16 n330 (.color 2 (.color 3 n903 n5053) (.color 3 n5053 n905))) n3396))
def n5116 : X0 := (.color 7 (.color 8 (.witness 37) n2944) (.color 8 n2944 (.witness 90)))
def n5124 : X0 := (.edge 3 (.edge 15 n5 n3396) (.color 6 (.color 12 (.witness 72) n5063) (.color 12 n5063 (.witness 55))))
def n5127 : X0 := (.color 7 (.color 15 (.witness 37) n1605) (.color 15 n1605 (.witness 90)))
def n5132 : X0 := (.edge 12 n1103 n1826)
def n5134 : X0 := (.color 20 (.witness 15) (.witness 112))
def n5135 : X0 := (.color 16 n429 n5134)
def n5136 : X0 := (.color 16 n5134 n432)
def n5144 : X0 := (.edge 4 n484 (.edge 13 (.triangle 30) (.edge 10 (.edge 6 (.triangle 18) (.edge 9 n35 (.edge 17 (.edge 2 n12 (.edge 7 n305 n5088)) (.edge 15 (.edge 2 n5094 n5095) (.witness 39))))) (.edge 17 (.edge 2 n12 (.edge 16 n44 (.edge 8 (.edge 6 n5102 n5103) (.witness 45)))) (.edge 7 (.edge 8 (.edge 15 (.triangle 19) (.edge 6 n5113 n5116)) (.edge 9 (.edge 16 n330 n2196) (.edge 2 n5124 n5127))) (.edge 2 (.edge 3 (.edge 15 n5 n3406) (.color 6 n2292 n2292)) (.edge 6 (.edge 8 n5132 n1921) (.color 9 n5135 n5136))))))))
def n5145 : X0 := (.edge 3 n5 (.edge 4 (.edge 16 n8 n3686) (.color 6 n2161 n2161)))
def n5150 : X0 := (.edge 13 n1247 (.edge 16 (.edge 4 n8 (.edge 7 n330 n3408)) n2799))
def n5155 : X0 := (.edge 4 (.edge 16 n8 n2799) (.color 2 (.color 3 n590 n4319) (.color 3 n4319 n591)))
def n5161 : X0 := (.edge 4 n8 (.edge 7 n330 (.color 2 n1921 n1921)))
def n5163 : X0 := (.edge 3 (.edge 15 n5 n2799) (.color 2 (.color 4 n456 n4630) (.color 4 n4630 n459)))
def n5173 : X0 := (.edge 4 n8 (.edge 9 n330 (.color 12 n5064 n5065)))
def n5176 : X0 := (.color 2 (.witness 112) (.witness 15))
def n5188 : X0 := (.edge 13 n1247 (.edge 16 n330 (.color 3 (.color 4 n903 n5053) (.color 4 n5053 n905))))
def n5191 : X0 := (.color 6 (.witness 112) (.witness 15))
def n5199 : X0 := (.color 7 (.witness 112) (.witness 15))
def n5204 : X0 := (.edge 2 (.edge 17 n12 (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 12 (.triangle 16) (.edge 15 (.edge 7 n485 n5145) (.edge 9 n5150 n5155))) (.edge 9 (.edge 13 (.triangle 17) (.edge 16 n5161 n5163)) (.edge 3 (.edge 15 n5 n1953) n1953)))) (.edge 15 (.edge 3 n5 (.edge 7 (.edge 8 n485 (.edge 16 n5173 n2858)) n5176)) (.color 2 (.color 7 (.witness 112) (.color 16 (.witness 7) (.witness 120))) (.color 7 (.color 16 (.witness 7) (.witness 120)) (.witness 15)))))) (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 12 (.triangle 16) (.edge 7 (.edge 15 n485 (.edge 9 n5188 n1598)) n5191)) (.color 6 (.color 7 (.witness 112) n1818) (.color 7 n1818 (.witness 15))))) (.edge 7 (.edge 8 (.edge 15 n485 n5199) n5199) (.witness 15))))
def n5208 : X0 := (.color 16 (.witness 68) (.witness 59))
def n5211 : X0 := (.color 6 (.color 12 n567 n2834) (.color 12 n2834 n570))
def n5218 : X0 := (.edge 12 n1103 (.color 1 n1618 n1618))
def n5226 : X0 := (.edge 16 n330 (.edge 8 (.edge 12 n1103 (.color 1 (.color 4 n903 n5053) (.color 4 n5053 n905))) n4404))
def n5229 : X0 := (.color 17 (.witness 51) (.witness 76))
def n5233 : X0 := (.edge 4 (.edge 13 n7 n1565) (.color 7 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59))))
def n5237 : X0 := (.color 7 (.color 8 n577 n1302) (.color 8 n1302 n578))
def n5240 : X0 := (.edge 16 n330 n1191)
def n5242 : X0 := (.color 12 n567 n5076)
def n5243 : X0 := (.color 12 n5076 n570)
def n5251 : X0 := (.edge 3 n295 (.edge 15 n83 (.edge 10 (.edge 7 n305 (.edge 8 n76 (.edge 20 (.edge 4 n484 (.edge 9 n35 n5208)) (.edge 13 (.edge 1 n4097 n5211) n578)))) (.edge 20 (.edge 4 n484 (.edge 16 n44 (.edge 6 (.edge 8 n5218 n1618) n639))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 n5226 n4575)) (.edge 8 (.edge 12 n1103 n592) (.edge 1 n5233 n2455))) (.edge 1 (.edge 4 (.edge 13 n7 n5237) (.color 7 n687 n687)) (.edge 7 (.edge 9 n5240 n1239) (.color 8 n5242 n5243))))))))
def n5253 : X0 := (.edge 3 n4 (.color 8 n2841 n2841))
def n5254 : X0 := (.color 6 n2841 n2841)
def n5262 : X0 := (.edge 15 n485 (.edge 9 (.edge 13 n1247 (.color 1 (.color 3 n903 n5053) (.color 3 n5053 n905))) n4941))
def n5265 : X0 := (.color 6 (.color 8 n178 n4219) (.color 8 n4219 n175))
def n5273 : X0 := (.edge 3 (.edge 12 n4 n1794) (.color 7 (.color 15 (.witness 68) n5229) (.color 15 n5229 (.witness 59))))
def n5277 : X0 := (.color 7 n842 n842)
def n5280 : X0 := (.edge 15 n485 n1309)
def n5282 : X0 := (.color 13 n429 n5134)
def n5283 : X0 := (.color 13 n5134 n432)
def n5291 : X0 := (.edge 13 n1247 n3310)
def n5296 : X0 := (.edge 1 (.edge 4 (.edge 13 n7 (.color 6 n3310 n3310)) (.color 1 (.color 3 n590 n4319) (.color 3 n4319 n591))) n1598)
def n5303 : X0 := (.edge 1 (.edge 3 (.edge 12 n4 (.edge 4 (.edge 13 n7 n3310) (.color 1 n1309 n1309))) n2992) n2852)
def n5307 : X0 := (.edge 3 (.edge 12 n4 (.edge 4 (.edge 13 n7 n3310) (.color 1 (.color 3 n590 n4319) (.color 3 n4319 n591)))) (.color 1 (.color 12 n590 n1019) (.color 12 n1019 n591)))
def n5313 : X0 := (.edge 1 (.edge 4 n7 (.color 1 n821 n821)) n5199)
def n5317 : X0 := (.edge 3 (.edge 12 n4 (.color 6 n3310 n3310)) (.color 1 (.color 4 n456 n4630) (.color 4 n4630 n459)))
def n5318 : X0 := (.color 3 n2357 n2357)
def n5330 : X0 := (.edge 4 n7 (.edge 9 n1247 (.color 15 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59)))))
def n5334 : X0 := (.color 1 (.color 6 n1735 (.color 12 (.witness 11) (.witness 116))) (.color 6 (.color 12 (.witness 11) (.witness 116)) n1738))
def n5337 : X0 := (.color 1 (.witness 112) (.witness 15))
def n5347 : X0 := (.edge 20 (.edge 4 n484 (.edge 16 n44 (.edge 10 (.edge 7 n305 (.edge 9 n35 (.edge 12 (.edge 1 n5253 n5254) (.witness 43)))) (.edge 6 (.edge 8 (.edge 12 n1103 (.edge 7 n5262 n5265)) (.edge 9 (.edge 13 n1247 n662) (.edge 1 n5273 n2319))) (.edge 1 (.edge 3 (.edge 12 n4 n5277) (.color 7 n657 n657)) (.edge 7 (.edge 8 n5280 n821) (.color 9 n5282 n5283))))))) (.edge 7 (.edge 10 n305 (.edge 8 (.edge 15 n485 (.edge 6 (.edge 12 n1103 (.edge 9 n5291 n5296)) (.edge 9 (.edge 16 n330 n5303) (.edge 1 n5307 n5199)))) (.edge 9 (.edge 16 n330 (.edge 13 (.edge 6 n1247 n5313) (.edge 1 n5317 n5318))) (.edge 1 (.edge 3 (.edge 12 n4 n366) n366) n365)))) (.edge 1 (.edge 12 (.edge 3 n4 (.edge 6 (.edge 8 n1103 (.edge 13 n5330 n5334)) n5337)) (.color 1 (.color 6 n1735 (.color 13 (.witness 11) (.witness 116))) (.color 6 (.color 13 (.witness 11) (.witness 116)) n1738))) n5191)))
def n5353 : X0 := (.color 7 (.witness 116) (.color 16 (.witness 3) (.witness 124)))
def n5354 : X0 := (.color 7 (.color 16 (.witness 3) (.witness 124)) (.witness 11))
def n5363 : X0 := (.edge 15 n485 (.edge 9 n5291 (.color 3 n4508 n4508)))
def n5367 : X0 := (.edge 7 (.edge 16 n330 n4263) n5191)
def n5380 : X0 := (.edge 15 n5 (.edge 7 (.edge 16 n330 (.edge 10 (.edge 20 n35 n4770) n2196)) n3071))
def n5385 : X0 := (.edge 7 (.edge 16 n330 (.color 5 n1382 n1382)) (.edge 10 (.edge 20 n35 n5191) n1921))
def n5388 : X0 := (.color 3 (.witness 76) (.witness 51))
def n5395 : X0 := (.edge 9 (.edge 16 n330 (.edge 10 (.edge 20 n35 n5199) n821)) n5388)
def n5397 : X0 := (.color 10 n386 n5134)
def n5398 : X0 := (.color 10 n5134 n389)
def n5403 : X0 := (.edge 20 n35 n5176)
def n5404 : X0 := (.color 2 n387 n387)
def n5415 : X0 := (.edge 6 (.edge 13 n1247 (.edge 10 (.edge 20 n35 (.color 1 n4263 n4263)) n662)) n4697)
def n5422 : X0 := (.color 9 (.color 16 n440 n3559) (.color 16 n3559 n441))
def n5424 : X0 := (.edge 20 n35 n5337)
def n5425 : X0 := (.color 1 n387 n387)
def n5439 : X0 := (.edge 4 (.edge 20 n484 (.edge 1 (.edge 12 n4 (.edge 13 n7 (.edge 2 (.edge 15 n5 (.color 2 n5353 n5354)) n3310))) (.edge 2 (.edge 15 n5 (.edge 16 n8 n2799)) (.edge 6 (.edge 8 (.edge 12 n1103 (.edge 7 n5363 n5191)) (.edge 9 (.edge 13 n1247 n5367) (.color 3 n2465 n2466))) n5199)))) (.edge 12 (.edge 1 n4 (.edge 6 (.edge 8 n1103 (.edge 9 (.edge 13 n1247 (.edge 2 n5380 n5385)) (.color 2 n5388 n5388))) (.edge 15 (.edge 2 n5 (.edge 7 (.edge 8 n485 n5395) (.color 5 n5397 n5398))) (.edge 9 (.edge 7 (.edge 16 n330 n3814) (.edge 10 n5403 n5404)) n4845)))) (.edge 15 (.edge 2 n5 (.edge 7 (.edge 8 n485 (.edge 9 (.edge 16 n330 n5415) (.color 1 n5388 n5388))) (.edge 9 (.edge 6 (.edge 13 n1247 n5422) (.edge 10 n5424 n5425)) (.color 15 n212 n211)))) (.edge 9 (.edge 6 (.edge 13 n1247 n4669) (.edge 7 (.edge 16 n330 n4669) (.color 8 n4669 n4669))) n212))))
def n5445 : X0 := (.edge 16 n8 (.edge 7 (.edge 15 n485 (.edge 10 (.edge 19 n76 (.color 2 n4508 n4508)) n2763)) n3919))
def n5449 : X0 := (.edge 7 (.edge 15 n485 (.color 5 n1402 n1402)) (.edge 10 (.edge 19 n76 n5191) n1570))
def n5452 : X0 := (.color 4 (.witness 76) (.witness 51))
def n5459 : X0 := (.edge 8 (.edge 15 n485 (.edge 10 (.edge 19 n76 n5199) n1239)) n5452)
def n5461 : X0 := (.color 10 n386 n5076)
def n5462 : X0 := (.color 10 n5076 n389)
def n5467 : X0 := (.edge 19 n76 n5176)
def n5468 : X0 := (.color 2 n534 n534)
def n5478 : X0 := (.edge 6 (.edge 12 n1103 (.edge 10 (.edge 19 n76 (.color 1 n4508 n4508)) n592)) n3023)
def n5484 : X0 := (.edge 19 n76 n5337)
def n5485 : X0 := (.color 1 n534 n534)
def n5498 : X0 := (.edge 20 n484 (.edge 13 (.edge 1 n7 (.edge 6 (.edge 9 n1247 (.edge 8 (.edge 12 n1103 (.edge 2 n5445 n5449)) (.color 2 n5452 n5452))) (.edge 16 (.edge 2 n8 (.edge 7 (.edge 9 n330 n5459) (.color 5 n5461 n5462))) (.edge 8 (.edge 7 (.edge 15 n485 n3201) (.edge 10 n5467 n5468)) n2858)))) (.edge 16 (.edge 2 n8 (.edge 7 (.edge 9 n330 (.edge 8 (.edge 15 n485 n5478) (.color 1 n5452 n5452))) (.edge 8 (.edge 6 (.edge 12 n1103 n4128) (.edge 10 n5484 n5485)) n3552))) (.edge 8 (.edge 6 (.edge 12 n1103 n4305) (.edge 7 (.edge 15 n485 n4305) n4305)) (.witness 19)))))
def n5503 : X0 := (.edge 10 (.edge 19 n76 n4669) (.color 1 (.color 2 n903 n5053) (.color 2 n5053 n905)))
def n5506 : X0 := (.color 1 n3297 n3297)
def n5507 : X0 := (.edge 20 n35 n5506)
def n5512 : X0 := (.color 8 (.witness 76) (.witness 51))
def n5525 : X0 := (.color 9 (.witness 76) (.witness 51))
def n5530 : X0 := (.edge 8 (.edge 6 (.edge 12 n1103 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 15 n485 (.edge 16 n330 n5503)) (.edge 10 (.edge 19 n76 n5507) n632))) n5512)) (.edge 7 (.edge 15 n485 (.edge 9 (.edge 16 n330 (.edge 10 (.edge 19 n76 n3621) (.color 1 n2150 n2150))) (.color 7 n5512 n5512))) (.color 8 (.color 9 (.witness 76) (.color 10 n29 n24)) (.color 9 (.color 10 n29 n24) (.witness 51))))) (.edge 9 (.edge 6 (.edge 13 n1247 n5525) (.color 7 n5525 n5525)) (.witness 51)))
def n5538 : X0 := (.color 4 (.color 9 n211 (.color 20 (.witness 3) (.witness 124))) (.color 9 (.color 20 (.witness 3) (.witness 124)) n212))
def n5541 : X0 := (.edge 13 n7 n4508)
def n5544 : X0 := (.color 2 (.color 3 (.witness 34) n4508) (.color 3 n4508 (.witness 93)))
def n5550 : X0 := (.edge 15 n5 n3297)
def n5555 : X0 := (.color 10 (.witness 60) (.witness 67))
def n5561 : X0 := (.edge 13 n7 (.edge 3 (.edge 15 n5 (.color 6 (.color 8 (.witness 65) n5555) (.color 8 n5555 n13))) n524))
def n5562 : X0 := (.color 3 (.witness 42) (.witness 85))
def n5563 : X0 := (.color 2 n5562 n5562)
def n5566 : X0 := (.color 2 (.color 16 n440 n4996) (.color 16 n4996 n441))
def n5569 : X0 := (.edge 17 (.edge 20 n44 n2270) (.color 6 n5512 n5512))
def n5573 : X0 := (.color 4 (.color 16 n440 n3559) (.color 16 n3559 n441))
def n5577 : X0 := (.edge 20 n44 n5191)
def n5578 : X0 := (.color 6 n1176 n1176)
def n5586 : X0 := (.edge 12 n1103 (.edge 19 n76 (.edge 7 (.edge 15 n485 (.edge 17 n305 (.edge 9 (.edge 13 n1247 (.edge 16 n330 n5538)) (.edge 4 (.edge 1 n5541 n5544) n212)))) (.edge 9 (.edge 13 n1247 (.edge 20 n35 (.edge 2 (.edge 3 n5550 n5506) (.witness 11)))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 1 n5561 n5563)) (.edge 3 (.edge 15 n5 n5566) (.edge 16 n5569 n524))) (.edge 1 (.edge 4 (.edge 13 n7 n5573) (.color 15 n3328 n3328)) (.edge 16 (.edge 17 n5577 n5578) n5562)))))))
def n5594 : X0 := (.edge 12 n4 (.edge 4 (.edge 16 n8 (.color 6 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13))) n166))
def n5599 : X0 := (.color 2 (.color 15 n577 n4346) (.color 15 n4346 n578))
def n5603 : X0 := (.edge 17 (.edge 19 n83 n2270) (.color 6 n5525 n5525))
def n5609 : X0 := (.edge 19 n83 n5191)
def n5610 : X0 := (.color 6 n1290 n1290)
def n5619 : X0 := (.edge 4 n8 (.color 10 n5229 n5229))
def n5623 : X0 := (.edge 1 (.edge 4 (.edge 13 n7 n2550) (.color 2 (.color 15 (.witness 68) n5229) (.color 15 n5229 (.witness 59)))) (.color 6 n2564 n2564))
def n5630 : X0 := (.edge 1 (.edge 3 (.edge 12 n4 (.color 1 (.color 6 n1735 (.color 13 (.witness 11) (.witness 116))) (.color 6 (.color 13 (.witness 11) (.witness 116)) n1738))) (.edge 4 (.edge 13 n7 n5334) n2270)) n5191)
def n5637 : X0 := (.edge 3 (.edge 12 n4 (.color 1 (.color 3 (.witness 42) n4200) (.color 3 n4200 (.witness 85)))) (.edge 4 (.edge 13 n7 n2550) n4136))
def n5643 : X0 := (.edge 1 (.edge 13 n7 n3332) n1750)
def n5646 : X0 := (.edge 3 (.edge 12 n4 n1989) (.color 2 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59))))
def n5647 : X0 := (.color 6 (.color 12 n38 n1983) (.color 12 n1983 n37))
def n5661 : X0 := (.edge 13 n7 (.edge 16 n8 (.color 6 (.color 7 (.witness 65) n5555) (.color 7 n5555 n13))))
def n5664 : X0 := (.color 1 (.color 2 (.witness 50) n5388) (.color 2 n5388 (.witness 77)))
def n5667 : X0 := (.color 1 (.witness 50) (.witness 77))
def n5670 : X0 := (.color 2 (.witness 50) n5452)
def n5671 : X0 := (.color 2 n5452 (.witness 77))
def n5676 : X0 := (.edge 9 (.edge 13 (.triangle 17) (.edge 20 n35 (.edge 7 (.edge 16 n330 (.edge 17 n305 (.edge 3 (.edge 1 n4769 n4770) (.witness 19)))) (.edge 2 (.edge 3 (.edge 15 n5 (.edge 1 n5594 n3079)) (.edge 4 (.edge 16 n8 n5599) (.edge 15 n5603 n166))) (.edge 1 (.edge 3 (.edge 12 n4 n4156) n3552) (.edge 15 (.edge 17 n5609 n5610) n3089)))))) (.edge 17 (.edge 7 n305 (.edge 15 (.edge 19 (.triangle 32) (.edge 2 (.edge 3 n5 (.edge 16 n5619 n5623)) (.edge 16 (.edge 20 n44 n5630) (.edge 1 n5637 n1746)))) (.edge 16 (.edge 20 n44 (.edge 4 (.edge 2 n8 n5643) (.edge 1 n5646 n5647))) (.edge 1 (.edge 3 (.edge 12 n4 n244) n244) (.witness 58))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 n5661 n5664)) n5667)) (.color 1 (.color 2 (.witness 50) n5452) (.color 2 n5452 (.witness 77)))) n2575)))
def n5679 : X0 := (.edge 12 n4 n3015)
def n5688 : X0 := (.edge 16 n8 (.edge 3 (.edge 12 n4 (.color 7 (.color 8 (.witness 65) n5555) (.color 8 n5555 n13))) (.color 1 n2505 n2505)))
def n5693 : X0 := (.edge 14 (.edge 20 n36 n734) (.color 7 n5512 n5512))
def n5700 : X0 := (.edge 20 n36 n5199)
def n5701 : X0 := (.color 7 n1176 n1176)
def n5713 : X0 := (.edge 15 n5 (.edge 4 (.edge 13 n7 (.color 7 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13))) (.color 1 n1962 n1962)))
def n5718 : X0 := (.color 1 (.color 12 n1334 n4369) (.color 12 n4369 n1337))
def n5721 : X0 := (.edge 14 (.edge 19 n77 n734) (.color 7 n5525 n5525))
def n5725 : X0 := (.color 3 (.color 12 n1334 n3182) (.color 12 n3182 n1337))
def n5728 : X0 := (.edge 19 n77 n5199)
def n5729 : X0 := (.color 7 n1290 n1290)
def n5736 : X0 := (.edge 13 n7 n234)
def n5740 : X0 := (.edge 13 (.edge 14 (.edge 20 n36 n413) n5664) (.color 1 n234 n234))
def n5747 : X0 := (.edge 12 (.edge 14 (.edge 19 n77 n554) (.color 1 n5670 n5671)) (.color 1 n234 n234))
def n5751 : X0 := (.color 10 n5063 n5063)
def n5762 : X0 := (.edge 14 (.edge 12 (.edge 19 n77 n3967) (.edge 13 (.edge 20 n36 n3786) n234)) n2575)
def n5766 : X0 := (.edge 12 (.edge 19 n77 (.color 12 n3782 n3782)) (.edge 13 (.edge 20 n36 n413) n234))
def n5776 : X0 := (.edge 12 (.edge 19 n77 (.edge 13 (.edge 20 n36 n2858) n554)) (.color 4 (.color 13 (.witness 72) n3695) (.color 13 n3695 (.witness 55))))
def n5784 : X0 := (.edge 8 (.edge 15 n485 (.edge 19 n76 (.edge 9 (.edge 16 n330 (.edge 20 n35 (.edge 1 (.edge 3 n5679 n3015) (.witness 7)))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 n5688 n3453)) (.edge 3 (.edge 12 n4 n4987) (.edge 13 n5693 n3443))) (.edge 2 (.edge 4 (.edge 16 n8 n3967) (.color 12 n3782 n3782)) (.edge 13 (.edge 14 n5700 n5701) n1395)))))) (.edge 9 (.edge 16 n330 (.edge 20 n35 (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 n5713 n3635)) (.edge 4 (.edge 13 n7 n5718) (.edge 12 n5721 n4021))) (.edge 2 (.edge 3 (.edge 15 n5 n5725) n2858) (.edge 12 (.edge 14 n5728 n5729) n3777))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 n5736 n5740)) n418)) (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 n5747) (.color 1 n558 n558))) (.edge 14 (.edge 12 (.edge 19 n77 n5751) (.color 1 n5064 n5065)) (.witness 51)))) (.edge 2 (.edge 3 (.edge 15 n5 (.edge 4 (.edge 16 n8 n5762) (.edge 14 n5766 n2575))) (.edge 4 (.edge 16 n8 (.edge 14 n5776 n2575)) (.color 12 n5064 n5065))) (.color 12 (.color 13 n233 n1437) (.color 13 n1437 n232))))))
def n5793 : X0 := (.edge 2 (.edge 15 n5 (.edge 4 n5736 n5664)) n5667)
def n5800 : X0 := (.edge 2 (.edge 16 n8 n5599) n3552)
def n5806 : X0 := (.edge 3 n5 (.edge 4 (.edge 16 n8 n2858) n5525))
def n5809 : X0 := (.edge 16 n8 n2071)
def n5816 : X0 := (.edge 16 n8 n4021)
def n5819 : X0 := (.edge 13 n7 n749)
def n5832 : X0 := (.edge 8 n76 (.edge 20 (.edge 9 n35 (.edge 14 (.edge 12 n77 (.edge 13 n36 (.edge 17 (.edge 15 n83 n229) n234))) (.edge 17 (.edge 15 n83 (.edge 16 n44 n244)) (.edge 1 (.edge 3 (.edge 12 n4 n5793) (.color 1 n5670 n5671)) n2575)))) (.edge 12 (.edge 14 n77 (.edge 1 (.edge 3 n4 (.edge 4 (.edge 13 n7 n5800) (.color 12 n255 n256))) (.edge 15 (.edge 17 n83 (.edge 2 n5806 n1290)) (.edge 2 (.edge 4 n5809 n1091) (.color 3 n5242 n5243))))) (.edge 15 (.edge 17 n83 (.edge 2 (.edge 3 n5 (.edge 4 n5816 n2120)) (.edge 1 (.edge 4 n5819 n171) (.color 3 n5077 n5078)))) (.edge 4 (.edge 1 (.edge 13 n7 n568) (.color 2 (.color 3 n567 n568) (.color 3 n568 n570))) n37)))))
def n5833 : X0 := (.edge 2 (.edge 15 n5 n5566) (.color 15 n3328 n3328))
def n5839 : X0 := (.edge 4 n8 (.edge 3 (.edge 15 n5 n4845) n5512))
def n5842 : X0 := (.edge 15 n5 n2591)
def n5849 : X0 := (.edge 15 n5 n3443)
def n5852 : X0 := (.color 2 (.color 15 (.witness 38) n224) (.color 15 n224 (.witness 89)))
def n5855 : X0 := (.edge 12 n4 n745)
def n5869 : X0 := (.edge 16 n8 (.color 8 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13)))
def n5872 : X0 := (.color 2 n1735 (.color 3 (.witness 14) (.witness 113)))
def n5873 : X0 := (.color 2 (.color 3 (.witness 14) (.witness 113)) n1738)
def n5882 : X0 := (.edge 20 (.edge 9 n35 (.edge 13 (.edge 14 n36 (.edge 1 (.edge 4 n7 (.edge 3 (.edge 12 n4 n5833) n285)) (.edge 16 (.edge 17 n44 (.edge 2 n5839 n1176)) (.edge 2 (.edge 3 n5842 n2564) (.color 4 n5282 n5283))))) (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 (.edge 3 n5849 n5852)) (.edge 1 (.edge 3 n5855 n548) (.color 4 n5135 n5136)))) (.edge 3 (.edge 1 (.edge 12 n4 n430) (.color 2 n430 n430)) n78)))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 (.edge 13 n7 n5869) (.color 1 n5872 n5873))) n5337)) (.color 1 (.color 2 n1735 (.color 4 (.witness 14) (.witness 113))) (.color 2 (.color 4 (.witness 14) (.witness 113)) n1738))) n5176))
def n5887 : X0 := (.color 16 (.witness 83) (.color 20 (.witness 12) (.witness 115)))
def n5888 : X0 := (.color 16 (.color 20 (.witness 12) (.witness 115)) (.witness 44))
def n5895 : X0 := (.edge 9 n330 n5229)
def n5900 : X0 := (.edge 17 (.edge 19 n83 (.color 1 (.color 12 n182 n4494) (.color 12 n4494 n185))) n793)
def n5903 : X0 := (.edge 17 (.edge 20 n44 (.color 1 n4331 n4331)) n793)
def n5918 : X0 := (.edge 4 n8 (.edge 14 (.edge 19 n77 (.edge 17 (.edge 20 n44 n734) n3443)) (.edge 17 (.edge 20 n44 (.color 1 (.witness 24) (.witness 103))) n793)))
def n5923 : X0 := (.edge 14 (.edge 19 n77 (.color 7 n584 n585)) (.color 4 (.color 16 n637 n599) (.color 16 n599 n639)))
def n5926 : X0 := (.color 12 (.witness 67) (.witness 60))
def n5933 : X0 := (.edge 16 (.edge 20 n44 (.edge 2 (.edge 4 n8 (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))) n3025)) n3993)
def n5938 : X0 := (.color 9 (.color 16 n79 n278) (.color 16 n278 n78))
def n5940 : X0 := (.edge 20 n44 n5337)
def n5941 : X0 := (.color 1 n2920 n2920)
def n5951 : X0 := (.edge 2 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.color 1 (.color 6 (.witness 24) n4331) (.color 6 n4331 (.witness 103)))) n166)) n4404)
def n5953 : X0 := (.color 6 n1454 n5926)
def n5954 : X0 := (.color 6 n5926 n1455)
def n5960 : X0 := (.color 6 (.color 7 n29 n5525) (.color 7 n5525 n24))
def n5962 : X0 := (.edge 9 n330 n5667)
def n5965 : X0 := (.color 1 (.color 6 n386 n2920) (.color 6 n2920 n389))
def n5968 : X0 := (.color 19 (.witness 44) (.witness 83))
def n5985 : X0 := (.edge 13 (.edge 4 n7 (.edge 6 (.edge 8 n1103 (.edge 9 n1247 (.edge 14 (.edge 19 n77 (.color 13 n5887 n5888)) n5229))) (.edge 14 (.edge 19 n77 (.edge 20 n36 n734)) (.edge 7 (.edge 15 (.edge 8 n485 (.edge 16 n5895 n5900)) (.edge 16 (.edge 9 n330 n5903) n3993)) n275)))) (.edge 8 (.edge 6 n1103 (.edge 7 (.edge 15 n485 (.edge 16 (.edge 9 n330 (.edge 2 n5918 n5923)) (.color 1 n5926 n5926))) (.edge 19 (.edge 14 n77 (.edge 17 (.edge 15 n83 n5933) (.color 1 n2554 n2555))) (.edge 16 (.edge 2 (.edge 4 n8 n5938) (.edge 17 n5940 n5941)) n4647)))) (.edge 19 (.edge 14 n77 (.edge 17 (.edge 15 n83 (.edge 16 (.edge 20 n44 n5951) (.color 1 n5953 n5954))) (.edge 16 (.edge 2 (.edge 4 n8 n5960) (.edge 7 n5962 n5965)) (.color 12 (.color 15 n261 n5968) (.color 15 n5968 n260))))) (.edge 16 (.edge 2 (.edge 4 n8 (.color 9 n4556 n4556)) (.edge 7 (.edge 9 n330 (.color 4 n4556 n4556)) (.color 15 n4556 n4556))) (.witness 44)))))
def n5989 : X0 := (.edge 3 n5 (.edge 17 (.edge 19 n83 (.color 9 n4556 n4556)) (.color 6 n2292 n2292)))
def n5991 : X0 := (.edge 14 (.edge 19 n77 (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242)))
def n5996 : X0 := (.edge 19 (.edge 14 n77 (.edge 15 n83 n3089)) n5191)
def n6004 : X0 := (.edge 2 (.edge 3 n5 (.color 12 (.color 15 n261 n5968) (.color 15 n5968 n260))) (.color 6 (.color 7 n386 n1290) (.color 7 n1290 n389)))
def n6016 : X0 := (.edge 2 (.edge 4 n8 n5124) (.color 6 (.color 12 n233 n1437) (.color 12 n1437 n232)))
def n6024 : X0 := (.edge 19 n83 (.color 6 (.color 12 n182 n4494) (.color 12 n4494 n185)))
def n6035 : X0 := (.edge 8 n1103 (.edge 9 (.edge 13 n1247 (.edge 16 (.edge 7 n330 (.edge 2 (.edge 4 n8 (.edge 15 n5989 n5991)) (.edge 17 (.edge 20 n44 n5996) (.color 6 n2920 n2920)))) (.edge 19 (.edge 14 n77 (.edge 15 (.edge 17 n83 n6004) n3854)) (.color 2 n4781 n4781)))) (.edge 14 (.edge 19 n77 (.edge 20 (.edge 13 n36 (.edge 16 (.edge 17 n44 n6016) (.color 2 n4781 n4781))) n1953)) (.edge 2 (.edge 15 (.edge 3 n5 (.edge 16 (.edge 4 n8 n5229) (.edge 17 n6024 n2575))) (.edge 16 (.edge 4 n8 (.edge 17 n4877 n2575)) n3854)) n1636))))
def n6040 : X0 := (.edge 7 (.edge 9 n330 (.edge 15 n5094 n1221)) (.edge 3 (.edge 15 n5 n2415) n2292))
def n6044 : X0 := (.edge 9 n330 (.edge 8 (.edge 15 n485 n1395) n558))
def n6048 : X0 := (.color 7 n4647 n4647)
def n6050 : X0 := (.edge 8 n485 n4781)
def n6053 : X0 := (.color 4 (.color 9 n429 n5134) (.color 9 n5134 n432))
def n6061 : X0 := (.edge 16 (.edge 4 n8 n734) (.color 12 n4494 n4494))
def n6065 : X0 := (.edge 9 n330 n4331)
def n6068 : X0 := (.color 14 n1454 n1455)
def n6105 : X0 := (.edge 14 (.edge 19 n77 (.edge 20 (.edge 13 n36 (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 n6040) (.edge 7 n6044 n2920))) (.edge 15 (.edge 2 (.edge 3 n5 n6048) (.edge 7 n6050 n6053)) n5926))) (.edge 2 (.edge 15 (.edge 3 n5 (.edge 7 (.edge 8 n485 n6061) n5176)) (.edge 16 (.edge 4 n8 (.edge 7 n6065 n5176)) (.color 12 (.color 13 n261 n6068) (.color 13 n6068 n260)))) n5199))) (.edge 15 (.edge 2 (.edge 3 n5 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 8 n485 n5895) n275)) (.edge 7 (.edge 8 n485 (.color 12 n3933 n3933)) (.color 2 n3933 n3933)))) (.edge 7 (.edge 8 n485 (.edge 16 (.edge 9 n330 n1636) (.color 7 n3933 n3933))) (.color 15 (.color 16 n1455 (.color 17 n386 n389)) (.color 16 (.color 17 n386 n389) n1454)))) (.edge 16 (.edge 2 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.color 13 n3106 n3106)) (.color 2 n3106 n3106))) (.color 7 n3106 n3106)) n1454)))
def n6109 : X0 := (.color 17 n386 n5076)
def n6110 : X0 := (.color 17 n5076 n389)
def n6111 : X0 := (.color 14 n6109 n6110)
def n6118 : X0 := (.color 3 (.color 15 n590 (.color 19 n365 n364)) (.color 15 (.color 19 n365 n364) n591))
def n6120 : X0 := (.color 6 n3770 n3770)
def n6132 : X0 := (.edge 3 n5 (.edge 7 (.edge 8 n485 (.edge 17 (.edge 19 n83 n1953) n3921)) (.color 2 (.color 15 n590 (.color 17 (.witness 21) (.witness 106))) (.color 15 (.color 17 (.witness 21) (.witness 106)) n591))))
def n6134 : X0 := (.edge 7 (.edge 8 n485 n6118) (.edge 17 n5609 n1704))
def n6136 : X0 := (.color 3 n590 n4311)
def n6137 : X0 := (.color 3 n4311 n591)
def n6147 : X0 := (.edge 7 (.edge 8 n485 (.edge 17 (.edge 19 n83 (.color 6 n182 n185)) n2575)) (.color 8 (.color 15 n243 n2776) (.color 15 n2776 n242)))
def n6152 : X0 := (.edge 8 n485 (.color 7 (.color 15 n243 n1636) (.color 15 n1636 n242)))
def n6155 : X0 := (.edge 17 (.edge 19 n83 n5562) (.color 6 n386 n389))
def n6165 : X0 := (.edge 7 (.edge 8 n485 (.color 14 n3951 n3951)) (.edge 17 (.edge 19 n83 n5176) n3794))
def n6169 : X0 := (.edge 8 n485 (.edge 17 (.edge 19 n83 n5199) n3777))
def n6172 : X0 := (.color 13 (.witness 67) (.witness 60))
def n6181 : X0 := (.edge 1 n7 (.edge 16 (.edge 2 n8 (.edge 9 (.edge 7 n330 (.edge 6 (.triangle 17) (.edge 20 (.edge 17 n44 n3770) (.color 14 n6109 n6110)))) (.edge 20 (.edge 17 n44 (.edge 14 (.triangle 30) (.color 6 n1177 n1178))) (.edge 15 (.edge 7 (.edge 8 n485 n6118) (.edge 17 n5609 n6120)) n1598)))) (.edge 6 (.edge 9 (.triangle 17) (.edge 14 (.edge 20 (.triangle 30) (.edge 15 (.edge 2 n6132 n6134) (.color 2 n6136 n6137))) (.edge 15 (.edge 2 (.edge 3 n5 n6147) (.edge 7 n6152 n6155)) n3854))) (.edge 14 (.edge 20 (.triangle 30) (.edge 15 (.edge 2 (.edge 3 n5 n6165) (.edge 7 n6169 n6111)) n6172)) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n3933 n3933)) (.color 7 n3933 n3933)) (.witness 56))))))
def n6187 : X0 := (.edge 14 (.edge 20 n36 (.edge 17 (.edge 19 n83 n734) n4021)) (.edge 17 (.edge 19 n83 (.color 1 n182 n185)) n793))
def n6189 : X0 := (.edge 20 n36 (.color 7 n447 n448))
def n6192 : X0 := (.color 3 (.color 15 n637 n464) (.color 15 n464 n639))
def n6204 : X0 := (.edge 19 n83 (.edge 2 (.edge 3 n5 (.color 2 (.color 15 n637 n275) (.color 15 n275 n639))) n842))
def n6225 : X0 := (.edge 3 n5 (.edge 7 (.edge 8 n485 (.color 1 (.color 6 n182 n4494) (.color 6 n4494 n185))) n524))
def n6233 : X0 := (.color 7 n29 n5512)
def n6234 : X0 := (.color 7 n5512 n24)
def n6238 : X0 := (.color 6 n386 n3770)
def n6239 : X0 := (.color 6 n3770 n389)
def n6258 : X0 := (.edge 9 (.edge 6 n1247 (.edge 7 (.edge 16 n330 (.edge 15 (.edge 8 n485 (.edge 2 (.edge 3 n5 n6187) (.edge 14 n6189 n6192))) (.color 1 n6172 n6172))) (.edge 20 (.edge 14 n36 (.edge 17 (.edge 16 n44 (.edge 15 n6204 n3993)) (.color 1 (.color 2 n386 n387) (.color 2 n387 n389)))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n255 n256)) (.edge 17 (.edge 19 n83 n5337) (.color 1 n3770 n3770))) n216)))) (.edge 20 (.edge 14 n36 (.edge 17 (.edge 16 n44 (.edge 15 (.edge 19 n83 (.edge 2 n6225 n4941)) (.color 1 (.color 6 n1454 n6172) (.color 6 n6172 n1455)))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 6 n6233 n6234)) (.edge 7 (.edge 8 n485 n5667) (.color 1 n6238 n6239))) (.color 3 (.color 8 (.witness 76) (.color 19 n212 n211)) (.color 8 (.color 19 n212 n211) (.witness 51)))))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n4355 n4355)) (.edge 7 (.edge 8 n485 (.color 3 n4355 n4355)) n4355)) (.witness 28))))
def n6260 : X0 := (.edge 19 n83 n4556)
def n6263 : X0 := (.color 1 (.color 6 (.witness 72) n5063) (.color 6 n5063 (.witness 55)))
def n6271 : X0 := (.color 15 (.witness 67) (.witness 60))
def n6287 : X0 := (.edge 2 (.edge 3 n5 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 17 n6260 n6263))) (.edge 17 (.edge 19 n83 (.edge 20 n44 n2270)) n632))) (.color 8 n6271 n6271))) (.edge 7 (.edge 8 n485 (.edge 16 (.edge 9 n330 (.edge 17 (.edge 19 n83 (.edge 20 n44 n366)) n1710)) (.color 7 n6271 n6271))) (.color 15 (.color 16 n261 (.color 17 (.witness 52) (.witness 75))) (.color 16 (.color 17 (.witness 52) (.witness 75)) n260))))
def n6288 : X0 := (.color 16 (.witness 67) (.witness 60))
def n6293 : X0 := (.edge 16 (.edge 2 (.edge 4 n8 (.color 9 n6288 n6288)) (.color 7 n6288 n6288)) n260)
def n6301 : X0 := (.edge 0 (.edge 1 (.edge 6 (.triangle 0) (.edge 2 (.edge 7 (.triangle 1) (.edge 11 (.triangle 5) (.edge 3 (.edge 8 n3 n65) (.edge 4 n104 n290)))) (.edge 3 (.edge 8 n3 (.edge 12 (.triangle 6) (.edge 4 n329 n480))) (.edge 4 (.edge 9 (.triangle 3) (.edge 13 n7 n615)) (.edge 5 (.edge 10 n10 n710) (.edge 15 n869 n1095)))))) (.edge 7 (.edge 2 (.triangle 1) (.edge 8 (.edge 15 (.triangle 19) (.edge 3 n3 (.edge 9 n1130 n1243))) (.edge 9 (.edge 16 (.triangle 20) (.edge 4 n6 n1357)) (.edge 10 (.edge 17 n305 n1444) (.edge 11 n1545 n1650))))) (.edge 3 (.edge 8 n3 (.edge 4 (.edge 18 (.triangle 12) (.edge 9 n6 n1759)) (.edge 5 (.edge 19 n295 n1842) (.edge 15 n1941 n2040)))) (.edge 9 (.edge 4 n6 (.edge 10 (.edge 20 n35 n2105) (.edge 13 n2176 n2298))) (.edge 5 (.edge 10 n10 (.edge 17 n2379 n2488)) (.edge 12 (.edge 14 n2541 n2628) (.edge 16 n2745 n2784))))))) (.edge 11 (.edge 12 (.edge 15 (.triangle 25) (.edge 13 (.edge 16 (.triangle 26) (.edge 18 (.triangle 28) (.edge 14 n2806 n2880))) (.edge 14 (.edge 17 (.triangle 27) (.edge 19 n77 n2951)) (.edge 1 (.edge 2 n2 n3029) (.edge 6 n3093 n3284))))) (.edge 16 (.edge 13 (.triangle 26) (.edge 17 (.edge 20 (.triangle 33) (.edge 14 n306 n3343)) (.edge 2 (.edge 4 n8 n3413) (.edge 7 n3460 n3573)))) (.edge 14 (.edge 17 n306 (.edge 1 (.edge 5 n11 n3642) (.edge 6 n3694 n3799))) (.edge 2 (.edge 1 n2 (.edge 3 n3863 n3958)) (.edge 7 (.edge 6 n1102 n4060) (.edge 19 n4189 n4224)))))) (.edge 18 (.edge 19 (.edge 20 (.triangle 34) (.edge 3 (.edge 4 (.triangle 12) (.edge 5 n295 n4285)) (.edge 8 (.edge 9 n105 n4327) (.edge 12 n4354 n4477)))) (.edge 4 (.edge 3 (.triangle 12) (.edge 13 (.edge 1 n7 n4554) (.edge 16 n4596 n4665))) (.edge 9 (.edge 8 n105 (.edge 13 n4710 n4795)) (.edge 12 (.edge 13 n106 n4897) (.edge 15 n4961 n5004))))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 19 (.edge 3 n295 n5086) (.edge 20 n5144 n5204))) (.edge 17 (.edge 2 (.triangle 11) (.edge 19 n5251 n5347)) (.edge 3 (.edge 19 n295 n5439) (.edge 4 n5498 n5530)))) (.edge 10 (.edge 6 (.edge 14 (.triangle 18) (.edge 8 n5586 n5676)) (.edge 7 (.edge 17 n305 n5784) (.edge 19 n5832 n5882))) (.edge 12 (.edge 1 (.edge 3 n4 n5985) (.edge 6 n6035 n6105)) (.edge 13 (.edge 4 n6181 n6258) (.edge 15 n6287 n6293))))))))
def masterCertificate := n6301

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma master_pass : check masterCertificate 0 0 0 0 = true := by decide +kernel

theorem finite_extension (g red : Nat → Bool) (ht : TriangleFree g) :
    ∃ c : Fin 128, Good g red c.val := by
  apply check_sound masterCertificate g red ht 0 0 0 0 <;>
    first | exact master_pass | intro i hi; simp at hi

/-- Lexicographic rank of a pair of distinct vertices in increasing order. -/
def rank (a b : Fin 7) : Nat :=
  a.val * (13 - a.val) / 2 + (b.val - a.val - 1)

def coded (f : Fin 7 → Fin 7 → Bool) (i : Nat) : Bool :=
  let p := pairs[i]!
  f p.1 p.2

lemma pair_spec : ∀ a b : Fin 7, a < b → pairs[rank a b]! = (a,b) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma red_spec : ∀ c : Fin 128, ∀ a b : Fin 7, a < b →
    X3[c.val]!.testBit (rank a b) = (c.val.testBit a.val && c.val.testBit b.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma blue_spec : ∀ c : Fin 128, ∀ a b : Fin 7, a < b →
    X3[127 ^^^ c.val]!.testBit (rank a b) = (!c.val.testBit a.val && !c.val.testBit b.val) := by
  decide +kernel

lemma tri_spec : ∀ j : Fin 35,
    let p := triples[j.val]!
    let a := p.1; let b := p.2.1; let c := p.2.2
    a < b ∧ b < c ∧ a < c ∧ X6[j.val]!.testBit (rank a b) = true ∧
      X6[j.val]!.testBit (rank a c) = true ∧ X6[j.val]!.testBit (rank b c) = true := by
  decide +kernel

lemma coded_pair (f : Fin 7 → Fin 7 → Bool) {a b} (hab : a < b) :
    coded f (rank a b) = f a b := by simp [coded, pair_spec a b hab]

/-- On every triangle-free graph on seven labeled vertices, every Boolean edge coloring
admits vertex colors that never coincide with their common edge color at both ends. -/
theorem link_extension (g red : Fin 7 → Fin 7 → Bool)
    (ht : ∀ a b c : Fin 7, a < b → b < c → g a b = true → g a c = true →
      g b c = true → False) :
    ∃ col : Fin 7 → Bool, ∀ a b : Fin 7, a < b → g a b = true →
      ¬ (red a b = col a ∧ red a b = col b) := by
  have htf : TriangleFree (coded g) := by
    intro j hj
    obtain ⟨hab, hbc, hac, t₁, t₂, t₃⟩ := tri_spec j
    exact ht _ _ _ hab hbc ((coded_pair g hab).symm.trans (hj _ t₁))
      ((coded_pair g hac).symm.trans (hj _ t₂)) ((coded_pair g hbc).symm.trans (hj _ t₃))
  obtain ⟨c, hred, hblue⟩ := finite_extension (coded g) (coded red) htf
  refine ⟨fun v => c.val.testBit v.val, ?_⟩
  intro a b hab hedge hbad
  obtain ⟨ha,hb⟩ := hbad
  change red a b = c.val.testBit a.val at ha
  change red a b = c.val.testBit b.val at hb
  have hg := (coded_pair g hab).trans hedge
  cases h : red a b with
  | true =>
    have hbits : X3[c.val]!.testBit (rank a b) = true := by
      rw [red_spec c a b hab, ← ha, ← hb, h]
      rfl
    have impossible := (coded_pair red hab).symm.trans (hred _ hbits hg)
    simp [h] at impossible
  | false =>
    have hbits : X3[127 ^^^ c.val]!.testBit (rank a b) = true := by
      rw [blue_spec c a b hab, ← ha, ← hb, h]
      rfl
    have impossible := (coded_pair red hab).symm.trans (hblue _ hbits hg)
    simp [h] at impossible


end Erdos151Local.Link7

/-! For an edge-minimal triangle Ramsey graph use its edges as points and its triangles
as rows. A signed vector in the kernel of the incidence matrix would extend a valid
coloring of a graph with one edge deleted. -/

namespace Erdos151Research.CoreDensity

open Finset
open scoped BigOperators

def X2 {E : Type*} (c : E → Bool) (s : Finset E) : Prop :=
  (∃ i ∈ s, c i = true) ∧ ∃ j ∈ s, c j = false

lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (total : ∑ i ∈ s, z i = 0) (nonzero : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := nonzero
  constructor
  · by_contra! neg
    have sum_neg : ∑ j ∈ s, -z j = 0 := by simp [total]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (neg j hj))).mp sum_neg i hi
    exact hne (neg_eq_zero.mp zero)
  · by_contra! pos
    exact hne ((sum_eq_zero_iff_of_nonneg pos).mp total i hi)

theorem density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (ramsey : ¬ ∃ c : E → Bool, ∀ t, X2 c (row t))
    (minimal : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t → X2 c (row t)) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have trivial : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! all
      exact hne (funext all)
    obtain ⟨c, hc⟩ := minimal e
    let newColor (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply ramsey
    refine ⟨newColor, fun t => ?_⟩
    by_cases zero : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, j, hj, hcj⟩ := hc t (fun h => he (zero e h))
      exact ⟨⟨i, hi, by simp [newColor, zero i hi, hci]⟩,
             ⟨j, hj, by simp [newColor, zero j hj, hcj]⟩⟩
    · push Not at zero
      have total : ∑ i ∈ row t, z i = 0 := congrFun hz t
      obtain ⟨⟨i, hi, hpos⟩, j, hj, hneg⟩ := has_both_signs (row t) z total zero
      exact ⟨⟨i, hi, by simp [newColor, hpos.ne', hpos]⟩,
             ⟨j, hj, by simp [newColor, hneg.ne, hneg.not_gt]⟩⟩
  have inj : Function.Injective A := by
    intro x y hxy
    exact sub_eq_zero.mp (trivial (x-y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

open SimpleGraph

variable {V : Type*} [DecidableEq V]

def pairs (s : Finset V) : Finset (Sym2 V) := s.sym2.filter (fun e => ¬e.IsDiag)

theorem mk_mem_pairs {a b : V} {s : Finset V} :
    s(a,b) ∈ pairs s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  simp [pairs, and_assoc]

theorem pairs_are_edges (C : SimpleGraph V) {s : Finset V} (hs : C.IsClique s)
    {e : Sym2 V} (he : e ∈ pairs s) : e ∈ C.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_pairs.mp he
    exact hs ha hb hab

def X1 (C : SimpleGraph V) (c : Sym2 V → Bool) : Prop :=
  ∀ t : Finset V, C.IsNClique 3 t → X2 c (pairs t)

def Arrow (C : SimpleGraph V) : Prop := ¬ ∃ c, X1 C c

theorem exists_minimal_core [Finite V] (G : SimpleGraph V) (hG : Arrow G) :
    ∃ C ≤ G, Minimal Arrow C := exists_minimal_le_of_wellFoundedLT Arrow G hG

theorem colorable_below {C D : SimpleGraph V} (hmin : Minimal Arrow C) (hlt : D < C) :
    ∃ c, X1 D c := by
  by_contra notColorable
  exact hlt.not_ge (hmin.2 (show Arrow D from notColorable) hlt.le)

theorem colorable_delete {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ c, X1 (C.deleteEdges {e}) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
  intro eqn
  have absent : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
  rw [eqn] at absent
  exact absent he

theorem triangle_survives_delete {C : SimpleGraph V} {t : Finset V} (htri : C.IsNClique 3 t)
    {e : Sym2 V} (missing : e ∉ pairs t) : (C.deleteEdges {e}).IsNClique 3 t := by
  refine ⟨?_, htri.card_eq⟩
  intro a ha b hb hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨htri.isClique ha hb hab, ?_⟩
  intro eqn
  change s(a,b) = e at eqn
  exact missing (eqn ▸ mk_mem_pairs.mpr ⟨ha,hb,hab⟩)

theorem edge_in_triangle {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ t, C.IsNClique 3 t ∧ e ∈ pairs t := by
  obtain ⟨c, hc⟩ := colorable_delete hmin he
  by_contra! missing
  apply hmin.1
  exact ⟨c, fun t ht => hc t (triangle_survives_delete ht (missing t ht))⟩

theorem colorable_delete_vertex {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {v u : V} (hu : C.Adj v u) : ∃ c, X1 (C.deleteIncidenceSet v) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
  intro eqn
  have impossible : (C.deleteIncidenceSet v).Adj v u := by rwa [eqn]
  exact (SimpleGraph.deleteIncidenceSet_adj.mp impossible).2.1 rfl

theorem minimal_core_density [Fintype V] (C : SimpleGraph V) (hmin : Minimal Arrow C) :
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) := by
  classical
  let E := C.edgeSet
  let T := C.cliqueSet 3
  let : Fintype E := Fintype.ofFinite E
  let : Fintype T := Fintype.ofFinite T
  let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeSet)
  have hArrow : ¬ ∃ c : E → Bool, ∀ t, X2 c (row t) := by
    rintro ⟨c, hc⟩
    apply hmin.1
    refine ⟨fun e => if h : e ∈ C.edgeSet then c ⟨e,h⟩ else false, ?_⟩
    intro t ht
    obtain ⟨⟨e, he, ce⟩, f, hf, cf⟩ := hc ⟨t,ht⟩
    exact ⟨⟨e.val, Finset.mem_subtype.mp he, by simpa [e.property] using ce⟩,
           ⟨f.val, Finset.mem_subtype.mp hf, by simpa [f.property] using cf⟩⟩
  have minimal (e : E) : ∃ c : E → Bool, ∀ t, e ∉ row t → X2 c (row t) := by
    obtain ⟨c, hc⟩ := colorable_delete hmin e.property
    refine ⟨fun x => c x.val, ?_⟩
    intro t missing
    have htri : C.IsNClique 3 t.val := t.property
    have survives := triangle_survives_delete htri (fun h => missing (Finset.mem_subtype.mpr h))
    obtain ⟨⟨a, ha, ca⟩, b, hb, cb⟩ := hc t.val survives
    exact ⟨⟨⟨a,pairs_are_edges C htri.isClique ha⟩, Finset.mem_subtype.mpr ha, ca⟩,
           ⟨⟨b,pairs_are_edges C htri.isClique hb⟩, Finset.mem_subtype.mpr hb, cb⟩⟩
  have result := density row hArrow minimal
  simpa only [Nat.card_eq_fintype_card] using result

end Erdos151Research.CoreDensity

namespace Erdos151Research.CoreDensity

open SimpleGraph

variable {V : Type*} [DecidableEq V] {C : SimpleGraph V}

theorem exists_edge_of_arrow (hC : Arrow C) : ∃ u v, C.Adj u v := by
  by_contra! noedges
  apply hC
  refine ⟨fun _ => false, fun t ht => ?_⟩
  obtain ⟨a, b, c, ab, _⟩ := is3Clique_iff.mp ht
  exact (noedges a b ab).elim

theorem core_edge_has_common_neighbor (hmin : Minimal Arrow C) {a b : V} (hab : C.Adj a b) :
    ∃ z, C.Adj z a ∧ C.Adj z b := by
  obtain ⟨t, htri, hp⟩ := edge_in_triangle hmin (e := s(a,b)) hab
  obtain ⟨ha,hb,ne⟩ := mk_mem_pairs.mp hp
  have outside : ¬ t ⊆ {a,b} := by
    intro sub
    have bound := Finset.card_le_card sub
    rw [htri.card_eq, Finset.card_pair ne] at bound
    omega
  obtain ⟨z, hz, hzpair⟩ := Finset.not_subset.mp outside
  have za : z ≠ a := fun eqn => hzpair (eqn ▸ Finset.mem_insert_self _ _)
  have zb : z ≠ b := by intro eqn; apply hzpair; simp [eqn]
  exact ⟨z, htri.isClique hz ha za, htri.isClique hz hb zb⟩

end Erdos151Research.CoreDensity

namespace Erdos151Research.CoreDensity

open SimpleGraph

/-- An arbitrary edge coloring of a triangle-free graph of order at most seven extends
over a cone vertex without creating a monochromatic triangle through that vertex. -/
theorem small_link_extension {V : Type*} [Fintype V] (L : SimpleGraph V) (free : L.CliqueFree 3)
    (size : Fintype.card V ≤ 7) (c : Sym2 V → Bool) :
    ∃ col : V → Bool, ∀ x y, L.Adj x y → ¬ (c s(x,y) = col x ∧ c s(x,y) = col y) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => false, fun x => isEmptyElim x⟩
  | inr h =>
    let e := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb size)
    let back := Function.invFun e
    have left (x : V) : back (e x) = x := Function.leftInverse_invFun e.injective x
    let graph := L.map e
    let red (i j : Fin 7) := c s(back i,back j)
    have hg : graph.CliqueFree 3 := cliqueFree_map_iff.mpr free
    obtain ⟨col,hcol⟩ := Erdos151Local.Link7.link_extension
      (fun i j => decide (graph.Adj i j)) red (by
        intro i j k _ _ h₁ h₂ h₃
        exact hg _ (is3Clique_triple_iff.mpr ⟨of_decide_eq_true h₁, of_decide_eq_true h₂,
          of_decide_eq_true h₃⟩))
    refine ⟨fun x => col (e x), ?_⟩
    intro x y adj
    have mapped : graph.Adj (e x) (e y) := map_adj_apply.mpr adj
    rcases lt_or_gt_of_ne (e.injective.ne adj.ne) with hxy | hyx
    · simpa [red, left] using hcol (e x) (e y) hxy (decide_eq_true mapped)
    · simpa [red, left, Sym2.eq_swap (a := y) (b := x), and_comm] using
        hcol (e y) (e x) hyx (decide_eq_true mapped.symm)


lemma neighborhood_triangle_free {V : Type*} (C : SimpleGraph V)
    (h4 : C.CliqueFree 4) (v : V) : (C.induce (C.neighborSet v)).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x,y,z,xy,xz,yz,-⟩ := is3Clique_iff.mp ht
  have base : C.IsNClique 3 {x.val,y.val,z.val} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
  apply h4 _ (base.insert (a := v) ?_)
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  obtain rfl | rfl | rfl := hu
  · exact x.property
  · exact y.property
  · exact z.property

def X5 {V : Type*} [DecidableEq V] (v : V) (atV : V → Bool)
    (base : Sym2 V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => if x = v then atV y else if y = v then atV x else base s(x,y), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Sym2.eq_swap]⟩

lemma bichromatic_of_ne {E : Type*} (c : E → Bool) {t : Finset E} {e f : E}
    (he : e ∈ t) (hf : f ∈ t) (diff : c e ≠ c f) : X2 c t := by
  cases ce : c e <;> cases cf : c f
  · exact False.elim (diff (ce.trans cf.symm))
  · exact ⟨⟨f,hf,cf⟩,e,he,ce⟩
  · exact ⟨⟨e,he,ce⟩,f,hf,cf⟩
  · exact False.elim (diff (ce.trans cf.symm))

/-- Every non-isolated vertex of an edge-minimal triangle-Ramsey graph with no
four-clique has degree at least eight. Isolated vertices may be retained in the
common ambient vertex type. -/
theorem minimal_core_degree {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (h4 : C.CliqueFree 4)
    (hmin : Minimal Arrow C) {v u : V} (nonisolated : C.Adj v u) : 8 ≤ C.degree v := by
  classical
  by_contra! small
  obtain ⟨c,hc⟩ := colorable_delete_vertex hmin nonisolated
  let L := C.induce (C.neighborSet v)
  obtain ⟨col,valid⟩ := small_link_extension L (neighborhood_triangle_free C h4 v)
    (by rw [C.card_neighborSet_eq_degree]; omega)
    (fun p => c (p.map Subtype.val))
  let atV (x : V) := if h : C.Adj v x then col ⟨x,h⟩ else false
  let next := X5 v atV c
  apply hmin.1
  refine ⟨next, fun t ht => ?_⟩
  by_cases mem : v ∈ t
  · have card : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem mem, ht.card_eq]
    obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
    have hx : x ∈ t.erase v := by rw [eq]; simp
    have hy : y ∈ t.erase v := by rw [eq]; simp
    obtain ⟨xv,xt⟩ := Finset.mem_erase.mp hx
    obtain ⟨yv,yt⟩ := Finset.mem_erase.mp hy
    have vx := ht.isClique mem xt xv.symm
    have vy := ht.isClique mem yt yv.symm
    have exy := ht.isClique xt yt xy
    have hdiff := valid ⟨x,vx⟩ ⟨y,vy⟩ exy
    have at_xy : next s(x,y) = c s(x,y) := by simp [next, X5, xv, yv]
    have at_vx : next s(v,x) = col ⟨x,vx⟩ := by simp [next, X5, atV, vx]
    have at_vy : next s(v,y) = col ⟨y,vy⟩ := by simp [next, X5, atV, vy]
    change ¬ (c s(x,y) = col ⟨x,vx⟩ ∧ c s(x,y) = col ⟨y,vy⟩) at hdiff
    rw [← at_xy, ← at_vx, ← at_vy] at hdiff
    have mxy := mk_mem_pairs.mpr (And.intro xt (And.intro yt xy))
    rcases not_and_or.mp hdiff with h | h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,xt,xv.symm⟩) h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,yt,yv.symm⟩) h
  · have survives : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_,ht.card_eq⟩
      intro x hx y hy hxy
      exact deleteIncidenceSet_adj.mpr ⟨ht.isClique hx hy hxy,
        (fun eq => mem (eq ▸ hx)), (fun eq => mem (eq ▸ hy))⟩
    have agrees (e : Sym2 V) (he : e ∈ pairs t) : next e = c e := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx,hy,-⟩ := mk_mem_pairs.mp he
        have xv : x ≠ v := fun eq => mem (eq ▸ hx)
        have yv : y ≠ v := fun eq => mem (eq ▸ hy)
        simp [next, X5, xv, yv]
    obtain ⟨⟨e,he,ce⟩,f,hf,cf⟩ := hc t survives
    exact ⟨⟨e,he,(agrees e he).trans ce⟩,f,hf,(agrees f hf).trans cf⟩

end Erdos151Research.CoreDensity

/-! From a bichromatic triangle edge coloring to the original transversal inequality. -/

namespace Erdos151Research.CoreDensity

open SimpleGraph

/-- In a good coloring keep every red edge and every edge that lies in no triangle. -/
theorem bound_of_good_coloring (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool)
    (hc : X1 G c) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let selected (e : Sym2 (Fin n)) : Prop :=
    e ∈ G.edgeSet ∧ (c e = true ∨ ∀ t, G.IsNClique 3 t → e ∉ pairs t)
  let F := fromEdgeSet {e | selected e}
  have hFG : F ≤ G := by
    intro a b hab
    exact hab.1.1
  have free : F.CliqueFree 3 := by
    intro t ht
    have hgt := ht.mono hFG
    obtain ⟨e, he, blue⟩ := (hc t hgt).2
    have edgeF := pairs_are_edges F ht.isClique he
    have inSelected : selected e := by
      rw [SimpleGraph.edgeSet_fromEdgeSet] at edgeF
      exact edgeF.1
    rcases inSelected.2 with red | lone
    · simp [red] at blue
    · exact lone t hgt he
  apply Erdos151Research.ThresholdNine.bound_of_hitting n G F free
  intro s hs
  by_cases large : 3 ≤ s.card
  · obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq large
    have ht : G.IsNClique 3 t := ⟨hs.1.1.subset hts, hcard⟩
    obtain ⟨e, he, red⟩ := (hc t ht).1
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha,hb,hab⟩ := mk_mem_pairs.mp he
      exact ⟨a, hts ha, b, hts hb, (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨⟨ht.isClique ha hb hab, Or.inl red⟩, hab⟩⟩
  · have hcard : s.card = 2 := by have := hs.2; omega
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have gab := hs.1.1 (by simp : a ∈ ({a,b} : Finset _)) (by simp : b ∈ ({a,b} : Finset _)) hab
    refine ⟨a, by simp, b, by simp, (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨gab, Or.inr ?_⟩, hab⟩⟩
    intro t ht he
    obtain ⟨ha,hb,_⟩ := mk_mem_pairs.mp he
    have incl : ({a,b} : Finset _) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have back := hs.1.2 ht.isClique incl
    have card := Finset.card_le_card back
    rw [ht.card_eq, Finset.card_pair hab] at card
    omega

end Erdos151Research.CoreDensity

/-! # Extending a set containing no nontrivial maximal clique -/

namespace Erdos151.NeighborhoodExtension

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An outsider can be added if its neighbors in the original set are independent
and each edge from it to the set belongs to some triangle. -/
def SafeToAdd (U : Finset V) (x : V) : Prop :=
  G.IsIndepSet {y | y ∈ U ∧ G.Adj x y} ∧
    ∀ y ∈ U, G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y

omit [Fintype V] in
lemma cannot_extend {C : Finset V} (hC : G.IsBigMaximalClique C) (z : V)
    (hz : ∀ a ∈ C, G.Adj z a) : False := by
  have hins : G.IsClique ((insert z C : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hC.1.1, fun a ha _ => hz a ha⟩
  have hzC : z ∈ C := hC.1.2 hins (Finset.subset_insert z C) (Finset.mem_insert_self z C)
  exact G.irrefl (hz z hzC)

/-- Safe outsiders can be added simultaneously if they form an independent set.
This direction holds for graphs of arbitrary clique number. -/
theorem safe_independent_union {U T : Finset V}
    (hU : G.IsCliqueTransversal Uᶜ) (hT : G.IsIndepSet (T : Set V))
    (hsafe : ∀ x ∈ T, SafeToAdd (G := G) U x) : G.IsCliqueTransversal (U ∪ T)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  have hsub (a) (ha : a ∈ C) : a ∈ U ∨ a ∈ T := by
    exact Finset.mem_union.mp (Finset.notMem_compl.mp (hmiss a ha))
  obtain ⟨x, hxC, hxoutside⟩ := hU C hC
  have hxT : x ∈ T := (hsub x hxC).resolve_left (Finset.mem_compl.mp hxoutside)
  have hother (a) (ha : a ∈ C) (hxa : x ≠ a) : a ∈ U ∧ G.Adj x a := by
    have hxa' := hC.1.1 hxC ha hxa
    exact ⟨(hsub a ha).resolve_right (fun haT => hT hxT haT hxa hxa'), hxa'⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hC.2
  have hex : ∃ y ∈ C, x ≠ y := by
    by_cases hxa : x = a
    · exact ⟨b, hb, by simpa [hxa] using hab⟩
    · exact ⟨a, ha, hxa⟩
  obtain ⟨y, hyC, hxy⟩ := hex
  obtain ⟨hyU, hxy'⟩ := hother y hyC hxy
  obtain ⟨z, hzx, hzy⟩ := (hsafe x hxT).2 y hyU hxy'
  apply cannot_extend hC z
  intro w hw
  by_cases hxw : x = w
  · simpa [← hxw] using hzx
  by_cases hyw : y = w
  · simpa [← hyw] using hzy
  exact False.elim ((hsafe x hxT).1 ⟨hyU, hxy'⟩ (hother w hw hxw) hyw (hC.1.1 hyC hw hyw))

/-- An open neighborhood cannot contain a maximal clique, since its center would extend it. -/
theorem neighborhood_compl_transversal (v : V) [DecidableRel G.Adj] :
    G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  apply cannot_extend hC v
  intro a ha
  exact (G.mem_neighborFinset v a).mp (Finset.notMem_compl.mp (hmiss a ha))



end Erdos151.NeighborhoodExtension

/-! # A dense link in a graph with at least as many triangles as edges -/

namespace Erdos151.DenseLink

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Common neighbors of an edge biject with triangles containing that edge. -/
theorem common_neighbors_count {v u : V} (hvu : G.Adj v u) :
    ((G.neighborFinset v).filter (G.Adj u)).card =
      ((G.cliqueFinset 3).filter fun t => v ∈ t ∧ u ∈ t).card := by
  classical
  refine Finset.card_bij (fun x _ => {v, u, x}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, by simp⟩
    exact is3Clique_triple_iff.mpr ⟨hvu, (G.mem_neighborFinset v x).mp hx₁, hx₂⟩
  · intro a ha b _ heq
    obtain ⟨hva, hua⟩ := Finset.mem_filter.mp ha
    have h₁ := ((G.mem_neighborFinset v a).mp hva).ne.symm
    have h₂ := hua.ne.symm
    have hab : a ∈ ({v, u, b} : Finset V) := heq ▸ (by simp)
    simpa [h₁, h₂] using hab
  · intro t ht
    obtain ⟨ht, hvt, hut⟩ := Finset.mem_filter.mp ht
    have htc := mem_cliqueFinset_iff.mp ht
    have hsub : ({v,u} : Finset V) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩
    have hsize : (t \ {v,u}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htc.2]
      simp [hvu.ne]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsize
    have hxt : x ∈ t \ {v,u} := by rw [hx]; simp
    obtain ⟨hxt, hxn⟩ := Finset.mem_sdiff.mp hxt
    have hxv : v ≠ x := by rintro rfl; exact hxn (by simp)
    have hxu : u ≠ x := by rintro rfl; exact hxn (by simp)
    refine ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v x).mpr
      (htc.1 hvt hxt hxv), htc.1 hut hxt hxu⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr
        ⟨hvt, Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hxt⟩⟩
    · rw [htc.2]
      simp [hvu.ne, hxv, hxu]

/-- For fixed center `v`, each triangle through the center has two other corners. -/
theorem link_count (v : V) :
    (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      2 * ((G.cliqueFinset 3).filter fun t => v ∈ t).card := by
  classical
  let Ts := (G.cliqueFinset 3).filter fun t => v ∈ t
  calc
    _ = ∑ u ∈ G.neighborFinset v, (Ts.filter fun t => u ∈ t).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [common_neighbors_count G ((G.mem_neighborFinset v u).mp hu)]
      simp [Ts, Finset.filter_filter]
    _ = ∑ t ∈ Ts, ((G.neighborFinset v).filter fun u => u ∈ t).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _t ∈ Ts, 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht, hvt⟩ := Finset.mem_filter.mp ht
      have htc := mem_cliqueFinset_iff.mp ht
      have eqf : (G.neighborFinset v).filter (fun u => u ∈ t) = t.erase v := by
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨htc.1 hvt h.2 h.1.symm, h.2⟩⟩
      rw [eqf, Finset.card_erase_of_mem hvt, htc.2]
    _ = _ := by simp [Ts, Nat.mul_comm]


/-- Across all centers, the two orientations of every triangle are counted at each of
its three vertices. -/
theorem sum_link_count :
    (∑ v, ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      6 * (G.cliqueFinset 3).card := by
  classical
  simp_rw [link_count]
  have htranspose : (∑ v : V, ((G.cliqueFinset 3).filter fun t => v ∈ t).card) =
      ∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, htranspose]
  have hc : (∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card)
      = ∑ _t ∈ G.cliqueFinset 3, 3 := by
    apply Finset.sum_congr rfl
    intro t ht
    have eqf : Finset.univ.filter (fun v => v ∈ t) = t := by ext; simp
    rw [eqf, (mem_cliqueFinset_iff.mp ht).2]
  rw [hc]
  simp [Nat.mul_comm]
  omega

/-- Some positive-degree vertex has at least three internal adjacency incidences per
neighbor, even when the core is represented as a spanning subgraph with isolated vertices. -/
theorem exists_dense_link (hE : ∃ x y, G.Adj x y)
    (hD : Nat.card G.edgeSet ≤ Nat.card (G.cliqueSet 3)) :
    ∃ v, 0 < G.degree v ∧ 3 * G.degree v ≤
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card := by
  classical
  have hcount : G.edgeFinset.card ≤ (G.cliqueFinset 3).card := by
    rw [← G.coe_edgeFinset, ← G.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) : (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card)
      ≤ 3 * G.degree v := by
    by_cases h : 0 < G.degree v
    · exact (hn v h).le
    · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < G.degree x := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  rw [sum_link_count, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hlt
  omega


end Erdos151.DenseLink

/-! # Counting the vertices blocked from extending a neighborhood -/

namespace Erdos151.NeighborhoodIncidence

open SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- An edge contained in no triangle. -/
def Lone (x y : V) : Prop := G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

theorem lone_symm {x y : V} : Lone G x y ↔ Lone G y x := by
  constructor <;> rintro ⟨h, hn⟩ <;> refine ⟨h.symm, ?_⟩ <;>
    rintro ⟨z, h₁, h₂⟩ <;> exact hn ⟨z, h₂, h₁⟩

/-- For an unsafe outsider, count crossing edges once and lone crossing edges twice.
Every unsafe outsider contributes at least two. The hypothesis unfolds `SafeToAdd`
from `NeighborhoodExtension` and makes this counting lemma independently usable. -/
theorem unsafe_weight (S : Finset V) (x : V)
    (hx : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 ≤ (S.filter (G.Adj x)).card + (S.filter (Lone G x)).card := by
  by_cases h : ∃ a ∈ S, Lone G x a
  · obtain ⟨a, ha, hl⟩ := h
    have h₁ : 0 < (S.filter (G.Adj x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl.1⟩⟩
    have h₂ : 0 < (S.filter (Lone G x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl⟩⟩
    omega
  · by_contra! hlt
    apply hx
    constructor
    · intro a ha b hb hab _
      have hc : (S.filter (G.Adj x)).card ≤ 1 := by omega
      exact hab (Finset.card_le_one_iff.mp hc (Finset.mem_filter.mpr ha) (Finset.mem_filter.mpr hb))
    · intro a ha hadj
      by_contra hnone
      exact h ⟨a, ha, hadj, hnone⟩

lemma transpose_card {A B : Type*} (X : Finset A) (S : Finset B) (r : A → B → Prop) :
    (∑ x ∈ X, (S.filter (r x)).card) = ∑ u ∈ S, (X.filter fun x => r x u).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The incidence inequality used by the order-41 argument. `X` is the full set of
outsiders and `B` any subset rejected by the individual safety test. Both sums on the
right are over the original neighborhood and can be bounded by vertex degrees. -/
theorem bad_incidence_bound (S X B : Finset V) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 * B.card ≤ (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      ∑ u ∈ S, (X.filter (Lone G u)).card := by
  calc
    2 * B.card = ∑ _x ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum fun x hx => unsafe_weight G S x (hbad x hx)
    _ ≤ ∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [Finset.sum_add_distrib, transpose_card X S G.Adj, transpose_card X S (Lone G)]
      congr 1
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun x _ => G.adj_comm x u
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun _ _ => lone_symm G

/-- For each neighbor `u` of the selected center `v`, its edges into the outsider set
and its core edges in the link have distinct endpoints, and the center costs one more.
A lone outsider edge cannot belong to a core in which every edge lies in a triangle. -/
theorem local_capacity [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v u : V) (S X : Finset V) (huv : G.Adj u v) (hvS : v ∉ S) (hvX : v ∉ X)
    (hSX : Disjoint S X) :
    (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
    (X.filter (Lone G u)).card + C.degree u ≤ G.degree u := by
  classical
  let A := X.filter (G.Adj u)
  let B := S.filter (C.Adj u)
  have dAB : Disjoint A B := hSX.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hvAB : v ∉ A ∪ B := by
    intro hv
    rcases Finset.mem_union.mp hv with ha | hb
    · exact hvX (Finset.mem_filter.mp ha).1
    · exact hvS (Finset.mem_filter.mp hb).1
  have hsub : insert v (A ∪ B) ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact huv
    · rcases Finset.mem_union.mp ha with ha | hb
      · exact (Finset.mem_filter.mp ha).2
      · exact hCG (Finset.mem_filter.mp hb).2
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint dAB] at hcount
  refine ⟨hcount, ?_⟩
  let L := X.filter (Lone G u)
  have dLC : Disjoint L (C.neighborFinset u) := by
    apply Finset.disjoint_left.mpr
    intro a ha hca
    obtain ⟨z, hzu, hza⟩ := htri ((C.mem_neighborFinset u a).mp hca)
    exact (Finset.mem_filter.mp ha).2.2 ⟨z, hCG hzu, hCG hza⟩
  have hLC : L ∪ C.neighborFinset u ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_union.mp ha with hl | hc
    · exact (Finset.mem_filter.mp hl).2.1
    · exact hCG ((C.mem_neighborFinset u a).mp hc)
  have hlcount := Finset.card_le_card hLC
  rw [Finset.card_union_of_disjoint dLC] at hlcount
  exact hlcount

/-- Internal adjacency incidences are twice the number of edges induced on a set. -/
theorem internal_count [Fintype V] (S : Finset V) :
    (∑ u ∈ S, (S.filter (G.Adj u)).card) = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have hl (u : S) :
      (G.induce (S : Set V)).degree u = (S.filter (G.Adj (u : V))).card := by
    change ((G.induce (S : Set V)).neighborFinset u).card = _
    apply Finset.card_bij (fun (x : S) _ => (x : V))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.property, ((G.induce (S : Set V)).mem_neighborFinset u x).mp hx⟩
    · intros; apply Subtype.ext; assumption
    · intro x hx
      obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hux, rfl⟩
  have h := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hl] at h
  rw [← Finset.sum_attach S (fun u => (S.filter (G.Adj u)).card)]
  simpa using h

/-- A dense eight- or nine-vertex link in a core of minimum degree eight has enough
individually safe outsiders at order at least 37, if the ambient degrees are at most nine. -/
theorem many_good_outsiders [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v : V) (S X B : Finset V) (hS : ∀ u ∈ S, G.Adj u v)
    (hvS : v ∉ S) (hvX : v ∉ X) (hSX : Disjoint S X) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a))
    (hdeg : ∀ u ∈ S, 8 ≤ C.degree u ∧ G.degree u ≤ 9)
    (hdensity : 3 * S.card ≤ ∑ u ∈ S, (S.filter (C.Adj u)).card)
    (horder : 37 ≤ X.card + S.card + 1) (hsize : S.card = 8 ∨ S.card = 9) :
    (S.card = 8 ∧ 4 ≤ (X \ B).card) ∨ (S.card = 9 ∧ 1 ≤ (X \ B).card) := by
  classical
  have hcap (u : V) (hu : u ∈ S) :=
    local_capacity G C hCG htri v u S X (hS u hu) hvS hvX hSX
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) ≤ 8 * S.card := by
    calc
      _ = ∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card) :=
        Finset.sum_add_distrib.symm
      _ ≤ ∑ _u ∈ S, 8 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).1
        have := (hdeg u hu).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hlone : (∑ u ∈ S, (X.filter (Lone G u)).card) ≤ S.card := by
    calc
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).2
        obtain ⟨_, _⟩ := hdeg u hu
        omega
      _ = _ := by simp
  have hbadcount := bad_incidence_bound G S X B hBX hbad
  have heven := internal_count C S
  rw [Finset.card_sdiff_of_subset hBX]
  rcases hsize with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩


end Erdos151.NeighborhoodIncidence

/-! # A degree-sensitive lower bound for safe outsiders of a Ramsey core link

For a suitable positive-degree vertex with core degree `d`, write `g` for the number of
safe outsiders and `D` for the maximum ambient degree. The bound is
`2g ≥ 2n − 2 − 2(D−1)d + d² + m`, where `m` counts crossing edges from the link
to safe outsiders. The main theorem uses addition in ℕ to avoid subtraction.
-/

namespace Erdos151.WeightedNeighborhood

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (C : SimpleGraph V)

/-- Each neighbor's degree is counted once per edge arriving there. -/
theorem sum_neighbor_degrees :
    (∑ v, ∑ u ∈ C.neighborFinset v, C.degree u) = ∑ v, C.degree v * C.degree v := by
  classical
  have hN (v : V) : C.neighborFinset v = Finset.univ.filter (C.Adj v) := by ext; simp
  calc
    _ = ∑ u, ∑ v : V, if C.Adj v u then C.degree u else 0 := by
      simp_rw [hN, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ v : V, if C.Adj u v then C.degree u else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [C.adj_comm v u]
        _ = ∑ _v ∈ C.neighborFinset u, C.degree u := by rw [hN, Finset.sum_filter]
        _ = _ := by simp

/-- Averaging the triangle incidence and neighbor-degree identities jointly gives a
center where the sum of the two link statistics pays for `3d+d²`. -/
theorem exists_weighted_link (hE : ∃ x y, C.Adj x y)
    (hD : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3)) :
    ∃ v, 0 < C.degree v ∧ 3 * C.degree v + C.degree v * C.degree v ≤
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        ∑ u ∈ C.neighborFinset v, C.degree u := by
  classical
  have hcount : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    rw [← C.coe_edgeFinset, ← C.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, C.degree u) ≤ 3 * C.degree v + C.degree v * C.degree v := by
    by_cases hv : 0 < C.degree v
    · exact (hn v hv).le
    · have he : C.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hv)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < C.degree x := Finset.card_pos.mpr ⟨y, (C.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  simp only [Finset.sum_add_distrib, DenseLink.sum_link_count, sum_neighbor_degrees,
    ← Finset.mul_sum, C.sum_degrees_eq_twice_card_edges] at hlt
  omega

variable (G : SimpleGraph V)

/-- A graph with maximum degree `D` and a nonempty core with at least as many triangles
as edges contains a core link whose safe outsiders satisfy the degree-sensitive bound.
Here every core edge lies in a triangle. The proof charges each triangle obstruction
two crossing edges and each lone-edge obstruction an extra unit of non-core degree. -/
theorem safe_outsider_bound_on_core (D : ℕ) (hmax : ∀ u, 0 < C.degree u → G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 := by
  classical
  obtain ⟨v, hv, hvdense⟩ := exists_weighted_link C hedge hdensity
  let S := C.neighborFinset v
  let X := (insert v S)ᶜ
  let safe (x : V) := G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
    ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a
  let B := X.filter fun x => ¬ safe x
  let A := X \ B
  have hvS : v ∉ S := C.notMem_neighborFinset_self v
  have hvX : v ∉ X := by simp [X]
  have hSX : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    exact fun u hu hx => (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem hu)
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hbad := NeighborhoodIncidence.bad_incidence_bound G S B B (fun _ h => h)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, (A.filter (G.Adj u)).card) =
      ∑ u ∈ S, (X.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hdis : Disjoint (B.filter (G.Adj u)) (A.filter (G.Adj u)) :=
      Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq : B ∪ A = X := Finset.union_sdiff_of_subset hBX
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union, heq]
  have hmono : (∑ u ∈ S, (B.filter (NeighborhoodIncidence.Lone G u)).card) ≤
      ∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card :=
    Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hBX)
  have hcap (u : V) (hu : u ∈ S) :=
    NeighborhoodIncidence.local_capacity G C hCG htri v u S X
      (hCG ((C.mem_neighborFinset v u).mp hu).symm) hvS hvX hSX
  have degree (u : V) (hu : u ∈ S) := hmax u
    ((C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩)
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).1.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  have hlone : (∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card) +
      (∑ u ∈ S, C.degree u) ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).2.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  refine ⟨v, A, hv, Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxB (Finset.mem_filter.mpr ⟨hxX, h⟩)
  · have hA : A.card = X.card - B.card := Finset.card_sdiff_of_subset hBX
    have hcardB := Finset.card_le_card hBX
    have hX : X.card + (S.card + 1) = Fintype.card V := by
      change (insert v S)ᶜ.card + (S.card + 1) = _
      rw [← Finset.card_insert_of_notMem hvS, Finset.card_compl_add_card]
    change 3 * S.card + S.card * S.card ≤
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + ∑ u ∈ S, C.degree u at hvdense
    change 2 * Fintype.card V + S.card * S.card + 2 * S.card +
      (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤
      2 * A.card + 2 * (D * S.card) + 2
    omega

theorem safe_outsider_bound (D : ℕ) (hmax : ∀ u, G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 :=
  safe_outsider_bound_on_core C G D (fun u _ => hmax u) hCG hedge hdensity htri


/-- Specializing to maximum degree eight, the selected core link has exactly eight
vertices. There are at least `n−25` safe outsiders, so one can be appended at order 26. -/
theorem exists_nine_of_degree_eight (horder : 26 ≤ Fintype.card V)
    (hmax : ∀ u, G.degree u ≤ 8) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hmin : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (T : Finset V), Disjoint (C.neighborFinset v) T ∧
      G.IsIndepSet (T : Set V) ∧
      (∀ x ∈ T, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      9 ≤ (C.neighborFinset v).card + T.card := by
  classical
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    safe_outsider_bound C G 8 hmax hCG hedge hdensity htri
  have hdeg := le_antisymm ((SimpleGraph.degree_le_of_le (v := v) hCG).trans (hmax v)) (hmin v hv)
  rw [hdeg] at hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsub : ({x} : Finset V) ⊆ A := Finset.singleton_subset_iff.mpr hx
  refine ⟨v, {x}, ?_, ?_, fun z hz => hsafe z (hsub hz), ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hzx
    exact (Finset.mem_compl.mp (hout (hsub hzx))) (Finset.mem_insert_of_mem hz)
  · rw [← SimpleGraph.isClique_compl, Finset.coe_singleton]
    exact SimpleGraph.isClique_singleton x
  · rw [C.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton]


end Erdos151.WeightedNeighborhood

/-! From a weighted core neighborhood to a nine-vertex free set. -/

namespace Erdos151Research

open SimpleGraph CoreDensity Erdos151.NeighborhoodExtension

open scoped Classical

theorem bound_of_large_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (large : Erdos151.H n ≤ G.degree v) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  calc
    G.cliqueTransversalNumber ≤ ((G.neighborFinset v)ᶜ).card :=
      csInf_le' ⟨_,neighborhood_compl_transversal v,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left large n

theorem bound_at_most_eight {n : ℕ} (hk : Erdos151.H n ≤ 8)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases arrow : Arrow G
  · obtain ⟨C,hCG,hmin⟩ := exists_minimal_core G arrow
    obtain ⟨v,w,adj⟩ := exists_edge_of_arrow hmin.1
    have d := minimal_core_degree C (CliqueFree.anti hCG hK) hmin adj
    exact bound_of_large_degree G v (hk.trans (d.trans (C.degree_le_of_le hCG)))
  · obtain ⟨c,hc⟩ : ∃ c, X1 G c := Classical.not_not.mp arrow
    exact bound_of_good_coloring n G c hc

theorem bound_of_core_extension {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (v : Fin n) (T : Finset (Fin n)) (disj : Disjoint (C.neighborFinset v) T)
    (ind : G.IsIndepSet (T : Set (Fin n)))
    (safe : ∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x)
    (size : Erdos151.H n ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hcore : G.IsCliqueTransversal (C.neighborFinset v)ᶜ := by
    intro Q hQ
    obtain ⟨a,ha,hout⟩ := neighborhood_compl_transversal (G := G) v Q hQ
    refine ⟨a,ha,Finset.mem_compl.mpr (fun hin => (Finset.mem_compl.mp hout) ?_)⟩
    exact (G.mem_neighborFinset v a).mpr (hCG ((C.mem_neighborFinset v a).mp hin))
  have transv := safe_independent_union hcore ind safe
  calc
    G.cliqueTransversalNumber ≤ ((C.neighborFinset v ∪ T)ᶜ).card := csInf_le' ⟨_,transv,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint disj]
      exact Nat.sub_le_sub_left size n

/-- Reduce a numerical threshold to its sparse minimal Ramsey-core case. -/
theorem bound_of_core_case {n k : ℕ} (hk : Erdos151.H n ≤ k)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4)
    (core_case : (∀ v, G.degree v < k) → ∀ C : SimpleGraph (Fin n), C ≤ G →
      (∃ x y, C.Adj x y) → Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
      (∀ u, 0 < C.degree u → 8 ≤ C.degree u) →
      (∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) →
      ∃ (v : Fin n) (T : Finset (Fin n)), Disjoint (C.neighborFinset v) T ∧
        G.IsIndepSet (T : Set _) ∧ (∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x) ∧
        k ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases small : ∀ v, G.degree v < k
  · by_cases arrow : Arrow G
    · obtain ⟨C, hCG, hmin⟩ := exists_minimal_core G arrow
      have degree (u : Fin n) (hu : 0 < C.degree u) : 8 ≤ C.degree u := by
        obtain ⟨a, hca⟩ := (C.degree_pos_iff_exists_adj u).mp hu
        exact minimal_core_degree C (CliqueFree.anti hCG hK) hmin hca
      obtain ⟨v,T,disj,ind,safe,size⟩ := core_case small C hCG (exists_edge_of_arrow hmin.1)
        (minimal_core_density C hmin) degree (core_edge_has_common_neighbor hmin)
      exact bound_of_core_extension G C hCG v T disj ind safe (hk.trans size)
    · obtain ⟨c,hc⟩ : ∃ c, X1 G c := Classical.not_not.mp arrow
      exact bound_of_good_coloring n G c hc
  · push Not at small
    obtain ⟨v,hv⟩ := small
    exact bound_of_large_degree G v (hk.trans hv)

theorem bound_at_most_nine {n : ℕ} (hn : 26 ≤ n) (hk : Erdos151.H n ≤ 9)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_core_case hk G hK
  intro small C hCG hedge hdensity hmin htri
  exact Erdos151.WeightedNeighborhood.exists_nine_of_degree_eight C G (by simpa using hn)
    (fun u => Nat.le_of_lt_succ (small u)) hCG hedge hdensity hmin htri


end Erdos151Research

/-! An independent-set certificate shared by Ramsey witnesses of different orders. -/

namespace Erdos151Research.RamseyCertificate

/-- Branch on whether an independent set contains the first candidate. -/
def X4 {V : Type*} (adj : V → V → Bool) : ℕ → ℕ → List V → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, a :: tail =>
        X4 adj fuel (k + 1) tail && X4 adj fuel k (tail.filter fun b => !adj a b)
      | _, _ => false

theorem bounded_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V) (checked : X4 adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset V} {ys : List V} (incl : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length := by
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [X4] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons a tail =>
      cases cap with
      | zero => simp [X4] at checked
      | succ k =>
        have both : X4 adj fuel (k+1) tail = true ∧
            X4 adj fuel k (tail.filter fun b => !adj a b) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [X4, long] using checked
        by_cases ha : a ∈ s
        · have hsmall : (s.erase a).card ≤ k := by
            apply ih k _ (s.erase a) both.2
            · intro x hx
              obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
              apply List.mem_filter.mpr
              exact ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by simp [ind a ha x hs hxa.symm]⟩
            · intro x hx y hy hxy
              exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          have := Finset.card_erase_add_one ha
          omega
        · apply ih (k+1) tail s both.1 _ ind
          intro x hx
          exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))

end Erdos151Research.RamseyCertificate

/-! The finite threshold from a 25-vertex circulant and restriction. -/

namespace Erdos151Research.SmallThresholds

open SimpleGraph RamseyCertificate

theorem upper_of_cyclic {m cap : ℕ} [NeZero m] (p : Fin m → Bool)
    (flip : ∀ x, p (-x) = p x) (zero : p 0 = false)
    (tri : ∀ x y, p x = true → p y = true → p (x-y) = false)
    (checked : X4 (fun a b => p (a-b)) m cap (List.finRange m) = true)
    {n : ℕ} (hn : n ≤ m) : Erdos151.H n ≤ cap := by
  let e := Fin.castLEEmb hn
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => p (e a - e b) = true
      symm := ⟨by intro a b h; rwa [← neg_sub (e a) (e b), flip]⟩
      loopless := ⟨by intro a; simp [zero]⟩ }
  have free : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,-⟩ := is3Clique_iff.mp ht
    have contradiction := tri (e a-e c) (e a-e b) ac ab
    have cancel : (e a-e c)-(e a-e b) = e b-e c := by abel
    rw [cancel] at contradiction
    exact Bool.noConfusion (contradiction.symm.trans bc)
  obtain ⟨s,hs⟩ := Erdos151Research.ThresholdNine.independent_at_threshold n L free
  have bound : (s.map e).card ≤ cap := by
    apply bounded_sound _ m cap (List.finRange m) _ checked
    · intro x _; exact List.mem_finRange x
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg e he)))
  simpa only [Finset.card_map, hs.card_eq] using bound

def p25 (x : Fin 25) := [1,3,8,17,22,24].contains x.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem at_most_eight {n : ℕ} (hn : n ≤ 25) : Erdos151.H n ≤ 8 := by
  exact upper_of_cyclic p25 (by decide) (by decide) (by decide) (by decide +kernel) hn


end Erdos151Research.SmallThresholds

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1.H1 := by
  intro n threshold G four
  by_cases small : n ≤ 25
  · exact Erdos151Research.bound_at_most_eight (Erdos151Research.SmallThresholds.at_most_eight small) G four
  · exact Erdos151Research.bound_at_most_nine (by omega) threshold G four
