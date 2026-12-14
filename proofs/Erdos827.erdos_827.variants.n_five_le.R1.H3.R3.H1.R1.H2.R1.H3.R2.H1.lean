import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

/-
# Five points with distinct circumradii on a rectangular conic

In fact ten points suffice when there are no opposite pairs. Translate to
the centre and use orthogonal linear factors to obtain a chart U V = K.
The degenerate case is two lines. Otherwise U² distinguishes all the
points since the other point with the same square would be opposite.
This permits use of the ten-value part of the normalized chart argument.

For normalized squared coordinates x,y,z the score is four times the
squared circumradius. Among ten ordered values one can choose seven,
exchanging the chart axes if necessary, so the scores increase on the
comparisons needed below. For any two nested pairs at most one apex
can give a tie. OrderedSeven.seven checks the remaining finite choices.
The two source blocks below adapt the selection proof and the change
of coordinates from the other branch. The radius coloring is supplied
by the current branch's Erdos827RefinedGeo.radius_coloring.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
namespace OrderedSeven
def Increasing (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g

def Labels (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) : List ℝ :=
  [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]

private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f)
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [Labels, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

noncomputable def placed (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) : ℝ :=
  if a < i then f a i j else if a < j then f i a j else f i j a

def Unique (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    placed f i l a = placed f j k a → placed f i l b = placed f j k b → False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem seven (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup := by
  by_contra no
  have c01245 := collisions f mono no 0 1 2 4 5 (by decide)
  have c01246 := collisions f mono no 0 1 2 4 6 (by decide)
  have c01256 := collisions f mono no 0 1 2 5 6 (by decide)
  have c01345 := collisions f mono no 0 1 3 4 5 (by decide)
  have c01346 := collisions f mono no 0 1 3 4 6 (by decide)
  have c01356 := collisions f mono no 0 1 3 5 6 (by decide)
  have c01456 := collisions f mono no 0 1 4 5 6 (by decide)
  have c02345 := collisions f mono no 0 2 3 4 5 (by decide)
  have c02346 := collisions f mono no 0 2 3 4 6 (by decide)
  have c02356 := collisions f mono no 0 2 3 5 6 (by decide)
  have c02456 := collisions f mono no 0 2 4 5 6 (by decide)
  have c03456 := collisions f mono no 0 3 4 5 6 (by decide)
  have c12345 := collisions f mono no 1 2 3 4 5 (by decide)
  have c12346 := collisions f mono no 1 2 3 4 6 (by decide)
  have c12356 := collisions f mono no 1 2 3 5 6 (by decide)
  have c12456 := collisions f mono no 1 2 4 5 6 (by decide)
  have c13456 := collisions f mono no 1 3 4 5 6 (by decide)
  have c23456 := collisions f mono no 2 3 4 5 6 (by decide)
  have h016_026 := mono 0 1 6 0 2 6 (by decide)
  have h035_135 := mono 0 3 5 1 3 5 (by decide)
  have h035_045 := mono 0 3 5 0 4 5 (by decide)
  have h035_145 := mono 0 3 5 1 4 5 (by decide)
  have h035_245 := mono 0 3 5 2 4 5 (by decide)
  have h046_056 := mono 0 4 6 0 5 6 (by decide)
  have h145_245 := mono 1 4 5 2 4 5 (by decide)
  have h145_246 := mono 1 4 5 2 4 6 (by decide)
  have h134_235 := mono 1 3 4 2 3 5 (by decide)
  have h234_235 := mono 2 3 4 2 3 5 (by decide)
  have h126_136 := mono 1 2 6 1 3 6 (by decide)
  have h126_146 := mono 1 2 6 1 4 6 (by decide)
  have h034_035 := mono 0 3 4 0 3 5 (by decide)
  have h024_025 := mono 0 2 4 0 2 5 (by decide)
  have h124_234 := mono 1 2 4 2 3 4 (by decide)
  have h124_245 := mono 1 2 4 2 4 5 (by decide)
  have h235_245 := mono 2 3 5 2 4 5 (by decide)
  have h135_345 := mono 1 3 5 3 4 5 (by decide)
  have h245_345 := mono 2 4 5 3 4 5 (by decide)
  have h146_346 := mono 1 4 6 3 4 6 (by decide)
  have h015_026 := mono 0 1 5 0 2 6 (by decide)
  have h025_026 := mono 0 2 5 0 2 6 (by decide)
  have h125_135 := mono 1 2 5 1 3 5 (by decide)
  have h234_245 := mono 2 3 4 2 4 5 (by decide)
  have h046_146 := mono 0 4 6 1 4 6 (by decide)
  have h046_156 := mono 0 4 6 1 5 6 (by decide)
  have h134_234 := mono 1 3 4 2 3 4 (by decide)
  have h026_126 := mono 0 2 6 1 2 6 (by decide)
  have h026_136 := mono 0 2 6 1 3 6 (by decide)
  have h026_146 := mono 0 2 6 1 4 6 (by decide)
  have h146_156 := mono 1 4 6 1 5 6 (by decide)
  have h134_145 := mono 1 3 4 1 4 5 (by decide)
  have h134_245 := mono 1 3 4 2 4 5 (by decide)
  have h236_246 := mono 2 3 6 2 4 6 (by decide)
  have h036_136 := mono 0 3 6 1 3 6 (by decide)
  have h036_146 := mono 0 3 6 1 4 6 (by decide)
  have h146_246 := mono 1 4 6 2 4 6 (by decide)
  have h024_125 := mono 0 2 4 1 2 5 (by decide)
  have h124_125 := mono 1 2 4 1 2 5 (by decide)
  have h016_046 := mono 0 1 6 0 4 6 (by decide)
  have h025_125 := mono 0 2 5 1 2 5 (by decide)
  have h134_135 := mono 1 3 4 1 3 5 (by decide)
  have h025_046 := mono 0 2 5 0 4 6 (by decide)
  have h035_046 := mono 0 3 5 0 4 6 (by decide)
  have h045_046 := mono 0 4 5 0 4 6 (by decide)
  have h135_235 := mono 1 3 5 2 3 5 (by decide)
  have h126_236 := mono 1 2 6 2 3 6 (by decide)
  have h124_135 := mono 1 2 4 1 3 5 (by decide)
  have h016_036 := mono 0 1 6 0 3 6 (by decide)
  have h125_146 := mono 1 2 5 1 4 6 (by decide)
  have h135_145 := mono 1 3 5 1 4 5 (by decide)
  have h135_146 := mono 1 3 5 1 4 6 (by decide)
  have h015_016 := mono 0 1 5 0 1 6 (by decide)
  have h034_134 := mono 0 3 4 1 3 4 (by decide)
  have h026_036 := mono 0 2 6 0 3 6 (by decide)
  have h235_236 := mono 2 3 5 2 3 6 (by decide)
  have h136_146 := mono 1 3 6 1 4 6 (by decide)
  have h056_156 := mono 0 5 6 1 5 6 (by decide)
  have h246_346 := mono 2 4 6 3 4 6 (by decide)
  have h136_236 := mono 1 3 6 2 3 6 (by decide)
  have h036_046 := mono 0 3 6 0 4 6 (by decide)
  have h145_345 := mono 1 4 5 3 4 5 (by decide)
  have h136_346 := mono 1 3 6 3 4 6 (by decide)
  have h136_246 := mono 1 3 6 2 4 6 (by decide)
  have h034_235 := mono 0 3 4 2 3 5 (by decide)
  have h026_046 := mono 0 2 6 0 4 6 (by decide)
  have h025_035 := mono 0 2 5 0 3 5 (by decide)
  have h024_035 := mono 0 2 4 0 3 5 (by decide)
  have h124_134 := mono 1 2 4 1 3 4 (by decide)
  have h024_034 := mono 0 2 4 0 3 4 (by decide)
  have h024_134 := mono 0 2 4 1 3 4 (by decide)
  have h125_235 := mono 1 2 5 2 3 5 (by decide)
  have h036_056 := mono 0 3 6 0 5 6 (by decide)
  have h036_156 := mono 0 3 6 1 5 6 (by decide)
  have h134_236 := mono 1 3 4 2 3 6 (by decide)
  have h124_236 := mono 1 2 4 2 3 6 (by decide)
  have h025_135 := mono 0 2 5 1 3 5 (by decide)
  have h016_056 := mono 0 1 6 0 5 6 (by decide)
  have h024_135 := mono 0 2 4 1 3 5 (by decide)
  have h235_345 := mono 2 3 5 3 4 5 (by decide)
  have h034_045 := mono 0 3 4 0 4 5 (by decide)
  have h034_145 := mono 0 3 4 1 4 5 (by decide)
  have h045_245 := mono 0 4 5 2 4 5 (by decide)
  have h235_246 := mono 2 3 5 2 4 6 (by decide)
  have h235_346 := mono 2 3 5 3 4 6 (by decide)
  have h135_245 := mono 1 3 5 2 4 5 (by decide)
  have h236_346 := mono 2 3 6 3 4 6 (by decide)
  have h025_045 := mono 0 2 5 0 4 5 (by decide)
  have h125_245 := mono 1 2 5 2 4 5 (by decide)
  have h234_345 := mono 2 3 4 3 4 5 (by decide)
  have h015_025 := mono 0 1 5 0 2 5 (by decide)
  have h125_236 := mono 1 2 5 2 3 6 (by decide)
  have h025_145 := mono 0 2 5 1 4 5 (by decide)
  have h026_156 := mono 0 2 6 1 5 6 (by decide)
  have h124_235 := mono 1 2 4 2 3 5 (by decide)
  have h015_046 := mono 0 1 5 0 4 6 (by decide)
  have h046_246 := mono 0 4 6 2 4 6 (by decide)
  have h046_256 := mono 0 4 6 2 5 6 (by decide)
  have h045_145 := mono 0 4 5 1 4 5 (by decide)
  have h025_126 := mono 0 2 5 1 2 6 (by decide)
  have h135_236 := mono 1 3 5 2 3 6 (by decide)
  exact (split5 c02356
    (fun e0 => (split5 c01356
      (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_135) e))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_246) e))))
        (fun e2 => (split5 c01256
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e4 => (split5 c12356
              (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_136) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_146) (Eq.symm e)))
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                  (fun e7 => (split5 c03456
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                      (fun e9 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e3) e9) e2))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
                  (fun e7 => (split5 c01246
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                    (fun e => (unq 0 2 4 6 1 3 (by decide) e e7))
                    (fun e8 => (split5 c01245
                      (fun e9 => (unq 1 2 4 5 0 3 (by decide) e9 (Eq.trans (Eq.symm e1) e7)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e8) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (split5 c03456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                        (fun e10 => (unq 1 3 5 6 2 4 (by decide) e5 (Eq.trans (Eq.symm e2) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e6) e))))))
              (fun e => (unq 1 2 5 6 0 3 (by decide) e3 e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e4)) h046_156) (Eq.symm e)))
              (fun e5 => (split5 c02346
                (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                (fun e6 => (split5 c12346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e6)) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e6 => (split5 c12346
                  (fun e7 => (split5 c12456
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_145) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_156) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h236_246) e))))
                  (fun e7 => (unq 2 3 5 6 0 1 (by decide) e0 (Eq.trans (Eq.trans e7 (Eq.symm e6)) e1)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))))))
            (fun e4 => (unq 1 2 5 6 0 4 (by decide) e3 (Eq.trans (Eq.symm e2) e4)))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e => (unq 0 2 5 6 1 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
                (fun e6 => (split5 c01245
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (split5 c12346
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e8)) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_136) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_146) (Eq.symm e)))
                      (fun e9 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.trans (Eq.symm e9) (Eq.symm e2)) e4)))))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (unq 0 2 4 5 1 3 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e => (unq 0 1 4 5 2 6 (by decide) e e2))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e3) h016_036) e5) (Eq.symm e)))))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_146 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_146 (Eq.symm e2)) (Eq.symm e)))))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_146) e))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e3 => (split5 c03456
            (fun e4 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_146) (Eq.symm e)))
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c01346
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (unq 0 1 5 6 3 4 (by decide) (Eq.trans e4 e9) e2))))
                    (fun e => (unq 0 3 4 6 1 2 (by decide) e e5))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_145 (Eq.symm e2)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e6)) h146_156) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h146_156) (Eq.symm e)))))))
              (fun e => (unq 0 2 4 6 3 5 (by decide) e e3))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c12346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e1) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_146) (Eq.symm e)))
                    (fun e8 => (split5 c12456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.trans (Eq.symm e2) e5) h234_235) (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h235_245) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h136_146) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h056_156) (Eq.symm e)))
                      (fun e9 => (split5 c13456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e2) h046_056) e1) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e3) h245_345) e))
                        (fun e => (unq 1 3 5 6 2 4 (by decide) e7 e))
                        (fun e10 => (unq 2 3 5 6 0 4 (by decide) e0 (Eq.trans (Eq.symm e9) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h246_346) e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e3)) h056_156) (Eq.symm e)))
                  (fun e7 => (unq 1 2 3 5 4 6 (by decide) (Eq.trans (Eq.symm e2) e5) e7))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h045_046 e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e2) h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e3 h245_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))))
    (fun e0 => (split5 c12346
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_136) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_146) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans_eq h034_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_036) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e1) e))))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e2)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                        (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                        (fun e10 => (split5 c01456
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
                          (fun e => (unq 0 1 5 6 2 4 (by decide) e5 e))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h145_246 (Eq.symm e10)) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h146_246 (Eq.symm e10)) (Eq.symm e)))))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e7))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e6) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e6) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h035_045) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e9 => (unq 1 3 4 5 0 2 (by decide) e9 (Eq.trans (Eq.symm e5) e2)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e6) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e2)) e5) (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h125_135) e))))))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e5)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_056) (Eq.symm e)))))
            (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_236 (Eq.symm e2)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e2)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_236 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e2)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_236 (Eq.symm e2)) h046_056) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_146) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_146) (Eq.symm e)))))
          (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_156) (Eq.symm e)))))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_056) (Eq.symm e)))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e2) e))))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e2 => (split5 c01346
          (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e2) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h034_134) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c01346
            (fun e4 => (split5 c12356
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_045) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_145) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h145_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e2 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
                  (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                  (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                  (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                  (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e4) e6) (Eq.trans e0 (Eq.symm e5))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))
            (fun e => (unq 0 3 4 6 1 2 (by decide) e e2))
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))))
    (fun e0 => (split5 c03456
      (fun e1 => (split5 c02456
        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e1) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h045_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_246) e))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e0) h235_345) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_346) e))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c12356
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c01456
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_145) e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e6) h045_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e5 h145_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e5) h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e5 h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c01345
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                  (fun e => (unq 0 1 4 5 3 6 (by decide) e e5))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01346
                      (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h035_045) e7) e))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h025_026) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e9) h134_234) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h134_234) e))
                        (fun e10 => (unq 1 2 4 5 0 3 (by decide) e6 (Eq.trans (Eq.trans (Eq.symm e2) (Eq.symm e4)) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h126_236) e))))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h045_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h126_136) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_235) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e4) e2) e))))
                (fun e6 => (split5 c03456
                  (fun e7 => (split5 c02456
                    (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e7) h045_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                    (fun e8 => (unq 3 4 5 6 0 2 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e4) e2) h135_345) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                  (fun e7 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e5) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                (fun e => (unq 0 1 4 5 2 6 (by decide) e e5))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h124_125 (Eq.symm e3)) e1) h035_045) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h035_045) (Eq.symm e)))))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e10 => (split5 c03456
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) h026_036) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e10) h245_345) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h245_345) e))
                          (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                          (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e8))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e5) e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e5) h045_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e6 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.symm e0) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_345) e))
              (fun e5 => (split5 c02456
                (fun e6 => (unq 2 4 5 6 0 3 (by decide) e6 (Eq.trans (Eq.symm e0) e5)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_136 e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c03456
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e9) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_245) e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_345) e))
                      (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e2 (Eq.trans (Eq.symm e4) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_145) e))
            (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c12456
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_245) e))
              (fun e => (unq 1 2 5 6 0 4 (by decide) e2 e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h056_156 e5) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_156 e5) h245_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_156 e5) h245_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                (fun e6 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e2) e6) e4))
                (fun e6 => (split5 c01245
                  (fun e => (unq 1 2 4 5 0 6 (by decide) e e5))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e6) e))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_025 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_135) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_026 e6) h124_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_235) e))))
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h125_135) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e9 => (split5 c02346
                        (fun e10 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e10) e6) (Eq.trans e1 (Eq.symm e3))))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_234) e))
                        (fun e10 => (unq 1 2 4 5 3 6 (by decide) (Eq.trans (Eq.symm e1) e10) e5))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e9)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e1)) h036_046) (Eq.symm e)))))))))
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_146) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e6 => (split5 c12456
                  (fun e7 => (unq 1 2 3 4 5 6 (by decide) (Eq.trans (Eq.symm e7) e3) e4))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_156) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e => (unq 1 2 4 5 0 6 (by decide) e e7))
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_016) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_026) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h235_245) (Eq.symm e6)) (Eq.symm e)))))
                    (fun e8 => (unq 0 1 4 5 2 6 (by decide) e8 (Eq.trans e0 (Eq.symm e4))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h125_135 (Eq.symm e1)) e5) (Eq.symm e)))))))
                (fun e6 => (unq 1 2 5 6 0 4 (by decide) e2 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e5 => (split5 c23456
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_246) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_256) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c12456
                    (fun e => (unq 2 4 5 6 0 1 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_156) (Eq.symm e)))
                    (fun e8 => (split5 c12345
                      (fun e => (unq 2 3 4 5 1 6 (by decide) e e6))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e10 => (unq 0 1 5 6 2 3 (by decide) (Eq.trans e10 (Eq.symm e9)) e1))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 1 2 4 5 3 6 (by decide) e e8))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h045_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h135_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 2 4 5 6 0 1 (by decide) e7 (Eq.trans e3 (Eq.symm e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))))
              (fun e5 => (unq 1 3 5 6 2 4 (by decide) e3 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e5)))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e => (unq 1 2 5 6 0 3 (by decide) e2 e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_046) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e1) h036_046) e3) (Eq.symm e)))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_136) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_345) e))
                (fun e6 => (unq 1 3 5 6 2 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) e3) (Eq.symm e)))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e6) h025_125) (Eq.symm e2)) (Eq.symm e)))
                  (fun e7 => (unq 2 3 4 5 0 1 (by decide) e6 (Eq.trans (Eq.symm e2) e7)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h126_136) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_126 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h035_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h136_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_345) e))
                (fun e6 => (split5 c02456
                  (fun e7 => (unq 2 4 5 6 0 3 (by decide) e7 (Eq.trans (Eq.symm e0) e6)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e6)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))))
        (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_236 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e0)) (Eq.symm e))))))
end OrderedSeven

namespace HyperbolaEight
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)

lemma rotate (x y z : ℝ) : score x y z = score y z x := by
  unfold score
  congr 1 <;> ring

noncomputable def gap (x h k : ℝ) : ℝ := (x-h)^2 + (x⁻¹-k)^2

set_option maxHeartbeats 1000000 in
lemma model {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4 * gap a ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2) =
    score (a^2) (b^2) (c^2) := by
  unfold gap score
  field_simp
  ring

lemma chord {a b h k u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (p : gap a h k = gap b h k) (q : gap a u v = gap b u v) :
    (h-u)*a*b = k-v := by
  have t : (a-b)*((h-u)*a*b-(k-v)) = 0 := by
    calc _ = -(a*b)/2 * ((gap a h k - gap b h k) - (gap a u v - gap b u v)) := by
              unfold gap
              field_simp
              ring
         _ = 0 := by rw [p,q]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ab))

lemma radius {a b c h k R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : gap a h k = R) (eb : gap b h k = R) (ec : gap c h k = R) :
    4*R = score (a^2) (b^2) (c^2) := by
  let u := (a+b+c+(a*b*c)⁻¹)/2
  let v := (a⁻¹+b⁻¹+c⁻¹+a*b*c)/2
  have A : 4 * gap a u v = score (a^2) (b^2) (c^2) := model ha hb hc
  have B := model hb hc ha
  have C := model hc ha hb
  rw [show (b+c+a+(b*c*a)⁻¹)/2 = u from by unfold u; ring,
      show (b⁻¹+c⁻¹+a⁻¹+b*c*a)/2 = v from by unfold v; ring,
      ← rotate (a^2) (b^2) (c^2)] at B
  rw [show (c+a+b+(c*a*b)⁻¹)/2 = u from by unfold u; ring,
      show (c⁻¹+a⁻¹+b⁻¹+c*a*b)/2 = v from by unfold v; ring,
      rotate (c^2) (a^2) (b^2)] at C
  have d := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hb ab (ea.trans eb.symm) (by linarith)
  have e := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hc ac (ea.trans ec.symm) (by linarith)
  have hu : h = u := by
    have : (h-u)*(a*(b-c)) = 0 := by linear_combination d - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr bc)))
  have kv : k = v := by rw [hu] at d; linarith
  rw [← ea,hu,kv,A]
end HyperbolaEight

/- Two different apex parameters cannot balance the same two disjoint pairs. -/
namespace HyperbolaEight

set_option maxHeartbeats 800000 in
lemma difference {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    score x y a - score z w a - (score x y b - score z w b) =
    (a-b)*(x*y-z*w)*(1+1/(a*b*x*y*z*w)) := by
  unfold score
  field_simp
  ring

lemma balance {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (xz : x < z) (xw : x < w) (ab : a ≠ b)
    (ea : score x y a = score z w a) (eb : score x y b = score z w b) : False := by
  have prod : x*y = z*w := by
    have d := difference hx hy hz hw ha hb
    rw [ea,eb,sub_self,sub_self,sub_self] at d
    have h : 0 < 1+1/(a*b*x*y*z*w) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right h.ne')).resolve_left
      (sub_ne_zero.mpr ab))
  have e : (1+y*a)*(1+a*x) = (1+w*a)*(1+a*z) := by
    unfold score at ea
    rw [prod,mul_assoc (1+z*w),mul_assoc (1+z*w)] at ea
    exact mul_left_cancel₀ (show 1+z*w ≠ 0 by positivity)
      ((div_left_inj' (show z*w*a ≠ 0 by positivity)).mp ea)
  have sum : x+y = z+w := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination e - a^2 * prod
  have t : (z-x)*(w-x) = 0 := by linear_combination x * sum - prod
  exact (mul_pos (sub_pos.mpr xz) (sub_pos.mpr xw)).ne' t

end HyperbolaEight

open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma step4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : 1 < x*u*y*z) : score x y z < score u y z := by
  have up : 0 < u := xp.trans hu
  have D : score u y z - score x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    unfold score
    field_simp
    ring
  apply sub_pos.mp
  rw [D]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)




end HyperbolaEight

/- Lifting the seven-parameter certificate to a plane configuration. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1500000 in
lemma of_ordered7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 7, p i ∈ X)
    (inj : ∀ i j, i < j → j < 7 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (mono : OrderedSeven.Increasing f) (unq : OrderedSeven.Unique f) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 7 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := OrderedSeven.seven f mono unq
  obtain ⟨col,track,-⟩ := Erdos827RefinedGeo.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 7 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : (OrderedSeven.Labels f a b c d e).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, OrderedSeven.Labels, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))

end HyperbolaEight

namespace HyperbolaEight

lemma placed7 (q : ℕ → ℝ) (i j a : ℕ) :
    OrderedSeven.placed (fun i j k => score (q i) (q j) (q k)) i j a =
      score (q i) (q j) (q a) := by
  unfold OrderedSeven.placed
  split_ifs
  · exact rotate _ _ _
  · change score (q i) (q a) (q j) = score (q i) (q j) (q a)
    unfold score
    congr 1 <;> ring
  · rfl

lemma unique7 (q : ℕ → ℝ) (hp : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j) :
    OrderedSeven.Unique (fun i j k => score (q i) (q j) (q k)) := by
  intro i j k l a b h ea eb
  simp only [placed7] at ea eb
  have ne : q a ≠ q b := by
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with r|r
    · exact (lt _ _ r (by omega)).ne
    · exact (lt _ _ r (by omega)).ne'
  exact balance (hp i (by omega)) (hp l (by omega)) (hp j (by omega)) (hp k (by omega))
    (hp a (by omega)) (hp b (by omega)) (lt _ _ (by omega) (by omega))
    (lt _ _ (by omega) (by omega)) ne ea eb

set_option maxHeartbeats 1200000 in
lemma increasing7 (q : ℕ → ℝ) (pos : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j)
    (start : 1 < q 0*q 1*q 2*q 4) :
    OrderedSeven.Increasing (fun i j k => score (q i) (q j) (q k)) := by
  have wk : ∀ i j, i ≤ j → j < 7 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 7 → 4 ≤ l → 1 < q i*q j*q k*q l := by
    intro i j k l a b c d lb
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p4 := pos 4 (by decide)
    exact start.trans_le (mul_le_mul (mul_le_mul (mul_le_mul (wk 0 i (by omega) (by omega))
      (wk 1 j (by omega) (by omega)) p1.le (pos i (by omega)).le)
      (wk 2 k (by omega) (by omega)) p2.le (mul_pos (pos i (by omega)) (pos j (by omega))).le)
      (wk 4 l (by omega) d) p4.le
      (mul_pos (mul_pos (pos i (by omega)) (pos j (by omega))) (pos k (by omega))).le)
  intro a b c d e g H
  have A : c = g ∨ score (q a) (q b) (q c) < score (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have B : b = e ∨ score (q a) (q b) (q g) < score (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have C : a = d ∨ score (q a) (q e) (q g) < score (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega) (by omega) ))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C


set_option maxHeartbeats 1200000 in
theorem selected7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (ps : ∀ i < 7, p i ∈ X) (t : ℝ² → ℝ) (A : ℝ)
    (nz0 : ∀ i < 7, t (p i) ≠ 0)
    (lt : ∀ i j, i < j → j < 7 → (t (p i))^2 < (t (p j))^2)
    (start : 1 < (t (p 0))^2*(t (p 1))^2*(t (p 2))^2*(t (p 4))^2)
    (metric : ∀ z : ℝ², ∃ h k : ℝ, ∀ i < 7, gap (t (p i)) h k = A*dist (p i) z^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let q := fun i => (t (p i))^2
  have ne : ∀ i j, i < j → j < 7 → t (p i) ≠ t (p j) :=
    fun i j ij j8 e => (lt i j ij j8).ne (congrArg (fun z : ℝ => z^2) e)
  refine of_ordered7 gp p ps (fun i j ij j8 e => ne i j ij j8 (congrArg t e))
    (fun i j k => score (q i) (q j) (q k))
    (increasing7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt start)
    (unique7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt)
    (fun r => 4*(A*r^2)) ?_
  intro i j k ij jk k8 r circ
  obtain ⟨o,ho⟩ := circ
  obtain ⟨h,l,metric'⟩ := metric o
  symm
  apply radius (h:=h) (k:=l) (nz0 i (by omega)) (nz0 j (by omega)) (nz0 k k8)
    (ne i j ij (by omega)) (ne i k (ij.trans jk) k8) (ne j k jk k8)
  · rw [metric' i (by omega),ho _ (by simp)]
  · rw [metric' j (by omega),ho _ (by simp)]
  · rw [metric' k k8,ho _ (by simp)]

end HyperbolaEight
namespace HyperbolaEight

lemma from_image (T : Finset ℝ²) (v : ℝ² → ℝ) {n : ℕ} (big : n ≤ (T.image v).card) :
    ∃ p : ℕ → ℝ², (∀ i < n, p i ∈ T) ∧ (∀ i j, i < j → j < n → v (p i) < v (p j)) := by
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin n, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < n then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using bt ⟨i,h⟩,?_⟩
  intro i j ij jn
  have ilt := ij.trans jn
  change v (p i) < v (p j)
  simp only [p, dif_pos ilt, dif_pos jn, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,ilt⟩ : Fin n) < ⟨j,jn⟩ from ij)

set_option maxHeartbeats 1600000 in
lemma ten_image {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (u v : ℝ² → ℝ) (card : 10 ≤ (S.image (fun p => u p ^ 2)).card) {A : ℝ} (_pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  obtain ⟨p,ps,lt⟩ := from_image S (fun p => u p ^ 2) card
  let q := fun i => (u (p i))^2
  have un : ∀ i < 10, u (p i) ≠ 0 := fun i hi => left_ne_zero_of_mul ((hyp _ (ps i hi)).trans_ne one_ne_zero)
  have qp : ∀ i < 10, 0 < q i := fun i h => sq_pos_of_ne_zero (un i h)
  have eqv : ∀ i < 10, (v (p i))^2 = (q i)⁻¹ := by
    intro i hi
    rw [← inv _ (ps i hi),inv_pow]
  by_cases high : 1 < q 3*q 4*q 5*q 7
  · refine selected7 gp (fun i => p (i+3)) (fun i h => sx (ps _ (by omega))) u A
      (fun i h => un _ (by omega)) (fun i j ij j8 => lt _ _ (by omega) (by omega)) high ?_
    intro z
    refine ⟨u z,v z,?_⟩
    intro i hi
    unfold gap
    rw [inv _ (ps (i+3) (by omega)),iso]
  · have low : q 2*q 4*q 5*q 6 < 1 := by
      have h : q 2 < q 3 := lt _ _ (by decide) (by decide)
      have h' : q 6 < q 7 := lt _ _ (by decide) (by decide)
      have z := mul_pos (qp 4 (by decide)) (qp 5 (by decide))
      have a := mul_lt_mul_of_pos_right h (mul_pos z (qp 6 (by decide)))
      have b := mul_lt_mul_of_pos_left h' (mul_pos (qp 3 (by decide)) z)
      linarith
    refine selected7 gp (fun i => p (6-i)) (fun i h => sx (ps _ (by omega))) v A
      (fun i h => right_ne_zero_of_mul ((hyp _ (ps (6-i) (by omega))).trans_ne one_ne_zero)) ?_ ?_ ?_
    · intro i j ij j8
      rw [eqv _ (by omega),eqv _ (by omega)]
      exact (inv_lt_inv₀ (qp _ (by omega)) (qp _ (by omega))).mpr
        (lt (6-j) (6-i) (by omega) (by omega))
    · change 1 < (v (p 6))^2*(v (p 5))^2*(v (p 4))^2*(v (p 2))^2
      rw [eqv 6 (by decide),eqv 5 (by decide),eqv 4 (by decide),eqv 2 (by decide),
        ← mul_inv_rev,← mul_inv_rev,← mul_inv_rev,← mul_assoc,← mul_assoc]
      have zp := mul_pos (mul_pos (mul_pos (qp 2 (by decide)) (qp 4 (by decide))) (qp 5 (by decide))) (qp 6 (by decide))
      exact (one_lt_inv₀ zp).mpr low
    · intro z
      refine ⟨v z,u z,?_⟩
      intro i hi
      unfold gap
      rw [← inv _ (ps (6-i) (by omega)),inv_inv,inv _ (ps (6-i) (by omega)),add_comm,iso]


end HyperbolaEight

namespace ConicSelection

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.lean (via LTS Wiki)
lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring

lemma factor {A B C : ℝ} (nd : A^2+B^2 ≠ 0) :
    ∃ u v K : ℝ, 0 < u^2+v^2 ∧ ∀ x y : ℝ, A*(x^2-y^2)+B*(2*x*y)=C →
      (u*x+v*y)*(v*x-u*y)=K := by
  rcases eq_or_ne A 0 with rfl | h
  · have bn : B ≠ 0 := by intro h; rw [h] at nd; norm_num at nd
    refine ⟨0,1,C/(2*B),by norm_num,?_⟩
    intro x y eq
    apply (eq_div_iff (by positivity : (2:ℝ)*B ≠ 0)).mpr
    linear_combination eq
  · let v := B + Real.sqrt (A^2+B^2)
    have vv : v^2 - A^2 = 2*B*v := by
      unfold v
      nlinarith [Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)]
    refine ⟨A,v,v*C,by positivity,?_⟩
    intro x y eq
    linear_combination v*eq + x*y*vv


/-- In a nondegenerate chart either sign of K allows normalization by a similarity.
The antipodal exclusion gives the full image cardinality after squaring. -/
lemma scaled {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (u v : ℝ² → ℝ) {D K : ℝ}
    (pos : 0 < D) (nk : K ≠ 0)
    (hyp : ∀ x ∈ S, u x * v x = K)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = D*dist x y^2)
    (apart : ∀ x ∈ S, ∀ y ∈ S, u x = -u y → v x = -v y → x = y) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,prod,ab⟩ : ∃ a b : ℝ, a*b = K ∧ a^2 = b^2 := by
    rcases lt_or_gt_of_ne nk with h|h
    · refine ⟨Real.sqrt (-K),-Real.sqrt (-K),?_,by ring⟩
      rw [mul_neg,← sq,Real.sq_sqrt (by linarith),neg_neg]
    · exact ⟨Real.sqrt K,Real.sqrt K,by rw [← sq,Real.sq_sqrt h.le],rfl⟩
  have na : a ≠ 0 := left_ne_zero_of_mul (prod.trans_ne nk)
  have nb : b ≠ 0 := right_ne_zero_of_mul (prod.trans_ne nk)
  refine HyperbolaEight.ten_image gp sx (fun x => u x/a) (fun x => v x/b)
    ?_ (A:=D/a^2) (by positivity) ?_ ?_
  · refine card.trans (ge_of_eq (card_image_of_injOn ?_))
    intro x hx y hy eq
    change (u x/a)^2 = (u y/a)^2 at eq
    have ux : u x ≠ 0 := left_ne_zero_of_mul ((hyp x hx).trans_ne nk)
    rw [div_pow, div_pow] at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' (pow_ne_zero 2 na)).mp eq) with h | h
    · have h' : v x = v y := by
        apply mul_left_cancel₀ ux
        rw [hyp x hx, h, hyp y hy]
      have e := iso x y
      rw [h, h', sub_self, sub_self] at e
      norm_num at e
      exact e.resolve_left pos.ne'
    · apply apart x hx y hy h
      apply mul_left_cancel₀ ux
      rw [hyp x hx, mul_neg, h, neg_mul, neg_neg, hyp y hy]
  · intro x hx
    rw [div_mul_div_comm,hyp x hx,prod,div_self nk]
  · intro x y
    rw [← sub_div,← sub_div, div_pow,div_pow,← ab,← add_div,iso]
    ring

set_option maxHeartbeats 1500000 in
theorem rectangular {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (M : ℝ²) (A B C : ℝ)
    (nd : A^2+B^2 ≠ 0)
    (onCurve : ∀ p ∈ S, A*((4*p 0-M 0)^2-(4*p 1-M 1)^2)+B*(2*(4*p 0-M 0)*(4*p 1-M 1)) = C)
    (asym : ∀ p ∈ S, ∀ q ∈ S, 4*(p 0+q 0) = 2*M 0 → 4*(p 1+q 1) = 2*M 1 → p = q) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,v,K,pos,f⟩ := factor (C:=C) nd
  let U := fun p : ℝ² => u*(4*p 0-M 0)+v*(4*p 1-M 1)
  let V := fun p : ℝ² => v*(4*p 0-M 0)-u*(4*p 1-M 1)
  have hyp : ∀ x ∈ S, U x * V x = K := fun x hx => f _ _ (onCurve x hx)
  have nk : K ≠ 0 := by
    intro k0
    have lu := collinear_le_two gp.1
      (α:=4*u) (β:=4*v) (γ:=-(u*M 0+v*M 1)) (by nlinarith)
    have lv := collinear_le_two gp.1
      (α:=4*v) (β:=-(4*u)) (γ:=u*M 1-v*M 0) (by nlinarith)
    have sub : S ⊆ (X.filter (fun p => 4*u*p 0 + 4*v*p 1 + -(u*M 0+v*M 1) = 0)) ∪
        (X.filter (fun p => 4*v*p 0 + -(4*u)*p 1 + (u*M 1-v*M 0) = 0)) := by
      intro x hx
      rcases mul_eq_zero.mp ((hyp x hx).trans k0) with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨sx hx,by unfold U at g; linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨sx hx,by unfold V at g; linarith⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  refine scaled gp sx card U V (D:=16*(u^2+v^2)) (by positivity) nk hyp ?_ ?_
  · intro x y
    unfold U V
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    ring
  · intro p hp q hq hU hV
    unfold U at hU
    unfold V at hV
    apply asym p hp q hq
    · apply mul_left_cancel₀ pos.ne'
      linear_combination u * hU + v * hV
    · apply mul_left_cancel₀ pos.ne'
      linear_combination v * hU - u * hV

end ConicSelection

open ConicSelection

set_option maxHeartbeats 1500000 in
/-- The rich case holds with ten points. M is four times the centre, so
the last hypothesis rules out two distinct points whose sum is M/2. -/
theorem ConicSelection.ten : ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) →
  ∀ Z ⊆ X, 10 ≤ Z.card →
  (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
    (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
    (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  intro X gp A B D E F nz Z sub card curve apart
  have nd := sq_sum_ne_zero nz
  let M : ℝ² := !₂[-2 * (A*D+B*E) / (A^2+B^2), 2 * (A*E-B*D) / (A^2+B^2)]
  have m₀ : (A^2+B^2) * M 0 = -2 * (A*D+B*E) := by
    change (A^2+B^2) * (-2 * (A*D+B*E) / (A^2+B^2)) = _
    field_simp
  have m₁ : (A^2+B^2) * M 1 = 2 * (A*E-B*D) := by
    change (A^2+B^2) * (2 * (A*E-B*D) / (A^2+B^2)) = _
    field_simp
  have hx : A*M 0 + B*M 1 = -2*D := by
    apply mul_left_cancel₀ nd
    linear_combination A*m₀ + B*m₁
  have hy : B*M 0 - A*M 1 = -2*E := by
    apply mul_left_cancel₀ nd
    linear_combination B*m₀ - A*m₁
  apply rectangular gp sub card M A B
    (A*((M 0)^2-(M 1)^2)+B*(2*M 0*M 1)-16*F) nd
  · intro p hp
    linear_combination 16 * curve p hp - 8 * p 0 * hx - 8 * p 1 * hy
  · intro p hp q hq h₀ h₁
    by_contra ne
    rcases apart p hp q hq ne with h|h
    · apply h
      linear_combination (A^2+B^2)/4 * h₀ + 1/2 * m₀
    · apply h
      linear_combination (A^2+B^2)/4 * h₁ + 1/2 * m₁

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H1 := by
  intro X gp A B D E F nz Z sub card curve apart
  exact ConicSelection.ten X gp A B D E F nz Z sub (by omega) curve apart
