import OMAReductions.R_SnakeInBox_snake_dim_nine_lower_bound_R1

-- Step SnakeInBox.snake_dim_nine_lower_bound.R1.H1: hypothesis H1 of reduction SnakeInBox.snake_dim_nine_lower_bound.R1
-- Credit: @scipher888
-- Witness: length-190 snake in Q_9 from Math-AI-Caltech/Snake-in-the-Box (beam_anchor_dim9_190.csv)

namespace SnakeDim9H1

open SnakeInBox SimpleGraph symmDiff

/-- Decode a natural number `< 512` into its bit-subset in `Finset (Fin 9)`. -/
def toVert (x : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 => (x / 2 ^ i.val) % 2 = 1

/-- Pure-`ℕ` Hamming distance on the lower 9 bits (fast in the Lean kernel). -/
def hamming9 (x y : ℕ) : ℕ :=
  (if x % 2 = y % 2 then 0 else 1) +
  (if (x / 2) % 2 = (y / 2) % 2 then 0 else 1) +
  (if (x / 4) % 2 = (y / 4) % 2 then 0 else 1) +
  (if (x / 8) % 2 = (y / 8) % 2 then 0 else 1) +
  (if (x / 16) % 2 = (y / 16) % 2 then 0 else 1) +
  (if (x / 32) % 2 = (y / 32) % 2 then 0 else 1) +
  (if (x / 64) % 2 = (y / 64) % 2 then 0 else 1) +
  (if (x / 128) % 2 = (y / 128) % 2 then 0 else 1) +
  (if (x / 256) % 2 = (y / 256) % 2 then 0 else 1)

private lemma mem_symmDiff_toVert (x y : ℕ) (i : Fin 9) :
    i ∈ toVert x ∆ toVert y ↔ (x / 2 ^ i.val) % 2 ≠ (y / 2 ^ i.val) % 2 := by
  simp only [toVert, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (x / 2 ^ i.val) % 2 = 0 ∨ (x / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hy : (y / 2 ^ i.val) % 2 = 0 ∨ (y / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  omega

private lemma card_symmDiff_toVert (x y : ℕ) :
    (toVert x ∆ toVert y).card = hamming9 x y := by
  have hcard : (toVert x ∆ toVert y).card =
      ∑ i : Fin 9, if (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2 then 0 else 1 := by
    rw [show toVert x ∆ toVert y = Finset.univ.filter (fun i : Fin 9 => i ∈ toVert x ∆ toVert y) by simp,
        Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2
    · simp [mem_symmDiff_toVert, h]
    · simp [mem_symmDiff_toVert, h]
  rw [hcard]
  simp only [Fin.sum_univ_succ, hamming9]
  norm_num
  ring

private lemma adj_toVert_iff (x y : ℕ) :
    (Hypercube 9).Adj (toVert x) (toVert y) ↔ hamming9 x y = 1 := by
  simp only [Hypercube, SimpleGraph.fromRel_adj, card_symmDiff_toVert]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rw [show hamming9 x y = hamming9 y x by
        simp only [hamming9, eq_comm]]
      exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    have h0 : (toVert x ∆ toVert y).card = 0 := by rw [heq, symmDiff_self]; rfl
    rw [card_symmDiff_toVert] at h0
    omega

private lemma toVert_inj {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (h : toVert x = toVert y) : x = y := by
  have hbit : ∀ i : Fin 9, (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2 := by
    intro i
    have hi : i ∈ toVert x ↔ i ∈ toVert y := by rw [h]
    simp only [toVert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hxm : (x / 2 ^ i.val) % 2 = 0 ∨ (x / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hym : (y / 2 ^ i.val) % 2 = 0 ∨ (y / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    omega
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2
  have h3 := hbit 3; have h4 := hbit 4; have h5 := hbit 5
  have h6 := hbit 6; have h7 := hbit 7; have h8 := hbit 8
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

/-- Explicit 191-vertex induced path (length 190) in `Hypercube 9`. -/
def snakeVerts : List ℕ := [
  0, 1, 3, 7, 15, 13, 12, 28, 20, 22, 18, 26, 27, 25, 57, 49,
  51, 55, 63, 62, 46, 42, 40, 104, 72, 88, 80, 81, 85, 87, 95, 94,
  78, 70, 66, 98, 114, 122, 123, 107, 111, 109, 125, 124, 116, 100, 36, 37,
  165, 167, 175, 171, 169, 137, 136, 152, 144, 145, 149, 151, 159, 158, 142, 134,
  130, 162, 178, 182, 180, 188, 172, 236, 238, 254, 255, 247, 243, 211, 210, 218,
  202, 203, 207, 199, 197, 196, 212, 220, 221, 217, 249, 248, 240, 224, 225, 481,
  417, 419, 387, 391, 399, 397, 396, 412, 404, 406, 402, 410, 411, 409, 441, 440,
  424, 488, 456, 472, 464, 465, 469, 471, 479, 478, 462, 454, 450, 482, 498, 506,
  507, 491, 495, 493, 509, 508, 500, 484, 420, 422, 430, 446, 447, 439, 437, 309,
  308, 316, 300, 301, 303, 299, 315, 314, 306, 290, 258, 262, 260, 261, 325, 327,
  323, 355, 371, 375, 383, 382, 366, 362, 330, 346, 338, 342, 340, 348, 349, 285,
  287, 279, 275, 273, 272, 280, 264, 265, 329, 361, 377, 376, 368, 352, 320
]

/-- Check consecutive steps have Hamming distance 1. -/
def checkSteps : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (hamming9 a b == 1) && checkSteps (b :: rest)

/-- Check vertex `a` is distinct from and non-adjacent to all vertices in `l`. -/
def checkFar (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => (a != b) && (hamming9 a b != 1) && checkFar a rest

/-- Check no repeated vertices and no chords among non-consecutive vertices. -/
def checkInduced : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a != b) && checkFar a rest && checkInduced (b :: rest)

/-- Check all vertices are `< 512`. -/
def checkBound : List ℕ → Bool
  | [] => true
  | a :: rest => (a < 512) && checkBound rest

private lemma snake_len : snakeVerts.length = 191 := by decide +kernel
private lemma snake_bound : checkBound snakeVerts = true := by decide +kernel
private lemma snake_steps : checkSteps snakeVerts = true := by decide +kernel
private lemma snake_induced : checkInduced snakeVerts = true := by decide +kernel

/-- Last vertex of a nonempty list `a :: rest` (definitionally reduces on cons). -/
def lastV : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: rest => lastV b rest

/-- Build a walk in `Hypercube 9` from a non-empty list with valid consecutive steps. -/
def buildWalk : (a : ℕ) → (rest : List ℕ) → checkSteps (a :: rest) = true →
    (Hypercube 9).Walk (toVert a) (toVert (lastV a rest))
  | _, [], _ => SimpleGraph.Walk.nil
  | a, b :: rest, h =>
    have h1 : hamming9 a b = 1 := by
      simp only [checkSteps, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    have h2 : checkSteps (b :: rest) = true := by
      simp only [checkSteps, Bool.and_eq_true] at h
      exact h.2
    SimpleGraph.Walk.cons ((adj_toVert_iff a b).mpr h1) (buildWalk b rest h2)

private lemma buildWalk_length (a : ℕ) (rest : List ℕ) (h : checkSteps (a :: rest) = true) :
    (buildWalk a rest h).length = rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.length_cons]
    exact congrArg (· + 1) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma buildWalk_support (a : ℕ) (rest : List ℕ) (h : checkSteps (a :: rest) = true) :
    (buildWalk a rest h).support = (a :: rest).map toVert := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.map_cons]
    exact congrArg (toVert a :: ·) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma mem_checkBound {l : List ℕ} (hb : checkBound l = true) {x : ℕ} (hx : x ∈ l) :
    x < 512 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb.1
    · exact ih hb.2 hx'

private lemma mem_checkFar {a : ℕ} {l : List ℕ} (hf : checkFar a l = true) {b : ℕ} (hb : b ∈ l) :
    a ≠ b ∧ hamming9 a b ≠ 1 := by
  induction l with
  | nil => cases hb
  | cons c rest ih =>
    simp only [checkFar, Bool.and_eq_true, bne_iff_ne] at hf
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hf.1
    · exact ih hf.2 hb'

private lemma nodup_of_checkInduced {l : List ℕ} (hi : checkInduced l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_singleton a
    | cons b rest' =>
      simp only [checkInduced, Bool.and_eq_true, bne_iff_ne] at hi
      rw [List.nodup_cons]
      refine ⟨?_, ih hi.2⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hi.1.1 rfl
      · exact (mem_checkFar hi.1.2 hmem').1 rfl

private lemma buildWalk_adj_of_mem_adj {a : ℕ} {rest : List ℕ}
    (hs : checkSteps (a :: rest) = true) (hi : checkInduced (a :: rest) = true)
    {x y : ℕ} (hx : x ∈ a :: rest) (hy : y ∈ a :: rest) (hadj : hamming9 x y = 1) :
    (buildWalk a rest hs).toSubgraph.Adj (toVert x) (toVert y) := by
  induction rest generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy
    simp [hamming9] at hadj
  | cons b rest' ih =>
    have hs' : checkSteps (b :: rest') = true := by
      simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.2
    have hi' : checkInduced (b :: rest') = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.2
    have hfar : checkFar a rest' = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.1.2
    rcases List.mem_cons.mp hx with hxa | hx'
    · subst hxa
      rcases List.mem_cons.mp hy with hyx | hy'
      · subst hyx; simp [hamming9] at hadj
      · rcases List.mem_cons.mp hy' with hyb | hy''
        · subst hyb
          simp [buildWalk]
        · exact absurd hadj (mem_checkFar hfar hy'').2
    · rcases List.mem_cons.mp hy with hya | hy'
      · subst hya
        rcases List.mem_cons.mp hx' with hxb | hx''
        · subst hxb
          simp [buildWalk]
        · have hsym : hamming9 y x = 1 := by
            rw [show hamming9 y x = hamming9 x y by simp only [hamming9, eq_comm]]
            exact hadj
          exact absurd hsym (mem_checkFar hfar hx'').2
      · simp only [buildWalk, SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj]
        exact Or.inr (ih hs' hi' hx' hy')

end SnakeDim9H1

theorem OMA.solution : OMA.R_SnakeInBox_snake_dim_nine_lower_bound_R1.H1 := by
  open SnakeInBox SimpleGraph SnakeDim9H1 in
  cases hsv : snakeVerts with
  | nil =>
    have := snake_len; rw [hsv] at this; simp at this
  | cons a rest =>
    have hs : checkSteps (a :: rest) = true := by rw [← hsv]; exact snake_steps
    have hi : checkInduced (a :: rest) = true := by rw [← hsv]; exact snake_induced
    have hb : checkBound (a :: rest) = true := by rw [← hsv]; exact snake_bound
    have hlen : rest.length = 190 := by
      have := snake_len; rw [hsv, List.length_cons] at this; omega
    let P := buildWalk a rest hs
    refine ⟨P.toSubgraph, ?_, toVert a, toVert (lastV a rest), P, ?_, rfl, ?_⟩
    · -- IsInduced
      intro u hu v hv hadj
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, buildWalk_support, List.mem_map] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact buildWalk_adj_of_mem_adj hs hi hx hy ((adj_toVert_iff x y).mp hadj)
    · -- IsPath
      rw [SimpleGraph.Walk.isPath_def, buildWalk_support]
      exact (nodup_of_checkInduced hi).map_on fun x hx y hy hxy =>
        toVert_inj (mem_checkBound hb hx) (mem_checkBound hb hy) hxy
    · -- length = 190
      rw [buildWalk_length, hlen]
