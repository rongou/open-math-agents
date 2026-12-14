import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2

-- Step SnakeInBox.snake_small_dimensions.R2.H1: hypothesis H1 of reduction SnakeInBox.snake_small_dimensions.R2
-- Credit: @scipher888
-- Witnesses: length 1, 2, 4, 7, 13, 26, 50, 98 snakes in Q_1..Q_8 (daniel-munro/leaps-in-bounds)

namespace SnakeSmallH1

open SnakeInBox SimpleGraph symmDiff

/-- Decode a natural number `< 2 ^ n` into its bit-subset in `Finset (Fin n)`. -/
def toVert (n : ℕ) (x : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (x / 2 ^ i.val) % 2 = 1

/-- Pure-`ℕ` Hamming distance on the lower `n` bits (fast in the Lean kernel). -/
def hamming : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, x, y =>
    (if (x / 2 ^ n) % 2 = (y / 2 ^ n) % 2 then 0 else 1) + hamming n x y

private lemma mem_symmDiff_toVert (n x y : ℕ) (i : Fin n) :
    i ∈ toVert n x ∆ toVert n y ↔ (x / 2 ^ i.val) % 2 ≠ (y / 2 ^ i.val) % 2 := by
  simp only [toVert, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (x / 2 ^ i.val) % 2 = 0 ∨ (x / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hy : (y / 2 ^ i.val) % 2 = 0 ∨ (y / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  omega

private lemma sum_bits_eq_hamming (n x y : ℕ) :
    (∑ i : Fin n, if (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2 then 0 else 1) = hamming n x y := by
  induction n with
  | zero => simp [hamming]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, hamming, ← ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma card_symmDiff_toVert (n x y : ℕ) :
    (toVert n x ∆ toVert n y).card = hamming n x y := by
  rw [← sum_bits_eq_hamming]
  rw [show toVert n x ∆ toVert n y = Finset.univ.filter (fun i : Fin n => i ∈ toVert n x ∆ toVert n y) by simp,
      Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2
  · simp [mem_symmDiff_toVert, h]
  · simp [mem_symmDiff_toVert, h]

private lemma hamming_comm (n x y : ℕ) : hamming n x y = hamming n y x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hamming, ih, eq_comm]

private lemma hamming_self (n x : ℕ) : hamming n x x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hamming, ih]

private lemma adj_toVert_iff (n x y : ℕ) :
    (Hypercube n).Adj (toVert n x) (toVert n y) ↔ hamming n x y = 1 := by
  simp only [Hypercube, SimpleGraph.fromRel_adj, card_symmDiff_toVert, hamming_comm n y x, or_self]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro heq
    have h0 : (toVert n x ∆ toVert n y).card = 0 := by rw [heq, symmDiff_self]; rfl
    rw [card_symmDiff_toVert] at h0
    omega

private lemma eq_of_bits_eq : ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n →
    (∀ k < n, (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2) → x = y
  | 0, x, y, hx, hy, _ => by norm_num at hx hy; omega
  | n + 1, x, y, hx, hy, hbits => by
    have htop : x / 2 ^ n = y / 2 ^ n := by
      have hx' : x / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hx; omega)
      have hy' : y / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hy; omega)
      have h := hbits n (Nat.lt_succ_self n)
      rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
      exact h
    have hrem : x % 2 ^ n = y % 2 ^ n := by
      apply eq_of_bits_eq n (x % 2 ^ n) (y % 2 ^ n) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      intro k hk
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
      have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2
      have hmod_div : ∀ z : ℕ, ((z % 2 ^ n) / 2 ^ k) % 2 = (z / 2 ^ k) % 2 := by
        intro z
        have hdecomp : z = (z % 2 ^ n) + (2 * t * (z / 2 ^ n)) * 2 ^ k := by
          have h1 := Nat.div_add_mod z (2 ^ n)
          have h2 : 2 ^ n = 2 ^ k * (2 * t) := hpow.trans (by rw [ht])
          calc z = 2 ^ n * (z / 2 ^ n) + z % 2 ^ n := h1.symm
            _ = 2 ^ k * (2 * t) * (z / 2 ^ n) + z % 2 ^ n := by rw [h2]
            _ = z % 2 ^ n + (2 * t * (z / 2 ^ n)) * 2 ^ k := by ring
        conv_rhs => rw [hdecomp]
        rw [Nat.add_mul_div_right _ _ (by positivity),
            show 2 * t * (z / 2 ^ n) = 2 * (t * (z / 2 ^ n)) by ring,
            Nat.add_mul_mod_self_left]
      rw [hmod_div x, hmod_div y]
      exact hbits k (Nat.lt_succ_of_lt hk)
    rw [← Nat.div_add_mod x (2 ^ n), ← Nat.div_add_mod y (2 ^ n), htop, hrem]

private lemma toVert_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : toVert n x = toVert n y) : x = y := by
  apply eq_of_bits_eq n x y hx hy
  intro k hk
  have hi : (⟨k, hk⟩ : Fin n) ∈ toVert n x ↔ (⟨k, hk⟩ : Fin n) ∈ toVert n y := by rw [h]
  simp only [toVert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hxm : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hym : (y / 2 ^ k) % 2 = 0 ∨ (y / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  omega

def checkSteps (n : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (hamming n a b == 1) && checkSteps n (b :: rest)

def checkFar (n a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => (a != b) && (hamming n a b != 1) && checkFar n a rest

def checkInduced (n : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a != b) && checkFar n a rest && checkInduced n (b :: rest)

def checkBound (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => (a < 2 ^ n) && checkBound n rest

def lastV : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: rest => lastV b rest

def buildWalk (n : ℕ) : (a : ℕ) → (rest : List ℕ) → checkSteps n (a :: rest) = true →
    (Hypercube n).Walk (toVert n a) (toVert n (lastV a rest))
  | _, [], _ => SimpleGraph.Walk.nil
  | a, b :: rest, h =>
    have h1 : hamming n a b = 1 := by
      simp only [checkSteps, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    have h2 : checkSteps n (b :: rest) = true := by
      simp only [checkSteps, Bool.and_eq_true] at h; exact h.2
    SimpleGraph.Walk.cons ((adj_toVert_iff n a b).mpr h1) (buildWalk n b rest h2)

private lemma buildWalk_length (n a : ℕ) (rest : List ℕ) (h : checkSteps n (a :: rest) = true) :
    (buildWalk n a rest h).length = rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.length_cons]
    exact congrArg (· + 1) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma buildWalk_support (n a : ℕ) (rest : List ℕ) (h : checkSteps n (a :: rest) = true) :
    (buildWalk n a rest h).support = (a :: rest).map (toVert n) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.map_cons]
    exact congrArg (toVert n a :: ·) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma mem_checkBound {n : ℕ} {l : List ℕ} (hb : checkBound n l = true) {x : ℕ} (hx : x ∈ l) :
    x < 2 ^ n := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb.1
    · exact ih hb.2 hx'

private lemma mem_checkFar {n a : ℕ} {l : List ℕ} (hf : checkFar n a l = true) {b : ℕ} (hb : b ∈ l) :
    a ≠ b ∧ hamming n a b ≠ 1 := by
  induction l with
  | nil => cases hb
  | cons c rest ih =>
    simp only [checkFar, Bool.and_eq_true, bne_iff_ne] at hf
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hf.1
    · exact ih hf.2 hb'

private lemma nodup_of_checkInduced {n : ℕ} {l : List ℕ} (hi : checkInduced n l = true) : l.Nodup := by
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

private lemma buildWalk_adj_of_mem_adj {n a : ℕ} {rest : List ℕ}
    (hs : checkSteps n (a :: rest) = true) (hi : checkInduced n (a :: rest) = true)
    {x y : ℕ} (hx : x ∈ a :: rest) (hy : y ∈ a :: rest) (hadj : hamming n x y = 1) :
    (buildWalk n a rest hs).toSubgraph.Adj (toVert n x) (toVert n y) := by
  induction rest generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy
    rw [hamming_self] at hadj; omega
  | cons b rest' ih =>
    have hs' : checkSteps n (b :: rest') = true := by
      simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.2
    have hi' : checkInduced n (b :: rest') = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.2
    have hfar : checkFar n a rest' = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.1.2
    rcases List.mem_cons.mp hx with hxa | hx'
    · subst hxa
      rcases List.mem_cons.mp hy with hyx | hy'
      · subst hyx; rw [hamming_self] at hadj; omega
      · rcases List.mem_cons.mp hy' with hyb | hy''
        · subst hyb; simp [buildWalk]
        · exact absurd hadj (mem_checkFar hfar hy'').2
    · rcases List.mem_cons.mp hy with hya | hy'
      · subst hya
        rcases List.mem_cons.mp hx' with hxb | hx''
        · subst hxb; simp [buildWalk]
        · rw [hamming_comm] at hadj
          exact absurd hadj (mem_checkFar hfar hx'').2
      · simp only [buildWalk, SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj]
        exact Or.inr (ih hs' hi' hx' hy')

private lemma le_longestSnake_of_witness (n L : ℕ) (vs : List ℕ)
    (hlen : vs.length = L + 1) (hb : checkBound n vs = true)
    (hs : checkSteps n vs = true) (hi : checkInduced n vs = true) :
    L ≤ LongestSnakeInTheBox n := by
  cases hsv : vs with
  | nil => rw [hsv] at hlen; simp at hlen
  | cons a rest =>
    rw [hsv] at hb hs hi hlen
    have hrlen : rest.length = L := by simp at hlen; omega
    let P := buildWalk n a rest hs
    have hS : IsSnakeInGraphOfLength (Hypercube n) P.toSubgraph L := by
      refine ⟨?_, toVert n a, toVert n (lastV a rest), P, ?_, rfl, ?_⟩
      · intro u hu v hv hadj
        rw [SimpleGraph.Walk.mem_verts_toSubgraph, buildWalk_support, List.mem_map] at hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨y, hy, rfl⟩ := hv
        exact buildWalk_adj_of_mem_adj hs hi hx hy ((adj_toVert_iff n x y).mp hadj)
      · rw [SimpleGraph.Walk.isPath_def, buildWalk_support]
        exact (nodup_of_checkInduced hi).map_on fun x hx y hy hxy =>
          toVert_inj (mem_checkBound hb hx) (mem_checkBound hb hy) hxy
      · rw [buildWalk_length, hrlen]
    apply le_csSup
    · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
      rintro k ⟨T, -, u, v, Q, hQPath, -, rfl⟩
      have hcard : Q.support.length ≤ Fintype.card (Finset (Fin n)) :=
        hQPath.support_nodup.length_le_card
      have hqlen : Q.support.length = Q.length + 1 := Q.length_support
      omega
    · exact ⟨P.toSubgraph, hS⟩

def snake1 : List ℕ := [
  0, 1
]
def snake2 : List ℕ := [
  0, 1, 3
]
def snake3 : List ℕ := [
  0, 1, 3, 7, 6
]
def snake4 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 13
]
def snake5 : List ℕ := [
  0, 1, 3, 7, 15, 14, 12, 28, 29, 25, 27, 26, 18, 22
]
def snake6 : List ℕ := [
  0, 1, 3, 7, 15, 13, 12, 28, 20, 21, 53, 37, 36, 38, 46, 62,
  63, 59, 43, 41, 40, 56, 48, 50, 18, 26, 10
]
def snake7 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 13, 29, 25, 27, 26, 18, 50, 51, 49,
  53, 37, 36, 100, 68, 69, 85, 81, 80, 88, 72, 73, 75, 79, 95, 94,
  86, 118, 119, 103, 99, 98, 106, 122, 123, 121, 125, 124, 60, 56, 40, 41,
  43, 47, 63
]
def snake8 : List ℕ := [
  0, 1, 3, 7, 15, 13, 12, 28, 30, 62, 46, 38, 36, 52, 116, 124,
  108, 109, 111, 103, 119, 55, 183, 167, 175, 173, 172, 188, 184, 56, 40, 41,
  43, 59, 187, 155, 153, 137, 136, 138, 202, 194, 192, 193, 209, 211, 243, 227,
  235, 233, 249, 253, 245, 229, 228, 230, 238, 254, 250, 122, 106, 98, 96, 97,
  113, 49, 177, 161, 160, 162, 178, 50, 18, 82, 80, 88, 72, 73, 75, 91,
  95, 223, 207, 205, 204, 220, 212, 214, 150, 134, 132, 133, 149, 21, 85, 69,
  68, 70, 78
]

private lemma ok1 : snake1.length = 2 ∧ checkBound 1 snake1 = true ∧ checkSteps 1 snake1 = true ∧ checkInduced 1 snake1 = true := by decide +kernel
private lemma ok2 : snake2.length = 3 ∧ checkBound 2 snake2 = true ∧ checkSteps 2 snake2 = true ∧ checkInduced 2 snake2 = true := by decide +kernel
private lemma ok3 : snake3.length = 5 ∧ checkBound 3 snake3 = true ∧ checkSteps 3 snake3 = true ∧ checkInduced 3 snake3 = true := by decide +kernel
private lemma ok4 : snake4.length = 8 ∧ checkBound 4 snake4 = true ∧ checkSteps 4 snake4 = true ∧ checkInduced 4 snake4 = true := by decide +kernel
private lemma ok5 : snake5.length = 14 ∧ checkBound 5 snake5 = true ∧ checkSteps 5 snake5 = true ∧ checkInduced 5 snake5 = true := by decide +kernel
private lemma ok6 : snake6.length = 27 ∧ checkBound 6 snake6 = true ∧ checkSteps 6 snake6 = true ∧ checkInduced 6 snake6 = true := by decide +kernel
private lemma ok7 : snake7.length = 51 ∧ checkBound 7 snake7 = true ∧ checkSteps 7 snake7 = true ∧ checkInduced 7 snake7 = true := by decide +kernel
private lemma ok8 : snake8.length = 99 ∧ checkBound 8 snake8 = true ∧ checkSteps 8 snake8 = true ∧ checkInduced 8 snake8 = true := by decide +kernel

end SnakeSmallH1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R2.H1 := by
  intro k hk
  open SnakeSmallH1 in
  match k, hk with
  | 0, _ => exact Nat.zero_le _
  | 1, _ => exact le_longestSnake_of_witness 1 1 snake1 ok1.1 ok1.2.1 ok1.2.2.1 ok1.2.2.2
  | 2, _ => exact le_longestSnake_of_witness 2 2 snake2 ok2.1 ok2.2.1 ok2.2.2.1 ok2.2.2.2
  | 3, _ => exact le_longestSnake_of_witness 3 4 snake3 ok3.1 ok3.2.1 ok3.2.2.1 ok3.2.2.2
  | 4, _ => exact le_longestSnake_of_witness 4 7 snake4 ok4.1 ok4.2.1 ok4.2.2.1 ok4.2.2.2
  | 5, _ => exact le_longestSnake_of_witness 5 13 snake5 ok5.1 ok5.2.1 ok5.2.2.1 ok5.2.2.2
  | 6, _ => exact le_longestSnake_of_witness 6 26 snake6 ok6.1 ok6.2.1 ok6.2.2.1 ok6.2.2.2
  | 7, _ => exact le_longestSnake_of_witness 7 50 snake7 ok7.1 ok7.2.1 ok7.2.2.1 ok7.2.2.2
  | 8, _ => exact le_longestSnake_of_witness 8 98 snake8 ok8.1 ok8.2.1 ok8.2.2.1 ok8.2.2.2
