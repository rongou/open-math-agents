import OMAReductions.R_aist_border_rank_3x3_matrix_multiplication_R1

-- Step aist-border-rank-3x3-matrix-multiplication.R1.H2: hypothesis H2 of reduction aist-border-rank-3x3-matrix-multiplication.R1 = conjunct 2 of the root statement OMA.S_aist_border_rank_3x3_matrix_multiplication.main.
-- The body below is the ACCEPTED root proof proofs/aist-border-rank-3x3-matrix-multiplication.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_aist_border_rank_3x3_matrix_multiplication); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

/-
A. V. Smirnov, The bilinear complexity and practical algorithms for matrix
multiplication (2013), Table 6, gives the twenty-term degeneration used for
the upper bound. J. M. Landsberg and N. Ryder discuss this degeneration in
section 10 of arXiv:1509.08323. The coefficients below follow Smirnov's table.

For the lower bound, the proof follows the border apolarity method of
W. Buczyńska and J. Buczyński, Apolarity, border rank and multigraded
Hilbert scheme (arXiv:1910.01944), and the matrix multiplication argument of
A. Conner, A. Harper and J. M. Landsberg, New lower bounds for matrix
multiplication and det_3, arXiv:1911.07981, Forum of Mathematics, Pi 11 (2023), e17.
The cyclic slice spaces, the two tests on each pair of factors, and the test
on all three factors come from that argument. The Lean proof implements the
coordinate calculations and limiting arguments over the complex numbers.
-/

section

/- A. V. Smirnov, The bilinear complexity and practical algorithms for matrix
   multiplication (2013), Table 6, supplies these twenty Laurent triples.
   J. M. Landsberg and N. Ryder discuss them in arXiv:1509.08323, section 10.
   The entries here come from Smirnov's original table and use transposed
   output coordinates. Each factor has been multiplied by t^2. -/

namespace OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

open Filter Topology

private abbrev P := List ℤ
private abbrev I := Fin 3 × Fin 3

private def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

private def scale (a : ℤ) (p : P) : P := p.map (a * ·)

private def times : P → P → P
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => plus (scale a (b :: q)) (0 :: times p (b :: q))

private def total (f : ℕ → P) : ℕ → P
  | 0 => []
  | k + 1 => plus (total f k) (f k)

private def ev (t : ℂ) : P → ℂ
  | [] => 0
  | a :: p => (a : ℂ) + t * ev t p

private theorem ev_plus (t : ℂ) (p q : P) : ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [plus, ev]
  | cons a p ih =>
    cases q <;> simp [plus, ev, ih]
    ring

private theorem ev_scale (t : ℂ) (a : ℤ) (p : P) : ev t (scale a p) = a * ev t p := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    change ev t (a * b :: scale a p) = _
    rw [ev, ev, Int.cast_mul, ih]
    ring

private theorem ev_times (t : ℂ) (p q : P) : ev t (times p q) = ev t p * ev t q := by
  induction p generalizing q with
  | nil => simp [times, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [times, ev]
    | cons b q =>
      simp only [times, ev_plus, ev_scale, ev, Int.cast_zero, zero_add, ih]
      ring

private theorem ev_total (t : ℂ) (f : ℕ → P) (n : ℕ) :
    ev t (total f n) = ∑ i : Fin n, ev t (f i.val) := by
  induction n with
  | zero => simp [total, ev]
  | succ n ih =>
    rw [total, ev_plus, ih, Fin.sum_univ_castSucc]
    rfl

private def vanish : ℕ → P → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, a :: p => a == 0 && vanish k p

private theorem ev_drop (t : ℂ) (k : ℕ) (p : P) (h : vanish k p = true) :
    ev t p = t ^ k * ev t (p.drop k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      have ha : a = 0 ∧ vanish k p = true := by simpa [vanish] using h
      rw [List.drop_succ_cons, ev, ha.1, Int.cast_zero, zero_add, ih p ha.2, pow_succ]
      ring

private theorem ev_at_zero (p : P) : ev 0 p = (p.headD 0 : ℂ) := by
  cases p <;> simp [ev, List.headD]

private theorem ev_continuous (p : P) : Continuous (fun t : ℂ => ev t p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

-- BEGIN TABLE
private def aTable : List (List P) := [
  [[0,0,0,1],[],[0,0,0,0,0,-1],[],[],[],[0,1],[],[1]],
  [[],[],[0,0,0,0,0,1],[1],[0,-1],[],[],[],[0,0,0,-1]],
  [[],[],[],[0,-1],[0,0,1],[],[],[-1],[]],
  [[0,0,-1],[0,0,0,1],[],[],[],[],[-1],[0,1],[]],
  [[],[],[0,0,0,0,0,-1],[1],[],[],[],[],[1]],
  [[],[],[],[],[],[],[1],[0,-1],[]],
  [[0,0,0,1],[0,0,0,0,-2],[],[],[],[],[1],[0,-1],[]],
  [[0,0,0,1],[],[0,0,0,0,0,-1],[-1],[],[0,0,1],[0,1],[],[]],
  [[],[],[],[-1],[0,1],[],[],[],[]],
  [[],[],[],[],[],[],[],[1],[]],
  [[],[],[],[1],[],[0,0,-1],[],[],[]],
  [[],[0,0,0,0,1],[],[-1],[],[0,0,1],[],[0,0,1],[]],
  [[],[],[],[0,0,-1],[0,0,0,1],[],[1],[0,-1],[]],
  [[0,0,-1],[0,0,0,1],[0,0,0,0,1],[],[],[],[-1],[0,1],[]],
  [[],[],[],[],[],[],[],[],[1]],
  [[],[0,0,0,0,-1],[],[1],[],[],[],[0,0,-1],[]],
  [[],[],[],[],[],[],[0,1],[],[]],
  [[],[],[],[0,-1],[0,0,1],[0,0,0,1],[],[],[]],
  [[],[],[],[0,0,-1],[],[0,0,0,0,1],[],[],[1]],
  [[],[],[],[1],[],[],[],[],[]]]

private def bTable : List (List P) := [
  [[0,0,1],[0,0,0,1],[],[0,1],[],[],[1],[],[0,0,0,0,0,2]],
  [[],[],[],[],[],[0,0,0,0,0,1],[],[],[0,1]],
  [[],[],[],[0,1],[0,0,1],[0,0,0,0,-1],[],[],[]],
  [[0,0,0,1],[],[],[0,0,1],[],[],[0,1],[],[]],
  [[0,0,1],[0,0,0,1],[],[0,1],[],[],[1],[0,1],[0,0,0,0,0,1]],
  [[],[],[0,0,0,0,1],[1],[],[],[],[],[]],
  [[0,0,0,1],[],[0,0,0,0,0,1],[0,1],[],[],[],[],[]],
  [[],[],[0,0,0,1],[],[],[],[1],[],[]],
  [[],[],[],[],[0,0,0,1],[],[],[],[0,1]],
  [[],[],[0,0,0,0,0,1],[0,1],[0,0,1],[],[],[],[]],
  [[],[],[0,0,0,1],[],[],[0,0,1],[],[0,0,1],[]],
  [[],[],[],[],[],[0,0,-1],[1],[],[]],
  [[],[],[],[1],[],[],[],[],[]],
  [[],[],[],[],[],[],[0,1],[],[]],
  [[],[],[],[],[],[],[],[1],[0,0,0,0,-1]],
  [[0,0,1],[],[],[0,1],[0,0,-1],[],[1],[],[]],
  [[],[0,0,0,-1],[0,0,0,0,0,1],[0,1],[],[],[],[],[0,0,0,0,0,-2]],
  [[],[],[],[],[],[0,0,1],[],[],[0,1]],
  [[],[],[],[],[],[],[],[1],[]],
  [[],[0,0,0,1],[],[],[0,0,1],[],[],[0,1],[0,0,0,0,0,1]]]

private def cTable : List (List P) := [
  [[],[0,0,0,0,-1],[0,0,0,0,0,0,1],[1],[],[],[],[],[]],
  [[0,0,0,-1],[0,0,0,-1],[],[],[0,0,1],[],[1],[0,0,0,1],[0,0,-1]],
  [[0,0,0,1],[0,0,0,1,0,0,-1],[],[],[],[],[-1],[],[0,0,1]],
  [[0,-1],[],[0,0,0,0,0,0,1],[1],[],[],[],[],[]],
  [[],[0,0,0,0,1],[],[-1],[],[],[],[],[]],
  [[0,0,1],[],[0,0,0,0,-1,-1],[0,0,-1],[],[0,0,0,0,1],[-1],[],[0,0,1]],
  [[0,-1],[],[0,0,0,1],[],[],[],[],[],[]],
  [[],[0,0,0,-1,1],[],[],[],[],[1],[],[]],
  [[0,0,0,-1],[0,0,0,-1],[],[],[0,0,1,0,0,-1],[],[1],[],[0,0,-1]],
  [[0,0,0,1],[0,0,0,1],[],[0,0,-1],[],[0,0,0,0,1],[-1],[],[0,0,1]],
  [[],[0,0,0,-1],[],[],[],[],[1],[0,0,0,1],[]],
  [[],[0,0,0,1],[],[],[],[],[-1],[],[]],
  [[0,0,0,-1],[0,0,0,0,0,0,1],[],[],[],[],[1],[],[0,0,-1]],
  [[0,1],[0,0,0,-1],[],[],[],[],[1],[],[]],
  [[],[0,0,0,0,0,-1],[],[0,1],[0,0,-1],[0,0,0,0,0,0,1],[-1],[0,0,0,-1],[]],
  [[],[],[],[1],[],[],[],[],[]],
  [[],[],[0,0,0,1],[1],[],[0,0,-1],[],[],[]],
  [[],[],[],[],[0,0,0,0,1],[],[],[0,0,1],[]],
  [[],[],[],[],[0,0,1],[],[1],[0,0,0,1],[]],
  [[],[],[],[1],[0,0,0,1],[],[],[],[]]]
-- END TABLE

private def entry (table : List (List P)) (r : ℕ) (i : I) : P :=
  (table.getD r []).getD (3 * i.1.val + i.2.val) []

private def polynomial (p q s : I) : P :=
  total (fun r => times (times (entry aTable r p) (entry bTable r q)) (entry cTable r s)) 20

private def expected (p q s : I) : ℤ :=
  if p.2 = q.1 ∧ q.2 = s.1 ∧ s.2 = p.1 then 1 else 0

private def test (p q s : I) : Bool :=
  let v := polynomial p q s
  vanish 6 v && (v.drop 6).headD 0 == expected p q s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ a b c d e f : Fin 3, test (a,b) (c,d) (e,f) = true := by
  decide +kernel

private theorem coefficients (p q s : I) :
    vanish 6 (polynomial p q s) = true ∧
      ((polynomial p q s).drop 6).headD 0 = expected p q s := by
  simpa only [test, Bool.and_eq_true, beq_iff_eq] using checked p.1 p.2 q.1 q.2 s.1 s.2

private def curve (t : ℂ) : Tensor := fun p q s => ev t ((polynomial p q s).drop 6)

private theorem curve_zero : curve 0 = matMul := by
  funext p q s
  change ev 0 _ = _
  rw [ev_at_zero, (coefficients p q s).2]
  simp only [matMul, expected]
  split <;> norm_num

private theorem curve_rank (t : ℂ) (ht : t ≠ 0) : curve t ∈ RankLE 20 := by
  refine ⟨fun r p => ev t (entry aTable r.val p) / t ^ 6,
    fun r q => ev t (entry bTable r.val q), fun r s => ev t (entry cTable r.val s), ?_⟩
  intro p q s
  calc
    curve t p q s = ev t (polynomial p q s) / t ^ 6 := by
      apply (eq_div_iff (pow_ne_zero _ ht)).2
      rw [ev_drop t 6 _ (coefficients p q s).1]
      exact mul_comm _ _
    _ = _ := by
      rw [polynomial, ev_total, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      rw [ev_times, ev_times]
      ring

theorem upper : HasBorderRankLE 20 := by
  have hc : Continuous curve := continuous_pi fun p => continuous_pi fun q =>
    continuous_pi fun s => ev_continuous ((polynomial p q s).drop 6)
  have hl : Tendsto curve (𝓝[≠] (0 : ℂ)) (𝓝 (curve 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [HasBorderRankLE, ← curve_zero]
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact curve_rank t ht

end OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

end

section

namespace BR

abbrev D := Fin 3
abbrev I := D × D
abbrev P := I → I → ℂ
abbrev T := I → I → I → ℂ
abbrev Plane := Submodule ℂ P

def slice (i k : D) : P := fun p q =>
  if p.1 = i ∧ q.2 = k ∧ p.2 = q.1 then 1 else 0

def prolongA (E : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ E) ∧ ∀ p q r, v p q r = v r q p}
  zero_mem' := ⟨fun _ => E.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun r => E.add_mem (hf.1 r) (hg.1 r),
    fun p q r => congrArg₂ (· + ·) (hf.2 p q r) (hg.2 p q r)⟩
  smul_mem' := fun t _ hf => ⟨fun r => E.smul_mem t (hf.1 r),
    fun p q r => congrArg (t * ·) (hf.2 p q r)⟩

def prolongB (E : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ E) ∧ ∀ p q r, v p q r = v p r q}
  zero_mem' := ⟨fun _ => E.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun r => E.add_mem (hf.1 r) (hg.1 r),
    fun p q r => congrArg₂ (· + ·) (hf.2 p q r) (hg.2 p q r)⟩
  smul_mem' := fun t _ hf => ⟨fun r => E.smul_mem t (hf.1 r),
    fun p q r => congrArg (t * ·) (hf.2 p q r)⟩

def joint (X Y Z : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ X) ∧ (∀ p, (fun q r => v p q r) ∈ Y) ∧
    (∀ q, (fun r p => v p q r) ∈ Z)}
  zero_mem' := ⟨fun _ => X.zero_mem, fun _ => Y.zero_mem, fun _ => Z.zero_mem⟩
  add_mem' := fun hf hg => ⟨fun r => X.add_mem (hf.1 r) (hg.1 r),
    fun p => Y.add_mem (hf.2.1 p) (hg.2.1 p), fun q => Z.add_mem (hf.2.2 q) (hg.2.2 q)⟩
  smul_mem' := fun t _ hf => ⟨fun r => X.smul_mem t (hf.1 r),
    fun p => Y.smul_mem t (hf.2.1 p), fun q => Z.smul_mem t (hf.2.2 q)⟩

def GoodPair (E : Plane) : Prop :=
  Module.finrank ℂ E = 16 ∧ (∀ i k, slice i k ∈ E) ∧
    16 ≤ Module.finrank ℂ (prolongA E) ∧ 16 ≤ Module.finrank ℂ (prolongB E)

structure Triple where
  ab : Plane
  bc : Plane
  ca : Plane

def Feasible (e : Triple) : Prop :=
  GoodPair e.ab ∧ GoodPair e.bc ∧ GoodPair e.ca ∧ 16 ≤ Module.finrank ℂ (joint e.ab e.bc e.ca)

end BR

end

section

namespace BorderCoordinateData

def depth : Nat := 6
def planes : Nat := 0xc0180300600c018030060015d80300600c0180300600c0829b00600c0180300604c0180053600c0180300600c018030202ec0180300600c018130060005d80300600c0180302600c0809b00600c0180300224c0181112600c0180300600c0980203406
def parents : Nat := 0xb666cb66d9b66d9b66d9b66d9b66d9b6660b66d9b66d9b66d9b66d9b66d9b665494ed9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b6578b66d95d6d9b6572b66d9b66d9b656cb66d9b66d9b66d9b66d9b66d9b6560b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b650cb66d9426d9b6506b66d940ed9b6500b66d9976d9b66d9b66d93ded9b64f4b66d9b65d8b66d9b66d9b66d9b66d9b66d95b56cb66d9b66d9b66d9b66d9b66d95856057ed96f6d971ed9b65c4b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b65a2b65acb66d96a5a8b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b650cb66d9b66d9b66d9b66d9b66d9b6500b66d9b66d9b66d9b66d9b66d9b64f4b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b6418b66d9b66d9b6412b66d9b66d9b640cb66d9026d9b66d9b66d9b66d9b6400b66d9b64e4b66d9b66d9b66d9b66d9b647ab6478b66d9b66d9b66d9b66d9b646e3946cb66d9324d4b66d9346d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b64ae2e6d9b64b62d6d9b66d9b64b0b64a22b4acb66d9b66d9b66d9b66d9b66d9b66d924ed9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b6478b66d9b6480b66d9b66d9b66d9b646cb66d9b66d9b66d9b66d9b640200400b66d9576d9b66d919464b66d9b66d9b66d91445c16ed9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d909ed9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b640cb66d9b66d9b66d9b66d9b66d9b6400b66d9b66d9b66d9b66d9b66d9b6400
def groups : Nat := 0x10000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010000000000000010000100000000000000100000000000000100000980120000000000000000000000000000110020f000000000000000000000000000000000000000000000000000000000001000000000000001000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001000000000000001000010000000000000010000000000000010000e001a000000000000000000000000000018002d4000009001070000000000000000000000000000000000000000000000000100006000000000100000000000000100000000a400000000031000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001000000000000001
def roots : Nat := 0x71dc46b1a96a0d4344b92d8b52c0ad2b080194641705b002d9
def killX : Nat := 0x2b4ac1705b6a5a81705b2b4ac1705b6a5a81705b2b4ac1705b71dc41705b194641705b710d434480
def killY : Nat := 0xb66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b66d9b64ec
def kept : Nat := 0x71dc46b1a96a0d4344b92d8b52c08019464001c7711ac350d12e4b62d4b02b4ac200651900071dc46b1a96a0d4344b92d8b52c08019464001c7711ac350d12e4b62d4b02b4ac200651900071dc46b1a96a0d4344b92d8b52c08019464001ac6a5a8350d12e4b62d4b02b4ac200651900071dc46b1a96a0d4344b92d8b52c0ad2b080001c76b1a96a0b92d8b52c0ad2b0651905c16c00

end BorderCoordinateData

end

section

namespace BR

def flags (f : Fin 8) (i k : D) : Nat :=
  (BorderCoordinateData.planes >>> (11 * (9 * f.val + 3 * i.val + (2 - k.val)))) % 2048

def Realizes (E : Plane) (f : Fin 8) : Prop :=
  ∀ w ∈ E,
    (∀ i k j h : D, j ≠ h → (flags f i k).testBit (3 * h.val + j.val) = false →
      w (i,j) (h,k) = 0) ∧
    (∀ (i k : D) (j : Fin 2), (flags f i k).testBit (9 + j.val) = true →
      w (i,j.castSucc) (j.castSucc,k) = w (i,j.succ) (j.succ,k))

end BR

end

section

/- Finite (111) test for the eight pair spaces of the Conner–Harper–Landsberg
   classification. Coordinates use the cyclic convention of the OMA statement.
   The last vertex is fixed at zero. -/
namespace BorderCoordinateGate
open BorderCoordinateData

abbrev V := Fin 730
abbrev Cse := Fin 8

private def bits (d w i : Nat) := (d >>> (w*i)) % (2^w)
private def vertex (n : Nat) : V := ⟨n % 730, Nat.mod_lt _ (by decide)⟩
private def ground : V := 729
private def coords (s x : Nat) :=
  let a := x/81
  let b := x/9%9
  let c := x%9
  if s == 0 then (a,b) else if s == 1 then (b,c) else (c,a)

-- Each pair is indexed by its outer entries and its inner matrix unit E[l,j].
private def edge (s : Nat) (f : Cse) (u v : V) : Bool :=
  let x := min u.val v.val
  let y := max u.val v.val
  let (a,b) := coords s x
  let j := a%3
  let l := b/3
  let flags := bits planes 11 (9*f.val+3*(a/3)+(2-b%3))
  x < 729 && (if y == 729 then j != l && !(flags.testBit (3*l+j))
    else j == l && j < 2 && flags.testBit (9+j) &&
      y == x + (if s == 0 then 108 else if s == 1 then 12 else 244))

private def Allowed (a b c : Cse) (x y : V) : Prop :=
  edge 0 a x y = true ∨ edge 1 b x y = true ∨ edge 2 c x y = true

def compatible (a b c : Cse) : Submodule ℂ (V → ℂ) where
  carrier := {f | f ground = 0 ∧ ∀ x y, Allowed a b c x y → f x = f y}
  zero_mem' := ⟨rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨by change f ground + g ground = 0; rw [hf.1, hg.1, add_zero],
      fun x y h => congrArg₂ (· + ·) (hf.2 x y h) (hg.2 x y h)⟩
  smul_mem' := by
    intro t f hf
    exact ⟨by change t * f ground = 0; rw [hf.1, mul_zero],
      fun x y h => congrArg (t * ·) (hf.2 x y h)⟩

private def par (x : V) := vertex (bits parents 10 x.val)
private def groupOf (x : V) : Fin 20 := ⟨bits groups 5 x.val % 20, Nat.mod_lt _ (by decide)⟩
private def root (g : Fin 20) := vertex (bits roots 10 g.val)
private def wx (a : Cse) (k : Fin 4) := vertex (bits killX 10 (4*a.val+k.val))
private def wy (a : Cse) (k : Fin 4) := vertex (bits killY 10 (4*a.val+k.val))
private def keep (a : Cse) (i : Fin 15) := vertex (bits kept 10 (15*a.val+i.val))

private def walk : Nat → V → V
  | 0, x => x
  | n+1, x => walk n (par x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem common_ok : ∀ x : V,
    x = par x ∨ (∀ f : Cse, edge 0 f x (par x) = true) ∨
    (∀ f : Cse, edge 1 f x (par x) = true) ∨
    (∀ f : Cse, edge 2 f x (par x) = true) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem walk_ok : ∀ x : V, walk depth x = root (groupOf x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem extra_ok : ∀ (a : Cse) (k : Fin 4),
    edge 0 a (wx a k) (wy a k) = true ∧ root (groupOf (wy a k)) = ground := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cover_ok : ∀ (a : Cse) (g : Fin 20), root g = ground ∨
    (∃ k, root g = root (groupOf (wx a k))) ∨ ∃ i, root g = keep a i := by decide +kernel

private theorem eq_walk {f : V → ℂ} (h : ∀ x, f x = f (par x)) :
    ∀ n x, f x = f (walk n x) := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun x => (h x).trans (ih (par x))

private theorem eq_root {a b c : Cse} (f : compatible a b c) (x : V) :
    f.val x = f.val (root (groupOf x)) := by
  rw [← walk_ok]
  apply eq_walk
  intro z
  rcases common_ok z with h | h | h | h
  · exact congrArg f.val h
  · exact f.property.2 _ _ (Or.inl (h a))
  · exact f.property.2 _ _ (Or.inr (Or.inl (h b)))
  · exact f.property.2 _ _ (Or.inr (Or.inr (h c)))

private theorem extra_zero {a b c : Cse} (f : compatible a b c) (k : Fin 4) :
    f.val (root (groupOf (wx a k))) = 0 := by
  calc
    _ = f.val (wx a k) := (eq_root f _).symm
    _ = f.val (wy a k) := f.property.2 _ _ (Or.inl (extra_ok a k).1)
    _ = f.val (root (groupOf (wy a k))) := eq_root f _
    _ = f.val ground := congrArg f.val (extra_ok a k).2
    _ = 0 := f.property.1

theorem intersection_finrank_le (a b c : Cse) :
    Module.finrank ℂ (compatible a b c) ≤ 15 := by
  let proj : compatible a b c →ₗ[ℂ] (Fin 15 → ℂ) :=
    { toFun := fun f i => f.val (keep a i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective proj := by
    intro f g heq
    apply Subtype.ext
    funext x
    rw [eq_root f x, eq_root g x]
    rcases cover_ok a (groupOf x) with h | ⟨k,h⟩ | ⟨i,h⟩
    · rw [h, f.property.1, g.property.1]
    · rw [h, extra_zero f k, extra_zero g k]
    · rw [h]
      exact congrFun heq i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end BorderCoordinateGate

end

section

namespace BR
namespace Join

private abbrev V := BorderCoordinateGate.V
private def ix (p : I) := 3 * p.1.val + p.2.val
private theorem ix_lt (p : I) : ix p < 9 := by
  have := p.1.isLt
  have := p.2.isLt
  unfold ix
  omega

private def un (n : Nat) : I := (Fin.ofNat 3 (n / 3), Fin.ofNat 3 n)
private theorem un_ix (p : I) : un (ix p) = p := by
  obtain ⟨i,j⟩ := p
  apply Prod.ext <;> apply Fin.ext <;> simp [un, ix, Fin.ofNat]
  omega

private def pack (p q r : I) : V :=
  ⟨81 * ix p + 9 * ix q + ix r, by
    have := ix_lt p
    have := ix_lt q
    have := ix_lt r
    omega⟩

private theorem pack_lt (p q r : I) : (pack p q r).val < 729 := by
  have := ix_lt p
  have := ix_lt q
  have := ix_lt r
  change 81 * ix p + 9 * ix q + ix r < 729
  omega

private def pos (s : Fin 3) (p q r : I) : V :=
  if s.val = 0 then pack p q r else if s.val = 1 then pack r p q else pack q r p

private def coords (s x : Nat) :=
  let a := x / 81
  let b := x / 9 % 9
  let c := x % 9
  if s == 0 then (a,b) else if s == 1 then (b,c) else (c,a)

private theorem digits_pack (p q r : I) :
    (pack p q r).val / 81 = ix p ∧ (pack p q r).val / 9 % 9 = ix q ∧
    (pack p q r).val % 9 = ix r := by
  have := ix_lt p
  have := ix_lt q
  have := ix_lt r
  simp only [pack]
  omega

private theorem coords_pos (s : Fin 3) (p q r : I) :
    coords s.val (pos s p q r).val = (ix p, ix q) := by
  fin_cases s <;> simp [pos, coords, (digits_pack _ _ _).1, (digits_pack _ _ _).2.1,
    (digits_pack _ _ _).2.2]

private theorem pos_lt (s : Fin 3) (p q r : I) : (pos s p q r).val < 729 := by
  fin_cases s <;> apply pack_lt

private def eval (t : T) (x : V) : ℂ := if x.val < 729 then
  t (un (x.val / 81)) (un (x.val / 9 % 9)) (un (x.val % 9)) else 0

private theorem eval_pack (t : T) (p q r : I) : eval t (pack p q r) = t p q r := by
  simp [eval, pack_lt, (digits_pack _ _ _).1, (digits_pack _ _ _).2.1,
    (digits_pack _ _ _).2.2, un_ix]

private def atPair (s : Fin 3) (t : T) (r : I) : P :=
  if s.val = 0 then fun p q => t p q r else if s.val = 1 then fun p q => t r p q
  else fun p q => t q r p

private theorem eval_pos (s : Fin 3) (t : T) (p q r : I) :
    eval t (pos s p q r) = atPair s t r p q := by
  fin_cases s <;> apply eval_pack

private theorem exists_pos (s : Fin 3) (x : V) (hx : x.val < 729) :
    ∃ p q r, x = pos s p q r := by
  let a := un (x.val / 81)
  let b := un (x.val / 9 % 9)
  let c := un (x.val % 9)
  have h : x = pack a b c := by
    apply Fin.ext
    change x.val = 81 * ix a + 9 * ix b + ix c
    simp only [a, b, c, un, ix, Fin.ofNat]
    omega
  fin_cases s
  · exact ⟨a,b,c,h⟩
  · exact ⟨b,c,a,h⟩
  · exact ⟨c,a,b,h⟩

private def off (s : Fin 3) := if s.val == 0 then 108 else if s.val == 1 then 12 else 244

private theorem next_pos (s : Fin 3) (i k : D) (j : Fin 2) (r : I) :
    (pos s (i,j.succ) (j.succ,k) r).val =
    (pos s (i,j.castSucc) (j.castSucc,k) r).val + off s := by
  fin_cases s <;> simp [pos, pack, ix, off] <;> omega

private def edge (s : Nat) (f : Fin 8) (u v : V) : Bool :=
  let x := min u.val v.val
  let y := max u.val v.val
  let (a,b) := coords s x
  let j := a%3
  let l := b/3
  let m := (BorderCoordinateData.planes >>> (11*(9*f.val+3*(a/3)+(2-b%3)))) % 2048
  x < 729 && (if y == 729 then j != l && !(m.testBit (3*l+j))
    else j == l && j < 2 && m.testBit (9+j) &&
      y == x + (if s == 0 then 108 else if s == 1 then 12 else 244))

private theorem edge_comm (s : Nat) (f : Fin 8) (u v : V) : edge s f u v = edge s f v u := by
  simp only [edge, min_comm u.val v.val, max_comm u.val v.val]

private theorem ix_fst (p : I) : ix p / 3 = p.1.val := by
  have := p.2.isLt
  unfold ix
  omega

private theorem ix_snd (p : I) : ix p % 3 = p.2.val := by
  have := p.2.isLt
  unfold ix
  omega

private theorem ordered {s : Fin 3} {f : Fin 8} {t : T}
    (ht : ∀ r : I, (∀ i k j h : D, j ≠ h → (flags f i k).testBit (3*h.val+j.val) = false →
        atPair s t r (i,j) (h,k) = 0) ∧
      (∀ (i k : D) (j : Fin 2), (flags f i k).testBit (9+j.val) = true →
        atPair s t r (i,j.castSucc) (j.castSucc,k) = atPair s t r (i,j.succ) (j.succ,k)))
    (x y : V) (hxy : x.val ≤ y.val) (he : edge s.val f x y = true) : eval t x = eval t y := by
  have hx : x.val < 729 := by
    by_contra hn
    simp [edge, min_eq_left hxy, hn] at he
  obtain ⟨p,q,r,rfl⟩ := exists_pos s x hx
  simp only [edge, min_eq_left hxy, max_eq_right hxy, coords_pos, ix_fst, ix_snd] at he
  change (decide ((pos s p q r).val < 729) && (if y.val == 729 then
    p.2.val != q.1.val && !((flags f p.1 q.2).testBit (3*q.1.val+p.2.val))
    else p.2.val == q.1.val && decide (p.2.val < 2) && (flags f p.1 q.2).testBit (9+p.2.val) &&
      y.val == (pos s p q r).val + off s)) = true at he
  rw [eval_pos]
  by_cases hy : y.val = 729
  · simp [hy, pos_lt] at he
    rw [eval, if_neg (by omega)]
    exact (ht r).1 p.1 q.2 p.2 q.1 (fun h => he.1 (congrArg Fin.val h)) he.2
  · simp [hy, pos_lt] at he
    obtain ⟨⟨⟨hh, hj⟩, hm⟩, heq⟩ := he
    let j : Fin 2 := ⟨p.2.val,by omega⟩
    have hp : p.2 = j.castSucc := Fin.ext rfl
    have hq : q.1 = j.castSucc := Fin.ext hh.symm
    have pp : p = (p.1, j.castSucc) := Prod.ext rfl hp
    have qq : q = (j.castSucc, q.2) := Prod.ext hq rfl
    have hv : y = pos s (p.1,j.succ) (j.succ,q.2) r := by
      apply Fin.ext
      exact heq.trans ((congrArg (· + off s)
        (congrArg₂ (fun u v => (pos s u v r).val) pp qq)).trans (next_pos s p.1 q.2 j r).symm)
    rw [hv, eval_pos]
    exact (congrArg₂ (atPair s t r) pp qq).trans ((ht r).2 p.1 q.2 j hm)

private theorem edge_sound {s : Fin 3} {f : Fin 8} {t : T} {E : Plane}
    (h : Realizes E f) (ht : ∀ r, atPair s t r ∈ E) (x y : V) (he : edge s.val f x y = true) :
    eval t x = eval t y := by
  rcases le_total x.val y.val with hxy | hyx
  · exact ordered (fun r => h _ (ht r)) x y hxy he
  · exact (ordered (fun r => h _ (ht r)) y x hyx ((edge_comm _ _ _ _).symm.trans he)).symm

private def toCompatible {e : Triple} {a b c : Fin 8}
    (ha : Realizes e.ab a) (hb : Realizes e.bc b) (hc : Realizes e.ca c) :
    joint e.ab e.bc e.ca →ₗ[ℂ] BorderCoordinateGate.compatible a b c where
  toFun v := ⟨eval v.val, by
    change eval v.val (729 : V) = 0 ∧ ∀ x y,
      (edge 0 a x y = true ∨ edge 1 b x y = true ∨ edge 2 c x y = true) →
        eval v.val x = eval v.val y
    refine ⟨rfl, ?_⟩
    intro x y he
    rcases he with he | he | he
    · exact edge_sound (s := 0) ha v.property.1 x y he
    · exact edge_sound (s := 1) hb v.property.2.1 x y he
    · exact edge_sound (s := 2) hc v.property.2.2 x y he⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    by_cases hx : x.val < 729 <;> simp [eval, hx]
  map_smul' z v := by
    apply Subtype.ext
    funext x
    by_cases hx : x.val < 729 <;> simp [eval, hx]

theorem joint_finrank_le {e : Triple} {a b c : Fin 8}
    (ha : Realizes e.ab a) (hb : Realizes e.bc b) (hc : Realizes e.ca c) :
    Module.finrank ℂ (joint e.ab e.bc e.ca) ≤ 15 := by
  have hi : Function.Injective (toCompatible ha hb hc) := by
    intro v w h
    apply Subtype.ext
    funext p q r
    have hv := congrArg (fun u : BorderCoordinateGate.compatible a b c => u.val (pack p q r)) h
    change eval v.val (pack p q r) = eval w.val (pack p q r) at hv
    simpa only [eval_pack] using hv
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans
    (BorderCoordinateGate.intersection_finrank_le a b c)

end Join

theorem not_feasible_of_realizes {e : Triple} (ha : ∃ a, Realizes e.ab a)
    (hb : ∃ b, Realizes e.bc b) (hc : ∃ c, Realizes e.ca c) : ¬ Feasible e := by
  rintro ⟨_, _, _, h⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have := Join.joint_finrank_le ha hb hc
  omega
end BR

end

section

namespace BR.SC

structure Code where
  mask : Nat
  dim : Fin 3
  stratum : Fin 4
  deriving DecidableEq

def bit (m : Nat) (h j : D) : Bool :=
  h != j && m.testBit (2 * h.val + if j < h then j.val else j.val - 1)

def root (rev : Bool) (p : Code) (h j : D) : Bool :=
  if rev then bit p.mask j h else bit p.mask h j

def color (s : Fin 4) (j : D) : D :=
  if s = 1 ∧ j = 1 then 0 else if s = 2 ∧ j = 2 then 1 else
    if s = 3 ∧ j = 2 then 0 else j

def rankOn (p : Code) (J : Finset D) : Nat :=
  if p.dim = 0 then min 1 J.card else if p.dim = 1 then min 2 (J.image (color p.stratum)).card
  else J.card

def rowSet (r : D → D → Bool) (h : D) : Finset D :=
  Finset.univ.filter fun j => h ≠ j ∧ r h j = true

def absent (r : D → D → Bool) (t : D) : Finset D :=
  Finset.univ.filter fun h => h ≠ t ∧ r h t = false

def ell (rev : Bool) (p q : Code) (t : D) : Nat :=
  1 + p.dim.val - rankOn p (absent (root rev q) t)

def active (rev : Bool) (p q : Code) (t : D) : Bool :=
  let J := absent (root rev q) t
  decide (rankOn p J < rankOn p (insert t J))

def H (rev : Bool) (p : Code) : Nat :=
  (∑ h, ((rowSet (root rev p) h).card + 1).choose 2) + ∑ t, ell rev p p t

def cross (rev : Bool) (p q : Code) : Nat :=
  (∑ h, (rowSet (root rev p) h).card * (rowSet (root rev q) h).card) +
    ∑ t, (ell rev p q t + ell rev q p t - (if active rev p q t || active rev q p t then 1 else 0))

abbrev Outer := {v : D × D // v.1 < v.2}

def countA (g : D → D → Code) : Nat :=
  ∑ k, ((∑ i, H false (g i k)) + ∑ p : Outer, cross false (g p.1.1 k) (g p.1.2 k))

def countB (g : D → D → Code) : Nat :=
  ∑ i, ((∑ k, H true (g i k)) + ∑ p : Outer, cross true (g i p.1.1) (g i p.1.2))

structure Cell where
  root : D → D → Bool
  diag : Submodule ℂ (D → ℂ)

def member (p : Cell) (v : D → D → ℂ) : Prop :=
  (fun h => v h h) ∈ p.diag ∧ ∀ h j, h ≠ j → p.root h j = false → v h j = 0

theorem member_zero (p : Cell) : member p (fun _ _ => 0) :=
  ⟨p.diag.zero_mem, fun _ _ _ _ => rfl⟩

theorem member_add {p : Cell} {x y : D → D → ℂ} (hx : member p x) (hy : member p y) :
    member p (x + y) :=
  ⟨p.diag.add_mem hx.1 hy.1, fun h j n z => by simp [hx.2 h j n z, hy.2 h j n z]⟩

theorem member_smul {p : Cell} (c : ℂ) {x : D → D → ℂ} (hx : member p x) :
    member p (c • x) :=
  ⟨p.diag.smul_mem c hx.1, fun h j n z => by simp [hx.2 h j n z]⟩

def gridPlane (f : D → D → Cell) : Plane where
  carrier := {x | ∀ i k, member (f i k) (fun h j => x (i,j) (h,k))}
  zero_mem' := fun _ _ => member_zero _
  add_mem' := fun hx hy i k => member_add (hx i k) (hy i k)
  smul_mem' := fun c _ hx i k => member_smul c (hx i k)

def trans (p : Cell) : Cell := ⟨fun h j => p.root j h, p.diag⟩

theorem member_trans (p : Cell) (v : D → D → ℂ) :
    member (trans p) (fun h j => v j h) ↔ member p v :=
  ⟨fun h => ⟨h.1, fun i j n z => h.2 j i n.symm z⟩,
    fun h => ⟨h.1, fun i j n z => h.2 j i n.symm z⟩⟩

def constantMap (ι : Type*) : ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun c _ := c
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def affineMap {ι : Type*} (h : ι → ℂ) : (ℂ × ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x j := x.1 + x.2 * h j
  map_add' := by intros; ext; dsimp; ring
  map_smul' := by intros; ext; dsimp; ring

def hval (a b : ℂ) (j : D) : ℂ := if j = 0 then a else if j = 1 then b-a else -b

noncomputable def stratumOf (a b : ℂ) : Fin 4 := by
  classical
  exact if b = 2*a then 1 else if a = 2*b then 2 else if a = -b then 3 else 0

noncomputable def codeCell (p : Code) (a b : ℂ) : Cell where
  root := bit p.mask
  diag := if p.dim = 0 then LinearMap.range (constantMap D) else if p.dim = 1 then
    LinearMap.range (affineMap (hval a b)) else ⊤

def orient (rev : Bool) (p : Cell) : Cell := if rev then trans p else p

theorem orient_root (rev : Bool) (p : Code) (a b : ℂ) :
    (orient rev (codeCell p a b)).root = root rev p := by cases rev <;> rfl

theorem orient_diag (rev : Bool) (c : Cell) : (orient rev c).diag = c.diag := by
  cases rev <;> rfl

def Valid (p : Code) (a b : ℂ) : Prop :=
  p.dim = 1 → (a,b) ≠ (0,0) ∧ p.stratum = stratumOf a b

end BR.SC

end

section

namespace BR.FG

abbrev Cell := Fin 17
abbrev Grid := Fin 3 → Fin 3 → Cell

def base (c : Cell) : Fin 14 := if h : c.val < 14 then ⟨c.val, h⟩ else 7

def refine (c : Fin 14) (s : Fin 4) : Cell :=
  if c.val = 7 then
    match s.val with
    | 1 => 14
    | 2 => 15
    | 3 => 16
    | _ => 7
  else ⟨c.val, by omega⟩

def mask (c : Cell) : Nat :=
  match c.val with
  | 0 => 0
  | 1 => 2
  | 2 | 3 => 3
  | 4 | 5 => 10
  | 9 | 10 => 15
  | 11 | 12 => 43
  | 13 => 47
  | _ => 11

def diagDim (c : Cell) : Nat :=
  match c.val with
  | 0 | 1 | 2 | 4 | 6 => 0
  | 8 | 10 | 12 | 13 => 2
  | _ => 1

def size (c : Cell) : Nat :=
  match c.val with
  | 0 => 0
  | 1 => 1
  | 2 | 4 => 2
  | 3 | 5 | 6 => 3
  | 8 | 9 | 11 => 5
  | 10 | 12 => 6
  | 13 => 7
  | _ => 4

def stratum (c : Cell) : Fin 4 :=
  match c.val with
  | 5 | 14 => 1
  | 3 | 15 => 2
  | 16 => 3
  | _ => 0

def fits (c p : Cell) : Bool :=
  (mask c &&& mask p) == mask c && diagDim c ≤ diagDim p &&
    (diagDim c != 1 || diagDim p != 1 || stratum c == stratum p)

def Admissible (g : Grid) : Prop :=
  (∑ i, ∑ s, size (g i s)) = 7 ∧
  (∀ (i : Fin 2) (s : Fin 3), fits (g i.succ s) (g i.castSucc s) = true) ∧
  ∀ (i : Fin 3) (s : Fin 2), fits (g i s.succ) (g i s.castSucc) = true

def root (c : Cell) (h j : Fin 3) : Bool :=
  h != j && (mask c).testBit (2*h.val + (if j < h then j.val else j.val-1))

def has (tr : Bool) (c : Cell) (h j : Fin 3) : Bool :=
  if tr then root c j h else root c h j

def diagClass (s : Fin 4) (i : Fin 3) : Fin 3 :=
  if s = 1 ∧ i = 1 then 0
  else if s = 2 ∧ i = 2 then 1
  else if s = 3 ∧ i = 2 then 0
  else i

def projRank (p : Cell) (J : Finset (Fin 3)) : Nat :=
  if J = ∅ then 0 else
  if diagDim p = 0 then 1 else
  if diagDim p = 2 then J.card else min 2 (J.image (diagClass (stratum p))).card

def absent (tr : Bool) (q : Cell) (t : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter fun h => h ≠ t ∧ has tr q h t = false

def ell (tr : Bool) (p q : Cell) (t : Fin 3) : Nat :=
  1 + diagDim p - projRank p (absent tr q t)

def eta (tr : Bool) (p q : Cell) (t : Fin 3) : Nat :=
  let J := absent tr q t
  if projRank p J < projRank p (insert t J) then 1 else 0

def rowCount (tr : Bool) (p : Cell) (h : Fin 3) : Nat :=
  (Finset.univ.filter fun j => has tr p h j = true).card

def H (tr : Bool) (p : Cell) : Nat :=
  (∑ h, let n := rowCount tr p h; n*(n+1)/2) + ∑ t, ell tr p p t

def D (tr : Bool) (p q : Cell) : Nat :=
  (∑ h, rowCount tr p h * rowCount tr q h) +
  ∑ t, (ell tr p q t + ell tr q p t - max (eta tr p q t) (eta tr q p t))

def lineTotal (tr : Bool) (p q r : Cell) : Nat :=
  H tr p + H tr q + H tr r + D tr p q + D tr p r + D tr q r

def total (tr : Bool) (g : Grid) : Nat :=
  ∑ u, if tr then lineTotal tr (g u 0) (g u 1) (g u 2)
             else lineTotal tr (g 0 u) (g 1 u) (g 2 u)

def flags (c : Cell) : Nat :=
  let m := mask c
  ((m &&& 3) <<< 1) + ((m &&& 4) <<< 1) + ((m &&& 56) <<< 2) +
    (if diagDim c = 0 ∨ diagDim c = 1 ∧ stratum c = 1 then 512 else 0) +
    (if diagDim c = 0 ∨ diagDim c = 1 ∧ stratum c = 2 then 1024 else 0)

abbrev Three (α : Type) := α × α × α
abbrev Row := Three Cell
abbrev Board := Three Row

def entry {α : Type} (r : Three α) (i : Fin 3) : α :=
  match i.val with
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2

def asGrid (b : Board) : Grid := fun i s => entry (entry b i) s

def cornerBoard (x y z : Cell) : Board := ((x,y,0),(z,0,0),(0,0,0))

def candidateBoard (f : Fin 8) : Board :=
  match f.val with
  | 0 => cornerBoard 3 3 1
  | 1 => cornerBoard 5 1 5
  | 2 => cornerBoard 8 1 1
  | 3 => cornerBoard 10 0 1
  | 4 => cornerBoard 10 1 0
  | 5 => cornerBoard 12 0 1
  | 6 => cornerBoard 12 1 0
  | _ => cornerBoard 13 0 0

def candidate (f : Fin 8) : Grid := asGrid (candidateBoard f)

theorem candidate_flags : ∀ (f : Fin 8) (i s : Fin 3),
    flags (candidate f i s) =
      (BorderCoordinateData.planes >>> (11 * (9*f.val + 3*i.val + s.val))) % (2^11) := by
  decide +kernel

end BR.FG

end

section

namespace BR.Match

private theorem dim_lt : ∀ p : FG.Cell, FG.diagDim p < 3 := by decide

def code (p : FG.Cell) : SC.Code := ⟨FG.mask p, ⟨FG.diagDim p, dim_lt p⟩, FG.stratum p⟩
def physical (g : FG.Grid) (i k : D) := code (g i k.rev)

private theorem dim_zero (p : FG.Cell) : (code p).dim = 0 ↔ FG.diagDim p = 0 :=
  Fin.ext_iff
private theorem dim_one (p : FG.Cell) : (code p).dim = 1 ↔ FG.diagDim p = 1 :=
  Fin.ext_iff

private theorem rank_eq (p : FG.Cell) (J : Finset D) :
    SC.rankOn (code p) J = FG.projRank p J := by
  by_cases h : J = ∅
  · subst J
    simp [SC.rankOn, FG.projRank]
  have hp := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hd := dim_lt p
  by_cases hz : FG.diagDim p = 0
  · simp [SC.rankOn, FG.projRank, dim_zero, h, hz, hp]
  by_cases ho : FG.diagDim p = 1
  · simp [SC.rankOn, FG.projRank, h, ho, code]
    rfl
  have ht : FG.diagDim p = 2 := by omega
  simp [SC.rankOn, FG.projRank, dim_zero, dim_one, h, ht]

private theorem ell_eq (tr : Bool) (p q : FG.Cell) (t : D) :
    SC.ell tr (code p) (code q) t = FG.ell tr p q t := by
  rw [SC.ell, rank_eq]
  rfl

private theorem row_eq (tr : Bool) (p : FG.Cell) (h : D) :
    (SC.rowSet (SC.root tr (code p)) h).card = FG.rowCount tr p h := by
  unfold SC.rowSet FG.rowCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (h ≠ j ∧ FG.has tr p h j = true) ↔ _
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  rintro rfl
  cases tr <;> simp [FG.has, FG.root] at e

private theorem active_eq (tr : Bool) (p q : FG.Cell) (t : D) :
    (if SC.active tr (code p) (code q) t then 1 else 0) = FG.eta tr p q t := by
  simp only [SC.active, rank_eq, decide_eq_true_eq]
  rfl

private theorem same (tr : Bool) (p : FG.Cell) : SC.H tr (code p) = FG.H tr p := by
  simp only [SC.H, FG.H, ell_eq, row_eq, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

private theorem either (a b : Bool) :
    (if a || b then 1 else 0) = max (if a then 1 else 0) (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private theorem cross (tr : Bool) (p q : FG.Cell) :
    SC.cross tr (code p) (code q) = FG.D tr p q := by
  simp only [SC.cross, FG.D, row_eq, ell_eq, either, active_eq]

private def mkOuter (i : D) : SC.Outer :=
  if i = 0 then ⟨(0,1),by decide⟩ else if i = 1 then ⟨(0,2),by decide⟩ else ⟨(1,2),by decide⟩

private def idxOuter (p : SC.Outer) : D :=
  if p.val.1 = 1 then 2 else if p.val.2 = 1 then 0 else 1

private def outerEquiv : D ≃ SC.Outer where
  toFun := mkOuter
  invFun := idxOuter
  left_inv := by decide
  right_inv := by decide

private theorem sum_outer (f : SC.Outer → Nat) :
    (∑ p : SC.Outer, f p) = f (mkOuter 0) + f (mkOuter 1) + f (mkOuter 2) := by
  rw [← Equiv.sum_comp outerEquiv f, Fin.sum_univ_three]
  rfl

private theorem d_comm (tr : Bool) (p q : FG.Cell) : FG.D tr p q = FG.D tr q p := by
  simp [FG.D, add_comm, mul_comm, max_comm]

private theorem line (tr : Bool) (s : D → FG.Cell) :
    (∑ i, SC.H tr (code (s i))) +
      (∑ p : SC.Outer, SC.cross tr (code (s p.val.1)) (code (s p.val.2))) =
    FG.lineTotal tr (s 0) (s 1) (s 2) := by
  rw [Fin.sum_univ_three, sum_outer]
  simp only [same, cross, FG.lineTotal]
  ac_rfl

theorem countA (g : FG.Grid) : SC.countA (physical g) = FG.total false g := by
  calc
    _ = ∑ k : D, FG.lineTotal false (g 0 k.rev) (g 1 k.rev) (g 2 k.rev) :=
      Finset.sum_congr rfl fun k _ => line false (fun i => g i k.rev)
    _ = _ := by
      simp only [FG.total, Bool.false_eq_true, if_false, Fin.sum_univ_three]
      change FG.lineTotal false (g 0 2) (g 1 2) (g 2 2) +
        FG.lineTotal false (g 0 1) (g 1 1) (g 2 1) + FG.lineTotal false (g 0 0) (g 1 0) (g 2 0) = _
      omega

private theorem line_rev (tr : Bool) (p q r : FG.Cell) :
    FG.lineTotal tr r q p = FG.lineTotal tr p q r := by
  unfold FG.lineTotal
  rw [d_comm tr r q, d_comm tr r p, d_comm tr q p]
  omega

theorem countB (g : FG.Grid) : SC.countB (physical g) = FG.total true g :=
  Finset.sum_congr rfl fun i _ => (line true (fun k => g i k.rev)).trans
    (line_rev true (g i 0) (g i 1) (g i 2))

private theorem flags_eq (f : Fin 8) (i k : D) :
    flags f i k = FG.flags (FG.candidate f i k.rev) := by
  rw [FG.candidate_flags, show k.rev.val = 2 - k.val by fin_cases k <;> rfl]
  rfl

private theorem root_bit : ∀ (p : FG.Cell) (h j : D), h ≠ j →
    (FG.flags p).testBit (3*h.val+j.val) = FG.root p h j := by decide

private theorem diag_bit : ∀ (p : FG.Cell) (j : Fin 2),
    (FG.flags p).testBit (9 + j.val) = true →
    FG.diagDim p = 0 ∨ (FG.diagDim p = 1 ∧
      FG.stratum p = (if j.val = 0 then 1 else 2)) := by decide

private theorem diag_eq (a b : ℂ) (j : Fin 2)
    (hs : SC.stratumOf a b = (if j.val = 0 then 1 else 2)) :
    SC.hval a b j.castSucc = SC.hval a b j.succ := by
  classical
  fin_cases j <;> dsimp [SC.stratumOf, SC.hval] at *
  · split_ifs at hs with h h' h'' <;> first | contradiction | linear_combination -h
  · split_ifs at hs with h h' h'' <;> first | contradiction | linear_combination -h'

theorem realizes {f : Fin 8} {a b : D → D → ℂ}
    (hv : ∀ i k, SC.Valid (physical (FG.candidate f) i k) (a i k) (b i k)) :
    Realizes (SC.gridPlane (fun i k => SC.codeCell (physical (FG.candidate f) i k)
      (a i k) (b i k))) f := by
  intro w hw
  constructor
  · intro i k j h hne hm
    rw [flags_eq, root_bit _ _ _ hne.symm] at hm
    exact (hw i k).2 h j hne.symm hm
  · intro i k j hm
    let p := FG.candidate f i k.rev
    rw [flags_eq] at hm
    have hd := (hw i k).1
    change (fun h => w (i,h) (h,k)) ∈ (SC.codeCell (code p) (a i k) (b i k)).diag at hd
    rcases diag_bit p j hm with hz | ⟨ho,hs⟩
    · rw [SC.codeCell, if_pos ((dim_zero p).mpr hz)] at hd
      obtain ⟨z,hz'⟩ := hd
      exact (congrFun hz' j.castSucc).symm.trans (congrFun hz' j.succ)
    · have ho' := (dim_one p).mpr ho
      have hz' : (code p).dim ≠ 0 := by rw [ho']; decide
      rw [SC.codeCell, if_neg hz', if_pos ho'] at hd
      obtain ⟨z,he⟩ := hd
      have hs' := (hv i k ho').2
      have v := diag_eq (a i k) (b i k) j (hs'.symm.trans hs)
      refine (congrFun he j.castSucc).symm.trans (Eq.trans ?_ (congrFun he j.succ))
      change z.1 + z.2 * SC.hval _ _ _ = z.1 + z.2 * SC.hval _ _ _
      rw [v]

end BR.Match

end

section

namespace BR.Wedge

open scoped TensorProduct

noncomputable section

abbrev V := I → ℂ
abbrev Square := ↥(⋀[ℂ]^2 V)
abbrev Pair := Set.powersetCard (Fin 9) 2

def flat : I ≃ Fin 9 := finProdFinEquiv

def index (s : Pair) (i : Fin 2) : I :=
  flat.symm (Set.powersetCard.ofFinEmbEquiv.symm s i)

private theorem ordered {p r : I} (h : flat p < flat r) :
    ∃ s : Pair, index s 0 = p ∧ index s 1 = r := by
  let e : Fin 2 ↪o Fin 9 := OrderEmbedding.ofStrictMono ![flat p, flat r] (by simpa using h)
  refine ⟨Set.powersetCard.ofFinEmbEquiv e, ?_, ?_⟩
  all_goals
    rw [index, Equiv.symm_apply_apply]
    exact flat.symm_apply_apply _

def basis : Module.Basis (Fin 9) ℂ V := (Pi.basisFun ℂ I).reindex flat

def squareCoords : Square ≃ₗ[ℂ] (Pair → ℂ) := (basis.exteriorPower 2).equivFun

def targetCoords : Square ⊗[ℂ] V ≃ₗ[ℂ] (I → Pair → ℂ) :=
  (TensorProduct.piScalarRight ℂ ℂ Square I).trans
    (LinearEquiv.piCongrRight fun _ => squareCoords)

private def minors : T →ₗ[ℂ] (I → Pair → ℂ) where
  toFun v q s := v (index s 0) q (index s 1) - v (index s 1) q (index s 0)
  map_add' v w := by
    funext q s
    exact add_sub_add_comm _ _ _ _
  map_smul' c v := by
    funext q s
    exact (mul_sub c _ _).symm

private def project : T →ₗ[ℂ] Square ⊗[ℂ] V := targetCoords.symm.toLinearMap.comp minors

private theorem project_zero (v : T) :
    project v = 0 ↔ ∀ p q r, v p q r = v r q p := by
  change targetCoords.symm (minors v) = 0 ↔ _
  rw [← targetCoords.symm.map_zero, targetCoords.symm.injective.eq_iff]
  constructor
  · intro hv p q r
    have hlt (i j : I) (h : flat i < flat j) : v i q j = v j q i := by
      obtain ⟨s, hi, hj⟩ := ordered h
      have hs := congrFun (congrFun hv q) s
      change v (index s 0) q (index s 1) - v (index s 1) q (index s 0) = 0 at hs
      simpa only [hi, hj, sub_eq_zero] using hs
    rcases lt_trichotomy (flat p) (flat r) with h | h | h
    · exact hlt p r h
    · obtain rfl := flat.injective h
      rfl
    · exact (hlt r p h).symm
  · intro h
    funext q s
    exact sub_eq_zero.mpr (h _ _ _)

private def unpack (E : Plane) : (I → E) →ₗ[ℂ] T where
  toFun v p q r := (v r).1 p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorCoords (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] T :=
  (unpack E).comp (TensorProduct.piScalarRight ℂ ℂ E I).toLinearMap

private theorem tensor_injective (E : Plane) : Function.Injective (tensorCoords E) := by
  intro x y h
  apply (TensorProduct.piScalarRight ℂ ℂ E I).injective
  funext r
  apply Subtype.ext
  exact funext fun p => funext fun q => congrFun (congrFun (congrFun h p) q) r

private theorem tensor_mem (E : Plane) (x : E ⊗[ℂ] V) (r : I) :
    (fun p q => tensorCoords E x p q r) ∈ E :=
  ((TensorProduct.piScalarRight ℂ ℂ E I) x r).property

private def swap : T →ₗ[ℂ] T where
  toFun v p q r := v q p r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mapA (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V := project.comp (tensorCoords E)

def mapB (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V := project.comp (swap.comp (tensorCoords E))

private def identify (E : Plane) (f : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V) (K : Submodule ℂ T)
    (hm : ∀ x, x ∈ LinearMap.ker f ↔ tensorCoords E x ∈ K)
    (hs : ∀ v ∈ K, ∀ r, (fun p q => v p q r) ∈ E) : LinearMap.ker f ≃ₗ[ℂ] K :=
  (LinearEquiv.ofEq _ _ (Submodule.ext hm)).trans
    (Submodule.comap_equiv_self_of_inj_of_le (tensor_injective E) (by
      intro v hv
      let slices (r : I) : E := ⟨fun p q => v p q r, hs v hv r⟩
      let e := TensorProduct.piScalarRight ℂ ℂ E I
      exact ⟨e.symm slices, congrArg (unpack E) (e.apply_symm_apply slices)⟩))

def kerEquivA (E : Plane) : LinearMap.ker (mapA E) ≃ₗ[ℂ] prolongA E :=
  identify E _ _ (fun x => by
    change project (tensorCoords E x) = 0 ↔ _ ∧ _
    rw [project_zero]
    exact ⟨fun h => ⟨tensor_mem E x, h⟩, And.right⟩) (fun _ h => h.1)

def kerEquivB (E : Plane) : LinearMap.ker (mapB E) ≃ₗ[ℂ] prolongB E :=
  identify E _ _ (fun x => by
    change project (swap (tensorCoords E x)) = 0 ↔ _ ∧ _
    rw [project_zero]
    exact ⟨fun h => ⟨tensor_mem E x, fun p q r => h q p r⟩,
      fun h p q r => h.2 q p r⟩) (fun _ h => h.1)

theorem kerEquivA_apply (E : Plane) (u : LinearMap.ker (mapA E)) :
    (kerEquivA E u).1 = tensorCoords E u.1 := rfl

theorem kerEquivB_apply (E : Plane) (u : LinearMap.ker (mapB E)) :
    (kerEquivB E u).1 = tensorCoords E u.1 := rfl

theorem squareCoords_wedge (x z : V) (s : Pair) :
    squareCoords (exteriorPower.ιMulti ℂ 2 ![x, z]) s =
      x (index s 0) * z (index s 1) - x (index s 1) * z (index s 0) := by
  change (basis.exteriorPower 2).equivFun _ s = _
  rw [Module.Basis.equivFun_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  simp [Module.Basis.coord_apply, basis, index]

theorem tensorCoords_tmul (E : Plane) (e : E) (z : V) (p q r : I) :
    tensorCoords E (e ⊗ₜ[ℂ] z) p q r = z r * e.1 p q := by
  change ((TensorProduct.piScalarRight ℂ ℂ E I) (e ⊗ₜ[ℂ] z) r).1 p q = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rfl

private theorem project_coords (v : T) (q : I) (s : Pair) :
    targetCoords (project v) q s = v (index s 0) q (index s 1) - v (index s 1) q (index s 0) :=
  congrFun (congrFun (targetCoords.apply_symm_apply (minors v)) q) s

theorem mapA_tmul (E : Plane) (e : E) (z : V) (q : I) :
    TensorProduct.piScalarRight ℂ ℂ Square I (mapA E (e ⊗ₜ[ℂ] z)) q =
      exteriorPower.ιMulti ℂ 2 ![fun p => e.1 p q, z] := by
  apply squareCoords.injective
  funext s
  change targetCoords (project (tensorCoords E (e ⊗ₜ[ℂ] z))) q s = _
  rw [project_coords, squareCoords_wedge]
  simp only [tensorCoords_tmul, mul_comm]

theorem mapB_tmul (E : Plane) (e : E) (z : V) (p : I) :
    TensorProduct.piScalarRight ℂ ℂ Square I (mapB E (e ⊗ₜ[ℂ] z)) p =
      exteriorPower.ιMulti ℂ 2 ![fun q => e.1 p q, z] := by
  apply squareCoords.injective
  funext s
  change targetCoords (project (swap (tensorCoords E (e ⊗ₜ[ℂ] z)))) p s = _
  rw [project_coords, squareCoords_wedge]
  change tensorCoords E (e ⊗ₜ[ℂ] z) p (index s 0) (index s 1) -
    tensorCoords E (e ⊗ₜ[ℂ] z) p (index s 1) (index s 0) = _
  simp only [tensorCoords_tmul, mul_comm]

theorem mapA_rankOne (E : Plane) (e : E) (x y z : V) (he : ∀ p q, e.1 p q = x p * y q) :
    mapA E (e ⊗ₜ[ℂ] z) = exteriorPower.ιMulti ℂ 2 ![x, z] ⊗ₜ[ℂ] y := by
  apply (TensorProduct.piScalarRight ℂ ℂ Square I).injective
  funext q
  rw [mapA_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have h : (fun p => e.1 p q) = y q • x := funext fun p => (he p q).trans (mul_comm _ _)
  rw [h]
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_smul ![z] (y q) x

theorem mapB_rankOne (E : Plane) (e : E) (x y z : V) (he : ∀ p q, e.1 p q = x p * y q) :
    mapB E (e ⊗ₜ[ℂ] z) = exteriorPower.ιMulti ℂ 2 ![y, z] ⊗ₜ[ℂ] x := by
  apply (TensorProduct.piScalarRight ℂ ℂ Square I).injective
  funext p
  rw [mapB_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have h : (fun q => e.1 p q) = x p • y := funext (he p)
  rw [h]
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_smul ![z] (x p) y

end

end BR.Wedge

end

section

namespace BR.SC

open scoped Classical

def restriction (S : Submodule ℂ (D → ℂ)) (J : Finset D) : S →ₗ[ℂ] (J → ℂ) where
  toFun v j := v.1 j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev cut (S : Submodule ℂ (D → ℂ)) (J : Finset D) := LinearMap.ker (restriction S J)

def cutMk {S : Submodule ℂ (D → ℂ)} {J : Finset D} (v : D → ℂ)
    (hv : v ∈ S) (z : ∀ j ∈ J, v j = 0) : cut S J :=
  ⟨⟨v,hv⟩, funext fun j => z j j.2⟩

theorem cut_zero {S : Submodule ℂ (D → ℂ)} {J : Finset D} (v : cut S J)
    {h : D} (hh : h ∈ J) : v.1.1 h = 0 :=
  congrFun (show restriction S J v.1 = 0 from v.2) ⟨h,hh⟩

def evalCut (S : Submodule ℂ (D → ℂ)) (J : Finset D) (t : D) : cut S J →ₗ[ℂ] ℂ where
  toFun v := v.1.1 t
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def insertKer (S : Submodule ℂ (D → ℂ)) (J : Finset D) (t : D) :
    (LinearMap.ker (evalCut S J t)) ≃ₗ[ℂ] cut S (insert t J) where
  toFun u := cutMk u.1.1.1 u.1.1.2 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact u.2
    · exact cut_zero u.1 hj)
  invFun v := ⟨cutMk v.1.1 v.1.2 (fun j hj => cut_zero v (Finset.mem_insert_of_mem hj)),
    cut_zero v (Finset.mem_insert_self t J)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev L (p q : Cell) (t : D) := cut p.diag (absent q.root t)

def diff (p q : Cell) (t : D) : (L p q t × L q p t) →ₗ[ℂ] ℂ where
  toFun w := w.1.1.1 t - w.2.1.1 t
  map_add' := by intros; dsimp; ring
  map_smul' := by intros; dsimp; ring

abbrev matched (p q : Cell) (t : D) := LinearMap.ker (diff p q t)

theorem matched_eq {p q : Cell} {t : D} (w : matched p q t) :
    w.1.1.1.1 t = w.1.2.1.1 t := sub_eq_zero.mp w.2

def matchMk {p q : Cell} {t : D} (u : L p q t) (v : L q p t) (eq : u.1.1 t = v.1.1 t) :
    matched p q t := ⟨(u,v), sub_eq_zero.mpr eq⟩

theorem scalar_range_dim {M : Type*} [AddCommGroup M] [Module ℂ M] (g : M →ₗ[ℂ] ℂ) :
    Module.finrank ℂ (LinearMap.range g) = if g = 0 then 0 else 1 := by
  classical
  by_cases hz : g = 0
  · subst g
    simp
  · have hpos : Module.finrank ℂ (LinearMap.range g) ≠ 0 := fun h =>
      hz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
    have hle := Submodule.finrank_le (LinearMap.range g)
    rw [Module.finrank_self] at hle
    simp only [if_neg hz]
    omega

theorem gain_iff {S : Submodule ℂ (D → ℂ)} (J : Finset D) (t : D) :
    Module.finrank ℂ (LinearMap.range (restriction S J)) <
      Module.finrank ℂ (LinearMap.range (restriction S (insert t J))) ↔ evalCut S J t ≠ 0 := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := cut S J) (V₂ := ℂ) (evalCut S J t)
  rw [(insertKer S J t).finrank_eq, scalar_range_dim (M := cut S J) (evalCut S J t)] at h
  have hJ := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S) (V₂ := J → ℂ) (restriction S J)
  have ht := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S) (V₂ := ↥(insert t J) → ℂ)
    (restriction S (insert t J))
  change _ + Module.finrank ℂ (cut S J) = _ at hJ
  change _ + Module.finrank ℂ (cut S (insert t J)) = _ at ht
  by_cases hz : evalCut S J t = 0
  · rw [if_pos hz] at h
    exact ⟨fun lt => False.elim (by omega), fun ne => (ne hz).elim⟩
  · rw [if_neg hz] at h
    exact ⟨fun _ => hz, fun _ => by omega⟩

theorem diff_eq_zero_iff (p q : Cell) (t : D) :
    diff p q t = 0 ↔ evalCut p.diag (absent q.root t) t = 0 ∧
      evalCut q.diag (absent p.root t) t = 0 := by
  constructor
  · intro hz
    constructor
    · apply LinearMap.ext
      intro u
      simpa [diff, evalCut] using LinearMap.congr_fun hz (u,0)
    · apply LinearMap.ext
      intro v
      simpa [diff, evalCut] using LinearMap.congr_fun hz (0,v)
  · rintro ⟨hu,hv⟩
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change evalCut _ _ _ u - evalCut _ _ _ v = 0
    rw [hu,hv]
    simp

end BR.SC

end

section

namespace BR.SC

theorem nonflat (a b : ℂ) (hn : (a,b) ≠ (0,0)) :
    ¬ (hval a b 0 = hval a b 1 ∧ hval a b 1 = hval a b 2) := by
  rintro ⟨h,k⟩
  change a = b-a at h
  change b-a = -b at k
  apply hn
  apply Prod.ext
  · change a = 0
    linear_combination (2/3 : ℂ)*h + (1/3 : ℂ)*k
  · change b = 0
    linear_combination (1/3 : ℂ)*h + (2/3 : ℂ)*k

theorem stratum_values (a b : ℂ) (hn : (a,b) ≠ (0,0)) (i j : D) :
    color (stratumOf a b) i = color (stratumOf a b) j ↔ hval a b i = hval a b j := by
  classical
  have h01 : b = 2*a ↔ hval a b 0 = hval a b 1 := by
    change b = 2*a ↔ a=b-a
    constructor <;> intro h <;> linear_combination -h
  have h12 : a = 2*b ↔ hval a b 1 = hval a b 2 := by
    change a = 2*b ↔ b-a= -b
    constructor <;> intro h <;> linear_combination -h
  have h02 : a = -b ↔ hval a b 0 = hval a b 2 := Iff.rfl
  have hn' := nonflat a b hn
  unfold stratumOf
  simp only [h01,h12,h02]
  clear h01 h12 h02
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    first | exact iff_of_true (by decide) (by grind only) | exact iff_of_false (by decide) (by grind only)

theorem restriction_comp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : M →ₗ[ℂ] (D → ℂ)) (J : Finset D) (w : M →ₗ[ℂ] (J → ℂ))
    (hw : ∀ x j, w x j = u x j) :
    LinearMap.range (restriction (LinearMap.range u) J) = LinearMap.range w := by
  ext v
  constructor
  · rintro ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨x,funext (hw x)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨u x,⟨x,rfl⟩⟩,(funext (hw x)).symm⟩

theorem constant_dim {ι : Type*} [Nonempty ι] :
    Module.finrank ℂ (LinearMap.range (constantMap ι)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (f := constantMap ι) (fun _ _ he => congrFun he (Classical.arbitrary ι))]
  exact Module.finrank_self ℂ

theorem affine_inj {ι : Type*} {h : ι → ℂ} {i j : ι} (hne : h i ≠ h j) :
    Function.Injective (affineMap h) := by
  intro u v e
  have hi := congrFun e i
  have hj := congrFun e j
  change u.1 + u.2*h i = v.1 + v.2*h i at hi
  change u.1 + u.2*h j = v.1 + v.2*h j at hj
  have mul : (u.2 - v.2) * (h i - h j) = 0 := by linear_combination hi-hj
  have h2 : u.2 = v.2 := sub_eq_zero.mp (mul_eq_zero.mp mul |>.resolve_right (sub_ne_zero.mpr hne))
  exact Prod.ext (add_right_cancel (h2 ▸ hi)) h2

theorem affine_dim {γ : Type*} [DecidableEq γ] {h : D → ℂ} {c : D → γ} (hc : ∀ i j, c i = c j ↔ h i = h j)
    (J : Finset D) (hn : J.Nonempty) :
    Module.finrank ℂ (LinearMap.range (affineMap (fun i : J => h i))) =
      min 2 (J.image c).card := by
  classical
  obtain ⟨i,hi⟩ := hn
  let _ : Nonempty J := ⟨⟨i,hi⟩⟩
  by_cases hs : (J.image c).card ≤ 1
  · have hc1 : (J.image c).card = 1 :=
      le_antisymm hs (Finset.one_le_card.mpr ⟨c i, Finset.mem_image_of_mem c hi⟩)
    have hconst (j : J) : h j = h i := (hc _ _).mp
      (Finset.card_le_one.mp hs _ (Finset.mem_image_of_mem c j.2) _ (Finset.mem_image_of_mem c hi))
    have hr : LinearMap.range (affineMap (fun j : J => h j)) = LinearMap.range (constantMap J) := by
      ext w
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u.1+u.2*h i, funext fun j => by simp [affineMap,constantMap,hconst]⟩
      · rintro ⟨u,rfl⟩
        exact ⟨(u,0), funext fun j => by simp [affineMap,constantMap]⟩
    rw [hr,constant_dim,hc1]
    decide
  · obtain ⟨u,v,hu,hv,hne⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hs)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hinj := affine_inj (h := fun x : J => h x) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)
      (fun he => hne ((hc i j).mpr he))
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
    omega

noncomputable def projDim (S : Submodule ℂ (D → ℂ)) (J : Finset D) : Nat :=
  Module.finrank ℂ (LinearMap.range (restriction S J))

open scoped Classical in
theorem line_rank (a b : ℂ) (J : Finset D) :
    projDim (LinearMap.range (affineMap (hval a b))) J = min 2 (J.image (hval a b)).card := by
  classical
  unfold projDim
  by_cases hn : J.Nonempty
  · rw [restriction_comp (affineMap (hval a b)) J (affineMap (fun i : J => hval a b i)) (fun _ _ => rfl)]
    exact affine_dim (fun _ _ => Iff.rfl) J hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    have hle := Submodule.finrank_le (LinearMap.range (restriction (LinearMap.range (affineMap (hval a b))) ∅))
    rw [Module.finrank_pi,Fintype.card_coe,Finset.card_empty] at hle
    simpa only [Finset.image_empty,Finset.card_empty,Nat.min_zero] using Nat.eq_zero_of_le_zero hle

theorem diag_rankOn (p : Code) (a b : ℂ) (v : Valid p a b) (J : Finset D) :
    Module.finrank ℂ (LinearMap.range (restriction (codeCell p a b).diag J)) = rankOn p J := by
  classical
  by_cases hJ : J.Nonempty
  · by_cases h0 : p.dim = 0
    · have he : (codeCell p a b).diag = LinearMap.range (constantMap D) := by
        simp only [codeCell,if_pos h0]
      change projDim _ J = _
      rw [he,rankOn,if_pos h0,projDim]
      rw [restriction_comp (constantMap D) J (constantMap J) (fun _ _ => rfl)]
      let _ : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
      rw [constant_dim, Nat.min_eq_left (Finset.one_le_card.mpr hJ)]
    · by_cases h1 : p.dim = 1
      · obtain ⟨hn,hs⟩ := v h1
        have he : (codeCell p a b).diag = LinearMap.range (affineMap (hval a b)) := by
          simp only [codeCell,if_neg h0,if_pos h1]
        change projDim _ J = _
        rw [he,rankOn,if_neg h0,if_pos h1,projDim]
        rw [restriction_comp (affineMap (hval a b)) J (affineMap (fun j : J => hval a b j)) (fun _ _ => rfl), hs]
        exact affine_dim (stratum_values a b hn) J hJ
      · have he : (codeCell p a b).diag = ⊤ := by simp only [codeCell,if_neg h0,if_neg h1]
        change projDim _ J = _
        rw [he,rankOn,if_neg h0,if_neg h1,projDim]
        have sur : Function.Surjective (restriction ⊤ J) := by
          intro w
          refine ⟨⟨fun i => if hi : i ∈ J then w ⟨i,hi⟩ else 0, trivial⟩, ?_⟩
          funext j
          simp [restriction,j.2]
        rw [LinearMap.range_eq_top.mpr sur,finrank_top, Module.finrank_pi,Fintype.card_coe]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    have hle := Submodule.finrank_le (LinearMap.range (restriction (codeCell p a b).diag ∅))
    rw [Module.finrank_pi,Fintype.card_coe,Finset.card_empty] at hle
    simp [Nat.eq_zero_of_le_zero hle,rankOn]

structure Law (rev : Bool) (p : Code) (cell : Cell) : Prop where
  roots : cell.root = root rev p
  dimension : Module.finrank ℂ cell.diag = 1 + p.dim.val
  proj : ∀ J, Module.finrank ℂ (LinearMap.range (restriction cell.diag J)) = rankOn p J

theorem codeLaw (rev : Bool) (p : Code) (a b : ℂ) (hv : Valid p a b) :
    Law rev p (orient rev (codeCell p a b)) := by
  refine ⟨orient_root .., ?_, ?_⟩
  · rw [orient_diag]
    have hi : Function.Injective (restriction (codeCell p a b).diag Finset.univ) := by
      intro u w eq
      exact Subtype.ext (funext fun j => congrFun eq ⟨j,Finset.mem_univ _⟩)
    have h := diag_rankOn p a b hv Finset.univ
    rw [LinearMap.finrank_range_of_inj hi] at h
    rw [h]
    have hall : ∀ (d : Fin 3) (s : Fin 4), rankOn ⟨0,d,s⟩ Finset.univ = 1+d.val := by decide
    exact hall p.dim p.stratum
  · intro J
    rw [orient_diag]
    exact diag_rankOn p a b hv J

end BR.SC

end

section

namespace BR.SC

abbrev Array3 := D → D → D → ℂ

def block (p q : Cell) : Submodule ℂ Array3 where
  carrier := {v | (∀ m, member p (fun h j => v h j m)) ∧ ∀ j, member q (fun h m => v h j m)}
  zero_mem' := ⟨fun _ => member_zero _, fun _ => member_zero _⟩
  add_mem' := fun x y => ⟨fun m => member_add (x.1 m) (y.1 m), fun j => member_add (x.2 j) (y.2 j)⟩
  smul_mem' := fun c _ x => ⟨fun m => member_smul c (x.1 m), fun j => member_smul c (x.2 j)⟩

def same (p : Cell) : Submodule ℂ (block p p) where
  carrier := {v | ∀ h j m, v.1 h j m = v.1 h m j}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun x y h j m => congrArg₂ (·+·) (x h j m) (y h j m)
  smul_mem' := fun c _ x h j m => congrArg (c * ·) (x h j m)

theorem off_member {r : D → D → Bool} {h j : D} (hm : j ∈ rowSet r h) :
    h ≠ j ∧ r h j = true := (Finset.mem_filter.mp hm).2

theorem absent_member {r : D → D → Bool} {h j : D} (hm : h ∈ absent r j) :
    h ≠ j ∧ r h j = false := (Finset.mem_filter.mp hm).2

def leftCut {p q : Cell} (x : block p q) (m : D) : L p q m :=
  cutMk (fun h => x.1 h h m) (x.2.1 m).1 (fun h hm =>
    (x.2.2 h).2 h m (absent_member hm).1 (absent_member hm).2)

def rightCut {p q : Cell} (x : block p q) (j : D) : L q p j :=
  cutMk (fun h => x.1 h j h) (x.2.2 j).1 (fun h hj =>
    (x.2.1 h).2 h j (absent_member hj).1 (absent_member hj).2)

abbrev Free (p q : Cell) := (h : D) → rowSet p.root h → rowSet q.root h → ℂ
abbrev BlockData (p q : Cell) := Free p q × ((t : D) → matched p q t)

def pack {p q : Cell} (x : block p q) : BlockData p q :=
  ⟨fun h j m => x.1 h j m, fun t => matchMk (leftCut x t) (rightCut x t) rfl⟩

def off {p q : Cell} (f : Free p q) (h j m : D) : ℂ :=
  if hj : j ∈ rowSet p.root h then if hm : m ∈ rowSet q.root h then f h ⟨j,hj⟩ ⟨m,hm⟩ else 0 else 0

def fill {p q : Cell} (w : BlockData p q) (h j m : D) : ℂ :=
  if h = j then (w.2 m).1.1.1.1 h else if h = m then (w.2 j).1.2.1.1 h else off w.1 h j m

theorem fill_left {p q : Cell} (w : BlockData p q) (h t : D) :
    fill w h h t = (w.2 t).1.1.1.1 h := by simp [fill]

theorem fill_right {p q : Cell} (w : BlockData p q) (h t : D) :
    fill w h t h = (w.2 t).1.2.1.1 h := by
  by_cases h' : h = t
  · subst t
    rw [fill_left,matched_eq]
  · simp [fill,h']

theorem fill_free {p q : Cell} (w : BlockData p q) (h : D)
    (j : rowSet p.root h) (m : rowSet q.root h) : fill w h j m = w.1 h j m := by
  simp [fill,off,(off_member j.2).1,(off_member m.2).1,j.2,m.2]

theorem fill_mem {p q : Cell} (w : BlockData p q) : fill w ∈ block p q := by
  constructor
  · intro m
    constructor
    · simpa only [fill_left] using (w.2 m).1.1.1.2
    · intro h j hj hz
      by_cases hm : h = m
      · subst m
        change fill w h j h = 0
        rw [fill_right w]
        exact cut_zero (w.2 j).1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hz⟩)
      · have hn : j ∉ rowSet p.root h := fun jm => by simpa [hz] using (off_member jm).2
        simp [fill,hj,hm,off,hn]
  · intro j
    constructor
    · simpa only [fill_right] using (w.2 j).1.2.1.2
    · intro h m hm hz
      by_cases hj : h = j
      · subst j
        change fill w h h m = 0
        rw [fill_left w]
        exact cut_zero (w.2 m).1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hz⟩)
      · have hn : m ∉ rowSet q.root h := fun mm => by simpa [hz] using (off_member mm).2
        by_cases jm : j ∈ rowSet p.root h <;> simp [fill,hj,hm,off,hn,jm]

theorem fill_pack {p q : Cell} (x : block p q) : fill (pack x) = x.1 := by
  funext h j m
  by_cases hj : h = j
  · subst j
    rw [fill_left]
    rfl
  by_cases hm : h = m
  · subst m
    rw [fill_right]
    rfl
  by_cases jp : j ∈ rowSet p.root h
  · by_cases mq : m ∈ rowSet q.root h
    · exact fill_free (pack x) h ⟨j,jp⟩ ⟨m,mq⟩
    · have hz : q.root h m = false := by simpa [rowSet,hm] using mq
      simp [fill,hj,hm,off,jp,mq,(x.2.2 j).2 h m hm hz]
  · have hz : p.root h j = false := by simpa [rowSet,hj] using jp
    simp [fill,hj,hm,off,jp,(x.2.1 m).2 h j hj hz]

def blockEquiv (p q : Cell) : block p q ≃ₗ[ℂ] BlockData p q where
  toFun := pack
  invFun w := ⟨fill w,fill_mem w⟩
  left_inv x := Subtype.ext (fill_pack x)
  right_inv w := by
    apply Prod.ext
    · funext h j m
      exact fill_free w h j m
    · funext t
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext (Subtype.ext (funext fun h => fill_left w h t))
      · exact Subtype.ext (Subtype.ext (funext fun h => fill_right w h t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Sorted (s : Finset D) := {p : s × s // p.1 ≤ p.2}
abbrev SameData (p : Cell) := ((h : D) → Sorted (rowSet p.root h) → ℂ) × ((t : D) → L p p t)

def ordered {s : Finset D} (j m : s) : Sorted s :=
  ⟨(min j m,max j m), (min_le_left _ _).trans (le_max_left _ _)⟩

theorem ordered_comm {s : Finset D} (j m : s) : ordered j m = ordered m j := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

theorem ordered_self {s : Finset D} (jm : Sorted s) : ordered jm.1.1 jm.1.2 = jm := by
  apply Subtype.ext
  exact Prod.ext (min_eq_left jm.2) (max_eq_right jm.2)

def expand {p : Cell} (x : SameData p) : BlockData p p :=
  ⟨fun h j m => x.1 h (ordered j m), fun t => matchMk (x.2 t) (x.2 t) rfl⟩

def reduceData {p : Cell} (w : BlockData p p) : SameData p :=
  ⟨fun h jm => w.1 h jm.1.1 jm.1.2, fun t => (w.2 t).1.1⟩

theorem reduce_expand {p : Cell} (w : SameData p) : reduceData (expand w) = w := by
  apply Prod.ext
  · funext h jm
    exact congrArg (w.1 h) (ordered_self jm)
  · rfl

theorem expand_symmetric {p : Cell} (w : SameData p) (h j m : D) :
    fill (expand w) h j m = fill (expand w) h m j := by
  by_cases hj : h = j
  · subst j
    rw [fill_left,fill_right]
    rfl
  by_cases hm : h = m
  · subst m
    rw [fill_left,fill_right]
    rfl
  by_cases jp : j ∈ rowSet p.root h <;> by_cases mp : m ∈ rowSet p.root h <;>
    simp [fill,hj,hm,off,jp,mp,expand,ordered_comm]

theorem expand_packed {p : Cell} (u : same p) :
    expand (reduceData (pack u.1)) = pack u.1 := by
  apply Prod.ext
  · funext h j m
    by_cases jm : j ≤ m
    · simp [expand,reduceData,ordered,min_eq_left jm,max_eq_right jm,pack]
    · have mj := le_of_not_ge jm
      simpa [expand,reduceData,ordered,min_eq_right mj,max_eq_left mj,pack] using u.2 h m j
  · funext t
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext (Subtype.ext (funext fun h => u.2 h h t))

def sameEquiv (p : Cell) : same p ≃ₗ[ℂ] SameData p where
  toFun x := reduceData (blockEquiv p p x.1)
  invFun w := ⟨(blockEquiv p p).symm (expand w), expand_symmetric w⟩
  left_inv x := by
    apply Subtype.ext
    apply (blockEquiv p p).injective
    change blockEquiv p p ((blockEquiv p p).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    exact expand_packed x
  right_inv w := by
    change reduceData ((blockEquiv p p) ((blockEquiv p p).symm _)) = _
    rw [LinearEquiv.apply_symm_apply,reduce_expand]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BR.SC

end

section

namespace BR.SC

def readBlock {f : D → D → Cell} (x : prolongA (gridPlane f)) (k i l : D) :
    block (f i k) (f l k) := by
  refine ⟨fun h j m => x.1 (i,j) (h,k) (l,m), fun m => x.2.1 (l,m) i k, ?_⟩
  intro j
  have e : (fun h m => x.1 (i,j) (h,k) (l,m)) = (fun h m => x.1 (l,m) (h,k) (i,j)) :=
    funext fun h => funext fun m => x.2.2 _ _ _
  rw [e]
  exact x.2.1 (i,j) l k

abbrev Towers (f : D → D → Cell) := (k : D) →
  ((i : D) → same (f i k)) × ((v : Outer) → block (f v.1.1 k) (f v.1.2 k))

def splitGrid {f : D → D → Cell} (x : prolongA (gridPlane f)) : Towers f :=
  fun k => ⟨fun i => ⟨readBlock x k i i, fun h j m => x.2.2 (i,j) (h,k) (i,m)⟩,
    fun v => readBlock x k v.1.1 v.1.2⟩

def assemble {f : D → D → Cell} (w : Towers f) (p q r : I) : ℂ :=
  if hl : p.1 < r.1 then ((w q.2).2 ⟨(p.1,r.1),hl⟩).1 q.1 p.2 r.2
  else if hl : r.1 < p.1 then ((w q.2).2 ⟨(r.1,p.1),hl⟩).1 q.1 r.2 p.2
  else ((w q.2).1 p.1).1.1 q.1 p.2 r.2

theorem assemble_same {f : D → D → Cell} (w : Towers f) (i k h j m : D) :
    assemble w (i,j) (h,k) (i,m) = ((w k).1 i).1.1 h j m := by simp [assemble]

theorem assemble_lt {f : D → D → Cell} (w : Towers f) {i l : D} (hl : i < l) (k h j m : D) :
    assemble w (i,j) (h,k) (l,m) = ((w k).2 ⟨(i,l),hl⟩).1 h j m := by simp [assemble,hl]

theorem assemble_gt {f : D → D → Cell} (w : Towers f) {i l : D} (hl : l < i) (k h j m : D) :
    assemble w (i,j) (h,k) (l,m) = ((w k).2 ⟨(l,i),hl⟩).1 h m j := by simp [assemble,hl,hl.asymm]

theorem assemble_mem {f : D → D → Cell} (w : Towers f) : assemble w ∈ prolongA (gridPlane f) := by
  constructor
  · rintro ⟨l,m⟩ i k
    rcases lt_trichotomy i l with il | rfl | li
    · simpa only [assemble_lt w il] using (((w k).2 ⟨(i,l),il⟩).2.1 m)
    · simpa only [assemble_same] using (((w k).1 i).1.2.1 m)
    · simpa only [assemble_gt w li] using (((w k).2 ⟨(l,i),li⟩).2.2 m)
  · rintro ⟨i,j⟩ ⟨h,k⟩ ⟨l,m⟩
    rcases lt_trichotomy i l with il | rfl | li
    · rw [assemble_lt w il,assemble_gt w il]
    · rw [assemble_same,assemble_same]
      exact ((w k).1 i).2 h j m
    · rw [assemble_gt w li,assemble_lt w li]

def gridEquiv (f : D → D → Cell) : prolongA (gridPlane f) ≃ₗ[ℂ] Towers f where
  toFun := splitGrid
  invFun w := ⟨assemble w, assemble_mem w⟩
  left_inv x := by
    apply Subtype.ext
    funext ⟨i,j⟩ ⟨h,k⟩ ⟨l,m⟩
    change assemble _ _ _ _ = _
    rcases lt_trichotomy i l with il | rfl | li
    · rw [assemble_lt _ il]
      rfl
    · rw [assemble_same]
      rfl
    · rw [assemble_gt _ li]
      exact x.2.2 (l,m) (h,k) (i,j)
  right_inv w := by
    funext k
    apply Prod.ext
    · funext i
      apply Subtype.ext
      apply Subtype.ext
      exact funext fun h => funext fun j => funext fun m => assemble_same w i k h j m
    · funext v
      apply Subtype.ext
      exact funext fun h => funext fun j => funext fun m => assemble_lt w v.2 k h j m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flipped (f : D → D → Cell) (i k : D) := trans (f k i)

theorem flipped_plane (f : D → D → Cell) (x : P) :
    (fun p q : I => x q.swap p.swap) ∈ gridPlane (flipped f) ↔ x ∈ gridPlane f := by
  constructor
  · intro h i k
    exact (member_trans (f i k) (fun r c => x (i,c) (r,k))).mp (h k i)
  · intro h i k
    exact (member_trans (f k i) (fun r c => x (k,c) (r,i))).mpr (h k i)

def flipT (x : T) : T := fun p q r => x q.swap p.swap r.swap

theorem flipped_prolong (f : D → D → Cell) (x : T) :
    flipT x ∈ prolongA (gridPlane (flipped f)) ↔ x ∈ prolongB (gridPlane f) := by
  constructor
  · rintro ⟨h,s⟩
    exact ⟨fun r => (flipped_plane f _).mp (h r.swap), fun p q r => s q.swap p.swap r.swap⟩
  · rintro ⟨h,s⟩
    exact ⟨fun r => (flipped_plane f _).mpr (h r.swap), fun p q r => s q.swap p.swap r.swap⟩

def transposeEquiv (f : D → D → Cell) :
    prolongB (gridPlane f) ≃ₗ[ℂ] prolongA (gridPlane (flipped f)) where
  toFun u := ⟨flipT u.1, (flipped_prolong f _).mpr u.2⟩
  invFun u := ⟨flipT u.1, (flipped_prolong f _).mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BR.SC

end

section

namespace BR.SC

local instance (p q : Cell) (t : D) : AddCommGroup (L p q t) := (L p q t).addCommGroup
local instance (p q : Cell) (t : D) : AddCommGroup (matched p q t) := (matched p q t).addCommGroup
local instance (p q : Cell) : AddCommGroup (block p q) := (block p q).addCommGroup
local instance (p : Cell) : AddCommGroup (same p) := (same p).addCommGroup

theorem dimProd (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
    [Module.Finite ℂ M] [Module.Finite ℂ N] :
    Module.finrank ℂ (M × N) = Module.finrank ℂ M + Module.finrank ℂ N :=
  Module.finrank_prod

theorem dimPi {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module.Finite ℂ (M i)] :
    Module.finrank ℂ ((i : ι) → M i) = ∑ i, Module.finrank ℂ (M i) :=
  Module.finrank_pi_fintype ℂ

theorem ell_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) (t : D) :
    Module.finrank ℂ (L x y t) = ell r p q t := by
  let J := absent y.root t
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := x.diag) (V₂ := J → ℂ)
    (restriction x.diag J)
  rw [hp.proj,hp.dimension] at h
  change rankOn p J + Module.finrank ℂ (L x y t) = _ at h
  have he : J = absent (root r q) t := congrArg (fun z => absent z t) hq.roots
  unfold ell
  rw [← he]
  omega

theorem active_iff {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) (t : D) :
    active r p q t = true ↔ evalCut x.diag (absent y.root t) t ≠ 0 := by
  have e := gain_iff (S := x.diag) (absent y.root t) t
  rw [hp.proj,hp.proj] at e
  simpa only [active,hq.roots,decide_eq_true_eq] using e

theorem matched_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x)
    (hq : Law r q y) (t : D) :
    Module.finrank ℂ (matched x y t) = ell r p q t + ell r q p t -
      (if active r p q t || active r q p t then 1 else 0) := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := L x y t × L y x t) (V₂ := ℂ)
    (diff x y t)
  rw [scalar_range_dim (M := L x y t × L y x t) (diff x y t), dimProd (L x y t) (L y x t),
    ell_dim hp hq,ell_dim hq hp] at h
  change _ + Module.finrank ℂ (matched x y t) = _ at h
  have ha := active_iff hp hq t
  have hb := active_iff hq hp t
  have hd : diff x y t = 0 ↔ (active r p q t || active r q p t) = false := by
    rw [diff_eq_zero_iff]
    cases h1 : active r p q t <;> cases h2 : active r q p t <;> simp_all
  by_cases hz : diff x y t = 0
  · rw [if_pos hz] at h
    rw [hd.mp hz]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
    omega
  · rw [if_neg hz] at h
    have ht : (active r p q t || active r q p t) = true := by
      cases e : (active r p q t || active r q p t) <;> first | rfl | exact (hz (hd.mpr e)).elim
    rw [ht]
    simp only [↓reduceIte]
    omega

theorem sorted_card : ∀ s : Finset D, Fintype.card (Sorted s) = (s.card+1).choose 2 := by decide

theorem same_dim {r : Bool} {p : Code} {x : Cell} (hp : Law r p x) :
    Module.finrank ℂ (same x) = H r p := by
  rw [(sameEquiv x).finrank_eq, dimProd ((h : D) → Sorted (rowSet x.root h) → ℂ) ((t : D) → L x x t)]
  unfold H
  congr 1
  · rw [dimPi]
    apply Finset.sum_congr rfl
    intro h _
    rw [Module.finrank_pi,sorted_card,hp.roots]
  · rw [dimPi]
    exact Finset.sum_congr rfl fun t _ => ell_dim hp hp t

theorem block_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) :
    Module.finrank ℂ (block x y) = cross r p q := by
  rw [(blockEquiv x y).finrank_eq, dimProd (Free x y) ((t : D) → matched x y t)]
  unfold cross
  congr 1
  · rw [dimPi]
    apply Finset.sum_congr rfl
    intro h _
    rw [dimPi]
    simp [hp.roots,hq.roots]
  · rw [dimPi]
    exact Finset.sum_congr rfl fun t _ => matched_dim hp hq t

theorem grid_dim {r : Bool} (g : D → D → Code) (f : D → D → Cell)
    (hf : ∀ i k, Law r (g i k) (f i k)) :
    Module.finrank ℂ (prolongA (gridPlane f)) =
      ∑ k, ((∑ i, H r (g i k)) + ∑ p : Outer, cross r (g p.1.1 k) (g p.1.2 k)) := by
  rw [(gridEquiv f).finrank_eq,dimPi (fun k : D =>
    ((i : D) → same (f i k)) × ((p : Outer) → block (f p.1.1 k) (f p.1.2 k)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [dimProd ((i : D) → same (f i k)) ((p : Outer) → block (f p.1.1 k) (f p.1.2 k)),
    dimPi (fun i : D => ↥(same (f i k))),dimPi (fun p : Outer => ↥(block (f p.1.1 k) (f p.1.2 k)))]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => same_dim (hf i k)
  · exact Finset.sum_congr rfl fun p _ => block_dim (hf p.1.1 k) (hf p.1.2 k)

theorem finrank_prolongA (g : D → D → Code) (a b : D → D → ℂ)
    (v : ∀ i k, Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (prolongA (gridPlane (fun i k => codeCell (g i k) (a i k) (b i k)))) = countA g :=
  grid_dim (r := false) g _ (fun i k => codeLaw false _ _ _ (v i k))

theorem finrank_prolongB (g : D → D → Code) (a b : D → D → ℂ)
    (v : ∀ i k, Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (prolongB (gridPlane (fun i k => codeCell (g i k) (a i k) (b i k)))) = countB g := by
  rw [(transposeEquiv _).finrank_eq]
  exact grid_dim (r := true) (fun k i => g i k) _ (fun k i => codeLaw true _ _ _ (v i k))

end BR.SC

end

section

namespace BR.Wedge

theorem finrank_kerA (g : D → D → SC.Code) (a b : D → D → ℂ)
    (hv : ∀ i k, SC.Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (LinearMap.ker (mapA (SC.gridPlane (fun i k =>
      SC.codeCell (g i k) (a i k) (b i k))))) = SC.countA g :=
  (kerEquivA _).finrank_eq.trans (SC.finrank_prolongA g a b hv)

theorem finrank_kerB (g : D → D → SC.Code) (a b : D → D → ℂ)
    (hv : ∀ i k, SC.Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (LinearMap.ker (mapB (SC.gridPlane (fun i k =>
      SC.codeCell (g i k) (a i k) (b i k))))) = SC.countB g :=
  (kerEquivB _).finrank_eq.trans (SC.finrank_prolongB g a b hv)

end BR.Wedge

end

section

namespace BR.FG

def packRow (r : Fin 3 → Cell) : Row := (r 0, r 1, r 2)

def pack (g : Grid) : Board := (packRow (g 0), packRow (g 1), packRow (g 2))

theorem unpack (g : Grid) : asGrid (pack g) = g := by
  funext i s
  fin_cases i <;> fin_cases s <;> rfl

def weight (r : Row) : Nat := size r.1 + size r.2.1 + size r.2.2

def north (v u : Row) : Bool := fits v.1 u.1 && fits v.2.1 u.2.1 && fits v.2.2 u.2.2

def rows : List Row := (List.finRange 17).flatMap fun x =>
  ((List.finRange 17).filter (fun y => fits y x && size x + size y ≤ 7)).flatMap fun y =>
    ((List.finRange 17).filter (fun z => fits z y && size x + size y + size z ≤ 7)).map
      fun z => (x,y,z)

def cellWeight : Nat → List Cell
  | 0 => [0]
  | 1 => [1]
  | 2 => [2,4]
  | 3 => [3,5,6]
  | 4 => [7,14,15,16]
  | 5 => [8,9,11]
  | 6 => [10,12]
  | 7 => [13]
  | _ => []

def within (n : Nat) : List Cell :=
  if n = 0 then [0] else if n = 1 then [0,1] else (List.finRange 17).filter fun c => size c ≤ n

def rowsOf (n : Nat) : List Row := (within n).flatMap fun x =>
  ((within (n-size x)).filter (fits · x)).flatMap fun y =>
    ((cellWeight (n-size x-size y)).filter (fits · y)).map fun z => (x,y,z)

def boards : List Board := rows.flatMap fun u =>
  (List.range (8-weight u)).flatMap fun m =>
    ((rowsOf m).filter (north · u)).flatMap fun v =>
      ((rowsOf (7-weight u-m)).filter (north · v)).map fun w => (u,v,w)

private theorem row_mem {x y z : Cell} (hxy : fits y x = true) (hyz : fits z y = true)
    (hw : size x + size y + size z ≤ 7) : (x,y,z) ∈ rows := by
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_flatMap.mpr ⟨y,
    List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hxy]; omega⟩,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_finRange z, by simp [hyz, hw]⟩, rfl⟩⟩⟩

private theorem mem_within (c : Cell) (n : Nat) (h : size c ≤ n) : c ∈ within n := by
  have h₀ : ∀ x : Cell, size x ≤ 0 → x ∈ ([0] : List Cell) := by decide +kernel
  have h₁ : ∀ x : Cell, size x ≤ 1 → x ∈ ([0,1] : List Cell) := by decide +kernel
  unfold within
  split_ifs with ha hb
  · exact h₀ c (ha ▸ h)
  · exact h₁ c (hb ▸ h)
  · exact List.mem_filter.mpr ⟨List.mem_finRange c, by simpa using h⟩

private theorem exact_row {x y z : Cell} (hxy : fits y x = true) (hyz : fits z y = true) :
    (x,y,z) ∈ rowsOf (size x + size y + size z) := by
  have hz : ∀ c : Cell, c ∈ cellWeight (size c) := by decide +kernel
  have hr : size x + size y + size z - size x - size y = size z := by omega
  have hm : z ∈ cellWeight (size x + size y + size z - size x - size y) := hr.symm ▸ hz z
  exact List.mem_flatMap.mpr ⟨x, mem_within _ _ (by omega), List.mem_flatMap.mpr ⟨y,
    List.mem_filter.mpr ⟨mem_within _ _ (by omega), hxy⟩,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hm, hyz⟩, rfl⟩⟩⟩

theorem covered (g : Grid) (hg : Admissible g) : pack g ∈ boards := by
  let u := packRow (g 0)
  let v := packRow (g 1)
  let w := packRow (g 2)
  have sum7 : weight u + weight v + weight w = 7 := by
    simpa [u,v,w,weight,packRow,Fin.sum_univ_three] using hg.1
  have hr (i : Fin 3) : packRow (g i) ∈ rowsOf (weight (packRow (g i))) :=
    exact_row (hg.2.2 i 0) (hg.2.2 i 1)
  have hn (i : Fin 2) : north (packRow (g i.succ)) (packRow (g i.castSucc)) = true := by
    simp [north, packRow, hg.2.1 i]
  have hu : u ∈ rows := row_mem (hg.2.2 0 0) (hg.2.2 0 1) (by change weight u ≤ 7; omega)
  have hw : 7 - weight u - weight v = weight w := by omega
  exact List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr
    ⟨weight v, List.mem_range.mpr (by omega), List.mem_flatMap.mpr
      ⟨v, List.mem_filter.mpr ⟨hr 1, hn 0⟩,
    List.mem_map.mpr ⟨w, List.mem_filter.mpr
      ⟨hw.symm ▸ hr 2, hn 1⟩, rfl⟩⟩⟩⟩

def eraseCell (c : Cell) : Cell := ⟨(base c).val, by have h := (base c).isLt; omega⟩

def eraseRow (r : Row) : Row := (eraseCell r.1,eraseCell r.2.1,eraseCell r.2.2)

def erase (b : Board) : Board := (eraseRow b.1,eraseRow b.2.1,eraseRow b.2.2)

def profiles : List Board := (boards.map erase).eraseDups

theorem profile_covered (g : Grid) (hg : Admissible g) : erase (pack g) ∈ profiles := by
  simpa [profiles] using List.mem_map.mpr ⟨pack g, covered g hg, rfl⟩

def candidates : List Board := (List.finRange 8).map candidateBoard

def passes (b : Board) : Bool := 16 ≤ total false (asGrid b) && 16 ≤ total true (asGrid b)

end BR.FG

end

section

namespace BR.FG

private def localWord (tr : Bool) (c : Cell) : Nat :=
  let w : Nat × Nat := match c.val with
    | 0 => (0,0)
    | 1 => (0x800000020,0x800000020)
    | 2 => (0x1800001040,0x1800000c20)
    | 3 => (0x3000049860,0x2000029041)
    | 4 => (0x1800300020,0x1800400040)
    | 5 => (0x200a400041,0x3012600060)
    | 6 => (0x2980401040,0x2980401040)
    | 7 | 16 => (0x39c0501460,0x39c0501460)
    | 8 => (0x5000601c81,0x5000701881)
    | 9 => (0x5000601460,0x4800601460)
    | 10 => (0x6800000081,0x60000000a2)
    | 11 => (0x4800501860,0x5000501860)
    | 12 => (0x60000000a2,0x6800000081)
    | 13 => (0x7800000002,0x7800000002)
    | 14 => (0x39cc501461,0x4212601460)
    | _ => (0x4200549860,0x39c0531461)
  if tr then w.2 else w.1

private def digit (tr : Bool) (c : Cell) (i : Nat) : Nat := (localWord tr c >>> (5*i)) % 32

private def coexist (c d : Cell) : Bool := fits d c && size c + size d ≤ 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem digits_ok : (∀ (tr : Bool) (p : Cell), digit tr p 7 = H tr p) ∧
    ∀ (tr : Bool) (p q : Cell), coexist p q = true → digit tr p q.val = D tr p q := by
  decide +kernel

private def pairDigit (tr : Bool) (p q : Cell) : Nat :=
  if coexist p q then digit tr p q.val else D tr p q

private theorem pairDigit_eq (tr : Bool) (p q : Cell) : pairDigit tr p q = D tr p q := by
  unfold pairDigit
  split
  · exact digits_ok.2 _ _ _ ‹_›
  · rfl

private def lineDigits (tr : Bool) (p q r : Cell) : Nat :=
  digit tr p 7 + digit tr q 7 + digit tr r 7 + pairDigit tr p q + pairDigit tr p r + pairDigit tr q r

private def boardTotal (tr : Bool) (b : Board) : Nat :=
  let g := asGrid b
  let L := fun u => if tr then lineDigits tr (g u 0) (g u 1) (g u 2)
                          else lineDigits tr (g 0 u) (g 1 u) (g 2 u)
  L 0 + L 1 + L 2

private theorem boardTotal_eq (tr : Bool) (b : Board) : boardTotal tr b = total tr (asGrid b) := by
  simp only [boardTotal, total, Fin.sum_univ_three, lineDigits, lineTotal, digits_ok.1, pairDigit_eq]

private def boardPass (b : Board) : Bool := 16 ≤ boardTotal false b && 16 ≤ boardTotal true b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem passed_boards : boards.filter boardPass = candidates := by decide +kernel

theorem filter_eq : boards.filter passes = candidates := by
  calc
    _ = boards.filter boardPass := List.filter_congr fun b _ => by
      unfold passes boardPass
      rw [boardTotal_eq,boardTotal_eq]
    _ = _ := passed_boards

theorem classify (g : Grid) (hg : Admissible g)
    (ha : 16 ≤ total false g) (hb : 16 ≤ total true g) : ∃ f : Fin 8, g = candidate f := by
  have passed : passes (pack g) = true := by simp [passes, unpack, ha, hb]
  have hm := List.mem_filter.mpr ⟨covered g hg, passed⟩
  rw [filter_eq] at hm
  obtain ⟨f, _, hf⟩ := List.mem_map.mp hm
  exact ⟨f, (unpack g).symm.trans (congrArg asGrid hf.symm)⟩

theorem physical_flags (f : Fin 8) (i k : Fin 3) :
    flags (candidate f i k.rev) = BR.flags f i k := by
  rw [candidate_flags, show k.rev.val = 2 - k.val by fin_cases k <;> rfl]
  rfl

theorem classify_flags (g : Grid) (hg : Admissible g)
    (ha : 16 ≤ total false g) (hb : 16 ≤ total true g) :
    ∃ f : Fin 8, g = candidate f ∧ ∀ i k : Fin 3, flags (g i k.rev) = BR.flags f i k := by
  obtain ⟨f, rfl⟩ := classify g hg ha hb
  exact ⟨f, rfl, physical_flags f⟩

end BR.FG

end

section

noncomputable section
open scoped BigOperators
namespace BR.Grid

abbrev M := D → D → ℂ
abbrev Cart := ℂ × ℂ

def block (i k : D) (x : P) : M := fun h j => x (i,j) (h,k)

def put (i k : D) (m : M) : P := fun p q =>
  if p.1 = i then if q.2 = k then m q.1 p.2 else 0 else 0

def putL (i k : D) : M →ₗ[ℂ] P where
  toFun := put i k
  map_add' x y := by
    funext p q
    by_cases h : p.1 = i <;> by_cases h' : q.2 = k <;> simp [put,h,h']
  map_smul' t x := by
    funext p q
    by_cases h : p.1 = i <;> by_cases h' : q.2 = k <;> simp [put,h,h']

def cell (E : Plane) (i k : D) : Submodule ℂ M := E.comap (putL i k)

def scaleU (u : D) (t : ℂ) (x : P) : P :=
  fun p q => (if p.1 = u then t else 1) * x p q

def scaleW (u : D) (t : ℂ) (x : P) : P :=
  fun p q => (if q.2 = u then t⁻¹ else 1) * x p q

def midScale (u : D) (t : ℂ) (m : M) : M := fun h j =>
  (if h = u then t else 1) * (if j = u then t⁻¹ else 1) * m h j

def scaleV (u : D) (t : ℂ) (x : P) : P :=
  fun p q => midScale u t (block p.1 q.2 x) q.1 p.2

def shearU (a b : D) (t : ℂ) (x : P) : P := fun p q =>
  x p q + if p.1 = a then t * x (b,p.2) q else 0

def shearW (a b : D) (t : ℂ) (x : P) : P := fun p q =>
  x p q - if q.2 = b then t * x p (q.1,a) else 0

def ad (a b : D) (m : M) : M := fun h j =>
  (if h = a then m b j else 0) - (if j = b then m h a else 0)

def midShear (a b : D) (t : ℂ) (m : M) : M := fun h j =>
  m h j + t * ad a b m h j - t^2 * (if h = a ∧ j = b then m b a else 0)

def shearV (a b : D) (t : ℂ) (x : P) : P :=
  fun p q => midShear a b t (block p.1 q.2 x) q.1 p.2

structure Fixed (E : Plane) : Prop where
  torU : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleU u t x ∈ E
  torV : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleV u t x ∈ E
  torW : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleW u t x ∈ E
  uniU : ∀ a b, a < b → ∀ t x, x ∈ E → shearU a b t x ∈ E
  uniV : ∀ a b, a < b → ∀ t x, x ∈ E → shearV a b t x ∈ E
  uniW : ∀ a b, a < b → ∀ t x, x ∈ E → shearW a b t x ∈ E

theorem block_mem {E : Plane} (f : Fixed E) {x : P} (hx : x ∈ E) (i k : D) :
    block i k x ∈ cell E i k := by
  let y := scaleU i 2 x - x
  have hy : y ∈ E := E.sub_mem (f.torU i 2 (by norm_num) x hx) hx
  change put i k (block i k x) ∈ E
  convert E.sub_mem (f.torW k (2:ℂ)⁻¹ (by norm_num) y hy) hy using 1
  funext ⟨l,j⟩ ⟨h,n⟩
  by_cases hi : l = i <;> by_cases hk : n = k <;>
    simp [put,block,y,scaleU,scaleW,hi,hk,Pi.sub_apply]
  all_goals ring

theorem mem_of_blocks {E : Plane} {x : P} (h : ∀ i k, block i k x ∈ cell E i k) : x ∈ E := by
  have he : (∑ i, ∑ k, put i k (block i k x)) ∈ E :=
    E.sum_mem fun i _ => E.sum_mem fun k _ => h i k
  convert he using 1
  funext ⟨i,j⟩ ⟨h,k⟩
  simp [Finset.sum_apply,put,block,Finset.sum_ite_irrel]

theorem mem_iff_blocks {E : Plane} (f : Fixed E) (x : P) :
    x ∈ E ↔ ∀ i k, block i k x ∈ cell E i k :=
  ⟨fun hx => block_mem f hx, mem_of_blocks⟩

def cellsEquiv {E : Plane} (f : Fixed E) : E ≃ₗ[ℂ] ((p : I) → cell E p.1 p.2) where
  toFun x p := ⟨block p.1 p.2 x.val, block_mem f x.property p.1 p.2⟩
  invFun v := ⟨fun p q => (v (p.1,q.2)).val q.1 p.2, mem_of_blocks fun i k => (v (i,k)).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cell_row_le {E : Plane} (f : Fixed E) {a b : D} (hab : a < b) (k : D) :
    cell E b k ≤ cell E a k := by
  intro m hm
  change put a k m ∈ E
  convert E.sub_mem (f.uniU a b hab 1 (put b k m) hm) hm using 1
  funext p q
  by_cases hp : p.1 = a <;> by_cases hq : q.2 = k <;>
    simp [shearU,putL,put,hp,hq,hab.ne,Pi.sub_apply]

theorem cell_col_le {E : Plane} (f : Fixed E) {a b : D} (hab : a < b) (i : D) :
    cell E i a ≤ cell E i b := by
  intro m hm
  change put i b m ∈ E
  convert E.sub_mem hm (f.uniW a b hab 1 (put i a m) hm) using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = b <;>
    simp [shearW,putL,put,hp,hq,hab.ne',Pi.sub_apply]

theorem midScale_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    (u : D) (t : ℂ) (ht : t ≠ 0) : midScale u t m ∈ cell E i k := by
  change put i k (midScale u t m) ∈ E
  convert f.torV u t ht (put i k m) hm using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,scaleV,midScale,block,hp,hq]

theorem midShear_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {a b : D} (hab : a < b) (t : ℂ) : midShear a b t m ∈ cell E i k := by
  change put i k (midShear a b t m) ∈ E
  convert f.uniV a b hab t (put i k m) hm using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,shearV,midShear,ad,block,hp,hq]

theorem ad_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {a b : D} (hab : a < b) : ad a b m ∈ cell E i k := by
  convert (cell E i k).smul_mem (2:ℂ)⁻¹
    ((cell E i k).sub_mem (midShear_mem f hm hab 1) (midShear_mem f hm hab (-1))) using 1
  funext h j
  simp [midShear,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def unitM (u v : D) : M := fun h j => if h = u ∧ j = v then 1 else 0

theorem root_part_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {u v : D} (huv : u ≠ v) : m u v • unitM u v ∈ cell E i k := by
  let c := cell E i k
  let y : M := fun h j => if h = u ∧ j ≠ u then m h j else 0
  have hy : y ∈ c := by
    convert c.smul_mem (2/3:ℂ) (c.add_mem
      (c.smul_mem (2:ℂ) (c.sub_mem (midScale_mem f hm u 2 (by norm_num)) hm))
      (c.sub_mem (midScale_mem f hm u (2:ℂ)⁻¹ (by norm_num)) hm)) using 1
    funext h j
    by_cases hh : h = u <;> by_cases hj : j = u <;>
      simp [y,midScale,hh,hj,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring
  convert c.sub_mem (midScale_mem f hy v (2:ℂ)⁻¹ (by norm_num)) hy using 1
  funext h j
  by_cases hh : h = u <;> by_cases hj : j = v <;> by_cases hj' : j = u <;>
    simp_all [y,midScale,unitM,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  all_goals ring

def loc : Fin 6 → I := ![(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def idx : D → D → Fin 6 := ![![0,0,1],![2,0,3],![4,5,0]]
def root (r : Fin 6) : M := unitM (loc r).1 (loc r).2

theorem loc_ne : ∀ r : Fin 6, (loc r).1 ≠ (loc r).2 := by decide
theorem idx_loc : ∀ r : Fin 6, idx (loc r).1 (loc r).2 = r := by decide
theorem loc_idx : ∀ h j : D, h ≠ j → loc (idx h j) = (h,j) := by decide

theorem root_required {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    (r : Fin 6) (h : m (loc r).1 (loc r).2 ≠ 0) : root r ∈ cell E i k := by
  have ht := (cell E i k).smul_mem (m (loc r).1 (loc r).2)⁻¹ (root_part_mem f hm (loc_ne r))
  simpa [root,smul_smul,h] using ht

end BR.Grid

end

section

noncomputable section
open scoped BigOperators
namespace BR.Grid

def oneM : M := fun h j => if h = j then 1 else 0
def valH (v : Cart) (j : D) : ℂ := if j = 0 then v.1 else if j = 1 then v.2-v.1 else -v.2
def cartM (v : Cart) : M := fun h j => if h = j then valH v h else 0

def cartL : Cart →ₗ[ℂ] M where
  toFun := cartM
  map_add' x y := by
    funext h j
    by_cases q : h = j <;> simp [cartM,q,valH]
    split_ifs <;> ring
  map_smul' t x := by
    funext h j
    by_cases q : h = j <;> simp [cartM,q,valH,smul_eq_mul]
    split_ifs <;> ring

def cartSpace (c : Submodule ℂ M) : Submodule ℂ Cart := c.comap cartL
def mean (m : M) : ℂ := (m 0 0 + m 1 1 + m 2 2)/3
def coeffs (m : M) : Cart := (m 0 0 - mean m, mean m - m 2 2)
def entries (m : M) (r : Fin 6) : ℂ := m (loc r).1 (loc r).2
def rootSum (m : M) : M := ∑ r, entries m r • root r

theorem expand (m : M) : m = mean m • oneM + cartM (coeffs m) + rootSum m := by
  funext h j
  fin_cases h <;> fin_cases j <;>
    simp +decide [mean,coeffs,cartM,valH,oneM,rootSum,entries,root,loc,unitM,
      Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul]
  all_goals first | rfl | ring

theorem one_mem {E : Plane} (s : ∀ i k, slice i k ∈ E) (i k : D) : oneM ∈ cell E i k := by
  change put i k oneM ∈ E
  convert s i k using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,oneM,slice,hp,hq,eq_comm]

theorem local_iff {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) (m : M) :
    m ∈ cell E i k ↔ coeffs m ∈ cartSpace (cell E i k) ∧
      ∀ r, root r ∉ cell E i k → entries m r = 0 := by
  let c := cell E i k
  constructor
  · intro hm
    have hr : rootSum m ∈ c := c.sum_mem fun r _ => root_part_mem f hm (loc_ne r)
    have hd : cartM (coeffs m) = m - rootSum m - mean m • oneM := by
      apply eq_sub_of_add_eq
      apply eq_sub_of_add_eq
      rw [add_comm (cartM _)]
      exact (expand m).symm
    refine ⟨?_,fun r h => Classical.byContradiction fun hn => h (root_required f hm r hn)⟩
    change cartM (coeffs m) ∈ c
    rw [hd]
    exact c.sub_mem (c.sub_mem hm hr) (c.smul_mem _ (one_mem s _ _))
  · rintro ⟨hd,hz⟩
    have hr : rootSum m ∈ c := by
      apply c.sum_mem
      intro r _
      by_cases h : root r ∈ c
      · exact c.smul_mem _ h
      · simp [hz r h]
    rw [expand m]
    exact c.add_mem (c.add_mem (c.smul_mem _ (one_mem s _ _)) hd) hr

def synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : M :=
  fun h j => if h = j then t + valH v h else w (idx h j)

theorem mean_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : mean (synth t v w) = t := by
  simp +decide [mean,synth,valH]
  ring

theorem coeffs_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : coeffs (synth t v w) = v := by
  apply Prod.ext <;> simp [coeffs,mean_synth,synth,valH]

theorem entries_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) (r : Fin 6) :
    entries (synth t v w) r = w r := by simp [entries,synth,loc_ne,idx_loc]

theorem synth_extract (m : M) : synth (mean m) (coeffs m) (entries m) = m := by
  funext h j
  fin_cases h <;> fin_cases j <;> simp +decide [synth,mean,coeffs,entries,idx,loc,valH]
  all_goals first | rfl | ring

abbrev Roots (c : Submodule ℂ M) := {r : Fin 6 // root r ∈ c}

def fill (c : Submodule ℂ M) (w : Roots c → ℂ) (r : Fin 6) : ℂ := by
  classical
  exact if h : root r ∈ c then w ⟨r,h⟩ else 0

def fiberEquiv {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    (cell E i k) ≃ₗ[ℂ] ℂ × cartSpace (cell E i k) × (Roots (cell E i k) → ℂ) where
  toFun x := (mean x, ⟨coeffs x, ((local_iff f s i k x).mp x.property).1⟩,
    fun r => entries x r.val)
  invFun z := ⟨synth z.1 z.2.1 (fill _ z.2.2), by
    apply (local_iff f s i k _).mpr
    refine ⟨by rw [coeffs_synth]; exact z.2.1.property, ?_⟩
    intro r hr
    simp [entries_synth,fill,hr]⟩
  left_inv x := by
    apply Subtype.ext
    change synth (mean x) (coeffs x) (fill _ (fun r => entries x r.val)) = x.val
    refine Eq.trans (congrArg (synth (mean x) (coeffs x)) ?_) (synth_extract x.val)
    funext r
    by_cases hr : root r ∈ cell E i k
    · simp [fill,hr]
    · simp [fill,hr,((local_iff f s i k x).mp x.property).2 r hr]
  right_inv z := by
    apply Prod.ext
    · exact mean_synth z.1 z.2.1 (fill (cell E i k) z.2.2)
    · apply Prod.ext
      · exact Subtype.ext (coeffs_synth z.1 z.2.1 (fill (cell E i k) z.2.2))
      · funext r
        exact (entries_synth z.1 z.2.1 (fill (cell E i k) z.2.2) r.val).trans (by simp [fill,r.property])
  map_add' x y := by
    apply Prod.ext
    · change mean (x.val + y.val) = mean x + mean y
      simp [mean]; ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> simp [coeffs,mean] <;> ring
      · rfl
  map_smul' t x := by
    apply Prod.ext
    · change mean (t • x.val) = t * mean x
      simp [mean,smul_eq_mul]; ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> simp [coeffs,mean,smul_eq_mul] <;> ring
      · rfl

def extraDim (c : Submodule ℂ M) : ℕ := Module.finrank ℂ (cartSpace c) + Nat.card (Roots c)

theorem cell_finrank {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    Module.finrank ℂ (cell E i k) = 1 + extraDim (cell E i k) := by
  classical
  rw [(fiberEquiv f s i k).finrank_eq]
  simp [extraDim,Module.finrank_prod,Nat.card_eq_fintype_card]

theorem sum_seven {E : Plane} (f : Fixed E) (g : GoodPair E) :
    ∑ i, ∑ k, extraDim (cell E i k) = 7 := by
  have hd := (cellsEquiv f).finrank_eq
  rw [g.1,Module.finrank_pi_fintype,Fintype.sum_prod_type] at hd
  simp only [cell_finrank f g.2.1,Finset.sum_add_distrib] at hd
  simp at hd
  omega

theorem extra_le_seven {E : Plane} (f : Fixed E) (g : GoodPair E) (i k : D) :
    extraDim (cell E i k) ≤ 7 := by
  rw [← sum_seven f g]
  calc
    _ ≤ ∑ t, extraDim (cell E i t) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ _ := Finset.single_le_sum (f := fun u => ∑ t, extraDim (cell E u t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end BR.Grid

end

section

noncomputable section
open scoped BigOperators
namespace BR.Grid

def support (c : Submodule ℂ M) : Finset (Fin 6) := by
  classical
  exact Finset.univ.filter fun r => root r ∈ c

@[simp] theorem mem_support {c : Submodule ℂ M} {r : Fin 6} : r ∈ support c ↔ root r ∈ c := by
  classical
  simp [support]

theorem extra_eq (c : Submodule ℂ M) : extraDim c = Module.finrank ℂ (cartSpace c) + (support c).card := by
  classical
  simp [extraDim,support,Nat.card_eq_fintype_card,Fintype.card_subtype]

structure SimpleRules (c : Submodule ℂ M) : Prop where
  r01 : root 0 ∈ c → root 1 ∈ c
  r12 : root 3 ∈ c → root 1 ∈ c
  r20l : root 4 ∈ c → root 2 ∈ c
  r20r : root 4 ∈ c → root 5 ∈ c
  r10 : root 2 ∈ c → (1,0) ∈ cartSpace c
  r21 : root 5 ∈ c → (0,1) ∈ cartSpace c
  miss01 : root 0 ∉ c → ∀ v ∈ cartSpace c, v.2 = 2*v.1
  miss12 : root 3 ∉ c → ∀ v ∈ cartSpace c, v.1 = 2*v.2

theorem simpleRules {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    SimpleRules (cell E i k) := by
  let c := cell E i k
  constructor
  · intro hr
    convert c.neg_mem (ad_mem f hr (show (1:D) < 2 by decide)) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,loc,unitM]
  · intro hr
    convert ad_mem f hr (show (0:D) < 1 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM]
  · intro hr
    convert ad_mem f hr (show (1:D) < 2 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM]
  · intro hr
    convert c.neg_mem (ad_mem f hr (show (0:D) < 1 by decide)) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,loc,unitM]
  · intro hr
    change cartM (1,0) ∈ c
    convert ad_mem f hr (show (0:D) < 1 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM,cartM,valH]
  · intro hr
    change cartM (0,1) ∈ c
    convert ad_mem f hr (show (1:D) < 2 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM,cartM,valH]
  · intro hr v hv
    change cartM v ∈ cell E i k at hv
    have hz := ((local_iff f s i k _).mp (ad_mem f hv (show (0:D) < 1 by decide))).2 0 hr
    simp +decide [ad,entries,cartM,valH] at hz
    linear_combination hz
  · intro hr v hv
    change cartM v ∈ cell E i k at hv
    have hz := ((local_iff f s i k _).mp (ad_mem f hv (show (1:D) < 2 by decide))).2 3 hr
    simp +decide [ad,entries,cartM,valH] at hz
    linear_combination hz

def dimension (V : Submodule ℂ Cart) : Fin 3 :=
  ⟨Module.finrank ℂ V, by
    have hd := V.finrank_le
    norm_num [Module.finrank_prod] at hd
    omega⟩

theorem top_of_dim_two {V : Submodule ℂ Cart} (hd : (dimension V).val = 2) : V = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℂ V = 2 at hd
  simpa [Module.finrank_prod] using hd

def param (V : Submodule ℂ Cart) : Cart := by
  classical
  exact if hd : Module.finrank ℂ V = 1 then ((finrank_eq_one_iff'.mp hd).choose : V).val else (1,0)

theorem param_nonzero {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) : param V ≠ 0 := by
  classical
  intro h
  simp only [param,dif_pos hd] at h
  apply (finrank_eq_one_iff'.mp hd).choose_spec.1
  apply Subtype.ext
  exact h.trans (by simp)

theorem param_mem {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) : param V ∈ V := by
  classical
  simp only [param,hd,dif_pos]
  exact (finrank_eq_one_iff'.mp hd).choose.property

theorem span_param {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) (v : Cart) :
    v ∈ V ↔ ∃ t : ℂ, t • param V = v := by
  constructor
  · intro hv
    obtain ⟨t,ht⟩ := (finrank_eq_one_iff'.mp hd).choose_spec.2 (⟨v,hv⟩ : V)
    exact ⟨t, by simpa [param,hd] using congrArg Subtype.val ht⟩
  · rintro ⟨t,rfl⟩
    exact V.smul_mem t (param_mem hd)

theorem axis_param {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) :
    ((1,0) ∈ V → (param V).2 = 0) ∧ ((0,1) ∈ V → (param V).1 = 0) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (span_param hd _).mp h
    have ha : t * (param V).1 = 1 := congrArg Prod.fst ht
    have hb : t * (param V).2 = 0 := congrArg Prod.snd ht
    exact (mul_eq_zero.mp hb).resolve_left (fun e => by simp [e] at ha)
  · intro h
    obtain ⟨t,ht⟩ := (span_param hd _).mp h
    have ha : t * (param V).1 = 0 := congrArg Prod.fst ht
    have hb : t * (param V).2 = 1 := congrArg Prod.snd ht
    exact (mul_eq_zero.mp ha).resolve_left (fun e => by simp [e] at hb)

def shade (p : Cart) := SC.stratumOf p.1 p.2

private theorem ne_first {p : Cart} (hn : p ≠ 0) (hb : p.2 = 0) : p.1 ≠ 0 :=
  fun ha => hn (Prod.ext ha hb)

private theorem ne_second {p : Cart} (hn : p ≠ 0) (ha : p.1 = 0) : p.2 ≠ 0 :=
  fun hb => hn (Prod.ext ha hb)

theorem shade_axis {p : Cart} (hn : p ≠ 0) (h : p.1 = 0 ∨ p.2 = 0) : shade p = 0 := by
  rcases h with ha | hb
  · simp [shade,SC.stratumOf,ha,ne_second hn ha]
  · simp [shade,SC.stratumOf,hb,ne_first hn hb]

theorem shade_01 {p : Cart} (h : p.2 = 2*p.1) : shade p = 1 := by simp [shade,SC.stratumOf,h]

theorem shade_12 {p : Cart} (hn : p ≠ 0) (h : p.1 = 2*p.2) : shade p = 2 := by
  have h' : p.2 ≠ 2*p.1 := by
    intro e
    apply hn
    apply Prod.ext
    · change p.1 = 0
      linear_combination (-1/3:ℂ)*h+(-2/3:ℂ)*e
    · change p.2 = 0
      linear_combination (-2/3:ℂ)*h+(-1/3:ℂ)*e
  unfold shade SC.stratumOf
  rw [if_neg h',if_pos h]

end BR.Grid

end

section

namespace BR.Grid

def DiscreteRules (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) : Prop :=
  d.val + R.card ≤ 7 ∧
  (0 ∈ R → 1 ∈ R) ∧ (3 ∈ R → 1 ∈ R) ∧
  (4 ∈ R → 2 ∈ R ∧ 5 ∈ R) ∧
  (2 ∈ R → d.val ≠ 0 ∧ (d.val = 1 → s = 0)) ∧
  (5 ∈ R → d.val ≠ 0 ∧ (d.val = 1 → s = 0)) ∧
  (2 ∈ R → 5 ∈ R → d.val = 2) ∧
  (0 ∉ R → d.val ≠ 2 ∧ (d.val = 1 → s = 1)) ∧
  (3 ∉ R → d.val ≠ 2 ∧ (d.val = 1 → s = 2))

def TableMatch (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) (q : FG.Cell) : Prop :=
  (∀ r : Fin 6, (FG.mask q).testBit r.val = true ↔ r ∈ R) ∧
  FG.diagDim q = d.val ∧ (d.val = 1 → FG.stratum q = s) ∧ FG.size q = d.val + R.card

instance rulesDec (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) : Decidable (DiscreteRules R d s) := by
  unfold DiscreteRules
  infer_instance

instance matchDec (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) (q : FG.Cell) :
    Decidable (TableMatch R d s q) := by
  unfold TableMatch
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem finite_table : ∀ (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4),
    DiscreteRules R d s → ∃ q : FG.Cell, TableMatch R d s q := by
  decide +kernel

theorem fits_of_rules : ∀ (a b : FG.Cell),
    (∀ r : Fin 6, (FG.mask a).testBit r.val = true → (FG.mask b).testBit r.val = true) →
    FG.diagDim a ≤ FG.diagDim b →
    (FG.diagDim a = 1 → FG.diagDim b = 1 → FG.stratum a = FG.stratum b) →
    FG.fits a b = true := by decide +kernel

end BR.Grid

end

section

noncomputable section
namespace BR.Grid

theorem discrete_rules {c : Submodule ℂ M} (u : SimpleRules c) (bound : extraDim c ≤ 7) :
    DiscreteRules (support c) (dimension (cartSpace c)) (shade (param (cartSpace c))) := by
  let V := cartSpace c
  have nonzero_dim {w : Cart} (hw : w ∈ V) (hn : w ≠ 0) : Module.finrank ℂ V ≠ 0 := by
    intro he
    exact hn (by simpa [Submodule.finrank_eq_zero.mp he] using hw)
  refine ⟨by simpa [dimension,extra_eq] using bound,
    fun h => mem_support.mpr (u.r01 (mem_support.mp h)),
    fun h => mem_support.mpr (u.r12 (mem_support.mp h)),
    fun h => ⟨mem_support.mpr (u.r20l (mem_support.mp h)), mem_support.mpr (u.r20r (mem_support.mp h))⟩,
    ?_,?_,?_,?_,?_⟩
  · intro h
    have hu : (1,0) ∈ V := u.r10 (mem_support.mp h)
    exact ⟨nonzero_dim hu (by simp), fun hd => shade_axis (param_nonzero hd) (.inr ((axis_param hd).1 hu))⟩
  · intro h
    have hu : (0,1) ∈ V := u.r21 (mem_support.mp h)
    exact ⟨nonzero_dim hu (by simp), fun hd => shade_axis (param_nonzero hd) (.inl ((axis_param hd).2 hu))⟩
  · intro hx hy
    have htop : V = ⊤ := by
      apply top_unique
      intro w _
      have he : w = w.1 • (1,0) + w.2 • ((0,1):Cart) := by ext <;> simp
      rw [he]
      exact V.add_mem (V.smul_mem _ (u.r10 (mem_support.mp hx))) (V.smul_mem _ (u.r21 (mem_support.mp hy)))
    change Module.finrank ℂ V = 2
    rw [htop,finrank_top,Module.finrank_prod,Module.finrank_self]
  · intro h
    have hu := u.miss01 (fun hr => h (mem_support.mpr hr))
    refine ⟨?_,fun hd => shade_01 (hu (param V) (param_mem hd))⟩
    intro hd
    have he := hu (1,0) (by rw [top_of_dim_two hd]; trivial)
    norm_num at he
  · intro h
    have hu := u.miss12 (fun hr => h (mem_support.mpr hr))
    refine ⟨?_,fun hd => shade_12 (param_nonzero hd) (hu (param V) (param_mem hd))⟩
    intro hd
    have he := hu (0,1) (by rw [top_of_dim_two hd]; trivial)
    norm_num at he

abbrev Matches (c : Submodule ℂ M) (q : FG.Cell) :=
  TableMatch (support c) (dimension (cartSpace c)) (shade (param (cartSpace c))) q

theorem exists_match {E : Plane} (f : Fixed E) (h : GoodPair E) (i k : D) :
    ∃ q : FG.Cell, Matches (cell E i k) q :=
  finite_table _ _ _ (discrete_rules (simpleRules f h.2.1 i k) (extra_le_seven f h i k))

theorem cart_mono {x y : Submodule ℂ M} (h : x ≤ y) : cartSpace x ≤ cartSpace y :=
  fun _ hv => h hv

theorem param_eq_of_le {x y : Submodule ℂ M} (h : x ≤ y)
    (hx : Module.finrank ℂ (cartSpace x) = 1) (hy : Module.finrank ℂ (cartSpace y) = 1) :
    param (cartSpace x) = param (cartSpace y) :=
  congrArg param (Submodule.eq_of_le_of_finrank_eq (cart_mono h) (hx.trans hy.symm))

theorem match_fits {x y : Submodule ℂ M} {a b : FG.Cell} (hx : Matches x a) (hy : Matches y b)
    (h : x ≤ y) : FG.fits a b = true := by
  apply fits_of_rules
  · intro r hr
    exact (hy.1 r).mpr (mem_support.mpr (h (mem_support.mp ((hx.1 r).mp hr))))
  · rw [hx.2.1,hy.2.1]
    exact Submodule.finrank_mono (cart_mono h)
  · intro h1 h2
    have h1' := hx.2.1.symm.trans h1
    have h2' := hy.2.1.symm.trans h2
    rw [hx.2.2.1 h1',hy.2.2.1 h2',param_eq_of_le h h1' h2']

theorem match_valid {c : Submodule ℂ M} {q : FG.Cell} (h : Matches c q) :
    SC.Valid (Match.code q) (param (cartSpace c)).1 (param (cartSpace c)).2 := by
  intro hd
  have h1 : (dimension (cartSpace c)).val = 1 := h.2.1.symm.trans (congrArg Fin.val hd)
  exact ⟨param_nonzero h1,h.2.2.1 h1⟩

theorem diag_decomp (m : M) (j : D) : m j j = mean m + valH (coeffs m) j := by
  fin_cases j <;> simp +decide [mean,coeffs,valH]
  all_goals ring

theorem coeffs_unique {m : M} (v : Cart) (t : ℂ) (h : ∀ j, m j j = t + valH v j) :
    coeffs m = v := by
  apply Prod.ext <;> simp +decide [coeffs,mean,h,valH] <;> ring

@[simp] theorem valH_zero (j : D) : valH 0 j = 0 := by simp [valH]

theorem valH_smul (a : ℂ) (v : Cart) (j : D) : valH (a • v) j = a * valH v j := by
  simp [valH,smul_eq_mul]
  split_ifs <;> ring

theorem diag_iff (V : Submodule ℂ Cart) (p : SC.Code) (hd : p.dim.val = Module.finrank ℂ V)
    (m : M) : coeffs m ∈ V ↔
    (fun h => m h h) ∈ (SC.codeCell p (param V).1 (param V).2).diag := by
  classical
  by_cases h0 : p.dim = 0
  · have hz : Module.finrank ℂ V = 0 := hd.symm.trans (congrArg Fin.val h0)
    simp only [SC.codeCell,h0,if_true]
    constructor
    · intro hm
      have hv : coeffs m = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hm
      refine ⟨mean m, funext fun j => ?_⟩
      simpa [hv,SC.constantMap] using (diag_decomp m j).symm
    · rintro ⟨t,ht⟩
      have he := coeffs_unique (m:=m) 0 t (fun j => by simpa [SC.constantMap] using (congrFun ht j).symm)
      rw [he]
      exact V.zero_mem
  · by_cases h1 : p.dim = 1
    · have hz : Module.finrank ℂ V = 1 := hd.symm.trans (congrArg Fin.val h1)
      simp only [SC.codeCell,h1,if_true]
      rw [span_param hz]
      constructor
      · rintro ⟨t,ht⟩
        refine ⟨(mean m,t), funext fun j => ?_⟩
        change mean m + t * valH (param V) j = m j j
        rw [← valH_smul,ht,← diag_decomp]
      · rintro ⟨⟨s,t⟩,ht⟩
        refine ⟨t,(coeffs_unique _ s (fun j => ?_)).symm⟩
        rw [valH_smul]
        exact (congrFun ht j).symm
    · have hn0 : p.dim.val ≠ 0 := fun e => h0 (Fin.ext e)
      have hn1 : p.dim.val ≠ 1 := fun e => h1 (Fin.ext e)
      have h2 : (dimension V).val = 2 := by
        change Module.finrank ℂ V = 2
        have := p.dim.isLt
        omega
      simp [SC.codeCell,h0,h1,top_of_dim_two h2]

theorem bit_idx {h j : D} (hd : h ≠ j) (m : Nat) :
    SC.bit m h j = m.testBit (idx h j).val := by
  have he : ∀ h j : D, h ≠ j → 2*h.val + (if j < h then j.val else j.val-1) = (idx h j).val := by decide
  simp [SC.bit,hd,he _ _ hd]

theorem local_member {E : Plane} (f : Fixed E) (g : GoodPair E) (i k : D) {q : FG.Cell}
    (h : Matches (cell E i k) q) (m : M) :
    m ∈ cell E i k ↔ SC.member
      (SC.codeCell (Match.code q) (param (cartSpace (cell E i k))).1 (param (cartSpace (cell E i k))).2) m := by
  rw [local_iff f g.2.1]
  unfold SC.member
  rw [← diag_iff _ _ h.2.1]
  apply and_congr_right
  intro _
  constructor
  · intro hz a b hab hm
    change SC.bit (FG.mask q) a b = false at hm
    rw [bit_idx hab] at hm
    have he := hz (idx a b) (fun hr => by simp [((h.1 (idx a b)).mpr (mem_support.mpr hr))] at hm)
    simpa [entries,loc_idx _ _ hab] using he
  · intro hz r hr
    apply hz _ _ (loc_ne r)
    change SC.bit (FG.mask q) _ _ = false
    rw [bit_idx (loc_ne r),idx_loc]
    exact Bool.eq_false_iff.mpr (fun e => hr (mem_support.mp ((h.1 r).mp e)))

end BR.Grid

end

section

noncomputable section
namespace BR.Grid

theorem cell_le {E : Plane} (f : Fixed E) {a i k b : D} (ha : a ≤ i) (hb : k ≤ b) :
    cell E i k ≤ cell E a b := by
  have h1 : cell E i k ≤ cell E a k := by
    rcases ha.eq_or_lt with e | h
    · rw [e]
    · exact cell_row_le f h k
  apply h1.trans
  rcases hb.eq_or_lt with e | h
  · rw [e]
  · exact cell_col_le f h a

theorem forced_bits : ∀ q : FG.Cell,
    (FG.base q = 3 → (FG.mask q).testBit 3 = false) ∧
    (FG.base q = 5 → (FG.mask q).testBit 0 = false) ∧
    (FG.base q = 9 → FG.diagDim q = 1 ∧ (FG.mask q).testBit 2 = true) ∧
    (FG.base q = 11 → FG.diagDim q = 1 ∧ (FG.mask q).testBit 5 = true) ∧
    (FG.base q = 3 ∨ FG.base q = 5 → FG.diagDim q = 1) := by decide

def Forced (q : FG.Cell) (p : Cart) : Prop :=
  (FG.base q = 3 → p.1 = 2*p.2) ∧ (FG.base q = 5 → p.2 = 2*p.1) ∧
  (FG.base q = 9 → p.2 = 0) ∧ (FG.base q = 11 → p.1 = 0)

theorem forced {c : Submodule ℂ M} {q : FG.Cell} (u : SimpleRules c) (h : Matches c q) :
    Forced q (param (cartSpace c)) := by
  obtain ⟨m3,m5,m9,m11,md⟩ := forced_bits q
  have present (r : Fin 6) (hr : (FG.mask q).testBit r.val = true) : root r ∈ c :=
    mem_support.mp ((h.1 r).mp hr)
  have absent (r : Fin 6) (hr : (FG.mask q).testBit r.val = false) : root r ∉ c := by
    intro e
    simp [((h.1 r).mpr (mem_support.mpr e))] at hr
  refine ⟨fun e => u.miss12 (absent 3 (m3 e)) _ (param_mem (h.2.1.symm.trans (md (.inl e)))),
    fun e => u.miss01 (absent 0 (m5 e)) _ (param_mem (h.2.1.symm.trans (md (.inr e)))), ?_,?_⟩
  · intro e
    exact (axis_param (h.2.1.symm.trans (m9 e).1)).1 (u.r10 (present 2 (m9 e).2))
  · intro e
    exact (axis_param (h.2.1.symm.trans (m11 e).1)).2 (u.r21 (present 5 (m11 e).2))

structure Model (E : Plane) where
  grid : FG.Grid
  point : D → D → Cart
  admissible : FG.Admissible grid
  valid : ∀ i k, SC.Valid (Match.physical grid i k) (point i k).1 (point i k).2
  plane_eq : E = SC.gridPlane (fun i k =>
    SC.codeCell (Match.physical grid i k) (point i k).1 (point i k).2)
  fixed_lines : ∀ i k, Forced (grid i k.rev) (point i k)
  common : ∀ i k a b, a ≤ i → k ≤ b → FG.diagDim (grid i k.rev) = 1 →
    FG.diagDim (grid a b.rev) = 1 → point i k = point a b

theorem necessary {E : Plane} (f : Fixed E) (h : GoodPair E) : Nonempty (Model E) := by
  classical
  choose q H using exists_match f h
  let g : FG.Grid := fun i s => q i s.rev
  let pts : D → D → Cart := fun i k => param (cartSpace (cell E i k))
  have hm (i k : D) : Matches (cell E i k) (g i k.rev) := by simpa [g] using H i k
  refine ⟨⟨g,pts,?_,fun i k => match_valid (hm i k),?_,fun i k => forced (simpleRules f h.2.1 i k) (hm i k),?_⟩⟩
  · refine ⟨?_,?_,?_⟩
    · calc
        (∑ i, ∑ s, FG.size (g i s)) = ∑ i, ∑ s : D, extraDim (cell E i s.rev) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro s _
          exact (H i s.rev).2.2.2.trans (extra_eq _).symm
        _ = ∑ i, ∑ k, extraDim (cell E i k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Equiv.sum_comp Fin.revPerm (fun k => extraDim (cell E i k))
        _ = 7 := sum_seven f h
    · intro i s
      apply match_fits (H i.succ s.rev) (H i.castSucc s.rev)
      exact cell_row_le f Fin.castSucc_lt_succ s.rev
    · intro i s
      apply match_fits (H i s.succ.rev) (H i s.castSucc.rev)
      exact cell_col_le f (Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ) i
  · ext x
    change x ∈ E ↔ ∀ i k, SC.member (SC.codeCell (Match.physical g i k) (pts i k).1 (pts i k).2) (block i k x)
    rw [mem_iff_blocks f]
    exact forall_congr' fun i => forall_congr' fun k => local_member f h i k (hm i k) _
  · intro i k a b hi hk h1 h2
    exact param_eq_of_le (cell_le f hi hk) ((hm i k).2.1.symm.trans h1) ((hm a b).2.1.symm.trans h2)

theorem classify {E : Plane} (f : Fixed E) (h : GoodPair E) :
    ∃ (g : FG.Grid) (a b : D → D → ℂ), FG.Admissible g ∧
      (∀ i k, SC.Valid (Match.physical g i k) (a i k) (b i k)) ∧
      E = SC.gridPlane (fun i k => SC.codeCell (Match.physical g i k) (a i k) (b i k)) := by
  obtain ⟨v⟩ := necessary f h
  exact ⟨v.grid,fun i k => (v.point i k).1,fun i k => (v.point i k).2,v.admissible,v.valid,v.plane_eq⟩

end BR.Grid

end

section

namespace BR.Act
noncomputable section
open Matrix
open scoped Kronecker

abbrev GL3 := (Matrix D D ℂ)ˣ
abbrev G := GL3 × GL3 × GL3
abbrev GI := (Matrix I I ℂ)ˣ

def atU (g : GL3) : G := (g, 1, 1)
def atV (g : GL3) : G := (1, g, 1)
def atW (g : GL3) : G := (1, 1, g)
def place (n : D) (g : GL3) : G :=
  if n = 0 then atU g else if n = 1 then atV g else atW g
def rotG (g : G) : G := (g.2.1, g.2.2, g.1)
def rot (e : Triple) : Triple := ⟨e.bc, e.ca, e.ab⟩

def dual (g : GL3) : GL3 where
  val := g.invᵀ
  inv := g.valᵀ
  val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
  inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]

def factor (g h : GL3) : GI := GeneralLinearGroup.kronecker g (dual h)

theorem factor_entry (g h : GL3) (p q : I) :
    (factor g h).val p q = g.val p.1 q.1 * h.inv q.2 p.2 := rfl

theorem factor_mul (a b c d : GL3) : factor (a*b) (c*d) = factor a c * factor b d := by
  apply Units.ext
  change (a.val * b.val) ⊗ₖ (d.inv * c.inv)ᵀ =
    (a.val ⊗ₖ c.invᵀ) * (b.val ⊗ₖ d.invᵀ)
  rw [transpose_mul, mul_kronecker_mul]

@[simp] theorem factor_one : factor 1 1 = 1 := by
  apply Units.ext
  change (1 : Matrix D D ℂ) ⊗ₖ (1 : Matrix D D ℂ)ᵀ = 1
  rw [transpose_one, one_kronecker_one]

section Lift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def liftL (A : Matrix I I ℂ) (e : V →ₗ[ℂ] V) : (I → V) →ₗ[ℂ] I → V where
  toFun x i := ∑ j, A i j • e (x j)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib, smul_add]
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

private theorem liftL_comp (A B : Matrix I I ℂ) (e f : V →ₗ[ℂ] V) (x : I → V) :
    liftL (A * B) (e.comp f) x = liftL A e (liftL B f x) := by
  funext i
  simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, mul_apply,
    Finset.sum_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private theorem liftL_id (x : I → V) : liftL 1 LinearMap.id x = x := by
  funext i
  simp [liftL, one_apply, ite_smul]

def lift (A : GI) (e : V ≃ₗ[ℂ] V) : (I → V) ≃ₗ[ℂ] I → V where
  toLinearMap := liftL A.val e.toLinearMap
  invFun := liftL A.inv e.symm.toLinearMap
  left_inv x := by
    change liftL A.inv _ (liftL A.val _ x) = x
    rw [← liftL_comp, A.inv_val, e.symm_comp]
    exact liftL_id x
  right_inv x := by
    change liftL A.val _ (liftL A.inv _ x) = x
    rw [← liftL_comp, A.val_inv, e.comp_symm]
    exact liftL_id x

theorem lift_apply (A : GI) (e : V ≃ₗ[ℂ] V) (x : I → V) (i : I) :
    lift A e x i = ∑ j, A.val i j • e (x j) := rfl

theorem lift_mul (A B : GI) (e f : V ≃ₗ[ℂ] V) :
    lift (A*B) (e*f) = lift A e * lift B f := by
  apply LinearEquiv.ext
  intro x
  exact liftL_comp A.val B.val e.toLinearMap f.toLinearMap x

@[simp] theorem lift_one : lift 1 (1 : V ≃ₗ[ℂ] V) = 1 :=
  LinearEquiv.ext (fun x => liftL_id x)

end Lift

def act2 (a b : GI) : P ≃ₗ[ℂ] P := lift a (lift b (1 : ℂ ≃ₗ[ℂ] ℂ))
def act3 (a b c : GI) : T ≃ₗ[ℂ] T := lift a (act2 b c)

theorem act2_mul (a b c d : GI) : act2 (a*b) (c*d) = act2 a c * act2 b d := by
  unfold act2
  rw [← lift_mul, ← lift_mul, one_mul]

theorem act3_mul (a b c d e f : GI) :
    act3 (a*b) (c*d) (e*f) = act3 a c e * act3 b d f := by
  unfold act3
  rw [act2_mul, lift_mul]

@[simp] theorem act2_one : act2 1 1 = 1 := by simp [act2]
@[simp] theorem act3_one : act3 1 1 1 = 1 := by simp [act3]

theorem act2_apply (a b : GI) (x : P) (p q : I) :
    act2 a b x p q = ∑ i, a.val p i * ∑ j, b.val q j * x i j := by
  simp only [act2, lift_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem act3_apply (a b c : GI) (x : T) (p q r : I) :
    act3 a b c x p q r = ∑ i, a.val p i * ∑ j, b.val q j * ∑ k, c.val r k * x i j k := by
  simp only [act3, lift_apply, Finset.sum_apply, Pi.smul_apply, act2_apply, smul_eq_mul]

def pair (g : G) : P ≃ₗ[ℂ] P := act2 (factor g.1 g.2.1) (factor g.2.1 g.2.2)
def tensor (g : G) : T ≃ₗ[ℂ] T :=
  act3 (factor g.1 g.2.1) (factor g.2.1 g.2.2) (factor g.2.2 g.1)
def plane (g : G) (E : Plane) : Plane := E.map (pair g).toLinearMap
def triple (g : G) (e : Triple) : Triple :=
  ⟨plane g e.ab, plane (rotG g) e.bc, plane (rotG (rotG g)) e.ca⟩

theorem pair_mul_eq (g h : G) : pair (g*h) = pair g * pair h := by
  rcases g with ⟨u,v,w⟩
  rcases h with ⟨u',v',w'⟩
  change act2 (factor (u*u') (v*v')) (factor (v*v') (w*w')) = _
  rw [factor_mul, factor_mul, act2_mul]
  rfl

theorem pair_mul (g h : G) (x : P) : pair (g*h) x = pair g (pair h x) := by
  rw [pair_mul_eq]; rfl

theorem tensor_mul_eq (g h : G) : tensor (g*h) = tensor g * tensor h := by
  rcases g with ⟨u,v,w⟩
  rcases h with ⟨u',v',w'⟩
  change act3 (factor (u*u') (v*v')) (factor (v*v') (w*w')) (factor (w*w') (u*u')) = _
  rw [factor_mul, factor_mul, factor_mul, act3_mul]
  rfl

@[simp] theorem pair_one : pair 1 = 1 := by
  change act2 (factor 1 1) (factor 1 1) = 1
  simp

@[simp] theorem tensor_one : tensor 1 = 1 := by
  change act3 (factor 1 1) (factor 1 1) (factor 1 1) = 1
  simp

theorem plane_mul (g h : G) (E : Plane) : plane (g*h) E = plane g (plane h E) := by
  unfold plane
  rw [← Submodule.map_comp, pair_mul_eq]
  rfl

@[simp] theorem plane_one (E : Plane) : plane 1 E = E := by simp [plane]

theorem triple_mul (g h : G) (e : Triple) : triple (g*h) e = triple g (triple h e) := by
  unfold triple
  change Triple.mk (plane (g*h) _) (plane (rotG g*rotG h) _)
    (plane (rotG (rotG g)*rotG (rotG h)) _) = _
  simp only [plane_mul]

@[simp] theorem triple_one (e : Triple) : triple 1 e = e := by
  change Triple.mk (plane 1 e.ab) (plane 1 e.bc) (plane 1 e.ca) = e
  simp

theorem rot_triple (g : G) (e : Triple) : rot (triple g e) = triple (rotG g) (rot e) := rfl

end
end BR.Act

end

section

namespace BR.Act
noncomputable section
open Matrix

def shear (i j : D) (h : i ≠ j) (t : ℂ) : GL3 :=
  ⟨transvection i j t, transvection i j (-t),
    by simp [transvection_mul_transvection_same, h],
    by simp [transvection_mul_transvection_same, h]⟩

def diagEntry (i : D) (t : ℂˣ) (j : D) : ℂˣ := if j = i then t else 1

def scale (i : D) (t : ℂˣ) : GL3 :=
  ⟨diagonal (fun j => (diagEntry i t j : ℂ)),
    diagonal (fun j => (diagEntry i t j : ℂ)⁻¹),
    by rw [diagonal_mul_diagonal]; simp,
    by rw [diagonal_mul_diagonal]; simp⟩

def upper : Subgroup GL3 where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := fun ha hb => ha.mul hb
  inv_mem' := by
    intro g hg
    let _ := g.invertible
    change (↑g⁻¹ : Matrix D D ℂ).BlockTriangular id
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular hg

theorem shear_upper {i j : D} (h : i < j) (t : ℂ) : shear i j h.ne t ∈ upper :=
  blockTriangular_transvection (b := id) h.le t

theorem scale_upper (i : D) (t : ℂˣ) : scale i t ∈ upper := blockTriangular_diagonal _

theorem place_mul (n : D) (g h : GL3) : place n (g*h) = place n g * place n h := by
  fin_cases n <;> simp [place, atU, atV, atW, Prod.mul_def]

theorem place_comm {m n : D} (hmn : m ≠ n) (g h : GL3) :
    place m g * place n h = place n h * place m g := by
  fin_cases m <;> fin_cases n <;> simp_all [place, atU, atV, atW, Prod.mul_def]

theorem rotG_place (n : D) (g : GL3) : rotG (place n g) = place (n+2) g := by
  fin_cases n <;> rfl

theorem pair_commute {m n : D} (h : m ≠ n) (u v : GL3) (x : P) :
    pair (place m u) (pair (place n v) x) = pair (place n v) (pair (place m u) x) := by
  rw [← pair_mul, place_comm h, pair_mul]

theorem triple_commute {m n : D} (h : m ≠ n) (u v : GL3) (e : Triple) :
    triple (place m u) (triple (place n v) e) = triple (place n v) (triple (place m u) e) := by
  rw [← triple_mul, place_comm h, triple_mul]

end
end BR.Act

end

section

namespace BR.Borel

open Matrix

noncomputable section

abbrev MatrixUnit := Act.GL3
abbrev Group3 := Act.G
abbrev shear := Act.shear
abbrev diagEntry := Act.diagEntry
abbrev scale := Act.scale

def asUnit (z : ℂ) : ℂˣ := if h : z = 0 then 1 else Units.mk0 z h

@[simp] theorem asUnit_coe (u : ℂˣ) : asUnit (u : ℂ) = u := by
  apply Units.ext
  simp [asUnit]

theorem coe_asUnit {z : ℂ} (hz : z ≠ 0) : (asUnit z : ℂ) = z := by
  simp [asUnit, hz]

abbrev place := Act.place

theorem place_mul (f : D) (g h : MatrixUnit) : place f (g * h) = place f g * place f h :=
  Act.place_mul f g h

theorem place_swap {f k : D} (h : f ≠ k) (x y : MatrixUnit) :
    place k y * place f x = place f x * place k y := Act.place_comm h.symm y x

theorem shear_add (i j : D) (h : i ≠ j) (s t : ℂ) :
    shear i j h s * shear i j h t = shear i j h (s + t) := by
  apply Units.ext
  exact transvection_mul_transvection_same i j h s t

theorem scale_mul (i : D) (s t : ℂˣ) :
    scale i s * scale i t = scale i (s*t) := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [Act.diagEntry, hk]

theorem shear_swap {i j k l : D} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (s t : ℂ) :
    shear i j hij s * shear k l hkl t = shear k l hkl t * shear i j hij s := by
  apply Units.ext
  change transvection _ _ _ * transvection _ _ _ = transvection _ _ _ * transvection _ _ _
  simp [transvection, mul_add, add_mul, hjk, hli, add_comm, add_left_comm]

theorem shear_cross (s t : ℂ) :
    shear 0 1 (by decide) s * shear 1 2 (by decide) t =
      shear 1 2 (by decide) t * (shear 0 2 (by decide) (s*t) * shear 0 1 (by decide) s) := by
  apply Units.ext
  change transvection _ _ _ * transvection _ _ _ =
    transvection _ _ _ * (transvection _ _ _ * transvection _ _ _)
  simp [transvection, mul_add, add_mul, add_comm, add_assoc, add_left_comm]

theorem scale_swap (i j : D) (s t : ℂˣ) :
    scale i s * scale j t = scale j t * scale i s := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  simp [diagonal_mul_diagonal, mul_comm]

theorem shear_scale {i j : D} (h : i ≠ j) (d : D) (s : ℂ) (t : ℂˣ) :
    shear i j h s * scale d t =
      scale d t * shear i j h (((diagEntry d t i : ℂ)⁻¹ * s) * (diagEntry d t j : ℂ)) := by
  apply Units.ext
  change transvection _ _ _ * diagonal _ = diagonal _ * transvection _ _ _
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases hab : a = b
  · subst b
    have hn : ¬(i = a ∧ j = a) := fun e => h (e.1.trans e.2.symm)
    simp [transvection, hn]
  · by_cases hpair : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hpair
      simp [transvection, hab, ← mul_assoc]
    · simp [transvection, hab, hpair]

inductive Op where
  | u02 | u01 | u12 | diag (d : D)

def Op.level : Op → ℕ
  | .u02 => 0
  | .u01 => 1
  | .u12 => 2
  | .diag d => 3 + d.val

def Op.run : Op → ℂ → MatrixUnit
  | .u02 => shear 0 2 (by decide)
  | .u01 => shear 0 1 (by decide)
  | .u12 => shear 1 2 (by decide)
  | .diag d => fun z => scale d (asUnit z)

theorem level_lt (p : Op) : p.level < 6 := by
  cases p with
  | diag d => have := d.isLt; simp [Op.level]; omega
  | _ => decide

theorem level_inj {p q : Op} (h : p.level = q.level) : p = q := by
  cases p <;> cases q <;> simp [Op.level] at * <;> first | omega | exact Fin.ext h

theorem has_level (n : ℕ) (hn : n < 6) : ∃ p : Op, p.level = n := by
  interval_cases n
  · exact ⟨.u02, rfl⟩
  · exact ⟨.u01, rfl⟩
  · exact ⟨.u12, rfl⟩
  · exact ⟨.diag 0, rfl⟩
  · exact ⟨.diag 1, rfl⟩
  · exact ⟨.diag 2, rfl⟩

end

end BR.Borel

end

section

namespace BR.Borel

variable {X : Type*} (act : Group3 → X → X)
variable (hm : ∀ g h x, act (g*h) x = act g (act h x))

def Fixed (f : D) (p : Op) (x : X) : Prop := ∀ s, act (place f (p.run s)) x = x

def Factors (S : Set D) (x : X) : Prop := ∀ f ∈ S, ∀ p, Fixed act f p x

include hm in
private theorem exchange {a b c : Group3} {x : X}
    (he : a*b = b*c) (hc : act c x = x) : act a (act b x) = act b x := by
  rw [← hm, he, hm, hc]

include hm in
private theorem exchangeOne {f : D} {a b c : MatrixUnit} {x : X}
    (he : a*b = b*c) (hc : act (place f c) x = x) :
    act (place f a) (act (place f b) x) = act (place f b) x :=
  exchange act hm (by rw [← place_mul, ← place_mul, he]) hc

include hm in
theorem normalized {f : D} {p q : Op} {x : X}
    (hprev : ∀ r : Op, r.level < p.level → Fixed act f r x)
    (hq : q.level < p.level) (t : ℂ) :
    Fixed act f q (act (place f (p.run t)) x) := by
  intro s
  have hfix := hprev q hq
  cases p with
  | u02 => exact False.elim (Nat.not_lt_zero _ hq)
  | u01 =>
    cases q with
    | u02 => exact exchangeOne act hm (shear_swap (i := 0) (j := 2) (k := 0) (l := 1)
        (by decide) (by decide) (by decide) (by decide) s t) (hfix s)
    | u01 | u12 | diag _ => simp [Op.level] at hq
  | u12 =>
    cases q with
    | u02 => exact exchangeOne act hm (shear_swap (i := 0) (j := 2) (k := 1) (l := 2)
        (by decide) (by decide) (by decide) (by decide) s t) (hfix s)
    | u01 =>
      apply exchangeOne act hm (shear_cross s t)
      rw [place_mul, hm]
      exact (congrArg (act (place f (shear 0 2 (by decide) (s*t)))) (hfix s)).trans
        (hprev .u02 (by decide) (s*t))
    | u12 => simp [Op.level] at hq
    | diag d => simp [Op.level] at hq; omega
  | diag d =>
    have hr (i j : D) (hn : i ≠ j) (H : ∀ z, act (place f (shear i j hn z)) x = x) :
        act (place f (shear i j hn s)) (act (place f (scale d (asUnit t))) x) =
          act (place f (scale d (asUnit t))) x :=
      exchangeOne act hm (shear_scale hn d s (asUnit t)) (H _)
    cases q with
    | u02 => exact hr 0 2 (by decide) hfix
    | u01 => exact hr 0 1 (by decide) hfix
    | u12 => exact hr 1 2 (by decide) hfix
    | diag i => exact exchangeOne act hm (scale_swap i d (asUnit s) (asUnit t)) (hfix s)

def CanFix (good : X → Prop) : Prop :=
  ∀ f p x, good x → ∃ w, good w ∧ Fixed act f p w ∧
    ∀ k q, (∀ t, Fixed act k q (act (place f (p.run t)) x)) → Fixed act k q w

include hm in
theorem fixFactor (good : X → Prop) (step : CanFix act good) (f : D) (S : Set D)
    (hf : f ∉ S) {x : X} (hx : good x) (hS : Factors act S x) :
    ∃ w, good w ∧ Factors act S w ∧ ∀ p, Fixed act f p w := by
  have aux (n : ℕ) (hn : n ≤ 6) :
      ∃ w, good w ∧ Factors act S w ∧ ∀ p : Op, p.level < n → Fixed act f p w := by
    induction n with
    | zero => exact ⟨x, hx, hS, fun p h => False.elim (Nat.not_lt_zero p.level h)⟩
    | succ n ih =>
      obtain ⟨v, hv, hVS, hV⟩ := ih (by omega)
      obtain ⟨p, hp⟩ := has_level n (by omega)
      obtain ⟨w, hw, hwp, hkeep⟩ := step f p v hv
      refine ⟨w, hw, ?_, ?_⟩
      · intro k hk q
        apply hkeep
        intro t s
        have hfk : f ≠ k := fun e => hf (e ▸ hk)
        exact exchange act hm (place_swap hfk (p.run t) (q.run s)) (hVS k hk q s)
      · intro q hq
        by_cases h : q.level = p.level
        · exact level_inj h ▸ hwp
        · apply hkeep
          exact normalized act hm (fun r hr => hV r (hp ▸ hr)) (by omega)
  obtain ⟨w, hw, hrest, H⟩ := aux 6 (by decide)
  exact ⟨w, hw, hrest, fun q => H q (level_lt q)⟩

end BR.Borel

end

section

namespace BR

open Bornology Filter Matrix Polynomial Set Topology

abbrev frameSpan {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ) :
    Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range A.col)

structure FrameLimit {ι : Type*} {r : ℕ} (F : ℂ → Matrix ι (Fin r) ℂ) where
  V : Matrix ι (Fin r) ℂ
  U : ℂ → Matrix ι (Fin r) ℂ
  p : Fin r → ι
  pivot : V.submatrix p id = 1
  limit : Tendsto U (cobounded ℂ) (𝓝 V)
  regular : ∀ᶠ z in cobounded ℂ, (U z).submatrix p id = 1 ∧ frameSpan (U z) = frameSpan (F z)

theorem affineNat_cobounded (a b : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => a * (n : ℂ) + b) atTop (cobounded ℂ) := by
  have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_add_const_cobounded b).comp ((Filter.tendsto_mul_left_cobounded ha).comp hn)

theorem FrameLimit.affine {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) (a b : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => L.U (a * n + b)) atTop (𝓝 L.V) ∧
      ∀ᶠ n : ℕ in atTop, (L.U (a * n + b)).submatrix L.p id = 1 ∧
        frameSpan (L.U (a * n + b)) = frameSpan (F (a * n + b)) := by
  exact ⟨L.limit.comp (affineNat_cobounded a b ha), (affineNat_cobounded a b ha).eventually L.regular⟩

theorem FrameLimit.inv_zero {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : Tendsto (fun t : ℂ => L.U t⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 L.V) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (L.U t⁻¹).submatrix L.p id = 1 ∧
        frameSpan (L.U t⁻¹) = frameSpan (F t⁻¹) := by
  exact ⟨L.limit.comp Filter.tendsto_inv₀_nhdsNE_zero, Filter.tendsto_inv₀_nhdsNE_zero.eventually L.regular⟩

private theorem pivot_indep {ι : Type*} {r : ℕ} {A : Matrix ι (Fin r) ℂ} {p : Fin r → ι}
    (hp : A.submatrix p id = 1) : LinearIndependent ℂ A.col := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  have e := congrArg (fun v : ι → ℂ => v ∘ p) h
  change (A.submatrix p id) *ᵥ x = (A.submatrix p id) *ᵥ y at e
  simpa only [hp, Matrix.one_mulVec] using e

theorem FrameLimit.independent {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : LinearIndependent ℂ L.V.col := pivot_indep L.pivot

theorem FrameLimit.finrank {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : Module.finrank ℂ (frameSpan L.V) = r := by
  simpa only [Fintype.card_fin] using finrank_span_eq_card L.independent

theorem FrameLimit.rank {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : L.V.rank = r := L.V.rank_eq_finrank_span_cols.trans L.finrank

private theorem poly_ratio_limit (P Q : Polynomial ℂ) (h : P.degree ≤ Q.degree) :
    Tendsto (fun z : ℂ => P.eval z / Q.eval z) (cobounded ℂ)
      (𝓝 (if P.degree < Q.degree then 0 else P.leadingCoeff / Q.leadingCoeff)) := by
  split_ifs with hlt
  · exact (Polynomial.isLittleO_cobounded_of_degree_lt hlt).tendsto_div_nhds_zero
  · have hd : P.natDegree = Q.natDegree := Polynomial.natDegree_eq_of_degree_eq (le_antisymm h (le_of_not_gt hlt))
    apply ((Polynomial.isEquivalent_cobounded_leading_monomial (P := P)).div
      (Polynomial.isEquivalent_cobounded_leading_monomial (P := Q))).symm.tendsto_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (mul_div_mul_right P.leadingCoeff Q.leadingCoeff (pow_ne_zero Q.natDegree hz) : _).symm.trans
      (by simp only [hd, Pi.div_apply])

private theorem independent_minor {ι : Type*} [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (h : LinearIndependent ℂ A.col) : ∃ p : Fin r → ι, (A.submatrix p id).det ≠ 0 := by
  classical
  have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) = r := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols, finrank_span_eq_card h, Fintype.card_fin]
  have rows := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.row)
  rw [hd] at rows
  obtain ⟨f, hf, _, hi⟩ := rows
  choose p hp using hf
  refine ⟨p, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row ?_)⟩
  have eq : (A.submatrix p id).row = f := funext hp
  rwa [eq]

private theorem cramer_row_ratio {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (p : Fin r → ι) (i : ι) (j : Fin r) (hn : (A.submatrix p id).det ≠ 0) :
    (A * (A.submatrix p id)⁻¹) i j =
      (A.submatrix (Function.update p j i) id).det / (A.submatrix p id).det := by
  let B := A.submatrix p id
  have h := congrFun (B.det_smul_inv_vecMul_eq_cramer_transpose (A i) (isUnit_iff_ne_zero.mpr hn)) j
  rw [Matrix.cramer_transpose_apply] at h
  change B.det * (A * B⁻¹) i j = (B.updateRow j (A i)).det at h
  have eq : B.updateRow j (A i) = A.submatrix (Function.update p j i) id := by
    ext u k
    by_cases hu : u = j
    · subst u
      simp [Matrix.submatrix_apply]
    · simp [B, Matrix.updateRow_ne hu, Function.update_of_ne hu, Matrix.submatrix_apply]
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans (h.trans (congrArg Matrix.det eq)))

private theorem normalized_span {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (p : Fin r → ι) (h : (A.submatrix p id).det ≠ 0) :
    frameSpan (A * (A.submatrix p id)⁻¹) = frameSpan A := by
  let B := A.submatrix p id
  change Submodule.span _ _ = Submodule.span _ _
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B⁻¹).mpr (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h))))

theorem polyFrameLimit {ι : Type*} [Fintype ι] {r : ℕ} (X : Matrix ι (Fin r) (Polynomial ℂ))
    (z₀ : ℂ) (ind : LinearIndependent ℂ (X.map (Polynomial.eval z₀)).col) :
    Nonempty (FrameLimit (fun z => X.map (Polynomial.eval z))) := by
  classical
  let D (q : Fin r → ι) := (X.submatrix q id).det
  have ev (q : Fin r → ι) (z : ℂ) : (D q).eval z = ((X.map (Polynomial.eval z)).submatrix q id).det :=
    (Polynomial.evalRingHom z).map_det _
  obtain ⟨p₀, hp₀⟩ := independent_minor _ ind
  have hn₀ : D p₀ ≠ 0 := by
    intro e
    apply hp₀
    rw [← ev, e, Polynomial.eval_zero]
  let : Nonempty (Fin r → ι) := ⟨p₀⟩
  obtain ⟨p, hmax⟩ := Finite.exists_max (fun q => (D q).degree)
  have hn : D p ≠ 0 := by
    intro e
    apply hn₀
    exact Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa only [e, Polynomial.degree_zero] using hmax p₀))
  let N (i : ι) (j : Fin r) := D (Function.update p j i)
  let U (z : ℂ) : Matrix ι (Fin r) ℂ := fun i j => (N i j).eval z / (D p).eval z
  let V : Matrix ι (Fin r) ℂ := fun i j =>
    if (N i j).degree < (D p).degree then 0 else (N i j).leadingCoeff / (D p).leadingCoeff
  have ht : Tendsto U (cobounded ℂ) (𝓝 V) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => poly_ratio_limit _ _ (hmax _)
  have he : ∀ᶠ z in cobounded ℂ, ¬(D p).IsRoot z :=
    (Polynomial.eventually_cofinite_not_isRoot hn).filter_mono (Bornology.le_cofinite ℂ)
  have hr : ∀ᶠ z in cobounded ℂ, (U z).submatrix p id = 1 ∧
      frameSpan (U z) = frameSpan (X.map (Polynomial.eval z)) := by
    filter_upwards [he] with z hz
    let A := X.map (Polynomial.eval z)
    let B := A.submatrix p id
    have hb : B.det ≠ 0 := by
      change ((X.map (Polynomial.eval z)).submatrix p id).det ≠ 0
      rw [← ev]
      exact hz
    have hu : U z = A * B⁻¹ := by
      ext i j
      exact ((cramer_row_ratio A p i j hb).trans (by rw [← ev, ← ev])).symm
    rw [hu]
    exact ⟨(show (A * B⁻¹).submatrix p id = B * B⁻¹ from rfl).trans
      (B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb)), normalized_span A p hb⟩
  refine ⟨⟨V, U, p, ?_, ht, hr⟩⟩
  ext i j
  have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht (p i)) j
  apply tendsto_nhds_unique hentry
  apply tendsto_const_nhds.congr'
  exact hr.mono fun z hz => (congrFun (congrFun hz.1 i) j).symm

end BR

end

section

open Filter Set Topology

namespace BR

def PlaneLimit {α : Type*} (l : Filter α) (E : α → Plane) (W : Plane) : Prop :=
  ∃ (u : α → Fin 16 → P) (v : Fin 16 → P),
    (∀ᶠ t in l, E t = Submodule.span ℂ (Set.range (u t))) ∧
    W = Submodule.span ℂ (Set.range v) ∧ LinearIndependent ℂ v ∧ Tendsto u l (𝓝 v)

def TripleLimit {α : Type*} (l : Filter α) (e : α → Triple) (w : Triple) : Prop :=
  PlaneLimit l (fun t => (e t).ab) w.ab ∧ PlaneLimit l (fun t => (e t).bc) w.bc ∧
    PlaneLimit l (fun t => (e t).ca) w.ca

namespace PlaneLimit

variable {α β : Type*} {l : Filter α} {l' : Filter β} {E E' : α → Plane} {W W' : Plane}

theorem finrank (h : PlaneLimit l E W) : Module.finrank ℂ W = 16 := by
  obtain ⟨_, v, _, rfl, hv, _⟩ := h
  simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hv).symm

theorem comp (h : PlaneLimit l E W) {f : β → α} (hf : Tendsto f l' l) :
    PlaneLimit l' (E ∘ f) W := by
  obtain ⟨u, v, hu, hv, hi, ht⟩ := h
  exact ⟨u ∘ f, v, hf.eventually hu, hv, hi, ht.comp hf⟩

theorem mono (h : PlaneLimit l E W) {l₂ : Filter α} (hl : l₂ ≤ l) :
    PlaneLimit l₂ E W := h.comp (tendsto_id.mono_right hl)

theorem congr (h : PlaneLimit l E W) (he : E =ᶠ[l] E') : PlaneLimit l E' W := by
  obtain ⟨u, v, hu, hv, hi, ht⟩ := h
  exact ⟨u, v, he.symm.trans hu, hv, hi, ht⟩

theorem mem [l.NeBot] (h : PlaneLimit l E W) {x : α → P} {y : P}
    (hx : Tendsto x l (𝓝 y)) (hm : ∀ᶠ t in l, x t ∈ E t) : y ∈ W := by
  obtain ⟨u, v, hu, rfl, hv, ht⟩ := h
  by_contra hy
  have hc : Tendsto (fun t => (Fin.cons (x t) (u t) : Fin 17 → P)) l
      (𝓝 (Fin.cons y v : Fin 17 → P)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using tendsto_pi_nhds.mp ht j
  have ha := hc.eventually (hv.finCons hy).eventually
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := (ha.and (hu.and hm)).exists
  exact (linearIndependent_finCons.mp ht₁).2 (ht₂ ▸ ht₃)

theorem le [l.NeBot] (h : PlaneLimit l E W) (h' : PlaneLimit l E W') : W ≤ W' := by
  obtain ⟨u, v, hu, rfl, _, ht⟩ := h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h'.mem (tendsto_pi_nhds.mp ht i)
    (hu.mono fun t hE => hE.symm ▸ Submodule.subset_span (Set.mem_range_self i))

theorem unique [l.NeBot] (h : PlaneLimit l E W) (h' : PlaneLimit l E W') : W = W' :=
  le_antisymm (h.le h') (h'.le h)

theorem map (h : PlaneLimit l E W) (g : P ≃ₗ[ℂ] P) :
    PlaneLimit l (fun t => (E t).map g.toLinearMap) (W.map g.toLinearMap) := by
  obtain ⟨u, v, hu, rfl, hv, ht⟩ := h
  have hs (a : Fin 16 → P) :
      (Submodule.span ℂ (Set.range a)).map g.toLinearMap =
        Submodule.span ℂ (Set.range (g ∘ a)) := by
    rw [Submodule.map_span, Set.range_comp]
    rfl
  refine ⟨fun t => g ∘ u t, g ∘ v, hu.mono (fun t hE => (congrArg
    (Submodule.map g.toLinearMap) hE).trans (hs (u t))), hs v,
    hv.map' g.toLinearMap g.ker, ?_⟩
  exact tendsto_pi_nhds.mpr fun i =>
    (g.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.mp ht i)

theorem map_eq [l.NeBot] (h : PlaneLimit l E W) (g : P ≃ₗ[ℂ] P)
    (hg : ∀ᶠ t in l, (E t).map g.toLinearMap = E t) : W.map g.toLinearMap = W :=
  ((h.map g).congr hg).unique h

end PlaneLimit

theorem TripleLimit.unique {α : Type*} {l : Filter α} [l.NeBot] {e : α → Triple}
    {w z : Triple} (h : TripleLimit l e w) (h' : TripleLimit l e z) : w = z := by
  cases w
  cases z
  congr 1
  · exact h.1.unique h'.1
  · exact h.2.1.unique h'.2.1
  · exact h.2.2.unique h'.2.2

end BR

end

section

namespace BR

open Bornology Filter Matrix Polynomial Set Topology

private def frameCurry : ((I × I) → ℂ) ≃ₗ[ℂ] P where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem curry_frame_span (A : Matrix (I × I) (Fin 16) ℂ) :
    (frameSpan A).map frameCurry.toLinearMap =
      Submodule.span ℂ (Set.range (fun k i j => A (i, j) k)) := by
  rw [frameSpan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem FrameLimit.plane {F : ℂ → Matrix (I × I) (Fin 16) ℂ} (L : FrameLimit F) :
    PlaneLimit (cobounded ℂ)
      (fun z => Submodule.span ℂ (Set.range (fun k i j => F z (i, j) k)))
      (Submodule.span ℂ (Set.range (fun k i j => L.V (i, j) k))) := by
  refine ⟨fun z k i j => L.U z (i, j) k, fun k i j => L.V (i, j) k, ?_, rfl,
    L.independent.map' frameCurry.toLinearMap (LinearMap.ker_eq_bot.mpr frameCurry.injective), ?_⟩
  · filter_upwards [L.regular] with z hz
    have h := congrArg (Submodule.map frameCurry.toLinearMap) hz.2
    simpa only [curry_frame_span] using h.symm
  · exact tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp L.limit (i, j)) k

theorem polyPlaneLimit
    (X : Fin 16 → I → I → Polynomial ℂ) (z₀ : ℂ)
    (h : LinearIndependent ℂ (fun k i j => (X k i j).eval z₀)) :
    ∃ W : Plane, PlaneLimit (cobounded ℂ)
      (fun z => Submodule.span ℂ (Set.range (fun k i j => (X k i j).eval z))) W := by
  let A : Matrix (I × I) (Fin 16) (Polynomial ℂ) := fun ij k => X k ij.1 ij.2
  have hi : LinearIndependent ℂ (A.map (Polynomial.eval z₀)).col :=
    h.map' frameCurry.symm.toLinearMap (LinearMap.ker_eq_bot.mpr frameCurry.symm.injective)
  obtain ⟨L⟩ := polyFrameLimit A z₀ hi
  exact ⟨_, L.plane⟩

theorem polyPlaneLimit_affine
    (X : Fin 16 → I → I → Polynomial ℂ) (z₀ : ℂ)
    (h : LinearIndependent ℂ (fun k i j => (X k i j).eval z₀)) :
    ∃ W : Plane, ∀ a b : ℂ, a ≠ 0 → PlaneLimit atTop
      (fun n : ℕ => Submodule.span ℂ (Set.range (fun k i j => (X k i j).eval (a * n + b)))) W := by
  obtain ⟨W, hW⟩ := polyPlaneLimit X z₀ h
  exact ⟨W, fun a b ha => hW.comp (affineNat_cobounded a b ha)⟩

end BR

end

section

namespace BR.Borel

open Set Filter
open scoped Pointwise

def PolynomialOrbit (σ : ℂ → P ≃ₗ[ℂ] P) : Prop :=
  ∃ d : ℕ, ∀ x : P, ∀ i j : I, ∃ p : Polynomial ℂ, ∀ z : ℂ, z ≠ 0 →
    p.eval z = z^d * σ z x i j

theorem orbit_plane_limit {σ : ℂ → P ≃ₗ[ℂ] P} (hp : PolynomialOrbit σ)
    {E : Plane} (hE : Module.finrank ℂ E = 16) :
    ∃ W : Plane, ∀ a b : ℂ, a ≠ 0 →
      PlaneLimit atTop (fun n : ℕ => E.map (σ (a*n+b)).toLinearMap) W := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ E hE
  let v : Fin 16 → P := E.subtype ∘ b
  have hv : LinearIndependent ℂ v := b.linearIndependent.map' E.subtype E.ker_subtype
  have hspan : Submodule.span ℂ (range v) = E := by
    have h := congrArg (Submodule.map E.subtype) b.span_eq
    simpa only [v, Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] using h
  obtain ⟨d, hpol⟩ := hp
  choose X hX using fun (k : Fin 16) (i j : I) => hpol (v k) i j
  have Xz (z : ℂ) (hz : z ≠ 0) :
      (fun k i j => (X k i j).eval z) = fun k => z^d • σ z (v k) := by
    funext k i j
    exact hX k i j z hz
  have h1 : LinearIndependent ℂ (fun k i j => (X k i j).eval 1) := by
    rw [Xz 1 one_ne_zero]
    simp only [one_pow, one_smul]
    exact hv.map' (σ 1).toLinearMap (σ 1).ker
  have hs (z : ℂ) (hz : z ≠ 0) : Submodule.span ℂ (range (fun k i j => (X k i j).eval z)) =
      E.map (σ z).toLinearMap := by
    rw [Xz z hz, ← smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr
      (pow_ne_zero d hz)), ← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨W, hW⟩ := polyPlaneLimit_affine X 1 h1
  refine ⟨W, fun a b ha => (hW a b ha).congr ?_⟩
  exact ((affineNat_cobounded a b ha).eventually_ne_cobounded 0).mono (fun n hn => hs (a*n+b) hn)

end BR.Borel

end

section

namespace BR.Act
noncomputable section
open Matrix

def cell (x : P) (a d : D) : Matrix D D ℂ := fun c b => x (a,b) (c,d)

theorem pair_atU (g : GL3) (x : P) (a b c d : D) :
    pair (atU g) x (a,b) (c,d) = ∑ i, g.val a i * x (i,b) (c,d) := by
  simp [pair, act2_apply, atU, factor_entry, Fintype.sum_prod_type, one_apply,
    mul_ite, ite_mul]

theorem pair_atW (g : GL3) (x : P) (a b c d : D) :
    pair (atW g) x (a,b) (c,d) = ∑ k, g.inv k d * x (a,b) (c,k) := by
  simp [pair, act2_apply, atW, factor_entry, Fintype.sum_prod_type, one_apply,
    ite_mul]

theorem pair_atV (g : GL3) (x : P) (a b c d : D) :
    pair (atV g) x (a,b) (c,d) = (g.val * cell x a d * g.inv) c b := by
  simp [pair, act2_apply, atV, factor_entry, Fintype.sum_prod_type, one_apply,
    mul_ite, ite_mul, mul_apply, cell, mul_comm]

theorem pair_uvw (g : G) (x : P) :
    pair g x = pair (atU g.1) (pair (atW g.2.2) (pair (atV g.2.1) x)) := by
  rw [← pair_mul, ← pair_mul]
  congr 2
  rcases g with ⟨u,v,w⟩
  simp [atU, atV, atW, Prod.mul_def]

private theorem cell_slice (i k a d : D) :
    cell (slice i k) a d = if a = i ∧ d = k then 1 else 0 := by
  ext c b
  by_cases h : a = i ∧ d = k
  · simp [cell, slice, h.1, h.2, one_apply, eq_comm]
  · simp [cell, slice, h]
    aesop

theorem pair_slice_entry (g : G) (i k a b c d : D) :
    pair g (slice i k) (a,b) (c,d) =
      if b = c then g.1.val a i * g.2.2.inv k d else 0 := by
  have middle (u v : D) : (g.2.1.val * cell (slice i k) u v * g.2.1.inv) c b =
      if u = i then (if v = k then (if c = b then 1 else 0) else 0) else 0 := by
    rw [cell_slice]
    by_cases hu : u = i <;> by_cases hv : v = k <;> simp [hu,hv,one_apply]
  rw [pair_uvw, pair_atU]
  simp_rw [pair_atW, pair_atV, middle]
  by_cases e : b = c
  · subst c
    simp [mul_ite, Finset.sum_ite_irrel]
  · simp [e, Ne.symm e]

theorem pair_slice (g : G) (i k : D) : pair g (slice i k) =
    ∑ a, ∑ d, (g.1.val a i * g.2.2.inv k d) • slice a d := by
  funext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_slice_entry]
  simp [slice, mul_ite, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_and]

theorem slice_mem_plane (g : G) {E : Plane} (h : ∀ i k, slice i k ∈ E) (i k : D) :
    slice i k ∈ plane g E := by
  refine ⟨pair g⁻¹ (slice i k), ?_, ?_⟩
  · rw [pair_slice]
    exact E.sum_mem (fun a _ => E.sum_mem (fun d _ => E.smul_mem _ (h a d)))
  · change pair g (pair g⁻¹ (slice i k)) = slice i k
    rw [← pair_mul, mul_inv_cancel, pair_one]
    rfl

end
end BR.Act

end

section

namespace BR.Act
noncomputable section
open Matrix Polynomial

theorem pair_shearU (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atU (shear i j h t)) x p q =
      x p q + if p.1 = i then t * x (j,p.2) q else 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atU]
  change (transvection i j t * Matrix.of (fun z (_ : D) => x (z,b) (c,d))) a d = _
  by_cases h' : a = i <;> simp [h']

theorem pair_shearW (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atW (shear i j h t)) x p q =
      x p q - if q.2 = j then t * x p (q.1,i) else 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atW]
  change (∑ k, transvection i j (-t) k d * x (a,b) (c,k)) = _
  conv_lhs => enter [2,k]; rw [mul_comm]
  change (Matrix.of (fun (_ : D) z => x (a,b) (c,z)) * transvection i j (-t)) a d = _
  by_cases h' : d = j <;> simp [h', sub_eq_add_neg]

theorem pair_shearV (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atV (shear i j h t)) x p q = x p q +
      t * ((if q.1 = i then x p (j,q.2) else 0) - (if p.2 = j then x (p.1,i) q else 0)) -
      t^2 * (if q.1 = i ∧ p.2 = j then x (p.1,i) (j,q.2) else 0) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atV]
  change (transvection i j t * cell x a d * transvection i j (-t)) c b = _
  by_cases hc : c = i <;> by_cases hb : b = j <;> simp [hc, hb, cell]
  all_goals ring

theorem pair_scaleU (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atU (scale i t)) x p q = (if p.1 = i then (t : ℂ) else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atU]
  change (diagonal (fun z => (diagEntry i t z : ℂ)) *
    Matrix.of (fun z (_ : D) => x (z,b) (c,d))) a d = _
  rw [diagonal_mul]
  by_cases ha : a = i <;> simp [diagEntry, ha]

theorem pair_scaleW (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atW (scale i t)) x p q = (if q.2 = i then (t : ℂ)⁻¹ else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atW]
  change (∑ k, diagonal (fun z => (diagEntry i t z : ℂ)⁻¹) k d * x (a,b) (c,k)) = _
  simp [diagonal_apply, ite_mul]
  by_cases hd : d = i <;> simp [diagEntry, hd]

theorem pair_scaleV (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atV (scale i t)) x p q = (if q.1 = i then (t : ℂ) else 1) *
      (if p.2 = i then (t : ℂ)⁻¹ else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atV]
  change (diagonal (fun z => (diagEntry i t z : ℂ)) * cell x a d *
    diagonal (fun z => (diagEntry i t z : ℂ)⁻¹)) c b = _
  rw [mul_diagonal, diagonal_mul]
  by_cases hc : c = i <;> by_cases hb : b = i <;> simp [hc,hb,diagEntry,cell,mul_right_comm]
  all_goals ring

theorem pair_shear_poly (n i j : D) (h : i ≠ j) (x : P) (p q : I) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = pair (place n (shear i j h t)) x p q := by
  fin_cases n
  · refine ⟨C (x p q) + X * C (if p.1 = i then x (j,p.2) q else 0), ?_⟩
    intro t
    change _ = pair (atU _) x p q
    rw [pair_shearU]
    simp only [eval_add, eval_mul, eval_X, eval_C, mul_ite, mul_zero]
  · refine ⟨C (x p q) +
      X * C ((if q.1 = i then x p (j,q.2) else 0) - (if p.2 = j then x (p.1,i) q else 0)) -
      X^2 * C (if q.1 = i ∧ p.2 = j then x (p.1,i) (j,q.2) else 0), ?_⟩
    intro t
    change _ = pair (atV _) x p q
    rw [pair_shearV]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  · refine ⟨C (x p q) - X * C (if q.2 = j then x p (q.1,i) else 0), ?_⟩
    intro t
    change _ = pair (atW _) x p q
    rw [pair_shearW]
    simp only [eval_sub, eval_mul, eval_X, eval_C, mul_ite, mul_zero]

theorem pair_scale_poly (n i : D) (x : P) (p q : I) :
    ∃ f : Polynomial ℂ, ∀ t : ℂˣ,
      f.eval (t : ℂ) = (t : ℂ) * pair (place n (scale i t)) x p q := by
  fin_cases n
  · refine ⟨(if p.1 = i then X^2 else X) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atU _) x p q
    rw [pair_scaleU]
    by_cases hp : p.1 = i <;> simp [hp, pow_two, mul_assoc]
    all_goals ring
  · refine ⟨(if q.1 = i then (if p.2 = i then X else X^2)
      else (if p.2 = i then 1 else X)) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atV _) x p q
    rw [pair_scaleV]
    by_cases hq : q.1 = i <;> by_cases hp : p.2 = i <;>
      simp [hp,hq,pow_two,← mul_assoc]
    all_goals ring
  · refine ⟨(if q.2 = i then 1 else X) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atW _) x p q
    rw [pair_scaleW]
    by_cases hq : q.2 = i <;> simp [hq]
    all_goals ring

end
end BR.Act

end

section

namespace BR.Borel

open Filter

theorem op_polynomial (f : D) (p : Op) :
    PolynomialOrbit (fun z => Act.pair (place f (p.run z))) := by
  have hr (i j : D) (hij : i ≠ j) :
      PolynomialOrbit (fun z => Act.pair (place f (shear i j hij z))) := by
    refine ⟨0, fun x i' j' => ?_⟩
    obtain ⟨F, hF⟩ := Act.pair_shear_poly f i j hij x i' j'
    exact ⟨F, fun z _ => by simpa only [pow_zero, one_mul] using hF z⟩
  cases p with
  | u02 => exact hr 0 2 (by decide)
  | u01 => exact hr 0 1 (by decide)
  | u12 => exact hr 1 2 (by decide)
  | diag d =>
    refine ⟨1, fun x i j => ?_⟩
    obtain ⟨F, hF⟩ := Act.pair_scale_poly f d x i j
    exact ⟨F, fun z hz => by simpa only [Op.run, coe_asUnit hz, pow_one] using hF (asUnit z)⟩

theorem triple_orbit_limit (f : D) (p : Op) {e : Triple} (he : Feasible e) :
    ∃ w : Triple, ∀ a b : ℂ, a ≠ 0 →
      TripleLimit atTop (fun n : ℕ => Act.triple (place f (p.run (a*n+b))) e) w := by
  obtain ⟨A, hA⟩ := orbit_plane_limit (op_polynomial f p) he.1.1
  obtain ⟨B, hB⟩ := orbit_plane_limit (op_polynomial (f+2) p) he.2.1.1
  obtain ⟨C, hC⟩ := orbit_plane_limit (op_polynomial ((f+2)+2) p) he.2.2.1.1
  refine ⟨⟨A,B,C⟩, fun a b ha => ⟨hA a b ha, ?_, ?_⟩⟩
  · change PlaneLimit atTop (fun n : ℕ => Act.plane (Act.rotG (Act.place f (p.run (a*n+b)))) e.bc) B
    simp only [Act.rotG_place]
    exact hB a b ha
  · change PlaneLimit atTop (fun n : ℕ =>
      Act.plane (Act.rotG (Act.rotG (Act.place f (p.run (a*n+b))))) e.ca) C
    simp only [Act.rotG_place]
    exact hC a b ha

theorem op_affine (p : Op) (s : ℂ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → p.run s * p.run z = p.run (a*z+b) := by
  have hr (i j : D) (hij : i ≠ j) :
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
        shear i j hij s * shear i j hij z = shear i j hij (a*z+b) :=
    ⟨1,s,one_ne_zero, fun z _ => by rw [shear_add, one_mul, add_comm]⟩
  cases p with
  | u02 => exact hr 0 2 (by decide)
  | u01 => exact hr 0 1 (by decide)
  | u12 => exact hr 1 2 (by decide)
  | diag d =>
    refine ⟨(asUnit s : ℂ), 0, Units.ne_zero _, fun z hz => ?_⟩
    change scale d (asUnit s) * scale d (asUnit z) = scale d (asUnit (_*z+0))
    rw [scale_mul, add_zero]
    congr 1
    apply Units.ext
    rw [Units.val_mul, coe_asUnit hz, coe_asUnit (mul_ne_zero (Units.ne_zero _) hz)]

theorem limit_map {v : ℕ → Triple} {w : Triple} (H : TripleLimit atTop v w) (g : Act.G) :
    TripleLimit atTop (fun n => Act.triple g (v n)) (Act.triple g w) :=
  ⟨H.1.map _, H.2.1.map _, H.2.2.map _⟩

theorem limit_unique {u v : ℕ → Triple} {w w' : Triple}
    (h : TripleLimit atTop u w) (h' : TripleLimit atTop v w') (he : u =ᶠ[atTop] v) : w = w' := by
  apply TripleLimit.unique (e := v) _ h'
  exact ⟨h.1.congr (he.mono fun _ hv => congrArg Triple.ab hv),
    h.2.1.congr (he.mono fun _ hv => congrArg Triple.bc hv),
    h.2.2.congr (he.mono fun _ hv => congrArg Triple.ca hv)⟩

end BR.Borel

end

section

namespace BR.Act
noncomputable section

private theorem sum_rotate (f : I → I → I → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

def rotT : T ≃ₗ[ℂ] T where
  toFun x j k i := x i j k
  invFun x i j k := x j k i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotT_act3 (a b c : GI) (x : T) :
    rotT (act3 a b c x) = act3 b c a (rotT x) := by
  funext q r p
  change act3 a b c x p q r = act3 b c a (rotT x) q r p
  simp only [act3_apply, Finset.mul_sum]
  rw [sum_rotate]
  simp only [rotT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_left_comm,
    mul_comm, mul_assoc]

theorem rotT_tensor (g : G) (x : T) : rotT (tensor g x) = tensor (rotG g) (rotT x) :=
  rotT_act3 _ _ _ _

theorem slice_act3 (a b c : GI) (x : T) (r : I) :
    (fun p q => act3 a b c x p q r) =
      ∑ k, c.val r k • act2 a b (fun p q => x p q k) := by
  funext p q
  simp only [act3_apply, act2_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  rw [sum_rotate]
  simp only [mul_left_comm, mul_comm, mul_assoc]

private theorem slice_act_mem (a b c : GI) (E : Plane) (x : T)
    (hx : ∀ r, (fun p q => x p q r) ∈ E) (r : I) :
    (fun p q => act3 a b c x p q r) ∈ E.map (act2 a b).toLinearMap := by
  rw [slice_act3]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ⟨_, hx k, rfl⟩)

private theorem act3_sym23 (a b : GI) (x : T) (h : ∀ p q r, x p q r = x p r q)
    (p q r : I) : act3 a b b x p q r = act3 a b b x p r q := by
  simp only [act3_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j k]
  ring

private theorem act3_sym13 (a b : GI) (x : T) (h : ∀ p q r, x p q r = x r q p)
    (p q r : I) : act3 a b a x p q r = act3 a b a x r q p := by
  change rotT (act3 a b a x) q r p = rotT (act3 a b a x) q p r
  rw [rotT_act3]
  exact act3_sym23 b a (rotT x) (fun j k i => h i j k) q r p

theorem prolongA_mem (a b : GI) {E : Plane} {x : T} (hx : x ∈ prolongA E) :
    act3 a b a x ∈ prolongA (E.map (act2 a b).toLinearMap) :=
  ⟨slice_act_mem _ _ _ _ _ hx.1, act3_sym13 _ _ _ hx.2⟩

theorem prolongB_mem (a b : GI) {E : Plane} {x : T} (hx : x ∈ prolongB E) :
    act3 a b b x ∈ prolongB (E.map (act2 a b).toLinearMap) :=
  ⟨slice_act_mem _ _ _ _ _ hx.1, act3_sym23 _ _ _ hx.2⟩

theorem rotT_joint {e : Triple} {x : T} (hx : x ∈ joint e.ab e.bc e.ca) :
    rotT x ∈ joint e.bc e.ca e.ab := ⟨hx.2.1, hx.2.2, hx.1⟩

theorem tensor_joint (g : G) {e : Triple} {x : T} (hx : x ∈ joint e.ab e.bc e.ca) :
    tensor g x ∈ joint (triple g e).ab (triple g e).bc (triple g e).ca := by
  refine ⟨slice_act_mem _ _ _ _ _ hx.1, ?_, ?_⟩
  · intro p
    change (fun q r => rotT (tensor g x) q r p) ∈ plane (rotG g) e.bc
    rw [rotT_tensor]
    exact slice_act_mem _ _ _ _ (rotT x) hx.2.1 p
  · intro q
    change (fun r p => rotT (rotT (tensor g x)) r p q) ∈ plane (rotG (rotG g)) e.ca
    rw [rotT_tensor, rotT_tensor]
    exact slice_act_mem _ _ _ _ (rotT (rotT x)) hx.2.2 q

private theorem dim_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V ≃ₗ[ℂ] V) (X Y : Submodule ℂ V) (h : ∀ x ∈ X, f x ∈ Y) :
    Module.finrank ℂ X ≤ Module.finrank ℂ Y := by
  rw [← f.finrank_map_eq X]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem plane_dim (g : G) (E : Plane) : Module.finrank ℂ (plane g E) = Module.finrank ℂ E :=
  (pair g).finrank_map_eq E

theorem plane_inv_apply (g : G) (E : Plane) : plane g⁻¹ (plane g E) = E := by
  rw [← plane_mul, inv_mul_cancel, plane_one]

theorem triple_inv_apply (g : G) (e : Triple) : triple g⁻¹ (triple g e) = e := by
  rw [← triple_mul, inv_mul_cancel, triple_one]

theorem prolongA_dim (g : G) (E : Plane) :
    Module.finrank ℂ (prolongA (plane g E)) = Module.finrank ℂ (prolongA E) := by
  have mono (f : G) (X : Plane) :
      Module.finrank ℂ (prolongA X) ≤ Module.finrank ℂ (prolongA (plane f X)) :=
    dim_le (act3 (factor f.1 f.2.1) (factor f.2.1 f.2.2) (factor f.1 f.2.1)) _ _
      (fun _ hx => prolongA_mem _ _ hx)
  refine le_antisymm ?_ (mono g E)
  have back := mono g⁻¹ (plane g E)
  rwa [plane_inv_apply] at back

theorem prolongB_dim (g : G) (E : Plane) :
    Module.finrank ℂ (prolongB (plane g E)) = Module.finrank ℂ (prolongB E) := by
  have mono (f : G) (X : Plane) :
      Module.finrank ℂ (prolongB X) ≤ Module.finrank ℂ (prolongB (plane f X)) :=
    dim_le (act3 (factor f.1 f.2.1) (factor f.2.1 f.2.2) (factor f.2.1 f.2.2)) _ _
      (fun _ hx => prolongB_mem _ _ hx)
  refine le_antisymm ?_ (mono g E)
  have back := mono g⁻¹ (plane g E)
  rwa [plane_inv_apply] at back

theorem joint_dim (g : G) (e : Triple) :
    Module.finrank ℂ (joint (triple g e).ab (triple g e).bc (triple g e).ca) =
    Module.finrank ℂ (joint e.ab e.bc e.ca) := by
  have mono (f : G) (d : Triple) : Module.finrank ℂ (joint d.ab d.bc d.ca) ≤
      Module.finrank ℂ (joint (triple f d).ab (triple f d).bc (triple f d).ca) :=
    dim_le (tensor f) _ _ (fun _ hx => tensor_joint f hx)
  refine le_antisymm ?_ (mono g e)
  have back := mono g⁻¹ (triple g e)
  rwa [triple_inv_apply] at back

theorem rot_joint_dim (e : Triple) :
    Module.finrank ℂ (joint e.bc e.ca e.ab) = Module.finrank ℂ (joint e.ab e.bc e.ca) := by
  have mono (d : Triple) : Module.finrank ℂ (joint d.ab d.bc d.ca) ≤
      Module.finrank ℂ (joint d.bc d.ca d.ab) :=
    dim_le rotT _ _ (fun _ hx => rotT_joint hx)
  exact le_antisymm ((mono (rot e)).trans (mono (rot (rot e)))) (mono e)

theorem rot_feasible {e : Triple} (h : Feasible e) : Feasible (rot e) :=
  ⟨h.2.1, h.2.2.1, h.1, (rot_joint_dim e).symm ▸ h.2.2.2⟩

end
end BR.Act

end

section

namespace BR.Act
noncomputable section

theorem goodPair (g : G) {E : Plane} (h : GoodPair E) : GoodPair (plane g E) :=
  ⟨(plane_dim g E).trans h.1, slice_mem_plane g h.2.1,
    (prolongA_dim g E).symm ▸ h.2.2.1, (prolongB_dim g E).symm ▸ h.2.2.2⟩

theorem feasible (g : G) {e : Triple} (he : Feasible e) : Feasible (triple g e) :=
  ⟨goodPair g he.1, goodPair (rotG g) he.2.1, goodPair (rotG (rotG g)) he.2.2.1,
    (joint_dim g e).symm ▸ he.2.2.2⟩

theorem feasible_iff (g : G) (e : Triple) : Feasible (triple g e) ↔ Feasible e :=
  ⟨fun h => by simpa only [triple_inv_apply] using (feasible g⁻¹ h),
    feasible g⟩

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem matMul_slice (s : I) : (fun p q => matMul p q s) = slice s.2 s.1 := by
  funext p q
  simp only [matMul, slice, and_comm, and_left_comm, and_assoc, eq_comm]

theorem tensor_matMul (g : G) : tensor g matMul = matMul := by
  have cut (r : I) : (fun p q => tensor g matMul p q r) =
      ∑ k : I, (factor g.2.2 g.1).val r k • pair g (slice k.2 k.1) := by
    change (fun p q => act3 _ _ _ matMul p q r) = _
    rw [slice_act3]
    simp only [matMul_slice, pair]
  funext ⟨a,b⟩ ⟨c,d⟩ ⟨l,m⟩
  have hv := congrFun (congrFun (cut (l,m)) (a,b)) (c,d)
  change tensor g matMul (a,b) (c,d) (l,m) = _ at hv
  rw [hv]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, factor_entry, pair_slice_entry,
    Fintype.sum_prod_type]
  by_cases he : b = c
  · subst c
    simp only [if_true]
    calc
      _ = (g.2.2.val * g.2.2.inv) l d * (g.1.val * g.1.inv) a m := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by
        rw [g.2.2.val_inv, g.1.val_inv]
        simp [Matrix.one_apply, matMul, eq_comm, mul_ite, ite_and]
        split_ifs <;> rfl
  · simp [he, matMul]

end
end BR.Act

end

section

open Filter Set Topology
open scoped InnerProductSpace

namespace BR

theorem exists_compact_frames (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (r : ℕ) :
    ∃ K : Set (Fin r → V), IsCompact K ∧ (∀ v ∈ K, LinearIndependent ℂ v) ∧
      ∀ S : Submodule ℂ V, r ≤ Module.finrank ℂ S → ∃ v ∈ K, ∀ i, v i ∈ S := by
  classical
  let H := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let g : H ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq H V finrank_euclideanSpace_fin
  let O : Set (Fin r → H) := {u | Orthonormal ℂ u}
  have hc : IsClosed O := by
    have heq : O = ⋂ i, ⋂ j, {u : Fin r → H | ⟪u i, u j⟫_ℂ =
        (if i = j then (1 : ℂ) else 0)} := by
      ext u
      simp [O, orthonormal_iff_ite]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hk : IsCompact O := by
    apply (isCompact_pi_infinite (fun _ : Fin r => isCompact_closedBall (0 : H) 1)).of_isClosed_subset hc
    intro u hu i
    simp [Metric.mem_closedBall, dist_zero_right, (show Orthonormal ℂ u from hu).norm_eq_one i]
  let f : (Fin r → H) → (Fin r → V) := fun u => g ∘ u
  have hf : Continuous f := continuous_pi fun i =>
    g.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply i)
  refine ⟨f '' O, hk.image hf, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (show Orthonormal ℂ u from hu).linearIndependent.map' g.toLinearMap g.ker
  · intro S hS
    let W := S.map g.symm.toLinearMap
    have hW : r ≤ Module.finrank ℂ W := (g.symm.finrank_map_eq S).symm ▸ hS
    let b := stdOrthonormalBasis ℂ W
    let u : Fin r → H := fun i => (b (Fin.castLE hW i)).val
    have hu : Orthonormal ℂ u :=
      (b.orthonormal.comp (Fin.castLE hW) (Fin.castLE_injective hW)).comp_linearIsometry W.subtypeₗᵢ
    refine ⟨f u, ⟨u, hu, rfl⟩, fun i => ?_⟩
    exact (S.mem_map_equiv (e := g.symm)).mp ((b (Fin.castLE hW i)).property)

theorem finrank_le_of_limit_incidence {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {l : Filter α} [l.NeBot] {S : α → Submodule ℂ V} {W : Submodule ℂ V}
    {r : ℕ} (hd : ∀ᶠ t in l, r ≤ Module.finrank ℂ (S t))
    (hm : ∀ (l' : Filter α) [l'.NeBot], l' ≤ l → ∀ {x : α → V} {y : V},
      Tendsto x l' (𝓝 y) → (∀ᶠ t in l', x t ∈ S t) → y ∈ W) :
    r ≤ Module.finrank ℂ W := by
  classical
  obtain ⟨K, hK, hInd, hFrame⟩ := exists_compact_frames V r
  let u (t : α) : Fin r → V :=
    if h : ∃ v ∈ K, ∀ i, v i ∈ S t then h.choose else 0
  have hu : ∀ᶠ t in l, u t ∈ K ∧ ∀ i, u t i ∈ S t := by
    filter_upwards [hd] with t ht
    have h := hFrame (S t) ht
    simpa only [u, dif_pos h] using h.choose_spec
  obtain ⟨v, hv, hcl⟩ := hK.exists_mapClusterPt_of_frequently ((hu.mono fun _ h => h.1).frequently)
  obtain ⟨l', hll, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hmem : ∀ i, v i ∈ W := fun i => hm l' hll (tendsto_pi_nhds.mp hlim i)
    ((hu.filter_mono hll).mono fun _ h => h.2 i)
  have hs : Submodule.span ℂ (Set.range v) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have heq : r = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
    simpa only [Set.finrank, Fintype.card_fin] using
      linearIndependent_iff_card_eq_finrank_span.mp (hInd v hv)
  exact heq.le.trans (Submodule.finrank_mono hs)

end BR

end

section

open Filter Set Topology
open OMA.S_aist_border_rank_3x3_matrix_multiplication

namespace BR

def PairRanks (E : Plane) : Prop :=
  Module.finrank ℂ E = 16 ∧ 16 ≤ Module.finrank ℂ (prolongA E) ∧
    16 ≤ Module.finrank ℂ (prolongB E)

def TensorFeasible (v : T) (e : Triple) : Prop :=
  PairRanks e.ab ∧ PairRanks e.bc ∧ PairRanks e.ca ∧
    16 ≤ Module.finrank ℂ (joint e.ab e.bc e.ca) ∧ v ∈ joint e.ab e.bc e.ca

variable {α : Type*} {l : Filter α}

private theorem tendsto_coord {u : α → T} {v : T} (h : Tendsto u l (𝓝 v)) (p q r : I) :
    Tendsto (fun t => u t p q r) l (𝓝 (v p q r)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p) q) r

private theorem ab_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (r : I)
    (hu : ∀ᶠ t in l, (fun p q => u t p q r) ∈ E t) : (fun p q => v p q r) ∈ W :=
  h.mem (tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => tendsto_coord hv p q r) hu

theorem prolongA_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (hu : ∀ᶠ t in l, u t ∈ prolongA (E t)) :
    v ∈ prolongA W :=
  ⟨fun r => ab_mem_limit h hv r (hu.mono fun _ ht => ht.1 r), fun p q r =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_coord hv p q r) (tendsto_coord hv r q p)
      (hu.mono fun _ ht => ht.2 p q r)⟩

theorem prolongB_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (hu : ∀ᶠ t in l, u t ∈ prolongB (E t)) :
    v ∈ prolongB W :=
  ⟨fun r => ab_mem_limit h hv r (hu.mono fun _ ht => ht.1 r), fun p q r =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_coord hv p q r) (tendsto_coord hv p r q)
      (hu.mono fun _ ht => ht.2 p q r)⟩

theorem joint_mem_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v))
    (hu : ∀ᶠ t in l, u t ∈ joint (e t).ab (e t).bc (e t).ca) : v ∈ joint w.ab w.bc w.ca :=
  ⟨fun r => ab_mem_limit h.1 hv r (hu.mono fun _ ht => ht.1 r),
    fun p => h.2.1.mem (tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun r =>
      tendsto_coord hv p q r) (hu.mono fun _ ht => ht.2.1 p),
    fun q => h.2.2.mem (tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun p =>
      tendsto_coord hv p q r) (hu.mono fun _ ht => ht.2.2 q)⟩

theorem pairRanks_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    (hd : ∀ᶠ t in l, PairRanks (E t)) : PairRanks W :=
  ⟨h.finrank,
    finrank_le_of_limit_incidence (hd.mono fun _ ht => ht.2.1)
      (fun _ _ hl _ _ => prolongA_mem_limit (h.mono hl)),
    finrank_le_of_limit_incidence (hd.mono fun _ ht => ht.2.2)
      (fun _ _ hl _ _ => prolongB_mem_limit (h.mono hl))⟩

theorem joint_finrank_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {r : ℕ} (hd : ∀ᶠ t in l, r ≤ Module.finrank ℂ (joint (e t).ab (e t).bc (e t).ca)) :
    r ≤ Module.finrank ℂ (joint w.ab w.bc w.ca) :=
  finrank_le_of_limit_incidence hd fun _ _ hl _ _ =>
    joint_mem_limit (e := e) (w := w) ⟨h.1.mono hl, h.2.1.mono hl, h.2.2.mono hl⟩

theorem tensorFeasible_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v))
    (he : ∀ᶠ t in l, TensorFeasible (u t) (e t)) : TensorFeasible v w :=
  ⟨pairRanks_limit h.1 (he.mono fun _ ht => ht.1),
    pairRanks_limit h.2.1 (he.mono fun _ ht => ht.2.1),
    pairRanks_limit h.2.2 (he.mono fun _ ht => ht.2.2.1),
    joint_finrank_limit h (he.mono fun _ ht => ht.2.2.2.1),
    joint_mem_limit h hv (he.mono fun _ ht => ht.2.2.2.2)⟩

theorem feasible_iff_tensorFeasible (w : Triple) : Feasible w ↔ TensorFeasible matMul w := by
  have hab (r : I) : (fun p q => matMul p q r) = slice r.2 r.1 := by
    funext p q
    simp only [slice, matMul]
    split_ifs <;> grind
  have hbc (p : I) : (fun q r => matMul p q r) = slice p.2 p.1 := by
    funext q r
    simp only [slice, matMul]
    split_ifs <;> grind
  have hca (q : I) : (fun r p => matMul p q r) = slice q.2 q.1 := by
    funext r p
    simp only [slice, matMul]
    split_ifs <;> grind
  have hj : matMul ∈ joint w.ab w.bc w.ca ↔
      (∀ i k, slice i k ∈ w.ab) ∧ (∀ i k, slice i k ∈ w.bc) ∧ (∀ i k, slice i k ∈ w.ca) := by
    change ((∀ r, (fun p q => matMul p q r) ∈ w.ab) ∧ (∀ p, (fun q r => matMul p q r) ∈ w.bc) ∧
      (∀ q, (fun r p => matMul p q r) ∈ w.ca)) ↔ _
    exact ⟨fun ⟨ha, hb, hc⟩ =>
      ⟨fun i k => (congrArg (· ∈ w.ab) (hab (k, i))).mp (ha (k, i)),
       fun i k => (congrArg (· ∈ w.bc) (hbc (k, i))).mp (hb (k, i)),
       fun i k => (congrArg (· ∈ w.ca) (hca (k, i))).mp (hc (k, i))⟩,
      fun ⟨ha, hb, hc⟩ =>
      ⟨fun r => (congrArg (· ∈ w.ab) (hab r)).mpr (ha r.2 r.1),
       fun p => (congrArg (· ∈ w.bc) (hbc p)).mpr (hb p.2 p.1),
       fun q => (congrArg (· ∈ w.ca) (hca q)).mpr (hc q.2 q.1)⟩⟩
  unfold Feasible GoodPair TensorFeasible PairRanks
  rw [hj]
  tauto

theorem feasible_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    (he : ∀ᶠ t in l, Feasible (e t)) : Feasible w :=
  (feasible_iff_tensorFeasible w).mpr <| tensorFeasible_limit h tendsto_const_nhds
    (he.mono fun t ht => (feasible_iff_tensorFeasible (e t)).mp ht)

theorem exists_subseq_tripleLimit (e : ℕ → Triple)
    (hd : ∀ n, Module.finrank ℂ (e n).ab = 16 ∧ Module.finrank ℂ (e n).bc = 16 ∧
      Module.finrank ℂ (e n).ca = 16) :
    ∃ (w : Triple) (φ : ℕ → ℕ), StrictMono φ ∧ TripleLimit atTop (e ∘ φ) w := by
  obtain ⟨K, hK, hInd, hFrame⟩ := exists_compact_frames P 16
  have rep (S : Plane) (hS : Module.finrank ℂ S = 16) :
      ∃ v ∈ K, S = Submodule.span ℂ (Set.range v) := by
    obtain ⟨v, hv, hs⟩ := hFrame S hS.ge
    refine ⟨v, hv, (Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hs)) ?_).symm⟩
    have hdim := linearIndependent_iff_card_eq_finrank_span.mp (hInd v hv)
    simpa only [Set.finrank, Fintype.card_fin, hS] using hdim.le
  choose a ha hsa using fun n => rep (e n).ab (hd n).1
  choose b hb hsb using fun n => rep (e n).bc (hd n).2.1
  choose c hc hsc using fun n => rep (e n).ca (hd n).2.2
  let u n := (a n, b n, c n)
  have hu (n : ℕ) : u n ∈ K ×ˢ (K ×ˢ K) := ⟨ha n, hb n, hc n⟩
  obtain ⟨v, hv, φ, hφ, ht⟩ := (hK.prod (hK.prod hK)).tendsto_subseq hu
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp ht
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 v.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto v).comp ht
  have hc' : Tendsto (c ∘ φ) atTop (𝓝 v.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto v).comp ht
  exact ⟨⟨Submodule.span ℂ (Set.range v.1), Submodule.span ℂ (Set.range v.2.1),
    Submodule.span ℂ (Set.range v.2.2)⟩, φ, hφ,
    ⟨a ∘ φ, v.1, .of_forall fun n => hsa (φ n), rfl, hInd _ hv.1, ha'⟩,
    ⟨b ∘ φ, v.2.1, .of_forall fun n => hsb (φ n), rfl, hInd _ hv.2.1, hb'⟩,
    ⟨c ∘ φ, v.2.2, .of_forall fun n => hsc (φ n), rfl, hInd _ hv.2.2, hc'⟩⟩

theorem exists_subseq_tensorFeasible {v : ℕ → T} {y : T} {e : ℕ → Triple}
    (hv : Tendsto v atTop (𝓝 y)) (he : ∀ n, TensorFeasible (v n) (e n)) :
    ∃ (w : Triple) (φ : ℕ → ℕ), StrictMono φ ∧ TripleLimit atTop (e ∘ φ) w ∧
      Tendsto (v ∘ φ) atTop (𝓝 y) ∧ TensorFeasible y w := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_subseq_tripleLimit e
    (fun n => ⟨(he n).1.1, (he n).2.1.1, (he n).2.2.1.1⟩)
  have ht := hv.comp hφ.tendsto_atTop
  exact ⟨w, φ, hφ, hw, ht, tensorFeasible_limit hw ht (.of_forall fun n => he (φ n))⟩

theorem exists_feasible_of_tendsto {v : ℕ → T} {e : ℕ → Triple}
    (hv : Tendsto v atTop (𝓝 matMul)) (he : ∀ n, TensorFeasible (v n) (e n)) :
    ∃ w : Triple, Feasible w := by
  obtain ⟨w, _, _, _, _, hw⟩ := exists_subseq_tensorFeasible hv he
  exact ⟨w, (feasible_iff_tensorFeasible w).mpr hw⟩

end BR

end

section

namespace BR

open Filter

def BorelAt (f : D) (e : Triple) : Prop :=
  (∀ i j : D, ∀ h : i < j, ∀ z : ℂ, Act.triple (Act.place f (Act.shear i j h.ne z)) e = e) ∧
  ∀ i : D, ∀ z : ℂˣ, Act.triple (Act.place f (Act.scale i z)) e = e

namespace Borel

theorem one_parameter : CanFix Act.triple Feasible := by
  intro f p e he
  obtain ⟨w, hw⟩ := triple_orbit_limit f p he
  let v (z : ℂ) := Act.triple (place f (p.run z)) e
  have hnat : TripleLimit atTop (fun n : ℕ => v n) w := by
    simpa only [one_mul, add_zero] using hw 1 0 one_ne_zero
  refine ⟨w, feasible_limit hnat (.of_forall fun _ => Act.feasible _ he), ?_, ?_⟩
  · intro s
    obtain ⟨a, b, ha, hs⟩ := op_affine p s
    apply limit_unique (limit_map hnat _) (hw a b ha)
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    change Act.triple (place f (p.run s)) (Act.triple (place f (p.run n)) e) =
      Act.triple (place f (p.run (a*n+b))) e
    rw [← Act.triple_mul, ← place_mul, hs n (by exact_mod_cast hn)]
  · intro k q hq s
    exact limit_unique (limit_map hnat _) hnat (.of_forall fun n => hq n s)

theorem at_iff {e : Triple} {f : D} : BorelAt f e ↔ ∀ p, Fixed Act.triple f p e := by
  constructor
  · intro h p z
    cases p with
    | u02 => exact h.1 0 2 (by decide) z
    | u01 => exact h.1 0 1 (by decide) z
    | u12 => exact h.1 1 2 (by decide) z
    | diag d => exact h.2 d (asUnit z)
  · intro h
    constructor
    · intro i j hij z
      have roots : ∀ a b : D, a < b → (a=0 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) := by decide
      rcases roots i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h .u02 z
      · exact h .u01 z
      · exact h .u12 z
    · intro d z
      simpa only [Op.run, asUnit_coe] using h (.diag d) (z : ℂ)

theorem rotated (f : D) {e : Triple} (h : BorelAt (f+1) e) : BorelAt f (Act.rot e) := by
  apply at_iff.mpr
  intro p z
  have rot_place (g : MatrixUnit) : Act.rotG (place (f+1) g) = place f g := by
    fin_cases f <;> rfl
  simpa only [Act.rot_triple, rot_place] using congrArg Act.rot (at_iff.mp h p z)

end Borel

theorem fix_B_first {e : Triple} (he : Feasible e) (S : Set D) (hS : 0 ∉ S)
    (hfix : ∀ k ∈ S, BorelAt k e) :
    ∃ w : Triple, Feasible w ∧ BorelAt 0 w ∧ ∀ k ∈ S, BorelAt k w := by
  obtain ⟨w, hw, hrest, hnew⟩ := Borel.fixFactor Act.triple Act.triple_mul Feasible
    Borel.one_parameter 0 S hS he (fun k hk => Borel.at_iff.mp (hfix k hk))
  exact ⟨w, hw, Borel.at_iff.mpr hnew, fun k hk => Borel.at_iff.mpr (hrest k hk)⟩

theorem exists_borel_fixed (h : ∃ e : Triple, Feasible e) :
    ∃ w : Triple, Feasible w ∧ ∀ f : D, BorelAt f w := by
  obtain ⟨e, he⟩ := h
  obtain ⟨u, hu, hu0, _⟩ := fix_B_first he ∅ (by simp) (by simp)
  have hu2 : BorelAt 2 (Act.rot u) := Borel.rotated 2 hu0
  obtain ⟨v, hv, hv0, hv2⟩ := fix_B_first (Act.rot_feasible hu) {2} (by decide)
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hu2)
  have hv1 : BorelAt 1 (Act.rot v) := Borel.rotated 1 (hv2 2 rfl)
  have hv2' : BorelAt 2 (Act.rot v) := Borel.rotated 2 hv0
  obtain ⟨w, hw, hw0, hw12⟩ := fix_B_first (Act.rot_feasible hv) {1,2} (by decide)
    (by intro k hk; rcases hk with (rfl | rfl); exacts [hv1, hv2'])
  refine ⟨Act.rot w, Act.rot_feasible hw, fun f => Borel.rotated f ?_⟩
  fin_cases f
  · exact hw12 1 (by decide)
  · exact hw12 2 (by decide)
  · exact hw0

end BR

end

section

namespace BR.Act
noncomputable section

private theorem mem_of_fixed_plane {g : G} {E : Plane} (h : plane g E = E)
    {x : P} (hx : x ∈ E) : pair g x ∈ E :=
  h ▸ (show pair g x ∈ plane g E from ⟨x,hx,rfl⟩)

theorem gridFixed {E : Plane}
    (hd : ∀ (n i : D) (t : ℂˣ), plane (place n (scale i t)) E = E)
    (hs : ∀ (n i j : D) (h : i < j) (t : ℂ), plane (place n (shear i j h.ne t)) E = E) :
    BR.Grid.Fixed E := by
  constructor
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 0 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleU i (Units.mk0 t ht) x p q).symm
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 1 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleV i (Units.mk0 t ht) x p q).symm
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 2 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleW i (Units.mk0 t ht) x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 0 i j h t) hx using 1
    funext p q
    exact (pair_shearU i j h.ne t x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 1 i j h t) hx using 1
    funext p q
    exact (pair_shearV i j h.ne t x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 2 i j h t) hx using 1
    funext p q
    exact (pair_shearW i j h.ne t x p q).symm

private theorem rot_all (e : Triple) (u : GL3)
    (h : ∀ n : D, triple (place n u) e = e) (n : D) : triple (place n u) (rot e) = rot e := by
  have hr := congrArg rot (h (n+1))
  rw [rot_triple, rotG_place] at hr
  have hn : n+1+2 = n := by fin_cases n <;> rfl
  simpa only [hn] using hr

theorem triple_gridFixed {e : Triple}
    (hd : ∀ (n i : D) (t : ℂˣ), triple (place n (scale i t)) e = e)
    (hs : ∀ (n i j : D) (h : i < j) (t : ℂ), triple (place n (shear i j h.ne t)) e = e) :
    BR.Grid.Fixed e.ab ∧ BR.Grid.Fixed e.bc ∧ BR.Grid.Fixed e.ca := by
  have ab (v : Triple)
      (d : ∀ (i : D) (t : ℂˣ) (n : D), triple (place n (scale i t)) v = v)
      (s : ∀ (i j : D) (h : i < j) (t : ℂ) (n : D),
        triple (place n (shear i j h.ne t)) v = v) : BR.Grid.Fixed v.ab :=
    gridFixed (fun n i t => congrArg Triple.ab (d i t n))
      (fun n i j h t => congrArg Triple.ab (s i j h t n))
  refine ⟨ab e (fun i t n => hd n i t) (fun i j h t n => hs n i j h t), ?_, ?_⟩
  · exact ab (rot e) (fun i t => rot_all e _ (fun n => hd n i t))
      (fun i j h t => rot_all e _ (fun n => hs n i j h t))
  · exact ab (rot (rot e))
      (fun i t => rot_all _ _ (rot_all e _ (fun n => hd n i t)))
      (fun i j h t => rot_all _ _ (rot_all e _ (fun n => hs n i j h t)))

end
end BR.Act

end

section

open Filter Set Matrix Topology

namespace BR.Generic

abbrev L := Fin 16
abbrev Family := L → I → ℂ

def pair (a b : Family) (l : L) : P := fun p q => a l p * b l q

def cube (a b c : Family) (l : L) : T := fun p q r => a l p * b l q * c l r

def IndepPair (a b : Family) : Prop :=
  LinearIndependent ℂ (pair a b) ∧ LinearIndependent ℂ (cube a b a) ∧
    LinearIndependent ℂ (cube a b b)

def Indep (a b c : Family) : Prop :=
  IndepPair a b ∧ IndepPair b c ∧ IndepPair c a ∧ LinearIndependent ℂ (cube a b c)

private def embedLabel (n : ℕ) : I :=
  (⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

private def labelA (l : L) : I := embedLabel (l.val / 4)
private def labelB (l : L) : I := embedLabel (l.val % 4)
private def labelC (l : L) : I := embedLabel ((l.val / 4 + l.val % 4) % 4)

private theorem labelsAB : Function.Injective (fun l => (labelA l, labelB l)) := by
  intro i j
  decide +revert

private theorem labelsBC : Function.Injective (fun l => (labelB l, labelC l)) := by
  intro i j
  decide +revert

private theorem labelsCA : Function.Injective (fun l => (labelC l, labelA l)) := by
  intro i j
  decide +revert

noncomputable def interpolate (f : Family) (u : L → I) (l : L) (p : I) : Polynomial ℂ :=
  (1 - Polynomial.X) * Polynomial.C (f l p) +
    Polynomial.X * Polynomial.C (if u l = p then 1 else 0)

noncomputable def along (f : Family) (u : L → I) (z : ℂ) (l : L) (p : I) : ℂ :=
  (interpolate f u l p).eval z

@[simp] theorem along_zero (f : Family) (u : L → I) : along f u 0 = f := by
  funext l p
  by_cases h : u l = p <;> simp [along, interpolate, h]

private theorem endpoint_pair (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) (r s : L) :
    (if u s = u r then (1 : ℂ) else 0) * (if v s = v r then 1 else 0) =
      (1 : Matrix L L ℂ) r s := by
  by_cases h : r = s
  · simp [h, Matrix.one_apply]
  · by_cases hu : u s = u r
    · have hv : v s ≠ v r := fun e => h (hinj (Prod.ext hu e)).symm
      simp [h, hv]
    · simp [h, hu]

private theorem indep_near {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : ℂ → L → E) (read : E →ₗ[ℂ] (L → ℂ)) (m : Matrix L L (Polynomial ℂ))
    (heval : ∀ z r s, (m r s).eval z = read (f z s) r)
    (hunit : ∀ r s, (m r s).eval 1 = (1 : Matrix L L ℂ) r s) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (f z) := by
  have hM : m.map (Polynomial.eval 1) = 1 := Matrix.ext hunit
  have eval_det (z : ℂ) : m.det.eval z = (m.map (Polynomial.eval z)).det :=
    (Polynomial.evalRingHom z).map_det m
  have hp : m.det.eval 1 ≠ 0 := by
    rw [eval_det, hM, Matrix.det_one]
    exact one_ne_zero
  have hpoly : m.det ≠ 0 := fun h => hp (by simp [h])
  have ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), m.det.eval z ≠ 0 :=
    nhdsNE_le_cofinite (0 : ℂ) (m.det.finite_setOfPred_isRoot hpoly).compl_mem_cofinite
  filter_upwards [ha] with z hz
  have hdet : (m.map (Polynomial.eval z)).det ≠ 0 := by
    rwa [← eval_det]
  apply LinearIndependent.of_comp read
  have heq : read ∘ f z = (m.map (Polynomial.eval z)).col := by
    funext s r
    exact (heval z r s).symm
  rw [heq]
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

private def readPair (u v : L → I) : P →ₗ[ℂ] (L → ℂ) where
  toFun t r := t (u r) (v r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def readCube (u v w : L → I) : T →ₗ[ℂ] (L → ℂ) where
  toFun t r := t (u r) (v r) (w r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pair_near (a b : Family) (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (pair (along a u z) (along b v z)) := by
  let m : Matrix L L (Polynomial ℂ) := fun r s =>
    interpolate a u s (u r) * interpolate b v s (v r)
  apply indep_near _ (readPair u v) m
  · intro z r s
    exact Polynomial.eval_mul
  · intro r s
    simp only [m, interpolate, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, one_mul,
      zero_add]
    exact endpoint_pair u v hinj r s

private theorem cube_near (a b c : Family) (u v w : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      LinearIndependent ℂ (cube (along a u z) (along b v z) (along c w z)) := by
  let m : Matrix L L (Polynomial ℂ) := fun r s =>
    interpolate a u s (u r) * interpolate b v s (v r) * interpolate c w s (w r)
  apply indep_near _ (readCube u v w) m
  · intro z r s
    simp only [m, Polynomial.eval_mul]
    rfl
  · intro r s
    simp only [m, interpolate, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, one_mul,
      zero_add, endpoint_pair u v hinj]
    by_cases h : r = s <;> simp [Matrix.one_apply, h]

private theorem indepPair_near (a b : Family) (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), IndepPair (along a u z) (along b v z) := by
  exact (pair_near a b u v hinj).and
    ((cube_near a b a u v u hinj).and (cube_near a b b u v v hinj))

noncomputable def varyA (a : Family) := along a labelA
noncomputable def varyB (b : Family) := along b labelB
noncomputable def varyC (c : Family) := along c labelC

theorem indep_near_origin (a b c : Family) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Indep (varyA a z) (varyB b z) (varyC c z) := by
  exact (indepPair_near a b labelA labelB labelsAB).and
    ((indepPair_near b c labelB labelC labelsBC).and
      ((indepPair_near c a labelC labelA labelsCA).and
        (cube_near a b c labelA labelB labelC labelsAB)))

end BR.Generic

end

section

open Filter Set Topology

namespace BR.Generic

open OMA.S_aist_border_rank_3x3_matrix_multiplication

noncomputable def tensor (a b c : Family) : T := ∑ l : L, cube a b c l

theorem tensor_apply (a b c : Family) (p q r : I) :
    tensor a b c p q r = ∑ l : L, a l p * b l q * c l r := by
  simp [tensor, cube, Finset.sum_apply]

noncomputable def plane (a b : Family) : Plane := Submodule.span ℂ (Set.range (pair a b))

noncomputable def planes (a b c : Family) : Triple := ⟨plane a b, plane b c, plane c a⟩

private theorem pair_mem (a b : Family) (l : L) : pair a b l ∈ plane a b :=
  Submodule.subset_span (Set.mem_range_self l)

private theorem cube_last (a b c : Family) (l : L) (r : I) :
    (fun p q => cube a b c l p q r) ∈ plane a b := by
  convert (plane a b).smul_mem (c l r) (pair_mem a b l) using 1
  funext p q
  exact mul_comm _ _

private theorem cube_prolongA (a b : Family) (l : L) :
    cube a b a l ∈ prolongA (plane a b) := by
  refine ⟨cube_last a b a l, ?_⟩
  intro p q r
  dsimp [cube]
  ac_rfl

private theorem cube_prolongB (a b : Family) (l : L) :
    cube a b b l ∈ prolongB (plane a b) := by
  refine ⟨cube_last a b b l, ?_⟩
  intro p q r
  dsimp [cube]
  ac_rfl

private theorem cube_joint (a b c : Family) (l : L) :
    cube a b c l ∈ joint (plane a b) (plane b c) (plane c a) := by
  refine ⟨cube_last a b c l, ?_, ?_⟩
  · intro p
    simpa only [cube, mul_assoc, mul_comm, mul_left_comm] using cube_last b c a l p
  · intro q
    simpa only [cube, mul_assoc, mul_comm, mul_left_comm] using cube_last c a b l q

private theorem dim_at_least {v : L → T} {W : Submodule ℂ T} (hi : LinearIndependent ℂ v)
    (hm : ∀ l, v l ∈ W) : 16 ≤ Module.finrank ℂ W := by
  have h : Submodule.span ℂ (Set.range v) ≤ W :=
    Submodule.span_le.mpr fun _ ⟨i, hi'⟩ => hi' ▸ hm i
  simpa only [finrank_span_eq_card hi, Fintype.card_fin] using Submodule.finrank_mono h

theorem ranks_of_indepPair {a b : Family} (h : IndepPair a b) :
    Module.finrank ℂ (plane a b) = 16 ∧
      16 ≤ Module.finrank ℂ (prolongA (plane a b)) ∧
      16 ≤ Module.finrank ℂ (prolongB (plane a b)) := by
  refine ⟨?_, dim_at_least h.2.1 (cube_prolongA a b), dim_at_least h.2.2 (cube_prolongB a b)⟩
  unfold plane
  rw [finrank_span_eq_card (b := pair a b) h.1, Fintype.card_fin]

theorem joint_of_indep {a b c : Family} (h : Indep a b c) :
    16 ≤ Module.finrank ℂ (joint (plane a b) (plane b c) (plane c a)) ∧
      tensor a b c ∈ joint (plane a b) (plane b c) (plane c a) :=
  ⟨dim_at_least h.2.2.2 (cube_joint a b c),
    Submodule.sum_mem _ fun l _ => cube_joint a b c l⟩

private theorem tensor_curve (a b c : Family) :
    Continuous fun z : ℂ => tensor (varyA a z) (varyB b z) (varyC c z) := by
  refine continuous_pi fun p => continuous_pi fun q => continuous_pi fun r => ?_
  simp only [tensor_apply, varyA, varyB, varyC, along]
  fun_prop

private theorem perturb_one (a b c : Family) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ Indep (varyA a z) (varyB b z) (varyC c z) ∧
      dist (tensor (varyA a z) (varyB b z) (varyC c z)) (tensor a b c) < ε := by
  have ht := (tensor_curve a b c).continuousAt (x := (0 : ℂ))
  have hlim : Tendsto (fun z : ℂ => tensor (varyA a z) (varyB b z) (varyC c z))
      (𝓝[≠] 0) (𝓝 (tensor a b c)) := by
    simpa only [varyA, varyB, varyC, along_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
  have hdist := Metric.tendsto_nhds.mp hlim ε hε
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < ε := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (t := {(0 : ℂ)}ᶜ)
      (Metric.ball_mem_nhds (0 : ℂ) hε)] with z hz
    simpa only [dist_zero_right] using Metric.mem_ball.mp hz
  exact (hn.and (hsmall.and ((indep_near_origin a b c).and hdist))).exists

theorem pad_rankLE {k r : ℕ} (hkr : k ≤ r) : RankLE k ⊆ RankLE r := by
  induction hkr with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    rintro t ⟨a, b, c, h⟩
    refine ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, ?_⟩
    intro p q s
    rw [Fin.sum_univ_succ]
    simpa using h p q s

theorem factors_seq {k : ℕ} (hk : k ≤ 16) (h : HasBorderRankLE k) :
    ∃ a b c : ℕ → Family, (∀ n, Indep (a n) (b n) (c n)) ∧
      Tendsto (fun n => tensor (a n) (b n) (c n)) atTop (𝓝 matMul) := by
  have h16 : HasBorderRankLE 16 := closure_mono (pad_rankLE hk) h
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp h16
  change ∀ n, ∃ a b c : Family, ∀ p q r, t n p q r = ∑ l : L, a l p * b l q * c l r at ht
  choose a b c heq using ht
  have ht' (n : ℕ) : t n = tensor (a n) (b n) (c n) := by
    funext p q r
    rw [tensor_apply]
    exact heq n p q r
  choose z _ _ hI hdist using fun n =>
    perturb_one (a n) (b n) (c n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => varyA (a n) (z n), fun n => varyB (b n) (z n),
    fun n => varyC (c n) (z n), hI, hlim.congr_dist ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa only [ht' n, dist_comm] using (hdist n).le

end BR.Generic

end

section

open Filter Topology

namespace BR

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem exists_tensorFeasible_seq (h : HasBorderRankLE 16) :
    ∃ (v : ℕ → T) (e : ℕ → Triple),
      Tendsto v atTop (𝓝 matMul) ∧ ∀ n, TensorFeasible (v n) (e n) := by
  obtain ⟨a, b, c, hI, hlim⟩ := Generic.factors_seq le_rfl h
  refine ⟨_, fun n => Generic.planes (a n) (b n) (c n), hlim, ?_⟩
  intro n
  exact ⟨Generic.ranks_of_indepPair (hI n).1,
    Generic.ranks_of_indepPair (hI n).2.1,
    Generic.ranks_of_indepPair (hI n).2.2.1, Generic.joint_of_indep (hI n)⟩

theorem feasible_of_borderRankLE (h : HasBorderRankLE 16) : ∃ e : Triple, Feasible e := by
  obtain ⟨v, e, hv, he⟩ := exists_tensorFeasible_seq h
  exact exists_feasible_of_tendsto hv he

end BR

end

section

namespace BR

private theorem realized_of_fixed {E : Plane} (h : GoodPair E) (hf : Grid.Fixed E) :
    ∃ f, Realizes E f := by
  obtain ⟨m⟩ := Grid.necessary hf h
  let a := fun i k => (m.point i k).1
  let b := fun i k => (m.point i k).2
  have ha : 16 ≤ FG.total false m.grid := calc
    16 ≤ Module.finrank ℂ (prolongA E) := h.2.2.1
    _ = Module.finrank ℂ (LinearMap.ker (Wedge.mapA E)) := (Wedge.kerEquivA E).finrank_eq.symm
    _ = SC.countA (Match.physical m.grid) :=
      (congrArg (fun S : Plane => Module.finrank ℂ (LinearMap.ker (Wedge.mapA S)))
        m.plane_eq).trans (Wedge.finrank_kerA _ a b m.valid)
    _ = _ := Match.countA _
  have hb : 16 ≤ FG.total true m.grid := calc
    16 ≤ Module.finrank ℂ (prolongB E) := h.2.2.2
    _ = Module.finrank ℂ (LinearMap.ker (Wedge.mapB E)) := (Wedge.kerEquivB E).finrank_eq.symm
    _ = SC.countB (Match.physical m.grid) :=
      (congrArg (fun S : Plane => Module.finrank ℂ (LinearMap.ker (Wedge.mapB S)))
        m.plane_eq).trans (Wedge.finrank_kerB _ a b m.valid)
    _ = _ := Match.countB _
  obtain ⟨f, hg⟩ := FG.classify m.grid m.admissible ha hb
  refine ⟨f, ?_⟩
  have he : E = SC.gridPlane (fun i k => SC.codeCell (Match.physical (FG.candidate f) i k)
      (a i k) (b i k)) := hg ▸ m.plane_eq
  rw [he]
  exact Match.realizes (a := a) (b := b) (by simpa only [← hg] using m.valid)

theorem lower : ¬ OMA.S_aist_border_rank_3x3_matrix_multiplication.HasBorderRankLE 16 := by
  intro h
  obtain ⟨e, he, fixed⟩ := exists_borel_fixed (feasible_of_borderRankLE h)
  obtain ⟨hab, hbc, hca⟩ := Act.triple_gridFixed (e := e)
    (fun n i t => (fixed n).2 i t) (fun n i j hij t => (fixed n).1 i j hij t)
  exact not_feasible_of_realizes (realized_of_fixed he.1 hab)
    (realized_of_fixed he.2.1 hbc) (realized_of_fixed he.2.2.1 hca) he

end BR

end

section

theorem oma_root_main_aist_border_rank_3x3_matrix_multiplication : type_of% @OMA.S_aist_border_rank_3x3_matrix_multiplication.main := by
  exact ⟨OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov.upper, BR.lower⟩

end

theorem OMA.solution : OMA.R_aist_border_rank_3x3_matrix_multiplication_R1.H2 :=
  oma_root_main_aist_border_rank_3x3_matrix_multiplication.2
