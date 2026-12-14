import OMAStatements.S_oeis_a179771
import Mathlib

/-!
Shorter verification of DanielZagaynov's proof (LeftToSolve PR #86804).
The initial state is checked directly, and a traversal of the tree iteration verifies the
finite prefix against one packed natural number.
-/

open OMA.S_oeis_a179771

inductive OMA.T : Type
  | l : OMA.T
  | n : OMA.T → OMA.T → OMA.T
  deriving DecidableEq

open OMA OMA.T

def OMA.sz : OMA.T → ℕ
  | .l => 0
  | .n a b => OMA.sz a + OMA.sz b + 1

def OMA.wd : OMA.T → Word
  | .l => leaf
  | .n a b => fork (OMA.wd a) (OMA.wd b)

def OMA.hb : OMA.T → ℕ
  | .l => 0
  | .n a b => 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1) + (OMA.wd a).bits * 2 ^ (2 * OMA.sz b) + OMA.hb b

def OMA.mir : OMA.T → OMA.T
  | .l => .l
  | .n a b => .n (OMA.mir b) (OMA.mir a)

def OMA.mk (p : OMA.T × OMA.T) : OMA.T := .n p.1 p.2

def OMA.psi : OMA.T → OMA.T → OMA.T × OMA.T
  | .l, .l => (.l, .l)
  | .l, .n s1 s2 => (.l, OMA.mk (OMA.psi s1 s2))
  | .n .l s2, p2 => (OMA.mk (OMA.psi s2 p2), .l)
  | .n (.n u1 u2) s2, p2 => (OMA.mk (OMA.psi u1 u2), OMA.mk (OMA.psi s2 p2))
termination_by a b => OMA.sz a + OMA.sz b
decreasing_by all_goals (simp only [OMA.sz]; omega)

def OMA.phi : OMA.T → OMA.T
  | .l => .n .l .l
  | .n .l q => .n (OMA.phi q) .l
  | .n (.n a b) q => .n (OMA.mk (OMA.psi a b)) (OMA.phi q)

theorem OMA.wd_width (t : OMA.T) : (OMA.wd t).width = 2 * OMA.sz t + 1 := by
  induction t with
  | l => rfl
  | n a b iha ihb => simp only [OMA.wd, OMA.sz, fork, iha, ihb]; ring

theorem OMA.wd_bits (t : OMA.T) : (OMA.wd t).bits = 2 * OMA.hb t := by
  induction t with
  | l => rfl
  | n a b iha ihb =>
    simp only [OMA.wd, OMA.hb, fork, OMA.wd_width, ihb]
    ring

theorem OMA.scan_step (q d : ℕ) (st : List Word) (hq : 1 ≤ q) (hd : d < 4) :
    baseFourScan (4 * q + d) st = baseFourScan q (baseFourStep d st) := by
  have h1 : ¬ (4 * q + d ≤ 2) := by omega
  have h2 : (4 * q + d) / 4 = q := by omega
  have h3 : (4 * q + d) % 4 = d := by omega
  conv_lhs => rw [baseFourScan]
  rw [if_neg h1, h2, h3]

theorem OMA.scan_one (st : List Word) : baseFourScan 1 st = st := by
  rw [baseFourScan]; simp

theorem OMA.scan_psi (a b : OMA.T) : ∀ (p : ℕ) (st : List Word), 1 ≤ p →
    baseFourScan (p * 2 ^ ((OMA.wd a).width + (OMA.wd b).width)
        + ((OMA.wd a).bits * 2 ^ (OMA.wd b).width + (OMA.wd b).bits)) st
      = baseFourScan p (OMA.wd (OMA.mk (OMA.psi a b)) :: st) := by
  induction a, b using OMA.psi.induct with
  | case1 =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).width)
        + ((OMA.wd OMA.T.l).bits * 2 ^ (OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).bits) = 4 * p + 0 := by
      simp only [OMA.wd, leaf]; ring
    rw [e, OMA.scan_step p 0 st hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case2 s1 s2 ih =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd OMA.T.l).width + (OMA.wd (OMA.T.n s1 s2)).width)
        + ((OMA.wd OMA.T.l).bits * 2 ^ (OMA.wd (OMA.T.n s1 s2)).width + (OMA.wd (OMA.T.n s1 s2)).bits)
        = (4 * p + 1) * 2 ^ ((OMA.wd s1).width + (OMA.wd s2).width)
          + ((OMA.wd s1).bits * 2 ^ (OMA.wd s2).width + (OMA.wd s2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih (4 * p + 1) st (by omega), OMA.scan_step p 1 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case3 s2 p2 ih =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd (OMA.T.n OMA.T.l s2)).width + (OMA.wd p2).width)
        + ((OMA.wd (OMA.T.n OMA.T.l s2)).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits)
        = (4 * p + 2) * 2 ^ ((OMA.wd s2).width + (OMA.wd p2).width)
          + ((OMA.wd s2).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih (4 * p + 2) st (by omega), OMA.scan_step p 2 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case4 u1 u2 s2 p2 ih1 ih2 =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd (OMA.T.n (OMA.T.n u1 u2) s2)).width + (OMA.wd p2).width)
        + ((OMA.wd (OMA.T.n (OMA.T.n u1 u2) s2)).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits)
        = ((4 * p + 3) * 2 ^ ((OMA.wd u1).width + (OMA.wd u2).width)
            + ((OMA.wd u1).bits * 2 ^ (OMA.wd u2).width + (OMA.wd u2).bits))
            * 2 ^ ((OMA.wd s2).width + (OMA.wd p2).width)
          + ((OMA.wd s2).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih2 _ st (Nat.succ_le_of_lt (by positivity)), ih1 (4 * p + 3) _ (by omega),
      OMA.scan_step p 3 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]

theorem OMA.scan_phi (m : OMA.T) : ∀ (p : ℕ) (st : List Word), 1 ≤ p →
    baseFourScan (p * 2 ^ (2 * OMA.sz m) + OMA.hb m) (fork leaf leaf :: st)
      = baseFourScan p (OMA.wd (OMA.phi m) :: st) := by
  induction m using OMA.phi.induct with
  | case1 =>
    intro p st hp
    simp [OMA.sz, OMA.hb, OMA.phi, OMA.wd]
  | case2 q ih =>
    intro p st hp
    have e : p * 2 ^ (2 * OMA.sz (OMA.T.n OMA.T.l q)) + OMA.hb (OMA.T.n OMA.T.l q)
        = (4 * p + 2) * 2 ^ (2 * OMA.sz q) + OMA.hb q := by
      simp only [OMA.sz, OMA.hb, OMA.wd, leaf]; ring
    rw [e, ih (4 * p + 2) st (by omega), OMA.scan_step p 2 _ hp (by norm_num)]
    simp [baseFourStep, OMA.phi, OMA.wd]
  | case3 a b q ih =>
    intro p st hp
    have e : p * 2 ^ (2 * OMA.sz (OMA.T.n (OMA.T.n a b) q)) + OMA.hb (OMA.T.n (OMA.T.n a b) q)
        = ((4 * p + 3) * 2 ^ ((OMA.wd a).width + (OMA.wd b).width)
            + ((OMA.wd a).bits * 2 ^ (OMA.wd b).width + (OMA.wd b).bits)) * 2 ^ (2 * OMA.sz q)
          + OMA.hb q := by
      simp only [OMA.sz, OMA.hb, OMA.wd, fork, OMA.wd_width]; ring
    rw [e, ih _ st (Nat.succ_le_of_lt (by positivity)), OMA.scan_psi a b (4 * p + 3) _ (by omega),
      OMA.scan_step p 3 _ hp (by norm_num)]
    simp [baseFourStep, OMA.phi, OMA.wd]

theorem OMA.dig_even (q : ℕ) (hq : 1 ≤ q) : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q) % 2 = 0 := by omega
  have h2 : (2 * q) / 2 = q := by omega
  rw [h1, h2]

theorem OMA.dig_odd (q : ℕ) : Nat.digits 2 (2 * q + 1) = 1 :: Nat.digits 2 q := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2]

theorem OMA.refl_a (t : OMA.T) : ∀ (q : ℕ) (st : List Word), 1 ≤ q →
    (Nat.digits 2 (q * 2 ^ (OMA.wd t).width + (OMA.wd t).bits)).foldl reflectionStep st
      = (Nat.digits 2 q).foldl reflectionStep (OMA.wd (OMA.mir t) :: st) := by
  induction t with
  | l =>
    intro q st hq
    have e : q * 2 ^ (OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).bits = 2 * q := by
      simp only [OMA.wd, leaf]; ring
    rw [e, OMA.dig_even q hq]
    simp [reflectionStep, OMA.mir, OMA.wd]
  | n a b iha ihb =>
    intro q st hq
    have e : q * 2 ^ (OMA.wd (OMA.T.n a b)).width + (OMA.wd (OMA.T.n a b)).bits
        = ((2 * q + 1) * 2 ^ (OMA.wd a).width + (OMA.wd a).bits) * 2 ^ (OMA.wd b).width
          + (OMA.wd b).bits := by
      simp only [OMA.wd, fork]; ring
    rw [e, ihb _ st (Nat.succ_le_of_lt (by positivity)), iha (2 * q + 1) _ (by omega), OMA.dig_odd q]
    simp [reflectionStep, OMA.mir, OMA.wd]

theorem OMA.hb_pos (a b : OMA.T) : 0 < OMA.hb (OMA.T.n a b) := by
  rw [OMA.hb]; positivity

theorem OMA.refl_top (a b : OMA.T) :
    (Nat.digits 2 (OMA.hb (OMA.T.n a b))).foldl reflectionStep [leaf]
      = [OMA.wd (OMA.mir (OMA.T.n a b))] := by
  have hX := OMA.hb_pos a b
  have s1 : (Nat.digits 2 (OMA.hb (OMA.T.n a b))).foldl reflectionStep [leaf]
      = (Nat.digits 2 (2 * OMA.hb (OMA.T.n a b))).foldl reflectionStep [] := by
    rw [OMA.dig_even _ hX]; simp [reflectionStep]
  have e : 2 * OMA.hb (OMA.T.n a b)
      = (1 * 2 ^ (OMA.wd a).width + (OMA.wd a).bits) * 2 ^ (OMA.wd b).width + (OMA.wd b).bits := by
    simp only [OMA.hb, OMA.wd_width, OMA.wd_bits]; ring
  rw [s1, e, OMA.refl_a b _ [] (Nat.succ_le_of_lt (by positivity)), OMA.refl_a a 1 _ le_rfl]
  have d1 : Nat.digits 2 1 = [1] := by
    have := OMA.dig_odd 0
    simpa using this
  rw [d1]
  simp [reflectionStep, OMA.mir, OMA.wd]

theorem OMA.bits_lt (t : OMA.T) : (OMA.wd t).bits < 2 ^ (OMA.wd t).width := by
  induction t with
  | l => simp [OMA.wd, leaf]
  | n a b iha ihb =>
    simp only [OMA.wd, fork]
    have h := Nat.mul_le_mul_right (2 ^ (OMA.wd b).width) (Nat.succ_le_of_lt iha)
    rw [show 1 + (OMA.wd a).width + (OMA.wd b).width = ((OMA.wd a).width + (OMA.wd b).width) + 1 by ring,
      pow_succ, pow_add]
    nlinarith [h, ihb]

theorem OMA.dig_len (a b : OMA.T) :
    (Nat.digits 2 (OMA.hb (OMA.T.n a b))).length = 2 * OMA.sz (OMA.T.n a b) := by
  have hpos := OMA.hb_pos a b
  have hlow : 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1) ≤ OMA.hb (OMA.T.n a b) := by
    rw [OMA.hb]; omega
  have hhigh : OMA.hb (OMA.T.n a b) < 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1) := by
    have h := OMA.bits_lt (OMA.T.n a b)
    rw [OMA.wd_bits, OMA.wd_width] at h
    have e : 2 * OMA.sz (OMA.T.n a b) + 1 = (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1) + 1 := by
      simp only [OMA.sz]; ring
    rw [e, pow_succ _ (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1)] at h
    omega
  rw [Nat.digits_len 2 _ (by norm_num) (ne_of_gt hpos), Nat.log_eq_of_pow_le_of_lt_pow hlow hhigh]
  simp only [OMA.sz]; ring

def OMA.rv (m : OMA.T) : ℕ := 2 * (2 ^ (2 * OMA.sz m) + OMA.hb m)

def OMA.rr (m : OMA.T) : OMA.T := OMA.mir (OMA.phi m)

theorem OMA.phi_node (m : OMA.T) : ∃ x y, OMA.phi m = OMA.T.n x y := by
  cases m with
  | l => exact ⟨_, _, by rw [OMA.phi]⟩
  | n a q =>
    cases a with
    | l => exact ⟨_, _, by rw [OMA.phi]⟩
    | n a b => exact ⟨_, _, by rw [OMA.phi, OMA.mk]⟩

theorem OMA.rowStep_rv (m : OMA.T) : rowStep (OMA.rv m) = OMA.rv (OMA.rr m) := by
  obtain ⟨x, y, hxy⟩ := OMA.phi_node m
  have h1 : OMA.rv m / 2 = 2 ^ (2 * OMA.sz m) + OMA.hb m := by
    unfold OMA.rv; omega
  have h2 : baseFourScan (2 ^ (2 * OMA.sz m) + OMA.hb m) [fork leaf leaf] = [OMA.wd (OMA.phi m)] := by
    have h := OMA.scan_phi m 1 [] le_rfl
    rw [one_mul] at h
    rw [h, OMA.scan_one]
  have h3 : (OMA.wd (OMA.T.n x y)).bits / 2 = OMA.hb (OMA.T.n x y) := by
    rw [OMA.wd_bits]; omega
  have h4 : (OMA.wd (OMA.mir (OMA.T.n x y))).bits / 2 = OMA.hb (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.wd_bits]; omega
  have h5 : (Nat.digits 2 (OMA.hb (OMA.mir (OMA.T.n x y)))).length
      = 2 * OMA.sz (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.mir]; exact OMA.dig_len _ _
  unfold rowStep
  simp only [h1, h2, hxy, List.headD_cons, h3, OMA.refl_top, h4, h5]
  rw [OMA.rr, hxy, OMA.rv]

def OMA.m2 : OMA.T := OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l) OMA.T.l

theorem OMA.row2 : rowStep 42 = OMA.rv OMA.m2 := by decide +kernel

theorem OMA.iter_rv : ∀ (k : ℕ) (m : OMA.T), rowStep^[k] (OMA.rv m) = OMA.rv (OMA.rr^[k] m) := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply, OMA.rowStep_rv, ih, Function.iterate_succ_apply]

theorem OMA.entry_eq (i : ℕ) :
    entry (i + 1) = Nat.testBit (OMA.rv (OMA.rr^[4 * i + 2] OMA.m2)) (4 * i + 5) := by
  have e1 : 4 * (i + 1) - 1 = (4 * i + 2) + 1 := by omega
  have e2 : 4 * (i + 1) + 1 = 4 * i + 5 := by omega
  unfold entry
  simp only [e1, e2]
  rw [Function.iterate_succ_apply, OMA.row2, OMA.iter_rv]

theorem OMA.sz_mir (t : OMA.T) : OMA.sz (OMA.mir t) = OMA.sz t := by
  induction t with
  | l => rfl
  | n a b iha ihb => simp only [OMA.mir, OMA.sz, iha, ihb]; omega

theorem OMA.sz_psi (a b : OMA.T) : OMA.sz (OMA.mk (OMA.psi a b)) = OMA.sz a + OMA.sz b + 1 := by
  induction a, b using OMA.psi.induct with
  | case1 => simp [OMA.psi, OMA.mk, OMA.sz]
  | case2 s1 s2 ih => simp only [OMA.psi, OMA.mk, OMA.sz] at ih ⊢; omega
  | case3 s2 p2 ih => simp only [OMA.psi, OMA.mk, OMA.sz] at ih ⊢; omega
  | case4 u1 u2 s2 p2 ih1 ih2 => simp only [OMA.psi, OMA.mk, OMA.sz] at ih1 ih2 ⊢; omega

theorem OMA.sz_psi' (a b : OMA.T) :
    OMA.sz (OMA.psi a b).1 + OMA.sz (OMA.psi a b).2 = OMA.sz a + OMA.sz b := by
  have h := OMA.sz_psi a b
  simp only [OMA.mk, OMA.sz] at h
  omega

def OMA.psiF : ℕ → OMA.T → OMA.T → OMA.T × OMA.T
  | 0, _, _ => (.l, .l)
  | _ + 1, .l, .l => (.l, .l)
  | f + 1, .l, .n s1 s2 => (.l, OMA.mk (OMA.psiF f s1 s2))
  | f + 1, .n .l s2, p2 => (OMA.mk (OMA.psiF f s2 p2), .l)
  | f + 1, .n (.n u1 u2) s2, p2 => (OMA.mk (OMA.psiF f u1 u2), OMA.mk (OMA.psiF f s2 p2))

theorem OMA.psiF_eq : ∀ (f : ℕ) (a b : OMA.T), OMA.sz a + OMA.sz b < f →
    OMA.psiF f a b = OMA.psi a b := by
  intro f
  induction f with
  | zero => intro a b h; omega
  | succ f ih =>
    intro a b h
    match a, b with
    | .l, .l => simp [OMA.psiF, OMA.psi]
    | .l, .n s1 s2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih s1 s2 (by omega)]
    | .n .l s2, p2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih s2 p2 (by omega)]
    | .n (.n u1 u2) s2, p2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih u1 u2 (by omega), ih s2 p2 (by omega)]

def OMA.phiF : OMA.T → OMA.T
  | .l => .n .l .l
  | .n .l q => .n (OMA.phiF q) .l
  | .n (.n a b) q => .n (OMA.mk (OMA.psiF (OMA.sz a + OMA.sz b + 1) a b)) (OMA.phiF q)

theorem OMA.phiF_eq (m : OMA.T) : OMA.phiF m = OMA.phi m := by
  induction m using OMA.phi.induct with
  | case1 => simp [OMA.phiF, OMA.phi]
  | case2 q ih => simp only [OMA.phiF, OMA.phi, ih]
  | case3 a b q ih =>
    simp only [OMA.phiF, OMA.phi, ih]
    rw [OMA.psiF_eq _ a b (by omega)]

def OMA.rrF (m : OMA.T) : OMA.T := OMA.mir (OMA.phiF m)

theorem OMA.rrF_eq (m : OMA.T) : OMA.rrF m = OMA.rr m := by
  rw [OMA.rrF, OMA.rr, OMA.phiF_eq]

def OMA.enc : OMA.T → ℕ → ℕ
  | .l, acc => 2 * acc
  | .n a b, acc => OMA.enc b (OMA.enc a (2 * acc + 1))

theorem OMA.enc_eq (t : OMA.T) :
    ∀ acc, OMA.enc t acc = acc * 2 ^ (OMA.wd t).width + (OMA.wd t).bits := by
  induction t with
  | l => intro acc; simp only [OMA.enc, OMA.wd, leaf]; ring
  | n a b iha ihb => intro acc; simp only [OMA.enc, OMA.wd, fork, iha, ihb]; ring

theorem OMA.enc_rv (m : OMA.T) : OMA.enc m 1 = OMA.rv m := by
  rw [OMA.enc_eq, OMA.wd_width, OMA.wd_bits, OMA.rv]; ring

def OMA.sampleEntries : ℕ → OMA.T → ℕ → List Bool
  | 0, _, _ => []
  | k + 1, m, i => Nat.testBit (OMA.enc m 1) (4 * i + 5) ::
      OMA.sampleEntries k (OMA.rrF^[4] m) (i + 1)

theorem OMA.sampleEntries_spec (k : ℕ) : ∀ (m : OMA.T) (i j : ℕ), j < k →
    Nat.testBit (OMA.rv (OMA.rr^[4 * j] m)) (4 * (i + j) + 5) =
      (OMA.sampleEntries k m i).getD j true := by
  induction k with
  | zero => intro m i j hj; omega
  | succ k ih =>
    intro m i j hj
    cases j with
    | zero => simp [OMA.sampleEntries, OMA.enc_rv]
    | succ j =>
      have h := ih (OMA.rr^[4] m) (i + 1) j (by omega)
      rw [show 4 * (j + 1) = 4 * j + 4 by omega, Function.iterate_add_apply,
        show i + (j + 1) = i + 1 + j by omega]
      simpa [OMA.sampleEntries, show OMA.rrF = OMA.rr from funext OMA.rrF_eq] using h

theorem OMA.sz_psi2 (a b : OMA.T) :
    OMA.sz (OMA.psi a b).2 + OMA.sz (OMA.psi a b).1 = OMA.sz a + OMA.sz b := by
  have h := OMA.sz_psi' a b
  omega

def OMA.T1 (x1 x2 P1 P2 : OMA.T) : OMA.T :=
  .n (.n .l (.n (.n .l .l) (.n (.n (.n x1 x2) (.n .l .l)) (.n .l .l))))
    (.n .l (.n (.n (.n (.n .l .l) (.n (.n .l .l) .l)) (.n P1 P2)) .l))

theorem OMA.step4 (x1 x2 P1 P2 : OMA.T) : ∃ y1 y2 Q1 Q2,
    OMA.rr (OMA.rr (OMA.rr (OMA.rr (OMA.T1 x1 x2 P1 P2)))) = OMA.T1 y1 y2 Q1 Q2
    ∧ OMA.sz y1 + OMA.sz y2 = OMA.sz x1 + OMA.sz x2 + 2
    ∧ OMA.sz Q1 + OMA.sz Q2 = OMA.sz P1 + OMA.sz P2 + 2 := by
  refine ⟨_, _, _, _,
    by simp only [OMA.T1, OMA.rr, OMA.phi, OMA.psi, OMA.mk, OMA.mir] <;> rfl, ?_, ?_⟩
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega

theorem OMA.bit_gen (X R : OMA.T) :
    Nat.testBit (OMA.rv (OMA.T.n (OMA.T.n OMA.T.l (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
      (OMA.T.n X (OMA.T.n OMA.T.l OMA.T.l)))) R)) (2 * OMA.sz R + 3) = true := by
  have hR := OMA.bits_lt R
  rw [OMA.wd_width, OMA.wd_bits] at hR
  have e : OMA.rv (OMA.T.n (OMA.T.n OMA.T.l (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
      (OMA.T.n X (OMA.T.n OMA.T.l OMA.T.l)))) R)
      = 2 ^ (2 * OMA.sz R + 1) * (8 * (2 ^ (2 * OMA.sz X + 9) + 2 ^ (2 * OMA.sz X + 8)
          + 2 ^ (2 * OMA.sz X + 7) + 2 ^ (2 * OMA.sz X + 5) + 4 * 2 ^ (2 * OMA.sz X + 2)
          + 2 ^ (2 * OMA.sz X + 1) + (OMA.wd X).bits) + 4)
        + 2 * OMA.hb R := by
    simp only [OMA.rv, OMA.hb, OMA.sz, OMA.wd, fork, leaf, OMA.wd_width]
    ring
  rw [e, Nat.testBit_two_pow_mul_add _ hR, if_neg (by omega)]
  have e3 : 2 * OMA.sz R + 3 - (2 * OMA.sz R + 1) = 2 := by omega
  rw [e3, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  omega

def OMA.Inv (j : ℕ) (m : OMA.T) : Prop :=
  ∃ x1 x2 P1 P2, m = OMA.T1 x1 x2 P1 P2 ∧ OMA.sz x1 + OMA.sz x2 = OMA.sz P1 + OMA.sz P2 + 2
    ∧ OMA.sz P1 + OMA.sz P2 + 9 = 2 * j

theorem OMA.inv_step (j : ℕ) (m : OMA.T) (h : OMA.Inv j m) :
    OMA.Inv (j + 1) (OMA.rr (OMA.rr (OMA.rr (OMA.rr m)))) ∧
      Nat.testBit (OMA.rv m) (4 * j + 1) = true := by
  obtain ⟨x1, x2, P1, P2, rfl, hx, hP⟩ := h
  obtain ⟨y1, y2, Q1, Q2, hS, hy, hQ⟩ := OMA.step4 x1 x2 P1 P2
  constructor
  · rw [hS]
    exact ⟨y1, y2, Q1, Q2, rfl, by omega, by omega⟩
  · have h2 := OMA.bit_gen (OMA.T.n (OMA.T.n x1 x2) (OMA.T.n OMA.T.l OMA.T.l))
      (OMA.T.n OMA.T.l (OMA.T.n (OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
        (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l)) (OMA.T.n P1 P2)) OMA.T.l))
    have e : 4 * j + 1 = 2 * OMA.sz (OMA.T.n OMA.T.l (OMA.T.n (OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
        (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l)) (OMA.T.n P1 P2)) OMA.T.l)) + 3 := by
      simp only [OMA.sz]; omega
    rw [e]
    exact h2

def OMA.isT1 : OMA.T → ℕ → Bool
  | .n (.n .l (.n (.n .l .l) (.n (.n (.n x1 x2) (.n .l .l)) (.n .l .l))))
      (.n .l (.n (.n (.n (.n .l .l) (.n (.n .l .l) .l)) (.n P1 P2)) .l)), j =>
      (OMA.sz x1 + OMA.sz x2 == OMA.sz P1 + OMA.sz P2 + 2) && (OMA.sz P1 + OMA.sz P2 + 9 == 2 * j)
  | _, _ => false

theorem OMA.isT1_inv (m : OMA.T) (j : ℕ) (h : OMA.isT1 m j = true) : OMA.Inv j m := by
  unfold OMA.isT1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2⟩
  · exact absurd h (by simp)

def OMA.tbl : List Bool := List.ofFn fun i : Fin 167 => (119390064046716038328616120253141730636027116671427 : ℕ).testBit i

theorem OMA.samples_checked : OMA.sampleEntries 167 (OMA.rrF^[2] OMA.m2) 0 = OMA.tbl := by
  decide +kernel

theorem OMA.base_ok : OMA.isT1 (OMA.rrF^[670] OMA.m2) 168 = true := by decide +kernel

theorem OMA.iter4 (f : OMA.T → OMA.T) (x : OMA.T) : f^[4] x = f (f (f (f x))) := rfl

theorem OMA.inv_all : ∀ d : ℕ, OMA.Inv (168 + d) (OMA.rr^[4 * d + 670] OMA.m2) := by
  intro d
  induction d with
  | zero =>
    have h := OMA.base_ok
    rw [show OMA.rrF = OMA.rr from funext OMA.rrF_eq] at h
    exact OMA.isT1_inv _ _ h
  | succ d ih =>
    have h := (OMA.inv_step _ _ ih).1
    have e : 4 * (d + 1) + 670 = 4 + (4 * d + 670) := by ring
    rw [e, Function.iterate_add_apply, OMA.iter4]
    exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a179771.main := by
  have hent (i : ℕ) (hi : i < 167) : entry (i + 1) = OMA.tbl.getD i true := by
    rw [OMA.entry_eq, Function.iterate_add_apply, ← OMA.samples_checked]
    simpa only [ show OMA.rrF = OMA.rr from funext OMA.rrF_eq, Nat.zero_add] using
      OMA.sampleEntries_spec 167 (OMA.rr^[2] OMA.m2) 0 i hi
  refine ⟨?_, ?_, ?_⟩
  · have h := hent 165 (by norm_num)
    rw [show (166 : ℕ) = 165 + 1 from rfl, h]
    rfl
  · have hc : (Finset.range 166).filter (fun i => entry (i + 1) = false)
        = (Finset.range 166).filter (fun i => OMA.tbl.getD i true = false) := by
      apply Finset.filter_congr
      intro i hi
      rw [hent i (by have := Finset.mem_range.mp hi; omega)]
    rw [hc]
    decide +kernel
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    by_cases h1 : i = 166
    · subst h1; rw [hent 166 (by norm_num)]; rfl
    · obtain ⟨d, rfl⟩ : ∃ d, i = 167 + d := ⟨i - 167, by omega⟩
      rw [OMA.entry_eq]
      have hb := (OMA.inv_step _ _ (OMA.inv_all d)).2
      have e0 : 4 * (167 + d) + 2 = 4 * d + 670 := by omega
      have e1 : 4 * (167 + d) + 5 = 4 * (168 + d) + 1 := by omega
      rw [e0, e1]
      exact hb
