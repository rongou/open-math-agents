import OMAStatements.S_wpc_separating_words
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A superlogarithmic lower bound for binary deterministic word separation

The all-length lower bound, the formal problem's disproof and the
hard-family strengthening are in the concluding sections.
This is a formalization of the transformation-monoid argument of Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
A superlogarithmic lower bound for deterministic word separation,
Hexagon 2611.00314v1 (2026), and the positive permutation identities of
Chen Xu and Kenneth Regan, An improved lower bound for separating words by
permutation automata, arXiv:2610.11098 (2026).

We use an elementary counting estimate for the finite cover,
the rational cyclotomic dimension gap for orbit-span stabilization,
and finite weighted sums for the common-word construction.
-/

-- SWPTransfer
section

namespace SWPTransfer

/-- The minimum in the Left to Solve statement, with the same convention at the empty set. -/
noncomputable def sep (u v : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ M : DFA Bool (Fin k), (u ∈ M.accepts ↔ v ∉ M.accepts)}

/-- A positive identity for all pairs of transformations of a `k`-element set. -/
def IsIdentity (k : ℕ) (u v : List Bool) : Prop :=
  ∀ (step : Fin k → Bool → Fin k) (q : Fin k), u.foldl step q = v.foldl step q

theorem IsIdentity.append_right {k : ℕ} {u v : List Bool} (h : IsIdentity k u v)
    (w : List Bool) : IsIdentity k (u ++ w) (v ++ w) := by
  intro step q
  simp only [List.foldl_append, h step q]

private theorem foldl_embed {Q R : Type} (e : Q → R)
    (f : Q → Bool → Q) (g : R → Bool → R)
    (h : ∀ q a, g (e q) a = e (f q a)) (w : List Bool) (q : Q) :
    w.foldl g (e q) = e (w.foldl f q) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons, h, ih]

/-- Restrict an identity to a smaller set by extending each transition to fix extra states. -/
theorem IsIdentity.of_le {k j : ℕ} {u v : List Bool} (h : IsIdentity k u v)
    (hjk : j ≤ k) : IsIdentity j u v := by
  intro step q
  let e : Fin j → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩
  let g : Fin k → Bool → Fin k := fun i a =>
    if hi : i.val < j then e (step ⟨i.val, hi⟩ a) else i
  have he (i : Fin j) (a : Bool) : g (e i) a = e (step i a) := by
    simp [g, e, i.isLt]
  have heq := h g (e q)
  rw [foldl_embed e step g he u q, foldl_embed e step g he v q] at heq
  exact Fin.ext (congrArg (fun i : Fin k => i.val) heq)

private def emptyWordDFA : DFA Bool Bool where
  start := true
  step := fun _ _ => false
  accept := {true}

private theorem emptyWordDFA_dead (w : List Bool) :
    emptyWordDFA.evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- A new initial state checks the first letter. A mismatch goes to a rejecting sink. -/
private def prependLetter {Q : Type} (a : Bool) (M : DFA Bool Q) :
    DFA Bool (Option (Option Q)) where
  start := none
  step
    | none, b => if b = a then some (some M.start) else some none
    | some none, _ => some none
    | some (some q), b => some (some (M.step q b))
  accept := {s | match s with
    | some (some q) => q ∈ M.accept
    | _ => False}

private theorem prependLetter_dead {Q : Type} (a : Bool) (M : DFA Bool Q)
    (w : List Bool) : (prependLetter a M).evalFrom (some none) w = some none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem prependLetter_old {Q : Type} (a : Bool) (M : DFA Bool Q)
    (w : List Bool) (q : Q) :
    (prependLetter a M).evalFrom (some (some q)) w = some (some (M.evalFrom q w)) :=
  foldl_embed (fun i => some (some i)) M.step (prependLetter a M).step
    (fun _ _ => rfl) w q

/-- A finite prefix automaton accepting exactly the specified word. -/
theorem exists_singleton_dfa (u : List Bool) :
    ∃ (Q : Type) (_ : Fintype Q) (M : DFA Bool Q), ∀ w, w ∈ M.accepts ↔ w = u := by
  induction u with
  | nil =>
    refine ⟨Bool, inferInstance, emptyWordDFA, ?_⟩
    intro w
    cases w with
    | nil =>
      change (true = true ↔ ([] : List Bool) = [])
      simp
    | cons a w =>
      change (emptyWordDFA.evalFrom false w = true ↔ a :: w = [])
      simp [emptyWordDFA_dead]
  | cons a u ih =>
    obtain ⟨Q, inst, M, hM⟩ := ih
    let _ : Fintype Q := inst
    refine ⟨Option (Option Q), inferInstance, prependLetter a M, ?_⟩
    intro w
    cases w with
    | nil =>
      change (False ↔ [] = a :: u)
      simp
    | cons b w =>
      by_cases hba : b = a
      · subst b
        change ((prependLetter a M).evalFrom
          (if a = a then some (some M.start) else some none) w ∈ (prependLetter a M).accept
          ↔ a :: w = a :: u)
        simp only [ite_true, eq_self, prependLetter_old]
        change (w ∈ M.accepts ↔ a :: w = a :: u)
        exact ⟨fun hw => congrArg (List.cons a) ((hM w).mp hw),
          fun hw => (hM w).mpr (List.cons.inj hw).2⟩
      · change ((prependLetter a M).evalFrom
          (if b = a then some (some M.start) else some none) w ∈ (prependLetter a M).accept
          ↔ b :: w = a :: u)
        simp only [hba, ite_false, prependLetter_dead]
        change (False ↔ b :: w = a :: u)
        simp [hba]

theorem separating_sizes_nonempty {u v : List Bool} (huv : u ≠ v) :
    ({k : ℕ | ∃ M : DFA Bool (Fin k), (u ∈ M.accepts ↔ v ∉ M.accepts)}).Nonempty := by
  classical
  obtain ⟨Q, inst, M, hM⟩ := exists_singleton_dfa u
  let _ : Fintype Q := inst
  let e := Fintype.equivFin Q
  let N : DFA Bool (Fin (Fintype.card Q)) :=
    { start := e M.start, step := fun q a => e (M.step (e.symm q) a),
      accept := {q | e.symm q ∈ M.accept} }
  have hstep (q : Q) (a : Bool) : N.step (e q) a = e (M.step q a) := by simp [N]
  have hacc (w : List Bool) : w ∈ N.accepts ↔ w ∈ M.accepts := by
    change (e.symm (w.foldl N.step (e M.start)) ∈ M.accept ↔ w.foldl M.step M.start ∈ M.accept)
    rw [foldl_embed e M.step N.step hstep w M.start, e.symm_apply_apply]
  refine ⟨Fintype.card Q, N, ?_⟩
  rw [hacc u, hacc v, hM u, hM v]
  simp [Ne.symm huv]

private theorem no_separator_of_identity {k : ℕ} {u v : List Bool}
    (h : IsIdentity k u v) (M : DFA Bool (Fin k)) :
    ¬ (u ∈ M.accepts ↔ v ∉ M.accepts) := by
  have hq : M.eval u = M.eval v := h M.step M.start
  change ¬ (M.eval u ∈ M.accept ↔ M.eval v ∉ M.accept)
  rw [hq]
  tauto

/-- A pair of distinct words requires more than `k` states exactly when it is an identity in
the full transformation monoid on `k` points. This includes `k = 0`. -/
theorem lt_sep_iff_isIdentity {u v : List Bool} {k : ℕ} (huv : u ≠ v) :
    k < sep u v ↔ IsIdentity k u v := by
  classical
  constructor
  · intro h step q
    by_contra hne
    let M : DFA Bool (Fin k) := { step := step, start := q, accept := {u.foldl step q} }
    have hM : u ∈ M.accepts ↔ v ∉ M.accepts := by
      change (u.foldl step q = u.foldl step q ↔ v.foldl step q ≠ u.foldl step q)
      simp [Ne.symm hne]
    have hk : sep u v ≤ k := Nat.sInf_le (s := {j : ℕ |
      ∃ N : DFA Bool (Fin j), (u ∈ N.accepts ↔ v ∉ N.accepts)}) ⟨M, hM⟩
    exact (not_lt_of_ge hk) h
  · intro h
    by_contra! hk
    obtain ⟨M, hM⟩ := Nat.sInf_mem (separating_sizes_nonempty huv)
    exact no_separator_of_identity (h.of_le hk) M hM

end SWPTransfer

end

-- SWPHardCubes
section

/-! Independently select either side of a fixed equal-length transformation
identity at every block position. Every resulting word induces the same
transformation, and equal block lengths ensure unique decoding. -/

namespace SWPHardCubes

open SWPTransfer

def block (u v : List Bool) (b : Bool) : List Bool := if b then v else u

def encode (u v : List Bool) (bits : List Bool) : List Bool := bits.flatMap (block u v)

theorem block_length {u v : List Bool} (h : u.length = v.length) (b : Bool) :
    (block u v b).length = u.length := by cases b <;> simp [block, h]

theorem encode_length {u v : List Bool} (h : u.length = v.length) (bs : List Bool) :
    (encode u v bs).length = bs.length * u.length := by
  induction bs with
  | nil => simp [encode]
  | cons b xs ih =>
    change (block u v b ++ encode u v xs).length = (xs.length+1)*u.length
    rw [List.length_append, block_length h, ih, Nat.succ_mul, Nat.add_comm]

end SWPHardCubes

end

-- SWPBudget
section

/-! Quantitative bounds for powering, sampling and concatenating the common words. -/

namespace SWPBudget

def radius (k : ℕ) : ℕ := k.sqrt.sqrt + 1

def cutoff (k : ℕ) : ℕ := (radius k) ^ 3

def t (k s : ℕ) : ℕ := k / (s + 2)

def Y (k s : ℕ) : ℕ := k ^ t k s

def H (k s : ℕ) : ℕ := k / (s + 1) + 1

def D (k s : ℕ) : ℕ :=
  (2 * t k s).factorial * (Y k s ^ 3 + 1) ^ (2 * t k s) * k ^ (2 * t k s)

def M (k s : ℕ) : ℕ :=
  (8 * (k+2)^2 * (Y k s^3)^(H k s+1) * D k s^2 + 2) * (H k s+1) * (3*Y k s)

theorem D_pos {k : ℕ} (hk : 0 < k) (s : ℕ) : 0 < D k s := by
  dsimp [D]
  positivity

theorem radius_pos (k : ℕ) : 0 < radius k := Nat.succ_pos _

theorem fourth_bounds {k : ℕ} (hk : 0 < k) :
    k < radius k ^ 4 ∧ radius k ^ 4 ≤ 16 * k := by
  have h0 : 0 < k.sqrt.sqrt := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hk)
  have hlu := Nat.succ_le_succ_sqrt' k.sqrt
  have hll := Nat.succ_le_succ_sqrt' k
  have hs : k.sqrt ^ 2 ≤ k := Nat.sqrt_le' k
  have hss : k.sqrt.sqrt ^ 2 ≤ k.sqrt := Nat.sqrt_le' k.sqrt
  constructor
  · have hl : k + 1 ≤ (radius k ^ 2) ^ 2 := hll.trans
      (Nat.pow_le_pow_left hlu 2)
    simpa [← pow_mul] using hl
  · calc
      radius k ^ 4 ≤ (2 * k.sqrt.sqrt) ^ 4 :=
        Nat.pow_le_pow_left (by unfold radius; omega) _
      _ = 16 * (k.sqrt.sqrt ^ 2) ^ 2 := by ring
      _ ≤ 16 * k.sqrt ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hss _)
      _ ≤ _ := Nat.mul_le_mul_left _ hs

theorem cutoff_conditions {k : ℕ} (hk : 0 < k) :
    k.sqrt ≤ cutoff k ∧ k / (cutoff k + 1) ≤ radius k := by
  have hr := radius_pos k
  have hlarge := (fourth_bounds hk).1
  have hs : k.sqrt < radius k ^ 2 := Nat.lt_succ_sqrt' k.sqrt
  constructor
  · exact hs.le.trans (Nat.pow_le_pow_right hr (by omega : 2 ≤ 3))
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    dsimp [cutoff]
    nlinarith

theorem log_length_of_power {k E n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hsize : n ≤ (k + 1) ^ (E * radius k ^ 3)) :
    Real.log (n : ℝ) ≤ (1024 * (E : ℝ)) * (k : ℝ) / Real.log (k : ℝ) := by
  have hk0 : 0 < k := by omega
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlogpos := Real.log_pos hk1
  have hr0 : 0 < (radius k : ℝ) := by exact_mod_cast radius_pos k
  have hr1 : (1 : ℝ) ≤ radius k := by exact_mod_cast radius_pos k
  have hlogr := Real.log_nonneg hr1
  obtain ⟨hl, hu⟩ := fourth_bounds hk0
  have hl' : (k : ℝ) ≤ (radius k : ℝ) ^ 4 := by exact_mod_cast hl.le
  have hu' : (radius k : ℝ) ^ 4 ≤ 16 * (k : ℝ) := by exact_mod_cast hu
  have hlogk : Real.log (k : ℝ) ≤ 4 * Real.log (radius k : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (show (0 : ℝ) < k by positivity) hl'
  have hsq : Real.log (radius k : ℝ) ^ 2 ≤ 2 * (radius k : ℝ) := by
    have h := Real.pow_div_factorial_le_exp _ hlogr 2
    rw [Real.exp_log hr0] at h
    norm_num [Nat.factorial] at h
    linarith
  have hlog2 : (Real.log (k : ℝ)) ^ 2 ≤ 32 * (radius k : ℝ) := by
    have h := pow_le_pow_left₀ hlogpos.le hlogk 2
    nlinarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
  have hlogbase : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hkp
  have hsize' : (n : ℝ) ≤ ((k : ℝ) + 1) ^ (E * radius k ^ 3) := by exact_mod_cast hsize
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hln := Real.log_le_log hn' hsize'
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow] at hln
  apply (le_div_iff₀ hlogpos).mpr
  calc
    _ ≤ ((E : ℝ) * (radius k : ℝ) ^ 3 * (2 * Real.log (k : ℝ))) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right
        (hln.trans (mul_le_mul_of_nonneg_left hlogbase (by positivity))) hlogpos.le
    _ = (2 * (E : ℝ) * (radius k : ℝ) ^ 3) * (Real.log (k : ℝ)) ^ 2 := by ring
    _ ≤ (2 * (E : ℝ) * (radius k : ℝ) ^ 3) * (32 * (radius k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = (64 * (E : ℝ)) * (radius k : ℝ) ^ 4 := by ring
    _ ≤ (64 * (E : ℝ)) * (16 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hu' (by positivity)
    _ = _ := by ring

theorem succ_budget {b d x : ℕ} (hb : 2 ≤ b) (hx : x ≤ b ^ d) :
    x + 1 ≤ b ^ (d + 1) := by
  have hp : 0 < b ^ d := pow_pos (by omega) _
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (b ^ d) hb]

theorem cutoff_power_inputs {k : ℕ} (hk : 2 ≤ k) :
    k ≤ (cutoff k + 1) ^ 2 ∧ k / (cutoff k + 2) ≤ radius k ∧
    (cutoff k + 1) ^ (2 * (cutoff k + 2)) ≤ (k+1) ^ (24 * radius k ^ 3) := by
  have hr := radius_pos k
  have hk0 : 0 < k := by omega
  have hr3 : 1 ≤ radius k ^ 3 := Nat.one_le_pow _ _ hr
  have hrb : radius k ≤ k+1 := by
    dsimp [radius]
    have h1 := Nat.sqrt_le_self k.sqrt
    have h2 := Nat.sqrt_le_self k
    omega
  have hsbase : cutoff k + 1 ≤ (k + 1)^4 :=
    succ_budget (by omega) (Nat.pow_le_pow_left hrb 3)
  refine ⟨?_, ?_, ?_⟩
  · calc
      k ≤ radius k ^ 4 := (fourth_bounds hk0).1.le
      _ ≤ radius k ^ (3*2) := Nat.pow_le_pow_right hr (by decide)
      _ = (cutoff k)^2 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < cutoff k + 2)).mpr
    have h := (fourth_bounds hk0).1
    dsimp [cutoff]
    nlinarith
  · calc
      _ ≤ ((k + 1)^4)^(2*(cutoff k + 2)) := Nat.pow_le_pow_left hsbase _
      _ = (k + 1)^(4*(2*(cutoff k+2))) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold cutoff; omega)

/-- The determinant on the quotient and the lift to individual states.
`J` is the quotient dimension and `M` is its integer row sum. -/
theorem denominator_budget {b r j m J M d : ℕ} (hb : 2 ≤ b) (hr : 0 < r)
    (hJ : J ≤ j * r) (hJb : J ≤ b) (hM : M ≤ b^(m*r))
    (hd : d ≤ J.factorial * (M + 1)^J * b^J) :
    d ≤ b ^ (((m + 3) * j) * r^2) := by
  have hf := (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left hJb J)
  have hMs := succ_budget hb hM
  calc
    d ≤ J.factorial * (M+1)^J * b^J := hd
    _ ≤ b^J * (b^(m*r+1))^J * b^J := by gcongr
    _ = b^(J + (m*r+1)*J + J) := by simp only [pow_add, pow_mul]
    _ ≤ b^((m*r+3)*(j*r)) := Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.mul_le_mul_left (m*r+3) hJ])
    _ ≤ _ := Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.mul_le_mul_left (3*j*r) (show 1 ≤ r by omega)])

theorem return_word_log_bound {k a b L w : ℕ} (hk : 2 ≤ k)
    (hL : L ≤ (k + 1) ^ (a * radius k ^ 3))
    (hw : w ≤ (k + 1) ^ (b * radius k ^ 3)) :
    Real.log (4 * (k + 1) * (L + 1) * (w + 1) : ℕ) ≤
      (1024 * ((a + b + 5 : ℕ) : ℝ)) * (k : ℝ) / Real.log (k : ℝ) := by
  apply log_length_of_power hk (by positivity)
  have hb2 : 2 ≤ k + 1 := by omega
  have hfour : 4 ≤ (k + 1) ^ 2 := by nlinarith
  have hr3 : 1 ≤ radius k ^ 3 := Nat.one_le_pow _ _ (radius_pos k)
  calc
    _ ≤ (k+1)^2 * (k+1) * (k+1)^(a*radius k^3+1) * (k+1)^(b*radius k^3+1) := by
      gcongr <;> first | exact hfour | exact succ_budget hb2 hL | exact succ_budget hb2 hw
    _ = (k+1)^(2+1+(a*radius k^3+1)+(b*radius k^3+1)) := by simp [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem assembly_word {k M d w : ℕ} (hk : 2 ≤ k)
    (hM : M ≤ (k+1)^(d*radius k^2))
    (hw : w ≤ (k+1)*((k+1)^(2*(k/(cutoff k+2))+9) +
      (k^(k/(cutoff k+2))+1)^2*M)) :
    w ≤ (k+1)^((d+13)*radius k^3) := by
  let b := k+1
  let r := radius k
  let t := k/(cutoff k+2)
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hr : 0 < r := radius_pos _
  have ht : t ≤ r := (cutoff_power_inputs hk).2.1
  have hr2 : 1 ≤ r^2 := Nat.one_le_pow _ _ hr
  have hrr : r ≤ r^2 := by simpa using Nat.pow_le_pow_right hr (show 1 ≤ 2 by decide)
  let E := (d+11)*r^2
  have hsmall : b^(2*t+9) ≤ b^E :=
    Nat.pow_le_pow_right (by omega) (by dsimp [E]; nlinarith)
  have htbase : k^t ≤ b^r :=
    (Nat.pow_le_pow_left (Nat.le_succ k) t).trans (Nat.pow_le_pow_right (by omega) ht)
  have htprod : (k^t+1)^2*M ≤ b^E := by
    calc
      _ ≤ (b^(r+1))^2 * b^(d*r^2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (succ_budget hb htbase) _) hM
      _ = b^((r+1)*2+d*r^2) := by simp only [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [E]; nlinarith)
  have hsum : b^(2*t+9) + (k^t+1)^2*M ≤ b^(E+1) := by
    rw [pow_succ b E]
    nlinarith [Nat.mul_le_mul_left (b^E) hb]
  calc
    w ≤ b*(b^(2*t+9) + (k^t+1)^2*M) := hw
    _ ≤ b*b^(E+1) := Nat.mul_le_mul_left b hsum
    _ = b^(E+1+1) := by rw [pow_succ b (E+1), Nat.mul_comm]
    _ ≤ b^((d+13)*r^3) := by
      apply Nat.pow_le_pow_right (by omega)
      have h23 := Nat.pow_le_pow_right hr (show 2 ≤ 3 by decide)
      dsimp [E]
      nlinarith [Nat.mul_le_mul_left (d+13) h23]

/-- Explicit bound for a single period-type word at the chosen cutoff. -/
theorem M_bound {k : ℕ} (hk : 2 ≤ k) :
    M k (cutoff k) ≤ (k+1)^(100*radius k^2) := by
  let b := k+1
  let r := radius k
  let s := cutoff k
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hb0 : 0 < b := by omega
  have hr : 0 < r := radius_pos k
  have hr2 : 1 ≤ r^2 := Nat.one_le_pow _ _ hr
  have hrr : r ≤ r^2 := by simpa using Nat.pow_le_pow_right hr (show 1 ≤ 2 by decide)
  have hrb : r ≤ b := by
    change k.sqrt.sqrt + 1 ≤ k+1
    have h1 := Nat.sqrt_le_self k.sqrt
    have h2 := Nat.sqrt_le_self k
    omega
  have ht : t k s ≤ r := (cutoff_power_inputs hk).2.1
  have hJb : 2*t k s ≤ b := by
    have hd := Nat.div_mul_le_self k (s+2)
    change 2 * (k/(s+2)) ≤ k+1
    nlinarith
  have hY : Y k s ≤ b^r :=
    (Nat.pow_le_pow_left (Nat.le_succ k) _).trans (Nat.pow_le_pow_right hb0 ht)
  have hY3 : Y k s ^ 3 ≤ b^(3*r) := by
    calc
      _ ≤ (b^r)^3 := Nat.pow_le_pow_left hY _
      _ = _ := by rw [← pow_mul, Nat.mul_comm r 3]
  have hD : D k s ≤ b^(12*r^2) := by
    apply denominator_budget (j := 2) (m := 3) (J := 2*t k s) (M := Y k s ^ 3)
      (by omega) hr (by omega) hJb hY3
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _)
  have hH : H k s+1 ≤ r+2 := Nat.add_le_add_right (cutoff_conditions (by omega : 0 < k)).2 2
  have hH3 : H k s+1 ≤ 3*r := by omega
  have hnow : (Y k s ^ 3)^(H k s+1) ≤ b^(9*r^2) := by
    calc
      _ ≤ (b^(3*r))^(H k s+1) := Nat.pow_le_pow_left hY3 _
      _ = b^((3*r)*(H k s+1)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hb0 (by nlinarith [Nat.mul_le_mul_left (3*r) hH3])
  have hD2 : D k s ^ 2 ≤ b^(24*r^2) := by
    calc
      _ ≤ (b^(12*r^2))^2 := Nat.pow_le_pow_left hD _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hb9 : 9 ≤ b^2 := Nat.pow_le_pow_left hb 2
  have hkp : k+2 ≤ b^2 := by dsimp [b]; nlinarith
  have hscale : 8*(k+2)^2 ≤ b^6 := by
    calc
      _ ≤ b^2*(b^2)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hkp _)
      _ = _ := by ring
  let E := 6+9*r^2+24*r^2
  have hmain : 8*(k+2)^2*(Y k s^3)^(H k s+1)*D k s^2 ≤ b^E := by
    calc
      _ ≤ b^6*b^(9*r^2)*b^(24*r^2) := Nat.mul_le_mul (Nat.mul_le_mul hscale hnow) hD2
      _ = _ := by simp only [E, pow_add]
  have hplus := succ_budget (by omega : 2 ≤ b) (succ_budget (by omega : 2 ≤ b) hmain)
  have hHpow : H k s+1 ≤ b^2 := by nlinarith [Nat.mul_le_mul_left b hb]
  have h3Y : 3*Y k s ≤ b^(r+1) := by
    rw [pow_succ, Nat.mul_comm (b^r)]
    exact Nat.mul_le_mul hb hY
  calc
    M k s ≤ b^(E+1+1)*b^2*b^(r+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hplus hHpow) h3Y
    _ = b^(E+1+1+2+(r+1)) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb0 (by dsimp [E]; nlinarith)

end SWPBudget

end

-- SWPCyclic
section

/-! A uniform version of the cyclic-set encoding from Howe, Huffman, Kohlmeyer
and Kruer, Lemma 5.2. Prefix with k zeros and replace each bit b by b followed
by k zeros. Every codeword has the same length, which makes injectivity immediate. -/

namespace SWPCyclic

open Function

def run {Q : Type*} (f g : Q → Q) : List Bool → Q → Q
  | [], q => q
  | false :: w, q => run f g w (f q)
  | true :: w, q => run f g w (g q)

def code (k : ℕ) : List Bool → List Bool
  | [] => []
  | b :: w => b :: (List.replicate k false ++ code k w)

def liftWord (k : ℕ) (w : List Bool) : List Bool :=
  List.replicate k false ++ code k w

theorem code_injective (k : ℕ) : Injective (code k) := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [code]
  | cons b w ih =>
    intro v h
    cases v with
    | nil => simp [code] at h
    | cons c z =>
      have h' : b = c ∧ code k w = code k z := by
        simpa only [code, List.cons.injEq, List.append_right_inj] using h
      exact congrArg₂ List.cons h'.1 (ih h'.2)

theorem liftWord_injective (k : ℕ) : Injective (liftWord k) := by
  intro u v h
  exact code_injective k ((List.append_right_inj _).mp h)

theorem code_length (k : ℕ) (w : List Bool) :
    (code k w).length = (k + 1) * w.length := by
  induction w with
  | nil => simp [code]
  | cons b w ih => simp [code, ih, Nat.mul_succ]; omega

theorem liftWord_length (k : ℕ) (w : List Bool) :
    (liftWord k w).length = k + (k + 1) * w.length := by
  simp [liftWord, code_length]

theorem run_append {Q : Type*} (f g : Q → Q) (u v : List Bool) (q : Q) :
    run f g (u ++ v) q = run f g v (run f g u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

theorem run_zeros {Q : Type*} (f g : Q → Q) (k : ℕ) (q : Q) :
    run f g (List.replicate k false) q = f^[k] q := by
  induction k generalizing q with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, run, Function.iterate_succ_apply] using ih (f q)

theorem run_code {Q : Type*} (f g : Q → Q) (k : ℕ) (w : List Bool) (q : Q) :
    run f g (code k w) q =
      run (fun x => f^[k] (f x)) (fun x => f^[k] (g x)) w q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [code, run, run_append, run_zeros, ih]

theorem reaches_periodic {Q : Type*} [Fintype Q] (f : Q → Q) (q : Q)
    (k : ℕ) (hk : Fintype.card Q ≤ k) : f^[k] q ∈ periodicPts f := by
  classical
  let orbit : Fin (k + 1) → Q := fun i => f^[i.val] q
  have hn : ¬ Injective orbit := Fintype.not_injective_of_card_lt _ (by
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hk)
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, orbit i = orbit j ∧ i ≠ j := by
    simpa only [Injective, not_forall, Classical.not_imp, exists_prop] using hn
  have ordered (a b : ℕ) (hab : a < b) (hb : b ≤ k)
      (e : f^[a] q = f^[b] q) : f^[k] q ∈ periodicPts f := by
    apply mk_mem_periodicPts (n := b - a) (by omega)
    change f^[b - a] (f^[k] q) = f^[k] q
    have e' := congrArg (f^[k - a]) e.symm
    rw [← iterate_add_apply, ← iterate_add_apply] at e'
    rw [← iterate_add_apply]
    simpa only [show k - a + b = b - a + k by omega,
      show k - a + a = k by omega] using e'
  rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with h | h
  · exact ordered i.val j.val h (by omega) hij
  · exact ordered j.val i.val h (by omega) hij.symm

theorem injOn_cycle_iterate {Q : Type*} (f : Q → Q) (m : ℕ) :
    Set.InjOn (f^[m]) (periodicPts f) := by
  have h := bijOn_periodicPts f
  induction m with
  | zero => intro x hx y hy hxy; exact hxy
  | succ m ih =>
    intro x hx y hy hxy
    apply h.injOn hx hy
    apply ih (h.mapsTo hx) (h.mapsTo hy)
    exact hxy

theorem run_subtype {Q : Type*} {s : Set Q} (f g : Q → Q) (F G : s → s)
    (hf : ∀ x : s, (F x).val = f x) (hg : ∀ x : s, (G x).val = g x)
    (w : List Bool) (q : s) : (run F G w q).val = run f g w q.val := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [run, ih, hf, hg]

/-- A word identity for finite systems with a bijective first transition gives
an identity for arbitrary transition pairs of the same size bound. -/
theorem lift_identity (k : ℕ) (u v : List Bool)
    (identityOnPermFirst : ∀ (S : Type) [Fintype S], Fintype.card S ≤ k →
      ∀ (F G : S → S), Bijective F → ∀ s : S, run F G u s = run F G v s)
    (Q : Type) [Fintype Q] (hk : Fintype.card Q ≤ k) (f g : Q → Q) (q : Q) :
    run f g (liftWord k u) q = run f g (liftWord k v) q := by
  classical
  let S := ↥(periodicPts f)
  let F : S → S := fun x => ⟨f^[k] (f x), reaches_periodic f (f x) k hk⟩
  let G : S → S := fun x => ⟨f^[k] (g x), reaches_periodic f (g x) k hk⟩
  let s : S := ⟨f^[k] q, reaches_periodic f q k hk⟩
  have hinj : Injective F := by
    intro x y h
    apply Subtype.ext
    apply injOn_cycle_iterate f (k + 1) x.property y.property
    exact congrArg Subtype.val h
  have hcard : Fintype.card S ≤ k :=
    (Fintype.card_le_of_injective (fun s : S => s.val) Subtype.val_injective).trans hk
  have heq := identityOnPermFirst S hcard F G
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ s
  have transport (w : List Bool) : (run F G w s).val = run f g (liftWord k w) q := by
    rw [liftWord, run_append, run_zeros, run_code]
    exact run_subtype _ _ F G (fun _ => rfl) (fun _ => rfl) w s
  rw [← transport u, ← transport v, heq]

/-! A second uniform coding, with an arbitrary return word. This packages
the evaluation step used after a common minimum-rank word has been found. -/

def returnCode (w : List Bool) : List Bool → List Bool
  | [] => []
  | b :: u => b :: (w ++ returnCode w u)

def returnLift (w u : List Bool) : List Bool := w ++ returnCode w u

theorem returnCode_injective (w : List Bool) : Injective (returnCode w) := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [returnCode]
  | cons b u ih =>
    intro v h
    cases v with
    | nil => simp [returnCode] at h
    | cons c v =>
      have h' : b = c ∧ returnCode w u = returnCode w v := by
        simpa only [returnCode, List.cons.injEq, List.append_right_inj] using h
      exact congrArg₂ List.cons h'.1 (ih h'.2)

theorem returnLift_injective (w : List Bool) : Injective (returnLift w) := by
  intro u v h
  exact returnCode_injective w ((List.append_right_inj _).mp h)

theorem returnLift_length (w u : List Bool) :
    (returnLift w u).length = w.length + (w.length + 1) * u.length := by
  suffices (returnCode w u).length = (w.length + 1) * u.length by simp [returnLift, this]
  induction u with
  | nil => simp [returnCode]
  | cons b u ih => simp [returnCode, ih, Nat.mul_succ]; omega

theorem run_macroCode {Q : Type*} (f g : Q → Q) (w u : List Bool) (q : Q) :
    run f g (returnCode w u) q =
      run (fun x => run f g w (f x)) (fun x => run f g w (g x)) u q := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => cases b <;> simp only [returnCode, run, run_append, ih]

/-- A single word reaching a domain where the two letter-return macros
are permutations transfers an arbitrary permutation identity to this pair. -/
theorem returnLift_identity {k : ℕ} (w u v : List Bool)
    (hidentity : ∀ (S : Type) [Fintype S], Fintype.card S ≤ k →
      ∀ F G : Equiv.Perm S, ∀ s : S, run F G u s = run F G v s)
    {Q : Type} [Fintype Q] (hk : Fintype.card Q ≤ k) (f g : Q → Q) (D : Set Q)
    (hroute : ∀ x, run f g w x ∈ D) (F G : Equiv.Perm D)
    (hF : ∀ x : D, (F x).val = run f g w (f x))
    (hG : ∀ x : D, (G x).val = run f g w (g x)) (q : Q) :
    run f g (returnLift w u) q = run f g (returnLift w v) q := by
  classical
  let d : D := ⟨run f g w q, hroute q⟩
  have hcard : Fintype.card D ≤ k :=
    (Fintype.card_le_of_injective (fun x : D => x.val) Subtype.val_injective).trans hk
  have cert (a : List Bool) : (run F G a d).val = run f g (returnLift w a) q := by
    rw [returnLift, run_append, run_macroCode]
    exact run_subtype _ _ F G hF hG a d
  rw [← cert u, ← cert v, hidentity D hcard F G d]

end SWPCyclic

end

-- PositiveWordConstruction
section

/-! Positive binary identities from a finite cover by exponents, following
Section 3 of arXiv:2610.11098. Runs need not be maximal. Keeping
adjacent runs separate makes the threefold bound at each recursion transparent. -/

namespace PositiveWordConstruction

abbrev Run := Bool × ℕ

def wordValue {G : Type*} [Monoid G] (x y : G) : List Bool → G
  | [] => 1
  | b :: bs => (if b then y else x) * wordValue x y bs

theorem wordValue_append {G : Type*} [Monoid G] (x y : G) (u v : List Bool) :
    wordValue x y (u ++ v) = wordValue x y u * wordValue x y v := by
  induction u with
  | nil => simp [wordValue]
  | cons b bs ih => simp [wordValue, ih, mul_assoc]

theorem wordValue_replicate {G : Type*} [Monoid G] (x y : G) (b : Bool) (n : ℕ) :
    wordValue x y (List.replicate n b) = (if b then y else x) ^ n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih => cases b <;> simp [List.replicate_succ, wordValue, ih, pow_succ']

def expand : List Run → List Bool
  | [] => []
  | r :: rs => List.replicate r.2 r.1 ++ expand rs

theorem expand_append (u v : List Run) : expand (u ++ v) = expand u ++ expand v := by
  induction u with
  | nil => simp [expand]
  | cons r rs ih => simp [expand, ih, List.append_assoc]

def positiveInverse (d : ℕ) : List Run → List Run
  | [] => []
  | r :: rs => positiveInverse d rs ++ [(r.1, d - r.2 % d)]

theorem inverse_power {G : Type*} [Group G] (g : G) {d : ℕ}
    (hd : 0 < d) (hg : g ^ d = 1) (a : ℕ) : g ^ (d - a % d) = (g ^ a)⁻¹ := by
  have hmod : g ^ a = g ^ (a % d) := calc
    g ^ a = g ^ (a % d + d * (a / d)) := by rw [Nat.mod_add_div]
    _ = g ^ (a % d) := by simp [pow_add, pow_mul, hg]
  have hcancel : g ^ (d - a % d) * g ^ a = 1 := by
    rw [hmod, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt a hd)), hg]
  calc
    g ^ (d - a % d) = (g ^ (d - a % d) * g ^ a) * (g ^ a)⁻¹ := by simp [mul_assoc]
    _ = (g ^ a)⁻¹ := by rw [hcancel, one_mul]

theorem positiveInverse_value {G : Type*} [Group G] (x y : G) {d : ℕ}
    (hd : 0 < d) (hx : x ^ d = 1) (hy : y ^ d = 1) (w : List Run) :
    wordValue x y (expand (positiveInverse d w)) = (wordValue x y (expand w))⁻¹ := by
  induction w with
  | nil => simp [positiveInverse, expand, wordValue]
  | cons r rs ih =>
    rcases r with ⟨b, a⟩
    cases b <;> simp [positiveInverse, expand_append, expand, wordValue_append,
      wordValue_replicate, ih, inverse_power x hd hx, inverse_power y hd hy, mul_inv_rev]

theorem positiveInverse_runs (d : ℕ) (w : List Run) :
    (positiveInverse d w).length = w.length := by
  induction w with
  | nil => rfl
  | cons r rs ih => simp [positiveInverse, ih]

theorem positiveInverse_length (d : ℕ) (w : List Run) :
    (expand (positiveInverse d w)).length ≤ d * w.length := by
  induction w with
  | nil => simp [positiveInverse, expand]
  | cons r rs ih =>
    simp [positiveInverse, expand_append, expand, Nat.mul_succ]
    omega

/-- The distinguished exponent is processed first, the remaining exponents
from right to left. The order of the cover is arbitrary. -/
def selector (d : ℕ) : List ℕ → List Run × List Run
  | [] => ([(false, d)], [(true, d)])
  | e :: es =>
    let old := selector d es
    let c := positiveInverse e old.1
    (old.1 ++ c ++ old.2, old.2 ++ c ++ old.1)

theorem selector_value {G : Type*} [Group G] (x y : G) (d : ℕ) (es : List ℕ)
    (h : ∃ e ∈ d :: es, 0 < e ∧ x ^ e = 1 ∧ y ^ e = 1) :
    wordValue x y (expand (selector d es).1) =
    wordValue x y (expand (selector d es).2) := by
  induction es with
  | nil =>
    rcases h with ⟨e, he, _, hx, hy⟩
    have hed : e = d := by simpa using he
    subst e
    simp [selector, expand, wordValue_replicate, hx, hy]
  | cons e es ih =>
    rcases h with ⟨q, hq, hpos, hx, hy⟩
    by_cases he : q = e
    · subst q
      simp [selector, expand_append, wordValue_append, positiveInverse_value x y hpos hx hy]
    · have hmem : q ∈ d :: es := by simpa [List.mem_cons, he] using hq
      have hold := ih ⟨q, hmem, hpos, hx, hy⟩
      simp only [selector, expand_append, wordValue_append]
      rw [hold]

theorem selector_heads (d : ℕ) (hd : 0 < d) (es : List ℕ) :
    (∃ t, expand (selector d es).1 = false :: t) ∧
    (∃ t, expand (selector d es).2 = true :: t) := by
  induction es with
  | nil =>
    cases d with
    | zero => omega
    | succ n => simp [selector, expand, List.replicate_succ]
  | cons e es ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    simp [selector, expand_append, hu, hv]

theorem selector_lengths (d : ℕ) (es : List ℕ) :
    (expand (selector d es).1).length = (expand (selector d es).2).length := by
  cases es with
  | nil => simp [selector, expand]
  | cons e es =>
    simp only [selector, expand_append, List.length_append]
    omega

theorem selector_runs (d : ℕ) (es : List ℕ) :
    (selector d es).1.length = 3 ^ es.length ∧
    (selector d es).2.length = 3 ^ es.length := by
  induction es with
  | nil => simp [selector]
  | cons e es ih =>
    simp [selector, positiveInverse_runs, ih.1, ih.2, pow_succ]
    omega

theorem selector_bound (d D : ℕ) (es : List ℕ) (hd : d ≤ D) (hD : ∀ e ∈ es, e ≤ D) :
    (expand (selector d es).1).length ≤ 3 ^ es.length * D := by
  induction es with
  | nil => simpa [selector, expand] using hd
  | cons e es ih =>
    have he : e ≤ D := hD e (by simp)
    have hbound := ih (fun q hq => hD q (List.mem_cons_of_mem e hq))
    have hv := selector_lengths d es
    have hc := positiveInverse_length e (selector d es).1
    rw [(selector_runs d es).1] at hc
    have hc' : (expand (positiveInverse e (selector d es).1)).length ≤
        3 ^ es.length * D := calc
      _ ≤ e * 3 ^ es.length := hc
      _ ≤ D * 3 ^ es.length := Nat.mul_le_mul_right _ he
      _ = 3 ^ es.length * D := Nat.mul_comm _ _
    simp only [selector, expand_append, List.length_append, List.length_cons, pow_succ]
    nlinarith

/-- Substitute 01 for 0 and 10 for 1. -/
def encode : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (!b) :: encode bs

theorem encode_length (w : List Bool) : (encode w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [encode, ih, Nat.mul_succ]

theorem encode_count (b : Bool) (w : List Bool) : (encode w).count b = w.length := by
  induction w with
  | nil => simp [encode]
  | cons a as ih =>
    cases a <;> cases b <;> simp [encode, *]

theorem encode_value {G : Type*} [Monoid G] (x y : G) (w : List Bool) :
    wordValue x y (encode w) = wordValue (x*y) (y*x) w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [encode, wordValue, ih, mul_assoc]

theorem conjugate_power {G : Type*} [Group G] (x y : G) (n : ℕ) :
    (y * x) ^ n = x⁻¹ * (x * y) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ (x*y), ih]; group

/-- A cover by exponents produces a balanced positive identity of length at
most twice the maximum exponent times three to the number of other exponents. -/
theorem identity_of_cover (G : Type*) [Group G] (d D : ℕ) (es : List ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hes : ∀ e ∈ es, e ≤ D)
    (hcover : ∀ g : G, ∃ e ∈ d :: es, 0 < e ∧ g ^ e = 1) :
    ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧
      (∀ b, u.count b = v.count b) ∧ u.length ≤ 2 * 3 ^ es.length * D ∧
      ∀ x y : G, wordValue x y u = wordValue x y v := by
  refine ⟨encode (expand (selector d es).1), encode (expand (selector d es).2),
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := selector_heads d hd es
    simp [hu, hv, encode]
  · simp only [encode_length, selector_lengths d es]
  · intro b
    simpa only [encode_count] using selector_lengths d es
  · simpa only [encode_length, Nat.mul_assoc] using
      Nat.mul_le_mul_left 2 (selector_bound d D es hdD hes)
  · intro x y
    obtain ⟨e, he, hep, hxy⟩ := hcover (x*y)
    have hyx : (y*x)^e = 1 := by rw [conjugate_power, hxy]; simp
    simpa only [encode_value] using selector_value (x*y) (y*x) d es
      ⟨e, he, hep, hxy, hyx⟩

end PositiveWordConstruction

end

-- PermutationOrderSupport
section

namespace PermutationOrderSupport

open Finset

/-- Maximal prime powers in the prime factorization of one cycle length. -/
def powers (n : ℕ) : Finset ℕ :=
  n.primeFactors.image fun p => p ^ n.factorization p

private theorem sum_le_prod (s : Finset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) :
    s.sum id ≤ s.prod id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h := hs x (by simp)
    have hs' : ∀ y ∈ s, 2 ≤ y := fun y hy => hs y (by simp [hy])
    rw [sum_insert hx, prod_insert hx]
    simp only [id_eq]
    by_cases he : s.Nonempty
    · obtain ⟨y, hy⟩ := he
      have hp : 2 ≤ s.prod id := calc
        2 ≤ y := hs' _ hy
        _ ≤ s.sum id := by exact single_le_sum (fun i _ => Nat.zero_le (id i)) hy
        _ ≤ s.prod id := ih hs'
      change x + s.sum id ≤ x * s.prod id
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hp
      have hi := ih hs'
      nlinarith [Nat.zero_le (a*b)]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem power_ge_two {n p : ℕ} (hp : p ∈ n.primeFactors) :
    2 ≤ p ^ n.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact Nat.one_lt_pow hpos hprime.one_lt

private theorem prod_powers (n : ℕ) (hn : n ≠ 0) : (powers n).prod id = n := by
  classical
  unfold powers
  rw [Finset.prod_image]
  · exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro p hp q hq heq
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have h : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    change p ^ n.factorization p = q ^ n.factorization q at heq
    have hd : p ∣ q ^ n.factorization q := heq ▸ (dvd_pow_self p h)
    exact (Nat.prime_dvd_prime_iff_eq pp pq).mp (pp.dvd_of_dvd_pow hd)

private theorem cycleSupport (m : Multiset ℕ) (hm : ∀ n ∈ m, 2 ≤ n) :
    ∃ S : Finset ℕ, (∀ z ∈ S, IsPrimePow z) ∧ S.sum id ≤ m.sum ∧ m.lcm ∣ S.prod id := by
  classical
  induction m using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @cons n m ih =>
    have hn := hm n (by simp)
    obtain ⟨T, hT, hsum, hd⟩ := ih (fun a ha => hm a (by simp [ha]))
    have hprod := prod_powers n (by omega)
    refine ⟨powers n ∪ T, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact ⟨p, n.factorization p, Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp),
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp), rfl⟩
      · exact hT _ hz
    · have hpow : (powers n).sum id ≤ n := by
        apply le_of_le_of_eq _ hprod
        apply sum_le_prod
        intro z hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact power_ge_two hp
      rw [Multiset.sum_cons]
      have hu : ((powers n) ∪ T).sum id + ((powers n) ∩ T).sum id =
          (powers n).sum id + T.sum id := Finset.sum_union_inter
      omega
    · rw [Multiset.lcm_cons]
      apply Nat.lcm_dvd
      · apply hprod ▸ (show (powers n).prod id ∣ ((powers n) ∪ T).prod id from ?_)
        exact Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left
      · exact hd.trans (Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_right)

/-- A permutation order is covered by a set of prime powers with total support cost at most k. -/
theorem permutationSupport {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∃ S : Finset ℕ, (∀ z ∈ S, IsPrimePow z) ∧ S.sum id ≤ k ∧ orderOf σ ∣ S.prod id := by
  obtain ⟨S, hp, hs, hd⟩ := cycleSupport σ.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
  exact ⟨S, hp, hs.trans (by simpa using σ.sum_cycleType_le), σ.lcm_cycleType ▸ hd⟩

end PermutationOrderSupport

end

-- PrimePowerWeights
section

namespace PrimePowerWeights

open Finset Real

noncomputable def weightConst : ℝ := Real.log 4 + 32 / Real.log 2

theorem weightConst_pos : 0 < weightConst := by
  unfold weightConst
  positivity

private theorem weighted_comparison (N : ℕ) :
    (∑ n ∈ (Ioc 0 N).filter IsPrimePow, Real.log n) * Real.log 2 ≤
      Chebyshev.theta N * Real.log 2 + Real.log N * (Chebyshev.psi N - Chebyshev.theta N) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta, Nat.floor_natCast]
  simp only [sum_filter, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h := mem_Ioc.mp hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast h.1
  have hNlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  by_cases hp : n.Prime
  · simp [hp, hp.prime.isPrimePow]
  · by_cases hz : IsPrimePow n
    · simp only [hz, hp, ite_true, ite_false, not_false_eq_true, zero_mul, zero_add]
      have hfac : (2 : ℝ) ≤ n.minFac := by exact_mod_cast (Nat.minFac_prime hz.ne_one).two_le
      have hlambda : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_pos hz]
        exact Real.log_le_log (by norm_num) hfac
      calc
        Real.log n * Real.log 2 ≤ Real.log N * Real.log 2 := by
          exact mul_le_mul_of_nonneg_right (Real.log_le_log hnpos (by exact_mod_cast h.2))
            (Real.log_nonneg (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_left hlambda hNlog
    · simp [hp, hz, ArithmeticFunction.vonMangoldt_apply]

private theorem log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hroot := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0))
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0.le] at hroot
  have hl : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
  have hpow := pow_le_pow_left₀ (Real.log_nonneg hx) hl 2
  nlinarith [Real.sq_sqrt (Real.sqrt_nonneg x)]

/-- The sum uses log of the entire prime power, including its exponent. -/
theorem weight_sum_le (N : ℕ) :
    ∑ n ∈ (range (N + 1)).filter IsPrimePow, Real.log n ≤ weightConst * N := by
  classical
  have hsets : (range (N + 1)).filter IsPrimePow = (Ioc 0 N).filter IsPrimePow := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hn, hpp⟩
      exact ⟨⟨Nat.pos_of_ne_zero hpp.ne_zero, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hn⟩, hpp⟩
      exact ⟨by omega, hpp⟩
  rw [hsets]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx
  have htheta := mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x hpos.le) hlog2.le
  have herr := mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx) hlog
  have hs := mul_le_mul_of_nonneg_left (log_sq_le_sqrt hx) (Real.sqrt_nonneg (N : ℝ))
  have hscale := weighted_comparison N
  apply (le_of_mul_le_mul_right · hlog2)
  unfold weightConst
  rw [add_mul, add_mul]
  have cancel : 32 / Real.log 2 * (N : ℝ) * Real.log 2 = 32 * N := by
    field_simp
  rw [cancel]
  nlinarith [Real.sq_sqrt hpos.le]

end PrimePowerWeights

end

-- OrderCoverSegments
section

namespace OrderCoverSegments
open Finset

noncomputable def prefixWeight (s : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ z ∈ s.filter (· < a), w z

noncomputable def bucket (s : Finset ℕ) (w : ℕ → ℝ) (W : ℝ) (a : ℕ) : ℕ :=
  ⌊prefixWeight s w a / W⌋₊

theorem bucket_cost (s : Finset ℕ) (w : ℕ → ℝ) {W : ℝ} (hW : 0 < W)
    (hw : ∀ z ∈ s, 0 ≤ w z) (a : ℕ) :
    bucket s w W a * W ≤ prefixWeight s w a := by
  apply (le_div_iff₀ hW).mp
  exact Nat.floor_le (div_nonneg (sum_nonneg fun z hz => hw z (mem_filter.mp hz).1) hW.le)

theorem bucket_weight (s : Finset ℕ) (w : ℕ → ℝ) {W M : ℝ} (hW : 0 < W)
    (hM : 0 ≤ M) (hw : ∀ z ∈ s, 0 ≤ w z ∧ w z ≤ M) (i : ℕ) :
    (∑ z ∈ s.filter (fun z => bucket s w W z = i), w z) ≤ W + M := by
  classical
  let T := s.filter (fun z => bucket s w W z = i)
  change T.sum w ≤ W + M
  by_cases he : T.Nonempty
  · let a := T.min' he
    let b := T.max' he
    have ha : a ∈ T := min'_mem _ _
    have hb : b ∈ T := max'_mem _ _
    have hia := (mem_filter.mp ha).2
    have hib := (mem_filter.mp hb).2
    have h1 := bucket_cost s w hW (fun z hz => (hw z hz).1) a
    rw [hia] at h1
    have h2 : prefixWeight s w b < (i+1 : ℝ) * W := by
      apply (div_lt_iff₀ hW).mp
      have := Nat.lt_floor_add_one (prefixWeight s w b / W)
      change prefixWeight s w b / W < (bucket s w W b : ℝ) + 1 at this
      simpa [hib] using this
    let P := s.filter (· < a)
    let R := s.filter (· < b)
    have hdis : Disjoint P T := by
      apply disjoint_left.mpr
      intro z hz ht
      exact (not_lt_of_ge (min'_le T z ht)) (mem_filter.mp hz).2
    have hsub : P ∪ T ⊆ insert b R := by
      intro z hz
      rcases mem_union.mp hz with hp | ht
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
          lt_of_lt_of_le (mem_filter.mp hp).2 (le_max' T a ha)⟩
      · by_cases hzb : z = b
        · simp [hzb]
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp ht).1,
            lt_of_le_of_ne (le_max' T z ht) hzb⟩)
    have hle := sum_le_sum_of_subset_of_nonneg (f := w) hsub (by
      intro z hz _
      rcases mem_insert.mp hz with rfl | hz
      · exact (hw _ (mem_filter.mp hb).1).1
      · exact (hw _ (mem_filter.mp hz).1).1)
    have hbr : b ∉ R := by simp [R]
    rw [sum_union hdis, sum_insert hbr] at hle
    change prefixWeight s w a + T.sum w ≤ w b + prefixWeight s w b at hle
    have hbM := (hw _ (mem_filter.mp hb).1).2
    linarith
  · simp [not_nonempty_iff_eq_empty.mp he]; linarith

end OrderCoverSegments

end

-- OrderCoverCounting
section

/-! An elementary bound on the number of sets of distinct positive integers
with sum at most Q, used in counting the possible sets of large prime parts. -/

namespace OrderCoverCounting

open Finset

def smallSubsets (Q : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 Q).powerset.filter (fun J => ∑ i ∈ J, i ≤ Q)

theorem mem_smallSubsets {Q : ℕ} {J : Finset ℕ} :
    J ∈ smallSubsets Q ↔ J ⊆ Icc 1 Q ∧ ∑ i ∈ J, i ≤ Q := by
  simp [smallSubsets]

private theorem exp_weight_sum (t : ℝ) (n : ℕ) :
    t * (∑ i ∈ Icc 1 n, Real.exp (-(i : ℝ) * t)) + Real.exp (-(n : ℝ) * t) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext a
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp)]
    have hs : Real.exp (-(n : ℝ) * t) =
        Real.exp (-((n + 1 : ℕ) : ℝ) * t) * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
      (Real.exp_pos (-((n + 1 : ℕ) : ℝ) * t)).le
    rw [← hs] at hb
    nlinarith only [ih, hb]

private theorem sum_weight_le (t : ℝ) (ht : 0 < t) (Q : ℕ) :
    (∑ i ∈ Icc 1 Q, Real.exp (-(i : ℝ) * t)) ≤ 1 / t := by
  apply (le_div_iff₀ ht).2
  linarith [exp_weight_sum t Q, Real.exp_pos (-(Q : ℝ) * t),
    mul_comm (∑ i ∈ Icc 1 Q, Real.exp (-(i : ℝ) * t)) t]

theorem cardinal_le_exp (Q : ℕ) (t : ℝ) (ht : 0 < t) :
    ((smallSubsets Q).card : ℝ) ≤ Real.exp ((Q : ℝ) * t + 1 / t) := by
  let wt := fun i : ℕ => Real.exp (-(i : ℝ) * t)
  have hprod (J : Finset ℕ) : (∏ i ∈ J, wt i) = Real.exp (-(∑ i ∈ J, (i : ℝ)) * t) := by
    rw [show -(∑ i ∈ J, (i : ℝ)) * t = ∑ i ∈ J, (-(i : ℝ) * t) by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]]
    exact (Real.exp_sum _ _).symm
  have hind (J : Finset ℕ) (hJ : J ∈ smallSubsets Q) :
      Real.exp (-(Q : ℝ) * t) ≤ ∏ i ∈ J, wt i := by
    rw [hprod, Real.exp_le_exp]
    have hs : (∑ i ∈ J, (i : ℝ)) ≤ Q := by
      rw [← Nat.cast_sum]
      exact_mod_cast (mem_smallSubsets.mp hJ).2
    exact mul_le_mul_of_nonneg_right (neg_le_neg hs) ht.le
  have hmoment : (smallSubsets Q).card * Real.exp (-(Q : ℝ) * t) ≤ Real.exp (1 / t) := calc
    _ = ∑ _J ∈ smallSubsets Q, Real.exp (-(Q : ℝ) * t) := by simp
    _ ≤ ∑ J ∈ smallSubsets Q, ∏ i ∈ J, wt i := sum_le_sum hind
    _ ≤ ∑ J ∈ (Icc 1 Q).powerset, ∏ i ∈ J, wt i := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset _ _
      · intro J _ _
        rw [hprod]
        exact (Real.exp_pos _).le
    _ = ∏ i ∈ Icc 1 Q, (1 + wt i) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ i ∈ Icc 1 Q, wt i) := by
      apply Real.prod_one_add_le_exp_sum
      intro i
      exact (Real.exp_pos _).le
    _ ≤ Real.exp (1 / t) := Real.exp_le_exp.mpr (sum_weight_le t ht Q)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hmoment
  have h := (div_le_iff₀ (Real.exp_pos ((Q : ℝ) * t))).mp hmoment
  simpa only [Real.exp_add, mul_comm] using h

/-- At most exp(2 sqrt(Q)) distinct sets of positive integers have sum ≤ Q. -/
theorem cardinal_le_exp_sqrt (Q : ℕ) :
    ((smallSubsets Q).card : ℝ) ≤ Real.exp (2 * Real.sqrt (Q : ℝ)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hp
  · have hcard : (smallSubsets 0).card ≤ 1 := by
      calc
        _ ≤ (Icc 1 0).powerset.card := card_filter_le _ _
        _ = 1 := by simp
    simpa using (show ((smallSubsets 0).card : ℝ) ≤ 1 by exact_mod_cast hcard)
  have hs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have he := cardinal_le_exp Q (1 / Real.sqrt (Q : ℝ)) (by positivity)
  convert he using 2
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Q by positivity)]

theorem card_le_two_sqrt {Q : ℕ} {J : Finset ℕ} (h : J ∈ smallSubsets Q) :
    (J.card : ℝ) ≤ 2 * Real.sqrt Q := by
  classical
  obtain ⟨hparts, hsum⟩ := mem_smallSubsets.mp h
  rcases Nat.eq_zero_or_pos Q with rfl | hp
  · have hJ : J = ∅ := by simpa using hparts
    simp [hJ]
  let r := Real.sqrt (Q : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hp)
  let lo := J.filter (fun i : ℕ => (i : ℝ) ≤ r)
  let hi := J.filter (fun i : ℕ => ¬(i : ℝ) ≤ r)
  have hlo : lo ⊆ Icc 1 ⌊r⌋₊ := by
    intro i hi
    obtain ⟨hm, hs⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hparts hm)).1, (Nat.le_floor hs)⟩
  have hloN : lo.card ≤ ⌊r⌋₊ := by simpa [Nat.card_Icc] using card_le_card hlo
  have hloR : (lo.card : ℝ) ≤ r :=
    le_trans (by exact_mod_cast hloN) (Nat.floor_le hr.le)
  have hhi : (hi.card : ℝ) * r ≤ r * r := calc
    _ = ∑ _i ∈ hi, r := by simp
    _ ≤ ∑ i ∈ hi, (i : ℝ) := by
      apply sum_le_sum
      intro i hi'
      exact le_of_lt (lt_of_not_ge (mem_filter.mp hi').2)
    _ ≤ ∑ i ∈ J, (i : ℝ) := sum_le_sum_of_subset_of_nonneg
      (show hi ⊆ J from filter_subset _ _) (fun i _ _ => Nat.cast_nonneg i)
    _ ≤ (Q : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hsum
    _ = r * r := by simp [r, ← sq]
  have hhiR : (hi.card : ℝ) ≤ r := (mul_le_mul_iff_left₀ hr).mp hhi
  have hsplit : lo.card + hi.card = J.card := card_filter_add_card_filter_not ..
  have hsplitR : (lo.card : ℝ) + hi.card = J.card := by exact_mod_cast hsplit
  change (J.card : ℝ) ≤ 2 * r
  linarith

end OrderCoverCounting

end

-- PermutationOrderCover
section

namespace PermutationOrderCover
open Finset
open PrimePowerWeights OrderCoverSegments OrderCoverCounting

theorem cover (k Q : ℕ) (hk : 2 ≤ k) (hQ : 0 < Q) :
    ∃ C : Finset ℕ, C.Nonempty ∧ (∀ d ∈ C, 0 < d) ∧
      (∀ g : Equiv.Perm (Fin k), ∃ d ∈ C, orderOf g ∣ d) ∧
      (C.card : ℝ) ≤ Real.exp (2*Real.sqrt Q) ∧
      ∀ d ∈ C, Real.log d ≤ (1+2*Real.sqrt Q)*(weightConst*k/Q+Real.log k) := by
  classical
  let P := (range (k+1)).filter IsPrimePow
  let w := fun z : ℕ => Real.log z
  let W : ℝ := weightConst * k / Q
  let B := bucket P w W
  let parts := fun J : Finset ℕ => P.filter (fun z => B z ∈ insert 0 J)
  let d := fun J : Finset ℕ => (parts J).prod id
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hW : 0 < W := div_pos (mul_pos weightConst_pos hk') hQ'
  have hP {z : ℕ} (hz : z ∈ P) : 0 < z ∧ z ≤ k := by
    have hz' := mem_filter.mp hz
    exact ⟨Nat.pos_of_ne_zero hz'.2.ne_zero, Nat.le_of_lt_succ (mem_range.mp hz'.1)⟩
  have hw {z : ℕ} (hz : z ∈ P) : 0 ≤ w z ∧ w z ≤ Real.log k :=
    ⟨Real.log_nonneg (by exact_mod_cast (hP hz).1),
      Real.log_le_log (by exact_mod_cast (hP hz).1) (by exact_mod_cast (hP hz).2)⟩
  have hB (z : ℕ) : (B z : ℝ)*W ≤ weightConst*z := by
    apply (bucket_cost P w hW (fun a ha => (hw ha).1) z).trans
    apply le_trans _ (weight_sum_le z)
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨hpa, haz⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hpa).2⟩
    · intro a ha _
      exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (mem_filter.mp ha).2.ne_zero)
  refine ⟨(smallSubsets Q).image d, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨d ∅, mem_image_of_mem _ (mem_smallSubsets.mpr (by simp))⟩
  · intro v hv
    obtain ⟨J, _, rfl⟩ := mem_image.mp hv
    exact prod_pos fun z hz => (hP (mem_filter.mp hz).1).1
  · intro g
    obtain ⟨S, hpow, hsum, horder⟩ := PermutationOrderSupport.permutationSupport g
    let J := (S.image B).erase 0
    have hJs : J.sum id ≤ Q := by
      have h1 : J.sum id ≤ ∑ z ∈ S, B z := calc
        _ ≤ (S.image B).sum id := sum_le_sum_of_subset (erase_subset _ _)
        _ ≤ _ := sum_image_le_of_nonneg (f := id) (fun _ _ => Nat.zero_le _)
      have h2 : ((∑ z ∈ S, B z : ℕ) : ℝ)*W ≤ weightConst*k := calc
        _ = ∑ z ∈ S, ((B z : ℝ)*W) := by simp [sum_mul]
        _ ≤ _ := sum_le_sum (fun z _ => hB z)
        _ = weightConst*(S.sum id : ℕ) := by simp [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) weightConst_pos.le
      have h3 : weightConst * k = (Q : ℝ)*W := by unfold W; field_simp
      rw [h3] at h2
      exact h1.trans (by exact_mod_cast (le_of_mul_le_mul_right h2 hW))
    have hJ : J ∈ smallSubsets Q := by
      apply mem_smallSubsets.mpr
      refine ⟨?_, hJs⟩
      intro i hi
      have : i ≤ J.sum id := single_le_sum (fun a _ => Nat.zero_le (id a)) hi
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_erase.mp hi).1, this.trans hJs⟩
    refine ⟨d J, mem_image_of_mem _ hJ, horder.trans (prod_dvd_prod_of_subset _ _ id ?_)⟩
    intro z hz
    have hzk : z ≤ k := (show z ≤ S.sum id from single_le_sum (fun a _ => Nat.zero_le (id a)) hz).trans hsum
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpow _ hz⟩, ?_⟩
    by_cases h : B z = 0
    · simp [h]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨h, mem_image_of_mem _ hz⟩)
  · exact (by exact_mod_cast (card_image_le : ((smallSubsets Q).image d).card ≤ (smallSubsets Q).card) : (((smallSubsets Q).image d).card : ℝ) ≤ (smallSubsets Q).card).trans (cardinal_le_exp_sqrt Q)
  · intro v hv
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp hv
    have hjc := card_le_two_sqrt hJ
    have hnat := card_insert_le 0 J
    have hcard : ((insert 0 J).card : ℝ) ≤ 1+2*Real.sqrt Q := by
      have h : ((insert 0 J).card : ℝ) ≤ (J.card : ℝ)+1 := by exact_mod_cast hnat
      linarith
    have hmass (i : ℕ) : (∑ z ∈ (parts J).filter (fun z => B z = i), w z) ≤ W+Real.log k := by
      apply le_trans _ (bucket_weight P w hW (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (fun z hz => hw hz) i)
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz1).1, hz2⟩
      · intro z hz _
        exact (hw (mem_filter.mp hz).1).1
    calc
      Real.log (d J : ℕ) = ∑ z ∈ parts J, w z := by
        simp only [d, Nat.cast_prod, id_eq]
        exact Real.log_prod (fun z hz => by exact_mod_cast (hP (mem_filter.mp hz).1).1.ne')
      _ = ∑ i ∈ insert 0 J, ∑ z ∈ (parts J).filter (fun z => B z = i), w z :=
        (sum_fiberwise_of_maps_to (fun z hz => (mem_filter.mp hz).2) w).symm
      _ ≤ ∑ _i ∈ insert 0 J, (W+Real.log k) := sum_le_sum (fun i _ => hmass i)
      _ = ((insert 0 J).card : ℝ) * (W+Real.log k) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (add_nonneg hW.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))))

end PermutationOrderCover

end

-- OrderCoverParameters
section

/-!
# Choosing the segment parameter for the order cover

The cover count contributes an exponential in the square root of the segment
parameter. The maximum exponent contributes a linear factor in that square
root, times a quotient and a logarithm. The choice below bounds their combined
logarithmic word length by a constant multiple of `k / log k`.
-/

namespace OrderCoverParameters

noncomputable def parameter (A : ℝ) (k : ℕ) : ℕ :=
  ⌊(Real.log (k : ℝ) / max 4 (2 * A)) ^ 2⌋₊

noncomputable def lengthBound (A B c e : ℝ) (k Q : ℕ) : ℝ :=
  Real.log 2 + Real.exp (A * Real.sqrt (Q : ℝ)) * Real.log 3 +
    (1 + B * Real.sqrt (Q : ℝ)) *
      (c * (k : ℝ) / (Q : ℝ) + e * Real.log (k : ℝ))

theorem optimize (A B c e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      2 ≤ k ∧ 0 < parameter A k ∧ parameter A k ≤ k ∧
      lengthBound A B c e k (parameter A k) ≤ C * (k : ℝ) / Real.log (k : ℝ) := by
  let s : ℝ := max 4 (2 * A)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hsA : 2 * A ≤ s := le_max_right _ _
  have hs : 0 < s := by linarith
  let C := Real.log 2 + 2 * Real.log 3 + (1 + B) * (2 * s ^ 2 * c + 6 * e)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (2 * s))
  refine ⟨C, hC, max K 2, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_max_left K 2).trans hk
  let t := Real.log (k : ℝ)
  have ht : 2 * s < t := (Real.lt_log_iff_exp_lt hk0).mpr (hK.trans_le hKk)
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hexp : Real.exp t = (k : ℝ) := Real.exp_log hk0
  have hpow2 := Real.pow_div_factorial_le_exp t ht0.le 2
  have hpow3 := Real.pow_div_factorial_le_exp t ht0.le 3
  rw [hexp] at hpow2 hpow3
  norm_num [Nat.factorial] at hpow2 hpow3
  let z := t / s
  let Q := parameter A k
  have hz : 2 < z := (lt_div_iff₀ hs).mpr ht
  have hz0 : 0 < z := by linarith
  have hzHalf : z ≤ t / 2 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hs4)]
  have hQu : (Q : ℝ) ≤ z ^ 2 := Nat.floor_le (sq_nonneg z)
  have hQl : z ^ 2 < (Q : ℝ) + 1 := Nat.lt_floor_add_one (z ^ 2)
  have hQfloor : z ^ 2 ≤ 2 * (Q : ℝ) := by
    nlinarith [sq_nonneg (z - 2)]
  have hQpos : 0 < (Q : ℝ) := by nlinarith [sq_pos_of_pos hz0]
  have hQk : (Q : ℝ) ≤ k := by
    have hsq : z ^ 2 ≤ (t / 2) ^ 2 := by gcongr
    nlinarith
  have hroot : Real.sqrt (Q : ℝ) ≤ z :=
    (Real.sqrt_le_iff).mpr ⟨hz0.le, hQu⟩
  have hrootT : Real.sqrt (Q : ℝ) ≤ t := hroot.trans (by linarith)
  have hQquot : t ^ 2 / (Q : ℝ) ≤ 2 * s ^ 2 := by
    apply (div_le_iff₀ hQpos).mpr
    calc
      t ^ 2 = z ^ 2 * s ^ 2 := by dsimp [z]; field_simp
      _ ≤ (2 * (Q : ℝ)) * s ^ 2 :=
        mul_le_mul_of_nonneg_right hQfloor (sq_nonneg s)
      _ = _ := by ring
  have hArg : A * Real.sqrt (Q : ℝ) ≤ t / 2 := by
    calc
      A * Real.sqrt (Q : ℝ) ≤ A * z := mul_le_mul_of_nonneg_left hroot hA
      _ = (A * t) / s := by dsimp [z]; ring
      _ ≤ t / 2 := (div_le_iff₀ hs).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hsA ht0.le])
  have htExp : t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t/2)]
  have hExpSq : Real.exp (t / 2) * Real.exp (t / 2) = (k : ℝ) := by
    rw [← Real.exp_add, show t / 2 + t / 2 = t by ring, hexp]
  have hExpTerm : Real.exp (A * Real.sqrt (Q : ℝ)) * t ≤ 2 * (k : ℝ) := by
    calc
      _ ≤ Real.exp (t / 2) * (2 * Real.exp (t / 2)) :=
        mul_le_mul (Real.exp_le_exp.mpr hArg) htExp ht0.le (Real.exp_pos _).le
      _ = _ := by rw [← hExpSq]; ring
  have hFactor : 1 + B * Real.sqrt (Q : ℝ) ≤ (1 + B) * t := by
    linarith [mul_le_mul_of_nonneg_left hrootT hB]
  have hTail :
      ((1 + B * Real.sqrt (Q : ℝ)) * (c * (k : ℝ) / (Q : ℝ) + e * t)) * t ≤
      ((1 + B) * (2 * s ^ 2 * c + 6 * e)) * k := by
    calc
      _ ≤ (((1 + B) * t) * (c * (k : ℝ) / (Q : ℝ) + e * t)) * t := by
        gcongr
      _ = (1 + B) * ((t ^ 2 / (Q : ℝ)) * (c * (k : ℝ)) + e * t ^ 3) := by ring
      _ ≤ (1 + B) * ((2 * s ^ 2) * (c * (k : ℝ)) + e * (6 * k)) := by
        have hCube : t ^ 3 ≤ 6 * (k : ℝ) := by linarith
        gcongr
      _ = _ := by ring
  have htK : t ≤ (k : ℝ) := Real.log_le_self hk0.le
  refine ⟨hk2, by exact_mod_cast hQpos, by exact_mod_cast hQk, ?_⟩
  apply (le_div_iff₀ ht0).mpr
  change (Real.log 2 + Real.exp (A * Real.sqrt (Q : ℝ)) * Real.log 3 +
    (1 + B * Real.sqrt (Q : ℝ)) * (c * (k : ℝ) / (Q : ℝ) + e * t)) * t ≤ C * k
  dsimp only [C]
  linarith [mul_le_mul_of_nonneg_left htK hl2.le,
    mul_le_mul_of_nonneg_right hExpTerm hl3.le, hTail]

end OrderCoverParameters

end

-- PositivePermutationIdentities
section

/-! From a cover of permutation orders to balanced binary identities and
indistinguishable inputs when the DFA reads letters from left to right. -/

namespace PositivePermutationIdentities

open PositiveWordConstruction

theorem log_length_pos_argument {u v : List Bool} (hne : u ≠ v) (hl : u.length = v.length) :
    0 < u.length := by
  cases u with
  | nil => cases v <;> simp_all
  | cons a as => simp

/-- Converts a finite set covering all group element orders into explicit
words, preserving the bounds on its cardinality and on the logarithm of
every exponent. The statement holds for any group admitting such a cover. -/
theorem identity_of_cover_estimates (G : Type*) [Group G]
    (C : Finset ℕ) (hC : C.Nonempty) (hpos : ∀ d ∈ C, 0 < d)
    (hcover : ∀ g : G, ∃ d ∈ C, orderOf g ∣ d)
    (r t : ℝ) (hcard : (C.card : ℝ) ≤ r) (hlog : ∀ d ∈ C, Real.log d ≤ t) :
    ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧
      (∀ b, u.count b = v.count b) ∧
      (∀ x y : G, wordValue x y u = wordValue x y v) ∧
      Real.log u.length ≤ Real.log 2 + r * Real.log 3 + t := by
  classical
  obtain ⟨d, hd⟩ := hC
  let D := C.max' ⟨d, hd⟩
  have hDm : D ∈ C := Finset.max'_mem _ _
  let es := (C.erase d).toList
  have hgeo : ∀ e ∈ es, e ≤ D := by
    intro e he
    exact Finset.le_max' _ _ (Finset.mem_of_mem_erase (by simpa [es] using he))
  have hpow : ∀ g : G, ∃ e ∈ d :: es, 0 < e ∧ g ^ e = 1 := by
    intro g
    obtain ⟨e, hem, he⟩ := hcover g
    refine ⟨e, ?_, hpos e hem, orderOf_dvd_iff_pow_eq_one.mp he⟩
    by_cases heq : e = d
    · simp [heq]
    · simp [es, heq, hem]
  obtain ⟨u, v, hne, hl, hcount, hlength, hid⟩ :=
    identity_of_cover G d D es (hpos _ hd) (Finset.le_max' _ _ hd) hgeo hpow
  refine ⟨u, v, hne, hl, hcount, hid, ?_⟩
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast hpos _ hDm
  have hlenpos : 0 < (u.length : ℝ) := by
    exact_mod_cast log_length_pos_argument hne hl
  have hrInt : es.length ≤ C.card := by
    simpa [es] using Finset.card_le_card (Finset.erase_subset d C)
  have hr : (es.length : ℝ) ≤ r := (by exact_mod_cast hrInt : (es.length : ℝ) ≤ C.card).trans hcard
  have hlreal : (u.length : ℝ) ≤ 2 * 3 ^ es.length * (D : ℝ) := by exact_mod_cast hlength
  calc
    Real.log u.length ≤ Real.log (2 * 3 ^ es.length * (D : ℝ)) :=
      Real.log_le_log hlenpos hlreal
    _ = Real.log 2 + (es.length : ℝ) * Real.log 3 + Real.log D := by
      rw [Real.log_mul (by positivity) (ne_of_gt hDpos), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
    _ ≤ Real.log 2 + r * Real.log 3 + t := by
      have hterm := mul_le_mul_of_nonneg_right hr
        (Real.log_nonneg (by norm_num : 1 ≤ (3 : ℝ)))
      linarith [hlog D hDm]

/-- Balanced positive identities with the auxiliary cover parameter left free.
The integer parameter determines the tradeoff between the number of cover
exponents and the largest one. -/
theorem identity_of_parameters (k Q : ℕ) (hk : 2 ≤ k) (hQ : 0 < Q) :
    ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧
      (∀ b, u.count b = v.count b) ∧
      (∀ x y : Equiv.Perm (Fin k), wordValue x y u = wordValue x y v) ∧
      Real.log u.length ≤ Real.log 2 + Real.exp (2 * Real.sqrt Q) * Real.log 3 +
        (1 + 2 * Real.sqrt Q) * (PrimePowerWeights.weightConst * k / Q + Real.log k) := by
  obtain ⟨C, hC, hpos, hcover, hcard, hlog⟩ := PermutationOrderCover.cover k Q hk hQ
  exact identity_of_cover_estimates (Equiv.Perm (Fin k)) C hC hpos hcover _ _ hcard hlog

/-- Distinct, balanced positive identities of the symmetric group on k
points, with logarithmic length at most a constant times k / log k. -/
theorem short_balanced_identities :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧
        (∀ b, u.count b = v.count b) ∧
        (∀ x y : Equiv.Perm (Fin k), wordValue x y u = wordValue x y v) ∧
        Real.log u.length ≤ C * k / Real.log k := by
  obtain ⟨C, hC, K, hK⟩ :=
    OrderCoverParameters.optimize 2 2 PrimePowerWeights.weightConst 1
      (by norm_num) (by norm_num) PrimePowerWeights.weightConst_pos.le (by norm_num)
  refine ⟨C, hC, K, ?_⟩
  intro k hk
  obtain ⟨hk2, hQ, _, hbound⟩ := hK k hk
  obtain ⟨u, v, hne, hl, counts, hid, hlog⟩ :=
    identity_of_parameters k (OrderCoverParameters.parameter 2 k) hk2 hQ
  exact ⟨u, v, hne, hl, counts, hid,
    hlog.trans (by simpa only [OrderCoverParameters.lengthBound, one_mul] using hbound)⟩

end PositivePermutationIdentities

end

-- SWPAsymptotic
section

/-!
# From short transformation identities to hard pairs at every length

The input `ShortIdentities a` bounds the length of identities of the full
transformation monoid. The finite-state interpretation of `sep` is isolated
in `IdentityLowerBound`, so this file also works with other definitions of
the minimum number of separating states.
-/

namespace SWPAsymptotic

def ShortLaws (Law : ℕ → List Bool → List Bool → Prop) (a : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧ Law k u v ∧
      Real.log (u.length : ℝ) ≤ a * (k : ℝ) / Real.log (k : ℝ)

def ShortIdentities (a : ℝ) : Prop :=
  ShortLaws (fun k u v => ∀ (step : Fin k → Bool → Fin k) (q : Fin k),
    u.foldl step q = v.foldl step q) a

def IdentityLowerBound (sep : List Bool → List Bool → ℕ) : Prop :=
  ∀ (k : ℕ) (u v : List Bool), u ≠ v →
    (∀ (step : Fin k → Bool → Fin k) (q : Fin k),
      u.foldl step q = v.foldl step q) → k < sep u v

def AllLengths (sep : List Bool → List Bool → ℕ) (a : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ u v : List Bool,
    u.length = n ∧ v.length = n ∧ u ≠ v ∧
      Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / a < (sep u v : ℝ)

private theorem large_logs (s t : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      s < Real.log (n : ℝ) ∧ t < Real.log (Real.log (n : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (max s (Real.exp t)))
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := hN.trans_le hNn
  have hnpos : 0 < (n : ℝ) := (Real.exp_pos _).trans h
  have hlog := (Real.lt_log_iff_exp_lt hnpos).mpr h
  have ht := (le_max_right s (Real.exp t)).trans_lt hlog
  exact ⟨(le_max_left s (Real.exp t)).trans_lt hlog,
    (Real.lt_log_iff_exp_lt ((Real.exp_pos t).trans ht)).mpr ht⟩

theorem allLengths_of_shortLaws {Law : ℕ → List Bool → List Bool → Prop}
    {sep : List Bool → List Bool → ℕ}
    (hsep : ∀ k u v, u ≠ v → Law k u v → k < sep u v)
    (happend : ∀ k u v w, Law k u v → Law k (u ++ w) (v ++ w))
    {a : ℝ} (ha : 0 < a) (hshort : ShortLaws Law a) : AllLengths sep a := by
  obtain ⟨K, hK⟩ := hshort
  obtain ⟨N, hN⟩ := large_logs (max (K : ℝ) 1) (2 * a)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hlog, hloglog⟩ := hN n hn
  let x := Real.log (n : ℝ)
  have hKx : (K : ℝ) < x := (le_max_left (K : ℝ) 1).trans_lt hlog
  have hx : 1 < x := (le_max_right (K : ℝ) 1).trans_lt hlog
  have hxpos : 0 < x := by linarith
  have hll : 2 * a < Real.log x := hloglog
  have hllpos : 0 < Real.log x := Real.log_pos hx
  let y := x * Real.log x / a
  let k := ⌊y⌋₊
  have hypos : 0 < y := div_pos (mul_pos hxpos hllpos) ha
  have hkupper : (k : ℝ) ≤ y := Nat.floor_le hypos.le
  have hround : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have htwox : 2 * x < y := by
    apply (lt_div_iff₀ ha).mpr
    calc
      2 * x * a = x * (2 * a) := by ring
      _ < x * Real.log x := mul_lt_mul_of_pos_left hll hxpos
  have hxk : x < (k : ℝ) := by linarith
  have hkK : K ≤ k := by exact_mod_cast (hKx.trans hxk).le
  have hlogk : Real.log x ≤ Real.log (k : ℝ) := Real.log_le_log hxpos hxk.le
  have hlogkpos := hllpos.trans_le hlogk
  have hbudget : a * (k : ℝ) / Real.log (k : ℝ) ≤ x := by
    apply (div_le_iff₀ hlogkpos).mpr
    calc
      a * (k : ℝ) = (k : ℝ) * a := mul_comm _ _
      _ ≤ x * Real.log x := (le_div_iff₀ ha).mp hkupper
      _ ≤ x * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hlogk hxpos.le
  obtain ⟨u, v, huv, hlen, hid, hsize⟩ := hK k hkK
  have hu : 0 < u.length := by
    cases u <;> cases v <;> simp_all
  have hru : 0 < (u.length : ℝ) := by exact_mod_cast hu
  have hlenreal : (u.length : ℝ) ≤ (n : ℝ) := by
    have hle : Real.log (u.length : ℝ) ≤ Real.log (n : ℝ) := hsize.trans hbudget
    have hnpos : 0 < (n : ℝ) :=
      zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg n)).mp hxpos)
    exact (Real.log_le_log_iff hru hnpos).mp hle
  have hun : u.length ≤ n := by exact_mod_cast hlenreal
  let w := List.replicate (n - u.length) false
  have hdiff : u ++ w ≠ v ++ w := fun h => huv (List.append_inj_left h hlen)
  have hsep' := hsep k (u ++ w) (v ++ w) hdiff (happend k u v w hid)
  have hnext : (k : ℝ) + 1 ≤ (sep (u ++ w) (v ++ w) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hsep'
  refine ⟨u ++ w, v ++ w, ?_, ?_, hdiff, hround.trans_le hnext⟩
  · simp only [w, List.length_append, List.length_replicate]
    omega
  · simp only [w, List.length_append, List.length_replicate]
    omega

theorem allLengths_of_shortIdentities
    {sep : List Bool → List Bool → ℕ} (hsep : IdentityLowerBound sep)
    {a : ℝ} (ha : 0 < a) (hshort : ShortIdentities a) : AllLengths sep a :=
  allLengths_of_shortLaws hsep (fun _ _ _ _ h step q => by
    simp only [List.foldl_append, h step q]) ha hshort

theorem noLogarithmicBound_of_allLengths
    {sep : List Bool → List Bool → ℕ} {a : ℝ} (ha : 0 < a) (hall : AllLengths sep a) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ u v : List Bool,
      u.length = n → v.length = n → u ≠ v → (sep u v : ℝ) ≤ C * Real.log (n : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := hall
  obtain ⟨M, hM⟩ := large_logs 0 (C * a)
  let n := max (max N M) 2
  have hNn : N ≤ n := (le_max_left N M).trans (le_max_left _ _)
  have hMn : M ≤ n := (le_max_right N M).trans (le_max_left _ _)
  have htwo : 2 ≤ n := le_max_right _ _
  obtain ⟨u, v, hu, hv, huv, hhard⟩ := hN n hNn
  obtain ⟨hx, hll⟩ := hM n hMn
  have hstrict : C * Real.log (n : ℝ) <
      Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / a := by
    apply (lt_div_iff₀ ha).mpr
    calc
      C * Real.log (n : ℝ) * a = Real.log (n : ℝ) * (C * a) := by ring
      _ < _ := mul_lt_mul_of_pos_left hll hx
  exact (not_lt_of_ge (hC n htwo u v hu hv huv)) (hstrict.trans hhard)

theorem noLogarithmicBound_of_shortIdentities
    {sep : List Bool → List Bool → ℕ} (hsep : IdentityLowerBound sep)
    {a : ℝ} (ha : 0 < a) (hshort : ShortIdentities a) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ u v : List Bool,
      u.length = n → v.length = n → u ≠ v → (sep u v : ℝ) ≤ C * Real.log (n : ℝ) :=
  noLogarithmicBound_of_allLengths ha (allLengths_of_shortIdentities hsep ha hshort)

end SWPAsymptotic

end

-- PermutationSeparation
section

/-! Permutation identities and the least size of a permutation DFA separating two words. -/

namespace PermutationSeparation

open PositiveWordConstruction

def Law (k : ℕ) (u v : List Bool) : Prop :=
  ∀ x y : Equiv.Perm (Fin k), wordValue x y u = wordValue x y v

theorem Law.append_right {k : ℕ} {u v : List Bool} (h : Law k u v) (w : List Bool) :
    Law k (u ++ w) (v ++ w) := by
  intro x y
  simp only [wordValue_append, h x y]

private theorem map_wordValue {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (x y : G) (w : List Bool) : f (wordValue x y w) = wordValue (f x) (f y) w := by
  induction w with
  | nil => simp [wordValue]
  | cons b bs ih => cases b <;> simp [wordValue, ih]

theorem Law.of_le {k j : ℕ} {u v : List Bool} (h : Law k u v) (hle : j ≤ k) :
    Law j u v := by
  let e : Fin j ↪ Fin k := ⟨Fin.castLE hle,
    fun _ _ h' => Fin.ext (congrArg (fun z : Fin k => z.val) h')⟩
  let f := Equiv.Perm.viaEmbeddingHom e
  intro x y
  apply Equiv.Perm.viaEmbeddingHom_injective e
  simpa only [map_wordValue] using h (f x) (f y)

theorem short_permutation_laws : ∃ a : ℝ, 0 < a ∧ SWPAsymptotic.ShortLaws Law a := by
  obtain ⟨a, ha, K, hK⟩ := PositivePermutationIdentities.short_balanced_identities
  refine ⟨a, ha, K, ?_⟩
  intro k hk
  obtain ⟨u, v, hne, hlen, _, hword, hsize⟩ := hK k hk
  exact ⟨u, v, hne, hlen, hword, hsize⟩

end PermutationSeparation

end

-- SWPGeneralTransfer
section

namespace SWPGeneralTransfer
open Function SWPCyclic PermutationSeparation

def repeatLetters (L : ℕ) : List Bool → List Bool
  | [] => []
  | b :: w => List.replicate (L+1) b ++ repeatLetters L w

theorem repeatLetters_length (L : ℕ) (w : List Bool) :
    (repeatLetters L w).length = (L+1)*w.length := by
  induction w with
  | nil => simp [repeatLetters]
  | cons b w ih => simp [repeatLetters, ih, Nat.mul_succ]; omega

theorem repeatLetters_injective (L : ℕ) : Injective (repeatLetters L) := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [repeatLetters,List.replicate_succ]
  | cons b u ih =>
    intro v h
    cases v with
    | nil => simp [repeatLetters,List.replicate_succ] at h
    | cons c v =>
      simp only [repeatLetters, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      exact congrArg (List.cons b) (ih (List.append_cancel_left h))

theorem run_replicate {Q : Type} (f g : Q → Q) (b : Bool) (L : ℕ) (q : Q) :
    run f g (List.replicate L b) q = (if b then g else f)^[L] q := by
  induction L generalizing q with
  | zero => simp [run]
  | succ L ih => cases b <;> simp [List.replicate_succ,run,ih,Function.iterate_succ_apply]

theorem repeatLetters_run {Q : Type} (f g : Q → Q) (L : ℕ) (w : List Bool) (q : Q) :
    run f g (repeatLetters L w) q = run (f^[L+1]) (g^[L+1]) w q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [repeatLetters,run_append,run_replicate,ih,run]

private theorem run_word {S : Type} (f g : Equiv.Perm S) (w : List Bool) (s : S) :
    run f g w s = (PositiveWordConstruction.wordValue f⁻¹ g⁻¹ w)⁻¹ s := by
  induction w generalizing s with
  | nil => simp [run, PositiveWordConstruction.wordValue]
  | cons b w ih => cases b <;> simp [run, PositiveWordConstruction.wordValue, ih, mul_inv_rev, Equiv.Perm.mul_apply]

private theorem run_map {S T : Type} (e : S ≃ T) (f g : Equiv.Perm S)
    (w : List Bool) (s : S) :
    e (run f g w s) = run ((e.symm.trans f).trans e) ((e.symm.trans g).trans e) w (e s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => cases b <;> simp [run, ih]

theorem permRun {k : ℕ} {u v : List Bool} (h : Law k u v)
    (S : Type) [Fintype S] (hs : Fintype.card S ≤ k)
    (f g : Equiv.Perm S) (s : S) : run f g u s = run f g v s := by
  let e := Fintype.equivFin S
  apply e.injective
  rw [run_map e f g, run_map e f g, run_word, run_word, h.of_le hs]

/-- Uniform permutation macros for the powered pair whose first generator is bijective. -/
def StableMacros (k L : ℕ) (w : List Bool) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ k → ∀ (f g : Q → Q), Bijective f →
    let A := f^[L+1]
    let B := g^[L+1]
    ∃ (D : Set Q) (F G : Equiv.Perm D),
      (∀ q, run A B w q ∈ D) ∧ (∀ q : D, (F q).val = run A B w (A q)) ∧
        (∀ q : D, (G q).val = run A B w (B q))

def transform (k L : ℕ) (w u : List Bool) := liftWord k (repeatLetters L (returnLift w u))

theorem transform_injective (k L : ℕ) (w : List Bool) : Injective (transform k L w) :=
  (liftWord_injective k).comp ((repeatLetters_injective L).comp (returnLift_injective w))

theorem transform_length (k L : ℕ) (w u : List Bool) :
    (transform k L w u).length = k + (k+1)*((L+1)*(w.length + (w.length+1)*u.length)) := by
  simp only [transform,liftWord_length,repeatLetters_length,returnLift_length]

private theorem foldl_run {Q : Type} (step : Q → Bool → Q) (w : List Bool) (q : Q) :
    w.foldl step q = run (fun z => step z false) (fun z => step z true) w q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [run,ih]

theorem transform_identity {k L : ℕ} {w u v : List Bool} (hw : StableMacros k L w)
    (h : Law k u v) : SWPTransfer.IsIdentity k (transform k L w u) (transform k L w v) := by
  intro step q
  rw [foldl_run,foldl_run]
  apply lift_identity
  intro S inst hs f g hf s
  obtain ⟨D,F,G,hD,hF,hG⟩ := hw S hs f g hf
  rw [repeatLetters_run,repeatLetters_run]
  exact returnLift_identity w u v (permRun h) hs _ _ D hD F G hF hG s
  all_goals simp

/-- The remaining quantitative common-word statement suffices for the general theorem. -/
def ShortMacros : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ, ∀ k ≥ K, ∃ (L : ℕ) (w : List Bool),
    StableMacros k L w ∧ Real.log (4 * (k+1:ℕ) * (L+1) * (w.length+1) : ℕ) ≤ b*k/Real.log k

theorem shortIdentities_of_macros (hm : ShortMacros) :
    ∃ a : ℝ, 0 < a ∧ SWPAsymptotic.ShortIdentities a := by
  obtain ⟨b,hb,K,hK⟩ := hm
  obtain ⟨c,hc,N,hN⟩ := short_permutation_laws
  refine ⟨b+c,add_pos hb hc,max K N,?_⟩
  intro k hk
  obtain ⟨L,w,hstable,hw⟩ := hK k ((le_max_left _ _).trans hk)
  obtain ⟨u,v,hne,hlen,hlaw,hu⟩ := hN k ((le_max_right _ _).trans hk)
  refine ⟨transform k L w u, transform k L w v,
    fun he => hne (transform_injective k L w he), by simp [transform_length,hlen],
    transform_identity hstable hlaw,?_⟩
  have hul : 0 < u.length := by
    by_contra! hh
    have h0 : u = [] := List.length_eq_zero_iff.mp (by omega)
    have h1 : v = [] := List.length_eq_zero_iff.mp (by omega)
    exact hne (h0.trans h1.symm)
  let t := 4*(k+1)*(L+1)*(w.length+1)
  have hlength : (transform k L w u).length ≤ t*u.length := by
    rw [transform_length]
    dsimp [t]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hul
    rw [hd]
    ring_nf
    omega
  have ht : 0 < t := by dsimp [t]; positivity
  have hpos : 0 < (transform k L w u).length := by rw [transform_length]; positivity
  calc
    _ ≤ Real.log (t*u.length : ℕ) := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hlength)
    _ = Real.log t + Real.log u.length := by rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    _ ≤ _ := by rw [add_mul,add_div]; exact add_le_add hw hu

end SWPGeneralTransfer

end

-- SWPPowering
section

namespace SWPPowering

open Finset Function

/-- Only primes up to the square-root cutoff are used in the product. -/
def smallPrimes (k : ℕ) : Finset ℕ := (Icc 1 k.sqrt).filter Nat.Prime

def core (k : ℕ) : ℕ := ∏ p ∈ smallPrimes k, p ^ Nat.log p k

def exponent (k : ℕ) : ℕ := k * core k

theorem core_pos (k : ℕ) : 0 < core k := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (mem_filter.mp hp).2.pos _

theorem le_exponent (k : ℕ) : k ≤ exponent k := by
  simpa [exponent] using Nat.mul_le_mul_left k (core_pos k)

theorem exponent_le {k : ℕ} (hk : 0 < k) : exponent k ≤ k ^ (k.sqrt + 1) := by
  have hcard : (smallPrimes k).card ≤ k.sqrt := by
    simpa [smallPrimes] using ((Icc 1 k.sqrt).card_filter_le Nat.Prime)
  have hprod : core k ≤ k ^ (smallPrimes k).card := by
    simpa [core] using (Finset.prod_le_prod' (s := smallPrimes k) (g := fun _ => k)
      (fun p _ => Nat.pow_log_le_self p hk.ne'))
  calc
    exponent k ≤ k * k ^ (smallPrimes k).card := Nat.mul_le_mul_left _ hprod
    _ ≤ k * k ^ k.sqrt := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk hcard)
    _ = _ := by rw [pow_succ, mul_comm]

private theorem smooth_dvd {d k : ℕ} (hd : 0 < d) (hdk : d ≤ k)
    (h : ∀ p ∈ d.primeFactors, p ≤ k.sqrt) : d ∣ exponent k := by
  have sub : d.primeFactors ⊆ smallPrimes k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos, h p hp⟩, pp⟩
  have hc : d ∣ core k := by
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Nat.prod_primeFactors_pow_factorization hd.ne'
      _ ∣ ∏ p ∈ d.primeFactors, p ^ Nat.log p k :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ <|
          Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hp).one_lt
            ((Nat.ordProj_le p hd.ne').trans hdk)
      _ ∣ core k := Finset.prod_dvd_prod_of_subset _ _ _ sub
  exact hc.trans (dvd_mul_left _ _)

/-- Every possible old period divides the universal exponent, possibly after
multiplication by one large prime. -/
theorem period_dvd {d k : ℕ} (hd : 0 < d) (hdk : d ≤ k) :
    d ∣ exponent k ∨ ∃ p, p.Prime ∧ k.sqrt < p ∧ d ∣ exponent k * p := by
  by_cases h : ∀ p ∈ d.primeFactors, p ≤ k.sqrt
  · exact Or.inl (smooth_dvd hd hdk h)
  push Not at h
  obtain ⟨p, hp, hsp⟩ := h
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
  have hcpos : 0 < c := by
    by_contra! hh
    have hzero : c = 0 := Nat.eq_zero_of_le_zero hh
    simp [hzero] at hc
    omega
  have hcs : c ≤ k.sqrt := by
    by_contra! hn
    have hab := Nat.mul_le_mul (show k.sqrt + 1 ≤ p from hsp)
      (show k.sqrt + 1 ≤ c from hn)
    have hr := (Nat.sqrt_lt (m := k) (n := k.sqrt + 1)).mp (Nat.lt_succ_self _)
    omega
  have hce := smooth_dvd hcpos (hcs.trans (Nat.sqrt_le_self _)) (fun q hq =>
    (Nat.le_of_dvd hcpos (Nat.dvd_of_mem_primeFactors hq)).trans hcs)
  refine Or.inr ⟨p, pp, hsp, ?_⟩
  simpa [hc, Nat.mul_comm p c] using Nat.mul_dvd_mul hce (dvd_refl p)

private theorem periodic_power_iff {Q : Type*} {f : Q → Q} {L : ℕ} (hL : 0 < L) (q : Q) :
    q ∈ periodicPts (f^[L]) ↔ q ∈ periodicPts f := by
  constructor
  · rintro ⟨n, hn, h⟩
    apply mk_mem_periodicPts (n := L * n) (Nat.mul_pos hL hn)
    simpa [IsPeriodicPt, IsFixedPt, Function.iterate_mul] using h
  · rintro ⟨n, hn, h⟩
    apply mk_mem_periodicPts (n := n) hn
    change (f^[L])^[n] q = q
    rw [← Function.iterate_mul]
    exact (isPeriodicPt_iff_minimalPeriod_dvd.mpr <|
      h.minimalPeriod_dvd.trans (dvd_mul_left n L))

/-- Every nonzero period of the powered map is one or a prime above the cutoff. -/
theorem powered_period {Q : Type*} [Fintype Q] {k : ℕ} (hk : 0 < k)
    (hQ : Fintype.card Q ≤ k) (f : Q → Q) {q : Q} (hq : q ∈ periodicPts (f^[exponent k])) :
    minimalPeriod (f^[exponent k]) q = 1 ∨
      (minimalPeriod (f^[exponent k]) q).Prime ∧ k.sqrt < minimalPeriod (f^[exponent k]) q := by
  have hL := lt_of_lt_of_le hk (le_exponent k)
  have h0 := (periodic_power_iff hL q).mp hq
  have hd := minimalPeriod_pos_of_mem_periodicPts h0
  have hdle : minimalPeriod f q ≤ k := minimalPeriod_le_card.trans hQ
  have lift (v : ℕ) (hv : minimalPeriod f q ∣ exponent k * v) :
      minimalPeriod (f^[exponent k]) q ∣ v := by
    apply isPeriodicPt_iff_minimalPeriod_dvd.mp
    change (f^[exponent k])^[v] q = q
    rw [← Function.iterate_mul]
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr hv
  rcases period_dvd hd hdle with h | ⟨p, pp, hsp, h⟩
  · exact Or.inl (Nat.dvd_one.mp (lift 1 (by simpa using h)))
  · rcases (Nat.dvd_prime pp).mp (lift p h) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (h2 ▸ ⟨pp, hsp⟩)

/-- After powering, one step sends every state to a recurrent state, and the
restriction to the image is a bijection. -/
theorem powered_range {Q : Type*} [Fintype Q] {k : ℕ} (hk : 0 < k)
    (hQ : Fintype.card Q ≤ k) (f : Q → Q) :
    Set.range (f^[exponent k]) = periodicPts (f^[exponent k]) ∧
    Set.BijOn (f^[exponent k]) (Set.range (f^[exponent k])) (Set.range (f^[exponent k])) := by
  have eqr : Set.range (f^[exponent k]) = periodicPts (f^[exponent k]) := by
    apply Set.Subset.antisymm _ periodicPts_subset_range
    rintro _ ⟨x, rfl⟩
    exact (periodic_power_iff (hk.trans_le (le_exponent k)) _).mpr
      (SWPCyclic.reaches_periodic f x _ (hQ.trans (le_exponent k)))
  exact ⟨eqr, eqr ▸ bijOn_periodicPts _⟩

noncomputable def orbitSet {Q : Type*} [DecidableEq Q] (f : Q → Q) (x : Q) : Finset Q :=
  (range (minimalPeriod f x)).image fun i => f^[i] x

theorem orbitSet_card {Q : Type*} [DecidableEq Q] (f : Q → Q) (x : Q) :
    (orbitSet f x).card = minimalPeriod f x := by
  unfold orbitSet
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp hab

private theorem orbitSet_eq_cycle {Q : Type*} [DecidableEq Q] (f : Q → Q) (x : Q) :
    orbitSet f x = (periodicOrbit f x).toFinset := by
  ext t
  simp only [orbitSet, periodicOrbit_def, Cycle.coe_toFinset, List.mem_toFinset,
    List.mem_map, List.mem_range, mem_image, mem_range]

theorem orbitSet_of_mem {Q : Type*} [DecidableEq Q] {f : Q → Q} {x y : Q}
    (hy : y ∈ orbitSet f x) : orbitSet f y = orbitSet f x := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  have hx : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp
    (lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp hi))
  rw [orbitSet_eq_cycle, orbitSet_eq_cycle, periodicOrbit_apply_iterate_eq hx]

noncomputable def longCycles {Q : Type*} [Fintype Q] [DecidableEq Q] (f : Q → Q) :
    Finset (Finset Q) := (univ.image (orbitSet f)).filter (fun s => 1 < s.card)

theorem longCycles_disjoint {Q : Type*} [Fintype Q] [DecidableEq Q] (f : Q → Q) :
    (longCycles f : Set (Finset Q)).PairwiseDisjoint id := by
  apply Finset.pairwiseDisjoint_iff.mpr
  intro s hs t ht h
  obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  obtain ⟨z, hz⟩ := h
  exact (orbitSet_of_mem (mem_inter.mp hz).1).symm.trans (orbitSet_of_mem (mem_inter.mp hz).2)

noncomputable def cycleLengths {Q : Type*} [Fintype Q] [DecidableEq Q] (g : Q → Q) :
    Finset ℕ := (longCycles g).image card

theorem period_mem_lengths {Q : Type*} [Fintype Q] [DecidableEq Q] {g : Q → Q} {x : Q}
    (h : 1 < minimalPeriod g x) : minimalPeriod g x ∈ cycleLengths g := by
  refine mem_image.mpr ⟨orbitSet g x, mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩,
    orbitSet_card g x⟩
  simpa [orbitSet_card] using h

theorem cycleLengths_prime {Q : Type*} [Fintype Q] [DecidableEq Q] {k : ℕ}
    (hk : 0 < k) (hQ : Fintype.card Q ≤ k) (f : Q → Q) {p : ℕ}
    (hp : p ∈ cycleLengths (f^[exponent k])) : p.Prime ∧ k.sqrt < p := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
  obtain ⟨hm, hlarge⟩ := mem_filter.mp hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  rw [orbitSet_card] at hlarge ⊢
  exact (powered_period hk hQ f (minimalPeriod_pos_iff_mem_periodicPts.mp
    (Nat.zero_lt_of_lt hlarge))).resolve_left hlarge.ne'

theorem iterate_prod_cycleLengths {Q : Type*} [Fintype Q] [DecidableEq Q] {g : Q → Q}
    (hg : Injective g) : g^[∏ p ∈ cycleLengths g, p] = id := by
  funext x
  apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
  by_cases h : 1 < minimalPeriod g x
  · exact dvd_prod_of_mem id (period_mem_lengths h)
  · have hpos := minimalPeriod_pos_of_mem_periodicPts (hg.mem_periodicPts x)
    rw [show minimalPeriod g x = 1 by omega]
    exact one_dvd _

def cutoffExponent (s : ℕ) : ℕ := exponent ((s + 1) ^ 2)

theorem cutoffExponent_bounds (s : ℕ) :
    (s + 1) ^ 2 ≤ cutoffExponent s ∧ cutoffExponent s ≤ (s + 1) ^ (2 * (s + 2)) := by
  refine ⟨le_exponent _, ?_⟩
  have h := exponent_le (k := (s+1)^2) (by positivity)
  rw [Nat.sqrt_eq' (s+1)] at h
  rw [cutoffExponent, pow_mul]
  exact h

theorem cutoff_prime {Q : Type*} [Fintype Q] [DecidableEq Q] {k s : ℕ}
    (hQ : Fintype.card Q ≤ k) (hs : k ≤ (s+1)^2) (f : Q → Q) {p : ℕ}
    (hp : p ∈ cycleLengths (f^[cutoffExponent s])) : p.Prime ∧ s + 1 < p := by
  simpa only [Nat.sqrt_eq'] using cycleLengths_prime (by positivity : 0 < (s+1)^2)
    (hQ.trans hs) f hp

theorem cutoff_longCycles_card {Q : Type*} [Fintype Q] [DecidableEq Q] {k s : ℕ}
    (hQ : Fintype.card Q ≤ k) (hs : k ≤ (s+1)^2) (f : Q → Q) :
    (longCycles (f^[cutoffExponent s])).card ≤ k / (s + 2) := by
  let g := f^[cutoffExponent s]
  let C := longCycles g
  apply (Nat.le_div_iff_mul_le (by omega : 0 < s + 2)).mpr
  calc
    C.card * (s+2) = ∑ _t ∈ C, (s+2) := by simp
    _ ≤ ∑ t ∈ C, t.card := sum_le_sum (fun t ht => (cutoff_prime hQ hs f
      (p := t.card) (mem_image.mpr ⟨t, ht, rfl⟩)).2)
    _ = (C.biUnion id).card := (card_biUnion (longCycles_disjoint g)).symm
    _ ≤ Fintype.card Q := card_le_univ _
    _ ≤ k := hQ

theorem cutoff_lengths_card {Q : Type*} [Fintype Q] [DecidableEq Q] {k s : ℕ}
    (hQ : Fintype.card Q ≤ k) (hs : k ≤ (s+1)^2) (f : Q → Q) :
    (cycleLengths (f^[cutoffExponent s])).card ≤ k / (s+2) :=
  card_image_le.trans (cutoff_longCycles_card hQ hs f)

theorem cutoff_period_product_le {Q : Type*} [Fintype Q] [DecidableEq Q] {k s : ℕ}
    (hk : 0 < k) (hQ : Fintype.card Q ≤ k) (hs : k ≤ (s+1)^2) (f : Q → Q) :
    (∏ p ∈ cycleLengths (f^[cutoffExponent s]), p) ≤ k ^ (k / (s+2)) := by
  let P := cycleLengths (f^[cutoffExponent s])
  have hall (p : ℕ) (hp : p ∈ P) : p ≤ k := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    exact (card_le_univ _).trans hQ
  calc
    ∏ p ∈ P, p ≤ ∏ _p ∈ P, k := Finset.prod_le_prod' hall
    _ = k ^ P.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hk (cutoff_lengths_card hQ hs f)

end SWPPowering

end

-- SWPDrift
section

/-! A finite averaging proof for a common word. Scenarios can contain the
entire automaton, the sink and a column indicator. The alphabet consists of
equally likely choices of a whole horizon of blocks, including multiplicities. -/

namespace SWPDrift

open scoped BigOperators

variable {X A I : Type*} [Fintype A] [Nonempty A] [Fintype I]

private theorem exists_letter (step : X → A → X) (E : X → ℝ) (ρ : ℝ)
    (h : ∀ x, ∑ a, E (step x a) ≤ (Fintype.card A : ℝ) * ρ * E x)
    (x : I → X) : ∃ a, ∑ i, E (step (x i) a) ≤ ρ * ∑ i, E (x i) := by
  have hs : ∑ a : A, ∑ i, E (step (x i) a) ≤ ∑ _a : A, ρ * ∑ i, E (x i) := by
    calc
      _ = ∑ i, ∑ a, E (step (x i) a) := Finset.sum_comm
      _ ≤ ∑ i, ((Fintype.card A : ℝ) * ρ) * E (x i) :=
        Finset.sum_le_sum fun i _ => h (x i)
      _ = _ := by simp [← Finset.mul_sum, mul_assoc]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨a, ha⟩

/-- Iterating the choice of one letter with total energy at most its mean
works simultaneously across all scenarios. -/
theorem exists_word_contraction (step : X → A → X) (E : X → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (h : ∀ x, ∑ a, E (step x a) ≤ (Fintype.card A : ℝ) * ρ * E x)
    (n : ℕ) (x : I → X) :
    ∃ w : List A, w.length = n ∧
      ∑ i, E (w.foldl step (x i)) ≤ ρ ^ n * ∑ i, E (x i) := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := exists_letter step E ρ h x
    obtain ⟨w, hw, he⟩ := ih (fun i => step (x i) a)
    refine ⟨a :: w, by simp [hw], ?_⟩
    calc
      _ ≤ ρ ^ n * ∑ i, E (step (x i) a) := he
      _ ≤ ρ ^ n * (ρ * ∑ i, E (x i)) := mul_le_mul_of_nonneg_left ha (pow_nonneg hρ n)
      _ = _ := by rw [pow_succ]; ring

/-- An absorbing good predicate and uniform positive expected score drift off
it imply a common word. The length condition makes the residual energy less
than the single unit contributed by any bad scenario. -/
theorem common_word_of_drift (step : X → A → X) (good : X → Prop) (score : X → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1) (hs : ∀ x, 0 ≤ score x ∧ score x ≤ 1)
    (hab : ∀ x, good x → ∀ a, good (step x a))
    (hd : ∀ x, ¬ good x →
      (Fintype.card A : ℝ) * (score x + η) ≤ ∑ a, score (step x a))
    (n : ℕ) (hn : (1 - η / 2) ^ n * (2 * (Fintype.card I : ℝ)) < 1) (x : I → X) :
    ∃ w : List A, w.length = n ∧ ∀ i, good (w.foldl step (x i)) := by
  classical
  let E : X → ℝ := fun q => if good q then 0 else 2 - score q
  have hE (q : X) : 0 ≤ E q ∧ E q ≤ 2 - score q := by
    by_cases hq : good q <;> simp [E, hq] <;> linarith [(hs q).2]
  have hρ : 0 ≤ 1 - η / 2 := by linarith
  have hc (q : X) : ∑ a, E (step q a) ≤ (Fintype.card A : ℝ) * (1 - η / 2) * E q := by
    by_cases hq : good q
    · simp [E, hq, hab q hq]
    · have hp : 2 - score q - η ≤ (1 - η / 2) * (2 - score q) := by
        nlinarith [mul_nonneg hη (hs q).1]
      calc
        _ ≤ ∑ a, (2 - score (step q a)) := Finset.sum_le_sum fun a _ => (hE _).2
        _ = (Fintype.card A : ℝ) * 2 - ∑ a, score (step q a) := by simp [Finset.sum_sub_distrib]
        _ ≤ (Fintype.card A : ℝ) * (2 - score q - η) := by linarith [hd q hq]
        _ ≤ (Fintype.card A : ℝ) * ((1 - η / 2) * (2 - score q)) :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
        _ = _ := by simp [E, hq, mul_assoc]
  obtain ⟨w, hw, htot⟩ := exists_word_contraction step E (1 - η / 2) hρ hc n x
  have hstart : ∑ i, E (x i) ≤ 2 * (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ _i : I, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        linarith [(hE (x i)).2, (hs (x i)).1]
      _ = _ := by simp [mul_comm]
  have hsmall := (htot.trans (mul_le_mul_of_nonneg_left hstart (pow_nonneg hρ n))).trans_lt hn
  refine ⟨w, hw, fun i => ?_⟩
  by_contra hi
  have hi' := Finset.single_le_sum (f := fun j => E (w.foldl step (x j)))
    (fun j _ => (hE _).1) (Finset.mem_univ i)
  have hiE : E (w.foldl step (x i)) = 2 - score (w.foldl step (x i)) := if_neg hi
  linarith [hiE, (hs (w.foldl step (x i))).2]

/-- An explicit length for the common horizon word. -/
theorem common_word_log_length [Nonempty I] (step : X → A → X) (good : X → Prop)
    (score : X → ℝ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    (hs : ∀ x, 0 ≤ score x ∧ score x ≤ 1) (hab : ∀ x, good x → ∀ a, good (step x a))
    (hd : ∀ x, ¬ good x →
      (Fintype.card A : ℝ) * (score x + η) ≤ ∑ a, score (step x a)) (x : I → X) :
    ∃ w : List A, w.length = ⌈2 * Real.log (2 * (Fintype.card I : ℝ)) / η⌉₊ + 1 ∧
      ∀ i, good (w.foldl step (x i)) := by
  let V : ℝ := 2 * (Fintype.card I : ℝ)
  let n := ⌈2 * Real.log V / η⌉₊ + 1
  have hV : 0 < V := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hdiv : 2 * Real.log V / η < (n : ℝ) := by
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (2 * Real.log V / η)]
  have hn : -((n : ℝ) * (η / 2)) + Real.log V < 0 := by
    linarith [(div_lt_iff₀ hη).mp hdiv]
  have hρ : 0 ≤ 1 - η / 2 := by linarith
  have hexp : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
    linarith [Real.add_one_le_exp (-(η / 2))]
  apply common_word_of_drift step good score η hη.le hη' hs hab hd n _ x
  change (1 - η / 2) ^ n * V < 1
  calc
    _ ≤ (Real.exp (-(η / 2))) ^ n * V :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hexp n) hV.le
    _ = Real.exp (-((n : ℝ) * (η / 2)) + Real.log V) := by
      rw [← Real.exp_nat_mul, mul_neg, Real.exp_add, Real.exp_log hV]
    _ < 1 := Real.exp_lt_one_iff.mpr hn

end SWPDrift

end

-- SWPSinks
section

/-! Routing a powered permutation and an arbitrary second transformation
into sink strongly connected components. A simple path among permutation
orbits requires a rotation only at the nonsingleton orbits it visits. -/

namespace SWPSinks

open Finset Function Relation

def Terminal {V : Type*} (E : V → V → Prop) (x : V) : Prop :=
  ∀ y, ReflTransGen E x y → ReflTransGen E y x

theorem terminal_closed {V : Type*} {E : V → V → Prop} {x y : V}
    (hx : Terminal E x) (hxy : ReflTransGen E x y) : Terminal E y := by
  intro z hyz
  exact (hx z (hxy.trans hyz)).trans hxy

theorem exists_terminal {V : Type*} [Fintype V] (E : V → V → Prop) (x : V) :
    ∃ y, ReflTransGen E x y ∧ Terminal E y := by
  classical
  let succs (q : V) := univ.filter fun r => ReflTransGen E q r
  have memS (a b : V) : b ∈ succs a ↔ ReflTransGen E a b := by simp [succs]
  have hx : x ∈ succs x := (memS _ _).mpr .refl
  obtain ⟨y, hym, hymin⟩ := Finset.exists_min_image (succs x) (fun q => (succs q).card) ⟨x,hx⟩
  have hxy := (memS _ _).mp hym
  refine ⟨y, hxy, ?_⟩
  intro z hyz
  have hs : succs z ⊆ succs y := fun r hr => (memS _ _).mpr (hyz.trans ((memS _ _).mp hr))
  have heq := Finset.eq_of_subset_of_card_le hs (hymin z ((memS _ _).mpr (hxy.trans hyz)))
  apply (memS _ _).mp
  rw [heq]
  exact (memS _ _).mpr .refl

/-- The stored vertices are exactly the sources of the path's edges. -/
inductive Route {V : Type*} (E : V → V → Prop) (target : V → Prop) : V → List V → Prop
  | stop {x} : target x → Route E target x []
  | step {x y ys} : E x y → Route E target y ys → Route E target x (x :: ys)

theorem route_suffix {V : Type*} {E : V → V → Prop} {target : V → Prop}
    {x : V} {xs : List V} (p : Route E target x xs) (hn : xs.Nodup) {z : V}
    (hz : z ∈ xs) : ∃ zs, Route E target z zs ∧ zs.Nodup := by
  induction p with
  | stop h => simp at hz
  | @step x y ys e q ih =>
    rcases List.mem_cons.mp hz with heq | hm
    · subst z; exact ⟨_, .step e q, hn⟩
    · exact ih (List.nodup_cons.mp hn).2 hm

theorem simple_route {V : Type*} {E : V → V → Prop} {target : V → Prop} {x y : V}
    (p : ReflTransGen E x y) (hy : target y) :
    ∃ xs, Route E target x xs ∧ xs.Nodup := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .stop hy, by simp⟩
  | @head a b hab _ ih =>
    obtain ⟨bs, route, hn⟩ := ih
    by_cases h : a ∈ bs
    · exact route_suffix route hn h
    · exact ⟨a :: bs, .step hab route, List.nodup_cons.mpr ⟨h, hn⟩⟩

def move {Q : Type*} (A B : Q → Q) (q : Q) (a : ℕ) := B (A^[a] q)

def Edges {Q V : Type*} (o : Q → V) (B : Q → Q) (s t : V) : Prop :=
  ∃ z : Q, o z = s ∧ o (B z) = t

theorem realize_route {Q V : Type*} (A B : Q → Q) (o : Q → V) (long : V → Bool) (k : ℕ)
    (hrot : ∀ x z, o x = o z → ∃ a ≤ k, A^[a] x = z ∧ (0 < a → long (o x) = true))
    {x : Q} {vs : List V} {target : V → Prop}
    (r : Route (Edges o B) target (o x) vs) :
    ∃ w : List ℕ, target (o (w.foldl (move A B) x)) ∧
      w.length = vs.length ∧ (∀ a ∈ w, a ≤ k) ∧
      (w.filter (fun a => decide (0 < a))).length ≤ (vs.filter long).length := by
  generalize he : o x = v at r
  induction r generalizing x with
  | stop ht => exact ⟨[], by simpa [he] using ht, rfl, by simp, by simp⟩
  | @step v v' vs e _ ih =>
    obtain ⟨z, hz, hnext⟩ := e
    obtain ⟨a, hak, har, ha⟩ := hrot x z (he.trans hz.symm)
    have hdest : o (move A B x a) = v' := by simpa [move, har] using hnext
    obtain ⟨w, ht, hlen, hsmall, hcount⟩ := ih hdest
    refine ⟨a :: w, ht, by simp [hlen], ?_, ?_⟩
    · simpa [List.mem_cons] using And.intro hak hsmall
    · by_cases hapos : 0 < a
      · have hl : long v = true := he ▸ ha hapos
        simpa [hapos, hl] using hcount
      · cases hv : long v <;> simp [hv, hapos] <;> omega

/-- An orbit path is simple, so one nontrivial rotation is needed at most
once for each nontrivial orbit. The total number of moves is at most the
number of orbits, including all singleton orbits. -/
theorem sparse_route {Q V : Type*} [Fintype V] (A B : Q → Q) (o : Q → V)
    (long : V → Bool) (k : ℕ)
    (hrot : ∀ x z, o x = o z → ∃ a ≤ k, A^[a] x = z ∧ (0 < a → long (o x) = true))
    (x : Q) :
    ∃ w : List ℕ, Terminal (Edges o B) (o (w.foldl (move A B) x)) ∧
      w.length ≤ Fintype.card V ∧ (∀ a ∈ w, a ≤ k) ∧
      (w.filter (fun a => decide (0 < a))).length ≤ (univ.filter fun v => long v).card := by
  classical
  obtain ⟨y, hy, ht⟩ := exists_terminal (Edges o B) (o x)
  obtain ⟨vs, r, hn⟩ := simple_route hy ht
  obtain ⟨w, hgood, hlen, ha, hcount⟩ := realize_route A B o long k hrot r
  refine ⟨w, hgood, ?_, ha, hcount.trans ?_⟩
  · rw [hlen, ← List.toFinset_card_of_nodup hn]; exact Finset.card_le_univ _
  · rw [← List.toFinset_card_of_nodup (hn.filter _)]
    apply Finset.card_le_card
    intro b hb
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp hb)).2

open SWPPowering

section Orbits

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev Orbit (A : Q → Q) := ↥(univ.image (orbitSet A))

noncomputable def project (A : Q → Q) (x : Q) : Orbit A :=
  ⟨orbitSet A x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem mem_own_orbit {A : Q → Q} (hA : Injective A) (x : Q) : x ∈ orbitSet A x := by
  exact mem_image.mpr ⟨0, mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts
    (hA.mem_periodicPts x)), rfl⟩

theorem rotate_in_orbit {A : Q → Q} (hA : Injective A) (k : ℕ)
    (hk : Fintype.card Q ≤ k) (x z : Q) (h : project A x = project A z) :
    ∃ a ≤ k, A^[a] x = z ∧ (0 < a → decide (1 < (project A x).val.card) = true) := by
  have hm : z ∈ orbitSet A x := by rw [show orbitSet A x = orbitSet A z from congrArg Subtype.val h]; exact mem_own_orbit hA z
  obtain ⟨a, ha, hz⟩ := mem_image.mp hm
  have hap : a < minimalPeriod A x := mem_range.mp ha
  refine ⟨a, hap.le.trans (minimalPeriod_le_card.trans hk), hz, ?_⟩
  intro hpos
  change decide (1 < (orbitSet A x).card) = true
  rw [orbitSet_card, decide_eq_true_eq]
  omega

theorem orbit_card (A : Q → Q) : Fintype.card (Orbit A) ≤ Fintype.card Q := by
  simpa only [Orbit, Fintype.card_coe, Finset.card_univ] using
    (Finset.card_image_le (s := (Finset.univ : Finset Q)) (f := orbitSet A))

theorem long_orbit_card (A : Q → Q) :
    (univ.filter (fun v : Orbit A => decide (1 < v.val.card))).card ≤ (longCycles A).card := by
  classical
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro x hx
    exact mem_filter.mpr ⟨x.property, by simpa using (mem_filter.mp hx).2⟩
  · exact Subtype.val_injective.injOn

def StateEdge (A B : Q → Q) (x y : Q) : Prop := A x = y ∨ B x = y

omit [Fintype Q] [DecidableEq Q] in
theorem walk_rotation (A B : Q → Q) (x : Q) (n : ℕ) :
    ReflTransGen (StateEdge A B) x (A^[n] x) := by
  induction n with
  | zero => exact .refl
  | succ n ih => rw [iterate_succ_apply']; exact ih.tail (Or.inl rfl)

theorem project_rotate {A : Q → Q} (hA : Injective A) (x : Q) :
    project A (A x) = project A x := by
  apply Subtype.ext
  change orbitSet A (A x) = orbitSet A x
  apply orbitSet_of_mem
  apply mem_image.mpr
  refine ⟨1 % minimalPeriod A x, mem_range.mpr (Nat.mod_lt _ <|
    minimalPeriod_pos_of_mem_periodicPts (hA.mem_periodicPts x)), ?_⟩
  rw [iterate_mod_minimalPeriod_eq]; rfl

theorem project_walk {A B : Q → Q} (hA : Injective A) {x y : Q}
    (h : ReflTransGen (StateEdge A B) x y) :
    ReflTransGen (Edges (project A) B) (project A x) (project A y) := by
  induction h with
  | refl => exact .refl
  | @tail s t _ hst ih =>
    rcases hst with rfl | rfl
    · rwa [project_rotate hA]
    · exact ih.tail ⟨s, rfl, rfl⟩

theorem lift_walk {A B : Q → Q} (hA : Injective A) {x y : Q}
    (h : ReflTransGen (Edges (project A) B) (project A x) (project A y)) :
    ReflTransGen (StateEdge A B) x y := by
  generalize hs : project A x = s at h
  induction h using ReflTransGen.head_induction_on generalizing x with
  | refl =>
    obtain ⟨n, _, hn, _⟩ := rotate_in_orbit hA _ le_rfl x y hs
    exact hn ▸ walk_rotation A B x n
  | @head s t hst _ ih =>
    obtain ⟨z, hz, hB⟩ := hst
    obtain ⟨n, _, hn, _⟩ := rotate_in_orbit hA _ le_rfl x z (hs.trans hz.symm)
    have hxz : ReflTransGen (StateEdge A B) x z := hn ▸ walk_rotation A B x n
    exact (hxz.tail (Or.inr rfl)).trans (ih hB)

/-- A concrete state lying in a terminal orbit component is in a sink SCC
of the original two-letter automaton. -/
theorem terminal_of_project {A B : Q → Q} (hA : Injective A) {x : Q}
    (ht : Terminal (Edges (project A) B) (project A x)) : Terminal (StateEdge A B) x := by
  intro y h
  exact lift_walk hA (ht _ (project_walk hA h))

end Orbits

/-- One successful window per state yields a single shared sequence of
windows across every initial scenario, with logarithmic scenario cost. -/
theorem common_windows {X U I : Type*} [Fintype U] [Nonempty U] [Fintype I] [Nonempty I]
    (step : X → U → X) (good : X → Prop) (closed : ∀ x, good x → ∀ u, good (step x u))
    (hit : ∀ x, ∃ u, good (step x u)) (start : I → X) :
    ∃ w : List U, w.length = ⌈2 * Real.log (2 * (Fintype.card I : ℝ)) / (Fintype.card U : ℝ)⁻¹⌉₊ + 1 ∧
      ∀ i, good (w.foldl step (start i)) := by
  classical
  let score := fun x => if good x then (1 : ℝ) else 0
  have hc : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have hp : 0 < (Fintype.card U : ℝ) := by linarith
  apply SWPDrift.common_word_log_length step good score _ (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ hc) _ closed _ start
  · intro x
    simp only [score]; split <;> norm_num
  · intro x hx
    obtain ⟨u, hu⟩ := hit x
    have hl := Finset.single_le_sum (s := (univ : Finset U))
      (f := fun a => score (step x a)) (fun a _ => by dsimp [score]; split <;> norm_num) (mem_univ u)
    simpa [score, hx, hu, hp.ne'] using hl

/-! Encoding sparse paths as a small, uniformly sampled family. -/

def chunk (a : ℕ × ℕ) : List ℕ :=
  if a.2 = 0 then [] else a.1 :: List.replicate (a.2 - 1) 0

theorem pack (k : ℕ) (w : List ℕ) (ha : ∀ a ∈ w, a ≤ k) :
    ∃ b : ℕ, ∃ cs : List (ℕ × ℕ),
      w = List.replicate b 0 ++ cs.flatMap chunk ∧ b ≤ w.length ∧
      cs.length = (w.filter (fun a => decide (0 < a))).length ∧
      ∀ c ∈ cs, c.1 ≤ k ∧ c.2 ≤ w.length := by
  induction w with
  | nil => exact ⟨0, [], rfl, by simp, rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨b, cs, hrep, hb, hcs, hc⟩ := ih (fun z hz => ha z (by simp [hz]))
    by_cases h : a = 0
    · subst a
      refine ⟨b+1, cs, ?_, by simpa using hb, by simpa using hcs, ?_⟩
      · simp only [List.replicate_succ, List.cons_append, ← hrep]
      · intro c hm; exact ⟨(hc c hm).1, (hc c hm).2.trans (by simp)⟩
    · refine ⟨0, (a,b+1)::cs, ?_, by simp, ?_, ?_⟩
      · simp [chunk, ← hrep]
      · simp [Nat.pos_of_ne_zero h, hcs]
      · intro c hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨ha _ (by simp), by simpa using hb⟩
        · exact ⟨(hc c hm).1, (hc c hm).2.trans (by simp)⟩

abbrev Cap (k : ℕ) := Fin (k+1)
abbrev Window (k h : ℕ) := Cap k × (Fin h → Cap k × Cap k)

def decodeSlots {k h : ℕ} (slots : Fin h → Cap k × Cap k) : List ℕ :=
  (List.ofFn slots).flatMap (fun c => chunk (c.1.val, c.2.val))

theorem fill_slots (k h : ℕ) (cs : List (ℕ × ℕ)) (hl : cs.length ≤ h)
    (hc : ∀ c ∈ cs, c.1 ≤ k ∧ c.2 ≤ k) :
    ∃ slots : Fin h → Cap k × Cap k, decodeSlots slots = cs.flatMap chunk := by
  induction h generalizing cs with
  | zero =>
    have hnil : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs; exact ⟨Fin.elim0, by simp [decodeSlots]⟩
  | succ h ih =>
    cases cs with
    | nil =>
      obtain ⟨rest, hrest⟩ := ih [] (by simp) (by simp)
      refine ⟨Fin.cons (0,0) rest, ?_⟩
      simpa [decodeSlots, List.ofFn_succ, chunk] using hrest
    | cons c cs =>
      have hsmall := hc c (by simp)
      obtain ⟨rest, hrest⟩ := ih cs (by simpa using hl) (fun z hz => hc z (by simp [hz]))
      let v : Cap k × Cap k := (⟨c.1, by omega⟩, ⟨c.2, by omega⟩)
      refine ⟨Fin.cons v rest, ?_⟩
      simpa [decodeSlots, List.ofFn_succ, v, hrest] using congrArg (chunk c ++ ·) hrest

def decode {k h} (u : Window k h) : List ℕ :=
  List.replicate u.1.val 0 ++ decodeSlots u.2

theorem encode_sparse {k h : ℕ} (w : List ℕ) (hl : w.length ≤ k)
    (ha : ∀ a ∈ w, a ≤ k) (hs : (w.filter (fun a => decide (0 < a))).length ≤ h) :
    ∃ u : Window k h, decode u = w := by
  obtain ⟨b, cs, hrep, hb, hcs, hc⟩ := pack k w ha
  obtain ⟨slots, hslots⟩ := fill_slots k h cs (hcs ▸ hs)
    (fun c hm => ⟨(hc c hm).1, (hc _ hm).2.trans hl⟩)
  exact ⟨(⟨b, by omega⟩, slots), by simpa only [decode, hslots] using hrep.symm⟩

theorem window_card (k h : ℕ) :
    Fintype.card (Window k h) = (k+1) * ((k+1)*(k+1))^h := by
  simp [Window, Cap, Fintype.card_prod]

def step {Q : Type*} (A B : Q → Q) (x : Q) (b : Bool) := if b then B x else A x
def letters (a : ℕ) := List.replicate a false ++ [true]
def binary (w : List ℕ) := w.flatMap letters

theorem read_zeroes {Q : Type*} (A B : Q → Q) (n : ℕ) (x : Q) :
    (List.replicate n false).foldl (step A B) x = A^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, step, ih, iterate_succ_apply]

theorem read_binary {Q : Type*} (A B : Q → Q) (w : List ℕ) (x : Q) :
    (binary w).foldl (step A B) x = w.foldl (move A B) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change ((letters a) ++ binary w).foldl (step A B) x = _
    rw [List.foldl_append, ih]
    simp [letters, List.foldl_append, read_zeroes, step, move]

theorem flatMap_length_le {α β : Type*} (w : List α) (f : α → List β) (b : ℕ)
    (h : ∀ a ∈ w, (f a).length ≤ b) : (w.flatMap f).length ≤ w.length * b := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem chunk_data {k : ℕ} (p : Cap k × Cap k) :
    (chunk (p.1.val, p.2.val)).length ≤ k ∧ ∀ a ∈ chunk (p.1.val, p.2.val), a ≤ k := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  by_cases h : p.2.val = 0
  · simp [chunk,h]
  · simp only [chunk, h, if_false, List.length_cons, List.length_replicate,
      List.mem_cons]
    constructor
    · omega
    · intro a ha
      rcases ha with rfl | hm
      · omega
      · have := (List.eq_of_mem_replicate hm); omega

theorem window_length {k h : ℕ} (u : Window k h) :
    (binary (decode u)).length ≤ ((h+1)*k)*(k+1) := by
  have hc := flatMap_length_le (List.ofFn u.2) (fun c => chunk (c.1.val, c.2.val)) k
    (fun c _ => (chunk_data c).1)
  have hfirst := u.1.isLt
  have hlen : (decode u).length ≤ (h+1)*k := by
    simp only [decode, decodeSlots, List.length_append, List.length_replicate, Nat.succ_mul]
    simp only [List.length_ofFn] at hc
    omega
  apply (flatMap_length_le (decode u) letters (k+1) ?_).trans (Nat.mul_le_mul_right _ hlen)
  intro a ha
  suffices a ≤ k by simpa [letters] using this
  rcases List.mem_append.mp ha with hrep | hslots
  · have := List.eq_of_mem_replicate hrep; omega
  · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hslots
    exact (chunk_data c).2 _ hc

theorem read_reachable {Q : Type*} (A B : Q → Q) (w : List Bool) (x : Q) :
    ReflTransGen (StateEdge A B) x (w.foldl (step A B) x) := by
  induction w generalizing x with
  | nil => exact .refl
  | cons b w ih =>
    apply ReflTransGen.head (b := step A B x b) _ (ih _)
    cases b <;> simp [step, StateEdge]

abbrev Scenario (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Fin k) × Fin k

def windowStep {k h : ℕ} (e : ℕ) (s : Scenario k) (u : Window k h) : Scenario k :=
  (s.1, s.2.1, (binary (decode u)).foldl (step ((⇑s.1)^[e]) s.2.1) s.2.2)

def scenarioGood {k : ℕ} (e : ℕ) (s : Scenario k) : Prop :=
  Terminal (StateEdge ((⇑s.1)^[e]) s.2.1) s.2.2

theorem combine_windows {k h : ℕ} (e : ℕ) (f : Equiv.Perm (Fin k)) (B : Fin k → Fin k)
    (ws : List (Window k h)) (q : Fin k) :
    ws.foldl (windowStep e) (f,B,q) =
      (f,B,(ws.flatMap (fun u => binary (decode u))).foldl (step ((⇑f)^[e]) B) q) := by
  induction ws generalizing q with
  | nil => rfl
  | cons u ws ih => simp [windowStep, ih, List.foldl_append]

/-- One explicit length bound, valid simultaneously for all permutation
first letters, arbitrary second letters, and all starting states. Only the
first letter is powered in this statement. -/
theorem common_sink_word_bound (k e h : ℕ) (hk : 0 < k)
    (hcy : ∀ f : Equiv.Perm (Fin k), (longCycles ((⇑f)^[e])).card ≤ h) :
    ∃ R : List Bool,
      R.length ≤ (⌈2 * Real.log (2 * (Fintype.card (Scenario k) : ℝ)) /
        (((k+1) * ((k+1)*(k+1))^h : ℕ) : ℝ)⁻¹⌉₊ + 1) * (((h+1)*k)*(k+1)) ∧
      ∀ (f : Equiv.Perm (Fin k)) (B : Fin k → Fin k) (q : Fin k),
        Terminal (StateEdge ((⇑f)^[e]) B) (R.foldl (step ((⇑f)^[e]) B) q) := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  have hclosed (s : Scenario k) (hs : scenarioGood e s) (u : Window k h) :
      scenarioGood e (windowStep e s u) :=
    terminal_closed hs (read_reachable _ _ _ _)
  have hhit (s : Scenario k) : ∃ u : Window k h, scenarioGood e (windowStep e s u) := by
    let A := (⇑s.1)^[e]
    have hA : Injective A := s.1.injective.iterate e
    have hc : Fintype.card (Fin k) ≤ k := le_of_eq (Fintype.card_fin k)
    obtain ⟨w, ht, hl, ha, hn⟩ := sparse_route A s.2.1 (project A)
      (fun v => decide (1 < v.val.card)) k (rotate_in_orbit hA k hc) s.2.2
    obtain ⟨u, hu'⟩ := encode_sparse w (hl.trans ((orbit_card _).trans hc)) ha
      (hn.trans ((long_orbit_card _).trans (hcy s.1)))
    have hu := terminal_of_project hA ht
    rw [← hu'] at hu
    refine ⟨u, ?_⟩
    simpa only [scenarioGood, windowStep, read_binary] using hu
  obtain ⟨ws, hlen, hg⟩ := common_windows (windowStep e) (scenarioGood e) hclosed hhit
    (id : Scenario k → Scenario k)
  refine ⟨ws.flatMap (fun u => binary (decode u)), ?_, ?_⟩
  · have hbound := flatMap_length_le ws (fun u => binary (decode u)) _ (fun u _ => window_length u)
    simpa only [hlen, window_card] using hbound
  · intro f B q
    have h := hg (f,B,q)
    change scenarioGood e (ws.foldl (windowStep e) (f,B,q)) at h
    rw [combine_windows] at h
    exact h

theorem scenario_card (k : ℕ) : Fintype.card (Scenario k) ≤ k^(2*k+1) := by
  have hp : Fintype.card (Equiv.Perm (Fin k)) ≤ k^k := by
    have h := Fintype.card_le_of_injective
      (fun f : Equiv.Perm (Fin k) => (⇑f : Fin k → Fin k))
      (fun _ _ h => Equiv.ext (congrFun h))
    simpa using h
  calc
    Fintype.card (Scenario k) ≤ (k^k) * (k^k * k) := by
      simp only [Scenario, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hp
    _ = k^(2*k+1) := by rw [pow_succ, two_mul, pow_add]; ring

/-- The common binary routing word has length (k+1) to the power
2 floor(sqrt k) + 9. This also applies when the second map is powered. -/
theorem short_sink_word_bound (k e h : ℕ) (hk : 0 < k) (hhk : h ≤ k)
    (hcy : ∀ f : Equiv.Perm (Fin k), (longCycles ((⇑f)^[e])).card ≤ h) :
    ∃ R : List Bool, R.length ≤ (k+1)^(2*h+9) ∧
      ∀ (f : Equiv.Perm (Fin k)) (B : Fin k → Fin k) (q : Fin k),
        Terminal (StateEdge ((⇑f)^[e]) B) (R.foldl (step ((⇑f)^[e]) B) q) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let t := k+1
  let m := t * (t*t)^h
  have ht : 2 ≤ t := by dsimp [t]; omega
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hm : 0 < m := by dsimp [m]; positivity
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcount : 2 * Fintype.card (Scenario k) ≤ t^(2*k+2) := by
    calc
      _ ≤ t * t^(2*k+1) :=
        Nat.mul_le_mul ht ((scenario_card k).trans (Nat.pow_le_pow_left (by dsimp [t]; omega) _))
      _ = t^(2*k+2) := (pow_succ' t (2*k+1)).symm
  have hspos : 0 < (Fintype.card (Scenario k) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hln : Real.log (2 * (Fintype.card (Scenario k) : ℝ)) ≤ 2 * (t : ℝ)^2 := by
    calc
      _ ≤ Real.log ((t : ℝ)^(2*k+2)) := Real.log_le_log (by positivity) (by exact_mod_cast hcount)
      _ = (2*t : ℝ)*Real.log t := by rw [Real.log_pow]; congr 1; dsimp [t]; push_cast; ring
      _ ≤ 2 * (t : ℝ)^2 := by
        have h := Real.log_le_self (by positivity : 0 ≤ (t : ℝ))
        nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ))]
  have hn : ⌈2 * Real.log (2 * (Fintype.card (Scenario k) : ℝ)) / (m : ℝ)⁻¹⌉₊ ≤
      4 * t^2 * m := by
    apply Nat.ceil_le.mpr
    push_cast; rw [div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hln hmr.le]
  obtain ⟨R, hR, hgood⟩ := common_sink_word_bound k e h hk hcy
  refine ⟨R, hR.trans ?_, hgood⟩
  have hs : h+1 ≤ t := Nat.succ_le_succ hhk
  have ht3 : ((h+1)*k)*(k+1) ≤ t^3 := by
    calc
      _ ≤ (t*t)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (by dsimp [t]; omega))
      _ = t^3 := by ring
  have hceil : ⌈2 * Real.log (2 * (Fintype.card (Scenario k) : ℝ)) / (m : ℝ)⁻¹⌉₊ + 1 ≤
      5*t^2*m := by
    have htm : 0 < t^2*m := by positivity
    nlinarith
  have hfive : 5 ≤ t^3 := by nlinarith [Nat.pow_le_pow_left ht 3]
  calc
    _ ≤ (5*t^2*m)*t^3 := Nat.mul_le_mul hceil ht3
    _ ≤ (t^3*t^2*m)*t^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfive))
    _ = t^(2*h+9) := by
      simp only [m, mul_pow, pow_add, pow_mul, pow_two]
      ring

theorem cutoff_sink_word (k s : ℕ) (hk : 0 < k) (hs : k ≤ (s+1)^2) :
    ∃ R : List Bool, R.length ≤ (k+1)^(2*(k/(s+2))+9) ∧
      ∀ (f : Equiv.Perm (Fin k)) (B : Fin k → Fin k) (q : Fin k),
        Terminal (StateEdge ((⇑f)^[cutoffExponent s]) B)
          (R.foldl (step ((⇑f)^[cutoffExponent s]) B) q) :=
  short_sink_word_bound k (cutoffExponent s) (k/(s+2)) hk (Nat.div_le_self _ _)
    (fun f => cutoff_longCycles_card (le_of_eq (Fintype.card_fin k)) hs (⇑f))

section SinkSets
variable {Q : Type*} [Fintype Q]

noncomputable def component (A B : Q → Q) (q : Q) : Finset Q := by
  classical
  exact univ.filter fun z => ReflTransGen (StateEdge A B) q z

theorem mem_component (A B : Q → Q) (q z : Q) :
    z ∈ component A B q ↔ ReflTransGen (StateEdge A B) q z := by
  classical
  simp [component]

def Sink (A B : Q → Q) (K : Finset Q) : Prop :=
  ∃ q, Terminal (StateEdge A B) q ∧ K = component A B q

theorem sink_closed {A B : Q → Q} {K : Finset Q} (hs : Sink A B K) :
    ∀ x ∈ K, ∀ a, step A B x a ∈ K := by
  obtain ⟨q, _, rfl⟩ := hs
  intro x hx a
  apply (mem_component _ _ _ _).mpr
  apply ((mem_component _ _ _ _).mp hx).tail
  cases a <;> simp [step, StateEdge]

theorem exists_sink_containing {A B : Q → Q} {x : Q} (h : Terminal (StateEdge A B) x) :
    ∃ K, Sink A B K ∧ x ∈ K :=
  ⟨component A B x, ⟨x,h,rfl⟩, (mem_component _ _ _ _).mpr .refl⟩

omit [Fintype Q] in
theorem word_of_walk {A B : Q → Q} {x y : Q} (hw : ReflTransGen (StateEdge A B) x y) :
    ∃ w : List Bool, w.foldl (step A B) x = y := by
  induction hw with
  | refl => exact ⟨[], rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨w, hw⟩ := ih
    rcases huv with h | h
    · exact ⟨w ++ [false], by simp [List.foldl_append, hw, step, h]⟩
    · exact ⟨w ++ [true], by simp [List.foldl_append, hw, step, h]⟩

theorem sink_strongly_connected {A B : Q → Q} {K : Finset Q} (h : Sink A B K)
    {x y : Q} (hx : x ∈ K) (hy : y ∈ K) : ∃ w : List Bool, w.foldl (step A B) x = y := by
  obtain ⟨q, ht, rfl⟩ := h
  exact word_of_walk ((ht _ ((mem_component _ _ _ _).mp hx)).trans ((mem_component _ _ _ _).mp hy))

end SinkSets

end SWPSinks

end

-- SWPRank
section

/-! The finite-image step of Proposition 4.5 of Howe, Huffman, Kohlmeyer and
Kruer. A word routing every state into a closed set, followed by a word of
minimum rank on each such set, gives a common domain for permutation macros. -/

namespace SWPRank

variable {Q α : Type*}

def run (step : Q → α → Q) (w : List α) (q : Q) : Q :=
  w.foldl step q

theorem run_append (step : Q → α → Q) (u v : List α) (q : Q) :
    run step (u ++ v) q = run step v (run step u q) :=
  List.foldl_append

def Closed (step : Q → α → Q) (K : Finset Q) : Prop :=
  ∀ q ∈ K, ∀ a, step q a ∈ K

theorem run_mem {step : Q → α → Q} {K : Finset Q} (hK : Closed step K)
    (w : List α) {q : Q} (hq : q ∈ K) : run step w q ∈ K := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (hK q hq a)

/-- Concatenating other type-specific words preserves routing into closed sets. -/
theorem route_of_factor (step : Q → α → Q) (sink : Finset Q → Prop)
    (hclosed : ∀ K, sink K → Closed step K) {r : List α}
    (hroute : ∀ q, ∃ K, sink K ∧ run step r q ∈ K) (p s : List α) (q : Q) :
    ∃ K, sink K ∧ run step (p ++ r ++ s) q ∈ K := by
  obtain ⟨K, hK, hq⟩ := hroute (run step p q)
  refine ⟨K, hK, ?_⟩
  simpa only [run_append] using run_mem (hclosed K hK) s hq

variable [DecidableEq Q]

def MinRankOn (step : Q → α → Q) (v : List α) (K : Finset Q) : Prop :=
  ∀ w, (K.image (run step v)).card ≤ (K.image (run step w)).card

theorem image_prepend_min {step : Q → α → Q} {K : Finset Q} {v : List α}
    (hK : Closed step K) (hv : MinRankOn step v K) (r : List α) :
    K.image (run step (r ++ v)) = K.image (run step v) := by
  apply Finset.eq_of_subset_of_card_le _ (hv (r ++ v))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨run step r x, run_mem hK r hx, (run_append step r v x).symm⟩

/-- A type-specific minimum-rank factor still has minimum rank after words
for any other types are concatenated on either side. -/
theorem minRankOn_of_factor {step : Q → α → Q} {K : Finset Q} {v : List α}
    (hK : Closed step K) (hv : MinRankOn step v K) (p s : List α) :
    MinRankOn step (p ++ v ++ s) K := by
  intro w
  have hf : run step ((p ++ v) ++ s) = run step s ∘ run step (p ++ v) :=
    funext (run_append step (p ++ v) s)
  rw [hf, ← Finset.image_image, image_prepend_min hK hv p]
  exact Finset.card_image_le.trans (hv w)

/-- The forward map associated with one letter followed by the common word
preserves the entire minimum-rank image of each sink. -/
theorem image_macro_on_sink {step : Q → α → Q} {K : Finset Q} {v : List α}
    (hK : Closed step K) (hv : MinRankOn step v K) (r : List α) (a : α) :
    (K.image (run step v)).image (fun x => run step (r ++ v) (step x a)) =
      K.image (run step v) := by
  let p := v ++ [a] ++ r
  have heq : (K.image (run step v)).image (fun x => run step (r ++ v) (step x a)) =
      K.image (run step (p ++ v)) := by
    rw [Finset.image_image]
    congr 1
    funext x
    simp [p, run, List.foldl_append]
  rw [heq, image_prepend_min hK hv p]

/-- If a word sends every point into one of the chosen closed sets, following
it by a common minimum-rank word produces a set on which every letter followed
by the same two words acts bijectively. -/
theorem exists_macro_permutation [Fintype Q] (step : Q → α → Q) (sink : Finset Q → Prop)
    (r v : List α) (hclosed : ∀ K, sink K → Closed step K)
    (hroute : ∀ q, ∃ K, sink K ∧ run step r q ∈ K)
    (hmin : ∀ K, sink K → MinRankOn step v K) (a : α) :
    ∃ e : Equiv.Perm ↥(Finset.univ.image (run step (r ++ v))),
      ∀ x, (e x : Q) = run step (r ++ v) (step x a) := by
  let S := Finset.univ.image (run step (r ++ v))
  let f : S → S := fun x =>
    ⟨run step (r ++ v) (step x a), Finset.mem_image.mpr ⟨step x a, Finset.mem_univ _, rfl⟩⟩
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp y.property
    obtain ⟨K, hK, hrq⟩ := hroute q
    have hy : (y : Q) ∈ K.image (run step v) :=
      Finset.mem_image.mpr ⟨run step r q, hrq, (run_append step r v q).symm.trans hq⟩
    rw [← image_macro_on_sink (hclosed K hK) (hmin K hK) r a] at hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← image_prepend_min (hclosed K hK) (hmin K hK) r] at hx
    have hxS : x ∈ S := (Finset.image_mono (run step (r ++ v)) (Finset.subset_univ K)) hx
    exact ⟨⟨x, hxS⟩, Subtype.ext hxy⟩
  exact ⟨Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hsur, hsur⟩, fun _ => rfl⟩

end SWPRank

end

-- SWPMacroAssembly
section

/-! Joining words across sizes and pairs of permutation-period codes. -/
namespace SWPMacroAssembly

open Function SWPPowering SWPSinks

noncomputable def periodCode {Q : Type*} [Fintype Q] [DecidableEq Q] (s : ℕ) (f : Q → Q) : ℕ :=
  ∏ p ∈ cycleLengths (f^[cutoffExponent s]), p

/-- A single word for every matching pair of generators and every sink at
the given size and pair of exact period products. -/
def PerType (_k s j c d M : ℕ) : Prop :=
  ∃ v : List Bool, v.length ≤ M ∧ ∀ (f : Equiv.Perm (Fin j)) (g : Fin j → Fin j),
    c = periodCode s (⇑f) → d = periodCode s g →
    ∀ K, Sink ((⇑f)^[cutoffExponent s]) (g^[cutoffExponent s]) K →
      SWPRank.MinRankOn (step ((⇑f)^[cutoffExponent s]) (g^[cutoffExponent s])) v K

theorem concatenate {I : Type*} [Fintype I] (words : I → List Bool)
    (m : ℕ) (hm : ∀ i, (words i).length ≤ m) :
    ∃ w, w.length ≤ Fintype.card I * m ∧ ∀ i, ∃ p s, w = p ++ words i ++ s := by
  classical
  let is : List I := Finset.univ.toList
  refine ⟨is.flatMap words, ?_, ?_⟩
  · simpa [is] using flatMap_length_le is words m (fun i _ => hm i)
  · intro i
    have hi : i ∈ is := by simp [is]
    obtain ⟨p,s,hps⟩ := List.mem_iff_append.mp hi
    refine ⟨p.flatMap words,s.flatMap words,?_⟩
    simp [hps, List.flatMap_append, List.append_assoc]

theorem common_route (k s : ℕ) (hs : k ≤ (s+1)^2) :
    ∃ r : List Bool, r.length ≤ (k+1)*(k+1)^(2*(k/(s+2))+9) ∧
      ∀ j ≤ k, ∀ (f : Equiv.Perm (Fin j)) (B : Fin j → Fin j) (q : Fin j),
        ∃ K, Sink ((⇑f)^[cutoffExponent s]) B K ∧
          SWPRank.run (step ((⇑f)^[cutoffExponent s]) B) r q ∈ K := by
  classical
  have hpart (i : Fin (k+1)) :
      ∃ r : List Bool, r.length ≤ (k+1)^(2*(k/(s+2))+9) ∧
        ∀ (f : Equiv.Perm (Fin i.val)) (B : Fin i.val → Fin i.val) (q : Fin i.val),
          ∃ K, Sink ((⇑f)^[cutoffExponent s]) B K ∧
            SWPRank.run (step ((⇑f)^[cutoffExponent s]) B) r q ∈ K := by
    have hik : i.val ≤ k := by omega
    by_cases h : 0 < i.val
    · obtain ⟨r, hr, ht⟩ := cutoff_sink_word i.val s h (hik.trans hs)
      refine ⟨r, hr.trans ?_, fun f B q => exists_sink_containing (ht f B q)⟩
      apply (Nat.pow_le_pow_left (Nat.succ_le_succ hik) _).trans
      apply Nat.pow_le_pow_right (by omega)
      have : i.val/(s+2) ≤ k/(s+2) := Nat.div_le_div_right hik
      omega
    · exact ⟨[], by simp, fun _ _ q => False.elim (by have := q.isLt; omega)⟩
  choose words hlen hgood using hpart
  obtain ⟨r, hr, hfactor⟩ := concatenate words _ hlen
  refine ⟨r, by simpa using hr, ?_⟩
  intro j hj f B q
  let i : Fin (k+1) := ⟨j, by omega⟩
  obtain ⟨p,t,hw⟩ := hfactor i
  rw [hw]
  exact SWPRank.route_of_factor _ _ (fun _ h => sink_closed h) (hgood i f B) p t q

abbrev CodePair (m : ℕ) := Fin m × Fin m

theorem common_minRank (k s M : ℕ) (hk : 0 < k) (hs : k ≤ (s+1)^2)
    (hp : ∀ j ≤ k, ∀ c, 0 < c → c ≤ k^(k/(s+2)) →
      ∀ d, 0 < d → d ≤ k^(k/(s+2)) → PerType k s j c d M) :
    ∃ v : List Bool, v.length ≤ ((k+1)*(k^(k/(s+2))+1)^2)*M ∧
      ∀ j ≤ k, ∀ (f : Equiv.Perm (Fin j)) (g : Fin j → Fin j) K,
        Sink ((⇑f)^[cutoffExponent s]) (g^[cutoffExponent s]) K →
        SWPRank.MinRankOn (step ((⇑f)^[cutoffExponent s]) (g^[cutoffExponent s])) v K := by
  classical
  let m := k^(k/(s+2))
  let I := Fin (k+1) × CodePair m
  have hpart (i : I) := hp i.1.val (by have := i.1.isLt; omega) (i.2.1.val+1)
    (by omega) (by have := i.2.1.isLt; exact this) (i.2.2.val+1)
    (by omega) (by have := i.2.2.isLt; exact this)
  unfold PerType at hpart
  choose words hlen hgood using hpart
  obtain ⟨v, hv, hfactor⟩ := concatenate words M hlen
  refine ⟨v, hv.trans ?_, ?_⟩
  · have hc : Fintype.card I = (k+1)*(m*m) := by simp [I, CodePair]
    rw [hc]; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
    change m*m ≤ (m+1)^2
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro j hj f g K hK
    let c := periodCode s (⇑f)
    let d := periodCode s g
    have size : Fintype.card (Fin j) ≤ k := by simpa using hj
    have hbound (f' : Fin j → Fin j) : 0 < periodCode s f' ∧ periodCode s f' ≤ m := by
      constructor
      · exact Finset.prod_pos fun p hp => (cutoff_prime size hs f' hp).1.pos
      · exact cutoff_period_product_le hk size hs f'
    obtain ⟨hcl,hcu⟩ := hbound (⇑f)
    obtain ⟨hdl,hdu⟩ := hbound g
    let i : I := (⟨j, by omega⟩, ⟨c-1, by dsimp [c]; omega⟩, ⟨d-1, by dsimp [d]; omega⟩)
    have hh := hgood i f g (by dsimp [i,c]; omega) (by dsimp [i,d]; omega) K hK
    obtain ⟨p,t,ht⟩ := hfactor i
    rw [ht]
    exact SWPRank.minRankOn_of_factor (sink_closed hK) hh p t

def StableAt {Q : Type} (A B : Q → Q) (w : List Bool) : Prop :=
  ∃ (D : Set Q) (F G : Equiv.Perm D), (∀ q, SWPCyclic.run A B w q ∈ D) ∧
    (∀ q : D, (F q).val = SWPCyclic.run A B w (A q)) ∧
    (∀ q : D, (G q).val = SWPCyclic.run A B w (B q))

theorem run_eq_fold {Q : Type} (A B : Q → Q) (w : List Bool) (q : Q) :
    SWPCyclic.run A B w q = SWPRank.run (step A B) w q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

theorem stable_of_route_min {Q : Type} [Fintype Q] [DecidableEq Q] (A B : Q → Q)
    (r v : List Bool)
    (hr : ∀ q, ∃ K, Sink A B K ∧ SWPRank.run (step A B) r q ∈ K)
    (hv : ∀ K, Sink A B K → SWPRank.MinRankOn (step A B) v K) : StableAt A B (r++v) := by
  classical
  let st := step A B
  let S := Finset.univ.image (SWPRank.run st (r++v))
  obtain ⟨F,hF⟩ := SWPRank.exists_macro_permutation st (Sink A B) r v
    (fun _ h => sink_closed h) hr hv false
  obtain ⟨G,hG⟩ := SWPRank.exists_macro_permutation st (Sink A B) r v
    (fun _ h => sink_closed h) hr hv true
  refine ⟨(S : Set Q), F, G, ?_, ?_, ?_⟩
  · intro q; rw [run_eq_fold]; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · intro q; rw [run_eq_fold]; exact hF q
  · intro q; rw [run_eq_fold]; exact hG q

theorem run_conj {P Q : Type} (e : P ≃ Q) {A B : P → P} {A' B' : Q → Q}
    (hA : Semiconj e A A') (hB : Semiconj e B B') (w : List Bool) (q : P) :
    e (SWPCyclic.run A B w q) = SWPCyclic.run A' B' w (e q) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [SWPCyclic.run, ih, hA.eq, hB.eq]

theorem stable_conj {P Q : Type} (e : P ≃ Q) {A B : P → P} {A' B' : Q → Q}
    (hA : Semiconj e A A') (hB : Semiconj e B B') (w : List Bool)
    (h : StableAt A' B' w) : StableAt A B w := by
  obtain ⟨S,F,G,hR,hF,hG⟩ := h
  let T := e ⁻¹' S
  let d : T ≃ S :=
    { toFun := fun q => ⟨e q,q.property⟩
      invFun := fun q => ⟨e.symm q, by change e (e.symm q.val) ∈ S; simp⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply _) }
  refine ⟨T, d.trans (F.trans d.symm), d.trans (G.trans d.symm), ?_, ?_, ?_⟩
  · intro q; change e (SWPCyclic.run A B w q) ∈ S
    rw [run_conj e hA hB]; exact hR _
  · intro q; apply e.injective
    change e (e.symm (F (d q)).val) = _
    rw [e.apply_symm_apply, hF, run_conj e hA hB, hA q]
    rfl
  · intro q; apply e.injective
    change e (e.symm (G (d q)).val) = _
    rw [e.apply_symm_apply, hG, run_conj e hA hB, hB q]
    rfl

theorem assemble (k s M : ℕ) (hk : 0 < k) (hs : k ≤ (s+1)^2)
    (hp : ∀ j ≤ k, ∀ c, 0 < c → c ≤ k^(k/(s+2)) →
      ∀ d, 0 < d → d ≤ k^(k/(s+2)) → PerType k s j c d M) :
    ∃ W : List Bool, SWPGeneralTransfer.StableMacros k (cutoffExponent s - 1) W ∧
      W.length ≤ (k+1)*((k+1)^(2*(k/(s+2))+9)+(k^(k/(s+2))+1)^2*M) := by
  classical
  obtain ⟨r, hrlen, hr⟩ := common_route k s hs
  obtain ⟨v, hvlen, hv⟩ := common_minRank k s M hk hs hp
  refine ⟨r++v, ?_, ?_⟩
  · intro Q hQ hsize f g hf
    let j := Fintype.card Q
    let e : Q ≃ Fin j := Fintype.equivFin Q
    let f' : Equiv.Perm (Fin j) := e.symm.trans ((Equiv.ofBijective f hf).trans e)
    let g' : Fin j → Fin j := fun q => e (g (e.symm q))
    have hfc : Semiconj e f (⇑f') := fun q => by simp [f']
    have hgc : Semiconj e g g' := fun q => by simp [g']
    have hE0 := (cutoffExponent_bounds s).1
    have hpos : 0 < cutoffExponent s := lt_of_lt_of_le (by positivity) hE0
    change StableAt (f^[cutoffExponent s-1+1]) (g^[cutoffExponent s-1+1]) (r++v)
    rw [Nat.sub_add_cancel hpos]
    apply stable_conj e (hfc.iterate_right _) (hgc.iterate_right _)
    exact stable_of_route_min _ _ _ _ (hr j hsize f' (g'^[cutoffExponent s])) (hv j hsize f' g')
  · rw [List.length_append, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add hrlen hvlen

end SWPMacroAssembly

end

-- SWPScenarios
section

/-! A common finite index space for the simultaneous automaton experiments.
The two subsets can encode a designated sink and an initial indicator. -/

namespace SWPScenarios

open scoped BigOperators

abbrev CasesAt (j : ℕ) :=
  (Fin j → Bool → Fin j) × Finset (Fin j) × Finset (Fin j) × Fin j

abbrev Cases (k : ℕ) := Σ j : Fin (k+1), CasesAt j.val

theorem card_casesAt (j : ℕ) :
    Fintype.card (CasesAt j) = (j ^ (2*j)) * (2 ^ j) * (2 ^ j) * j := by
  simp [CasesAt, pow_mul, mul_assoc]

theorem card_casesAt_le {k j : ℕ} (hj : j ≤ k) :
    Fintype.card (CasesAt j) ≤ (k+2) ^ (4*k+1) := by
  have hb : 0 < k+2 := by omega
  have hpow : j^(2*j) ≤ (k+2)^(2*k) :=
    (Nat.pow_le_pow_left (show j ≤ k+2 by omega) (2*j)).trans
      (Nat.pow_le_pow_right hb (by omega))
  have hpow' : 2^j ≤ (k+2)^k := (Nat.pow_le_pow_left (show 2 ≤ k+2 by omega) j).trans
    (Nat.pow_le_pow_right hb hj)
  rw [card_casesAt, show 4*k+1 = ((2*k+k)+k)+1 by omega, pow_succ, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpow hpow') hpow') (by omega)

theorem card_cases_le (k : ℕ) :
    Fintype.card (Cases k) ≤ (k+2) ^ (4*k+2) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : Fin (k+1), (k+2)^(4*k+1) := Finset.sum_le_sum fun j _ =>
      card_casesAt_le (Nat.le_of_lt_succ j.isLt)
    _ = (k+1) * (k+2)^(4*k+1) := by simp
    _ ≤ (k+2)^(4*k+1) * (k+2) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

/-- Any finite subfamily, including a type-specific collection of labelled
pairs and sink experiments, has a quadratic bound on its logarithmic size. -/
theorem log_card_le {I : Type*} [Fintype I] (k : ℕ)
    (h : Fintype.card I ≤ Fintype.card (Cases k)) :
    Real.log (2 * (Fintype.card I : ℝ)) ≤ 4 * ((k : ℝ)+2)^2 := by
  by_cases hz : Fintype.card I = 0
  · simp [hz, sq_nonneg]
  have hpos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hbase : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hbound : 2 * Fintype.card I ≤ (k+2)^(4*k+3) := by
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul (h.trans (card_cases_le k)) (by omega)
  have hre : (2 : ℝ) * Fintype.card I ≤ ((k : ℝ)+2)^(4*k+3) := by exact_mod_cast hbound
  calc
    _ ≤ Real.log (((k : ℝ)+2)^(4*k+3)) := Real.log_le_log (by positivity) hre
    _ = ((4*k+3 : ℕ) : ℝ) * Real.log ((k : ℝ)+2) := Real.log_pow _ _
    _ ≤ ((4*k+3 : ℕ) : ℝ) * ((k : ℝ)+2) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hbase).trans (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]

end SWPScenarios

end

-- SWPStationary
section

namespace SWPStationary

open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Positive edges give a directed path between every two states. -/
def Irreducible (P : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < P a b) i j

omit [DecidableEq ι] [Nonempty ι] in
private theorem sum_step (P : Matrix ι ι ℝ) (hP : ∀ i, ∑ j, P i j = 1) (x : ι → ℝ) :
    ∑ j, (x ᵥ* P) j = ∑ j, x j := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp [← mul_sum, hP]

omit [DecidableEq ι] [Nonempty ι] in
private theorem positive_reachable (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hirr : Irreducible P) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hfix : v ᵥ* P = v)
    {i : ι} (hi : 0 < v i) : ∀ j, 0 < v j := by
  intro j
  induction hirr i j with
  | refl => exact hi
  | @tail k j _ hkj ih =>
    have h := single_le_sum (s := (univ : Finset ι)) (f := fun a => v a * P a j)
        (fun a _ => mul_nonneg (hv a) (hP a j)) (mem_univ k)
    change v k * P k j ≤ (v ᵥ* P) j at h
    rw [hfix] at h
    exact (mul_pos ih hkj).trans_le h

omit [DecidableEq ι] [Nonempty ι] in
private theorem abs_fixed (P : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (x : ι → ℝ) (hx : x ᵥ* P = x) :
    (fun i => |x i|) ᵥ* P = fun i => |x i| := by
  let a := fun i => |x i|
  have hle (j : ι) : a j ≤ (a ᵥ* P) j := by
    have h := abs_sum_le_sum_abs (fun i => x i * P i j) (univ : Finset ι)
    have eqx : ∑ i, x i * P i j = x j := congrFun hx j
    rw [eqx] at h
    simpa [a, vecMul, dotProduct, abs_mul, abs_of_nonneg (hp _ _)] using h
  have hz : ∑ j, ((a ᵥ* P) j - a j) = 0 := by rw [sum_sub_distrib, sum_step P hr, sub_self]
  funext j
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hle i))).mp hz j (mem_univ j))

theorem exists_stationary (P : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hirr : Irreducible P) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧ v ᵥ* P = v := by
  have hone : P *ᵥ (1 : ι → ℝ) = 1 := by ext i; simpa [mulVec, dotProduct] using hr i
  have hz : (P - 1) *ᵥ (1 : ι → ℝ) = 0 := by rw [sub_mulVec, hone, one_mulVec, sub_self]
  have hd : (P - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨1,one_ne_zero,hz⟩
  obtain ⟨x, hx, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at h
  let a := fun i => |x i|
  have haf : a ᵥ* P = a := abs_fixed P hp hr x h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  have ha := positive_reachable P hp hirr a (fun _ => abs_nonneg _) haf (abs_pos.mpr hi)
  have hs : 0 < ∑ j, a j := sum_pos (fun j _ => ha j) univ_nonempty
  refine ⟨(∑ j, a j)⁻¹ • a, fun j => mul_pos (inv_pos.mpr hs) (ha j), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs.ne']
  · rw [smul_vecMul, haf]

theorem zero_of_sum_zero (P : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hirr : Irreducible P) (x : ι → ℝ)
    (hx : x ᵥ* P = x) (hs : ∑ i, x i = 0) : x = 0 := by
  obtain ⟨v,hv,hvsum,hvf⟩ := exists_stationary P hp hr hirr
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset ι) (fun j => x j / v j) univ_nonempty
  let c := x i / v i
  let y := x - c • v
  have hy (j : ι) : 0 ≤ y j := sub_nonneg.mpr ((le_div_iff₀ (hv j)).mp (hi j (mem_univ j)))
  have hyi : y i = 0 := by change x i - (x i / v i) * v i = 0; rw [div_mul_cancel₀ _ (hv i).ne', sub_self]
  have hyf : y ᵥ* P = y := by dsimp [y]; rw [sub_vecMul, smul_vecMul, hx, hvf]
  have hzero (j : ι) : y j = 0 := by
    by_contra h
    have hh := positive_reachable P hp hirr y hy hyf (lt_of_le_of_ne (hy j) (Ne.symm h)) i
    linarith
  have heq (j : ι) : x j = c * v j := sub_eq_zero.mp (hzero j)
  have hc : c = 0 := by simpa [heq, ← mul_sum, hvsum] using hs
  funext j
  simp [heq, hc]

end SWPStationary

end

-- SWPDenominator
section

/-! Common denominators for the stationary class masses in the powered
automaton. A crude Leibniz bound suffices when the quotient has few classes. -/

namespace SWPDenominator

open Matrix
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem natAbs_det_le (B : Matrix J J ℤ) (m : ℕ) (hm : ∀ i j, |B i j| ≤ (m : ℤ)) :
    B.det.natAbs ≤ (Fintype.card J).factorial * m ^ Fintype.card J := by
  have hb : |B.det| ≤ ((Fintype.card J).factorial : ℤ) * (m : ℤ) ^ Fintype.card J := by
    rw [Matrix.det_apply']
    calc
      _ ≤ ∑ σ : Equiv.Perm J, |(Equiv.Perm.sign σ : ℤ) * ∏ i, B (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm J, (m : ℤ) ^ Fintype.card J := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
        simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i => |B (σ i) i|)
          (g := fun _ => (m : ℤ)) (fun i _ => abs_nonneg _) (fun i _ => hm _ _)
      _ = _ := by simp [Fintype.card_perm]
  rw [Int.abs_eq_natAbs] at hb
  exact_mod_cast hb

/-- Nonsingular integer equations give a common denominator for every
coordinate of their real solution, controlled solely by the matrix. -/
theorem integer_system_denominator (B : Matrix J J ℤ) (b : J → ℤ)
    (x : J → ℝ) (m : ℕ) (hm : ∀ i j, |B i j| ≤ (m : ℤ))
    (hinj : Function.Injective (B.map (fun z => (z : ℝ))).mulVec)
    (hx : (B.map (fun z => (z : ℝ))) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card J).factorial * m ^ Fintype.card J ∧
      ∀ i, ∃ z : ℤ, (D : ℝ) * x i = z := by
  let C : Matrix J J ℝ := B.map (fun z => (z : ℝ))
  have hdet : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  have hcastdet : (B.det : ℝ) = C.det := Int.cast_det B
  have hB : B.det ≠ 0 := by intro h; apply hdet; rw [← hcastdet, h]; simp
  refine ⟨B.det.natAbs, Int.natAbs_pos.mpr hB, natAbs_det_le B m hm, ?_⟩
  let z : J → ℤ := B.adjugate *ᵥ b
  have hz (i : J) : (B.det : ℝ) * x i = (z i : ℝ) := by
    have h := congrArg (fun y => (C.adjugate *ᵥ y) i) hx
    change (C.adjugate *ᵥ (C *ᵥ x)) i = _ at h
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have hcastadj : (B.adjugate.map fun a => (a : ℝ)) = C.adjugate :=
      (Int.castRingHom ℝ).map_adjugate B
    rw [hcastdet]
    calc
      _ = (C.adjugate *ᵥ (fun j => (b j : ℝ))) i := h
      _ = _ := by simp [z, ← hcastadj, Matrix.mulVec, dotProduct]
  intro i
  refine ⟨B.det.sign * z i, ?_⟩
  have hsign : (B.det.sign : ℝ) * B.det = (B.det.natAbs : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun u : ℤ => (u : ℝ)) (Int.sign_mul_self_eq_natAbs B.det)
  rw [← hsign, mul_assoc, hz]
  simp

private def balanceMatrix (T : J → J → ℕ) (M : ℕ) : Matrix J J ℤ :=
  fun i j => (if i = j then (M : ℤ) else 0) - T j i + 1

private theorem balanceMatrix_action (T : J → J → ℕ) (M : ℕ) (y : J → ℝ) (i : J) :
    ((balanceMatrix T M).map (fun z => (z : ℝ)) *ᵥ y) i =
      (M : ℝ) * y i - ∑ j, (T j i : ℝ) * y j + ∑ j, y j := by
  have he (j : J) : ((balanceMatrix T M i j : ℤ) : ℝ) =
      (if i = j then (M : ℝ) else 0) - (T j i : ℝ) + 1 := by
    by_cases h : i = j <;> simp [balanceMatrix, h]
  simp [Matrix.mulVec, dotProduct, he, add_mul, sub_mul, ite_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The integer transition counts all have row sum M. Adding a row of ones
to every balance equation turns the stationary equations and normalization
into one nonsingular square integer system. -/
theorem stationary_denominator [Nonempty J] (T : J → J → ℕ) (M : ℕ)
    (hrows : ∀ i, ∑ j, T i j = M) (x : J → ℝ)
    (hstat : ∀ i, ∑ j, (T j i : ℝ) * x j = (M : ℝ) * x i)
    (hnorm : ∑ i, x i = 1)
    (hker : ∀ y : J → ℝ, (∑ i, y i = 0) →
      (∀ i, ∑ j, (T j i : ℝ) * y j = (M : ℝ) * y i) → y = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card J).factorial * (M + 1) ^ Fintype.card J ∧
      ∀ i, ∃ z : ℤ, (D : ℝ) * x i = z := by
  let B := balanceMatrix T M
  let C := B.map fun z => (z : ℝ)
  have hM : ∀ i j, T i j ≤ M := fun i j => by
    rw [← hrows i]
    exact Finset.single_le_sum (f := T i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hB : ∀ i j, |B i j| ≤ ((M + 1 : ℕ) : ℤ) := by
    intro i j
    rw [abs_le]
    by_cases hij : i = j
    · subst j
      have h := hM i i
      simp only [B, balanceMatrix, ↓reduceIte]
      omega
    · have h := hM j i
      simp only [B, balanceMatrix, hij, ↓reduceIte]
      omega
  have hsum (y : J → ℝ) :
      (∑ i, ∑ j, (T j i : ℝ) * y j) = (M : ℝ) * ∑ j, y j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hrows j
  have hzero (y : J → ℝ) (hy : C *ᵥ y = 0) : y = 0 := by
    have hrow (i : J) : (M : ℝ) * y i - ∑ j, (T j i : ℝ) * y j + ∑ j, y j = 0 := by
      rw [← balanceMatrix_action]
      exact congrFun hy i
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hrow i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_zero] at hs
    have hcard : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hz : ∑ j, y j = 0 := (mul_eq_zero.mp hs).resolve_left hcard
    apply hker y hz
    intro i
    linarith [hrow i]
  have hi : Function.Injective C.mulVec := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hzero
    rw [Matrix.mulVec_sub, huv, sub_self]
  apply integer_system_denominator B (fun _ => 1) x (M + 1) hB hi
  funext i
  change ((balanceMatrix T M).map (fun z => (z : ℝ)) *ᵥ x) i = (1 : ℤ)
  rw [balanceMatrix_action, hstat, hnorm]
  simp

noncomputable def transitionProb (T : J → J → ℕ) (M : ℕ) : Matrix J J ℝ :=
  fun i j => (T i j : ℝ) / M

/-- An irreducible finite chain given by equiprobable transition choices has
a positive normalized stationary law with a quantitative common denominator. -/
theorem irreducible_stationary_denominator [Nonempty J] (T : J → J → ℕ) (M : ℕ)
    (hM : 0 < M) (hrows : ∀ i, ∑ j, T i j = M)
    (hirr : SWPStationary.Irreducible (transitionProb T M)) :
    ∃ x : J → ℝ, (∀ i, 0 < x i) ∧ (∑ i, x i = 1) ∧
      x ᵥ* transitionProb T M = x ∧
      ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card J).factorial * (M + 1) ^ Fintype.card J ∧
        ∀ i, ∃ z : ℤ, (D : ℝ) * x i = z := by
  let P := transitionProb T M
  have hpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hp (i j : J) : 0 ≤ P i j := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hr (i : J) : ∑ j, P i j = 1 := by
    have h : ∑ j, (T i j : ℝ) = M := by exact_mod_cast hrows i
    simp only [P, transitionProb, ← Finset.sum_div, h, div_self hpos.ne']
  have hcoord (y : J → ℝ) (i : J) :
      (y ᵥ* P) i = (∑ j, (T j i : ℝ) * y j) / M := by
    simp only [Matrix.vecMul, dotProduct, P, transitionProb, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have heq (y : J → ℝ) : y ᵥ* P = y ↔ ∀ i, ∑ j, (T j i : ℝ) * y j = (M : ℝ) * y i := by
    constructor
    · intro h i
      have hh := congrFun h i
      rw [hcoord, div_eq_iff hpos.ne', mul_comm] at hh
      exact hh
    · intro h
      funext i
      rw [hcoord, h i, mul_comm, mul_div_cancel_right₀ _ hpos.ne']
  obtain ⟨x, hx, hnorm, hstat⟩ := SWPStationary.exists_stationary P hp hr hirr
  refine ⟨x, hx, hnorm, hstat, stationary_denominator T M hrows x ((heq x).mp hstat) hnorm ?_⟩
  intro y hy hsy
  exact SWPStationary.zero_of_sum_zero P hp hr hirr y ((heq y).mpr hsy) hy

/-- Rational version, in the integer-count form used to lift the stationary
mass from classes to individual states. -/
theorem rational_stationary_denominator [Nonempty J] (T : J → J → ℕ) (M : ℕ)
    (hM : 0 < M) (hrows : ∀ i, ∑ j, T i j = M)
    (hirr : SWPStationary.Irreducible (transitionProb T M)) :
    ∃ y : J → ℚ, (∀ i, 0 < y i) ∧ (∑ i, y i = 1) ∧
      (∀ i, ∑ j, y j * (T j i : ℚ) = (M : ℚ) * y i) ∧
      ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card J).factorial * (M + 1) ^ Fintype.card J ∧
        ∀ i, ∃ z : ℤ, (D : ℚ) * y i = z := by
  obtain ⟨x, hx, hnorm, hstat, D, hD, hb, hi⟩ := irreducible_stationary_denominator T M hM hrows hirr
  choose z hz using hi
  let y := fun i => (z i : ℚ) / D
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcast (i : J) : (y i : ℝ) = x i := by
    simp only [y, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    apply (div_eq_iff hd).mpr
    rw [← hz i, mul_comm]
  refine ⟨y, ?_, ?_, ?_, D, hD, hb, ?_⟩
  · intro i
    have h : (0 : ℝ) < (y i : ℝ) := by rw [hcast]; exact hx _
    exact_mod_cast h
  · have h : (∑ i, (y i : ℝ)) = 1 := by simpa only [hcast] using hnorm
    exact_mod_cast h
  · intro i
    have h := congrFun hstat i
    change (∑ j, x j * ((T j i : ℝ) / M)) = x i at h
    simp_rw [← mul_div_assoc] at h
    rw [← Finset.sum_div, div_eq_iff (Nat.cast_ne_zero.mpr hM.ne')] at h
    have he : ∑ j, (y j : ℝ) * (T j i : ℝ) = (M : ℝ) * (y i : ℝ) := by
      simpa only [hcast, mul_comm (M : ℝ)] using h
    exact_mod_cast he
  · intro i
    refine ⟨z i, ?_⟩
    have h : (D : ℝ) * (y i : ℝ) = z i := by rw [hcast, hz]
    exact_mod_cast h

end SWPDenominator

end

-- SWPQuotient
section

/-! Quotients of integer transition counts that are constant on rectangles of a partition.
Stationary probability is divided by each class size when it is lifted to individual states. -/

namespace SWPQuotient

open Finset

variable {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]

def classSize (π : K → J) (j : J) : ℕ := Fintype.card {x : K // π x = j}

omit [Fintype J] in
theorem classSize_pos (π : K → J) (s : J → K) (hs : Function.RightInverse s π) (j : J) :
    0 < classSize π j := by
  let _ : Nonempty {x : K // π x = j} := ⟨s j, hs j⟩
  exact Fintype.card_pos

omit [Fintype J] in
theorem classSize_le (π : K → J) (j : J) : classSize π j ≤ Fintype.card K :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem sum_over_classes [CommSemiring R] (π : K → J) (f : J → R) :
    ∑ x, f (π x) = ∑ j, (classSize π j : R) * f j := by
  rw [← Fintype.sum_fiberwise' π f]
  simp [classSize, nsmul_eq_mul]

def ConstantOnBlocks (π : K → J) (B : K → K → ℕ) : Prop :=
  ∀ x x' y y', π x = π x' → π y = π y' → B x y = B x' y'

def quotientCount (π : K → J) (s : J → K) (B : K → K → ℕ) (i j : J) : ℕ :=
  classSize π j * B (s i) (s j)

theorem quotient_row_sum (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (B : K → K → ℕ) (hB : ConstantOnBlocks π B) (M : ℕ)
    (hrow : ∀ x, ∑ y, B x y = M) (i : J) : ∑ j, quotientCount π s B i j = M := by
  calc
    ∑ j, quotientCount π s B i j = ∑ y, B (s i) (s (π y)) :=
      (sum_over_classes π (fun j => B (s i) (s j))).symm
    _ = ∑ y, B (s i) y := sum_congr rfl fun y _ => hB _ _ _ _ rfl (hs _)
    _ = M := hrow _

omit [Fintype J] in
theorem quotient_irreducible (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (B : K → K → ℕ) (hB : ConstantOnBlocks π B) {M : ℕ} (hM : 0 < M)
    (hirr : ∀ x y, Relation.ReflTransGen (fun i j => 0 < B i j) x y) :
    SWPStationary.Irreducible (SWPDenominator.transitionProb (quotientCount π s B) M) := by
  intro i j
  have edge (x y : K) (h : 0 < B x y) :
      0 < SWPDenominator.transitionProb (quotientCount π s B) M (π x) (π y) := by
    have hxy := hB x (s (π x)) y (s (π y)) (hs _).symm (hs _).symm
    apply div_pos _ (Nat.cast_pos.mpr hM)
    exact Nat.cast_pos.mpr (Nat.mul_pos (classSize_pos π s hs _) (hxy ▸ h))
  have lift {x y : K} (hr : Relation.ReflTransGen (fun i j => 0 < B i j) x y) :
      Relation.ReflTransGen (fun i j => 0 < SWPDenominator.transitionProb (quotientCount π s B) M i j)
        (π x) (π y) := by
    induction hr with
    | refl => exact .refl
    | tail _ hh ih => exact ih.tail (edge _ _ hh)
  simpa only [hs i, hs j] using lift (hirr (s i) (s j))

def liftMass (π : K → J) (mass : J → ℚ) (x : K) : ℚ :=
  mass (π x) / classSize π (π x)

theorem lift_normalized (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (mass : J → ℚ) : ∑ x, liftMass π mass x = ∑ j, mass j := by
  rw [show (∑ x, liftMass π mass x) =
    ∑ j, (classSize π j : ℚ) * (mass j / classSize π j) from
      sum_over_classes π (fun j => mass j / classSize π j)]
  apply sum_congr rfl
  intro i _
  have hpos : (0:ℚ) < classSize π i := by exact_mod_cast classSize_pos π s hs i
  field_simp

omit [Fintype J] in
theorem lift_pos (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (mass : J → ℚ) (hpos : ∀ j, 0 < mass j) (x : K) : 0 < liftMass π mass x :=
  div_pos (hpos _) (by exact_mod_cast classSize_pos π s hs (π x))

theorem lift_stationary (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (B : K → K → ℕ) (hB : ConstantOnBlocks π B) (M : ℕ) (mass : J → ℚ)
    (hstationary : ∀ j, ∑ i, mass i * (quotientCount π s B i j : ℚ) = M * mass j)
    (y : K) : ∑ x, liftMass π mass x * (B x y : ℚ) = M * liftMass π mass y := by
  have hcard (i : J) : (classSize π i : ℚ) ≠ 0 := by
    exact_mod_cast (classSize_pos π s hs i).ne'
  have h1 : ∑ x, liftMass π mass x * (B x y : ℚ) =
      ∑ j, mass j * (B (s j) (s (π y)) : ℚ) := by
    calc
      _ = ∑ x, (mass (π x) / classSize π (π x)) * (B (s (π x)) (s (π y)) : ℚ) := by
        apply sum_congr rfl
        intro x _
        rw [hB x (s (π x)) y (s (π y)) (hs _).symm (hs _).symm]
        rfl
      _ = ∑ j, (classSize π j : ℚ) * ((mass j / classSize π j) * (B (s j) (s (π y)) : ℚ)) :=
        sum_over_classes π (fun j => (mass j / classSize π j) * (B (s j) (s (π y)) : ℚ))
      _ = _ := by
        apply sum_congr rfl
        intro j _
        field_simp [hcard j]
  rw [h1]
  have heq := hstationary (π y)
  simp only [quotientCount, Nat.cast_mul] at heq
  change _ = M * (mass (π y) / classSize π (π y))
  rw [← mul_div_assoc]
  apply (eq_div_iff (hcard _)).mpr
  rw [sum_mul]
  convert heq using 1
  apply sum_congr rfl
  intro j _
  ring

/-- Each class size divides the product of all class sizes, which therefore clears all
the extra denominators introduced by lifting. -/
theorem lift_denominator (π : K → J) (s : J → K) (hs : Function.RightInverse s π)
    (mass : J → ℚ) {D : ℕ} (hD : 0 < D) (hden : ∀ j, ∃ z : ℤ, (D : ℚ) * mass j = z) :
    ∃ E : ℕ, 0 < E ∧ E ≤ D * (Fintype.card K)^(Fintype.card J) ∧
      ∀ x, ∃ z : ℤ, (E : ℚ) * liftMass π mass x = z := by
  let sizes := ∏ j, classSize π j
  have hsizes : 0 < sizes := Finset.prod_pos fun j _ => classSize_pos π s hs j
  refine ⟨D * sizes, Nat.mul_pos hD hsizes, Nat.mul_le_mul_left D ?_, ?_⟩
  · calc
      sizes ≤ ∏ _j : J, Fintype.card K := Finset.prod_le_prod' fun j _ => classSize_le π j
      _ = _ := by simp
  · intro x
    obtain ⟨z,hz⟩ := hden (π x)
    obtain ⟨a,ha⟩ : classSize π (π x) ∣ sizes := Finset.dvd_prod_of_mem _ (mem_univ _)
    refine ⟨(a:ℤ) * z, ?_⟩
    have hc : (classSize π (π x) : ℚ) ≠ 0 := by
      exact_mod_cast (classSize_pos π s hs (π x)).ne'
    rw [ha, liftMass]
    push_cast
    rw [← hz]
    field_simp

theorem stationary_denominator_of_partition [Nonempty K] (π : K → J)
    (honto : Function.Surjective π) (B : K → K → ℕ) (hB : ConstantOnBlocks π B)
    {M : ℕ} (hM : 0 < M) (hrow : ∀ x, ∑ y, B x y = M)
    (hirr : ∀ x y, Relation.ReflTransGen (fun i j => 0 < B i j) x y) :
    ∃ mass : K → ℚ, (∀ x, 0 < mass x) ∧ (∑ x, mass x = 1) ∧
      (∀ x y, π x = π y → mass x = mass y) ∧
      (∀ y, ∑ x, mass x * (B x y : ℚ) = M * mass y) ∧
      ∃ E : ℕ, 0 < E ∧ E ≤ (Fintype.card J).factorial * (M + 1)^(Fintype.card J) *
        (Fintype.card K)^(Fintype.card J) ∧ ∀ x, ∃ z : ℤ, (E : ℚ) * mass x = z := by
  classical
  let _ : Nonempty J := ⟨π (Classical.arbitrary K)⟩
  let s := Function.surjInv honto
  have hs : Function.RightInverse s π := Function.rightInverse_surjInv honto
  obtain ⟨y, hy, hyn, hstat, D, hD, hDb, hden⟩ :=
    SWPDenominator.rational_stationary_denominator (quotientCount π s B) M hM
      (quotient_row_sum π s hs B hB M hrow) (quotient_irreducible π s hs B hB hM hirr)
  obtain ⟨E, hE, hEb, hEd⟩ := lift_denominator π s hs y hD hden
  exact ⟨liftMass π y, lift_pos π s hs y hy, (lift_normalized π s hs y).trans hyn,
    fun x x' hh => by simp only [liftMass, hh],
    lift_stationary π s hs B hB M y hstat, E, hE, hEb.trans (Nat.mul_le_mul_right _ hDb), hEd⟩

section OrbitAverages

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Each sample sends `x` uniformly onto a specified orbit. For a noninvertible letter,
the orbit assigned to `x` is the cyclic orbit reached after one positive step. -/
def orbitCounts (o : X → Finset X) (L : ℕ) : Matrix X X ℕ :=
  Matrix.of fun x y => if y ∈ o x then L / (o x).card else 0

def classTag (a b : X → Finset X) (x : X) : Finset X ⊕ Finset X :=
  if 1 < (a x).card then .inl (a x) else .inr (b x)

def longOrbits (o : X → Finset X) : Finset (Finset X) :=
  (univ.image o).filter (fun p => 1 < p.card)

abbrev Classes (a b : X → Finset X) := ↥(univ.image (classTag a b))

def projection (a b : X → Finset X) (x : X) : Classes a b :=
  ⟨classTag a b x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem projection_surjective (a b : X → Finset X) : Function.Surjective (projection a b) := by
  rintro ⟨j, hj⟩
  obtain ⟨x, _, h⟩ := mem_image.mp hj
  exact ⟨x, Subtype.ext h⟩

theorem orbitCounts_row_sum (o : X → Finset X) {L : ℕ}
    (hd : ∀ x, (o x).card ∣ L) (x : X) : ∑ y, orbitCounts o L x y = L := by
  simp [orbitCounts, Nat.mul_div_cancel' (hd x)]

omit [DecidableEq X] in
theorem mul_row_sum (A B : Matrix X X ℕ) {m n : ℕ}
    (ha : ∀ x, ∑ y, A x y = m) (hb : ∀ x, ∑ y, B x y = n) (x : X) :
    ∑ y, (A * B) x y = m*n := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hb]
  rw [← Finset.sum_mul, ha]

omit [Fintype X] in
private theorem positive_orbit_edge {o : X → Finset X} {L : ℕ} (hL : 0 < L)
    (hd : ∀ x, (o x).card ∣ L) {x y : X} (hy : y ∈ o x) : 0 < orbitCounts o L x y := by
  simp only [orbitCounts, Matrix.of_apply, if_pos hy]
  exact Nat.div_pos (Nat.le_of_dvd hL (hd x)) (Finset.card_pos.mpr ⟨_, hy⟩)

omit [DecidableEq X] in
private theorem positive_mul_edge {D E : Matrix X X ℕ} {x z y : X}
    (hx : 0 < D x z) (hy : 0 < E z y) : 0 < (D * E) x y :=
  (Nat.mul_pos hx hy).trans_le (single_le_sum (fun i _ => Nat.zero_le (D x i * E i y)) (mem_univ z))

/-- One block can go from `x` to any point in the A-orbit of `B x`.
After this first block, the union of reachable full A-orbits is closed under both letters. -/
theorem aba_irreducible (a b : X → Finset X) (A B : X → X) {lA lB : ℕ}
    (hA : 0 < lA) (hB : 0 < lB) (hdivA : ∀ x, (a x).card ∣ lA)
    (hdivB : ∀ x, (b x).card ∣ lB) (hown : ∀ x, x ∈ a x)
    (ha : ∀ x, a (A x) = a x) (hb : ∀ x, B x ∈ b x)
    (hconn : ∀ x y, Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) x y) :
    ∀ x y, Relation.ReflTransGen
      (fun i j => 0 < (orbitCounts a lA * orbitCounts b lB * orbitCounts a lA) i j) x y := by
  let R := fun i j => 0 < (orbitCounts a lA * orbitCounts b lB * orbitCounts a lA) i j
  have edge (x y : X) (h : y ∈ a (B x)) : R x y :=
    positive_mul_edge (positive_mul_edge (positive_orbit_edge hA hdivA (hown x))
      (positive_orbit_edge hB hdivB (hb x))) (positive_orbit_edge hA hdivA h)
  intro x y
  have hreachable {v : X} (path : Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) (B x) v) :
      ∀ z ∈ a v, Relation.ReflTransGen R x z := by
    induction path with
    | refl => exact fun z hz => .single (edge x z hz)
    | @tail u v _ hstep ih =>
      rcases hstep with rfl | rfl
      · simpa only [ha] using ih
      · intro z hz
        exact (ih u (hown u)).tail (edge u z hz)
  exact hreachable (hconn (B x) y) y (hown y)

theorem card_classTag_image (a b : X → Finset X)
    (hb : ∀ x, (a x).card ≤ 1 → 1 < (b x).card) :
    (univ.image (classTag a b)).card ≤ (longOrbits a).card + (longOrbits b).card := by
  classical
  rw [← Finset.card_disjSum]
  apply card_le_card
  rintro _ hj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hj
  by_cases h : 1 < (a x).card
  · simp [classTag, h, longOrbits]
  · simp [classTag, h, longOrbits, hb x (by omega)]

omit [Fintype X] [DecidableEq X] in
private theorem orbit_one {a : X → Finset X} (x : X) (hx : x ∈ a x)
    (hone : (a x).card ≤ 1) : a x = {x} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  exact ⟨hx, fun y hy => Finset.card_le_one.mp hone _ hy _ hx⟩

omit [Fintype X] in
private theorem same_orbit_col {o : X → Finset X} (ho : ∀ x y, y ∈ o x → o y = o x)
    {y y' : X} (hy : y ∈ o y) (hy' : y' ∈ o y') (he : o y = o y') (x : X) (L : ℕ) :
    orbitCounts o L x y = orbitCounts o L x y' := by
  have hh : y ∈ o x ↔ y' ∈ o x := by
    constructor
    · intro h
      rwa [← ho _ _ h, he]
    · intro h
      rwa [← ho _ _ h, ← he]
  simp only [orbitCounts, Matrix.of_apply, hh]

omit [Fintype X] in
private theorem short_col {a : X → Finset X} (hown : ∀ x, x ∈ a x)
    (ho : ∀ x y, y ∈ a x → a y = a x) {x : X} (hx : a x = {x}) (z : X) (L : ℕ) :
    orbitCounts a L z x = if z = x then L else 0 := by
  by_cases he : z = x
  · subst z; simp [orbitCounts, hx]
  · have hn : x ∉ a z := by
      intro h
      apply he
      have hh := hown z
      simpa [← ho z x h, hx] using hh
    simp [orbitCounts, hn, he]

omit [DecidableEq X] in
private theorem matrix_row_mul {D E : Matrix X X ℕ} {x x' : X}
    (he : ∀ z, D x z = D x' z) (y : X) : (D * E) x y = (D * E) x' y := by
  simp only [Matrix.mul_apply, he]

omit [DecidableEq X] in
private theorem matrix_col_mul {D E : Matrix X X ℕ} {y y' : X}
    (he : ∀ z, E z y = E z y') (x : X) : (D * E) x y = (D * E) x y' := by
  simp only [Matrix.mul_apply, he]

/-- Averaging first and last over A-orbits makes the three-letter block constant on
rectangles. The states fixed by A are classified by their cyclic B-orbit. -/
theorem aba_constant (a b : X → Finset X) (lA lB : ℕ)
    (hown : ∀ x, x ∈ a x) (ha : ∀ x y, y ∈ a x → a y = a x)
    (hb : ∀ x y, y ∈ b x → b y = b x) (hcyc : ∀ x, (a x).card ≤ 1 → x ∈ b x) :
    ConstantOnBlocks (classTag a b) (orbitCounts a lA * orbitCounts b lB * orbitCounts a lA) := by
  let A := orbitCounts a lA
  let B := orbitCounts b lB
  have decode {x x' : X} (h : classTag a b x = classTag a b x') :
      a x = a x' ∨ ((a x).card ≤ 1 ∧ (a x').card ≤ 1 ∧ b x = b x') := by
    by_cases h1 : 1 < (a x).card <;> by_cases h2 : 1 < (a x').card <;>
      simp [classTag, h1, h2] at h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, h⟩
  have rows {x x' : X} (he : classTag a b x = classTag a b x') (y : X) :
      (A * B * A) x y = (A * B * A) x' y := by
    apply matrix_row_mul
    intro z
    rcases decode he with h | ⟨hx, hx', hb'⟩
    · apply matrix_row_mul
      intro i
      simp [A, orbitCounts, h]
    · have hx1 := orbit_one x (hown x) hx
      have hx2 := orbit_one x' (hown x') hx'
      change (A * B) x z = (A * B) x' z
      have hh : B x z = B x' z := by simp [B, orbitCounts, hb']
      simp [Matrix.mul_apply, A, orbitCounts, hx1, hx2, ite_mul, hh]
  have cols {y y' : X} (he : classTag a b y = classTag a b y') (x : X) :
      (A * B * A) x y = (A * B * A) x y' := by
    rw [Matrix.mul_assoc]
    apply matrix_col_mul
    intro z
    rcases decode he with h | ⟨hy, hy', hb'⟩
    · exact matrix_col_mul (fun i => same_orbit_col ha (hown y) (hown y') h i lA) z
    · have hy1 := orbit_one y (hown y) hy
      have hy2 := orbit_one y' (hown y') hy'
      have h1 (i : X) : A i y = if i = y then lA else 0 := short_col hown ha hy1 i lA
      have h2 (i : X) : A i y' = if i = y' then lA else 0 := short_col hown ha hy2 i lA
      have hh : B z y = B z y' := same_orbit_col hb (hcyc y hy) (hcyc y' hy') hb' z lB
      simp [Matrix.mul_apply, h1, h2, mul_ite, hh]
  intro x x' y y' hx hy
  exact (rows hx y).trans (cols hy x')

theorem aba_quotient (a b : X → Finset X) (lA lB : ℕ)
    (hown : ∀ x, x ∈ a x) (ha : ∀ x y, y ∈ a x → a y = a x)
    (hb : ∀ x y, y ∈ b x → b y = b x) (hcyc : ∀ x, (a x).card ≤ 1 → x ∈ b x)
    (hlong : ∀ x, (a x).card ≤ 1 → 1 < (b x).card)
    (hdivA : ∀ x, (a x).card ∣ lA) (hdivB : ∀ x, (b x).card ∣ lB) :
    let π := projection a b
    let W := orbitCounts a lA * orbitCounts b lB * orbitCounts a lA
    Fintype.card (Classes a b) ≤ (longOrbits a).card + (longOrbits b).card ∧
    Function.Surjective π ∧ ConstantOnBlocks π W ∧
    ∀ x, ∑ y, W x y = lA*lB*lA := by
  refine ⟨by simpa only [Fintype.card_coe] using card_classTag_image a b hlong,
    projection_surjective a b, ?_, ?_⟩
  · intro x x' y y' hx hy
    exact aba_constant a b lA lB hown ha hb hcyc x x' y y' (congrArg Subtype.val hx)
      (congrArg Subtype.val hy)
  · exact mul_row_sum _ _
      (mul_row_sum _ _ (orbitCounts_row_sum a hdivA) (orbitCounts_row_sum b hdivB))
      (orbitCounts_row_sum a hdivA)

end OrbitAverages

section Sink

open Function SWPPowering

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private theorem orbit_iterate_mem {f : X → X} {x : X} (hx : x ∈ periodicPts f) (n : ℕ) :
    f^[n] x ∈ orbitSet f x := by
  apply mem_image.mpr
  exact ⟨n % minimalPeriod f x, mem_range.mpr (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx)),
    iterate_mod_minimalPeriod_eq⟩

omit [Fintype X] [DecidableEq X] in
private theorem incoming_and_leaving [Nontrivial X] {A B : X → X} (hA : Injective A)
    (hc : ∀ x y, Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) x y)
    {x : X} (hx : A x = x) : x ∈ Set.range B ∧ B x ≠ x := by
  obtain ⟨y, hy⟩ := exists_ne x
  constructor
  · by_contra hn
    have aux {z : X} (p : Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) y z) : z = x → y = x := by
      induction p with
      | refl => exact id
      | @tail i j _ h ih =>
        intro hj
        rcases h with h | h
        · exact ih (hA ((h.trans hj).trans hx.symm))
        · exact False.elim (hn ⟨i, h.trans hj⟩)
    exact hy (aux (hc y x) rfl)
  · intro hBx
    have aux {z : X} (p : Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) x z) : z = x := by
      induction p with
      | refl => rfl
      | tail _ h ih => rcases h with h | h <;> subst_vars <;> assumption
    exact hy (aux (hc x y))

/-- The stationary denominator on a nonsingleton strongly connected state set depends only
on the number of nontrivial cycles of the two letters, their sampling periods, and the
number of states. Every B-image is assumed recurrent, as it is after powering. -/
theorem sink_denominator [Nontrivial X] (A B : X → X) (hinj : Injective A)
    (hrec : ∀ x, B x ∈ periodicPts B)
    (hconn : ∀ x y, Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) x y)
    (lA lB : ℕ) (hA : 0 < lA) (hB : 0 < lB)
    (hdA : ∀ x, minimalPeriod A x ∣ lA) (hdB : ∀ x, minimalPeriod B (B x) ∣ lB) :
    let a := orbitSet A
    let b := fun x => orbitSet B (B x)
    let W := orbitCounts a lA * orbitCounts b lB * orbitCounts a lA
    let t := (longCycles A).card + (longCycles B).card
    let M := lA*lB*lA
    ∃ mass : X → ℚ, (∀ x, 0 < mass x) ∧ (∑ x, mass x = 1) ∧
      (∀ x, mass (A x) = mass x) ∧
      (∀ y, ∑ x, mass x * (W x y : ℚ) = M * mass y) ∧
      ∃ D : ℕ, 0 < D ∧ D ≤ t.factorial * (M+1)^t * (Fintype.card X)^t ∧
        ∀ x, ∃ z : ℤ, (D : ℚ) * mass x = z := by
  let a := orbitSet A
  let b := fun x => orbitSet B (B x)
  have hown (x : X) : x ∈ a x := orbit_iterate_mem (hinj.mem_periodicPts x) 0
  have hAr (x : X) : a (A x) = a x := orbitSet_of_mem (orbit_iterate_mem (hinj.mem_periodicPts x) 1)
  have hBr (x : X) : B x ∈ b x := orbit_iterate_mem (hrec x) 0
  have hb' (x y : X) (hy : y ∈ b x) : b y = b x := by
    have hr : orbitSet B y = b x := orbitSet_of_mem hy
    have hc : 0 < minimalPeriod B y := by
      rw [← orbitSet_card, hr]
      exact card_pos.mpr ⟨_, hy⟩
    exact (orbitSet_of_mem (orbit_iterate_mem (minimalPeriod_pos_iff_mem_periodicPts.mp hc) 1)).trans hr
  have hsingle (x : X) (hx : (a x).card ≤ 1) : x ∈ b x ∧ 1 < (b x).card := by
    have hap : 0 < minimalPeriod A x := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
    have hap' : minimalPeriod A x ≤ 1 := (orbitSet_card A x) ▸ hx
    have hfix : A x = x := minimalPeriod_eq_one_iff_isFixedPt.mp (by omega : minimalPeriod A x = 1)
    obtain ⟨⟨y, hy⟩, hnf⟩ := incoming_and_leaving hinj hconn hfix
    have hcy : x ∈ periodicPts B := hy ▸ hrec y
    have he : b x = orbitSet B x := orbitSet_of_mem (orbit_iterate_mem hcy 1)
    rw [he, orbitSet_card]
    refine ⟨orbit_iterate_mem hcy 0, ?_⟩
    have hn : minimalPeriod B x ≠ 1 := fun e => hnf (minimalPeriod_eq_one_iff_isFixedPt.mp e)
    have := minimalPeriod_pos_of_mem_periodicPts hcy
    omega
  have hdA' (x : X) : (a x).card ∣ lA := by simpa only [a, orbitSet_card] using hdA x
  have hdB' (x : X) : (b x).card ∣ lB := by simpa only [b, orbitSet_card] using hdB x
  obtain ⟨hcard, hsur, hblocks, hrow⟩ := aba_quotient a b lA lB hown (fun _ _ h => orbitSet_of_mem h)
    hb' (fun x h => (hsingle x h).1) (fun x h => (hsingle x h).2) hdA' hdB'
  have hirr := aba_irreducible a b A B hA hB hdA' hdB' hown hAr hBr hconn
  obtain ⟨mass, hm, hn, hclasses, hstat, D, hD, hbound, hden⟩ :=
    stationary_denominator_of_partition (projection a b) hsur _ hblocks
      (Nat.mul_pos (Nat.mul_pos hA hB) hA) hrow hirr
  have hsub : longOrbits b ⊆ longCycles B := by
    intro s hs
    obtain ⟨hi, hl⟩ := mem_filter.mp hs
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨B x, mem_univ _, rfl⟩, hl⟩
  have hct : Fintype.card (Classes a b) ≤ (longCycles A).card + (longCycles B).card :=
    hcard.trans (Nat.add_le_add_left (card_le_card hsub) _)
  have hAM (x : X) : mass (A x) = mass x := by
    apply hclasses
    apply Subtype.ext
    change classTag a b (A x) = classTag a b x
    by_cases hx : 1 < (a x).card
    · simp [classTag, hAr, hx]
    · have hle : minimalPeriod A x ≤ 1 := (orbitSet_card A x) ▸ (Nat.le_of_not_gt hx)
      have hp := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
      have hf : A x = x := minimalPeriod_eq_one_iff_isFixedPt.mp (by omega : minimalPeriod A x = 1)
      rw [hf]
  refine ⟨mass, hm, hn, hAM, hstat, D, hD, hbound.trans ?_, hden⟩
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul (Nat.factorial_le hct) (Nat.pow_le_pow_right (by positivity) hct)
  · exact Nat.pow_le_pow_right Fintype.card_pos hct

end Sink

end SWPQuotient

end

-- SWPSampling
section

/-! Exact integer transition counts for uniform complete-period samples.
The middle power in a block is strictly positive, including on transient inputs. -/

namespace SWPSampling

open Finset Function Matrix
open scoped BigOperators

variable {X E F : Type*} [DecidableEq X]

def delta (f : X → X) : Matrix X X ℕ :=
  fun x y => if f x = y then 1 else 0

def counts [Fintype E] (f : E → X → X) : Matrix X X ℕ :=
  ∑ e, delta (f e)

theorem counts_apply [Fintype E] (f : E → X → X) (x y : X) :
    counts f x y = ∑ e, if f e x = y then 1 else 0 := by
  simp [counts, delta, Matrix.sum_apply]

theorem delta_comp [Fintype X] (f g : X → X) :
    delta (g ∘ f) = delta f * delta g := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [delta]
  · intro z _ hz
    simp [delta, Ne.symm hz]
  · simp

/-- Independent successive choices multiply integer transition matrices. -/
theorem counts_comp [Fintype X] [Fintype E] [Fintype F] (f : E → X → X) (g : F → X → X) :
    counts (fun p : E × F => g p.2 ∘ f p.1) = counts f * counts g := by
  simp only [counts, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, delta_comp]
  exact Finset.sum_comm

private theorem one_period (f : X → X) (x y : X) :
    ∑ i ∈ range (minimalPeriod f x), (if f^[i] x = y then 1 else 0 : ℕ) =
      if y ∈ SWPPowering.orbitSet f x then 1 else 0 := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => f^[i] x) (range (minimalPeriod f x) : Finset ℕ) := by
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp hij
  calc
    _ = ∑ z ∈ SWPPowering.orbitSet f x, (if z = y then 1 else 0 : ℕ) := by
      rw [SWPPowering.orbitSet, sum_image hinj]
    _ = _ := by simp

private theorem repeats (f : X → X) (x y : X) (m : ℕ) :
    ∑ i ∈ range (m * minimalPeriod f x), (if f^[i] x = y then 1 else 0 : ℕ) =
      m * (if y ∈ SWPPowering.orbitSet f x then 1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let d := minimalPeriod f x
    have hreturn : IsPeriodicPt f (m * d) x := isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_left d m)
    have hshift (i : ℕ) : f^[m * d + i] x = f^[i] x := by
      rw [Nat.add_comm, iterate_add_apply, hreturn.eq]
    rw [Nat.succ_mul, sum_range_add, ih]
    change _ + (∑ i ∈ range d, (if f^[m * d + i] x = y then 1 else 0 : ℕ)) = _
    simp_rw [hshift]
    rw [one_period, Nat.succ_mul]

def powerSample (f start : X → X) (L : ℕ) : Fin L → X → X :=
  fun i x => f^[i.val] (start x)

/-- On a periodic point, each member of its orbit occurs exactly L/d times. -/
theorem power_counts [Fintype X] (f start : X → X) (L : ℕ)
    (hpos : ∀ x, 0 < minimalPeriod f (start x))
    (hdvd : ∀ x, minimalPeriod f (start x) ∣ L) :
    counts (powerSample f start L) =
      SWPQuotient.orbitCounts (fun x => SWPPowering.orbitSet f (start x)) L := by
  ext x y
  rw [counts_apply]
  change (∑ i : Fin L, (if f^[i.val] (start x) = y then 1 else 0 : ℕ)) =
    if y ∈ SWPPowering.orbitSet f (start x) then L / (SWPPowering.orbitSet f (start x)).card else 0
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if f^[n] (start x) = y then (1 : ℕ) else 0),
    SWPPowering.orbitSet_card]
  obtain ⟨m, hm⟩ := hdvd x
  rw [hm, Nat.mul_comm (minimalPeriod f (start x)) m, repeats,
    Nat.mul_div_cancel _ (hpos x)]
  split <;> simp

abbrev Block (LA LB : ℕ) := (Fin LA × Fin LB) × Fin LA

def blockAction (A B : X → X) (LA LB : ℕ) (p : Block LA LB) : X → X :=
  powerSample A id LA p.2 ∘ (powerSample B B LB p.1.2 ∘ powerSample A id LA p.1.1)

theorem block_card (LA LB : ℕ) : Fintype.card (Block LA LB) = LA * LB * LA := by
  simp [Block]

noncomputable def fullPeriod [Fintype X] (f : X → X) : ℕ :=
  ∏ d ∈ SWPPowering.cycleLengths f, d

theorem block_counts [Fintype X] (A B : X → X) (LA LB : ℕ)
    (ha : ∀ x, 0 < minimalPeriod A x) (hb : ∀ x, 0 < minimalPeriod B (B x))
    (hda : ∀ x, minimalPeriod A x ∣ LA) (hdb : ∀ x, minimalPeriod B (B x) ∣ LB) :
    counts (blockAction A B LA LB) =
      SWPQuotient.orbitCounts (SWPPowering.orbitSet A) LA *
      SWPQuotient.orbitCounts (fun x => SWPPowering.orbitSet B (B x)) LB *
      SWPQuotient.orbitCounts (SWPPowering.orbitSet A) LA := by
  let ab := fun p : Fin LA × Fin LB => powerSample B B LB p.2 ∘ powerSample A id LA p.1
  rw [show counts (blockAction A B LA LB) = counts ab * counts (powerSample A id LA) from
    counts_comp ab (powerSample A id LA)]
  rw [show counts ab = _ from counts_comp (powerSample A id LA) (powerSample B B LB),
    power_counts A id LA ha hda, power_counts B B LB hb hdb]
  rfl

def blockWord {LA LB : ℕ} (p : Block LA LB) : List Bool :=
  List.replicate p.1.1.val false ++ List.replicate (p.1.2.val + 1) true ++ List.replicate p.2.val false

theorem blockWord_length {LA LB : ℕ} (p : Block LA LB) :
    (blockWord p).length ≤ 2 * LA + LB := by
  simp only [blockWord, List.length_append, List.length_replicate]
  have := p.1.1.isLt
  have := p.1.2.isLt
  have := p.2.isLt
  omega

omit [DecidableEq X] in
private theorem foldl_repeat {α : Type*} (step : X → α → X) (a : α) (n : ℕ) (x : X) :
    (List.replicate n a).foldl step x = (fun q => step q a)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.foldl_cons, iterate_succ_apply] using ih (step x a)

omit [DecidableEq X] in
theorem blockWord_action (A B : X → X) {LA LB : ℕ} (p : Block LA LB) (x : X) :
    (blockWord p).foldl (fun q b => if b then B q else A q) x = blockAction A B LA LB p x := by
  simp [blockWord, List.foldl_append, foldl_repeat, blockAction, powerSample, iterate_succ_apply]

end SWPSampling

end

-- SWPExperiment
section

namespace SWPExperiment
open SWPPowering SWPScenarios SWPSampling

abbrev Raw (j : ℕ) := Equiv.Perm (Fin j) × (Fin j → Fin j) × Finset (Fin j)
abbrev A {j : ℕ} (s : ℕ) (z : Raw j) := (⇑z.1)^[cutoffExponent s]
abbrev B {j : ℕ} (s : ℕ) (z : Raw j) := z.2.1^[cutoffExponent s]

def Valid {j : ℕ} (s c d : ℕ) (z : Raw j) : Prop :=
  c = fullPeriod (A s z) ∧ d = fullPeriod (B s z) ∧ SWPSinks.Sink (A s z) (B s z) z.2.2

abbrev Base (j s c d : ℕ) := {z : Raw j // Valid s c d z}
abbrev Point (j s c d : ℕ) := Σ i : Base j s c d, ↥(i.val.2.2)

noncomputable instance baseFintype (j s c d : ℕ) : Fintype (Base j s c d) := Fintype.ofFinite _
noncomputable instance pointFintype (j s c d : ℕ) : Fintype (Point j s c d) := Fintype.ofFinite _

private def encode {j s c d : ℕ} (i : Point j s c d) : CasesAt j :=
  (fun x b => if b then i.1.val.2.1 x else i.1.val.1 x, i.1.val.2.2, ∅, i.2.val)

private theorem encode_inj {j s c d : ℕ} : Function.Injective (@encode j s c d) := by
  rintro ⟨⟨⟨f,g,K⟩,h⟩,⟨y,hy⟩⟩ ⟨⟨⟨f',g',K'⟩,h'⟩,⟨y',hy'⟩⟩ e
  have e0 := congrArg Prod.fst e
  have ef : f = f' := Equiv.ext (fun z => congrFun (congrFun e0 z) false)
  have eg : g = g' := by funext z; exact congrFun (congrFun e0 z) true
  have eK : K = K' := congrArg (fun z => z.2.1) e
  have ey : y = y' := congrArg (fun z => z.2.2.2) e
  subst f'; subst g'; subst K'; subst y'
  rfl

theorem log_cases {j s c d : ℕ} (k : ℕ) (hj : j ≤ k) :
    Real.log (2*(Fintype.card (Point j s c d) : ℝ)) ≤ 4*((k:ℝ)+2)^2 := by
  apply log_card_le
  let j' : Fin (k+1) := ⟨j,by omega⟩
  exact Fintype.card_le_of_injective (fun i : Point j s c d =>
    (⟨j',encode i⟩ : Cases k)) (fun _ _ h => encode_inj (Sigma.mk.inj_iff.mp h).2.eq)

theorem sampled_length_le {j s c d k : ℕ} (hj : j ≤ k) (hc : 0<c) (hd : 0<d)
    (hcY : c ≤ SWPBudget.Y k s) (hdY : d ≤ SWPBudget.Y k s) (hD : 0<SWPBudget.D k s)
    (a : List (Block c d))
    (ha : a.length = (⌈2 * Real.log (2 * (Fintype.card (Point j s c d) : ℝ)) /
      (((1 : ℝ) / Fintype.card (Block c d)) ^ (SWPBudget.H k s+1) * (1/(SWPBudget.D k s:ℝ))^2)⌉₊+1)*
      (SWPBudget.H k s+1)) :
    a.length*(2*c+d) ≤ SWPBudget.M k s := by
  let n := Fintype.card (Block c d)
  have hn : 0 < n := by dsimp [n]; rw [block_card]; positivity
  have hnY : n ≤ (SWPBudget.Y k s)^3 := by
    dsimp [n]; rw [block_card, pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hcY hdY) hcY
  have hlog := log_cases (s := s) (c := c) (d := d) k hj
  have hfac : ((1 : ℝ) / n)^(SWPBudget.H k s+1) * (1/(SWPBudget.D k s:ℝ))^2 =
      ((n^(SWPBudget.H k s+1)*(SWPBudget.D k s)^2 : ℕ) : ℝ)⁻¹ := by
    simp [one_div,mul_comm]
  have hceil : ⌈2*Real.log (2*(Fintype.card (Point j s c d) : ℝ)) /
      (((1 : ℝ)/n)^(SWPBudget.H k s+1)*(1/(SWPBudget.D k s:ℝ))^2)⌉₊ ≤
      8*(k+2)^2*((SWPBudget.Y k s)^3)^(SWPBudget.H k s+1)*(SWPBudget.D k s)^2 := by
    apply Nat.ceil_le.mpr
    rw [hfac, div_inv_eq_mul]
    push_cast
    calc
      _ ≤ (8*((k:ℝ)+2)^2) * ((n:ℝ)^(SWPBudget.H k s+1)*(SWPBudget.D k s:ℝ)^2) :=
        mul_le_mul_of_nonneg_right (show 2*Real.log (2*(Fintype.card (Point j s c d):ℝ)) ≤ _ by linarith) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact_mod_cast hnY
  rw [ha]
  dsimp only [n] at hceil
  unfold SWPBudget.M
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    omega
  · omega

end SWPExperiment

end

-- SWPEscape
section

/-! The rational representation gap in the short escape argument. A map whose
order is a product of large primes is trivial on every small-dimensional
rational subquotient. -/

namespace SWPEscape

open Polynomial Module

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem prime_power_identity (A : V →ₗ[ℚ] V) {p : ℕ} (hp : p.Prime)
    (hA : A ^ p = 1) (hdim : finrank ℚ V < p - 1) : A = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain hcop | hdiv := (cyclotomic.irreducible_rat hp.pos).isCoprime_or_dvd (minpoly ℚ A)
  · have hd : minpoly ℚ A ∣ cyclotomic p ℚ * (X - 1) := by
      rw [cyclotomic_prime_mul_X_sub_one]
      apply minpoly.dvd
      simp [hA]
    have hmin := hcop.symm.dvd_of_dvd_mul_left hd
    have hev := (minpoly.dvd_iff.mp hmin)
    simpa using sub_eq_zero.mp (show A - 1 = 0 by simpa using hev)
  · have hdeg := Polynomial.natDegree_le_of_dvd
      (hdiv.trans (LinearMap.minpoly_dvd_charpoly A)) A.charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime hp, LinearMap.charpoly_natDegree] at hdeg
    omega

/-- Peeling off one prime at a time avoids needing a classification of the
irreducible factors of an arbitrary squarefree order. -/
theorem large_prime_order_identity (A : V →ₗ[ℚ] V) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ finrank ℚ V < p - 1)
    (hA : A ^ (∏ p ∈ P, p) = 1) : A = 1 := by
  induction P using Finset.induction_on with
  | empty => simpa using hA
  | @insert p P hp ih =>
    have h := hP p (by simp)
    apply ih (fun q hq => hP q (by simp [hq]))
    apply prime_power_identity _ h.1 _ h.2
    simpa only [Finset.prod_insert hp, ← pow_mul, Nat.mul_comm] using hA

abbrev Stable (A : V →ₗ[ℚ] V) (W : Submodule ℚ V) : Prop := ∀ x ∈ W, A x ∈ W

/-- If the outer and inner space are invariant and their dimension gap is
smaller than every prime cyclotomic degree, every intermediate space is also
invariant. The quotient action has to be the identity. -/
theorem intermediate_stable (A : V →ₗ[ℚ] V) (P : Finset ℕ) (hA : A ^ (∏ p ∈ P, p) = 1)
    {W U F : Submodule ℚ V} (hWU : W ≤ U) (hUF : U ≤ F)
    (hW : Stable A W) (hF : Stable A F)
    (hP : ∀ p ∈ P, p.Prime ∧ finrank ℚ F - finrank ℚ W < p - 1) : Stable A U := by
  let D := W.comap F.subtype
  let T : F →ₗ[ℚ] F := A.restrict hF
  have hD : D ≤ D.comap T := fun x hx => hW x.val hx
  let B := D.mapQ D T hD
  have hT : T ^ (∏ p ∈ P, p) = 1 := by
    dsimp [T]
    rw [Module.End.pow_restrict (∏ p ∈ P, p) hF]
    ext x
    simp [hA]
  have hB : B ^ (∏ p ∈ P, p) = 1 := by
    dsimp [B]
    rw [← D.mapQ_pow]
    simp only [show T ^ (∏ p ∈ P, p) = LinearMap.id from hT, D.mapQ_id]
    rfl
  have hdim : finrank ℚ (F ⧸ D) = finrank ℚ F - finrank ℚ W := by
    have hd : finrank ℚ D = finrank ℚ W :=
      (Submodule.comapSubtypeEquivOfLe (hWU.trans hUF)).finrank_eq
    have ht := D.finrank_quotient_add_finrank
    omega
  have hid : B = 1 := large_prime_order_identity B P (by simpa [hdim] using hP) hB
  intro x hx
  let z : F := ⟨x, hUF hx⟩
  have heq : (Submodule.Quotient.mk (T z) : F ⧸ D) = Submodule.Quotient.mk z :=
    congrArg (fun b : (F ⧸ D) →ₗ[ℚ] (F ⧸ D) => b (Submodule.Quotient.mk z)) hid
  have hdif : A x - x ∈ W := (Submodule.Quotient.eq D).mp heq
  simpa using U.add_mem (hWU hdif) hx

def hull (A : V →ₗ[ℚ] V) (W : Submodule ℚ V) : Submodule ℚ V :=
  sInf {U | W ≤ U ∧ Stable A U}

omit [FiniteDimensional ℚ V] in
theorem le_hull (A : V →ₗ[ℚ] V) (W : Submodule ℚ V) : W ≤ hull A W :=
  le_sInf (fun _ hU => hU.1)

omit [FiniteDimensional ℚ V] in
theorem hull_le {A : V →ₗ[ℚ] V} {W U : Submodule ℚ V} (hWU : W ≤ U) (hU : Stable A U) :
    hull A W ≤ U := sInf_le ⟨hWU, hU⟩

omit [FiniteDimensional ℚ V] in
theorem hull_stable (A : V →ₗ[ℚ] V) (W : Submodule ℚ V) : Stable A (hull A W) := by
  intro x hx
  apply Submodule.mem_sInf.mpr
  intro U hU
  exact hU.2 x (hull_le hU.1 hU.2 hx)

def rounds (A B : V →ₗ[ℚ] V) (W : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => hull A W
  | n+1 => hull A (hull B (rounds A B W n))

omit [FiniteDimensional ℚ V] in
theorem rounds_A_stable (A B : V →ₗ[ℚ] V) (W : Submodule ℚ V) (n : ℕ) :
    Stable A (rounds A B W n) := by cases n <;> apply hull_stable

theorem round_grows {m : ℕ} (A B : V →ₗ[ℚ] V) (P : Finset ℕ)
    (hA : A ^ (∏ p ∈ P, p) = 1) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p - 1)
    (W : Submodule ℚ V) (n : ℕ) (hbad : ¬Stable B (rounds A B W (n+1))) :
    finrank ℚ (rounds A B W n) + m ≤ finrank ℚ (rounds A B W (n+1)) := by
  let S := rounds A B W n
  let U := hull B S
  let F := hull A U
  change ¬Stable B F at hbad
  change finrank ℚ S + m ≤ finrank ℚ F
  have hS : S ≤ U := le_hull B S
  have hU : U ≤ F := le_hull A U
  have hd := Submodule.finrank_mono (hS.trans hU)
  by_contra! h
  have hgap : finrank ℚ F - finrank ℚ S < m := by omega
  have hu : Stable A U := intermediate_stable A P hA hS hU
    (rounds_A_stable A B W n) (hull_stable A U)
    (fun p hP => ⟨(hp p hP).1, hgap.trans_le (hp p hP).2⟩)
  have heq : F = U := le_antisymm (hull_le le_rfl hu) hU
  exact hbad (heq.symm ▸ hull_stable B S)

/-- By time floor(dim/m)+1 the alternating orbit-span process has a space
invariant under both generators. -/
theorem compressed_stabilization {m : ℕ} (hm : 0 < m) (A B : V →ₗ[ℚ] V) (P : Finset ℕ)
    (hA : A ^ (∏ p ∈ P, p) = 1) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p - 1)
    (W : Submodule ℚ V) :
    ∃ n ≤ finrank ℚ V / m + 1, Stable A (rounds A B W n) ∧ Stable B (rounds A B W n) := by
  let N := finrank ℚ V / m + 1
  by_contra! hn
  have grow : ∀ n ≤ N, m * n ≤ finrank ℚ (rounds A B W n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hnN
      have hg := round_grows A B P hA hp W n (hn _ hnN (rounds_A_stable _ _ _ _))
      rw [Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans hg
  have hd := (grow N le_rfl).trans (Submodule.finrank_le (rounds A B W N))
  have hlt : finrank ℚ V < m * N := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  omega

def safe (A : V →ₗ[ℚ] V) (U : Submodule ℚ V) : Submodule ℚ V :=
  ⨅ i : ℕ, U.comap (A ^ i)

omit [FiniteDimensional ℚ V] in
theorem mem_safe {A : V →ₗ[ℚ] V} {U : Submodule ℚ V} {x : V} :
    x ∈ safe A U ↔ ∀ i : ℕ, (A ^ i) x ∈ U := by simp [safe]

omit [FiniteDimensional ℚ V] in
theorem safe_stable (A : V →ₗ[ℚ] V) (U : Submodule ℚ V) : Stable A (safe A U) := by
  intro x hx
  apply mem_safe.mpr
  intro i
  simpa only [pow_succ, Module.End.mul_apply] using mem_safe.mp hx (i+1)

omit [FiniteDimensional ℚ V] in
theorem hull_from_power_images {A : V →ₗ[ℚ] V} {W U : Submodule ℚ V}
    (h : W ≤ safe A U) : hull A W ≤ U := by
  apply (hull_le h (safe_stable A U)).trans
  intro x hx
  simpa using mem_safe.mp hx 0

def step (A B : V →ₗ[ℚ] V) (x : V) (ij : ℕ × ℕ) : V :=
  (B ^ ij.2) ((A ^ ij.1) x)

def reachable (A B : V →ₗ[ℚ] V) (I J : Set ℕ) (v : V) (n : ℕ) : Set V :=
  {x | ∃ w : List (ℕ × ℕ), w.length ≤ n ∧ (∀ e ∈ w, e.1 ∈ I ∧ e.2 ∈ J) ∧
    w.foldl (step A B) v = x}

omit [FiniteDimensional ℚ V] in
theorem reachable_mono {A B : V →ₗ[ℚ] V} {I J : Set ℕ} {v : V} {n : ℕ} :
    reachable A B I J v n ⊆ reachable A B I J v (n+1) := by
  rintro x ⟨w, hlen, hw, rfl⟩
  exact ⟨w, by omega, hw, rfl⟩

omit [FiniteDimensional ℚ V] in
theorem reach_step {A B : V →ₗ[ℚ] V} {I J : Set ℕ} {v x : V} {n a b : ℕ}
    (hx : x ∈ reachable A B I J v n) (ha : a ∈ I) (hb : b ∈ J) :
    (B ^ b) ((A ^ a) x) ∈ reachable A B I J v (n+1) := by
  obtain ⟨w, hlen, hw, rfl⟩ := hx
  refine ⟨w ++ [(a,b)], by simpa using hlen, ?_, by simp [step]⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hw _ he
  · simp only [List.mem_singleton] at he
    exact he ▸ ⟨ha, hb⟩

/-- Completeness of the tested exponents. The first letter tests all
nonnegative powers, the second all positive powers. -/
abbrev FullPowers (A : V →ₗ[ℚ] V) (I : Set ℕ) (start : ℕ) : Prop :=
  ∀ (U : Submodule ℚ V) (x : V), (∀ i ∈ I, (A ^ i) x ∈ U) →
    ∀ i ≥ start, (A ^ i) x ∈ U

omit [FiniteDimensional ℚ V] in
theorem rounds_generated (A B : V →ₗ[ℚ] V) (I J : Set ℕ) (v : V)
    (hA : FullPowers A I 0) (hB : FullPowers B J 1) (n : ℕ) :
    rounds A B (Submodule.span ℚ {v}) n ≤ hull A (Submodule.span ℚ (reachable A B I J v n)) := by
  induction n with
  | zero =>
    apply hull_le _ (hull_stable _ _)
    apply (Submodule.span_le.mpr _).trans (le_hull _ _)
    intro x hx
    have hx' : x = v := hx
    subst x
    exact Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
  | succ n ih =>
    let R := reachable A B I J v n
    let R' := reachable A B I J v (n+1)
    let U := Submodule.span ℚ R'
    have hinc : Submodule.span ℚ R ≤ U := Submodule.span_mono reachable_mono
    apply hull_le _ (hull_stable _ _)
    apply hull_from_power_images
    intro x hx
    apply mem_safe.mpr
    intro b
    have hx' := ih hx
    change x ∈ hull A (Submodule.span ℚ R) at hx'
    by_cases hb : b = 0
    · subst b
      simp only [pow_zero, Module.End.one_apply]
      exact hull_le (hinc.trans (le_hull A U)) (hull_stable A U) hx'
    · apply le_hull A U
      suffices hi : hull A (Submodule.span ℚ R) ≤ U.comap (B ^ b) from hi hx'
      apply hull_from_power_images
      apply Submodule.span_le.mpr
      intro y hy
      apply mem_safe.mpr
      intro a
      apply hA (U.comap (B ^ b)) y _ a (Nat.zero_le a)
      intro i hi
      apply hB U ((A ^ i) y) _ b (by omega)
      intro j hj
      exact Submodule.subset_span (reach_step hy hi hj)

theorem exists_short_escape {m : ℕ} (hm : 0 < m) (A B : V →ₗ[ℚ] V) (P : Finset ℕ)
    (hA : A ^ (∏ p ∈ P, p) = 1) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p - 1)
    (I J : Set ℕ) (hI : FullPowers A I 0) (hJ : FullPowers B J 1)
    (U : Submodule ℚ V) (hu : Stable A U) (v : V)
    (hbad : ∀ W : Submodule ℚ V, v ∈ W → Stable A W → Stable B W → ¬W ≤ U) :
    ∃ w : List (ℕ × ℕ), w.length ≤ finrank ℚ V / m + 1 ∧
      (∀ e ∈ w, e.1 ∈ I ∧ e.2 ∈ J) ∧ w.foldl (step A B) v ∉ U := by
  obtain ⟨n, hn, hSA, hSB⟩ := compressed_stabilization hm A B P hA hp (Submodule.span ℚ {v})
  have hv (j : ℕ) : v ∈ rounds A B (Submodule.span ℚ {v}) j := by
    induction j with
    | zero => exact le_hull _ _ (Submodule.subset_span (by simp))
    | succ j ih => exact le_hull _ _ (le_hull _ _ ih)
  by_contra! h
  apply hbad _ (hv n) hSA hSB
  apply (rounds_generated A B I J v hI hJ n).trans
  apply hull_le _ hu
  apply Submodule.span_le.mpr
  rintro x ⟨w, hw, he, rfl⟩
  exact h w (hw.trans hn) he

end SWPEscape

end

-- SWPMassSpace
section

namespace SWPMassSpace
open Module Submodule SWPEscape

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every positive B-power followed on columns by the selected A-power preserves this mass. -/
def equalMass (A B : V →ₗ[ℚ] V) (μ : V →ₗ[ℚ] ℚ) : Submodule ℚ V where
  carrier := {x | ∀ a b : ℕ, μ ((B ^ (b+1)) ((A^a) x)) = μ x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a b; simp [map_add, hx a b, hy a b]
  smul_mem' := by intro c x hx a b; simp [hx a b]

theorem equalMass_stable (A B : V →ₗ[ℚ] V) (μ : V →ₗ[ℚ] ℚ) (hμ : ∀ x, μ (A x) = μ x) :
    Stable A (equalMass A B μ) := by
  intro x hx a b
  rw [hμ]
  simpa only [pow_succ, Module.End.mul_apply] using hx (a+1) b

def Good (A B : V →ₗ[ℚ] V) (μ : V →ₗ[ℚ] ℚ) (x : V) : Prop :=
  ∃ W : Submodule ℚ V, x ∈ W ∧ Stable A W ∧ Stable B W ∧ W ≤ equalMass A B μ

theorem good_A {A B : V →ₗ[ℚ] V} {μ : V →ₗ[ℚ] ℚ} {x : V} (h : Good A B μ x) :
    Good A B μ (A x) := by
  obtain ⟨W,hx,hA,hB,hU⟩ := h
  exact ⟨W,hA x hx,hA,hB,hU⟩

theorem good_B {A B : V →ₗ[ℚ] V} {μ : V →ₗ[ℚ] ℚ} {x : V} (h : Good A B μ x) :
    Good A B μ (B x) ∧ μ (B x) = μ x := by
  obtain ⟨W,hx,hA,hB,hU⟩ := h
  exact ⟨⟨W,hB x hx,hA,hB,hU⟩, by simpa using (hU hx : x ∈ equalMass A B μ) 0 0⟩

theorem good_word {A B : V →ₗ[ℚ] V} {μ : V →ₗ[ℚ] ℚ} (ha : ∀ z, μ (A z) = μ z)
    (w : List Bool) (x : V) (hg : Good A B μ x) :
    let y := w.foldl (fun t b => if b then B t else A t) x
    Good A B μ y ∧ μ y = μ x := by
  induction w generalizing x with
  | nil => exact ⟨hg,rfl⟩
  | cons b w ih =>
    cases b
    · obtain ⟨hy,he⟩ := ih (A x) (good_A hg)
      exact ⟨hy,he.trans (ha _)⟩
    · obtain ⟨hB,hμ⟩ := good_B hg
      obtain ⟨hy,he⟩ := ih (B x) hB
      exact ⟨hy,he.trans hμ⟩

/-- Contiguous complete periods provide every action required by the algebraic escape lemma. -/
theorem fullPowers_of_representatives (T : V →ₗ[ℚ] V) (I : Set ℕ) (start : ℕ)
    (h : ∀ a ≥ start, ∃ i ∈ I, T^a = T^i) : FullPowers T I start := by
  intro W x hw a ha
  obtain ⟨i,hi,he⟩ := h a ha
  rw [he]
  exact hw i hi

theorem escape_to_change [FiniteDimensional ℚ V] {m : ℕ} (hm : 0 < m) (A B : V →ₗ[ℚ] V) (P : Finset ℕ)
    (hA : A^(∏ p ∈ P,p) = 1) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p-1)
    (I J : Set ℕ) (hrA : ∀ a : ℕ, ∃ i ∈ I, A^a = A^i)
    (hrB : ∀ b ≥ 1, ∃ j ∈ J, B^b = B^j) (μ : V →ₗ[ℚ] ℚ) (hμ : ∀ z, μ (A z) = μ z)
    (x : V) (hbad : ¬ Good A B μ x) :
    ∃ w : List (ℕ × ℕ), w.length ≤ finrank ℚ V / m + 1 ∧
      (∀ e ∈ w, e.1 ∈ I ∧ e.2 ∈ J) ∧
      ∃ i ∈ I, ∃ j ∈ J, μ ((B^j) ((A^i) (w.foldl (step A B) x))) ≠ μ (w.foldl (step A B) x) := by
  obtain ⟨w,hlen,hmem,hw⟩ := exists_short_escape hm A B P hA hp I J
    (fullPowers_of_representatives _ _ _ (fun a _ => hrA a))
    (fullPowers_of_representatives _ _ _ hrB) (equalMass A B μ)
    (equalMass_stable A B μ hμ) x (fun W hx hWA hWB hWU => hbad ⟨W,hx,hWA,hWB,hWU⟩)
  refine ⟨w,hlen,hmem,?_⟩
  by_contra! h
  apply hw
  intro a b
  obtain ⟨i,hi,he⟩ := hrA a
  obtain ⟨j,hj,hf⟩ := hrB (b+1) (Nat.succ_le_succ (Nat.zero_le _))
  rw [he,hf]
  exact h i hi j hj

end SWPMassSpace

end

-- SWPColumns
section

/-! Pullbacks of rational columns under ordinary state transformations.
The column product B^b A^a reads the block B^b A^a in forward state order. -/

namespace SWPColumns

open Function Finset SWPEscape

variable {Q : Type*}

def pull (f : Q → Q) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun v := v ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_pow (f : Q → Q) (n : ℕ) : (pull f) ^ n = pull (f^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ih]
    rfl

theorem step_apply (f g : Q → Q) (v : Q → ℚ) (ij : ℕ × ℕ) (x : Q) :
    step (pull f) (pull g) v ij x = v (f^[ij.1] (g^[ij.2] x)) := by
  simp only [step, pull_pow]
  rfl

theorem pull_order [Fintype Q] [DecidableEq Q] {g : Q → Q} (hg : Injective g) :
    (pull g) ^ (∏ p ∈ SWPPowering.cycleLengths g, p) = 1 := by
  rw [pull_pow, SWPPowering.iterate_prod_cycleLengths hg]
  rfl

def mass [Fintype Q] (m : Q → ℚ) : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ q, m q * v q
  map_add' v z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [← Finset.mul_sum, mul_left_comm]

def indicator [DecidableEq Q] (s : Finset Q) : Q → ℚ := fun x => if x ∈ s then 1 else 0

theorem mass_indicator [Fintype Q] [DecidableEq Q] (m : Q → ℚ) (s : Finset Q) :
    mass m (indicator s) = ∑ i ∈ s, m i := by
  classical
  simp [mass, indicator, mul_ite]

theorem pull_indicator [Fintype Q] [DecidableEq Q] (f : Q → Q) (s : Finset Q) :
    pull f (indicator s) = indicator (univ.filter fun q => f q ∈ s) := by
  funext x
  simp [pull, indicator]

theorem pull_run (f g : Q → Q) (w : List Bool) (v : Q → ℚ) :
    pull (SWPCyclic.run f g w) v =
      w.reverse.foldl (fun z b => if b then pull g z else pull f z) v := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [SWPCyclic.run, List.foldl_append, ← ih] <;> rfl

theorem positive_fiber [Fintype Q] [DecidableEq Q] (m : Q → ℚ) (hm : ∀ x, 0 < m x)
    (f : Q → Q) (y : Q) :
    0 < mass m (pull f (indicator {y})) ↔ y ∈ univ.image f := by
  classical
  rw [pull_indicator, mass_indicator]
  constructor
  · intro h
    by_contra hn
    have hnon : ∀ x, f x ≠ y := by simpa using hn
    simp [hnon] at h
  · intro hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    apply sum_pos (fun i _ => hm i)
    exact ⟨x, by simp⟩

/-- Stable singleton columns force minimum rank, on any finite state set
(in particular on a sink). Prefixing the word by any transformation word
preserves the mass of its fibers. Strictly positive states make the support
of those fibers detect the image exactly. -/
theorem minimum_rank_of_good [Fintype Q] [DecidableEq Q] (f g : Q → Q)
    (m : Q → ℚ) (hm : ∀ x, 0 < m x) (ha : ∀ v, mass m (pull f v) = mass m v)
    (w : List Bool)
    (hgood : ∀ y, SWPMassSpace.Good (pull f) (pull g) (mass m)
      (pull (SWPCyclic.run f g w) (indicator {y}))) (u : List Bool) :
    (univ.image (SWPCyclic.run f g w)).card ≤ (univ.image (SWPCyclic.run f g u)).card := by
  let F := SWPCyclic.run f g w
  let T := SWPCyclic.run f g u
  have hsub : univ.image F ⊆ (univ.image T).image F := by
    intro y hy
    let v := pull F (indicator {y})
    have hmpos := (positive_fiber m hm F y).2 hy
    have hg := (SWPMassSpace.good_word ha u.reverse v (hgood y)).2
    rw [← pull_run] at hg
    have hcomp : 0 < mass m (pull (F ∘ T) (indicator {y})) := by
      change 0 < mass m (pull (SWPCyclic.run f g u) v)
      rw [hg]
      exact hmpos
    rw [Finset.image_image]
    exact (positive_fiber m hm (F ∘ T) y).1 hcomp
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem mass_indicator_nonneg [Fintype Q] [DecidableEq Q] (m : Q → ℚ)
    (hm : ∀ x, 0 ≤ m x) (s : Finset Q) : 0 ≤ mass m (indicator s) := by
  rw [mass_indicator]
  exact Finset.sum_nonneg (fun i _ => hm i)

theorem mass_indicator_le_one [Fintype Q] [DecidableEq Q] (m : Q → ℚ)
    (hm : ∀ x, 0 ≤ m x) (hs : ∑ x, m x = 1) (s : Finset Q) : mass m (indicator s) ≤ 1 := by
  rw [mass_indicator, ← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hm i)

theorem mass_indicator_numerator [Fintype Q] [DecidableEq Q] (m : Q → ℚ)
    (hm : ∀ x, 0 ≤ m x) (D : ℕ) (hD : 0 < D)
    (hz : ∀ x, ∃ z : ℤ, (D : ℚ) * m x = z) (s : Finset Q) :
    ∃ n : ℕ, mass m (indicator s) = (n : ℚ) / D := by
  classical
  choose z h using hz
  let j := ∑ x ∈ s, z x
  have heq : (D : ℚ) * mass m (indicator s) = j := by
    simp [mass_indicator, Finset.mul_sum, h, j]
  have hpos : 0 ≤ j := by
    have hh : (0 : ℚ) ≤ j := heq ▸ mul_nonneg (Nat.cast_nonneg D) (mass_indicator_nonneg m hm s)
    exact_mod_cast hh
  refine ⟨j.toNat, (eq_div_iff (by exact_mod_cast hD.ne')).2 ?_⟩
  rw [mul_comm, heq]
  exact_mod_cast (Int.toNat_of_nonneg hpos).symm

/-- A stationary integer count matrix gives exact scalar mean preservation
for the sample of column pullbacks, with every sample counted once. -/
theorem sum_sample_pull {E : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (m : Q → ℚ) (f : E → Q → Q)
    (hstat : ∀ y, ∑ x, m x * (SWPSampling.counts f x y : ℚ) = (Fintype.card E : ℚ) * m y)
    (v : Q → ℚ) :
    ∑ e, mass m (pull (f e) v) = (Fintype.card E : ℚ) * mass m v := by
  classical
  have hc (x y : Q) : (SWPSampling.counts f x y : ℚ) =
      ∑ e, if f e x = y then (1 : ℚ) else 0 := by
    simp [SWPSampling.counts_apply]
  calc
    _ = ∑ x, ∑ e, m x * v (f e x) := by
      simp only [mass, pull, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, m x * (SWPSampling.counts f x y : ℚ) * v y := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [hc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y e => m x * (if f e x = y then 1 else 0) * v y)]
      simp [mul_ite, ite_mul]
    _ = ∑ y, (∑ x, m x * (SWPSampling.counts f x y : ℚ)) * v y := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp [hstat, mass, Finset.mul_sum, mul_assoc]

theorem runs_agree (f g : Q → Q) (w : List Bool) (q : Q) :
    SWPRank.run (fun x b => if b then g x else f x) w q = SWPCyclic.run f g w q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

end SWPColumns

end

-- SWPRestriction
section

/-! Restrict the two powered letters and their word actions to a sink of the ambient DFA. -/

namespace SWPRestriction

open Function Finset SWPPowering

variable {Q : Type*} [Fintype Q] {A B : Q → Q} {K : Finset Q}

def restrict (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) (x : K) : K := ⟨f x, hf x x.2⟩

theorem closedA (hs : SWPSinks.Sink A B K) : ∀ x ∈ K, A x ∈ K :=
  fun x hx => SWPSinks.sink_closed hs x hx false

theorem closedB (hs : SWPSinks.Sink A B K) : ∀ x ∈ K, B x ∈ K :=
  fun x hx => SWPSinks.sink_closed hs x hx true

def localA (hs : SWPSinks.Sink A B K) : K → K :=
  restrict A (closedA hs)

def localB (hs : SWPSinks.Sink A B K) : K → K :=
  restrict B (closedB hs)

theorem sink_nonempty (hs : SWPSinks.Sink A B K) : Nonempty ↥K := by
  obtain ⟨q, _, rfl⟩ := hs
  exact ⟨q, (SWPSinks.mem_component _ _ _ _).mpr .refl⟩

theorem localA_injective (hs : SWPSinks.Sink A B K) (hi : Injective A) :
    Injective (localA hs) := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

omit [Fintype Q] in
theorem coe_iterate (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) (n : ℕ) (x : K) :
    ((restrict f hf)^[n] x : Q) = f^[n] x :=
  (show Semiconj (Subtype.val : K → Q) (restrict f hf) f from fun _ => rfl).iterate_right n x

omit [Fintype Q] in
theorem minimalPeriod_restrict (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) (x : K) :
    minimalPeriod (restrict f hf) x = minimalPeriod f x.val := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change ((restrict f hf)^[n] x = x) ↔ (f^[n] x.val = x.val)
  rw [← coe_iterate f hf n x]
  exact Subtype.val_injective.eq_iff.symm

theorem localB_recurrent (hs : SWPSinks.Sink A B K) (hrec : ∀ x, B x ∈ periodicPts B) (x : K) :
    localB hs x ∈ periodicPts (localB hs) := by
  apply minimalPeriod_pos_iff_mem_periodicPts.mp
  unfold localB
  rw [minimalPeriod_restrict]
  exact minimalPeriod_pos_of_mem_periodicPts (hrec x)

theorem coe_fold (hs : SWPSinks.Sink A B K) (w : List Bool) (x : K) :
    ((w.foldl (SWPSinks.step (localA hs) (localB hs)) x : K) : Q) = w.foldl (SWPSinks.step A B) x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

theorem sink_connected (hs : SWPSinks.Sink A B K) (x y : K) :
    Relation.ReflTransGen (fun i j => localA hs i = j ∨ localB hs i = j) x y := by
  obtain ⟨w, hw⟩ := SWPSinks.sink_strongly_connected hs x.2 y.2
  have h : w.foldl (SWPSinks.step (localA hs) (localB hs)) x = y :=
    Subtype.ext ((coe_fold hs w x).trans hw)
  exact h ▸ SWPSinks.read_reachable (localA hs) (localB hs) w x

theorem fold_eq_run {X : Type*} (f g : X → X) (w : List Bool) (x : X) :
    w.foldl (SWPSinks.step f g) x = SWPCyclic.run f g w x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih _

variable [DecidableEq Q]

omit [Fintype Q] in
theorem orbitSet_image_val (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) (x : K) :
    (orbitSet (restrict f hf) x).image Subtype.val = orbitSet f x.val := by
  simp only [orbitSet, minimalPeriod_restrict, image_image]
  apply image_congr
  intro i _
  exact coe_iterate f hf _ _

theorem longCycles_card_restrict (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) :
    (longCycles (restrict f hf)).card ≤ (longCycles f).card := by
  apply Finset.card_le_card_of_injOn (Finset.image (Subtype.val : K → Q))
  · intro s hs
    obtain ⟨hmem, hlong⟩ := mem_filter.mp hs
    obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
    rw [orbitSet_image_val]
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨x.val, mem_univ _, rfl⟩, ?_⟩
    simpa only [orbitSet_card, minimalPeriod_restrict] using hlong
  · exact (Finset.image_injective Subtype.val_injective).injOn

theorem cycleLengths_restrict_subset (f : Q → Q) (hf : ∀ x ∈ K, f x ∈ K) :
    cycleLengths (restrict f hf) ⊆ cycleLengths f := by
  intro d hd
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
  obtain ⟨hz, hp⟩ := mem_filter.mp hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  rw [orbitSet_card, minimalPeriod_restrict] at hp ⊢
  exact period_mem_lengths hp

theorem cycleLengths_localA_subset (hs : SWPSinks.Sink A B K) : cycleLengths (localA hs) ⊆ cycleLengths A :=
  cycleLengths_restrict_subset _ _

theorem cycleLengths_localB_subset (hs : SWPSinks.Sink A B K) : cycleLengths (localB hs) ⊆ cycleLengths B :=
  cycleLengths_restrict_subset _ _

theorem longCycles_localA_card_le (hs : SWPSinks.Sink A B K) :
    (longCycles (localA hs)).card ≤ (longCycles A).card := longCycles_card_restrict _ _

theorem longCycles_localB_card_le (hs : SWPSinks.Sink A B K) :
    (longCycles (localB hs)).card ≤ (longCycles B).card := longCycles_card_restrict _ _

theorem period_dvd_product_of_recurrent (f : Q → Q) {x : Q} (hx : x ∈ periodicPts f) :
    minimalPeriod f x ∣ ∏ p ∈ cycleLengths f, p := by
  by_cases h : 1 < minimalPeriod f x
  · exact dvd_prod_of_mem id (period_mem_lengths h)
  · have := minimalPeriod_pos_of_mem_periodicPts hx
    rw [show minimalPeriod f x = 1 by omega]
    exact one_dvd _

theorem localA_period_dvd (hs : SWPSinks.Sink A B K) (hi : Injective A) (x : K) :
    minimalPeriod (localA hs) x ∣ ∏ p ∈ cycleLengths A, p := by
  unfold localA
  rw [minimalPeriod_restrict]
  exact period_dvd_product_of_recurrent A (hi.mem_periodicPts _)

theorem localB_period_dvd (hs : SWPSinks.Sink A B K) (hrec : ∀ x, B x ∈ periodicPts B) (x : K) :
    minimalPeriod (localB hs) (localB hs x) ∣ ∏ p ∈ cycleLengths B, p := by
  unfold localB
  rw [minimalPeriod_restrict]
  exact period_dvd_product_of_recurrent B (hrec _)

structure SinkData (hs : SWPSinks.Sink A B K) : Prop where
  nonempty : Nonempty ↥K
  card_le : Fintype.card ↥K ≤ Fintype.card Q
  injective : Injective (localA hs)
  recurrent : ∀ x, localB hs x ∈ periodicPts (localB hs)
  connected : ∀ x y, Relation.ReflTransGen (fun i j => localA hs i = j ∨ localB hs i = j) x y
  periodsA : ∀ x, minimalPeriod (localA hs) x ∣ ∏ p ∈ cycleLengths A, p
  periodsB : ∀ x, minimalPeriod (localB hs) (localB hs x) ∣ ∏ p ∈ cycleLengths B, p
  lengthsA : cycleLengths (localA hs) ⊆ cycleLengths A
  lengthsB : cycleLengths (localB hs) ⊆ cycleLengths B
  countA : (longCycles (localA hs)).card ≤ (longCycles A).card
  countB : (longCycles (localB hs)).card ≤ (longCycles B).card

theorem sink_data (hs : SWPSinks.Sink A B K) (hinj : Injective A) (hrec : ∀ x, B x ∈ periodicPts B) :
    SinkData hs :=
  ⟨sink_nonempty hs, Fintype.card_le_of_injective Subtype.val Subtype.val_injective,
    localA_injective hs hinj, localB_recurrent hs hrec, sink_connected hs,
    localA_period_dvd hs hinj, localB_period_dvd hs hrec,
    cycleLengths_localA_subset hs, cycleLengths_localB_subset hs,
    longCycles_localA_card_le hs, longCycles_localB_card_le hs⟩

theorem cutoff_sink_data {k s : ℕ} (hQ : Fintype.card Q ≤ k) (hsz : k ≤ (s+1)^2)
    (f g : Q → Q) (hf : Injective f)
    (hs : SWPSinks.Sink (f^[cutoffExponent s]) (g^[cutoffExponent s]) K) :
    SinkData hs ∧ (longCycles (localA hs)).card ≤ k / (s+2) ∧
      (longCycles (localB hs)).card ≤ k / (s+2) := by
  have hrec (x : Q) : (g^[cutoffExponent s]) x ∈ periodicPts (g^[cutoffExponent s]) := by
    have h := (powered_range (show 0 < (s+1)^2 by positivity) (hQ.trans hsz) g).1
    exact h ▸ (show g^[cutoffExponent s] x ∈ Set.range (g^[cutoffExponent s]) from ⟨x, rfl⟩)
  have d := sink_data hs (hf.iterate _) hrec
  exact ⟨d, d.countA.trans (cutoff_longCycles_card hQ hsz f),
    d.countB.trans (cutoff_longCycles_card hQ hsz g)⟩

theorem relative_rank_eq (hs : SWPSinks.Sink A B K) (w : List Bool) :
    (univ.image (SWPCyclic.run (localA hs) (localB hs) w)).card =
    (K.image (SWPRank.run (SWPSinks.step A B) w)).card := by
  let f := SWPCyclic.run (localA hs) (localB hs) w
  have hv : (univ.image f).image Subtype.val = K.image (SWPRank.run (SWPSinks.step A B) w) := by
    ext q
    simp only [mem_image]
    constructor
    · rintro ⟨i, ⟨j, _, rfl⟩, rfl⟩
      refine ⟨j.val, j.2, ?_⟩
      change w.foldl (SWPSinks.step A B) j.val = (f j : Q)
      rw [← coe_fold hs w j, fold_eq_run]
    · rintro ⟨j, hj, rfl⟩
      let j' : K := ⟨j, hj⟩
      refine ⟨f j', ⟨j', mem_univ _, rfl⟩, ?_⟩
      exact (congrArg Subtype.val (fold_eq_run (localA hs) (localB hs) w j')).symm.trans (coe_fold hs w j')
  rw [← hv, card_image_of_injective _ Subtype.val_injective]

theorem minRankOn_of_local (hs : SWPSinks.Sink A B K) (v : List Bool)
    (hm : ∀ u, (univ.image (SWPCyclic.run (localA hs) (localB hs) v)).card ≤
      (univ.image (SWPCyclic.run (localA hs) (localB hs) u)).card) :
    SWPRank.MinRankOn (SWPSinks.step A B) v K := by
  intro w
  rw [← relative_rank_eq hs v, ← relative_rank_eq hs w]
  exact hm w

end SWPRestriction

end

-- SWPHorizon
section

/-!
# Bounded-horizon drift of a finite martingale

Uniform letters may have repeated actions. A transition has probability at
least `p` when at least that fraction of the letters realize it. This retains
the probability of an entire set of letters with the same effect.
-/

namespace SWPHorizon

open scoped BigOperators

variable {X A : Type*} [Fintype A] [Nonempty A]

noncomputable def mean (f : A → ℝ) : ℝ := (∑ a, f a) / (Fintype.card A : ℝ)

private theorem card_pos : 0 < (Fintype.card A : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)

theorem mean_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) card_pos.le

theorem mean_gain {f g : A → ℝ} (s : Finset A) {p d : ℝ} (hd : 0 ≤ d)
    (hs : p * (Fintype.card A : ℝ) ≤ (s.card : ℝ)) (h : ∀ a, f a ≤ g a)
    (hbig : ∀ a ∈ s, f a + d ≤ g a) : mean f + p * d ≤ mean g := by
  have hpart : (s.card : ℝ) * d ≤ ∑ a ∈ s, (g a - f a) := by
    calc
      _ = ∑ _a ∈ s, d := by simp
      _ ≤ _ := Finset.sum_le_sum fun a ha => by linarith [hbig a ha]
  have hfull := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => g a - f a)
    (Finset.subset_univ s) (fun a _ _ => sub_nonneg.mpr (h a))
  have hsum := hpart.trans hfull
  rw [Finset.sum_sub_distrib] at hsum
  dsimp [mean]
  apply (le_div_iff₀ card_pos).mpr
  rw [add_mul, div_mul_cancel₀ _ card_pos.ne']
  linarith [mul_le_mul_of_nonneg_right hs hd]

theorem variance_identity (step : X → A → X) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x) (x : X) :
    mean (fun a => (mass (step x a)) ^ 2) =
      mass x ^ 2 + mean (fun a => (mass (step x a) - mass x) ^ 2) := by
  have hs := (div_eq_iff (card_pos (A := A)).ne').mp (hm x)
  have he (a : A) : (mass (step x a) - mass x) ^ 2 =
      (mass (step x a)) ^ 2 - mass (step x a) * (2 * mass x) + mass x ^ 2 := by ring
  simp only [mean, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

def Frequent (step : X → A → X) (p : ℝ) (x y : X) : Prop :=
  ∃ s : Finset A, p * (Fintype.card A : ℝ) ≤ (s.card : ℝ) ∧
    ∀ a ∈ s, step x a = y

theorem frequent_single (step : X → A → X) (x : X) (a : A) :
    Frequent step (1 / (Fintype.card A : ℝ)) x (step x a) := by
  classical
  refine ⟨{a}, ?_, fun b hb => ?_⟩
  · simp [(card_pos (A := A)).ne']
  · simpa only [Finset.mem_singleton] using congrArg (step x) (Finset.mem_singleton.mp hb)

def Jump (step : X → A → X) (mass : X → ℝ) (p gap : ℝ) (x : X) : Prop :=
  ∃ s : Finset A, p * (Fintype.card A : ℝ) ≤ (s.card : ℝ) ∧
    ∀ a ∈ s, gap ^ 2 ≤ (mass (step x a) - mass x) ^ 2

omit [Nonempty A] in
/-- Different masses with the same positive integer denominator differ by at
least its reciprocal. The squared formulation feeds directly into variance. -/
theorem jump_of_frequent_change (step : X → A → X) (mass : X → ℝ)
    {p : ℝ} {D : ℕ} {x y : X}
    (hx : ∃ j : ℕ, mass x = (j : ℝ) / (D : ℝ))
    (hy : ∃ i : ℕ, mass y = (i : ℝ) / (D : ℝ))
    (hxy : Frequent step p x y) (hne : mass y ≠ mass x) :
    Jump step mass p (1 / (D : ℝ)) x := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hx
  have hij : i ≠ j := by rintro rfl; exact hne (hi.trans hj.symm)
  have hs : 1 ≤ ((i : ℝ) - j) ^ 2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      nlinarith [sq_nonneg ((i : ℝ) - j + 1)]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      nlinarith [sq_nonneg ((i : ℝ) - j - 1)]
  obtain ⟨s, hp, hy⟩ := hxy
  refine ⟨s, hp, fun a ha => ?_⟩
  rw [hy a ha, hi, hj]
  calc
    (1 / (D : ℝ)) ^ 2 = 1 / (D : ℝ) ^ 2 := by ring
    _ ≤ ((i : ℝ) - j) ^ 2 / (D : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

omit [Nonempty A] in
/-- Local denominators may differ across scenarios. Only their common upper
bound enters the uniform drift estimate. -/
theorem jump_of_bounded_denominator (step : X → A → X) (mass : X → ℝ)
    {p bound : ℝ} {D : ℕ} (hD : 0 < D) (hbound : (D : ℝ) ≤ bound) {x y : X}
    (hx : ∃ j : ℕ, mass x = (j : ℝ) / (D : ℝ))
    (hy : ∃ i : ℕ, mass y = (i : ℝ) / (D : ℝ))
    (hxy : Frequent step p x y) (hne : mass y ≠ mass x) :
    Jump step mass p (1 / bound) x := by
  obtain ⟨s, hs, hgap⟩ := jump_of_frequent_change step mass hx hy hxy hne
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hbound' := hD'.trans_le hbound
  have hle := one_div_le_one_div_of_le hD' hbound
  refine ⟨s, hs, fun a ha => ?_⟩
  exact (pow_le_pow_left₀ (by positivity) hle 2).trans (hgap a ha)

/-- At most `n` steps reach a target, each with transition probability at least `p`. -/
def Reaches (hop : X → X → Prop) (target : X → Prop) : ℕ → X → Prop
  | 0, x => target x
  | n + 1, x => target x ∨ ∃ y, hop x y ∧ Reaches hop target n y

theorem reaches_of_word {B : Type*} (hop : X → X → Prop) (target : X → Prop)
    (next : X → B → X) (w : List B) (x : X) (H : ℕ) (hlen : w.length ≤ H)
    (hgood : ∀ b ∈ w, ∀ y, hop y (next y b)) (hend : target (w.foldl next x)) :
    Reaches hop target H x := by
  induction w generalizing x H with
  | nil => cases H <;> first | exact hend | exact Or.inl hend
  | cons b w ih =>
    cases H with
    | zero => simp at hlen
    | succ H =>
      refine Or.inr ⟨next x b, hgood b (by simp) x, ?_⟩
      exact ih _ H (by simpa using hlen) (fun d hd => hgood d (by simp [hd])) hend

noncomputable def expected (step : X → A → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0, x => f x
  | n + 1, x => mean (fun a => expected step f n (step x a))

theorem subharmonic_sq (step : X → A → X) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x) (x : X) :
    mass x ^ 2 ≤ mean (fun a => mass (step x a) ^ 2) := by
  rw [variance_identity step mass hm x]
  have h : 0 ≤ mean (fun a => (mass (step x a) - mass x) ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) card_pos.le
  linarith

theorem expected_mono_time (step : X → A → X) (f : X → ℝ)
    (hf : ∀ x, f x ≤ mean (fun a => f (step x a))) (x : X) :
    Monotone (fun n => expected step f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact mean_mono (fun a => ih (step x a))

theorem jump_drift (step : X → A → X) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x) {x : X} {p gap : ℝ}
    (hj : Jump step mass p gap x) :
    mass x ^ 2 + p * gap ^ 2 ≤ mean (fun a => mass (step x a) ^ 2) := by
  obtain ⟨s, hs, hgap⟩ := hj
  have h := mean_gain (f := fun _ : A => 0)
    (g := fun a => (mass (step x a) - mass x) ^ 2) s (sq_nonneg gap) hs
    (fun _ => sq_nonneg _) (fun a ha => by simpa using hgap a ha)
  have hzero : mean (fun _ : A => (0 : ℝ)) = 0 := by simp [mean]
  rw [hzero, zero_add] at h
  rw [variance_identity step mass hm x]
  linarith

/-- After a path of length at most `H` to a jump, the next `H+1` steps
increase the mean square by at least `p^(H+1) * gap^2`. -/
theorem expected_drift (step : X → A → X) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x) {p gap : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (H : ℕ) (x : X)
    (hr : Reaches (Frequent step p) (Jump step mass p gap) H x) :
    mass x ^ 2 + p ^ (H + 1) * gap ^ 2 ≤
      expected step (fun y => mass y ^ 2) (H + 1) x := by
  let F := fun y => mass y ^ 2
  have hF (y : X) := expected_mono_time step F (subharmonic_sq step mass hm) y
  induction H generalizing x with
  | zero => simpa [expected] using jump_drift step mass hm hr
  | succ n ih =>
    rcases hr with hnow | ⟨y, ⟨s, hs, hsy⟩, hy⟩
    · have hw : p ^ (n + 1 + 1) ≤ p := by
        simpa using (pow_le_pow_of_le_one hp hp' (show 1 ≤ n + 1 + 1 by omega))
      have hnow' : mass x ^ 2 + p * gap ^ 2 ≤ expected step F 1 x :=
        jump_drift step mass hm hnow
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (sq_nonneg gap))).trans
        (hnow'.trans (hF x (show 1 ≤ n + 1 + 1 by omega)))
    · have hgain := mean_gain (f := fun a => F (step x a))
        (g := fun a => expected step F (n + 1) (step x a)) s
        (mul_nonneg (pow_nonneg hp _) (sq_nonneg gap)) hs
        (fun a => hF (step x a) (Nat.zero_le (n + 1))) (fun a ha => by
          rw [hsy a ha]; exact ih y hy)
      have hbase := subharmonic_sq step mass hm x
      change F x + p ^ (n + 1 + 1) * gap ^ 2 ≤
        mean (fun a => expected step F (n + 1) (step x a))
      calc
        _ = F x + p * (p ^ (n + 1) * gap ^ 2) := by rw [pow_succ p (n + 1)]; ring
        _ ≤ _ := by linarith

/-- Read a horizon of indexed letters in increasing index order. -/
def run (step : X → A → X) : {n : ℕ} → X → (Fin n → A) → X
  | 0, x, _ => x
  | n + 1, x, w => run step (n := n) (step x (w 0)) (fun i => w i.succ)

theorem sum_run (step : X → A → X) (F : X → ℝ) (n : ℕ) (x : X) :
    ∑ w : Fin n → A, F (run step x w) =
      (Fintype.card (Fin n → A) : ℝ) * expected step F n x := by
  classical
  induction n generalizing x with
  | zero => simp [run, expected]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => A)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hr (a : A) (v : Fin n → A) :
        run step x (e (a, v)) = run step (step x a) v := by
      change run step (step x (Fin.cons (α := fun _ : Fin (n + 1) => A) a v 0))
        (fun i => Fin.cons (α := fun _ : Fin (n + 1) => A) a v i.succ) = _
      simp
    simp_rw [hr, ih]
    rw [← Finset.mul_sum]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, expected, mean, pow_succ]
    field_simp
    push_cast
    ring

/-- This is the finite-sum hypothesis used by the common-word drift lemma. -/
theorem horizon_drift (step : X → A → X) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x) {p gap : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (H : ℕ) (x : X)
    (hr : Reaches (Frequent step p) (Jump step mass p gap) H x) :
    (Fintype.card (Fin (H + 1) → A) : ℝ) * (mass x ^ 2 + p ^ (H + 1) * gap ^ 2)
      ≤ ∑ w : Fin (H + 1) → A, mass (run step x w) ^ 2 := by
  rw [sum_run step (fun y => mass y ^ 2)]
  exact mul_le_mul_of_nonneg_left (expected_drift step mass hm hp hp' H x hr)
    (Nat.cast_nonneg _)

omit [Fintype A] [Nonempty A] in
theorem foldl_ofFn (step : X → A → X) (n : ℕ) (x : X) (w : Fin n → A) :
    (List.ofFn w).foldl step x = run step x w := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [List.ofFn_succ]; exact ih _ _

omit [Fintype A] [Nonempty A] in
theorem flatten_horizons (step : X → A → X) {m : ℕ} (ws : List (Fin m → A)) (x : X) :
    (ws.flatMap List.ofFn).length = ws.length * m ∧
    (ws.flatMap List.ofFn).foldl step x = ws.foldl (fun z w => run step z w) x := by
  induction ws generalizing x with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hsize, hrun⟩ := ih (run step x w)
    simp [List.foldl_append, foldl_ofFn, hsize, hrun, Nat.add_mul, Nat.add_comm]

omit [Fintype A] [Nonempty A] in
theorem run_closed (step : X → A → X) (good : X → Prop)
    (hab : ∀ x, good x → ∀ a, good (step x a)) (n : ℕ) (x : X) (hx : good x)
    (w : Fin n → A) : good (run step x w) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih _ (hab x hx (w 0)) _

/-- One ordinary letter word works for every indexed scenario. Its length
includes all letters in each horizon. -/
theorem common_word {I : Type*} [Fintype I] [Nonempty I]
    (step : X → A → X) (good : X → Prop) (mass : X → ℝ)
    (hm : ∀ x, mean (fun a => mass (step x a)) = mass x)
    (hmass : ∀ x, 0 ≤ mass x ∧ mass x ≤ 1)
    (hab : ∀ x, good x → ∀ a, good (step x a))
    {p gap : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hg : 0 < gap) (hg' : gap ≤ 1)
    (H : ℕ) (hr : ∀ x, ¬ good x → Reaches (Frequent step p) (Jump step mass p gap) H x)
    (xs : I → X) :
    ∃ w : List A, w.length =
        (⌈2 * Real.log (2 * (Fintype.card I : ℝ)) / (p ^ (H + 1) * gap ^ 2)⌉₊ + 1) *
          (H + 1) ∧ ∀ i, good (w.foldl step (xs i)) := by
  classical
  let R := fun (x : X) (w : Fin (H + 1) → A) => run step x w
  let η := p ^ (H + 1) * gap ^ 2
  have hη : 0 < η := mul_pos (pow_pos hp _) (sq_pos_of_pos hg)
  have hη' : η ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul (pow_le_one₀ hp.le hp')
        (pow_le_one₀ hg.le hg') (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  obtain ⟨ws, hlen, hall⟩ := SWPDrift.common_word_log_length R good
    (fun x => mass x ^ 2) η hη hη' (fun x => ⟨sq_nonneg _, pow_le_one₀ (hmass x).1 (hmass x).2⟩)
    (fun x hx w => run_closed step good hab _ x hx w)
    (fun x hx => horizon_drift step mass hm hp.le hp' H x (hr x hx)) xs
  refine ⟨ws.flatMap List.ofFn, ?_, ?_⟩
  · rw [(flatten_horizons step ws (xs (Classical.arbitrary I))).1, hlen]
  · intro i
    rw [(flatten_horizons step ws (xs i)).2]
    exact hall i

end SWPHorizon

end

-- SWPCommonColumns
section

namespace SWPCommonColumns
open SWPMassSpace SWPEscape SWPHorizon Module

variable {V X α : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [Fintype α] [Nonempty α]

/-- Convert the short algebraic escape to a path of individual sampled blocks. -/
theorem frequent_escape (A B : V →ₗ[ℚ] V) (μ : V →ₗ[ℚ] ℚ) {m H D : ℕ} (hm : 0 < m)
    (P : Finset ℕ) (hA : A^(∏ p ∈ P,p) = 1) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p-1)
    (hH : finrank ℚ V / m + 1 ≤ H) (I J : Set ℕ)
    (hrA : ∀ a : ℕ, ∃ i ∈ I, A^a = A^i) (hrB : ∀ b ≥ 1, ∃ j ∈ J, B^b = B^j)
    (hμ : ∀ z, μ (A z) = μ z) (column : X → V) (advance : X → α → X)
    (letter : ℕ × ℕ → α) (hletter : ∀ x e, e.1 ∈ I → e.2 ∈ J →
      column (advance x (letter e)) = step A B (column x) e)
    (Dmax : ℝ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
    (hintegral : ∀ x, ∃ n : ℕ, (μ (column x) : ℝ) = n / (D : ℝ))
    (x : X) (hbad : ¬ Good A B μ (column x)) :
    Reaches (Frequent advance (1 / (Fintype.card α : ℝ)))
      (Jump advance (fun y => (μ (column y) : ℝ)) (1 / (Fintype.card α : ℝ)) (1/Dmax)) H x := by
  obtain ⟨w,hw,hs,i,hi,j,hj,hchange⟩ :=
    escape_to_change hm A B P hA hp I J hrA hrB μ hμ _ hbad
  let next := fun (x : X) e => advance x (letter e)
  have hmap (ws : List (ℕ × ℕ)) (hws : ∀ e ∈ ws, e.1 ∈ I ∧ e.2 ∈ J) (z : X) :
      column (ws.foldl next z) = ws.foldl (step A B) (column z) := by
    induction ws generalizing z with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨he1,he2⟩ := hws e (by simp)
      simp only [List.foldl_cons]
      rw [ih (fun e he => hws e (by simp [he]))]
      exact congrArg (es.foldl (step A B)) (hletter z e he1 he2)
  apply reaches_of_word _ _ next w x H (hw.trans hH)
      (fun e _ y => frequent_single advance y (letter e))
  let z := w.foldl next x
  let l := letter (i,j)
  apply jump_of_bounded_denominator advance _ hD hDmax (hintegral z) (hintegral (advance z l))
    (frequent_single _ _ _)
  intro he
  apply hchange
  have heq : μ (column (advance z l)) = μ (column z) := by exact_mod_cast he
  rw [hletter z (i,j) hi hj, hmap w hs x] at heq
  exact heq

section Many
variable {ι : Type*} [Fintype ι] [Nonempty ι] {Y : ι → Type*}

def across (f : ∀ i, Y i → α → Y i) (x : Sigma Y) (a : α) : Sigma Y :=
  ⟨x.1,f x.1 x.2 a⟩

omit [Fintype α] [Nonempty α] [Fintype ι] [Nonempty ι] in
theorem across_run (f : ∀ i, Y i → α → Y i) (i : ι) (x : Y i) (w : List α) :
    w.foldl (across f) ⟨i,x⟩ = ⟨i,w.foldl (f i) x⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

omit [Nonempty α] [Fintype ι] [Nonempty ι] in
private theorem across_reaches (f : ∀ i, Y i → α → Y i) (mass : ∀ i, Y i → ℝ)
    (i : ι) (x : Y i) (H : ℕ) (p g : ℝ)
    (hr : Reaches (Frequent (f i) p) (Jump (f i) (mass i) p g) H x) :
    Reaches (Frequent (across f) p)
      (Jump (across f) (fun z => mass z.1 z.2) p g) H ⟨i,x⟩ := by
  have hj {z : Y i} (hz : Jump (f i) (mass i) p g z) :
      Jump (across f) (fun z => mass z.1 z.2) p g ⟨i,z⟩ := by
    obtain ⟨s,hs,h⟩ := hz
    exact ⟨s,hs,h⟩
  induction H generalizing x with
  | zero => exact hj hr
  | succ H ih =>
    rcases hr with h | ⟨y,⟨s,hs,h⟩,hy⟩
    · exact Or.inl (hj h)
    · exact Or.inr ⟨⟨i,y⟩,⟨s,hs, fun a ha => congrArg (Sigma.mk i) (h a ha)⟩,ih y hy⟩

theorem simultaneous (f : ∀ i, Y i → α → Y i) (good : ∀ i, Y i → Prop) (mass : ∀ i, Y i → ℝ)
    (hm : ∀ i x, mean (fun a => mass i (f i x a)) = mass i x)
    (hmass : ∀ i x, 0 ≤ mass i x ∧ mass i x ≤ 1)
    (hab : ∀ i x, good i x → ∀ a, good i (f i x a))
    {p g : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hg : 0 < g) (hg' : g ≤ 1)
    (H : ℕ) (hr : ∀ i x, ¬ good i x → Reaches (Frequent (f i) p) (Jump (f i) (mass i) p g) H x)
    (xs : ∀ i, Y i) : ∃ w : List α, w.length =
        (⌈2 * Real.log (2 * (Fintype.card ι : ℝ)) / (p ^ (H+1)*g^2)⌉₊+1)*(H+1) ∧
        ∀ i, good i (w.foldl (f i) (xs i)) := by
  obtain ⟨w,hlen,hw⟩ := common_word (across f) (fun z => good z.1 z.2) (fun z => mass z.1 z.2)
    (fun z => hm z.1 z.2) (fun z => hmass z.1 z.2) (fun z => hab z.1 z.2)
    hp hp' hg hg' H (fun z hz => across_reaches f mass z.1 z.2 H p g (hr _ _ hz))
    (fun i => ⟨i,xs i⟩)
  refine ⟨w,hlen,?_⟩
  intro i
  have hi := hw i
  change (fun z : Sigma Y => good z.1 z.2) (w.foldl (across f) ⟨i,xs i⟩) at hi
  rw [across_run] at hi
  exact hi
end Many
end SWPCommonColumns

end

-- SWPSinkColumns
section

namespace SWPSinkColumns

open Finset Function SWPSampling SWPColumns SWPMassSpace SWPHorizon SWPPowering

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def advance (A B : Q → Q) {lA lB : ℕ} (s : Finset Q) (p : Block lA lB) : Finset Q :=
  univ.filter fun q => blockAction A B lA lB p q ∈ s

def GoodSet (A B : Q → Q) (w : Q → ℚ) (s : Finset Q) : Prop :=
  Good (pull A) (pull B) (mass w) (indicator s)

def massR (w : Q → ℚ) (s : Finset Q) : ℝ := (mass w (indicator s) : ℝ)

structure Certificate (A B : Q → Q) (lA lB H : ℕ) (Dmax : ℝ) where
  weights : Q → ℚ
  positive : ∀ x, 0 < weights x
  normalized : ∑ x, weights x = 1
  invariant : ∀ v, mass weights (pull A v) = mass weights v
  harmonic : ∀ s, mean (fun p : Block lA lB => massR weights (advance A B s p)) = massR weights s
  bounded : ∀ s, 0 ≤ massR weights s ∧ massR weights s ≤ 1
  absorbing : ∀ s, GoodSet A B weights s → ∀ p : Block lA lB, GoodSet A B weights (advance A B s p)
  reaches : ∀ s, ¬ GoodSet A B weights s →
    Reaches (Frequent (advance A B (lA := lA) (lB := lB)) (1 / (Fintype.card (Block lA lB) : ℝ)))
      (Jump (advance A B (lA := lA) (lB := lB)) (massR weights)
        (1 / (Fintype.card (Block lA lB) : ℝ)) (1/Dmax)) H s

omit [DecidableEq Q] in
theorem invariant_of_pointwise {A : Q → Q} (hinj : Injective A) (w : Q → ℚ)
    (hw : ∀ x, w (A x) = w x) (v : Q → ℚ) : mass w (pull A v) = mass w v := by
  let e := Equiv.ofBijective A ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  change (∑ x, w x * v (A x)) = ∑ x, w x * v x
  calc
    _ = ∑ x, w (e x) * v (e x) := sum_congr rfl (fun x _ => by rw [show e x = A x from rfl, hw])
    _ = _ := e.sum_comp (fun x => w x * v x)

theorem column_advance (A B : Q → Q) {lA lB : ℕ} (s : Finset Q) (p : Block lA lB) :
    indicator (advance A B s p) = pull (blockAction A B lA lB p) (indicator s) :=
  (pull_indicator _ _).symm

omit [Fintype Q] [DecidableEq Q] in
private theorem pull_representatives (A B : Q → Q) {lA lB : ℕ} (ha : 0 < lA) (hb : 0 < lB)
    (hdA : ∀ x, minimalPeriod A x ∣ lA) (hdB : ∀ x, minimalPeriod B (B x) ∣ lB) :
    (∀ a : ℕ, ∃ i ∈ Set.Iio lA, (pull A)^a = (pull A)^i) ∧
    (∀ b ≥ 1, ∃ j ∈ Set.Icc 1 lB, (pull B)^b = (pull B)^j) := by
  constructor
  · intro a
    refine ⟨a % lA, Nat.mod_lt _ ha, ?_⟩
    simp only [pull_pow]
    congr 1
    funext x
    exact ((isPeriodicPt_iff_minimalPeriod_dvd.mpr (hdA x)).iterate_mod_apply a).symm
  · intro b hb1
    refine ⟨(b-1) % lB + 1, ⟨by omega, Nat.mod_lt _ hb⟩, ?_⟩
    simp only [pull_pow]
    congr 1
    funext x
    nth_rw 1 [show b = (b-1)+1 by omega]
    simp only [iterate_succ_apply]
    exact ((isPeriodicPt_iff_minimalPeriod_dvd.mpr (hdB x)).iterate_mod_apply (b-1)).symm

private def sampledLetter {lA lB : ℕ} (ha : 0 < lA) (hb : 0 < lB) (e : ℕ × ℕ) :
    Block lA lB :=
  ((⟨0, ha⟩, ⟨(e.2-1) % lB, Nat.mod_lt _ hb⟩), ⟨e.1 % lA, Nat.mod_lt _ ha⟩)

private theorem sampledLetter_step (A B : Q → Q) {lA lB : ℕ} (ha : 0 < lA) (hb : 0 < lB)
    (s : Finset Q) (e : ℕ × ℕ) (hi : e.1 ∈ Set.Iio lA) (hj : e.2 ∈ Set.Icc 1 lB) :
    indicator (advance A B s (sampledLetter ha hb e)) =
      SWPEscape.step (pull A) (pull B) (indicator s) e := by
  rw [column_advance]
  funext x
  rw [step_apply]
  change indicator s (A^[e.1 % lA] (B^[(e.2-1) % lB] (B x))) = _
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by have := hj.2; have := hj.1; omega)]
  have hh : B^[e.2] x = B^[e.2-1] (B x) := by
    nth_rw 1 [show e.2 = e.2-1+1 by have := hj.1; omega]
    rfl
  rw [hh]

omit [DecidableEq Q] in
private theorem good_powers {A B : Q → Q} {w : Q → ℚ} {v : Q → ℚ}
    (hg : Good (pull A) (pull B) (mass w) v) (n : ℕ) :
    Good (pull A) (pull B) (mass w) (((pull A)^n) v) ∧
    Good (pull A) (pull B) (mass w) (((pull B)^n) v) := by
  induction n with
  | zero => simpa using And.intro hg hg
  | succ n ih =>
    simpa [pow_succ', Module.End.mul_apply] using And.intro (good_A ih.1) (good_B ih.2).1

theorem absorbing (A B : Q → Q) (w : Q → ℚ) (s : Finset Q) (hg : GoodSet A B w s)
    {lA lB : ℕ} (p : Block lA lB) : GoodSet A B w (advance A B s p) := by
  unfold GoodSet
  rw [column_advance]
  have h1 := (good_powers (v := indicator s) hg p.2.val).1
  have h2 := (good_powers h1 (p.1.2.val + 1)).2
  have h3 := (good_powers h2 p.1.1.val).1
  rw [show pull (blockAction A B lA lB p) (indicator s) =
    (pull A ^ p.1.1.val) ((pull B ^ (p.1.2.val + 1)) ((pull A ^ p.2.val) (indicator s))) by
    simp only [pull_pow]
    funext x
    rfl]
  exact h3

theorem indicator_reaches (A B : Q → Q) (hinj : Injective A) (w : Q → ℚ)
    (hμ : ∀ v, mass w (pull A v) = mass w v) {m H D lA lB : ℕ}
    (hm : 0 < m) (ha : 0 < lA) (hb : 0 < lB)
    (hp : ∀ p ∈ cycleLengths A, p.Prime ∧ m ≤ p-1)
    (hH : Fintype.card Q / m + 1 ≤ H)
    (hdA : ∀ x, minimalPeriod A x ∣ lA) (hdB : ∀ x, minimalPeriod B (B x) ∣ lB)
    (Dmax : ℝ) (hD : 0 < D) (hbound : (D : ℝ) ≤ Dmax)
    (hintegral : ∀ s, ∃ n : ℕ, massR w s = n / (D : ℝ))
    (s : Finset Q) (hbad : ¬ GoodSet A B w s) :
    Reaches (Frequent (advance A B (lA := lA) (lB := lB)) (1 / (Fintype.card (Block lA lB) : ℝ)))
      (Jump (advance A B (lA := lA) (lB := lB)) (massR w)
        (1 / (Fintype.card (Block lA lB) : ℝ)) (1/Dmax)) H s := by
  let _ : Nonempty (Block lA lB) := ⟨sampledLetter ha hb (0,1)⟩
  obtain ⟨hrA,hrB⟩ := pull_representatives A B ha hb hdA hdB
  exact SWPCommonColumns.frequent_escape (pull A) (pull B) (mass w) hm (cycleLengths A)
    (pull_order hinj) hp (by simpa using hH) (Set.Iio lA) (Set.Icc 1 lB)
    hrA hrB hμ indicator (advance A B) (sampledLetter ha hb) (sampledLetter_step A B ha hb)
    Dmax hD hbound hintegral s hbad

theorem harmonic_of_counts (A B : Q → Q) {lA lB : ℕ} (ha : 0 < lA) (hb : 0 < lB)
    (w : Q → ℚ) (hstat : ∀ y, ∑ x, w x * (counts (blockAction A B lA lB) x y : ℚ) =
      (Fintype.card (Block lA lB) : ℚ) * w y) (s : Finset Q) :
    mean (fun p : Block lA lB => massR w (advance A B s p)) = massR w s := by
  have hpos : (0 : ℝ) < Fintype.card (Block lA lB) := by
    rw [block_card]; exact_mod_cast Nat.mul_pos (Nat.mul_pos ha hb) ha
  unfold mean
  apply (div_eq_iff hpos.ne').mpr
  unfold massR
  simp only [column_advance]
  rw [mul_comm]
  exact_mod_cast sum_sample_pull w (blockAction A B lA lB) hstat (indicator s)

private theorem of_weights (A B : Q → Q) (hinj : Injective A)
    {m H lA lB D : ℕ} (hm : 0 < m) (ha : 0 < lA) (hb : 0 < lB)
    (hp : ∀ p ∈ cycleLengths A, p.Prime ∧ m ≤ p-1)
    (hH : Fintype.card Q / m + 1 ≤ H)
    (hdA : ∀ x, minimalPeriod A x ∣ lA) (hdB : ∀ x, minimalPeriod B (B x) ∣ lB)
    (Dmax : ℝ) (hD : 0 < D) (hbound : (D : ℝ) ≤ Dmax)
    (w : Q → ℚ) (hpos : ∀ x, 0 < w x) (hnorm : ∑ x, w x = 1)
    (hinv : ∀ x, w (A x) = w x)
    (hstat : ∀ y, ∑ x, w x * (counts (blockAction A B lA lB) x y : ℚ) =
      (Fintype.card (Block lA lB) : ℚ) * w y)
    (hint : ∀ x, ∃ z : ℤ, (D : ℚ) * w x = z) : Nonempty (Certificate A B lA lB H Dmax) := by
  have hμ := invariant_of_pointwise hinj w hinv
  refine ⟨⟨w, hpos, hnorm, hμ, harmonic_of_counts A B ha hb w hstat, ?_,
    fun s hg p => absorbing A B w s hg p,
    indicator_reaches A B hinj w hμ hm ha hb hp hH hdA hdB Dmax hD hbound ?_⟩⟩
  · intro s
    unfold massR
    constructor
    · exact_mod_cast mass_indicator_nonneg w (fun x => (hpos x).le) s
    · exact_mod_cast mass_indicator_le_one w (fun x => (hpos x).le) hnorm s
  · intro s
    obtain ⟨j, hj⟩ := mass_indicator_numerator w (fun x => (hpos x).le) D hD hint s
    exact ⟨j, by simpa [massR] using congrArg (fun q : ℚ => (q : ℝ)) hj⟩

def denominatorBudget (n lA lB t : ℕ) : ℕ := t.factorial * (lA*lB*lA+1)^t * n^t

/-- A certificate on any strongly connected nonempty powered pair, with ambient
periods allowed in the samples. Singleton sinks use denominator one. -/
theorem of_sink [Nonempty Q] (A B : Q → Q) (hinj : Injective A)
    (hrec : ∀ x, B x ∈ periodicPts B)
    (hconn : ∀ x y, Relation.ReflTransGen (fun i j => A i = j ∨ B i = j) x y)
    {m H lA lB : ℕ} (hm : 0 < m) (ha : 0 < lA) (hb : 0 < lB)
    (hp : ∀ p ∈ cycleLengths A, p.Prime ∧ m ≤ p-1)
    (hH : Fintype.card Q / m + 1 ≤ H)
    (hdA : ∀ x, minimalPeriod A x ∣ lA) (hdB : ∀ x, minimalPeriod B (B x) ∣ lB)
    (Dmax : ℝ) (hone : 1 ≤ Dmax)
    (hbound : (denominatorBudget (Fintype.card Q) lA lB
      ((longCycles A).card + (longCycles B).card) : ℝ) ≤ Dmax) :
    Nonempty (Certificate A B lA lB H Dmax) := by
  classical
  rcases subsingleton_or_nontrivial Q with hsub | hnon
  · let _ := hsub
    let _ : Unique Q := uniqueOfSubsingleton (Classical.choice ‹Nonempty Q›)
    apply of_weights A B hinj hm ha hb hp hH hdA hdB Dmax (D := 1) (by decide)
      (by simpa using hone) (fun _ => 1) (fun _ => by norm_num) (by simp) (fun _ => rfl)
    · intro y
      simp [counts_apply, Subsingleton.elim (blockAction A B lA lB _ _) y]
    · intro x
      exact ⟨1, by norm_num⟩
  · let _ := hnon
    obtain ⟨w, hpos, hnorm, hinv, hstat, D, hD, hDb, hint⟩ :=
      SWPQuotient.sink_denominator A B hinj hrec hconn lA lB ha hb hdA hdB
    apply of_weights A B hinj hm ha hb hp hH hdA hdB Dmax hD
      (le_trans (by exact_mod_cast hDb) hbound) w hpos hnorm hinv _ hint
    intro y
    rw [block_counts A B lA lB (fun x => minimalPeriod_pos_of_mem_periodicPts
      (hinj.mem_periodicPts x)) (fun x => minimalPeriod_pos_of_mem_periodicPts (hrec x))
      hdA hdB, block_card]
    exact hstat y

end SWPSinkColumns

end

-- SWPBaseCertificate
section

/-! A certificate for a sink of any labelled transition pair in a prescribed period class. -/

namespace SWPBaseCertificate

open SWPExperiment SWPRestriction SWPPowering SWPBudget

theorem make {j s c d k : ℕ} (i : Base j s c d) (hk : 0 < k) (hj : j ≤ k)
    (hks : k ≤ (s+1)^2) (hc : 0 < c) (hd : 0 < d) (hcY : c ≤ Y k s) (hdY : d ≤ Y k s) :
    Nonempty (SWPSinkColumns.Certificate (localA i.property.2.2) (localB i.property.2.2)
      c d (H k s) (D k s : ℝ)) := by
  let hs := i.property.2.2
  have hcard : Fintype.card (Fin j) ≤ k := by simpa using hj
  obtain ⟨data, htA, htB⟩ := cutoff_sink_data hcard hks (⇑i.val.1) i.val.2.1 i.val.1.injective hs
  let _ := data.nonempty
  have hlocal : Fintype.card ↥i.val.2.2 ≤ k := data.card_le.trans hcard
  have ht : (longCycles (localA hs)).card + (longCycles (localB hs)).card ≤ 2 * t k s := by
    simpa only [t, two_mul] using Nat.add_le_add htA htB
  have hp : ∀ p ∈ cycleLengths (localA hs), p.Prime ∧ s + 1 ≤ p - 1 := by
    intro p h
    obtain ⟨hp, hlarge⟩ := cutoff_prime hcard hks (⇑i.val.1) (data.lengthsA h)
    exact ⟨hp, by omega⟩
  have hA : ∀ x, Function.minimalPeriod (localA hs) x ∣ c := by
    intro x
    exact (congrArg (fun n => Function.minimalPeriod (localA hs) x ∣ n) i.property.1).mpr (data.periodsA x)
  have hB : ∀ x, Function.minimalPeriod (localB hs) (localB hs x) ∣ d := by
    intro x
    exact (congrArg (fun n => Function.minimalPeriod (localB hs) (localB hs x) ∣ n) i.property.2.1).mpr
      (data.periodsB x)
  have hsize : c*d*c ≤ (Y k s)^3 := by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul hcY hdY) hcY
  have hpos : 0 < D k s := by
    dsimp [D]
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos hk)
  apply SWPSinkColumns.of_sink (localA hs) (localB hs) data.injective data.recurrent data.connected
    (Nat.succ_pos s) hc hd hp (Nat.succ_le_succ (Nat.div_le_div_right hlocal)) hA hB _
  · exact_mod_cast hpos
  · exact_mod_cast (show SWPSinkColumns.denominatorBudget (Fintype.card ↥i.val.2.2) c d
          ((longCycles (localA hs)).card + (longCycles (localB hs)).card) ≤ D k s by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul (Nat.factorial_le ht)
          ((Nat.pow_le_pow_left (Nat.succ_le_succ hsize) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ht))
      · exact (Nat.pow_le_pow_left hlocal _).trans (Nat.pow_le_pow_right hk ht))

end SWPBaseCertificate

end

-- SWPBlockWord
section

/-! A chronological sequence of inverse-image operations evaluates the
binary blocks in reverse chronological order on partition states. -/

namespace SWPBlockWord

open Finset SWPSampling SWPColumns SWPCyclic

variable {Q : Type*} {c d : ℕ}

def word (w : List (Block c d)) : List Bool := w.reverse.flatMap blockWord

theorem word_cons (b : Block c d) (w : List (Block c d)) :
    word (b :: w) = word w ++ blockWord b := by simp [word]

theorem word_length (w : List (Block c d)) :
    (word w).length ≤ w.length * (2*c+d) := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    rw [word_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add ih (blockWord_length b)

def advance [Fintype Q] [DecidableEq Q] (A B : Q → Q)
    (s : Finset Q) (b : Block c d) : Finset Q :=
  univ.filter fun x => blockAction A B c d b x ∈ s

theorem run_block (A B : Q → Q) (b : Block c d) (x : Q) :
    run A B (blockWord b) x = blockAction A B c d b x := by
  classical
  rw [← runs_agree]
  exact blockWord_action A B b x

/-- Membership in the eventual inverse image reads the reversal of the
sample sequence, preserving the forward order inside every block. -/
theorem reversed_run [Fintype Q] [DecidableEq Q] (A B : Q → Q)
    (w : List (Block c d)) (s : Finset Q) (q : Q) :
    q ∈ w.foldl (advance A B) s ↔ run A B (word w) q ∈ s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons, ih, word_cons, run_append, run_block]
    simp [advance]

theorem fold_advance [Fintype Q] [DecidableEq Q] (A B : Q → Q)
    (w : List (Block c d)) (s : Finset Q) :
    indicator (w.foldl (advance A B) s) = pull (run A B (word w)) (indicator s) := by
  funext q
  simp [indicator, pull, reversed_run]

theorem minimum_rank [Fintype Q] [DecidableEq Q] (A B : Q → Q)
    (m : Q → ℚ) (hm : ∀ x, 0 < m x) (ha : ∀ v, mass m (pull A v) = mass m v)
    (w : List (Block c d))
    (hgood : ∀ y, SWPMassSpace.Good (pull A) (pull B) (mass m)
      (indicator (w.foldl (advance A B) {y}))) (u : List Bool) :
    (univ.image (run A B (word w))).card ≤ (univ.image (run A B u)).card := by
  apply minimum_rank_of_good A B m hm ha _ _ u
  intro y
  rw [← fold_advance]
  exact hgood y

end SWPBlockWord

end

-- SWPPerType
section

namespace SWPPerType
open SWPExperiment SWPSampling SWPMacroAssembly SWPRestriction SWPSinkColumns

theorem perType (k s j c d : ℕ) (hk : 0<k) (hj : j≤k) (hks : k≤(s+1)^2)
    (hc : 0<c) (hd : 0<d) (hcY : c ≤ SWPBudget.Y k s) (hdY : d ≤ SWPBudget.Y k s) :
    PerType k s j c d (SWPBudget.M k s) := by
  classical
  let _ : Nonempty (Block c d) := ⟨(⟨0,hc⟩,⟨0,hd⟩),⟨0,hc⟩⟩
  let I := Point j s c d
  let W (i : Base j s c d) := Classical.choice (SWPBaseCertificate.make i hk hj hks hc hd hcY hdY)
  let F (i : I) := localA i.1.property.2.2
  let G (i : I) := localB i.1.property.2.2
  let T (i : I) := advance (F i) (G i) (lA := c) (lB := d)
  let good (i : I) := GoodSet (F i) (G i) (W i.1).weights
  let mass (i : I) := massR (W i.1).weights
  have hD := SWPBudget.D_pos hk s
  by_cases hI : Nonempty I
  · let _ := hI
    have hcard : 1 ≤ (Fintype.card (Block c d) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hbound : 1 ≤ (SWPBudget.D k s : ℝ) := by exact_mod_cast hD
    obtain ⟨b,hlen,hb⟩ := SWPCommonColumns.simultaneous T good mass
      (fun i => (W i.1).harmonic) (fun i => (W i.1).bounded) (fun i => (W i.1).absorbing)
      (p := 1/(Fintype.card (Block c d) : ℝ)) (g := 1/(SWPBudget.D k s:ℝ))
      (by positivity) (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hcard)
      (by positivity) (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hbound)
      (SWPBudget.H k s) (fun i => (W i.1).reaches) (fun i : I => {i.2})
    refine ⟨SWPBlockWord.word b, (SWPBlockWord.word_length b).trans
      (sampled_length_le hj hc hd hcY hdY hD b hlen),?_⟩
    intro f g hc' hd' K hK
    let z : Base j s c d := ⟨(f,g,K),hc',hd',hK⟩
    apply minRankOn_of_local hK
    apply SWPBlockWord.minimum_rank _ _ (W z).weights (W z).positive (W z).invariant
    intro y
    exact hb (⟨z,y⟩ : I)
  · refine ⟨[],by simp,?_⟩
    intro f g hc' hd' K hK
    let z : Base j s c d := ⟨(f,g,K),hc',hd',hK⟩
    have hn := SWPRestriction.sink_nonempty hK
    exact False.elim (hI ⟨⟨z,Classical.choice hn⟩⟩)

end SWPPerType

end

-- SWPConclude
section

/-! Numeric assembly of the stable macros and their consequences for the
precise equal-length separating-words statement. -/

namespace SWPConclude

open SWPGeneralTransfer

theorem shortMacros_of_size_bounds (a b : ℕ)
    (h : ∀ k : ℕ, 2 ≤ k → ∃ (L : ℕ) (w : List Bool),
      StableMacros k L w ∧ L ≤ (k+1)^(a * SWPBudget.radius k ^ 3) ∧
      w.length ≤ (k+1)^(b * SWPBudget.radius k ^ 3)) : ShortMacros := by
  refine ⟨1024 * ((a+b+5 : ℕ) : ℝ), by positivity, 2, ?_⟩
  intro k hk
  obtain ⟨L, w, hw, hL, hn⟩ := h k hk
  exact ⟨L, w, hw, SWPBudget.return_word_log_bound hk hL hn⟩

theorem shortMacros_of_assembly (d : ℕ) (m : ℕ → ℕ)
    (hm : ∀ k : ℕ, 2 ≤ k → m k ≤ (k+1)^(d*SWPBudget.radius k^2))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ w : List Bool,
      StableMacros k (SWPPowering.cutoffExponent (SWPBudget.cutoff k) - 1) w ∧
      w.length ≤ (k+1)*((k+1)^(2*(k/(SWPBudget.cutoff k+2))+9) +
        (k^(k/(SWPBudget.cutoff k+2))+1)^2*m k)) : ShortMacros := by
  apply shortMacros_of_size_bounds 24 (d+13)
  intro k hk
  obtain ⟨w, hstable, hw'⟩ := hw k hk
  refine ⟨_, w, hstable, ?_, SWPBudget.assembly_word hk (hm k hk) hw'⟩
  exact (Nat.sub_le _ _).trans ((SWPPowering.cutoffExponent_bounds _).2.trans
    (SWPBudget.cutoff_power_inputs hk).2.2)

theorem disproof_of_shortMacros (h : ShortMacros) :
    ¬ (type_of% @OMA.S_wpc_separating_words.main) := by
  obtain ⟨a, ha, hi⟩ := shortIdentities_of_macros h
  exact SWPAsymptotic.noLogarithmicBound_of_shortIdentities
    (sep := SWPTransfer.sep)
    (fun _ _ _ huv hid => (SWPTransfer.lt_sep_iff_isIdentity huv).mpr hid) ha hi

theorem shortMacros_of_perTypes
    (hper : ∀ k s j c d : ℕ, 0 < k → j ≤ k → k ≤ (s+1)^2 →
      0 < c → 0 < d → c ≤ SWPBudget.Y k s → d ≤ SWPBudget.Y k s →
      SWPMacroAssembly.PerType k s j c d (SWPBudget.M k s)) :
    ShortMacros := by
  apply shortMacros_of_assembly 100 (fun k => SWPBudget.M k (SWPBudget.cutoff k))
    (fun _ hk => SWPBudget.M_bound hk)
  intro k hk
  let s := SWPBudget.cutoff k
  have hk' : 0 < k := by omega
  have hs : k ≤ (s+1)^2 := (SWPBudget.cutoff_power_inputs hk).1
  apply SWPMacroAssembly.assemble k s (SWPBudget.M k s) hk' hs
  intro j hj c hc hcb d hd hdb
  exact hper k s j c d hk' hj hs hc hd hcb hdb

theorem short_macros : ShortMacros :=
  shortMacros_of_perTypes SWPPerType.perType

end SWPConclude

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_separating_words.main) :=
  SWPConclude.disproof_of_shortMacros SWPConclude.short_macros

end

-- SWPManyWords
section

/-! Large families of pairwise hard binary words at each prescribed length. -/

namespace SWPManyWords

open SWPTransfer Real

end SWPManyWords

end
