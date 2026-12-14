import OMAReductions.R_oeis_a179831_R2

-- Step oeis-a179831.R2.H1 of reduction oeis-a179831.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a179831.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a179831, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a179831).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace A179
open OMA.S_oeis_a179831

inductive T
  | e
  | p (l r : T)
open T

abbrev s : T := p e e

def trans : T → T × (T → T)
  | e => (e, id)
  | p l r =>
    let a := trans l
    let b := trans r
    (a.2 (match r with | e => s | p _ _ => p b.1 e),
      fun t => match l with | e => p e (b.2 t) | p _ _ => p (b.2 t) a.1)

def u (t : T) := (trans t).1
def j (t d : T) := (trans t).2 d
def v (t : T) := j t s
def h (t : T) := u (v t)
def advance (t : T) := h (h t)

@[simp] lemma u_e : u e = e := rfl
@[simp] lemma u_pe (l : T) : u (p l e) = v l := rfl
@[simp] lemma u_pp (l a b : T) : u (p l (p a b)) = j l (p (u (p a b)) e) := rfl
@[simp] lemma j_e (t : T) : j e t = t := rfl
@[simp] lemma j_ep (r t : T) : j (p e r) t = p e (j r t) := rfl
@[simp] lemma j_pp (a b r t : T) : j (p (p a b) r) t = p (j r t) (u (p a b)) := rfl

def sz : T → Nat
  | e => 0
  | p l r => 1 + sz l + sz r

lemma sizes (t : T) : sz (u t) = sz t ∧ ∀ d, sz (j t d) = sz t + sz d := by
  induction t with
  | e => simp [sz]
  | p l r hl hr =>
    constructor
    · cases r <;> simp [v, sz, hl.2, hr.1] <;> omega
    · intro d
      cases l <;> simp [sz, hr.2, hl.1] <;> omega

lemma v_size (t : T) : sz (v t) = sz t + 1 := (sizes t).2 s
lemma v_ne (t : T) : v t ≠ e := by
  intro he
  have hh := v_size t
  simp [he, sz] at hh

def bits : T → List Nat
  | e => [0]
  | p l r => bits r ++ bits l ++ [1]

def lo : T → List Nat
  | e => []
  | p l r => lo r ++ bits l ++ [1]

def hi : T → List Nat
  | e => []
  | p l r => bits r ++ bits l

lemma bits_lo (t : T) : bits t = 0 :: lo t := by
  induction t with
  | e => rfl
  | p l r _ hr => simp [bits, lo, hr]

lemma bits_hi (t : T) (ht : t ≠ e) : bits t = hi t ++ [1] := by
  cases t <;> simp_all [bits, hi]

lemma bits_length (t : T) : (bits t).length = 2 * sz t + 1 := by
  induction t <;> simp [bits, sz, *] <;> omega

lemma bits_lt (t : T) : ∀ x ∈ bits t, x < 2 := by
  induction t with
  | e => simp [bits]
  | p l r hl hr =>
    simp only [bits, List.mem_append, List.mem_singleton]
    intro x hx
    rcases hx with (hx | hx) | rfl
    · exact hr x hx
    · exact hl x hx
    · decide

def pairs : T → List Nat × List Nat
  | e => ([], [])
  | p l r =>
    let a := pairs l
    let b := pairs r
    ((match r with | e => [0] | p _ _ => b.1 ++ [1]) ++ a.2,
      b.2 ++ (match l with | e => [2] | p _ _ => a.1 ++ [3]))

def hp (t : T) := (pairs t).1
def lp (t : T) := (pairs t).2

@[simp] lemma hp_e : hp e = [] := rfl
@[simp] lemma lp_e : lp e = [] := rfl
@[simp] lemma hp_pe (l : T) : hp (p l e) = 0 :: lp l := rfl
@[simp] lemma hp_pp (l a b : T) : hp (p l (p a b)) = hp (p a b) ++ [1] ++ lp l := rfl
@[simp] lemma lp_ep (r : T) : lp (p e r) = lp r ++ [2] := rfl
@[simp] lemma lp_pp (a b r : T) : lp (p (p a b) r) = lp r ++ (hp (p a b) ++ [3]) := rfl

def expand (d : List Nat) := d.flatMap (fun x => [x % 2, x / 2])

@[simp] lemma expand_append (a b : List Nat) : expand (a ++ b) = expand a ++ expand b := by
  simp [expand]

lemma expand_codes (t : T) : expand (hp t) = hi t ∧ expand (lp t) = lo t := by
  induction t with
  | e => exact ⟨rfl, rfl⟩
  | p l r hl hr =>
    constructor
    · cases r with
      | e =>
        simp only [hp_pe, show expand (0 :: lp l) = [0,0] ++ expand (lp l) from rfl,
          hl.2, hi, bits, bits_lo l]
        rfl
      | p a b =>
        simp only [hp_pp, expand_append, hr.1, hl.2, hi, bits, bits_lo l]
        simp [show expand [1] = [1,0] from rfl, List.append_assoc]
    · cases l with
      | e => simp [hr.2, lo, bits, show expand [2] = [0,1] from rfl]
      | p a b => simp [hr.2, hl.1, lo, hi, bits, show expand [3] = [1,1] from rfl, List.append_assoc]

lemma pairs_lt (t : T) : (∀ x ∈ hp t, x < 4) ∧ (∀ x ∈ lp t, x < 4) := by
  induction t with
  | e => simp
  | p l r hl hr =>
    constructor
    · cases r <;> simp <;> grind
    · cases l <;> simp <;> grind

def word (t : T) : Word := ⟨Nat.ofDigits 2 (bits t), (bits t).length⟩

@[simp] lemma word_e : word e = leaf := rfl
@[simp] lemma word_p (l r : T) : word (p l r) = fork (word l) (word r) := by
  simp only [word, bits, fork, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append,
    List.length_cons, List.length_nil]
  congr 1 <;> ring

def rev : T → T
  | e => e
  | p l r => p (rev r) (rev l)

def mw (t : T) := word (rev t)
@[simp] lemma mw_e : mw e = leaf := rfl
@[simp] lemma mw_p (l r : T) : mw (p l r) = fork (mw r) (mw l) := word_p _ _
@[simp] lemma rev_rev (t : T) : rev (rev t) = t := by induction t <;> simp [rev, *]

lemma fold_pairs (t : T) :
    (∀ st, t ≠ e → (hp t).foldl (fun st x => baseFourStep x st) st = mw (u t) :: st) ∧
    (∀ d st, (lp t).foldl (fun st x => baseFourStep x st) (mw d :: st) = mw (j t d) :: st) := by
  induction t with
  | e => simp
  | p l r hl hr =>
    constructor
    · intro st _
      cases r with
      | e => simpa [baseFourStep, v] using hl.2 s st
      | p a b =>
        simp only [hp_pp, List.foldl_append, List.foldl_cons, List.foldl_nil, u_pp]
        rw [hr.1 st (by simp)]
        simpa [baseFourStep] using hl.2 (p (u (p a b)) e) st
    · intro d st
      cases l with
      | e =>
        simp only [lp_ep, List.foldl_append, List.foldl_cons, List.foldl_nil, j_ep]
        rw [hr.2 d st]
        simp [baseFourStep]
      | p a b =>
        simp only [lp_pp, List.foldl_append, List.foldl_cons, List.foldl_nil, j_pp]
        rw [hr.2 d st, hl.1 _ (by simp)]
        simp [baseFourStep]

lemma reflect (t : T) (st : List Word) : (bits t).foldl reflectionStep st = word (rev t) :: st := by
  induction t generalizing st <;> simp [bits, List.foldl_append, rev, reflectionStep, *]

lemma word_div (t : T) : (word t).bits / 2 = Nat.ofDigits 2 (lo t) := by
  simp only [word, bits_lo t, Nat.ofDigits_cons]
  omega

lemma digits_lo (t : T) : Nat.digits 2 ((word t).bits / 2) = lo t := by
  rw [word_div]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro x hx
    apply bits_lt t
    rw [bits_lo]
    exact List.mem_cons_of_mem _ hx
  · intro ht
    cases t with
    | e => exact False.elim (ht rfl)
    | p l r => simp [lo, List.append_assoc]

lemma of_expand (d : List Nat) (hd : ∀ a ∈ d, a < 4) :
    Nat.ofDigits 2 (expand d ++ [1]) = Nat.ofDigits 4 (d ++ [1]) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ x ∈ d, x < 4 := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [expand, List.flatMap_cons, List.cons_append, Nat.ofDigits_cons]
    change a % 2 + 2 * (a / 2 + 2 * Nat.ofDigits 2 (expand d ++ [1])) = _
    rw [ih ht]
    omega

lemma scan_digits (d : List Nat) (st : List Word) (hd : ∀ a ∈ d, a < 4) :
    baseFourScan (Nat.ofDigits 4 (d ++ [1])) st = d.foldl (fun st a => baseFourStep a st) st := by
  induction d generalizing st with
  | nil => rw [show Nat.ofDigits 4 ([] ++ [1]) = 1 from rfl, baseFourScan]; rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ x ∈ d, x < 4 := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have hpos : 0 < Nat.ofDigits 4 (d ++ [1]) := by
      simp only [Nat.ofDigits_append, Nat.ofDigits_singleton, mul_one]
      have : 0 < 4 ^ d.length := by positivity
      omega
    simp only [List.cons_append, Nat.ofDigits_cons, List.foldl_cons]
    rw [baseFourScan, if_neg (by omega),
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) / 4 = Nat.ofDigits 4 (d ++ [1]) by omega,
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) % 4 = a by omega]
    exact ih _ ht

def row (x y : T) := Nat.ofDigits 2 (bits y ++ bits x ++ [1,1])

lemma row_div (x y : T) (hx : x ≠ e) :
    row x y / 2 = Nat.ofDigits 2 (expand (lp y ++ hp x ++ [3]) ++ [1]) := by
  simp only [row, bits_lo y, List.cons_append, Nat.ofDigits_cons, zero_add]
  have hdiv (z : Nat) : 2 * z / 2 = z := by omega
  rw [hdiv, expand_append, expand_append, (expand_codes y).2, (expand_codes x).1, bits_hi x hx]
  simp [show expand [3] = [1,1] from rfl, List.append_assoc]

lemma row_next (x y : T) (hx : x ≠ e) : rowStep (row x y) = row (v y) (u x) := by
  have hd : ∀ a ∈ lp y ++ hp x ++ [3], a < 4 := by
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact (pairs_lt y).2 a ha
    · exact (pairs_lt x).1 a ha
    · decide
  have hb : mw s = fork leaf leaf := rfl
  have hs : baseFourScan (row x y / 2) [fork leaf leaf] = [mw (p (v y) (u x))] := by
    rw [row_div x y hx, of_expand _ hd, scan_digits _ _ hd, ← hb]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [(fold_pairs y).2 s [], ← show v y = j y s from rfl, (fold_pairs x).1 _ hx]
    simp [baseFourStep]
  have hr := reflect (rev (p (v y) (u x))) []
  rw [rev_rev, bits_lo, List.foldl_cons] at hr
  simp only [reflectionStep] at hr
  rw [rowStep, hs]
  simp only [List.headD_cons, mw, digits_lo, hr]
  have he : row (v y) (u x) = Nat.ofDigits 2 (bits (p (v y) (u x)) ++ [1]) := by
    simp [row, bits, List.append_assoc]
  rw [he, word_div, bits_lo (p (v y) (u x)), List.cons_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, zero_add, mul_zero, add_zero, mul_one]
  ring

lemma row_twice (t : T) : (rowStep^[2]) (row (v t) t) = row (v (h t)) (h t) := by
  change rowStep (rowStep (row (v t) t)) = _
  rw [row_next _ _ (v_ne t), row_next _ _ (v_ne t)]
  rfl

lemma row_four (t : T) : (rowStep^[4]) (row (v t) t) = row (v (advance t)) (advance t) := by
  rw [show 4 = 2 + 2 by decide, Function.iterate_add_apply, row_twice, row_twice]
  rfl

lemma bit_index (xs : List Nat) (hf : ∀ x ∈ xs, x < 2) (i : Nat) :
    (Nat.ofDigits 2 xs).testBit i = decide (xs[i]? = some 1) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    have ha := hf a (by simp)
    have ht : ∀ x ∈ xs, x < 2 := fun x hx => hf x (by simp [hx])
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.ofDigits_cons]
      simp only [Nat.pow_zero, Nat.div_one, List.getElem?_cons_zero, Option.some.injEq]
      rw [show (a + 2 * Nat.ofDigits 2 xs) % 2 = a by omega]
    | succ i =>
      rw [Nat.testBit_add_one, Nat.ofDigits_cons, List.getElem?_cons_succ, ← ih ht i]
      rw [show (a + 2 * Nat.ofDigits 2 xs) / 2 = Nat.ofDigits 2 xs by omega]

def flag (t : T) : Bool := decide ((bits (v t))[4]? = some 1)

def step (a : T × Nat) : T × Nat :=
  let t := advance a.1
  (t, a.2 + if flag t then 0 else 1)

def track : Nat → T × Nat
  | 0 => (e, 0)
  | n+1 => step (track n)

def orb (n : Nat) := (track n).1
lemma orb_succ (n : Nat) : orb (n+1) = advance (orb n) := rfl

lemma orbit_row (n : Nat) : (rowStep^[4 * n]) 56 = row (v (orb n)) (orb n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 4 * (n+1) = 4 + 4*n by omega, Function.iterate_add_apply, ih, row_four, orb_succ]

lemma orbit_size (n : Nat) : sz (orb n) = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orb_succ, advance, h, (sizes _).1, v_size, ih]; omega

lemma entry_flag (n : Nat) (hn : 0 < n) : entry n = flag (orb n) := by
  rw [entry, orbit_row]
  unfold row flag
  rw [bit_index]
  · rw [List.append_assoc, List.getElem?_append_right]
    · rw [bits_length, orbit_size, show 4*n+5 - (2*(2*n)+1) = 4 by omega, List.getElem?_append_left]
      rw [bits_length, v_size, orbit_size]
      omega
    · rw [bits_length, orbit_size]; omega
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact bits_lt _ x (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hx)
    · exact bits_lt _ x (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hx)
    · decide
    · decide

lemma count_eq (n : Nat) : (track n).2 = ((Finset.range n).filter fun i => entry (i+1) = false).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (track n).2 + (if flag (orb (n+1)) then 0 else 1) = _
    rw [← entry_flag _ (by omega), ih]
    simp only [Finset.card_filter, Finset.sum_range_succ]
    cases entry (n+1) <;> simp

abbrev c : T := p s e
def family (z : T) : T := p (p e (p (p (p e c) z) e)) e
def family' (z : T) : T := p e (p (p (p s c) z) e)

lemma hop (z : T) : ∃ w, h (family z) = family' w := by
  simp only [h, family, family', v, c, s, j_ep, j_pp, j_e, u_pe, u_pp]
  generalize hz : j z (p e e) = w
  cases w with
  | e => exact False.elim (v_ne z hz)
  | p a b => simp only [j_pp, j_e, u_pe, u_pp, v, s]; exact ⟨_, rfl⟩

lemma hop' (z : T) : ∃ w, h (family' z) = family w := by
  cases z <;> simp only [h, family, family', v, c, s, j_ep, j_pp, j_e, u_pe, u_pp] <;> exact ⟨_, rfl⟩

lemma family_flag (z : T) : flag (family z) = true := by
  simp only [flag, family, v, c, s, j_ep, j_pp, j_e, u_pe, u_pp, bits, List.append_assoc]
  rfl

def pull (t : T) : T :=
  match t with
  | p (p e (p (p (p e _) z) e)) e => z
  | _ => e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lastFlag : flag (orb 164) = false := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma count : (track 164).2 = 119 := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base : orb 165 = family (pull (orb 165)) := by rfl

lemma tail_shape (k : Nat) : ∃ z, orb (165+k) = family z := by
  induction k with
  | zero => exact ⟨_, base⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hop z
    obtain ⟨b, hb⟩ := hop' w
    exact ⟨b, by rw [show 165+(k+1) = (165+k)+1 by omega, orb_succ, hz, advance, hw, hb]⟩

lemma tail (n : Nat) (hn : 164 < n) : entry n = true := by
  rw [entry_flag _ (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = 165+k := ⟨n-165, by omega⟩
  obtain ⟨z, hz⟩ := tail_shape k
  rw [hz, family_flag]

end A179

open OMA.S_oeis_a179831

theorem oma_root_main_oeis_a179831 : type_of% @OMA.S_oeis_a179831.main := by
  exact ⟨(A179.entry_flag 164 (by decide)).trans A179.lastFlag, (A179.count_eq 164).symm.trans A179.count, A179.tail⟩

theorem OMA.solution : OMA.R_oeis_a179831_R2.H1 :=
  ⟨oma_root_main_oeis_a179831.1, oma_root_main_oeis_a179831.2.1⟩
