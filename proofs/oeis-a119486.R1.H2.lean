/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 5ac5f3e6e7fa3a5d5e7b7804638fb1714d5d1219).
Proof from @dannyward630 (PR #168255, commit b2cb1b0bcc40633597fc80bb12ff6c1fa71cdf36).
Source: https://github.com/lefttosolve2/open-math-agents/blob/b2cb1b0bcc40633597fc80bb12ff6c1fa71cdf36/proofs/oeis-a119486.lean
Changes: added source attribution and normalized line endings and clarified spacing around comparison notation.
-/

import OMAReductions.R_oeis_a119486_R1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
Contiguous-block obstructions for the Fricke–Woeginger counting-out conjecture.
The block of players 2 through 19 works for the congruence class 119 modulo 2856.
Coprime factors p < q give a block of q+1 players if 2(q-p)+4 ≤ p.
Any circle with two distinct prime divisors at least 7 admits an obstruction.
Overlapping divisors cover 8p and 4p² and their multiples for every odd p ≥ 5.
All circles divisible by 4 with a prime divisor at least 7 admit an obstruction.
Two marked blocks cover every perfect power q^b with q ≥ 8 and b ≥ 2.
Four marked blocks cover doubled powers of every odd base at least 11.
Compressed gap-word certificates cover the small-prime families.
All results use InA119486 from the merged Left to Solve statement.
-/

open OMA.S_oeis_a119486

namespace CountingOut119

private def chosen (start size x : ℕ) : Bool := decide (start < x ∧ x ≤ start + size)

private def cut (L : List Bool) (i : ℕ) : List Bool :=
  L.drop (i + 1) ++ L.take i

private def marks (k : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | f + 1, L =>
    if L = [] then [] else
      let i := (k - 1) % L.length
      L.getD i false :: marks k f (cut L i)

private theorem map_marks_general (f : ℕ → Bool) (hf : f 0 = false) (k fuel : ℕ) (L : List ℕ) :
    (elimOrder k fuel L).map f = marks k fuel (L.map f) := by
  induction fuel generalizing L with
  | zero => rfl
  | succ fuel ih =>
    cases L with
    | nil => simp [elimOrder, marks]
    | cons a L =>
      let i := (k-1)%(a::L).length
      have hget : ((a::L).map f).getD i false = f ((a::L).getD i 0) := by
        simpa only [hf] using (List.getD_map (l := a::L) (d := 0) (n := i) f)
      rw [elimOrder, marks]
      simp only [List.cons_ne_nil, if_false, List.map_cons, List.length_cons, List.length_map]
      change f ((a::L).getD i 0) :: _ = ((a::L).map f).getD i false :: _
      rw [hget, ih]
      simp only [cut, List.map_append, List.map_take, List.map_drop, List.map_cons]

private theorem map_marks (start size k f : ℕ) (L : List ℕ) :
    (elimOrder k f L).map (chosen start size) = marks k f (L.map (chosen start size)) :=
  map_marks_general _ (by simp [chosen]) k f L

-- The two runs of marked players are separated by all unmarked players.
private def layout (a g b : ℕ) : List Bool :=
  List.replicate a true ++ List.replicate g false ++ List.replicate b true

private theorem layout_front {a g b i : ℕ} (hi : i < a) :
    cut (layout a g b) i = layout (a - (i+1)) g (b+i) := by
  unfold cut layout
  rw [List.append_assoc, List.drop_append_of_le_length, List.take_append_of_le_length]
  · simp only [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega : i ≤ a)]
    simp only [List.append_assoc, ← List.replicate_add]
  · simpa using (Nat.le_of_lt hi)
  · simpa using (Nat.succ_le_of_lt hi)

private theorem layout_back {a g b i : ℕ} (hp : a + g ≤ i) (hi : i < a + g + b) :
    cut (layout a g b) i = layout (a+g+b-(i+1)+a) g (i-(a+g)) := by
  unfold cut layout
  rw [List.drop_append, List.take_append]
  simp only [List.length_append, List.length_replicate, List.drop_replicate,
    List.take_replicate, Nat.min_eq_left (by omega : i - (a+g) ≤ b)]
  simp only [List.drop_append, List.length_replicate, List.drop_replicate,
    List.take_append, List.take_replicate, Nat.min_eq_right (by omega : a ≤ i),
    show min (i - a) g = g by omega, show a - (i+1) = 0 by omega,
    show g - (i+1-a) = 0 by omega, List.replicate_zero, List.nil_append]
  rw [show b - (i+1-(a+g)) = a+g+b-(i+1) by omega]
  have join : List.replicate (a+g+b-(i+1)) true ++ List.replicate a true =
      List.replicate (a+g+b-(i+1)+a) true := (List.replicate_add _ _ _).symm
  rw [← join]
  simp only [List.append_assoc]

private theorem layout_flag {a g b i : ℕ} (_hi : i < a+g+b)
    (h : (layout a g b).getD i false = true) : i < a ∨ a+g ≤ i := by
  by_contra hh
  push Not at hh
  unfold layout at h
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simpa using hh.1),
    List.getD_append _ _ _ _ (by simp; omega)] at h
  have hfalse : (List.replicate g false).getD (i-a) false = false := by simp
  simp only [List.length_replicate] at h
  exact Bool.noConfusion (hfalse.symm.trans h)

private theorem layout_length (a g b : ℕ) :
    (layout a g b).length = a+g+b := by simp [layout, Nat.add_assoc]

private theorem layout_step {a g b off : ℕ} (ht : 0 < a+g+b)
    (h : (layout a g b).getD (off % (a+g+b)) false = true) :
    let r := (off + b) % (a+g+b)
    r < a+b ∧ cut (layout a g b) (off % (a+g+b)) = layout (a+b-1-r) g r := by
  let i := off % (a+g+b)
  have hil : i < a+g+b := Nat.mod_lt _ ht
  change (off + b) % (a+g+b) < a+b ∧
    cut (layout a g b) i = layout (a+b-1-(off+b)%(a+g+b)) g ((off+b)%(a+g+b))
  have hmod : (off+b)%(a+g+b) = (i+b)%(a+g+b) := by
    dsimp [i]
    rw [Nat.add_comm off b, Nat.add_comm (off % (a+g+b)) b, Nat.add_mod_mod]
  rw [hmod]
  change (i+b)%(a+g+b) < a+b ∧
    cut (layout a g b) i = layout (a+b-1-(i+b)%(a+g+b)) g ((i+b)%(a+g+b))
  rcases layout_flag hil h with hi | hi
  · rw [Nat.mod_eq_of_lt (by omega : i+b < a+g+b), layout_front hi]
    constructor
    · omega
    · rw [show a - (i+1) = a+b-1-(i+b) by omega, Nat.add_comm b i]
  · rw [Nat.mod_eq_sub_mod (by omega : a+g+b ≤ i+b)]
    rw [Nat.mod_eq_of_lt (by omega : i+b-(a+g+b) < a+g+b), layout_back hi hil]
    constructor
    · omega
    · rw [show i+b-(a+g+b) = i-(a+g) by omega]
      congr 1
      omega

-- After a marked player is removed, its rank is the start of the next count,
-- with the unmarked gap inserted in the circle.
private def ranks (n k r : ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => (k - 1 + ranks n k r i) % (n-i)

private theorem ranks_shift (n k r i : ℕ) :
    ranks n k r (i + 1) = ranks (n-1) k (ranks n k r 1) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (k - 1 + ranks n k r (i+1)) % (n-(i+1)) =
      (k - 1 + ranks (n-1) k (ranks n k r 1) i) % (n-1-i)
    rw [ih, show n-(i+1) = n-1-i by omega]

private theorem rank_bounds (k g t b fuel : ℕ) (hb : b ≤ t) (hf : t ≤ fuel)
    (h : ∀ x ∈ (marks k fuel (layout (t-b) g b)).take t, x = true) :
    ∀ i < t, ranks (g+t) k b (i+1) < t-i := by
  induction t generalizing b fuel with
  | zero => omega
  | succ t ih =>
    have hlen : (layout (t+1-b) g b).length = g+(t+1) := by
      rw [layout_length]
      omega
    have hn : layout (t+1-b) g b ≠ [] := by
      intro he
      rw [he] at hlen
      simp at hlen
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1, by omega⟩
    rw [marks, if_neg hn, hlen, List.take_succ_cons] at h
    have flag := h _ (List.mem_cons_self)
    let next := (k-1+b)%(g+(t+1))
    have step := layout_step (a := t+1-b) (g := g) (b := b) (off := k-1)
      (by omega) (by rwa [show t+1-b+g+b=g+(t+1) by omega])
    dsimp only at step
    rw [show t+1-b+g+b=g+(t+1) by omega, show t+1-b+b=t+1 by omega,
      show t+1-1=t by omega] at step
    change next < t+1 ∧ _ = layout (t-next) g next at step
    rcases step with ⟨hb', htail⟩
    intro i hi
    cases i with
    | zero =>
      change next < t+1-0
      simpa using hb'
    | succ i =>
      have hsafe : ∀ x ∈ (marks k fuel (layout (t-next) g next)).take t, x = true := by
        intro x hx
        rw [← htail] at hx
        exact h x (List.mem_cons_of_mem _ hx)
      have ht := ih next fuel (by omega) (by omega) hsafe i (by omega)
      rw [ranks_shift, show g+(t+1)-1=g+t by omega]
      change ranks (g+t) k next (i+1) < t+1-(i+1)
      omega

private def initialLayout (start size gap : ℕ) : List Bool :=
  List.replicate start false ++ List.replicate size true ++ List.replicate gap false

private theorem map_range_const (f : ℕ → Bool) (s length : ℕ) (b : Bool)
    (h : ∀ x, s ≤ x → x < s+length → f x = b) :
    (List.range' s length).map f = List.replicate length b := by
  have eq : (List.range' s length).map f = List.replicate (List.range' s length).length b := by
    rw [List.map_eq_replicate_iff]
    intro x hx
    exact h x (List.mem_range'_1.mp hx).1 (List.mem_range'_1.mp hx).2
  simpa only [List.length_range'] using eq

private theorem initial_map (n start size : ℕ) (hn : start+size ≤ n) :
    (List.range' 1 n).map (chosen start size) = initialLayout start size (n-(start+size)) := by
  have split : List.range' 1 n =
      (List.range' 1 start ++ List.range' (1+start) size) ++
        List.range' (1+(start+size)) (n-(start+size)) := by
    rw [show 1+start=1+1*start by omega, List.range'_append,
      show 1+(start+size)=1+1*(start+size) by omega, List.range'_append,
      show start+size+(n-(start+size))=n by omega]
  rw [split, List.map_append, List.map_append]
  unfold initialLayout
  rw [map_range_const _ 1 start false, map_range_const _ (1+start) size true,
    map_range_const _ (1+(start+size)) (n-(start+size)) false]
  · intro x hx _
    simp [chosen, show ¬ x ≤ start + size by omega]
  · intro x hx hy
    simp [chosen, show start < x by omega, show x ≤ start + size by omega]
  · intro x _ hx
    simp [chosen, show ¬ start < x by omega]

private theorem initial_flag {start size gap i : ℕ}
    (h : (initialLayout start size gap).getD i false = true) :
    start ≤ i ∧ i < start+size := by
  unfold initialLayout at h
  by_cases hend : i < start+size
  · rw [List.getD_append _ _ _ _ (by simpa using hend)] at h
    refine ⟨?_, hend⟩
    by_contra hlt
    rw [List.getD_append _ _ _ _ (by simp; omega)] at h
    simp at h
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)] at h
    simp at h

private theorem initial_cut {start size gap j : ℕ} (hj : j < size) :
    cut (initialLayout start size gap) (start+j) =
      layout (size-(j+1)) (start+gap) j := by
  unfold cut initialLayout layout
  rw [List.append_assoc, List.drop_append, List.take_append]
  simp only [List.length_replicate, List.drop_replicate, List.take_replicate,
    show start-(start+j+1)=0 by omega, show start+j+1-start=j+1 by omega,
    show start+j-start=j by omega, Nat.min_eq_right (by omega : start ≤ start+j),
    List.replicate_zero, List.nil_append]
  rw [List.drop_append_of_le_length, List.take_append_of_le_length]
  · simp only [List.drop_replicate, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hj),
      List.append_assoc]
    have swap : List.replicate gap false ++ List.replicate start false =
        List.replicate start false ++ List.replicate gap false := by
      rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm gap start]
    rw [← List.append_assoc (List.replicate gap false) (List.replicate start false),
      swap, ← List.replicate_add]
  · simpa using (Nat.le_of_lt hj)
  · simpa using (Nat.succ_le_of_lt hj)

private theorem first_turn {n k start size : ℕ} (hfit : start+size ≤ n) (hs : 0 < size)
    (h : ∀ x ∈ (marks k n (initialLayout start size (n-(start+size)))).take size, x = true) :
    let i := (k-1)%n
    start ≤ i ∧ i < start+size ∧
      ∀ x ∈ (marks k (n-1)
        (layout (size-1-(i-start)) (n-size) (i-start))).take (size-1), x = true := by
  let L := initialLayout start size (n-(start+size))
  have hlen : L.length = n := by simp [L, initialLayout]; omega
  have hn0 : n = (n-1)+1 := by omega
  change ∀ x ∈ (marks k n L).take size, x = true at h
  have heq : marks k n L = L.getD ((k-1)%n) false ::
      marks k (n-1) (cut L ((k-1)%n)) := by
    conv_lhs => rw [hn0]
    rw [marks, if_neg ?_, hlen]
    intro e
    rw [e] at hlen
    simp at hlen
    omega
  have hsize : size = (size-1)+1 := by omega
  have htake : (L.getD ((k-1)%n) false ::
      marks k (n-1) (cut L ((k-1)%n))).take size =
      L.getD ((k-1)%n) false :: (marks k (n-1) (cut L ((k-1)%n))).take (size-1) := by
    conv_lhs => rw [hsize]
    rw [List.take_succ_cons]
  rw [heq, htake] at h
  have flag := h _ List.mem_cons_self
  let i := (k-1)%n
  have ⟨his, hi⟩ := initial_flag flag
  refine ⟨his, hi, ?_⟩
  have hcut : cut L i = layout (size-1-(i-start)) (n-size) (i-start) := by
    have hc := initial_cut (start := start) (gap := n-(start+size))
      (j := i-start) (by omega : i-start < size)
    rw [show start+(i-start)=i by omega, show start+(n-(start+size))=n-size by omega,
      show size-(i-start+1)=size-1-(i-start) by omega] at hc
    exact hc
  intro x hx
  rw [← hcut] at hx
  exact h x (List.mem_cons_of_mem _ hx)

-- R i is the rank of removal i in the still present part of the marked block.
private theorem block_ranks {n start size k : ℕ} (hs : 0 < size) (hfit : start+size ≤ n)
    (h : ((elimOrder k n (List.range' 1 n)).take size).toFinset =
      Finset.Icc (start+1) (start+size)) :
    ∃ R : ℕ → ℕ, start ≤ (k-1)%n ∧ (k-1)%n < start+size ∧ R 0 = (k-1)%n-start ∧
      (∀ i < size, R i < size-i) ∧
      (∀ i, R (i+1) = (k-1+R i)%(n-(i+1))) := by
  have hall : ∀ x ∈ (marks k n ((List.range' 1 n).map (chosen start size))).take size,
      x = true := by
    intro x hx
    rw [← map_marks, ← List.map_take] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [← List.mem_toFinset, h] at hy
    have hh := Finset.mem_Icc.mp hy
    exact decide_eq_true ⟨by omega, hh.2⟩
  rw [initial_map n start size hfit] at hall
  obtain ⟨hi, hi', htail⟩ := first_turn hfit hs hall
  let a := (k-1)%n
  let R := ranks (n-1) k (a-start)
  have ha : a-start ≤ size-1 := by dsimp [a]; omega
  have hr : ∀ i < size-1, R (i+1) < size-1-i := by
    have hh := rank_bounds k (n-size) (size-1) (a-start) (n-1) ha (by omega) htail
    rw [show n-size+(size-1)=n-1 by omega] at hh
    exact hh
  refine ⟨R, hi, hi', rfl, ?_, ?_⟩
  · intro i hi''
    cases i with
    | zero => change a-start < size-0; omega
    | succ i =>
      have := hr i (by omega)
      omega
  · intro i
    change (k-1+R i)%(n-1-i) = _
    rw [show n-1-i=n-(i+1) by omega]

-- The first, eighth and eighteenth removals leave just four residues.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem table :
    ∀ u : Fin 2856, 1 ≤ u.val % 119 → u.val % 119 ≤ 18 →
    (u.val % 102 = 0 ∨ u.val % 102 = 101) →
    (u.val % 56 ≤ 10 ∨ 45 ≤ u.val % 56) →
    u.val = 611 ∨ u.val = 612 ∨ u.val = 2753 ∨ u.val = 2754 := by
  decide

private theorem arithmetic_obstruction (k r6 r7 r13 r14 r15 r16 r17 : ℕ)
    (hk₁ : 1 ≤ k%119) (hk₂ : k%119 ≤ 18)
    (h6 : r6 < 12) (h7 : r7 < 11) (h13 : r13 < 5)
    (h14 : r14 < 4) (h15 : r15 < 3) (h16 : r16 < 2) (h17 : r17 < 1)
    (e7 : (k+r6)%56 = r7%56) (e14 : (k+r13)%21 = r14%21)
    (e15 : (k+r14)%8 = r15%8) (e17 : (k+r16)%102 = r17%102) : False := by
  rw [← Nat.mod_add_mod k 102 r16] at e17
  rw [← Nat.mod_add_mod k 56 r6] at e7
  rw [← Nat.mod_add_mod k 21 r13] at e14
  rw [← Nat.mod_add_mod k 8 r14] at e15
  have hg17 : k%102=0 ∨ k%102=101 := by
    clear hk₁ hk₂ h6 h7 h13 h14 h15 e7 e14 e15
    omega
  have hg7 : k%56 ≤ 10 ∨ 45 ≤ k%56 := by
    clear hk₁ hk₂ h13 h14 h15 h16 h17 e14 e15 e17 hg17
    have hkt : k%56 < 56 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega : r7 < 56)] at e7
    by_cases hsmall : k%56+r6 < 56
    · rw [Nat.mod_eq_of_lt hsmall] at e7
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 56 ≤ k%56+r6),
        Nat.mod_eq_of_lt (by omega : k%56+r6-56 < 56)] at e7
      omega
  let u : Fin 2856 := ⟨k%2856, Nat.mod_lt k (by decide)⟩
  have m119 : u.val % 119 = k % 119 := Nat.mod_mod_of_dvd _ (by decide)
  have m102 : u.val % 102 = k % 102 := Nat.mod_mod_of_dvd _ (by decide)
  have m56 : u.val % 56 = k % 56 := Nat.mod_mod_of_dvd _ (by decide)
  have m21 : u.val % 21 = k % 21 := Nat.mod_mod_of_dvd _ (by decide)
  have m8 : u.val % 8 = k % 8 := Nat.mod_mod_of_dvd _ (by decide)
  have cases := table u (by simpa only [m119] using hk₁)
    (by simpa only [m119] using hk₂) (by simpa only [m102] using hg17)
    (by simpa only [m56] using hg7)
  clear hk₁ hk₂ h6 h7 h16 h17 e7 e17 hg7 hg17 m119 m102 m56
  rcases cases with hu | hu | hu | hu <;>
    rw [hu] at m21 m8 <;> norm_num at m21 m8 <;> rw [← m21] at e14 <;> rw [← m8] at e15 <;> omega

theorem block_obstruction (n : ℕ) (hn : n % 2856 = 119) :
    ¬ Generated n (Finset.Icc 2 19) := by
  intro h
  obtain ⟨k, hk, heq⟩ := h
  have hsize : (Finset.Icc (2 : ℕ) 19).card = 18 := by decide
  rw [hsize] at heq
  have hlarge : 19 ≤ n := by omega
  obtain ⟨R, hi, hi', _, hr, hstep⟩ := block_ranks (start := 1) (size := 18)
    (by decide) hlarge heq
  let a := (k-1)%n
  have h119 : 119 ∣ n := by omega
  have hfirst : (k-1)%119 = a := by
    rw [← Nat.mod_mod_of_dvd (k-1) h119]
    exact Nat.mod_eq_of_lt (by omega)
  have step (i d : ℕ) (hd : d ∣ n-(i+1)) :
      (k-1+R i)%d = R (i+1)%d := by
    rw [hstep, Nat.mod_mod_of_dvd _ hd]
  exact arithmetic_obstruction (k-1) (R 6) (R 7) (R 13) (R 14) (R 15) (R 16) (R 17)
    (by rw [hfirst]; exact hi) (by rw [hfirst]; omega)
    (hr 6 (by decide)) (hr 7 (by decide)) (hr 13 (by decide))
    (hr 14 (by decide)) (hr 15 (by decide)) (hr 16 (by decide)) (hr 17 (by decide))
    (step 6 56 (by omega)) (step 13 21 (by omega))
    (step 14 8 (by omega)) (step 16 102 (by omega))

theorem counting_out_family (n : ℕ) (hn : n % 2856 = 119) : InA119486 n := by
  refine ⟨by omega, Finset.Icc 2 19, ?_, block_obstruction n hn⟩
  intro k hk
  rw [Finset.mem_Icc] at hk ⊢
  omega

theorem counting_out_119 : InA119486 119 :=
  counting_out_family 119 (by decide)

-- The first removal is in a block of q+1 consecutive offsets.
-- If its residue is 0 or -1 modulo q, there are only two choices.
private theorem two_offsets {q B i : ℕ} (hq : 2 < q) (hB : q ∣ B) (hBlarge : q ≤ B)
    (hlo : B-q+1 ≤ i) (hhi : i ≤ B+1)
    (hi : i%q = 0 ∨ i%q = q-1) : i=B-1 ∨ i=B := by
  have hdiv : q ∣ B-q := Nat.dvd_sub hB dvd_rfl
  have hmod : i % q = (i-(B-q))%q := by
    calc
      i%q = ((B-q)+(i-(B-q)))%q := by congr 1; omega
      _ = (i-(B-q))%q := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod]
  let j := i-(B-q)
  have hj : 0 < j ∧ j ≤ q+1 := by dsimp [j]; omega
  have hjh : j%q=0 ∨ j%q=q-1 := by simpa only [hmod] using hi
  have cases : j=q-1 ∨ j=q := by
    by_cases hsmall : j < q
    · rw [Nat.mod_eq_of_lt hsmall] at hjh
      omega
    · have hjmod : j%q=j-q := by
        calc
          j%q = (j-q)%q := Nat.mod_eq_sub_mod (by omega)
          _ = j-q := Nat.mod_eq_of_lt (by omega)
      rw [hjmod] at hjh
      omega
  dsimp [j] at cases
  omega

private theorem coprime_offset {n p q c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hcp : c < p) (hq : 0 < q) (hcop : p.Coprime q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ∃ B : ℕ, q ≤ B ∧ B+q ≤ n ∧ B%p = c ∧ q ∣ B := by
  let B := (Nat.chineseRemainder hcop c 0).val
  have hBlt : B < p*q := Nat.chineseRemainder_lt_mul hcop c 0 (by omega) hq.ne'
  have hBp : B%p = c := by
    have h : B%p = c%p := (Nat.chineseRemainder hcop c 0).prop.1
    simpa only [Nat.mod_eq_of_lt hcp] using h
  have hBq : q ∣ B := by
    have h : B%q = 0%q := (Nat.chineseRemainder hcop c 0).prop.2
    exact Nat.dvd_of_mod_eq_zero (by simpa only [Nat.zero_mod] using h)
  have hBlarge : q ≤ B := Nat.le_of_dvd (by
    by_contra! hb
    simp [show B = 0 by omega] at hBp
    omega) hBq
  obtain ⟨a, ha⟩ := hBq
  have hap : a < p := by
    by_contra! h
    have hh := Nat.mul_le_mul_left q h
    rw [← ha, Nat.mul_comm q p] at hh
    omega
  have h₁ : p*q ≤ n := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  have h₂ : q*(a+1) ≤ q*p := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one, ← ha, Nat.mul_comm q p] at h₂
  exact ⟨B, hBlarge, h₂.trans h₁, hBp, ha ▸ dvd_mul_right q a⟩

private theorem forward_rank_obstruction {n p q m j B c : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hqq : 2 < q) (hj : 0 < j) (hjlt : j < q)
    (hcLo : q-j+2 ≤ c) (hcHi : c+(q-j)+1 < m*p)
    (hBlarge : q ≤ B) (hBn : B+q ≤ n) (hBp : B%p = c%p) (hBq : q ∣ B)
    (hpn : p ∣ n) (hqn : q ∣ n) (hpStep : m*p ∣ n-j) (hqStep : m*q ∣ n-q)
    (lift : ∀ u : ℕ, u%p = c%p → m ∣ u → u%(m*p) = c) : InA119486 n := by
  let d := q-j
  change d+2 ≤ c at hcLo
  change c+d+1 < m*p at hcHi
  have hpp : 0 < p := by
    by_contra! h
    simp [show p = 0 by omega] at hcHi
  have hqpos : 0 < m*q := Nat.mul_pos hm (by omega)
  have hqp : q ∣ m*q := dvd_mul_left q m
  let start := B-q+1
  have hs : start+(q+1)=B+2 := by dsimp [start]; omega
  have hfit : start+(q+1) ≤ n := by omega
  refine ⟨by omega, Finset.Icc (start+1) (start+(q+1)), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · intro h
    obtain ⟨k, _, heq⟩ := h
    have hcard : (Finset.Icc (start+1) (start+(q+1))).card = q+1 := by
      rw [Nat.card_Icc]
      omega
    rw [hcard] at heq
    obtain ⟨R, hlo, hhi, _, hR, hstep⟩ := block_ranks (by omega : 0 < q+1) hfit heq
    let K := k-1
    let i := K%n
    have step (j m : ℕ) (hm : m ∣ n-(j+1)) :
        (K+R j)%m = R (j+1)%m := by
      rw [hstep, Nat.mod_mod_of_dvd _ hm]
    have rlast : R q=0 := by
      have hh := hR q (by omega)
      omega
    have rprev : R (q-1) ≤ 1 := by
      have hh := hR (q-1) (by omega)
      omega
    have eqQ := step (q-1) (m*q) (by simpa only [show q-1+1=q by omega] using hqStep)
    rw [show q-1+1=q by omega, rlast, Nat.zero_mod, ← Nat.mod_add_mod K (m*q)] at eqQ
    have hKq : K%(m*q)=0 ∨ K%(m*q)=m*q-1 := by
      have hmod := Nat.mod_lt K hqpos
      by_cases hsmall : K%(m*q)+R (q-1) < m*q
      · rw [Nat.mod_eq_of_lt hsmall] at eqQ
        omega
      · have he : K%(m*q)+R (q-1)=m*q := by omega
        omega
    have hmod_pred : (m*q-1)%q=q-1 := by
      have hlt := Nat.mod_lt (m*q-1) (show 0 < q by omega)
      have heq : (((m*q-1)%q)+1)%q=0 := by
        rw [Nat.mod_add_mod, show m*q-1+1=m*q by omega, Nat.mod_eq_zero_of_dvd hqp]
      by_cases hsmall : (m*q-1)%q+1 < q
      · rw [Nat.mod_eq_of_lt hsmall] at heq
        omega
      · omega
    have hiq0 : i%q=(K%(m*q))%q := by
      simp only [i, Nat.mod_mod_of_dvd K hqn, Nat.mod_mod_of_dvd K hqp]
    have hiq : i%q=0 ∨ i%q=q-1 := by
      rw [hiq0]
      rcases hKq with hk | hk
      · exact Or.inl (by simp [hk])
      · exact Or.inr (hk ▸ hmod_pred)
    change start ≤ i at hlo
    change i < start+(q+1) at hhi
    have hiB : i=B-1 ∨ i=B := two_offsets hqq hBq (by omega) hlo (by omega) hiq
    have hKp : K%(m*p)=c-1 ∨ K%(m*p)=c := by
      rcases hiB with hi | hi
      · have hincN : (K+1)%n=B := by
          rw [← Nat.mod_add_mod K n, show K%n=i by rfl, hi,
            show B-1+1=B by omega, Nat.mod_eq_of_lt (by omega : B < n)]
        have hincQ : (K+1)%(m*q)=0 := by
          rcases hKq with hk | hk
          · have hic : i%q=0 := by rw [hiq0, hk, Nat.zero_mod]
            have hh : (i+1)%q=0 := by
              rw [hi, show B-1+1=B by omega, Nat.mod_eq_zero_of_dvd hBq]
            rw [← Nat.mod_add_mod i q, hic, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < q)] at hh
            omega
          · rw [← Nat.mod_add_mod K (m*q), hk, show m*q-1+1=m*q by omega, Nat.mod_self]
        have hdvd : m ∣ K+1 :=
          (dvd_mul_right m q).trans (Nat.dvd_of_mod_eq_zero hincQ)
        have hincP : (K+1)%(m*p)=c := lift _ (by
          rw [← Nat.mod_mod_of_dvd (K+1) hpn, hincN, hBp]) hdvd
        have hlt := Nat.mod_lt K (Nat.mul_pos hm hpp)
        rw [← Nat.mod_add_mod K (m*p)] at hincP
        by_cases hsmall : K%(m*p)+1 < m*p
        · rw [Nat.mod_eq_of_lt hsmall] at hincP
          omega
        · rw [show K%(m*p)+1=m*p by omega, Nat.mod_self] at hincP
          omega
      · have hzero : K%(m*q)=0 := by
          rcases hKq with hk | hk
          · exact hk
          · rw [hi, Nat.mod_eq_zero_of_dvd hBq, hk, hmod_pred] at hiq0
            omega
        have hdvd : m ∣ K := (dvd_mul_right m q).trans (Nat.dvd_of_mod_eq_zero hzero)
        exact Or.inr (lift _ (by rw [← Nat.mod_mod_of_dvd K hpn, show K%n=i by rfl, hi, hBp]) hdvd)
    have rP : R j ≤ d := by
      have hh := hR j (by omega)
      dsimp [d]
      omega
    have rPprev : R (j-1) ≤ d+1 := by
      have hh := hR (j-1) (by omega)
      dsimp [d]
      omega
    have eqP := step (j-1) (m*p) (by simpa only [show j-1+1=j by omega] using hpStep)
    rw [show j-1+1=j by omega, ← Nat.mod_add_mod K (m*p),
      Nat.mod_eq_of_lt (by omega : K%(m*p)+R (j-1) < m*p),
      Nat.mod_eq_of_lt (by omega : R j < m*p)] at eqP
    omega

private theorem close_factor_obstruction {n p q m j : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hpq : p < q) (hj : 0 < j) (hjlt : j < q)
    (hgap : q-j+2 < p) (hclose : 2*(q-j)+4 ≤ m*p) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n) (hpStep : m*p ∣ n-j) (hqStep : m*q ∣ n-q)
    (lift : ∀ u : ℕ, u%p=q-j+2 → m ∣ u → u%(m*p)=q-j+2) : InA119486 n := by
  obtain ⟨B, hBlarge, hBn, hBp, hBq⟩ :=
    coprime_offset hn (by omega : 0 < q-j+2) hgap (by omega) hcop hpn hqn
  have hres : (q-j+2)%p = q-j+2 := Nat.mod_eq_of_lt hgap
  exact forward_rank_obstruction hn hm (by omega) hj hjlt (by omega) (by omega)
    hBlarge hBn (hres.symm ▸ hBp) hBq hpn hqn hpStep hqStep
    (fun u hu hm' => lift u (hres ▸ hu) hm')

theorem counting_out_close_factors {n p q : ℕ} (hn : 0 < n)
    (hpq : p < q) (hclose : 2*(q-p)+4 ≤ p) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n := by
  apply close_factor_obstruction (m := 1) (j := p) hn (by decide) hpq (by omega)
    hpq (by omega) (by simpa using hclose) hcop hpn hqn
  · simpa using Nat.dvd_sub hpn dvd_rfl
  · simpa using Nat.dvd_sub hqn dvd_rfl
  · intro u hu _
    simpa using hu

private theorem doubled_divisor {n p : ℕ} (hn : Odd n) (hp : Odd p) (hpn : p ∣ n) :
    2*p ∣ n-p := by
  apply hp.coprime_two_left.mul_dvd_of_dvd_of_dvd _ (Nat.dvd_sub hpn dvd_rfl)
  rcases hn with ⟨a, ha⟩
  rcases hp with ⟨b, hb⟩
  omega

-- The even lift of an even residue modulo an odd p keeps the same residue.
private theorem even_lift {u p x : ℕ} (hp : Odd p) (hx : 2 ∣ x) (hxp : x < p)
    (hu : u%p=x) (heu : 2 ∣ u) : u%(2*p)=x := by
  let r := u%(2*p)
  have hr : r < 2*p := Nat.mod_lt _ (by omega)
  have hrp : r%p=x := (Nat.mod_mod_of_dvd u (dvd_mul_left p 2)).trans hu
  have hre : r%2=0 :=
    (Nat.mod_mod_of_dvd u (dvd_mul_right 2 p)).trans (Nat.mod_eq_zero_of_dvd heu)
  by_cases hsmall : r < p
  · rwa [Nat.mod_eq_of_lt hsmall] at hrp
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ r),
      Nat.mod_eq_of_lt (by omega : r-p < p)] at hrp
    obtain ⟨a, ha⟩ := hp
    omega

theorem counting_out_odd_close_factors {n p q : ℕ} (hn : Odd n)
    (hp : Odd p) (hq : Odd q) (hpq : p < q) (hgap : q-p+2 < p) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n := by
  have hnpos : 0 < n := by obtain ⟨a, ha⟩ := hn; omega
  have he : 2 ∣ q-p+2 := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    omega
  exact close_factor_obstruction hnpos (m := 2) (j := p) (by decide) hpq (by omega)
    hpq hgap (by omega) hcop hpn hqn (doubled_divisor hn hp hpn) (doubled_divisor hn hq hqn)
    (fun _ hu hev => even_lift hp he hgap hu hev)

-- The final removal can instead be just after the critical removal q.
private theorem reverse_rank_obstruction {n p q d m B c : ℕ} (hn : 0 < n)
    (hcLo : d+2 ≤ c) (hcHi : c+d+1 < m*p) (hwidth : 3*d+2 < q)
    (hBlarge : q ≤ B) (hBn : B+q ≤ n) (hBp : B%p = c%p) (hBq : q ∣ B)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (hpStep : m*p ∣ n-(q+d)) (hqStep : m*q ∣ n-q)
    (lift : ∀ u : ℕ, u%p = c%p → m ∣ u → u%(m*p) = c) : InA119486 n := by
  let start := B-q+d+1
  let L := q+d
  have hfit : start+(L+1) ≤ n := by dsimp [start,L]; omega
  refine ⟨by omega, Finset.Icc (start+1) (start+(L+1)), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · intro h
    obtain ⟨k, _, heq⟩ := h
    have hcard : (Finset.Icc (start+1) (start+(L+1))).card=L+1 := by
      rw [Nat.card_Icc]
      omega
    rw [hcard] at heq
    obtain ⟨R, hlo, hhi, _, hR, hstep⟩ := block_ranks (by omega : 0 < L+1) hfit heq
    let K := k-1
    let i := K%n
    change start ≤ i at hlo
    change i < start+(L+1) at hhi
    have step (j k' : ℕ) (hj : 0 < j) (hk' : k' ∣ n-j) :
        K+R (j-1) ≡ R j [MOD k'] := by
      change (K+R (j-1))%k' = R j%k'
      have hh := hstep (j-1)
      rw [show j-1+1=j by omega] at hh
      rw [hh, Nat.mod_mod_of_dvd _ hk']
    let e := R (L-1)
    have he : e ≤ 1 := by have hh := hR (L-1) (by omega); dsimp [e]; omega
    have hlast : R L=0 := by have hh := hR L (by omega); omega
    let U := K+e
    have hU : m*p ∣ U := by
      have hh := step L (m*p) (by dsimp [L]; omega) hpStep
      rw [hlast] at hh
      exact Nat.modEq_zero_iff_dvd.mp hh
    let a := R (q-1)
    let b := R q
    have ha : a ≤ d+1 := by have hh := hR (q-1) (by dsimp [L]; omega); dsimp [a,L] at *; omega
    have hb : b ≤ d := by have hh := hR q (by dsimp [L]; omega); dsimp [b,L] at *; omega
    let V := K+a-b
    have hiab : b ≤ i+a := by dsimp [start] at hlo; omega
    have hK := Nat.mod_add_div K n
    change i+n*(K/n)=K at hK
    have hV : m*q ∣ V := by
      have hh : K+a ≡ b [MOD m*q] := step q (m*q) (by omega) hqStep
      have hz := Nat.ModEq.sub (show b ≤ K+a by omega) (le_rfl : b ≤ b) hh (Nat.ModEq.refl b)
      exact Nat.modEq_zero_iff_dvd.mp (by simpa only [Nat.sub_self] using hz)
    have hVq : q ∣ V := (dvd_mul_left q m).trans hV
    have hVeq : V%n = i+a-b := by
      have hl : i+a-b < n := by dsimp [start,L] at hhi; omega
      have hh : V=(i+a-b)+n*(K/n) := by dsimp only [V]; omega
      rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have hVB : V%n=B := by
      have hdvd : q ∣ V%n := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.mod_mod_of_dvd _ hqn, Nat.mod_eq_zero_of_dvd hVq]
      have hbds : B-q < V%n ∧ V%n < B+q := by
        rw [hVeq]
        dsimp [start,L] at hlo hhi
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · have := Nat.le_of_dvd (show 0 < B-V%n by omega) (Nat.dvd_sub hBq hdvd)
        omega
      · have := Nat.le_of_dvd (show 0 < V%n-B by omega) (Nat.dvd_sub hdvd hBq)
        omega
    have hvp : V%(m*p)=c := lift _ (by
      rw [← Nat.mod_mod_of_dvd V hpn, hVB, hBp]) ((dvd_mul_right m q).trans hV)
    have heq : U+a=V+(b+e) := by dsimp [U,V]; omega
    have hmU := congrArg (fun t : ℕ => t%(m*p)) heq
    change (U+a)%(m*p)=(V+(b+e))%(m*p) at hmU
    rw [← Nat.mod_add_mod U (m*p), Nat.mod_eq_zero_of_dvd hU, Nat.zero_add,
      ← Nat.mod_add_mod V (m*p), hvp,
      Nat.mod_eq_of_lt (by omega : a < m*p),
      Nat.mod_eq_of_lt (by omega : c+(b+e) < m*p)] at hmU
    omega

private theorem reversed_factor_obstruction {n p q d m : ℕ} (hn : 0 < n)
    (hgap : d+2 < p) (hclose : 2*d+4 ≤ m*p) (hwidth : 3*d+2 < q) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (hpStep : m*p ∣ n-(q+d)) (hqStep : m*q ∣ n-q)
    (lift : ∀ u : ℕ, u%p=d+2 → m ∣ u → u%(m*p)=d+2) : InA119486 n := by
  obtain ⟨B, hBlarge, hBn, hBp, hBq⟩ :=
    coprime_offset hn (by omega : 0 < d+2) hgap (by omega) hcop hpn hqn
  have hres : (d+2)%p = d+2 := Nat.mod_eq_of_lt hgap
  exact reverse_rank_obstruction hn (by omega) (by omega) hwidth hBlarge hBn
    (hres.symm ▸ hBp) hBq hpn hqn hpStep hqStep (fun u hu hm' => lift u (hres ▸ hu) hm')

private theorem doubled_step {n p j : ℕ} (hn : Odd n) (hp : Odd p) (hj : Odd j)
    (hpn : p ∣ n) (hpj : p ∣ j) : 2*p ∣ n-j := by
  apply hp.coprime_two_left.mul_dvd_of_dvd_of_dvd _ (Nat.dvd_sub hpn hpj)
  rcases hn with ⟨a, ha⟩
  rcases hj with ⟨b, hb⟩
  omega

theorem counting_out_factor_remainder {n p q : ℕ} (hn : 0 < n)
    (hmin : 2 ≤ p) (hpq : p < q) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (h : 2*(q%p)+4 ≤ p ∨ 2*(p-q%p)+4 ≤ p) : InA119486 n := by
  let t := q/p
  let r := q%p
  let j := p*t
  let d := p-r
  let L := q+d
  have hrt : r < p := Nat.mod_lt _ (by omega)
  have hdecomp : r+j=q := Nat.mod_add_div _ _
  have hr : 0 < r := by
    by_contra! hz
    have hdiv : p ∣ q := Nat.dvd_of_mod_eq_zero (by dsimp [r] at hz; omega)
    have he := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p) hdiv
    omega
  have ht : 0 < t := by
    change 0 < q/p
    exact Nat.div_pos (by omega) (by omega)
  have hj : 0 < j := Nat.mul_pos (by omega) ht
  have hjp : p ∣ j := dvd_mul_right p t
  have hpd : L=j+p := by dsimp [L,d]; omega
  have hpL : p ∣ L := by rw [hpd]; exact Nat.dvd_add hjp dvd_rfl
  rcases h with hsmall | hdsmall
  · exact close_factor_obstruction (m := 1) hn (by decide) hpq hj (by omega)
      (by omega) (by omega) hcop hpn hqn
      (by simpa using Nat.dvd_sub hpn hjp) (by simpa using Nat.dvd_sub hqn dvd_rfl)
      (fun _ hu _ => by simpa using hu)
  · have hwidth : 3*d+2 < q := by
      have hmul : p ≤ j := Nat.le_mul_of_pos_right _ ht
      dsimp [d] at *
      omega
    exact reversed_factor_obstruction (m := 1) hn
      (by omega) (by simpa using hdsmall) hwidth hcop hpn hqn
      (by simpa using Nat.dvd_sub hpn hpL) (by simpa using Nat.dvd_sub hqn dvd_rfl)
      (fun _ hu _ => by simpa using hu)

theorem counting_out_odd_two_coprime_factors {n p q : ℕ} (hn : Odd n)
    (hp : Odd p) (hq : Odd q) (hmin : 7 ≤ p) (hpq : p < q) (hcop : p.Coprime q)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n := by
  let t := q/p
  let r := q%p
  let j := p*t
  let d := p-r
  let L := q+d
  have hnpos : 0 < n := by obtain ⟨a, ha⟩ := hn; omega
  have hrt : r < p := Nat.mod_lt _ (by omega)
  have hdecomp : r+j=q := Nat.mod_add_div _ _
  have hr : 0 < r := by
    by_contra! hz
    have hdiv : p ∣ q := Nat.dvd_of_mod_eq_zero (by dsimp [r] at hz; omega)
    have he := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p) hdiv
    omega
  have ht : 0 < t := by
    change 0 < q/p
    exact Nat.div_pos (by omega) (by omega)
  have hj : 0 < j := Nat.mul_pos (by omega) ht
  have hjp : p ∣ j := dvd_mul_right p t
  have hpd : L=j+p := by dsimp [L,d]; omega
  have hpL : p ∣ L := by rw [hpd]; exact Nat.dvd_add hjp dvd_rfl
  have hjgap : q-j=r := by omega
  by_cases hsmall : 2*r+4 ≤ p
  · exact counting_out_factor_remainder hnpos (by omega) hpq hcop hpn hqn (Or.inl hsmall)
  by_cases hdsmall : 2*d+4 ≤ p
  · exact counting_out_factor_remainder hnpos (by omega) hpq hcop hpn hqn (Or.inr hdsmall)
  rcases Nat.even_or_odd t with htEven | htOdd
  · have hjEven : Even j := htEven.mul_left p
    have hLOdd : Odd L := hpd ▸ hjEven.add_odd hp
    have hrOdd : Odd r := by
      obtain ⟨a, ha⟩ := hq
      obtain ⟨b, hb⟩ := hjEven
      exact ⟨a-b, by omega⟩
    have hgap : d+2 < p := by
      obtain ⟨a, ha⟩ := hrOdd
      dsimp [d]
      omega
    have hwidth : 3*d+2 < q := by
      have ht2 : 2 ≤ t := by obtain ⟨a, ha⟩ := htEven; omega
      have hj2 : 2*p ≤ j := by
        change 2*p ≤ p*t
        rw [Nat.mul_comm 2 p]
        exact Nat.mul_le_mul_left _ ht2
      dsimp [d]
      omega
    have ed : 2 ∣ d+2 := by
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hrOdd
      dsimp [d]
      omega
    exact reversed_factor_obstruction (m := 2) hnpos
      hgap (by omega) hwidth hcop hpn hqn
      (doubled_step hn hp hLOdd hpn hpL) (doubled_divisor hn hq hqn)
      (fun _ hu hev => even_lift hp ed hgap hu hev)
  · have hjOdd : Odd j := hp.mul htOdd
    have er : 2 ∣ r := by
      obtain ⟨a, ha⟩ := hq
      obtain ⟨b, hb⟩ := hjOdd
      omega
    have hgap : r+2 < p := by
      obtain ⟨a, ha⟩ := hp
      dsimp [d] at hdsmall
      omega
    have erw : 2 ∣ q-j+2 := by rw [hjgap]; omega
    exact close_factor_obstruction (m := 2) hnpos (by decide) hpq hj (by omega)
      (by omega) (by omega) hcop hpn hqn
      (doubled_step hn hp hjOdd hpn hjp) (doubled_divisor hn hq hqn)
      (fun _ hu hev => even_lift hp erw (by omega) hu hev)

theorem counting_out_odd_two_primes {n p q : ℕ} (hn : Odd n)
    (hp : p.Prime) (hq : q.Prime) (hmin : 7 ≤ p) (hpq : p < q)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n := by
  have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
  have hqmod := hq.eq_two_or_odd.resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2, by omega⟩
  have hqodd : Odd q := ⟨q/2, by omega⟩
  exact counting_out_odd_two_coprime_factors hn hpodd hqodd hmin hpq
    ((Nat.coprime_primes hp hq).2 (Nat.ne_of_lt hpq)) hpn hqn

-- With the small-prime cases set aside, a failed odd case would be a prime power.
theorem counting_out_odd_or_prime_power {n p : ℕ} (hn : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    InA119486 n ∨ IsPrimePow n := by
  by_cases h : InA119486 n
  · exact Or.inl h
  · right
    rw [isPrimePow_iff_unique_prime_dvd]
    refine ⟨p, ⟨hp,hpn⟩, ?_⟩
    have large (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) : 7 ≤ q := by
      by_contra! hsmall
      have ht := hq.two_le
      have hs : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨a, ha⟩ := hn
        omega
      · exact h3 hqn
      · exact (by decide : ¬ Nat.Prime 4) hq
      · exact h5 hqn
      · exact (by decide : ¬ Nat.Prime 6) hq
    intro q hq
    rcases lt_trichotomy p q with hlt | heq | hgt
    · exact False.elim (h (counting_out_odd_two_primes hn hp hq.1 (large p hp hpn)
        hlt hpn hq.2))
    · exact heq.symm
    · exact False.elim (h (counting_out_odd_two_primes hn hq.1 hp (large q hq.1 hq.2)
        hgt hq.2 hpn))

theorem counting_out_two_primes {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hmin : 7 ≤ p) (hpq : p < q)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n := by
  rcases Nat.even_or_odd n with he | ho
  · have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
    have hqmod := hq.eq_two_or_odd.resolve_left (by omega)
    have hpodd : Odd p := ⟨p/2, by omega⟩
    have hqodd : Odd q := ⟨q/2, by omega⟩
    have hcop := (Nat.coprime_primes hp hq).2 (Nat.ne_of_lt hpq)
    have h2n : 2 ∣ n := by obtain ⟨a, ha⟩ := he; omega
    have h2pn := hpodd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2n hpn
    have h2qn := hqodd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2n hqn
    have hcopRight : p.Coprime (2*q) :=
      Nat.coprime_mul_iff_right.mpr ⟨hpodd.coprime_two_left.symm, hcop⟩
    have hcopLeft : (2*p).Coprime q :=
      Nat.coprime_mul_iff_left.mpr ⟨hqodd.coprime_two_left, hcop⟩
    by_cases hr : 2*(q%p)+4 ≤ p ∨ 2*(p-q%p)+4 ≤ p
    · exact counting_out_factor_remainder hn (by omega) hpq hcop hpn hqn hr
    have doubledRemainder : (2*q)%p = (2*(q%p))%p := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (show 2 < p by omega)]
    by_cases hp7 : p=7
    · subst p
      by_cases hr25 : q%7=2 ∨ q%7=5
      · have hq9 : q ≠ 9 := by
          rintro rfl
          exact (by decide : ¬ Nat.Prime 9) hq
        have hq14 : 14 < q := by omega
        have hmod := Nat.mod_mod_of_dvd q (by decide : 7 ∣ 14)
        exact counting_out_factor_remainder hn (by decide) hq14 hcopLeft h2pn hqn
          (by omega)
      · simp only [not_or] at hr25 hr
        have hr34 : q%7=3 ∨ q%7=4 := by omega
        refine counting_out_factor_remainder hn (by decide) (by omega) hcopRight
          hpn h2qn ?_
        rw [doubledRemainder]
        rcases hr34 with h | h <;> rw [h] <;> decide
    · have hp9 : p ≠ 9 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 9) hp
      have hp11 : 11 ≤ p := by omega
      have hrlt : q%p < p := Nat.mod_lt _ (by omega)
      refine counting_out_factor_remainder hn (by omega) (by omega) hcopRight hpn h2qn ?_
      rw [doubledRemainder]
      by_cases hrHalf : 2*(q%p) < p
      · rw [Nat.mod_eq_of_lt hrHalf]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*(q%p)),
          Nat.mod_eq_of_lt (by omega : 2*(q%p)-p < p)]
        omega
  · exact counting_out_odd_two_primes ho hp hq hmin hpq hpn hqn

theorem counting_out_266 : InA119486 266 :=
  counting_out_two_primes (p := 7) (q := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem counting_out_374 : InA119486 374 :=
  counting_out_two_primes (p := 11) (q := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem counting_out_dvd_eight {n p : ℕ} (hn : 0 < n)
    (hp : Odd p) (hmin : 7 ≤ p) (h8 : 8 ∣ n) (hpn : p ∣ n)
    (hrem : p%8 = 1 ∨ p%8 = 7) : InA119486 n := by
  have hc : (8 : ℕ).Coprime p := hp.coprime_two_left.pow_left 3
  by_cases hp7 : p = 7
  · subst p
    exact counting_out_factor_remainder hn (by decide) (by decide) hc.symm hpn h8
      (by decide)
  · have hlarge : 8 < p := by obtain ⟨a, ha⟩ := hp; omega
    exact counting_out_factor_remainder hn (by decide) hlarge hc h8 hpn (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem table_176 :
    ∀ u : Fin 1540, 1 ≤ u.val % 44 → u.val % 44 ≤ 12 →
    (u.val % 28 ≤ 3 ∨ 24 ≤ u.val % 28) →
    (u.val % 55 = 0 ∨ u.val % 55 = 54) →
    10 < (u.val % 35 + (u.val % 44 - 1)) % 35 := by
  decide

theorem block_obstruction_176 (n : ℕ) (hn : n % 1540 = 176) :
    ¬ Generated n (Finset.Icc 2 13) := by
  rintro ⟨k, _, heq⟩
  have hsize : (Finset.Icc (2 : ℕ) 13).card = 12 := by decide
  rw [hsize] at heq
  have hlarge : 13 ≤ n := by omega
  obtain ⟨R, hi, hf, hR0, hr, hstep⟩ := block_ranks (start := 1) (size := 12)
    (by decide) hlarge heq
  have h44 : 44 ∣ n := by omega
  have hfirst : (k-1)%44 = (k-1)%n := by
    rw [← Nat.mod_mod_of_dvd (k-1) h44]
    exact Nat.mod_eq_of_lt (by omega)
  have step (i d : ℕ) (hd : d ∣ n-(i+1)) :
      (k-1+R i)%d = R (i+1)%d := by
    rw [hstep, Nat.mod_mod_of_dvd _ hd]
  have h7 := hr 7 (by decide)
  have h8 := hr 8 (by decide)
  have h10 := hr 10 (by decide)
  have h11 := hr 11 (by decide)
  have e8 := step 7 28 (by omega)
  have e11 := step 10 55 (by omega)
  change (k-1+R 7)%28 = R 8%28 at e8
  change (k-1+R 10)%55 = R 11%55 at e11
  have r28 : (k-1)%28 ≤ 3 ∨ 24 ≤ (k-1)%28 := by
    rw [← Nat.mod_add_mod (k-1) 28 (R 7), Nat.mod_eq_of_lt (by omega : R 8 < 28)] at e8
    by_cases hw : (k-1)%28+R 7 < 28
    · rw [Nat.mod_eq_of_lt hw] at e8
      omega
    · omega
  have r55 : (k-1)%55 = 0 ∨ (k-1)%55 = 54 := by
    have hzero : R 11 = 0 := by omega
    rw [← Nat.mod_add_mod (k-1) 55 (R 10), hzero, Nat.zero_mod] at e11
    have hmod : (k-1)%55 < 55 := Nat.mod_lt _ (by decide)
    omega
  let u : Fin 1540 := ⟨(k-1)%1540, Nat.mod_lt _ (by decide)⟩
  have m44 : u.val % 44 = (k-1)%44 := Nat.mod_mod_of_dvd _ (by decide)
  have m28 : u.val % 28 = (k-1)%28 := Nat.mod_mod_of_dvd _ (by decide)
  have m55 : u.val % 55 = (k-1)%55 := Nat.mod_mod_of_dvd _ (by decide)
  have m35 : u.val % 35 = (k-1)%35 := Nat.mod_mod_of_dvd _ (by decide)
  have bad := table_176 u (by rw [m44, hfirst]; exact hi)
    (by rw [m44, hfirst]; omega) (by rwa [m28]) (by rwa [m55])
  have h1 := hr 1 (by decide)
  have e1 := step 0 35 (by omega)
  change (k-1+R 0)%35 = R 1%35 at e1
  rw [m35, m44, hfirst, ← hR0, Nat.mod_add_mod (k-1) 35 (R 0), e1,
    Nat.mod_eq_of_lt (by omega : R 1 < 35)] at bad
  omega

theorem counting_out_176_family (n : ℕ) (hn : n % 1540 = 176) : InA119486 n := by
  refine ⟨by omega, Finset.Icc 2 13, ?_, block_obstruction_176 n hn⟩
  intro i hi
  rw [Finset.mem_Icc] at hi ⊢
  omega

theorem counting_out_176 : InA119486 176 := counting_out_176_family 176 (by decide)

theorem counting_out_dvd_sixteen {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hmin : 7 ≤ p) (hp11 : p ≠ 11)
    (h16 : 16 ∣ n) (hpn : p ∣ n) : InA119486 n := by
  have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2, by omega⟩
  have h8 : 8 ∣ n := (by decide : 8 ∣ 16).trans h16
  have hc8 : (8 : ℕ).Coprime p := hpodd.coprime_two_left.pow_left 3
  have hc16 : (16 : ℕ).Coprime p := hpodd.coprime_two_left.pow_left 4
  by_cases hp7 : p = 7
  · subst p
    exact counting_out_factor_remainder hn (by decide) (by decide) hc8.symm hpn h8
      (by decide)
  by_cases hp13 : p = 13
  · subst p
    exact counting_out_factor_remainder hn (by decide) (by decide) hc16.symm hpn h16
      (by decide)
  have hp9 : p ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hp
  have hp15 : p ≠ 15 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 15) hp
  have hlarge : 16 < p := by omega
  by_cases hr : 2*(p%16)+4 ≤ 16 ∨ 2*(16-p%16)+4 ≤ 16
  · exact counting_out_factor_remainder hn (by decide) hlarge hc16 h16 hpn hr
  · have hmod := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 16)
    exact counting_out_dvd_eight hn hpodd hmin h8 hpn (by omega)

theorem counting_out_dvd_thirty_two {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hmin : 7 ≤ p) (h32 : 32 ∣ n) (hpn : p ∣ n) : InA119486 n := by
  by_cases hp11 : p = 11
  · subst p
    exact counting_out_factor_remainder hn (by decide) (by decide) (by decide)
      hpn h32 (by decide)
  · exact counting_out_dvd_sixteen hn hp hmin hp11 ((by decide : 16 ∣ 32).trans h32) hpn

theorem counting_out_dvd_eight_and_odd_square {n p : ℕ} (hn : 0 < n)
    (hp : Odd p) (hmin : 3 ≤ p) (h8 : 8 ∣ n) (hpn : p^2 ∣ n) : InA119486 n := by
  have hc : (8 : ℕ).Coprime (p^2) := (hp.coprime_two_left.pow_left 3).pow_right 2
  have hh : 8 < p^2 := calc
    8 < 3^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left hmin 2
  have hrem : (p^2)%8 = 1 := by
    have hr : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by
      obtain ⟨a, ha⟩ := hp
      omega
    rw [pow_two, Nat.mul_mod]
    rcases hr with hr | hr | hr | hr <;> rw [hr]
  exact counting_out_factor_remainder hn (by decide) hh hc h8 hpn (by rw [hrem]; decide)

-- The moduli may share factors when an explicit block offset has the desired residue.
private theorem rank_obstruction_of_adjacent_multiple {n p q d B c : ℕ} (hn : 0 < n)
    (hd : 0 < d) (hcLo : d+2 ≤ c) (hcHi : c+d+1 < p) (hwidth : 3*d+2 < q)
    (hBlarge : q ≤ B) (hBn : B+q ≤ n) (hBp : B%p = c) (hBq : q ∣ B)
    (hpn : p ∣ n) (hqn : q ∣ n) (hsides : p ∣ q-d ∨ p ∣ q+d) : InA119486 n := by
  have hres : c%p = c := Nat.mod_eq_of_lt (by omega)
  have hBp' : B%p = c%p := hBp.trans hres.symm
  rcases hsides with hleft | hright
  · exact forward_rank_obstruction (m := 1) (j := q-d) hn (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) hBlarge hBn hBp' hBq hpn hqn
      (by simpa using Nat.dvd_sub hpn hleft) (by simpa using Nat.dvd_sub hqn dvd_rfl)
      (fun _ hu _ => by simpa [hres] using hu)
  · exact reverse_rank_obstruction (m := 1) (d := d) hn hcLo (by simpa using hcHi)
      hwidth hBlarge hBn hBp' hBq hpn hqn
      (by simpa using Nat.dvd_sub hpn hright) (by simpa using Nat.dvd_sub hqn dvd_rfl)
      (fun _ hu _ => by simpa [hres] using hu)

theorem counting_out_dvd_eight_odd_factor {n p : ℕ} (hn : 0 < n)
    (hp : Odd p) (hmin : 5 ≤ p) (h8 : 8 ∣ n) (hpn : p ∣ n) : InA119486 n := by
  have hc : (8 : ℕ).Coprime p := hp.coprime_two_left.pow_left 3
  have h8p := hc.mul_dvd_of_dvd_of_dvd h8 hpn
  have h2p : 2*p ∣ n := (show 2*p ∣ 8*p from ⟨4, by omega⟩).trans h8p
  have h2p4p : 2*p ∣ 4*p := ⟨2, by omega⟩
  have hp8 : 8 ∣ 2*p-2 ∨ 8 ∣ 2*p+2 := by
    obtain ⟨a, ha⟩ := hp
    omega
  have hB : (4*p)%8 = 4 := by
    obtain ⟨a, ha⟩ := hp
    omega
  exact rank_obstruction_of_adjacent_multiple (d := 2) hn (by decide) (by decide)
    (by decide) (by omega) (by omega) (by have := Nat.le_of_dvd hn h8p; omega) hB h2p4p h8 h2p hp8

theorem counting_out_dvd_four_and_odd_square {n p : ℕ} (hn : 0 < n)
    (hp : Odd p) (hmin : 5 ≤ p) (h4 : 4 ∣ n) (hpn : p^2 ∣ n) : InA119486 n := by
  have hc : (4 : ℕ).Coprime (p^2) := (hp.coprime_two_left.pow_left 2).pow_right 2
  have h4square := hc.mul_dvd_of_dvd_of_dvd h4 hpn
  have hpSq : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right p p
  have h4p : 4*p ∣ n := (Nat.mul_dvd_mul_left 4 hpSq).trans h4square
  have hsize : 5*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hmin
  have hpmod : 4 ∣ p-1 ∨ 4 ∣ p+1 := by
    obtain ⟨a, ha⟩ := hp
    omega
  have hsides : 4*p ∣ p^2-p ∨ 4*p ∣ p^2+p := by
    rcases hpmod with hl | hr
    · left
      simpa only [Nat.mul_comm p 4, Nat.mul_sub, Nat.mul_one, pow_two]
        using Nat.mul_dvd_mul_left p hl
    · right
      simpa only [Nat.mul_comm p 4, Nat.mul_add, Nat.mul_one, pow_two]
        using Nat.mul_dvd_mul_left p hr
  have hB : (2*p^2)%(4*p) = 2*p := by
    have he : 2*p%4 = 2 := by obtain ⟨a, ha⟩ := hp; omega
    rw [show 2*p^2 = (2*p)*p by rw [pow_two, Nat.mul_assoc], Nat.mul_mod_mul_right,
      he]
  exact rank_obstruction_of_adjacent_multiple hn (d := p) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by have := Nat.le_of_dvd hn h4square; omega)
    hB (dvd_mul_left _ _) h4p hpn hsides

theorem counting_out_88 : InA119486 88 :=
  counting_out_dvd_eight_odd_factor (p := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem counting_out_196 : InA119486 196 :=
  counting_out_dvd_four_and_odd_square (p := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Every circle whose size is 4p modulo 12p has the same rank obstruction.
theorem counting_out_four_odd_progression {n p : ℕ} (hp : Odd p) (hmin : 7 ≤ p)
    (hp9 : p ≠ 9)
    (hge : 4*p ≤ n) (hperiod : 12*p ∣ n-4*p) : InA119486 n := by
  have hpmod : p%2 = 1 := by obtain ⟨a, ha⟩ := hp; omega
  have h12 : 12 ∣ n-4*p := (dvd_mul_right 12 p).trans hperiod
  have h4p : 4*p ∣ n := by
    have hd : 4*p ∣ 12*p := ⟨3, by omega⟩
    have hs := Nat.dvd_add (hd.trans hperiod) (dvd_refl (4*p))
    rwa [Nat.sub_add_cancel hge] at hs
  have h4 : 4 ∣ n := (dvd_mul_right 4 p).trans h4p
  have hpn : p ∣ n := (dvd_mul_left p 4).trans h4p
  have h3p : 3*p ∣ n-p := by
    have hd : 3*p ∣ 12*p := ⟨4, by omega⟩
    have hs := Nat.dvd_add (hd.trans hperiod) (dvd_refl (3*p))
    rwa [show n-4*p+3*p = n-p by omega] at hs
  have hB : (2*p)%4 = 6%4 := by omega
  have lift (u : ℕ) (h4u : u%4 = 6%4) (h3u : 3 ∣ u) : u%(3*4) = 6 := by omega
  by_cases h : p%4 = 3
  · have hs : 3*4 ∣ n-(p-3) := by omega
    exact forward_rank_obstruction (m := 3) (p := 4) (q := p) (j := p-3)
      (B := 2*p) (c := 6) (by omega) (by decide) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hB (dvd_mul_left p 2) h4 hpn hs h3p lift
  · have hs : 3*4 ∣ n-(p+3) := by omega
    exact reverse_rank_obstruction (m := 3) (p := 4) (q := p) (d := 3)
      (B := 2*p) (c := 6) (by omega) (by decide) (by decide) (by omega) (by omega)
      (by omega) hB (dvd_mul_left p 2) h4 hpn hs h3p lift

theorem counting_out_four_times_prime {p : ℕ} (hp : p.Prime) (hmin : 7 ≤ p) :
    InA119486 (4*p) := by
  have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2, by omega⟩
  have hp9 : p ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hp
  exact counting_out_four_odd_progression hpodd hmin hp9 le_rfl (by simp)

theorem counting_out_four_mod_eight {n : ℕ} (hn : 44 ≤ n) (h : n%8 = 4) :
    InA119486 n := by
  let q := n/4
  have he : n = 4*q := by dsimp [q]; omega
  have hq : Odd q := ⟨q/2, by dsimp [q]; omega⟩
  rw [he]
  exact counting_out_four_odd_progression hq (by dsimp [q]; omega) (by dsimp [q]; omega)
    le_rfl (by simp)

theorem counting_out_dvd_four_with_prime {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hmin : 7 ≤ p) (h4 : 4 ∣ n) (hpn : p ∣ n) : InA119486 n := by
  have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2, by omega⟩
  by_cases h8 : 8 ∣ n
  · exact counting_out_dvd_eight_odd_factor hn hpodd (by omega) h8 hpn
  · have hmod : n%8 = 4 := by omega
    by_cases hlarge : 44 ≤ n
    · exact counting_out_four_mod_eight hlarge hmod
    · have hcop : (4 : ℕ).Coprime p := hpodd.coprime_two_left.pow_left 2
      have hprod := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd h4 hpn)
      have hs : n=28 ∨ n=36 := by omega
      rcases hs with rfl | rfl
      · exact counting_out_four_times_prime (p := 7) (by decide) (by decide)
      · have hs : p=7 ∨ p=9 := by omega
        rcases hs with rfl | rfl
        · exact False.elim ((by decide : ¬ (7 : ℕ) ∣ 36) hpn)
        · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)

theorem counting_out_44 : InA119486 44 :=
  counting_out_four_times_prime (p := 11) (by decide) (by decide)

theorem counting_out_68 : InA119486 68 :=
  counting_out_four_times_prime (p := 17) (by decide) (by decide)

-- Outside the small-prime families, the remaining sizes have one odd prime
-- factor and at most two powers of two. If four divides the size, it is 4p.
theorem counting_out_or_two_pow_mul_prime_pow {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hmin : 7 ≤ p) (hpn : p ∣ n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    InA119486 n ∨ ∃ a b : ℕ, n = 2^a * p^b ∧ 0 < b ∧ a ≤ 2 ∧
      (a = 2 → b = 1) := by
  by_cases h : InA119486 n
  · exact Or.inl h
  have hprime (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) : q = 2 ∨ q = p := by
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    right
    have hlarge : 7 ≤ q := by
      by_contra! hsmall
      have ht := hq.two_le
      have hs : q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
      rcases hs with rfl | rfl | rfl | rfl
      · exact h3 hqn
      · exact (by decide : ¬ Nat.Prime 4) hq
      · exact h5 hqn
      · exact (by decide : ¬ Nat.Prime 6) hq
    rcases lt_trichotomy q p with hlt | heq | hgt
    · exact False.elim (h (counting_out_two_primes hn hq hp hlarge hlt hqn hpn))
    · exact heq
    · exact False.elim (h (counting_out_two_primes hn hp hq hmin hgt hpn hqn))
  let a := n.factorization 2
  let b := n.factorization p
  have hsubset : n.primeFactors ⊆ ({2, p} : Finset ℕ) := by
    intro q hq
    obtain ⟨hq, hqn, _⟩ := Nat.mem_primeFactors.mp hq
    exact Finset.mem_insert.mpr ((hprime q hq hqn).imp_right Finset.mem_singleton.mpr)
  have hf : n = 2^a * p^b := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    calc
      ∏ q ∈ n.primeFactors, q ^ n.factorization q =
          ∏ q ∈ ({2, p} : Finset ℕ), q ^ n.factorization q := by
        apply Finset.prod_subset hsubset
        intro q _ hq
        rw [Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hq),
          pow_zero]
      _ = 2^a * p^b := by simp [Finset.prod_insert, show 2 ≠ p by omega, a, b]
  have hb := hp.factorization_pos_of_dvd hn.ne' hpn
  have htwo (k : ℕ) (hk : k ≤ a) : 2^k ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').2 hk
  have hpmod := hp.eq_two_or_odd.resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2, by omega⟩
  refine Or.inr ⟨a, b, hf, hb, ?_, ?_⟩
  · by_contra! ha
    exact h (counting_out_dvd_eight_odd_factor hn hpodd (by omega) (htwo 3 ha) hpn)
  · intro ha
    by_contra hb1
    have hpsq : p^2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').2 (by
      change 2 ≤ b
      change 0 < b at hb
      omega)
    exact h (counting_out_dvd_four_and_odd_square hn hpodd (by omega) (htwo 2 ha.ge) hpsq)

-- For sizes coprime to 15 satisfying the conjecture's size bound, only
-- odd prime powers and their doubles remain.
theorem counting_out_or_prime_power_or_double {n p : ℕ}
    (hp : p.Prime) (hmin : 7 ≤ p) (hpn : p ∣ n) (hsize : 2*p < n)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    InA119486 n ∨ ∃ b : ℕ, 2 ≤ b ∧ (n = p^b ∨ n = 2*p^b) := by
  rcases counting_out_or_two_pow_mul_prime_pow (by omega) hp hmin hpn h3 h5 with
    h | ⟨a, b, he, hb, ha, hb1⟩
  · exact Or.inl h
  · have hac : a = 2 ∨ a ≤ 1 := by omega
    rcases hac with rfl | hain
    · left
      rw [he, hb1 rfl, pow_one]
      exact counting_out_four_times_prime hp hmin
    · have hcases : a=0 ∨ a=1 := by omega
      have hf : n = p^b ∨ n = 2*p^b := by
        rcases hcases with rfl | rfl
        · exact Or.inl (by simpa using he)
        · exact Or.inr (by simpa using he)
      have hb2 : 2 ≤ b := by
        by_contra! hh
        have hb' : b=1 := by omega
        rw [hb', pow_one] at hf
        rcases hf with hf | hf <;> omega
      exact Or.inr ⟨b, hb2, hf⟩

theorem counting_out_close_primes {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hclose : 2*(q-p)+4 ≤ p)
    (hpn : p ∣ n) (hqn : q ∣ n) : InA119486 n :=
  counting_out_close_factors hn hpq hclose
    ((Nat.coprime_primes hp hq).2 (Nat.ne_of_lt hpq)) hpn hqn

theorem counting_out_multiples_143 {n : ℕ} (hn : 0 < n) (h : 143 ∣ n) :
    InA119486 n :=
  counting_out_close_primes hn (p := 11) (q := 13)
    (by decide) (by decide) (by decide) (by decide)
    ((by decide : 11 ∣ 143).trans h) ((by decide : 13 ∣ 143).trans h)

theorem counting_out_odd_multiples_187 {n : ℕ} (hn : Odd n) (h : 187 ∣ n) :
    InA119486 n :=
  counting_out_odd_close_factors hn (p := 11) (q := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ((by decide : 11 ∣ 187).trans h) ((by decide : 17 ∣ 187).trans h)

theorem counting_out_odd_multiples_209 {n : ℕ} (hn : Odd n) (h : 209 ∣ n) :
    InA119486 n :=
  counting_out_odd_close_factors hn (p := 11) (q := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ((by decide : 11 ∣ 209).trans h) ((by decide : 19 ∣ 209).trans h)

theorem counting_out_161 : InA119486 161 :=
  counting_out_odd_two_primes (p := 7) (q := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem counting_out_341 : InA119486 341 :=
  counting_out_odd_two_primes (p := 11) (q := 31)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


-- A token is one selected player or a run of unselected players.
private def expandGaps (w : List (Option ℕ)) : List Bool :=
  w.flatMap fun t => t.elim [true] (fun g => List.replicate g false)

private theorem expandGaps_append (a b : List (Option ℕ)) :
    expandGaps (a++b) = expandGaps a ++ expandGaps b := List.flatMap_append

private theorem expandGaps_none (w : List (Option ℕ)) :
    expandGaps (none::w) = true :: expandGaps w := rfl

private theorem expandGaps_some (g : ℕ) (w : List (Option ℕ)) :
    expandGaps (some g::w) = List.replicate g false ++ expandGaps w := rfl

private theorem expandGaps_replicate (n : ℕ) :
    expandGaps (List.replicate n none) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, expandGaps_none, ih, List.replicate_succ]

private theorem expandGaps_length_of_no_mark (w : List (Option ℕ))
    (h : none ∉ w) : (expandGaps w).length = (w.filterMap id).sum := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases t with
    | none => exact (h List.mem_cons_self).elim
    | some g =>
      have hw : none ∉ w := fun hh => h (List.mem_cons_of_mem _ hh)
      rw [expandGaps_some, List.length_append, List.length_replicate, ih hw]
      rfl

private theorem selected_token (w : List (Option ℕ)) (i : ℕ)
    (h : (expandGaps w).getD i false = true) :
    ∃ pre post, w = pre ++ none :: post ∧ i = (expandGaps pre).length := by
  induction w generalizing i with
  | nil => simp [expandGaps] at h
  | cons t w ih =>
    cases t with
    | none =>
      cases i with
      | zero => exact ⟨[], w, rfl, rfl⟩
      | succ i =>
        rw [expandGaps_none, List.getD_cons_succ] at h
        obtain ⟨pre, post, hw, hi⟩ := ih i h
        exact ⟨none::pre, post, by simp [hw], by simp [expandGaps_none, hi]⟩
    | some g =>
      rw [expandGaps_some] at h
      have hle : g ≤ i := by
        by_contra! hs
        rw [List.getD_append _ _ _ _ (by simpa using hs), List.getD_replicate false hs] at h
        contradiction
      rw [List.getD_append_right _ _ _ _ (by simpa using hle), List.length_replicate] at h
      obtain ⟨pre, post, hw, hi⟩ := ih (i-g) h
      refine ⟨some g::pre, post, by simp [hw], ?_⟩
      simp only [expandGaps_some, List.length_append, List.length_replicate]
      omega

private theorem cut_split (a b : List Bool) (x : Bool) :
    cut (a ++ x :: b) a.length = b ++ a := by
  unfold cut
  rw [List.take_left, List.drop_length_add_append]
  rfl

private theorem final_gap_residue {k fuel t : ℕ} (ht : 0 < t) (hf : t ≤ fuel)
    (w : List (Option ℕ)) (hw : w.count none = t)
    (play : ∀ x ∈ (marks k fuel (expandGaps w)).take t, x = true) :
    ∃ gs : List ℕ, List.Subperm gs (w.filterMap id) ∧
      (k-1)%((expandGaps w).length-(t-1)) = gs.sum := by
  induction t generalizing fuel w with
  | zero => omega
  | succ t ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1, by omega⟩
    have hn : expandGaps w ≠ [] := by
      have hmem : none ∈ w := List.count_pos_iff.mp (by omega)
      intro he
      obtain ⟨a, b, hab⟩ := List.append_of_mem hmem
      rw [hab, expandGaps_append, expandGaps_none] at he
      simp at he
    let j := (k-1)%(expandGaps w).length
    rw [marks, if_neg hn, List.take_succ_cons] at play
    obtain ⟨pre, post, hw', hj⟩ := selected_token w j (play _ List.mem_cons_self)
    have hc : cut (expandGaps w) j = expandGaps (post++pre) := by
      rw [hw', expandGaps_append, expandGaps_none, hj, cut_split, expandGaps_append]
    have hcount : (post++pre).count none = t := by
      simp [hw', List.count_append] at hw ⊢
      omega
    cases t with
    | zero =>
      have hp : none ∉ pre := by
        intro hmem
        have hct := List.count_pos_iff.mpr hmem
        simp [List.count_append] at hcount
        omega
      refine ⟨pre.filterMap id, ?_, ?_⟩
      · rw [hw', List.filterMap_append]
        exact (List.sublist_append_left _ _).subperm
      · simpa only [Nat.zero_add, Nat.sub_self, Nat.sub_zero, j] using
          hj.trans (expandGaps_length_of_no_mark pre hp)
    | succ t =>
      have hnext : ∀ x ∈ (marks k f (expandGaps (post++pre))).take (t+1), x = true := by
        intro x hx
        rw [← hc] at hx
        exact play x (List.mem_cons_of_mem _ hx)
      obtain ⟨gs, hgs, he⟩ := ih (by omega) (by omega) _ hcount hnext
      have hp : List.Perm ((post++pre).filterMap id) (w.filterMap id) := by
        rw [hw', List.filterMap_append, List.filterMap_append]
        simpa using List.perm_append_comm (l₁ := post.filterMap id) (l₂ := pre.filterMap id)
      have hlen : (expandGaps (post++pre)).length + 1 = (expandGaps w).length := by
        simp only [hw', expandGaps_append, expandGaps_none, List.length_append, List.length_cons]
        omega
      refine ⟨gs, hgs.trans hp.subperm, ?_⟩
      rwa [show (expandGaps w).length-(t+1+1-1) =
        (expandGaps (post++pre)).length-(t+1-1) by omega]

private theorem sum_of_two_gaps {gs : List ℕ} {g w : ℕ}
    (hs : List.Subperm gs [g,w]) : gs.sum = 0 ∨ gs.sum = g ∨ gs.sum = w ∨ gs.sum = g+w := by
  obtain ⟨xs, hp, hsub⟩ := List.subperm_iff.mp hs
  have hl : xs.length = 2 := hp.length_eq
  obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a,b] := by
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      cases xs with
      | nil => simp at hl
      | cons b xs =>
        have hnil : xs = [] := by simpa using hl
        exact ⟨a, b, by rw [hnil]⟩
  have hgsLen := hsub.length_le
  cases gs with
  | nil => exact Or.inl rfl
  | cons x xs =>
    cases xs with
    | nil =>
      have hx : x ∈ [g,w] := hp.mem_iff.mp (hsub.subset List.mem_cons_self)
      have he : x = g ∨ x = w := by simpa using hx
      rcases he with he | he
      · exact Or.inr (Or.inl (by simpa using he))
      · exact Or.inr (Or.inr (Or.inl (by simpa using he)))
    | cons y xs =>
      have hnil : xs = [] := by
        simpa using hgsLen
      subst xs
      have he : [x,y] = [a,b] := hsub.eq_of_length rfl
      exact Or.inr (Or.inr (Or.inr (by rw [he]; simpa using hp.sum_eq)))


private def twoChosen (a b g c x : ℕ) : Bool :=
  decide ((a < x ∧ x ≤ a+b) ∨ (a+b+g < x ∧ x ≤ a+b+g+c))

private def twoGapWord (b g c : ℕ) : List (Option ℕ) :=
  List.replicate b none ++ some g :: List.replicate c none

private def twoGapStart (a b g c w : ℕ) : List Bool :=
  List.replicate a false ++ expandGaps (twoGapWord b g c) ++ List.replicate w false

private theorem expand_twoGapWord (b g c : ℕ) :
    expandGaps (twoGapWord b g c) =
    List.replicate b true ++ List.replicate g false ++ List.replicate c true := by
  rw [twoGapWord, expandGaps_append, expandGaps_some, expandGaps_replicate,
    expandGaps_replicate, List.append_assoc]

private theorem mark_two_range (a b g c w : ℕ) :
    (List.range' 1 (a+b+g+c+w)).map (twoChosen a b g c) = twoGapStart a b g c w := by
  have hh : List.range' 1 (a+b+g+c+w) =
      List.range' 1 a ++ List.range' (1+a) b ++ List.range' (1+(a+b)) g ++
      List.range' (1+(a+b+g)) c ++ List.range' (1+(a+b+g+c)) w := by
    rw [← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1,
      ← List.range'_append_1]
  rw [hh, twoGapStart, expand_twoGapWord]
  simp only [List.map_append]
  rw [map_range_const _ 1 a false, map_range_const _ (1+a) b true,
    map_range_const _ (1+(a+b)) g false, map_range_const _ (1+(a+b+g)) c true,
    map_range_const _ (1+(a+b+g+c)) w false]
  · simp only [List.append_assoc]
  all_goals
    intro x hx hy
    simp only [twoChosen, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

private theorem two_gap_mark_at {a b g c w i : ℕ}
    (hi : (twoGapStart a b g c w).getD i false = true) :
    (a ≤ i ∧ i < a+b) ∨ (a+b+g ≤ i ∧ i < a+b+g+c) := by
  have len : (List.replicate a false).length = a := List.length_replicate
  unfold twoGapStart at hi
  by_cases ha : i < a
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa [len] using ha),
      List.getD_replicate false ha] at hi
    contradiction
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simpa [len] using ha),
      len, expand_twoGapWord, List.append_assoc (List.replicate b true)] at hi
    by_cases hb : i-a < b
    · exact Or.inl ⟨by omega, by omega⟩
    · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simpa using hb),
        List.length_replicate] at hi
      by_cases hg : i-a-b < g
      · rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using hg),
          List.getD_replicate false hg] at hi
        contradiction
      · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simpa using hg),
          List.length_replicate] at hi
        by_cases hc : i-a-b-g < c
        · exact Or.inr ⟨by omega, by omega⟩
        · rw [List.getD_append_right _ _ _ _ (by simpa using hc),
            List.length_replicate] at hi
          simp at hi

private theorem two_gap_cut {a b g c w i : ℕ}
    (hi : (twoGapStart a b g c w).getD i false = true) :
    ∃ tokens : List (Option ℕ), cut (twoGapStart a b g c w) i = expandGaps tokens ∧
      tokens.count none = b+c-1 ∧ List.Perm (tokens.filterMap id) [g,a+w] := by
  have hpos := two_gap_mark_at hi
  have hcore : (expandGaps (twoGapWord b g c)).getD (i-a) false = true := by
    have hcorelen : (expandGaps (twoGapWord b g c)).length = b+g+c := by
      rw [expand_twoGapWord]
      simp [Nat.add_assoc]
    unfold twoGapStart at hi
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega),
      List.length_replicate, List.getD_append _ _ _ _ (by rw [hcorelen]; omega)] at hi
    exact hi
  obtain ⟨pre, post, hs, hloc⟩ := selected_token _ _ hcore
  have hii : i = (List.replicate a false ++ expandGaps pre).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  have ht : twoGapStart a b g c w =
      (List.replicate a false ++ expandGaps pre) ++ true ::
          (expandGaps post ++ List.replicate w false) := by
    rw [twoGapStart, hs, expandGaps_append, expandGaps_none]
    simp [List.append_assoc]
  let tokens := post ++ some (a+w) :: pre
  refine ⟨tokens, ?_, ?_, ?_⟩
  · rw [ht, hii, cut_split, expandGaps_append, expandGaps_some]
    rw [List.append_assoc (expandGaps post), ← List.append_assoc (List.replicate w false),
      List.replicate_append_replicate, Nat.add_comm w a]
  · have hn : (twoGapWord b g c).count none = b+c := by
      simp [twoGapWord, List.count_append]
    rw [hs] at hn
    simp [tokens, List.count_append] at hn ⊢
    omega
  · have hgap : pre.filterMap id ++ post.filterMap id = [g] := by
      have hh := congrArg (List.filterMap id) hs
      simpa [twoGapWord, List.filterMap_append] using hh.symm
    open List in
    calc
      List.Perm (tokens.filterMap id) ((a+w) :: (pre.filterMap id ++ post.filterMap id)) := by
        change List.Perm ((post ++ some (a+w) :: pre).filterMap id)
          ((a+w) :: (pre.filterMap id ++ post.filterMap id))
        rw [List.filterMap_append]
        change List.Perm (post.filterMap id ++ (a+w) :: pre.filterMap id)
          ((a+w) :: (pre.filterMap id ++ post.filterMap id))
        exact List.perm_append_comm
      _ ~ [g,a+w] := by rw [hgap]; exact List.Perm.swap _ _ _

private theorem getD_cut {L : List Bool} {i j : ℕ} (hj : j < L.length-1) :
    (cut L i).getD j false =
      L.getD (if j < L.length-(i+1) then i+1+j else j-(L.length-(i+1))) false := by
  unfold cut
  by_cases h : j < L.length-(i+1)
  · rw [if_pos h, List.getD_append _ _ _ _ (by simpa using h)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (by simpa using h),
      List.length_drop]
    have hlt : j-(L.length-(i+1)) < i := by omega
    simp [List.getD_eq_getElem?_getD, hlt]



private def twoBlockSet (a b g c : ℕ) : Finset ℕ :=
  Finset.Icc (a+1) (a+b) ∪ Finset.Icc (a+b+g+1) (a+b+g+c)

private theorem card_twoBlockSet (a b g c : ℕ) :
    (twoBlockSet a b g c).card = b+c := by
  have hd : Disjoint (Finset.Icc (a+1) (a+b)) (Finset.Icc (a+b+g+1) (a+b+g+c)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  rw [twoBlockSet, Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Icc]
  omega

private theorem two_block_evidence {n k a b g c w : ℕ}
    (hn : n = a+b+g+c+w) (ht : 2 ≤ b+c)
    (he : ((elimOrder k n (List.range' 1 n)).take (b+c)).toFinset = twoBlockSet a b g c) :
    let K := k-1
    let i := K%n
    let j := K%(n-1)
    let y := if j < n-(i+1) then i+1+j else j-(n-(i+1))
    ((a ≤ i ∧ i < a+b) ∨ (a+b+g ≤ i ∧ i < a+b+g+c)) ∧
    ((a ≤ y ∧ y < a+b) ∨ (a+b+g ≤ y ∧ y < a+b+g+c)) ∧
    (K%(n-(b+c-1)) = 0 ∨ K%(n-(b+c-1)) = g ∨
      K%(n-(b+c-1)) = a+w ∨ K%(n-(b+c-1)) = g+(a+w)) := by
  let K := k-1
  let i := K%n
  let j := K%(n-1)
  let L := twoGapStart a b g c w
  have hL : L.length = n := by
    dsimp [L, twoGapStart]
    rw [expand_twoGapWord]
    simp
    omega
  have hLn : L ≠ [] := by
    intro h
    rw [h] at hL
    simp at hL
    omega
  have hmark : ∀ x ∈ (marks k n L).take (b+c), x = true := by
    have hmap : (List.range' 1 n).map (twoChosen a b g c) = L := by
      rw [hn]
      exact mark_two_range _ _ _ _ _
    intro x hx
    rw [← hmap, ← map_marks_general _ (by simp [twoChosen]), ← List.map_take] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [← List.mem_toFinset, he] at hy
    simp only [twoBlockSet, Finset.mem_union, Finset.mem_Icc] at hy
    simpa [twoChosen] using hy
  have ha : n = (n-1)+1 := by omega
  have hbc : b+c=(b+c-1)+1 := by omega
  rw [ha, marks, if_neg hLn, hL, hbc, List.take_succ_cons] at hmark
  have hi : L.getD i false = true := hmark _ List.mem_cons_self
  have htail : ∀ x ∈ (marks k (n-1) (cut L i)).take (b+c-1), x = true :=
    fun x hx => hmark x (List.mem_cons_of_mem _ hx)
  have hil : i < n := Nat.mod_lt _ (by omega)
  have hlen : (cut L i).length = n-1 := by
    simp only [cut, List.length_append, List.length_drop, List.length_take, hL,
      Nat.min_eq_left (by omega : i ≤ n)]
    omega
  have n1 : n-1 = (n-2)+1 := by omega
  have t1 : b+c-1 = (b+c-2)+1 := by omega
  have hcutne : cut L i ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    omega
  have hj : (cut L i).getD j false = true := by
    rw [n1, marks, if_neg hcutne, hlen, t1, List.take_succ_cons] at htail
    exact htail _ List.mem_cons_self
  have hjlt : j < L.length-1 := by
    rw [hL]
    exact Nat.mod_lt _ (by omega)
  rw [getD_cut hjlt, hL] at hj
  refine ⟨two_gap_mark_at hi, two_gap_mark_at hj, ?_⟩
  obtain ⟨tokens, htokens, hc, hper⟩ := two_gap_cut hi
  rw [htokens] at htail hlen
  obtain ⟨gs,hgs,hg⟩ := final_gap_residue (by omega) (by omega) _ hc htail
  rw [hlen, show n-1-(b+c-1-1) = n-(b+c-1) by omega] at hg
  rw [show (k-1) = K by rfl] at hg
  rw [hg]
  exact sum_of_two_gaps (hgs.trans hper.subperm)



private theorem mod_complement {n d a : ℕ} (hd : d ∣ n) (hn : a ≤ n)
    (ha : 0 < a) (had : a < d) : (n-a)%d = d-a := by
  have hh : (((n-a)%d)+a)%d = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hn, Nat.mod_eq_zero_of_dvd hd]
  have hr := Nat.mod_lt (n-a) (by omega : 0 < d)
  by_cases h : (n-a)%d+a < d
  · rw [Nat.mod_eq_of_lt h] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ (n-a)%d+a),
      Nat.mod_eq_of_lt (by omega : (n-a)%d+a-d < d)] at hh
    omega

-- Positions are zero-based. The two blocks are [q-g-3,q-g] and [q+1,2q-3].
private theorem two_block_arithmetic {q g x y u v : ℕ}
    (hq : 8 ≤ q) (hg : q = 2*g+1 ∨ q = 2*g+2)
    (hx : (q-g-3 ≤ x ∧ x ≤ q-g) ∨ (q+1 ≤ x ∧ x ≤ 2*q-3))
    (hy : (q-g-3 ≤ y ∧ y ≤ q-g) ∨ (q+1 ≤ y ∧ y ≤ 2*q-3))
    (hkey : (u = g ∧ v = g) ∨ (u = q-1-g ∧ v = q-2-g))
    (hfirst : x%q = u)
    (hsecond : (y < x ∧ y%(q-1) = (x+v)%(q-1)) ∨
      (x < y ∧ y%(q-1) = (x+v+1)%(q-1))) : False := by
  have hx' : x = u ∨ x = q+u := by
    by_cases h : x < q
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt h] at hfirst)
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x),
        Nat.mod_eq_of_lt (by omega : x-q < q)] at hfirst
      omega
  let d := q-1
  have hd : q = d+1 := by dsimp [d]; omega
  have huv : u+v = d-1 ∨ u+v = d := by dsimp [d]; omega
  have hmarked : 2 ≤ y%d := by
    rcases hy with ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩
    · rw [Nat.mod_eq_of_lt (by dsimp [d]; omega : y < d)]
      omega
    · rw [Nat.mod_eq_sub_mod (by dsimp [d]; omega : d ≤ y),
        Nat.mod_eq_of_lt (by dsimp [d]; omega : y-d < d)]
      dsimp [d]
      omega
  have hmod₁ : (u+v+1)%d ≤ 1 := by
    rcases huv with h | h
    · rw [h, show d-1+1=d by dsimp [d]; omega, Nat.mod_self]
      decide
    · rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp [d]; omega : 1 < d)]
  rcases hx' with hx' | hx'
  · rcases hsecond with ⟨hyx, he⟩ | ⟨hxy, he⟩
    · have hyl : y < d-1 := by dsimp [d]; omega
      change y%d = (x+v)%d at he
      rw [hx', Nat.mod_eq_of_lt (by omega : y < d)] at he
      rcases huv with h | h
      · rw [h, Nat.mod_eq_of_lt (by dsimp [d]; omega : d-1 < d)] at he
        omega
      · rw [h, Nat.mod_self] at he
        have := hmarked
        rw [Nat.mod_eq_of_lt (by omega : y < d)] at this
        omega
    · change y%d = (x+v+1)%d at he
      rw [hx'] at he
      omega
  · rcases hsecond with ⟨hyx, he⟩ | ⟨hxy, he⟩
    · change y%d = (x+v)%d at he
      rw [hx', show q+u+v = d+(u+v+1) by omega, Nat.add_mod_left] at he
      omega
    · change y%d = (x+v+1)%d at he
      rw [hx', show q+u+v+1 = d+(u+v+2) by omega, Nat.add_mod_left] at he
      have hylo : 2 < y-d := by dsimp [d]; omega
      rw [Nat.mod_eq_sub_mod (by dsimp [d]; omega : d ≤ y),
        Nat.mod_eq_of_lt (by dsimp [d]; omega : y-d < d)] at he
      rcases huv with h | h
      · rw [h, show d-1+2=d+1 by dsimp [d]; omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by dsimp [d]; omega : 1 < d)] at he
        omega
      · rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp [d]; omega : 2 < d)] at he
        omega

set_option maxHeartbeats 1000000 in
theorem counting_out_two_block_progression {n q : ℕ} (hq : 8 ≤ q)
    (hn : 2*q-2 ≤ n) (hperiod : q*(q-1) ∣ n-q) : InA119486 n := by
  let g := (q-1)/2
  let a := q-g-3
  let c := q-3
  let w := n-(a+4+g+c)
  let S := twoBlockSet a 4 g c
  have hshape : q = 2*g+1 ∨ q = 2*g+2 := by dsimp [g]; omega
  have hsum : a+4+g+c = 2*q-2 := by dsimp [a,c]; omega
  have htotal : n = a+4+g+c+w := by dsimp [w]; omega
  have hsize : 4+c = q+1 := by dsimp [c]; omega
  refine ⟨by omega, S, ?_, ?_⟩
  · intro x hx
    simp only [S, twoBlockSet, Finset.mem_union, Finset.mem_Icc] at hx
    exact Finset.mem_Icc.mpr (by omega)
  · rintro ⟨k, _, he⟩
    have hcard : S.card = 4+c := card_twoBlockSet _ _ _ _
    rw [hcard] at he
    have ev := two_block_evidence htotal (b := 4) (by omega) he
    let K := k-1
    let x := K%n
    let j := K%(n-1)
    let y := if j < n-(x+1) then x+1+j else j-(n-(x+1))
    obtain ⟨hx, hy, hend⟩ := ev
    change (a ≤ x ∧ x < a+4) ∨ (a+4+g ≤ x ∧ x < a+4+g+c) at hx
    change (a ≤ y ∧ y < a+4) ∨ (a+4+g ≤ y ∧ y < a+4+g+c) at hy
    have hstart : a+4+g=q+1 := by dsimp [a]; omega
    rw [hsum, hstart] at hx hy
    change K%(n-(4+c-1)) = 0 ∨ K%(n-(4+c-1)) = g ∨
      K%(n-(4+c-1)) = a+w ∨ K%(n-(4+c-1)) = g+(a+w) at hend
    rw [show 4+c-1 = q by omega] at hend
    have hqEnd : q ∣ n-q := (dvd_mul_right q (q-1)).trans hperiod
    have hdEnd : q-1 ∣ n-q := (dvd_mul_left (q-1) q).trans hperiod
    have hqn : q ∣ n := by
      have hh := Nat.dvd_add hqEnd (dvd_refl q)
      rwa [Nat.sub_add_cancel (by omega : q ≤ n)] at hh
    have hdn : q-1 ∣ n-1 := by
      simpa only [show n-q+(q-1)=n-1 by omega] using Nat.dvd_add hdEnd (dvd_refl (q-1))
    have first := Nat.mod_mod_of_dvd K hqn
    change x%q = K%q at first
    have firstPos : 0 < x%q ∧ x%q < q-1 := by
      by_cases hlt : x < q
      · rw [Nat.mod_eq_of_lt hlt]
        dsimp [a] at hx
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x),
          Nat.mod_eq_of_lt (by omega : x-q < q)]
        omega
    have hpEnd := Nat.mod_mod_of_dvd K hqEnd
    have hmEnd := Nat.mod_mod_of_dvd K hdEnd
    have hkey : (K%q = g ∧ K%(q-1) = g) ∨
        (K%q = q-1-g ∧ K%(q-1) = q-2-g) := by
      rcases hend with hh | hh | hh | hh
      · rw [hh, Nat.zero_mod, ← first] at hpEnd
        omega
      · rw [hh, Nat.mod_eq_of_lt (by omega : g < q)] at hpEnd
        rw [hh, Nat.mod_eq_of_lt (by omega : g < q-1)] at hmEnd
        exact Or.inl ⟨hpEnd.symm, hmEnd.symm⟩
      · have hw' : a+w = (n-q)-(g+1) := by omega
        rw [hh, hw', mod_complement hqEnd (by omega) (by omega) (by omega)] at hpEnd
        rw [hh, hw', mod_complement hdEnd (by omega) (by omega) (by omega)] at hmEnd
        exact Or.inr ⟨by omega, by omega⟩
      · have hw' : g+(a+w) = n-q-1 := by omega
        rw [hh, hw', mod_complement hqEnd (by omega) (by decide) (by omega),
          ← first] at hpEnd
        omega
    have hj : j < n-1 := Nat.mod_lt _ (by omega)
    have hjrem : j ≡ K%(q-1) [MOD q-1] := by
      change j%(q-1) = (K%(q-1))%(q-1)
      rw [Nat.mod_mod]
      exact Nat.mod_mod_of_dvd K hdn
    have hcalc := hjrem.add_left x
    have hsecond : (y < x ∧ y%(q-1) = (x+K%(q-1))%(q-1)) ∨
        (x < y ∧ y%(q-1) = (x+K%(q-1)+1)%(q-1)) := by
      by_cases h : j < n-(x+1)
      · right
        have hy' : y = x+1+j := if_pos h
        refine ⟨by omega, ?_⟩
        rw [hy', show x+1+j = x+j+1 by omega]
        exact hcalc.add_right 1
      · left
        have hy' : y = j-(n-(x+1)) := if_neg h
        have heq : x+j = y+(n-1) := by
          have hx' : x < n := Nat.mod_lt _ (by omega)
          omega
        refine ⟨by omega, ?_⟩
        change (x+j)%(q-1) = _ at hcalc
        rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdn, Nat.add_zero, Nat.mod_mod] at hcalc
        exact hcalc
    have hx' : (q-g-3 ≤ x ∧ x ≤ q-g) ∨ (q+1 ≤ x ∧ x ≤ 2*q-3) := by
      dsimp [a] at hx
      omega
    have hy' : (q-g-3 ≤ y ∧ y ≤ q-g) ∨ (q+1 ≤ y ∧ y ≤ 2*q-3) := by
      dsimp [a] at hy
      omega
    exact two_block_arithmetic hq hshape hx' hy' hkey first hsecond

theorem counting_out_powers {p b : ℕ} (hp : 8 ≤ p) (hb : 2 ≤ b) :
    InA119486 (p^b) := by
  have hpow : p^2 ≤ p^b := Nat.pow_le_pow_right (by omega) hb
  have hsq : 2*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, b=e+1 := ⟨b-1, by omega⟩
  apply counting_out_two_block_progression hp (by omega)
  have hp1 : 1 ≡ p [MOD p-1] := by
    apply (Nat.modEq_iff_dvd' (by omega)).2
    exact dvd_rfl
  have hm : 1 ≡ p^e [MOD p-1] := by simpa only [one_pow] using hp1.pow e
  have hdiff : p-1 ∣ p^e-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow e p (by omega))).1 hm
  rw [show p^(e+1)-p = p*(p^e-1) by
    rw [pow_succ, Nat.mul_comm (p^e), Nat.mul_sub, Nat.mul_one]]
  exact Nat.mul_dvd_mul_left p hdiff

theorem counting_out_121 : InA119486 121 :=
  counting_out_powers (p := 11) (b := 2) (by decide) (by decide)

theorem counting_out_double_pow_progression {p b : ℕ} (hp : 4 ≤ p) (hb : 2 ≤ b)
    (hperiod : 2*p-1 ∣ p^(b-1)-1) : InA119486 (2*p^b) := by
  have hpow : p^2 ≤ p^b := Nat.pow_le_pow_right (by omega) hb
  have hsq : 2*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, b=e+1 := ⟨b-1, by omega⟩
  rw [Nat.add_sub_cancel] at hperiod
  apply counting_out_two_block_progression (q := 2*p) (by omega) (by omega)
  rw [show 2*p^(e+1)-2*p = (2*p)*(p^e-1) by
    rw [pow_succ, Nat.mul_comm (p^e), ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_one]]
  exact Nat.mul_dvd_mul_left (2*p) hperiod

theorem counting_out_or_double_prime_power {n p : ℕ}
    (hp : p.Prime) (hmin : 11 ≤ p) (hpn : p ∣ n) (hsize : 2*p < n)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    InA119486 n ∨ ∃ b : ℕ, 2 ≤ b ∧ n = 2*p^b := by
  rcases counting_out_or_prime_power_or_double hp (by omega) hpn hsize h3 h5 with
    good | ⟨b, hb, odd | even⟩
  · exact Or.inl good
  · exact Or.inl (odd ▸ counting_out_powers (by omega) hb)
  · exact Or.inr ⟨b, hb, even⟩


private def flagAtLabel (L : List Bool) (x : ℕ) : Bool :=
  if x = 0 then false else L.getD (x-1) false

private theorem map_flagAtLabel (L : List Bool) :
    (List.range' 1 L.length).map (flagAtLabel L) = L := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, flagAtLabel,
    Nat.one_add, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
  exact List.getD_eq_getElem _ _ hj

private def setOfFlags (L : List Bool) : Finset ℕ :=
  ((List.range' 1 L.length).filter (flagAtLabel L)).toFinset

private theorem card_setOfFlags (L : List Bool) :
    (setOfFlags L).card = L.count true := by
  have hnd : (List.range' 1 L.length).Nodup := List.nodup_range' 1 (by decide)
  rw [setOfFlags, List.toFinset_card_of_nodup (hnd.filter (flagAtLabel L))]
  have hc := congrArg (fun xs : List Bool => (xs.filter id).length) (map_flagAtLabel L)
  change ((List.map (flagAtLabel L) (List.range' 1 L.length)).filter id).length =
    (L.filter id).length at hc
  rw [List.filter_map, List.length_map] at hc
  have hid : (fun x : Bool => x == true) = id := by
    funext x
    cases x <;> rfl
  rw [List.count_eq_countP, List.countP_eq_length_filter, hid]
  rw [show id ∘ flagAtLabel L = flagAtLabel L by rfl] at hc
  exact hc

private theorem flagged_play {L : List Bool} {n k : ℕ} (hL : L.length = n)
    (h : ((elimOrder k n (List.range' 1 n)).take (L.count true)).toFinset = setOfFlags L) :
    ∀ x ∈ (marks k n L).take (L.count true), x = true := by
  intro x hx
  have hmap := map_flagAtLabel L
  rw [hL] at hmap
  have heq : (elimOrder k n (List.range' 1 n)).map (flagAtLabel L) = marks k n L := by
    rw [map_marks_general _ (by simp [flagAtLabel]), hmap]
  rw [← heq, ← List.map_take] at hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rw [← List.mem_toFinset, h, setOfFlags, List.mem_toFinset, List.mem_filter] at ha
  exact ha.2

-- Removing a marked token rotates the two ends of the exterior gap together.
private theorem cut_outer_gap {a b i : ℕ} {w : List (Option ℕ)}
    (hi : (List.replicate a false ++ expandGaps w ++ List.replicate b false).getD i false = true) :
    ∃ tokens, cut (List.replicate a false ++ expandGaps w ++ List.replicate b false) i =
      expandGaps tokens ∧ tokens.count none = w.count none-1 ∧
        List.Perm (tokens.filterMap id) ((a+b) :: w.filterMap id) := by
  have ha : a ≤ i := by
    by_contra! hh
    rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using hh),
      List.getD_replicate false hh] at hi
    contradiction
  have hcore : (expandGaps w).getD (i-a) false = true := by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simpa using ha),
      List.length_replicate] at hi
    by_cases hh : i-a < (expandGaps w).length
    · rwa [List.getD_append _ _ _ _ hh] at hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      simp at hi
  obtain ⟨pre, post, hw, hindex⟩ := selected_token w (i-a) hcore
  have hii : i = (List.replicate a false ++ expandGaps pre).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  have ht : List.replicate a false ++ expandGaps w ++ List.replicate b false =
      (List.replicate a false ++ expandGaps pre) ++ true ::
          (expandGaps post ++ List.replicate b false) := by
    rw [hw, expandGaps_append, expandGaps_none]
    simp [List.append_assoc]
  let tokens := post ++ some (a+b) :: pre
  refine ⟨tokens, ?_, ?_, ?_⟩
  · rw [ht, hii, cut_split, expandGaps_append, expandGaps_some,
      List.append_assoc (expandGaps post), ← List.append_assoc (List.replicate b false),
      List.replicate_append_replicate, Nat.add_comm b a]
  · simp [tokens, hw, List.count_append]
    omega
  · change List.Perm ((post ++ some (a+b) :: pre).filterMap id) ((a+b)::w.filterMap id)
    rw [List.filterMap_append, hw, List.filterMap_append]
    change List.Perm (post.filterMap id ++ (a+b) :: pre.filterMap id)
      ((a+b) :: (pre.filterMap id ++ post.filterMap id))
    exact List.perm_append_comm

private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | a::l => subsetSums l ++ (subsetSums l).map (a+·)

private theorem mem_subsetSums_cons {a v : ℕ} {l : List ℕ} :
    v ∈ subsetSums (a::l) ↔ v ∈ subsetSums l ∨ ∃ j ∈ subsetSums l, a+j=v := by
  simp only [subsetSums, List.mem_append, List.mem_map]

private theorem subsetSums_perm {l₁ l₂ : List ℕ} (h : List.Perm l₁ l₂) (v : ℕ) :
    v ∈ subsetSums l₁ ↔ v ∈ subsetSums l₂ := by
  induction h generalizing v with
  | nil => rfl
  | cons a _ ih => simp only [mem_subsetSums_cons, ih]
  | swap a b l =>
    simp only [mem_subsetSums_cons]
    constructor <;> intro h <;>
      rcases h with (hh | ⟨j,hj,he⟩) | ⟨j,hj,he⟩
    · exact Or.inl (Or.inl hh)
    · exact Or.inr ⟨j,Or.inl hj,he⟩
    · rcases hj with hj | ⟨u,hu,he'⟩
      · exact Or.inl (Or.inr ⟨j,hj,he⟩)
      · exact Or.inr ⟨b+u,Or.inr ⟨u,hu,rfl⟩,by omega⟩
    · exact Or.inl (Or.inl hh)
    · exact Or.inr ⟨j,Or.inl hj,he⟩
    · rcases hj with hj | ⟨u,hu,he'⟩
      · exact Or.inl (Or.inr ⟨j,hj,he⟩)
      · exact Or.inr ⟨a+u,Or.inr ⟨u,hu,rfl⟩,by omega⟩
  | trans _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)

private theorem sum_sublist_mem_subsetSums {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) :
    l₁.sum ∈ subsetSums l₂ := by
  induction h with
  | slnil => simp [subsetSums]
  | cons a _ ih => exact mem_subsetSums_cons.mpr (Or.inl ih)
  | cons_cons a _ ih => exact mem_subsetSums_cons.mpr (Or.inr ⟨_,ih,rfl⟩)

private theorem sum_subperm_mem_subsetSums {l₁ l₂ : List ℕ} (h : l₁.Subperm l₂) :
    l₁.sum ∈ subsetSums l₂ := by
  obtain ⟨l,hp,hs⟩ := List.subperm_iff.mp h
  exact (subsetSums_perm hp _).mp (sum_sublist_mem_subsetSums hs)

private def beforeCut (len removed pos : ℕ) : ℕ :=
  if pos < len-(removed+1) then removed+1+pos else pos-(len-(removed+1))

private theorem cut_length {L : List Bool} {i : ℕ} (hi : i < L.length) :
    (cut L i).length = L.length-1 := by
  simp only [cut, List.length_append, List.length_drop, List.length_take,
    Nat.min_eq_left hi.le]
  omega

private theorem marks_first {L : List Bool} {k fuel t : ℕ} (hL : L ≠ [])
    (hf : 0 < fuel) (ht : 0 < t) (h : ∀ x ∈ (marks k fuel L).take t, x = true) :
    let i := (k-1)%L.length
    L.getD i false = true ∧
      ∀ x ∈ (marks k (fuel-1) (cut L i)).take (t-1), x = true := by
  obtain ⟨f,rfl⟩ : ∃ f, fuel=f+1 := ⟨fuel-1, by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, t=b+1 := ⟨t-1, by omega⟩
  rw [marks, if_neg hL, List.take_succ_cons] at h
  exact ⟨h _ List.mem_cons_self, fun _ hx => h _ (List.mem_cons_of_mem _ hx)⟩

private theorem third_offset_geometry {n x j l : ℕ} (hx : x < n) (hj : j < n-1) (hl : l < n-2) :
    let y := beforeCut n x j
    let z := beforeCut n x (beforeCut (n-1) j l)
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (if y < z then
        l = z-y-1-(if y < x ∧ x < z then 1 else 0)
      else
        l = n-3-(y-z-1-(if z < x ∧ x < y then 1 else 0))) := by
  dsimp only [beforeCut]
  split_ifs <;> omega


private def fourWord (r : ℕ) : List (Option ℕ) :=
  List.replicate r none ++ [some (3*r)] ++ List.replicate (r+1) none ++
    [some (3*r)] ++ List.replicate (r+1) none ++ [some (3*r+1)] ++
    List.replicate (r+1) none

private def fourStart (r w : ℕ) : List Bool :=
  List.replicate (2*r) false ++ expandGaps (fourWord r) ++ List.replicate w false

private def fourPosition (r x : ℕ) : Prop :=
  (2*r ≤ x ∧ x < 3*r) ∨ (6*r ≤ x ∧ x ≤ 7*r) ∨
  (10*r+1 ≤ x ∧ x ≤ 11*r+1) ∨ (14*r+3 ≤ x ∧ x ≤ 15*r+3)

private theorem expand_fourWord (r : ℕ) :
    expandGaps (fourWord r) =
      List.replicate r true ++ List.replicate (3*r) false ++
      List.replicate (r+1) true ++ List.replicate (3*r) false ++
      List.replicate (r+1) true ++ List.replicate (3*r+1) false ++
      List.replicate (r+1) true := by
  simp only [fourWord, expandGaps_append, expandGaps_replicate, expandGaps_some,
    show expandGaps [] = [] by rfl, List.append_nil, List.append_assoc]

private theorem four_length (r w : ℕ) : (fourStart r w).length = 15*r+4+w := by
  rw [fourStart, expand_fourWord]
  simp only [List.length_append, List.length_replicate]
  omega

private theorem four_count (r w : ℕ) : (fourStart r w).count true = 4*r+3 := by
  rw [fourStart, expand_fourWord]
  simp [List.count_append, List.count_replicate]
  omega

private theorem getD_run {a i : ℕ} {b : Bool} {L : List Bool} :
    (List.replicate a b ++ L).getD i false =
      if i < a then b else L.getD (i-a) false := by
  by_cases hi : i < a
  · rw [if_pos hi, List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate b hi]
  · rw [if_neg hi, List.getD_append_right _ _ _ _ (by simp; omega),
      List.length_replicate]

private theorem four_position {r w x : ℕ} (h : (fourStart r w).getD x false = true) :
    fourPosition r x := by
  simp only [fourStart, expand_fourWord, List.append_assoc, getD_run] at h
  split_ifs at h <;> simp_all [fourPosition] <;> omega

set_option maxHeartbeats 750000 in
private theorem four_block_evidence {r n w k : ℕ} (hr : 5 ≤ r)
    (hL : (fourStart r w).length = n)
    (he : ((elimOrder k n (List.range' 1 n)).take (4*r+3)).toFinset =
      setOfFlags (fourStart r w)) :
    let q := 4*r+2
    let K := k-1
    let x := K%n
    let j := K%(n-1)
    let l := K%(n-2)
    let y := beforeCut n x j
    let z := beforeCut n x (beforeCut (n-1) j l)
    fourPosition r x ∧ fourPosition r y ∧ fourPosition r z ∧
      x≠y ∧ x≠z ∧ y≠z ∧
      (if y < z then l = z-y-1-(if y < x ∧ x < z then 1 else 0)
        else l = n-3-(y-z-1-(if z < x ∧ x < y then 1 else 0))) ∧
      K%(n-q) ∈ subsetSums [2*r+w,3*r,3*r,3*r+1] := by
  let L := fourStart r w
  let K := k-1
  let x := K%n
  let j := K%(n-1)
  let l := K%(n-2)
  have hs : n = 15*r+4+w := hL.symm.trans (four_length _ _)
  have hx : x < n := Nat.mod_lt _ (by omega)
  have hj : j < n-1 := Nat.mod_lt _ (by omega)
  have hl : l < n-2 := Nat.mod_lt _ (by omega)
  have hn : L ≠ [] := by intro hh; change L.length=n at hL; simp [hh] at hL; omega
  have hplay : ∀ a ∈ (marks k n L).take (4*r+3), a=true := by
    have he' := he
    rw [← four_count r w] at he' ⊢
    exact flagged_play hL he'
  obtain ⟨hfirst, hnext⟩ := marks_first hn (by omega) (by omega) hplay
  change L.length=n at hL
  rw [hL] at hfirst hnext
  change L.getD x false = true at hfirst
  change ∀ a ∈ (marks k (n-1) (cut L x)).take (4*r+3-1), a=true at hnext
  have hcut := cut_length (L := L) (i := x) (by omega)
  rw [hL] at hcut
  have hcutne : cut L x ≠ [] := by intro hh; simp [hh] at hcut; omega
  obtain ⟨hsecond,hnext2⟩ := marks_first hcutne (by omega) (by omega) hnext
  rw [hcut] at hsecond hnext2
  change (cut L x).getD j false = true at hsecond
  change ∀ a ∈ (marks k (n-1-1) (cut (cut L x) j)).take (4*r+3-1-1), a=true at hnext2
  have hc2 := cut_length (L := cut L x) (i := j) (by omega)
  rw [hcut, show n-1-1=n-2 by omega] at hc2
  have hc2ne : cut (cut L x) j ≠ [] := by intro hh; simp [hh] at hc2; omega
  obtain ⟨hthird,_⟩ := marks_first hc2ne (by omega) (by omega) hnext2
  rw [hc2] at hthird
  change (cut (cut L x) j).getD l false = true at hthird
  rw [getD_cut (by omega), hL] at hsecond
  rw [getD_cut (by omega), hcut] at hthird
  have hlback : beforeCut (n-1) j l < L.length-1 := by
    rw [hL]
    dsimp [beforeCut]
    split <;> omega
  change (cut L x).getD (beforeCut (n-1) j l) false = true at hthird
  rw [getD_cut hlback, hL] at hthird
  obtain ⟨hne1,hne2,hne3,hgeom⟩ := third_offset_geometry hx hj hl
  refine ⟨four_position hfirst, four_position hsecond, four_position hthird, hne1,hne2,hne3,
    hgeom, ?_⟩
  obtain ⟨tokens, ht, hcount, hperm⟩ := cut_outer_gap hfirst
  have hcount' : (fourWord r).count none = 4*r+3 := by
    simp [fourWord, List.count_append]
    omega
  rw [hcount'] at hcount
  change cut L x = expandGaps tokens at ht
  rw [ht] at hnext hcut
  obtain ⟨gs, hg, hsum⟩ := final_gap_residue (by omega) (by omega) tokens hcount hnext
  rw [hcut, show n-1-(4*r+3-1-1)=n-(4*r+2) by omega] at hsum
  change (K % (n-(4*r+2))) = gs.sum at hsum
  rw [hsum]
  have hp : (fourWord r).filterMap id = [3*r,3*r,3*r+1] := by
    simp [fourWord, List.filterMap_append]
  rw [hp] at hperm
  exact sum_subperm_mem_subsetSums (hg.trans hperm.subperm)


private theorem mod_at_multiple {x m a : ℕ} (ha : a*m ≤ x) (hb : x-a*m < m) :
    x%m = x-a*m := by
  conv_lhs =>
    rw [show x=(x-a*m)+m*a by rw [Nat.mul_comm m a]; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem four_mod_q {r x : ℕ} (hr : 5 ≤ r) (hx : fourPosition r x) :
    2*r-3 ≤ x%(4*r+2) ∧ x%(4*r+2) ≤ 3*r-1 := by
  rcases hx with h | h | h | h
  · rw [Nat.mod_eq_of_lt (by omega : x < 4*r+2)]
    omega
  · rw [mod_at_multiple (a := 1) (by omega) (by omega)]
    omega
  · rw [mod_at_multiple (a := 2) (by omega) (by omega)]
    omega
  · rw [mod_at_multiple (a := 3) (by omega) (by omega)]
    omega

private theorem four_mod_d_cases {r x : ℕ} (hr : 5 ≤ r) (hx : fourPosition r x) :
    (2*r ≤ x ∧ x < 3*r ∧ x%(4*r)=x) ∨
    (6*r ≤ x ∧ x ≤ 7*r ∧ x%(4*r)=x-4*r) ∨
    (10*r+1 ≤ x ∧ x ≤ 11*r+1 ∧ x%(4*r)=x-8*r) ∨
    (14*r+3 ≤ x ∧ x ≤ 15*r+3 ∧ x%(4*r)=x-12*r) := by
  rcases hx with h | h | h | h
  · exact Or.inl ⟨h.1,h.2,Nat.mod_eq_of_lt (by omega)⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2,by simpa only [Nat.one_mul] using
      (mod_at_multiple (x := x) (m := 4*r) (a := 1) (by omega) (by omega))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2,
      by simpa only [show 2*(4*r)=8*r by omega] using
        (mod_at_multiple (m := 4*r) (a := 2) (by omega) (by omega))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2,
      by simpa only [show 3*(4*r)=12*r by omega] using
        (mod_at_multiple (m := 4*r) (a := 3) (by omega) (by omega))⟩))

private theorem four_mod_d_bounds {r x : ℕ} (hr : 5 ≤ r) (hx : fourPosition r x) :
    2*r ≤ x%(4*r) ∧ x%(4*r) ≤ 3*r+3 := by
  have h := four_mod_d_cases hr hx
  omega

private theorem four_mod_d_ordered {r y z : ℕ} (hr : 5 ≤ r) (hy : fourPosition r y)
    (hz : fourPosition r z) (hlt : y < z) : y%(4*r) ≤ z%(4*r)+r := by
  rcases four_mod_d_cases hr hy with hy' | hy' | hy' | hy' <;>
    rcases four_mod_d_cases hr hz with hz' | hz' | hz' | hz' <;> omega

private theorem four_forward_gap {r x y z : ℕ} (hr : 5 ≤ r)
    (hy : fourPosition r y) (hz : fourPosition r z) (hlt : y < z) :
    let w := z-y-1-(if y < x ∧ x < z then 1 else 0)
    ¬ (2*r-2 ≤ w%(4*r) ∧ w%(4*r) ≤ 2*r+1) := by
  let c := if y < x ∧ x < z then 1 else 0
  let w := z-y-1-c
  have hc : c ≤ 1 := by dsimp [c]; split <;> omega
  have hgeom : w+y+(1+c)=z := by dsimp [w,c]; split <;> omega
  have hy' := four_mod_d_bounds hr hy
  have hz' := four_mod_d_bounds hr hz
  have hou := four_mod_d_ordered hr hy hz hlt
  change ¬ (2*r-2 ≤ w%(4*r) ∧ w%(4*r) ≤ 2*r+1)
  intro hw
  let A := w%(4*r)+y%(4*r)+(1+c)
  have he : A%(4*r)=z%(4*r) := by
    have hg := ((Nat.mod_modEq w (4*r)).add (Nat.mod_modEq y (4*r))).add_right (1+c)
    rwa [hgeom] at hg
  have hA : 4*r-1 ≤ A ∧ A < 8*r := by dsimp [A]; omega
  by_cases small : A < 4*r
  · rw [Nat.mod_eq_of_lt small] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 4*r ≤ A),
      Nat.mod_eq_of_lt (by omega : A-4*r < 4*r)] at he
    dsimp [A] at he
    omega

-- The residue of the complementary final offset.
private theorem mod_gap_complement {M d s : ℕ} (hd : 0 < d) (hM : d ∣ M) (hs : s+1 ≤ M) :
    (M-1-s)%d=d-1-s%d := by
  let u := (M-1-s)%d
  let v := s%d
  have hmod : (u+v+1)%d=0 := by
    have h := ((Nat.mod_modEq (M-1-s) d).add (Nat.mod_modEq s d)).add_right 1
    change (u+v+1)%d = ((M-1-s)+s+1)%d at h
    rwa [show (M-1-s)+s+1=M by omega, Nat.mod_eq_zero_of_dvd hM] at h
  have hu : u < d := Nat.mod_lt _ hd
  have hv : v < d := Nat.mod_lt _ hd
  by_cases h : u+v+1 < d
  · rw [Nat.mod_eq_of_lt h] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ u+v+1),
      Nat.mod_eq_of_lt (by omega : u+v+1-d < d)] at hmod
    change u=d-1-v
    omega

private def fourInnerSum (r s : ℕ) : Prop :=
  s=0 ∨ s=3*r ∨ s=3*r+1 ∨ s=6*r ∨ s=6*r+1 ∨ s=9*r+1

private theorem four_inner_sum {r s : ℕ} (h : s ∈ subsetSums [3*r,3*r,3*r+1]) :
    fourInnerSum r s := by
  simp [subsetSums] at h
  unfold fourInnerSum
  omega

private theorem four_key_band {r u v s : ℕ} (hr : 5 ≤ r)
    (hu : 2*r-3 ≤ u ∧ u ≤ 3*r-1) (hs : fourInnerSum r s)
    (hmode :
      (u=s%(4*r+2) ∧ v=s%(4*r)) ∨
      (u=4*r+2-1-s%(4*r+2) ∧ v=4*r-1-s%(4*r))) :
    2*r-2 ≤ v ∧ v ≤ 2*r+1 := by
  rcases hs with hs | hs | hs | hs | hs | hs
  · simp [hs] at hmode
    omega
  · rw [hs, Nat.mod_eq_of_lt (by omega : 3*r < 4*r+2)] at hmode
    omega
  · rw [hs, Nat.mod_eq_of_lt (by omega : 3*r+1 < 4*r+2)] at hmode
    omega
  · have hq : (6*r)%(4*r+2)=2*r-2 := by
      rw [mod_at_multiple (a := 1) (by omega) (by omega)]
      omega
    have hd : (6*r)%(4*r)=2*r := by
      rw [mod_at_multiple (a := 1) (by omega) (by omega)]
      omega
    rw [hs,hq,hd] at hmode
    omega
  · have hq : (6*r+1)%(4*r+2)=2*r-1 := by
      rw [mod_at_multiple (a := 1) (by omega) (by omega)]
      omega
    have hd : (6*r+1)%(4*r)=2*r+1 := by
      rw [mod_at_multiple (a := 1) (by omega) (by omega)]
      omega
    rw [hs,hq,hd] at hmode
    omega
  · have hq : (9*r+1)%(4*r+2)=r-3 := by
      rw [mod_at_multiple (a := 2) (by omega) (by omega)]
      omega
    rw [hs,hq] at hmode
    omega


private def sevenWord : List (Option ℕ) :=
  [none,some 3,none,none,none,some 3,none,none,none,none]

private def sevenStart (w : ℕ) : List Bool :=
  List.replicate 5 false ++ expandGaps sevenWord ++ List.replicate w false

private abbrev sevenPosition (x : ℕ) : Prop :=
  x=5 ∨ (9 ≤ x ∧ x ≤ 11) ∨ (15 ≤ x ∧ x ≤ 18)

private theorem expand_sevenWord :
    expandGaps sevenWord =
      List.replicate 1 true ++ List.replicate 3 false ++ List.replicate 3 true ++
        List.replicate 3 false ++ List.replicate 4 true := rfl

private theorem seven_position {w x : ℕ} (hx : (sevenStart w).getD x false = true) :
    sevenPosition x := by
  simp only [sevenStart,expand_sevenWord,List.append_assoc,getD_run] at hx
  split_ifs at hx <;> simp_all [sevenPosition] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem seven_residue_table :
    ∀ u : Fin 42, (u.val=0 ∨ u.val=3 ∨ u.val=6 ∨ u.val=35 ∨ u.val=38 ∨ u.val=41) →
      ∀ x y : Fin 19, sevenPosition x.val → sevenPosition y.val → x.val%7=u.val%7 →
      ¬ ((y.val < x.val ∧ y.val%6=(x.val+u.val)%6) ∨
        (x.val < y.val ∧ y.val%6=(x.val+u.val+1)%6)) := by
  decide

theorem counting_out_seven_progression {n : ℕ} (hn : 19 ≤ n) (hmod : n%42=7) : InA119486 n := by
  let w := n-19
  let L := sevenStart w
  let S := setOfFlags L
  have hL : L.length=n := by
    change (sevenStart w).length=n
    rw [sevenStart,expand_sevenWord]
    simp [w]
    omega
  have hC : L.count true=8 := by
    change (sevenStart w).count true=8
    rw [sevenStart,expand_sevenWord]
    simp [List.count_replicate]
  have hS : S.card=8 := (card_setOfFlags L).trans hC
  refine ⟨by omega,S,?_,?_⟩
  · intro x sx
    have hx : x ∈ (List.range' 1 L.length).filter (flagAtLabel L) :=
      List.mem_toFinset.mp sx
    have hi := List.mem_range'_1.mp ((List.mem_filter.mp hx).1)
    exact Finset.mem_Icc.mpr (by omega)
  · rintro ⟨k,_,he⟩
    rw [hS, ← hC] at he
    have hp := flagged_play hL he
    rw [hC] at hp
    let K := k-1
    let x := K%n
    let j := K%(n-1)
    let y := beforeCut n x j
    have hn0 : L ≠ [] := by intro hh; simp [hh] at hL; omega
    obtain ⟨hf,htail⟩ := marks_first hn0 (by omega) (by decide) hp
    rw [hL] at hf htail
    change L.getD x false=true at hf
    have hxl : x < n := Nat.mod_lt _ (by omega)
    have hjl : j < n-1 := Nat.mod_lt _ (by omega)
    have hc := cut_length (L:=L) (i:=x) (by omega)
    rw [hL] at hc
    have hcn : cut L x ≠ [] := by intro hh; simp [hh] at hc; omega
    obtain ⟨hs,_⟩ := marks_first hcn (by omega) (by decide) htail
    rw [hc] at hs
    change (cut L x).getD j false = true at hs
    have hj' : j < L.length-1 := by omega
    rw [getD_cut hj',hL] at hs
    change L.getD y false=true at hs
    have hx := seven_position hf
    have hy := seven_position hs
    obtain ⟨tokens, ht, hct, hperm⟩ := cut_outer_gap hf
    change cut L x = expandGaps tokens at ht
    rw [ht] at htail hc
    have hct' : tokens.count none=7 := hct
    obtain ⟨gs,hsub,hsum⟩ := final_gap_residue (by decide) (by omega) tokens hct' htail
    have hp' : sevenWord.filterMap id=[3,3] := rfl
    rw [hp'] at hperm
    have hend := sum_subperm_mem_subsetSums (hsub.trans hperm.subperm)
    rw [hc] at hsum
    change K%(n-7)=gs.sum at hsum
    rw [← hsum] at hend
    have h42 : 42 ∣ n-7 := by omega
    let u : Fin 42 := ⟨K%42,Nat.mod_lt _ (by decide)⟩
    have hu : u.val=0 ∨ u.val=3 ∨ u.val=6 ∨ u.val=35 ∨ u.val=38 ∨ u.val=41 := by
      change K%42=0 ∨ K%42=3 ∨ K%42=6 ∨ K%42=35 ∨ K%42=38 ∨ K%42=41
      have hkm := Nat.mod_mod_of_dvd K h42
      have hg : (5+w)%42=35 := by
        have hw : 5+w=(n-7)-1-6 := by dsimp [w]; omega
        rw [hw, mod_gap_complement (by decide) h42 (by omega)]
      have hga : (5+w+3)%42=38 := by
        rw [← Nat.mod_add_mod (5+w) 42 3,hg]
      have hgb : (5+w+6)%42=41 := by
        rw [← Nat.mod_add_mod (5+w) 42 6,hg]
      have hf : K%(n-7)=0 ∨ K%(n-7)=3 ∨ K%(n-7)=6 ∨
          K%(n-7)=5+w ∨ K%(n-7)=5+w+3 ∨ K%(n-7)=5+w+6 := by
        simp [subsetSums] at hend
        omega
      rw [← hkm]
      rcases hf with h | h | h | h | h | h <;> rw [h] <;> simp [hg,hga,hgb]
    have h7 : 7 ∣ n := by omega
    have h6 : 6 ∣ n-1 := by omega
    have hx7 : x%7=u.val%7 := by
      change K%n%7=K%42%7
      rw [Nat.mod_mod_of_dvd _ h7,Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 42)]
    have hj6 : j ≡ u.val [MOD 6] := by
      change K%(n-1)%6=K%42%6
      rw [Nat.mod_mod_of_dvd _ h6,Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 42)]
    have hxy : (y < x ∧ y%6=(x+u.val)%6) ∨ (x < y ∧ y%6=(x+u.val+1)%6) := by
      have hbase := hj6.add_left x
      by_cases hh : j < n-(x+1)
      · have hh' : y=x+1+j := if_pos hh
        refine Or.inr ⟨by omega,?_⟩
        rw [hh',show x+1+j=x+j+1 by omega]
        exact hbase.add_right 1
      · have hh' : y=j-(n-(x+1)) := if_neg hh
        refine Or.inl ⟨by omega,?_⟩
        have he' : x+j=y+(n-1) := by omega
        change (x+j)%6 = _ at hbase
        rw [he',Nat.add_mod,Nat.mod_eq_zero_of_dvd h6,Nat.add_zero,Nat.mod_mod] at hbase
        exact hbase
    exact seven_residue_table u hu ⟨x,by unfold sevenPosition at hx; omega⟩
      ⟨y,by unfold sevenPosition at hy; omega⟩ hx hy hx7 hxy

theorem counting_out_powers_seven {b : ℕ} (hb : 2 ≤ b) : InA119486 (7^b) := by
  have hlarge : 49 ≤ (7 : ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) hb
  apply counting_out_seven_progression (by omega)
  obtain ⟨e,rfl⟩ : ∃ e, b=e+1 := ⟨b-1,by omega⟩
  have hmod : 7 ≡ 1 [MOD 6] := by decide
  have hmod' : (7 : ℕ)^e % 6 = 1 := by
    have h := hmod.pow e
    change (7 : ℕ)^e % 6 = (1 : ℕ)^e % 6 at h
    simpa only [one_pow, show (1 : ℕ)%6=1 by decide] using h
  rw [pow_succ,Nat.mul_comm ((7 : ℕ)^e) 7,show 42=7*6 by decide,Nat.mul_mod_mul_left,
    hmod',Nat.mul_one]


set_option maxHeartbeats 750000 in
theorem counting_out_four_block_progression {n r : ℕ} (hr : 5 ≤ r)
    (hn : 15*r+4 ≤ n) (hq : 4*r+2 ∣ n-(4*r+2)) (hd : 4*r ∣ n-(4*r+2)) :
    InA119486 n := by
  let w := n-(15*r+4)
  let L := fourStart r w
  let q := 4*r+2
  let d := 4*r
  let S := setOfFlags L
  have hL : L.length=n := by
    rw [show L=fourStart r w by rfl, four_length]
    dsimp [w]
    omega
  have hN : n=15*r+4+w := by dsimp [w]; omega
  have hcard : S.card=4*r+3 := (card_setOfFlags L).trans (four_count _ _)
  refine ⟨by omega,S,?_,?_⟩
  · intro x sx
    have hx : x ∈ (List.range' 1 L.length).filter (flagAtLabel L) :=
      List.mem_toFinset.mp sx
    have hi := List.mem_range'_1.mp ((List.mem_filter.mp hx).1)
    exact Finset.mem_Icc.mpr (by omega)
  · rintro ⟨k,_,he⟩
    rw [hcard] at he
    obtain ⟨hx,hy,hz,_,_,hyz,hgeo,hend⟩ := four_block_evidence hr hL he
    let K := k-1
    let x := K%n
    let j := K%(n-1)
    let l := K%(n-2)
    let y := beforeCut n x j
    let z := beforeCut n x (beforeCut (n-1) j l)
    change fourPosition r x at hx
    change fourPosition r y at hy
    change fourPosition r z at hz
    change y≠z at hyz
    change (if y < z then l=z-y-1-(if y < x ∧ x < z then 1 else 0)
      else l=n-3-(y-z-1-(if z < x ∧ x < y then 1 else 0))) at hgeo
    change K%(n-q) ∈ subsetSums [2*r+w,3*r,3*r,3*r+1] at hend
    have hqn : q ∣ n := by
      have hq0 : q ∣ n-q := hq
      have ht := Nat.dvd_add hq0 (dvd_refl q)
      rwa [Nat.sub_add_cancel (by dsimp [q]; omega : q ≤ n)] at ht
    have hdn : d ∣ n-2 := by
      have hd0 : d ∣ n-q := hd
      have ht := Nat.dvd_add hd0 (dvd_refl d)
      rwa [show n-q+d=n-2 by dsimp [q,d]; omega] at ht
    have hu := four_mod_q hr hx
    change 2*r-3 ≤ x%q ∧ x%q ≤ 3*r-1 at hu
    dsimp only [x] at hu
    rw [Nat.mod_mod_of_dvd K hqn] at hu
    obtain ⟨s,hs,hsum⟩ : ∃ s, fourInnerSum r s ∧
        (K%(n-q)=s ∨ K%(n-q)=(n-q)-1-s) := by
      rw [mem_subsetSums_cons] at hend
      rcases hend with he | ⟨u,hu,he⟩
      · exact ⟨_,four_inner_sum he,Or.inl rfl⟩
      · have hsmall := four_inner_sum hu
        refine ⟨9*r+1-u,?_,Or.inr ?_⟩
        · unfold fourInnerSum at hsmall ⊢
          omega
        · have hu' : u ≤ 9*r+1 := by unfold fourInnerSum at hsmall; omega
          have hne : n-q = 11*r+2+w := by dsimp [q]; omega
          have hcomplement : (n-q)-1-(9*r+1-u) = 2*r+w+u := by rw [hne]; omega
          exact he.symm.trans hcomplement.symm
    have hmq := Nat.mod_mod_of_dvd K hq
    have hmd := Nat.mod_mod_of_dvd K hd
    have hmode : (K%q=s%q ∧ K%d=s%d) ∨
        (K%q=q-1-s%q ∧ K%d=d-1-s%d) := by
      rcases hsum with hsum | hsum
      · rw [hsum] at hmq hmd
        exact Or.inl ⟨hmq.symm,hmd.symm⟩
      · have hbound : s+1 ≤ n-q := by unfold fourInnerSum at hs; dsimp [q]; omega
        rw [hsum, mod_gap_complement (by omega) hq hbound] at hmq
        rw [hsum, mod_gap_complement (by omega) hd hbound] at hmd
        exact Or.inr ⟨hmq.symm,hmd.symm⟩
    have hv := four_key_band hr hu hs hmode
    have hl : l%d=K%d := Nat.mod_mod_of_dvd K hdn
    rw [← hl] at hv
    by_cases hh : y < z
    · rw [if_pos hh] at hgeo
      exact four_forward_gap (x := x) hr hy hz hh (hgeo ▸ hv)
    · rw [if_neg hh] at hgeo
      let e := y-z-1-(if z < x ∧ x < y then 1 else 0)
      have hlt : z < y := by omega
      have heb : e+1 ≤ n-2 := by
        unfold fourPosition at hy hz
        dsimp [e]
        omega
      change l=n-3-e at hgeo
      rw [hgeo, show n-3-e=(n-2)-1-e by omega,
        mod_gap_complement (by omega) hdn heb] at hv
      change 2*r-2 ≤ 4*r-1-e%(4*r) ∧ 4*r-1-e%(4*r) ≤ 2*r+1 at hv
      have hm : e%(4*r) < 4*r := Nat.mod_lt _ (by omega)
      have hband : 2*r-2 ≤ e%(4*r) ∧ e%(4*r) ≤ 2*r+1 := by omega
      exact four_forward_gap (x := x) hr hz hy hlt hband

theorem counting_out_double_powers {p b : ℕ} (hp : Odd p) (hmin : 11 ≤ p)
    (hb : 2 ≤ b) : InA119486 (2*p^b) := by
  let r := (p-1)/2
  have hp' : p=2*r+1 := by
    obtain ⟨u,hu⟩ := hp
    dsimp [r]
    omega
  have hr : 5 ≤ r := by omega
  have hs : 11*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hmin
  have hpw : p^2 ≤ p^b := Nat.pow_le_pow_right (by omega) hb
  obtain ⟨e,rfl⟩ : ∃ e, b=e+1 := ⟨b-1,by omega⟩
  have hq : 4*r+2=2*p := by omega
  have hd : 4*r=2*(p-1) := by omega
  have hm : 1 ≡ p [MOD p-1] := (Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl
  have hem : 1 ≡ p^e [MOD p-1] := by simpa only [one_pow] using hm.pow e
  have hdv : p-1 ∣ p^e-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow e p (by omega))).1 hem
  have he : 2*p^(e+1)-2*p = (2*p)*(p^e-1) := by
    rw [pow_succ, Nat.mul_comm (p^e), ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_one]
  apply counting_out_four_block_progression (r := r) hr (by omega)
  · rw [hq,he]
    exact dvd_mul_right _ _
  · rw [hq,hd,he, Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_right hdv p)

theorem counting_out_242 : InA119486 242 :=
  counting_out_double_powers (p := 11) (b := 2) (by decide) (by decide) (by decide)

theorem counting_out_double_seven_product_exponent {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    InA119486 (2*7^(a*b)) := by
  have hmin : 11 ≤ (7 : ℕ)^a :=
    le_trans (by decide : 11 ≤ 7^2) (Nat.pow_le_pow_right (by decide) ha)
  rw [pow_mul]
  exact counting_out_double_powers ((by decide : Odd (7 : ℕ)).pow) hmin hb

theorem counting_out_double_seven_one_mod_twelve {b : ℕ} (hb : 2 ≤ b) (hmod : b%12=1) :
    InA119486 (2*7^b) := by
  apply counting_out_double_pow_progression (by decide) hb
  change 13 ∣ (7 : ℕ)^(b-1)-1
  have hp : (7 : ℕ)^12 ≡ 1 [MOD 13] := by decide
  have he : b-1 = 12*(b/12) := by omega
  rw [he,pow_mul]
  have hm : 1 ≡ ((7 : ℕ)^12)^(b/12) [MOD 13] :=
    by simpa only [one_pow] using (hp.pow (b/12)).symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow (b/12) _ (by decide))).mp hm

theorem counting_out_or_seven_residual {n p : ℕ} (hp : p.Prime) (hmin : 7 ≤ p)
    (hpn : p ∣ n) (hsize : 2*p < n) (h3 : ¬3 ∣ n) (h5 : ¬5 ∣ n) :
    InA119486 n ∨ (p=7 ∧
      (∃ b : ℕ, n=2*7^b ∧ b.Prime ∧ b%12≠1)) := by
  rcases counting_out_or_prime_power_or_double hp hmin hpn hsize h3 h5 with
    good | ⟨b,hb,hf⟩
  · exact Or.inl good
  have hcases : p=7 ∨ 11 ≤ p := by
    have hmod := hp.eq_two_or_odd.resolve_left (by omega)
    have h9 : p≠9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
    omega
  rcases hcases with rfl | hp11
  · rcases hf with ho | hd
    · exact Or.inl (ho ▸ counting_out_powers_seven hb)
    · by_cases hprime : b.Prime
      · by_cases he : b%12=1
        · exact Or.inl (hd ▸ counting_out_double_seven_one_mod_twelve hb he)
        · exact Or.inr ⟨rfl,b,hd,hprime,he⟩
      · obtain ⟨a,c,ha,hc,hb'⟩ := (Nat.not_prime_iff_exists_mul_eq hb).1 hprime
        have ha2 : 2 ≤ a := by
          by_contra! hs
          have hs' : a=0 ∨ a=1 := by omega
          rcases hs' with rfl | rfl <;> simp at hb' <;> omega
        have hc2 : 2 ≤ c := by
          by_contra! hs
          have hs' : c=0 ∨ c=1 := by omega
          rcases hs' with rfl | rfl <;> simp at hb' <;> omega
        have hfix : n=2*7^(a*c) := by rw [hb']; exact hd
        exact Or.inl (hfix ▸ counting_out_double_seven_product_exponent ha2 hc2)
  · rcases hf with ho | hd
    · exact Or.inl (ho ▸ counting_out_powers (by omega) hb)
    · have hpMod := hp.eq_two_or_odd.resolve_left (by omega)
      have hOdd : Odd p := ⟨p/2,by omega⟩
      exact Or.inl (hd ▸ counting_out_double_powers hOdd hp11 hb)


-- Markers occupy one place. Some gaps have fixed lengths, and the exterior
-- gap can be replaced by any length in the same residue class.
private abbrev GapWord := List (Option (Option ℕ))

private def decodeGaps (outside : ℕ) (w : GapWord) : List (Option ℕ) :=
  w.map (Option.map (fun g => g.getD outside))

private def tokenSpan (outside : ℕ) : GapWord → ℕ
  | [] => 0
  | none :: w => 1 + tokenSpan outside w
  | some g :: w => g.getD outside + tokenSpan outside w

private theorem decode_span (outside : ℕ) (w : GapWord) :
    (expandGaps (decodeGaps outside w)).length = tokenSpan outside w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    cases u with
    | none => simp only [decodeGaps, List.map_cons, Option.map_none, expandGaps_none,
        List.length_cons, decodeGaps] at ih ⊢
              rw [tokenSpan, Nat.add_comm, ih]
    | some g =>
      change (expandGaps (some (g.getD outside) :: decodeGaps outside w)).length = _
      rw [expandGaps_some, List.length_append, List.length_replicate, ih, tokenSpan]

private theorem decode_count (outside : ℕ) (w : GapWord) :
    (expandGaps (decodeGaps outside w)).count true = w.count none := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    cases u with
    | none =>
      change (expandGaps (none :: decodeGaps outside w)).count true = _
      simp [expandGaps_none, ih]
    | some g =>
      change (expandGaps (some (g.getD outside) :: decodeGaps outside w)).count true = _
      simp [expandGaps_some, List.count_append, List.count_replicate, ih]

private theorem expand_decode_append (outside : ℕ) (a b : GapWord) :
    expandGaps (decodeGaps outside (a++b)) =
      expandGaps (decodeGaps outside a) ++ expandGaps (decodeGaps outside b) := by
  simp only [decodeGaps,List.map_append,expandGaps_append]

private theorem tokenSpan_mod {n b M : ℕ} (h : n≡b [MOD M]) (w : GapWord) :
    tokenSpan n w ≡ tokenSpan b w [MOD M] := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    cases u with
    | none => exact ih.add_left 1
    | some g =>
      cases g with
      | none => exact h.add ih
      | some g => exact ih.add_left g

private theorem selected_decoded {outside : ℕ} (w : GapWord) (i : ℕ)
    (h : (expandGaps (decodeGaps outside w)).getD i false=true) :
    ∃ pre post, w=pre++none::post ∧ i=tokenSpan outside pre := by
  induction w generalizing i with
  | nil => simp [decodeGaps,expandGaps] at h
  | cons u w ih =>
    cases u with
    | none =>
      change (expandGaps (none::decodeGaps outside w)).getD i false=true at h
      cases i with
      | zero => exact ⟨[],w,rfl,rfl⟩
      | succ i =>
        rw [expandGaps_none,List.getD_cons_succ] at h
        obtain ⟨pre,post,he,hi⟩ := ih i h
        exact ⟨none::pre,post,by simp [he],by rw [tokenSpan,←hi,Nat.add_comm]⟩
    | some g =>
      let a := g.getD outside
      change (expandGaps (some a::decodeGaps outside w)).getD i false=true at h
      rw [expandGaps_some] at h
      have hle : a ≤ i := by
        by_contra! hh
        rw [List.getD_append _ _ _ _ (by simpa using hh),List.getD_replicate false hh] at h
        contradiction
      rw [List.getD_append_right _ _ _ _ (by simpa using hle),List.length_replicate] at h
      obtain ⟨pre,post,he,hi⟩ := ih (i-a) h
      refine ⟨some g::pre,post,by simp [he],?_⟩
      change i=a+tokenSpan outside pre
      omega

private def compactPossible (M b key : ℕ) : ℕ → GapWord → Bool
  | 0, _ => true
  | t+1, w =>
    let d := (tokenSpan b w).gcd M
    (List.range w.length).any fun i =>
      (w[i]? == some none) &&
      (tokenSpan b (w.take i)%d == key%d) &&
      compactPossible M b key t (w.drop (i+1)++w.take i)

private theorem compactPossible_of_play {M b out k key : ℕ}
    (hout : out ≡ b [MOD M]) (hk : k-1 ≡ key [MOD M])
    (t fuel : ℕ) (w : GapWord) (hf : t ≤ fuel) (hl : t ≤ tokenSpan out w)
    (play : ∀ x ∈ (marks k fuel (expandGaps (decodeGaps out w))).take t, x=true) :
    compactPossible M b key t w=true := by
  induction t generalizing fuel w with
  | zero => rfl
  | succ t ih =>
    let L := expandGaps (decodeGaps out w)
    have hL : L.length=tokenSpan out w := decode_span out w
    have hne : L≠[] := by intro he; simp [he] at hL; omega
    obtain ⟨hfirst,hrest⟩ := marks_first hne (by omega) (by omega) play
    let i := (k-1)%L.length
    obtain ⟨pre,post,hw,hi⟩ := selected_decoded w i hfirst
    have repr : L = expandGaps (decodeGaps out pre) ++ true :: expandGaps (decodeGaps out post) := by
      change expandGaps (decodeGaps out w) = _
      rw [hw,expand_decode_append]
      rfl
    have hlpre : (expandGaps (decodeGaps out pre)).length=i := (decode_span _ _).trans hi.symm
    have hcut : cut L i = expandGaps (decodeGaps out (post++pre)) := by
      rw [repr,←hlpre,cut_split,expand_decode_append]
    let d := (tokenSpan b w).gcd M
    have hM : d ∣ M := Nat.gcd_dvd_right _ _
    have hdiv : d ∣ L.length := by
      rw [hL]
      exact ((tokenSpan_mod hout w).dvd_iff hM).2 (Nat.gcd_dvd_left _ _)
    have hrem : tokenSpan b pre ≡ key [MOD d] := by
      have hreal := ((Nat.mod_modEq (k-1) L.length).of_dvd hdiv)
      change i ≡ k-1 [MOD d] at hreal
      exact ((tokenSpan_mod hout pre).symm.of_dvd hM).trans
        ((hi ▸ hreal).trans (hk.of_dvd hM))
    have hnext : ∀ x ∈ (marks k (fuel-1) (expandGaps (decodeGaps out (post++pre)))).take t,
        x=true := by
      intro x hx
      rw [←hcut] at hx
      exact hrest x hx
    have hnextLen : t ≤ tokenSpan out (post++pre) := by
      have hh : L.length = (expandGaps (decodeGaps out (post++pre))).length+1 := by
        rw [repr,expand_decode_append]
        simp only [List.length_append,List.length_cons]
        omega
      rw [decode_span out (post++pre)] at hh
      omega
    have hc := ih (fuel-1) (post++pre) (by omega) hnextLen hnext
    rw [compactPossible,List.any_eq_true]
    refine ⟨pre.length,List.mem_range.mpr (by rw [hw]; simp),?_⟩
    change ((w[pre.length]? == some none) &&
      (tokenSpan b (w.take pre.length)%d == key%d) &&
      compactPossible M b key t (w.drop (pre.length+1)++w.take pre.length))=true
    rw [hw]
    simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,
      List.take_left,List.drop_length_add_append,List.drop_succ_cons,List.drop_zero,beq_self_eq_true,
      Bool.true_and, Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr hrem,hc⟩

private theorem from_compact_certificate {M b out n : ℕ} (hM : 0 < M) (hn : 0 < n)
    (w : GapWord) (hL : tokenSpan out w=n) (hout : out≡b [MOD M])
    (checked : ∀ u : Fin M, compactPossible M b u.val (w.count none) w=false) :
    InA119486 n := by
  let L := expandGaps (decodeGaps out w)
  have hl : L.length=n := (decode_span out w).trans hL
  have ht : L.count true=w.count none := decode_count out w
  let S := setOfFlags L
  have hS : S.card=w.count none := (card_setOfFlags L).trans ht
  refine ⟨by omega,S,?_,?_⟩
  · intro x hx
    have him : x ∈ (List.range' 1 L.length).filter (flagAtLabel L) :=
      List.mem_toFinset.mp hx
    have xr := List.mem_range'_1.mp (List.mem_filter.mp him).1
    exact Finset.mem_Icc.mpr (by omega)
  · rintro ⟨k,_,he⟩
    rw [hS,←ht] at he
    have hp := flagged_play hl he
    rw [ht] at hp
    have hsz : w.count none ≤ n := by
      have hh : L.count true ≤ L.length := List.count_le_length
      omega
    let u : Fin M := ⟨(k-1)%M,Nat.mod_lt _ hM⟩
    have hk : k-1≡u.val [MOD M] := (Nat.mod_modEq _ _).symm
    have hc := compactPossible_of_play hout hk (w.count none) n w hsz (hL ▸ hsz) hp
    rw [checked u] at hc
    contradiction


/-! The following small-prime witnesses are from the Fricke–Woeginger
discussion and the KoaOkano/survexman reductions (PRs #111121 and #149412).
Here they are checked using the compressed gap-word certificate. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_three_mod_six {n : ℕ} (hn : 7 ≤ n) (hr : n%6=3) :
    InA119486 n := by
  let w : GapWord := [some (some 2),none,none,some (some 1),none,none,some none]
  apply from_compact_certificate (M := 6) (b := 2) (out := n-7)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-7)%6=2
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_zero_mod_six {n : ℕ} (hn : 7 ≤ n) (hr : n%6=0) :
    InA119486 n := by
  let w : GapWord := [none,some (some 1),none,some (some 1),none,some (some 1),none,some none]
  apply from_compact_certificate (M := 6) (b := 5) (out := n-7)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-7)%6=5
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_five_mod_thirty {n : ℕ} (hn : 25 ≤ n) (hr : n%30=5) :
    InA119486 n := by
  let w : GapWord := [some (some 3),none,some (some 1),none,some (some 3),none,some (some 4),none,none,some (some 8),none,some none]
  apply from_compact_certificate (M := 30) (b := 10) (out := n-25)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-25)%30=10
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_ten_mod_thirty {n : ℕ} (hn : 24 ≤ n) (hr : n%30=10) :
    InA119486 n := by
  let w : GapWord := [some (some 1),none,some (some 6),none,some (some 4),none,none,some (some 5),none,some (some 2),none,some none]
  apply from_compact_certificate (M := 30) (b := 16) (out := n-24)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-24)%30=16
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_twenty_mod_thirty {n : ℕ} (hn : 16 ≤ n) (hr : n%30=20) :
    InA119486 n := by
  let w : GapWord := [none,some (some 1),none,some (some 2),none,some (some 4),none,some (some 1),none,some (some 2),none,some none]
  apply from_compact_certificate (M := 30) (b := 4) (out := n-16)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-16)%30=4
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_twentyfive_mod_thirty {n : ℕ} (hn : 31 ≤ n) (hr : n%30=25) :
    InA119486 n := by
  let w : GapWord := [some (some 3),none,none,some (some 1),none,some (some 2),none,some (some 14),none,some (some 5),none,some none]
  apply from_compact_certificate (M := 30) (b := 24) (out := n-31)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-31)%30=24
    omega
  · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem compact_twentyfive_mod_sixty {n : ℕ} (hn : 11 ≤ n) (hr : n%60=25) :
    InA119486 n := by
  let w : GapWord := [none,none,some (some 1),none,some (some 1),none,none,some (some 3),none,some none]
  apply from_compact_certificate (M := 60) (b := 14) (out := n-11)
    (by decide) (by omega) w
  · simp only [w, tokenSpan, Option.getD_some, Option.getD_none]
    omega
  · change (n-11)%60=14
    omega
  · decide

theorem counting_out_multiple_three {n : ℕ} (hn : 6 < n) (h3 : 3 ∣ n) : InA119486 n := by
  rcases (show n%6=0 ∨ n%6=3 by omega) with h | h
  · exact compact_zero_mod_six (by omega) h
  · exact compact_three_mod_six (by omega) h

theorem counting_out_multiple_five {n : ℕ} (hn : 10 < n) (h5 : 5 ∣ n) : InA119486 n := by
  by_cases h3 : 3 ∣ n
  · exact counting_out_multiple_three (by omega) h3
  have hs : n%30=5 ∨ n%30=10 ∨ n%30=20 ∨ n%30=25 := by omega
  rcases hs with h | h | h | h
  · exact compact_five_mod_thirty (by omega) h
  · exact compact_ten_mod_thirty (by omega) h
  · exact compact_twenty_mod_thirty (by omega) h
  · by_cases h25 : n=25
    · subst n
      exact compact_twentyfive_mod_sixty (by decide) (by decide)
    · exact compact_twentyfive_mod_thirty (by omega) h


-- A second base 7^a can close prime exponents outside 1 modulo 12.
theorem counting_out_double_seven_modulus {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (h : 2*7^a-1 ∣ 7^(b-a)-1) : InA119486 (2*7^b) := by
  let p := (7 : ℕ)^a
  let e := b-a
  have hp : 7 ≤ p := by
    change 7^1 ≤ (7 : ℕ)^a
    exact Nat.pow_le_pow_right (by decide) ha
  have he : 0 < e := by dsimp [e]; omega
  have hpow : p*7^e=7^b := by
    dsimp [p,e]
    rw [←pow_add,Nat.add_sub_of_le hab.le]
  have hpow' : p*7^e-p=p*(7^e-1) := by rw [Nat.mul_sub,Nat.mul_one]
  have nmin : 2*(2*p)-2 ≤ 2*7^b := by
    have hh : 7 ≤ (7:ℕ)^e := by
      change 7^1 ≤ (7:ℕ)^e
      exact Nat.pow_le_pow_right (by decide) he
    have hmul := Nat.mul_le_mul_left p hh
    rw [hpow] at hmul
    omega
  apply counting_out_two_block_progression (q := 2*p) (by omega) nmin
  rw [show 2*7^b-2*p = (2*p)*(7^e-1) by
    rw [←hpow, Nat.mul_assoc, ←Nat.mul_sub, hpow']]
  exact Nat.mul_dvd_mul_left (2*p) h

theorem counting_out_double_seven_three_mod_68 {b : ℕ} (hb : 3 < b)
    (h : b%68=3) : InA119486 (2*7^b) := by
  apply counting_out_double_seven_modulus (a := 3) (by decide) hb
  change 685 ∣ (7:ℕ)^(b-3)-1
  have hp : (7:ℕ)^68 ≡ 1 [MOD 685] := by decide
  have he : b-3=68*(b/68) := by omega
  rw [he,pow_mul]
  have hm : 1 ≡ ((7:ℕ)^68)^(b/68) [MOD 685] :=
    by simpa only [one_pow] using (hp.pow (b/68)).symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow (b/68) _ (by decide))).mp hm

theorem counting_out_double_seven_71 : InA119486 (2*7^71) :=
  counting_out_double_seven_three_mod_68 (by decide) (by decide)

-- Only these seven-power cases remain after incorporating the checked
-- small-prime certificates and the results for the other factors.
theorem counting_out_conjecture_or_seven_residual {n p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hpn : p ∣ n) (hn : 2*p < n) :
    InA119486 n ∨ (p=7 ∧ ∃ b : ℕ, n=2*7^b ∧ b.Prime ∧
      b%12≠1 ∧ (b=3 ∨ b%68≠3)) := by
  by_cases h3 : 3 ∣ n
  · exact Or.inl (counting_out_multiple_three (by
      have := hp.two_le
      obtain ⟨a,ha⟩ := ho
      omega) h3)
  by_cases h5 : 5 ∣ n
  · have hn10 : 10 < n := by
      have := hp.two_le
      obtain ⟨a,ha⟩ := ho
      by_contra! ht
      have hp3 : p=3 := by omega
      exact h3 (hp3 ▸ hpn)
    exact Or.inl (counting_out_multiple_five hn10 h5)
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    obtain ⟨a,ha⟩ := ho
    by_contra! hh
    have hs : p=3 ∨ p=5 := by omega
    rcases hs with rfl | rfl
    · exact h3 hpn
    · exact h5 hpn
  rcases counting_out_or_seven_residual hp hp7 hpn hn h3 h5 with
    done | ⟨hp',b,he,hbp,h12⟩
  · exact Or.inl done
  · by_cases h68 : b%68=3
    · by_cases h3b : 3 < b
      · exact Or.inl (he ▸ counting_out_double_seven_three_mod_68 h3b h68)
      · exact Or.inr ⟨hp',b,he,hbp,h12,Or.inl (by omega)⟩
    · exact Or.inr ⟨hp',b,he,hbp,h12,Or.inr h68⟩


-- A feasible removal from a contiguous block must have one of these ranks.
private def blockRankCandidates (n₀ modulus key : ℕ) : ℕ → List ℕ
  | 0 => [key % 98 - 24]
  | i+1 =>
    let d := (n₀-(i+1)).gcd modulus
    let next := (blockRankCandidates n₀ modulus key i).map fun r => (key+r)%d
    (List.range (50-(i+1))).filter fun r => next.contains (r%d)

private def blockRankBand (n₀ modulus key i : ℕ) : Bool :=
  let d := (n₀-i).gcd modulus
  decide (key%d < 50-i ∨ d ≤ key%d+(50-i))

private def blockRankImpossible (n₀ modulus key : ℕ) : Bool :=
  if ((List.range' 1 49).reverse.all (blockRankBand n₀ modulus key)) then
    (blockRankCandidates n₀ modulus key 49).isEmpty
  else
    true

private theorem blockRankBand_of_step (n₀ modulus key i u v : ℕ)
    (hu : u ≤ 50-i) (hv : v < 50-i)
    (he : (key+u)%((n₀-i).gcd modulus) = v%((n₀-i).gcd modulus)) :
    blockRankBand n₀ modulus key i = true := by
  let d := (n₀-i).gcd modulus
  change decide (key%d < 50-i ∨ d ≤ key%d+(50-i)) = true
  apply decide_eq_true
  by_contra! h
  rw [← Nat.mod_add_mod key d u, Nat.mod_eq_of_lt (by omega : key%d+u < d),
    Nat.mod_eq_of_lt (by omega : v < d)] at he
  omega

private theorem blockRankCandidates_sound {n₀ modulus key : ℕ} {R : ℕ → ℕ}
    (hstart : R 0=key%98-24) (hbound : ∀ i < 50, R i < 50-i)
    (hstep : ∀ i < 49, (key+R i)%((n₀-(i+1)).gcd modulus) =
      (R (i+1))%((n₀-(i+1)).gcd modulus)) :
    ∀ i < 50, R i ∈ blockRankCandidates n₀ modulus key i := by
  intro i hi
  induction i with
  | zero => simp [blockRankCandidates,hstart]
  | succ i ih =>
    have hm := ih (by omega)
    simp only [blockRankCandidates,List.mem_filter,List.mem_range,List.contains_iff_mem,
      List.mem_map]
    exact ⟨hbound _ hi, R i, hm, hstep i (by omega)⟩

private theorem consecutive_fifty_obstruction {n n₀ modulus : ℕ}
    (hn : n%modulus=n₀) (hm : modulus=98*(modulus/98)) (hn0 : 74 ≤ n₀)
    (hm0 : 0 < modulus) (h98 : 98 ∣ n₀)
    (cert : ∀ j : Fin (modulus/98),
      blockRankImpossible n₀ modulus (98*j.val+48) = true ∧
      blockRankImpossible n₀ modulus (98*j.val+49) = true) :
    InA119486 n := by
  have heq := Nat.mod_add_div n modulus
  rw [hn] at heq
  have hnle : n₀ ≤ n := hn ▸ Nat.mod_le _ _
  have h98m : 98 ∣ modulus := ⟨modulus/98,hm⟩
  have h98n : 98 ∣ n := heq ▸ Nat.dvd_add h98 (dvd_mul_of_dvd_left h98m _)
  have h49n : 49 ∣ n-49 := Nat.dvd_sub ((by decide : 49 ∣ 98).trans h98n) dvd_rfl
  refine ⟨by omega, Finset.Icc 25 74, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · rintro ⟨k,_,hh⟩
    have hcard : (Finset.Icc 25 74).card=50 := by decide
    rw [hcard] at hh
    obtain ⟨R,hlo,hhi,hstart,hbound,hstep⟩ :=
      block_ranks (n := n) (start := 24) (size := 50) (k := k) (by decide) (by omega) hh
    let K := k-1
    let u := K%modulus
    change 24 ≤ K%n at hlo
    change K%n < 24+50 at hhi
    change R 0=K%n-24 at hstart
    have hu98 : u%98=K%98 := Nat.mod_mod_of_dvd _ h98m
    have hx98 : (K%n)%98=K%98 := Nat.mod_mod_of_dvd _ h98n
    rw [Nat.mod_eq_of_lt (by omega : K%n < 98)] at hx98
    have hu0 : R 0=u%98-24 := by omega
    have hfin := hstep 48
    change R 49 = (K+R 48)%(n-49) at hfin
    have hsmall := hbound 48 (by decide)
    have hlast : R 49=0 := by have := hbound 49 (by decide); omega
    have hlast49 := congrArg (·%49) hfin
    rw [hlast, Nat.zero_mod, Nat.mod_mod_of_dvd _ h49n, ←Nat.mod_add_mod K 49 (R 48)] at hlast49
    have hkey49 : K%49=0 ∨ K%49=48 := by omega
    have h98to49 : (K%98)%49=K%49 := Nat.mod_mod_of_dvd _ (by decide)
    have hu : u%98=48 ∨ u%98=49 := by omega
    have huLt : u < modulus := Nat.mod_lt _ hm0
    let j : Fin (modulus/98) := ⟨u/98,by omega⟩
    have huDiv := Nat.mod_add_div u 98
    have hcert : blockRankImpossible n₀ modulus u=true := by
      rcases hu with h | h
      · have hu' : u=98*j.val+48 := by dsimp [j]; omega
        rw [hu']
        exact (cert j).1
      · have hu' : u=98*j.val+49 := by dsimp [j]; omega
        rw [hu']
        exact (cert j).2
    have hstep' (i : ℕ) (hi : i < 49) :
        (u+R i)%((n₀-(i+1)).gcd modulus) = R (i+1)%((n₀-(i+1)).gcd modulus) := by
      let d := (n₀-(i+1)).gcd modulus
      have hd : d ∣ modulus := Nat.gcd_dvd_right _ _
      have hdn : d ∣ n-(i+1) := by
        rw [show n-(i+1)=n₀-(i+1)+modulus*(n/modulus) by omega]
        exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hd _)
      have hs := hstep i
      change R (i+1) = (K+R i)%(n-(i+1)) at hs
      rw [hs, Nat.mod_mod_of_dvd _ hdn, ←Nat.mod_add_mod u d (R i),
        show u%d=K%d from Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]
    have hbands : ((List.range' 1 49).reverse.all (blockRankBand n₀ modulus u))=true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_reverse,List.mem_range'_1] at hi
      have hp := hbound (i-1) (by omega)
      have hr := hbound i (by omega)
      have hs := hstep' (i-1) (by omega)
      rw [show i-1+1=i by omega] at hs
      exact blockRankBand_of_step _ _ _ _ _ _ (by omega) hr hs
    have hmem := blockRankCandidates_sound hu0 hbound hstep' 49 (by decide)
    unfold blockRankImpossible at hcert
    rw [if_pos hbands] at hcert
    cases h : blockRankCandidates n₀ modulus u 49 with
    | nil => simp [h] at hmem
    | cons x xs => simp [h] at hcert

set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
private theorem consecutive_fifty_98_table :
    ∀ j : Fin (97020/98),
      blockRankImpossible 98 97020 (98*j.val+48) = true ∧
      blockRankImpossible 98 97020 (98*j.val+49) = true := by
  decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
private theorem consecutive_fifty_686_table :
    ∀ j : Fin (7056/98),
      blockRankImpossible 686 7056 (98*j.val+48) = true ∧
      blockRankImpossible 686 7056 (98*j.val+49) = true := by
  decide

theorem counting_out_98_progression {n : ℕ} (hn : n%97020=98) : InA119486 n :=
  consecutive_fifty_obstruction hn (by decide) (by decide) (by decide) (by decide)
    consecutive_fifty_98_table

theorem counting_out_686_progression {n : ℕ} (hn : n%7056=686) : InA119486 n :=
  consecutive_fifty_obstruction hn (by decide) (by decide) (by decide) (by decide)
    consecutive_fifty_686_table

theorem counting_out_98 : InA119486 98 := counting_out_98_progression (by decide)

theorem counting_out_686 : InA119486 686 := counting_out_686_progression (by decide)


set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
private theorem consecutive_fifty_seven_mod_twelve_table :
    ∀ j : Fin (17640/98),
      blockRankImpossible 6566 17640 (98*j.val+48) = true ∧
      blockRankImpossible 6566 17640 (98*j.val+49) = true := by
  decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
private theorem consecutive_fifty_five_mod_six_table :
    ∀ j : Fin (44688/98),
      blockRankImpossible 33614 44688 (98*j.val+48) = true ∧
      blockRankImpossible 33614 44688 (98*j.val+49) = true := by
  decide

private theorem double_seven_period {b e period modulus : ℕ}
    (he : 2 ≤ e) (hbe : e ≤ b) (hd : period ∣ b-e) (hp : (7:ℕ)^period ≡ 1 [MOD modulus]) :
    (2*7^b)%(98*modulus) = (2*7^e)%(98*modulus) := by
  obtain ⟨t, ht⟩ := hd
  have hscale (c : ℕ) (hc : 2 ≤ c) : 2*7^c=98*7^(c-2) := by
    conv_lhs => rw [show c=2+(c-2) by omega,pow_add,←Nat.mul_assoc]
    rfl
  rw [hscale b (by omega),hscale e he,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  have hexp : b-2=e-2+period*t := by omega
  have hmod : (7:ℕ)^(b-2) ≡ 7^(e-2) [MOD modulus] := by
    rw [hexp,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (Nat.ModEq.refl ((7:ℕ)^(e-2))).mul (hp.pow t)
  exact congrArg (98 * ·) hmod

theorem counting_out_double_seven_seven_mod_twelve {b : ℕ} (hb : 7 ≤ b) (hc : b%12=7) :
    InA119486 (2*7^b) := by
  have hperiod : 12 ∣ b-7 := ⟨b/12,by omega⟩
  have hmod := double_seven_period (e := 7) (modulus := 180)
    (by decide) hb hperiod (by decide)
  have hrem : (2*7^b)%17640=6566 := hmod.trans (by decide)
  exact consecutive_fifty_obstruction hrem (by decide) (by decide) (by decide)
    (by decide) consecutive_fifty_seven_mod_twelve_table

theorem counting_out_double_seven_five_mod_six {b : ℕ} (hb : 5 ≤ b) (hc : b%6=5) :
    InA119486 (2*7^b) := by
  have hperiod : 6 ∣ b-5 := ⟨b/6,by omega⟩
  have hmod := double_seven_period (e := 5) (modulus := 456)
    (by decide) hb hperiod (by decide)
  have hrem : (2*7^b)%44688=33614 := hmod.trans (by decide)
  exact consecutive_fifty_obstruction hrem (by decide) (by decide) (by decide)
    (by decide) consecutive_fifty_five_mod_six_table

theorem counting_out_double_seven_prime {b : ℕ} (hp : b.Prime) :
    InA119486 (2*7^b) := by
  by_cases h2 : b=2
  · subst b
    exact counting_out_98
  by_cases h3 : b=3
  · subst b
    exact counting_out_686
  have hge := hp.two_le
  have hodd : b%2=1 := hp.eq_two_or_odd.resolve_left h2
  have h3d : ¬ 3 ∣ b := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact h3 h.symm
  have hclass : b%6=1 ∨ b%6=5 := by omega
  rcases hclass with h1 | h5
  · have hc : b%12=1 ∨ b%12=7 := by omega
    rcases hc with h | h
    · exact counting_out_double_seven_one_mod_twelve (by omega) h
    · exact counting_out_double_seven_seven_mod_twelve (by omega) h
  · exact counting_out_double_seven_five_mod_six (by omega) h5

theorem counting_out_conjecture : type_of% @OMA.S_oeis_a119486.main := by
  intro n p hp ho hpn hn
  rcases counting_out_conjecture_or_seven_residual hp ho hpn hn with done | ⟨_,b,h,prime,_,_⟩
  · exact done
  · rw [h]
    exact counting_out_double_seven_prime prime


end CountingOut119

theorem OMA.solution : OMA.R_oeis_a119486_R1.H2 := by
  intro n p hp hodd hpn hlt _h3
  exact CountingOut119.counting_out_conjecture n p hp hodd hpn hlt
