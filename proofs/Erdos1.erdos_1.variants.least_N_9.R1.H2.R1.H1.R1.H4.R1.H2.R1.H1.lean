import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
second largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-- Candidates with largest element 155, second largest 143 to 145. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 143 ≤ b → b ≤ 145 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 155, second largest 146 to 147. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 146 ≤ b → b ≤ 147 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  by_cases c1 : b ≤ 145
  · exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1



/-! Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,97,0x4040404040404042004000000000000000000000001010101010101010101010b02)
  | 1,2 => (1,8,97,0x4040404040418040000000000000000000000000000010101010101010108030000000000000000000100818000004040404040404042010000000000000000000000001010101010101010101010b03)
  | 1,3 => (1,16,97,0x40408040000000000000000000000000000000000000000010102030000000000000000000000000000000000000000404080c1000000000000000000004020a0000000000010101010105060000000000000000000000000000000040404040404041c1c00000000000000000004020e010101010101010101020a06000000000000000000010083800000404040404040404201c000000000000000000000001010101010101010101010b04)
  | 1,4 => (1,30,97,0x10103000000000000000000000000000000000000000000004041400000000000000000004020a00000000000000010102030600000000000000000001008380000000000000000040408200000000000000000000000000000000000000000010102090000000000000000000000000000000000000000404080c2800000000000000000004021600000000000000010101030b000000000000000001010105000000000000004040808102c00000000000000000404041800000000000001010102040c000000000000000000010086800000000000004040404103400000000000000000000000000000001010101010101070d0000000000000000000100868000000040404040404081c30000000000000040404040814010101010101010101020a0b0000000000000000000100858000004040404040404042028000000000000000000000001010101010101010101010b05)
  | 1,5 => (1,52,97,0x4042c00000000000000000000000000000000000000000001010d000000000000000000010086800000000000000000408083800000000000000000004021e00000000000000000101020f000000000000000000000000000000000000000000408084000000000000000040404061e0000000000000102020204100000000000000001010101888000000000000000404080c4800000000000000000404042400000000000001010202041300000000000000000101010a000000000000004040408105000000000000000000004022a000000000000000001010215000000000000000000000000000000000000000000404085400000000000000000000000000000000000000010102031600000000000000000001008b8000000000000000404040c5c00000000000000000404042c00000000000000010202031700000000000000010101018b8000000000404040808081858000000000404040404040c2800000000010101020202061500000000000000000101010b000000000000004080808105800000000000000040404062e00000000000101010202051700000000000001010101020b000000000000004040408105c00000000000000000004022e0000000000000101010104160000000000000000000000000000000040000000000041c5400000000000000000004022a0000000000000101010204140000000000000101010102094000404040404080808082c3c000000000000040404040820010000000001010101020a100000000000000000000100878000000000000040404041034000000000000000000000000000000000001010101010506)
  | 1,6 => (7,82,105,0x4048400000000000000000000040242000000000000000000010202220000000000000000000001009180000000000000000000404088c0000000000000000000000000000000000000000000001020224000000000000000001010101918000000000000000408080810900000000000000000040404064a0000000000000001010202042500000000000000000001010113000000000000000000808080c9800000000000004040404040a4a000000000000010102020205260000000000000000000101011300000000000000004040808109400000000000004040404040a4600000000000002020202020524000000000000010101010102928000000000000080808080814980000000000000004040404084c00000000000000020202020427000000000000000101010102140000000000000080808080814a000000000000004040404040a5200000000000000000102020329000000000000000101010102140000000000000000408080810a4000000000000000000040404540000000000000001020202042a000000000000000001010101958000000000000040404080814ac000000000000000404040408540000000000000001010102042b000000000000000000000100958000000000000000000000404a80000000000000000000000000000000000000000000000010129000000000000000000000000000000000000000000000040808a8000000000000000000000402560000000000000000010101032b00000000000000000001010115000000000000000000408080cac000000000000000004040406560000000000010101020202062a000000000001010101010103140000000000004040404080818a400000000000000000404040652000000000000020202020205280000000101010101010101041340408080808080808080808308c0004040404040404040404144800010101010101020202020a2500000000000001010101010292800000000000000000808080c980000000000000000000404044c0000000000000002020202042500000000000000010101010213000000000000000000808080c9800000000000004040404040a4a00000000000001020202020523000000000000000101010102120000000000000000000040808900000000000000000000004024600000000000000010101010421000000000000000000000000000000000000000000000000000000000000000000000000004023e0000000000000000010102031e0000000000000001010101020e00000000404040408080808206400000000000004040404020a320000000000000001010101041b)
  | 1,7 => (41,119,74,0x808080d2c00000001020202044c0000000000808080d3400000001010202044d000000000000808093800000000020202034e000000808080808153400000101020202054e000000000000808093800000001010202044d000000808080808152c00000202020202054c000000808080808153400020202020202064d000000008080808113800000202020202054e0080808080808081d3402020202020202074e808080808080808213800020202020202064d000000808080808152c00000000020202034c000000000000000000000000000000202024b00000000000000805240000020202020205460000000000808080d1c0000000002020203480000000000808080d2400000000000202024900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008053800000000000202024d000000000000808093800000000020202034e0000000000808080d3400000202020202054b000000808080808153000000002020202044d000000808080808153400000000020202034e000000000000808093800000002020202044d000000008080808113800000000020202034e000000808080808153400000002020202044b000000008080808113000000000000002014c000000000000008052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000020148000000000000008052400000000000000000000000000000080809200000000000020202490000000000808080d2400000101020202054800008080808080819180000000101020204470000000000808080d1c0000020202020205460000808080808081918000001010202020548000000000000808092800000000000001014c)
  | 1,8 => (158,159,18,0x2019b)
  | 2,1 => (1,8,105,0x4040404100400000000000404040404040c040000000001020202020202070300000000000000000000018081c0404040404040404040404301000000000000404040404040c0800000002020202020202020803)
  | 2,2 => (1,16,105,0x404040c040000000000000000020404060400000000000000000102020303000000000000000000000000000000000000000040404041014100000000000000004040404080a000000000000020202020305060000000000000000000182010300000000000000404040410141c00000000040404040404080e0e0000010202020202020205090600000000000000000000018083c0404040404040404040404301c00000000000404040404040c0c00000002020202020202020804)
  | 2,3 => (1,32,105,0x4040804000000000000000000040404040000000000000000000202020300000000000000000000000000000000000000000000004040814000000000000000204040a080a0000000000000000020203030600000000000000000000020083800000000000000040404101020000000000000000404040c08100000000000000002020306040900000000000000000001820105000000000000000040410181028000000000000000004040806160000000000000001020202040b000000000000000000030481050000000000004000404101c182c000000000000000404040a08180000000000000002030303040c000000000000000001818201868000000000000040404101414340000000004020004040a0c0e180000000002000000020306070d00000000000000000181830186800000000040404041010181c30000404040404040808080e14140000010201000202020205090b00000000000000000000018085c0000000000040404040404302800000000000404040404040c1000000001000102020202020805)
  | 2,4 => (1,58,97,0x1010600000000000000000002008380000000000000000041408200000000000000004040a061200000000000000000203020a0000000000000000020401050000000000000000410200c2c0000000000000000040c041800000000000000000206020d000000000000000102040186800000000000000001018083800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000000040a161c081e0000000000000003090c031000000000000000020385018880000000000000410141c1048000000000004040a0a0c0a2400000000000202020307051300000000000000000183810a0000000000000000c14240c500000000000000000040c042a00000000000000020509031500000000000002038406020a0000000000004101420301454000000000404040a0a120c2c0000000001030303070c061600000000000180820305028b80000000400000c1018201c5c0000000000040a0c14180a2c00000000000203050709051700000000000101828304028b800000000040c101418181858000002040606080e1a20102800000000010202050b0e061500000000000000000304810b000000000000004101828105800000000000000040a0e062e00000000000003030306041700000000000081018182028b000000000000000000c10085c0000000000000002080c062e00000000000003020207041600000000000001020384020a0000000000000040c1420105400000000000002080a10082a0000000000020205050705140000000001818182830403094040404080c10141418242c3c0400000002040404080c14200000000000000001020503100000000000000000000180878000000000000000004040834000000000000000004040414000000000101020202010606)
  | 2,5 => (8,88,83,0xa023c00000000000001428087c0000000001838505820f800000406080b1013061e0000208080e1020260e3e00000000c1418304014800000000101838587829080000000005090e130421000000000001018220644000000000001424380c8c000000000203048702118000000000000060c0224000000000000a1620064800000001424344048148c0000000003048687821200000000000050a0e0325000000000000a181a064a0000000000000002c049800000000000003840113000000004050708080525000000006060a0a0c0a4c000000000000c101c0c98000000000102868a021280000000c11141919052300000000e182632320a4800000001424344c581494000000000305888a0213000000000070d12150426000000000000e1e24064e000000000001428380ca0000000000284850702140000000000005070a0329000000000060a101408520000000141420242814a0000000028282838502948000000000001050a032a000000000000a121406540000000000000002404ac0000000000000004809580000000000010610032a0000000000000061604560000000000000142808ac000000000284850802150000004070a0f1014062800000000a141a20280a520000000142428344414a80000000284850709829500000000407080c11052b00000060a0e12141c0c5600814141c2028304820a80181018283030507041580002020304070b0e072b0000004061012161c0c54000141c202c3844501ca00000000304850708029480000040707090a0d062900000080e0e1216180c50000101c1c242828301c9a8383840506078a8c8491801050607070c111508240000608080a101a240e4a00000000018203848109400000000000284060193000000000000006080226000000000060c1018084a000000000000c18200c98000000000000020381130000000000000040702250000000000406080a084600000000000000c0c089000000000000000000000000000000000000000000000000000000000120242000000000001824280c780000000000020384818f80000000000000608021f000000000020a0c10083c00000000c10141c2014700000008081028282030e00000000000000202021e)
  | 2,6 => (46,128,84,0x190147000000000000019190248000000000001919190349000000012151919190549000000f1013191919064a0000a0d0e11121919074b5090a0c0f10141919094b00006090c0e101519074c00005090b0c111519074c00507090d11191919084b00004080b0e121919074c0000000090d0f1919054d00000070b0d111919064d000000008090c1019054e000000007090d1119054e00000080c0e111219064d0000000000a0e1019044e000000000000e1219034e000000000000e1919034d00000001919191919054b00000000019191919044c00000000000001919024d00000000000000019014d00000000000000000000000000000000000019014e00000000000000019014d00000000000000000000000000000000000010014e00000000000000f11024d00000000e10111111054b00000000d0e0f1010054c000000000000c0e10034c000000000000c0f12034b00000000c0f191919054980b0f19191919191909460000d1019191919190747000000a191919191906480000000191919191905490000000191919191905490000000000b191919044a00000000000191919034b000000000000d1919034b00000000000001919024c000000000000c1919034c00000000000191919034b000000000000e1919034c00000000000000019014d00000000000000019014d0000000000000000f014e0000000000000090c024e000000000000a0e11034d00000000000000a0d024e00000000000070a0d034e00000000000090b0d034d000000009090a0b0c054b0000000080808090b054c0000000000000080a024d00000000000000009014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019014b0000000000000000000000000000000000000b014c0000000000000070b024b000000000090b0f190449007080b0d11191919084600000080c1012191906470000000090d10111905480000000080c0e121905480000000000a0c101904490000000070b0e1115054900000080c1012141906480000004080d0e101406490000004090b0d1013064900005090a0d0f10140748000000007080b0c0f054a0000000000006090a034c00000000000000407024e)
  | 2,7 => (170,171,21,0x19019b)
  | 3,1 => (1,16,90,0x101020100000000000000008080808000000000000030303030300000000000000c0c0c0c100000000003030404040504000000000040c101014141400000001020303030506060000000000000001018081800000000000101010504070000000000008080818101c0000000303030306060606000000000040c0c0c0c141c000000020403040404060700000101010101010101c1b0103030303030303030a04)
  | 3,2 => (1,32,89,0x40408040000000000000004040404000000000000000303020300000000000000018181020000000000000000c10081400000000000608080a080a000000000202020306050600000000000000000300838000000000000000414082000000000000004041006100000000000000303070309000000000000000202010500000000000000814240c28000000000000060a0c0616000000000000060609030b000000008303030505030500000000414141c1c1c182c0000000404060c0e100c18000003010305060809070c000000000181818384828680000000c0c10101c2418340002060808080810141018000102030303030509080d00000000000002020401868000000000404141424143000000404040a0c12120e14000000000202030606050b00000000000181818182058000000000c0810101014280000000806080808080c110102030303030303030a05)
  | 3,3 => (1,61,90,0x8041000000000000000000401050000000000000000c1008180000000000000203060306000000000000000001c041c000000000000000107020800000000000000008180824000000000000000303020a00000000000000010280828000000000000000409020b00000000000000000180430000000000000000007010d00000000000000014300834000000000000000809020e0000000000000001424083c00000000000007090c030f00000000000101020241040000000000003060a0e041000000000018242c383c143c0000000005070a0a0c051000000000004101c2434144400000000000406070d0412000000000101820303c144800000002040508090f061300000000c0c0c182434185000000003040407090f061400000000c100c101028185400000200020203080d071500000000000182430481050000000000004060b1004150000000000008141830105800000000000303090f041600000000000000c20280c5c000000000000000509021700000000000001834440c5800000000000006090a0317000000000000c1c1c30105c000000000206090e110516000001824303c3c484c1c5000000006090b0c0f1006150000000102424243034185800000004060708090a0616000000000101018202c145c000000010304060b0c061700000040814202830341c58000000000406070a0d0517000000010181c1c2c34185c000104050608080b0d081680c0c141c2020203038285000020404070706080b08150040c1010100c14202c245502030101010306060b0a140000000080c1014202c1848000000010407080b0c060f0000000000410101c20144000000000000102050604100000000000004080c0c103c000000000000020404030d0000000000c0c1010101428000000000001020202040a)
  | 3,4 => (11,99,113,0x4008b0000000000000000000002034085c0000000000000000001018220630000000000000000006070d11041900000000000000028406078a828c8000000000000101420243858186800000000000000040a1018280a3600000000000000030407090e051c00000000000000018202058b028e00000000000000000000c24440c74000000000000000000000e1a043c000000000000000000040a13031e000000000000000000020406018f80000000000000000001420340c7c0000000000000000101a2836083c000000000000000008091419041f00000000000000000283070a021000000000000000000001834440c840000000000000000001224300642000000000000000000000a10022200000000000000000000000680918000000000000000000000034048c00000000000000000000000000000000000000000000000000140124000000000000000000080a0e8191800000000000000000000004c049000000000000000000000000000000000000000000000000000140125000000000000000000000006809300000000000000000002034540c9800000000000000101a2a32380a4a0000000000000008091216190526000000000000000409090b0c02930000000000000003c4c54687c1494000000001a202430363c424410460000000008091016181b1c1e082400000000000405090a8b8c8e03928000000000000203c484c58601898000000000000101e2026282c0c4c00000000000000080a111217052700000000000000010405880b829400000000000000810203c505c18a00000000000000000121a222808520000000000000008090d111605290000000000038505880a0c8e0394000000000000020283450587018a400000000000008101a222c320c54000000000001080a1013161c072a00000000000002848688088b03158000000000014202434404c601cac000000000c10161a22282a3810540000000005070a0c0c0f1116082b0000020303838485058606088515800100c182018202028384c642caa0404080a0a0e141c262c30401a50000000000005080a1112151c072900000000000002040587090c031500000000000000c2028384c6818a800000000000000001014222608560000000000000000080a0c0f042b000000000000000304060a0d029500000000000000000181c283c10ac00000000000000060610141e0a56000000000000000000080a0f032a000000000000000004080c0e021400000000000000000002838440ca4000000000000000000161c22065200000000000000000b0e0e1404280000000000000005870a0b8d02930000000102c40505c6868747c248c00000000101020262c2e323610480000000000000810101415170625000000000000058708088a0b03128000000000000002c2c3844481498000000000000001016161c200a4c000000000000000808080b0d05250000000000000000000283850193000000000000000000408202c109800000000000000000c101820084a00000000000000080a0e0f110523000000000000000004040688021200000000000000000142030401090000000000000000a10161c200a46000000000004080a0c0c0e110721000082838384050606060704058f000000008080c141c2428202024800000000000000004080c0e080a440000000000000000000103030324)
  | 3,5 => (58,145,84,0x242c0244000000000001e222c0345000000000191b1f2404460000014161a1d202c06460000d111415191d2107478090d101316191b200947a0c0f1316181c222c09460000d101214181f2c0747000000a0d0e10171d0648000000a0c0e13191d06480000000080a0f151a05490000000080d11181c054900000090b11181d2c06480000005090e15181d064900000070b13161a1e0649003080e14161a1c1f0848a1014181a1d2c2c2c09460000f1417191e2c2c0747000000f13151c2c2c0648000000c10131a1e2c064900000000f151a2c2c054900000000012171b2c044a0000000000e10181b044b0000000000e14191c044b0000000000c10151a044c00000000b0c11151b054c00000000d11152c2c054b0000000000d11161a044c000000000000f1317034d000000000000f1317034d00000000000000012014e00000000000000000000000000000000000012014d0000000000000000f014e00000000000000010014e0000000000000002c014d000000000002c2c2c034b0000000000000002c014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018014d00000000000000000000000000000000000014014e0000000000000002c014d000000000002c2c2c034b000000000002c2c2c034c000000000002c2c2c034c0000000002c2c2c2c044b00000002c2c2c2c2c054902c2c2c2c2c2c2c2c08460001c2c2c2c2c2c2c0747000001d2c2c2c2c2c0648000001a2c2c2c2c2c064900000002c2c2c2c2c05490000000001a2c2c2c044a00000000015191d2c044b00000000015191d2c044b00000000012161b1f044c00000000000171b1f034c000000011171b2021054b00000000012171c20044c0000000001013181e044d00000000011141c1e044d0000000000011151a034e0000000000012171d034e00000000e12191c20054d0000000001017191d044e00000000e1315181d054e000000f1214181c22064dd101216181e24292c094b0000e12161921252c074c000000f14171e2327064d000000f141b21232c064d000000010141b1f24054e000000012171d2224054e0000f13191e20222c074d000000f151c1e1f22064e000000d14181a1c1f064e00a101416191d2022084dc111316191c1f2324094c0000b0f1317181b1f074e00000000c0f1216180550000000000080d1113045200000000000000a0e0254000000000000000080156)
  | 3,6 => (202,203,22,0x2c019b)
  | 4,1 => (1,32,202,0x1010100000000000000000000000000000000000000000000808080800000000000000000000000000000000000000000202030303000000000000000000000000000000000000000000c0c100c1000000000000000000000000000000000000000000103040305000000000000000000000000000000000000000101014141014000000000000000000000000000000000000040504050605060000000000000000000000000000000000010101418181c181c0000000000000000000000000000000001040606070707070800000000000000000000000000000001414181c1c1c202020200000000000000000000000000000000404040606060809080900000000000000000000000000000000010141014181c241c28000000000000000000000000000000000505050608080a070a00000000000000000000000000000000000041010182424182c000000000000000000000000000000000004040607090a060b00000000000000000000000000000000000141c2024282818280000000000000000000000000000000000010508080b0b060b0000000000000000000000000000000000008081420282c183000000000000000000000000000000000000303070a0a0c060c0000000000000000000000000000000000008080818202c1834000000000000000000000000000000000200020304090c070d000000000000000000000000000000000080c14142830301c300000000000000000000000000000000103040506060a0a080d0000000000000000000000000000004101018181818182c24340000000000000000000000010304050606070507070a0b0c0c00000000000000000000c0c10181c18141c14181c282828382800000000000000000102040505060503040305060606060f0b0000000000000040404101018140c080808081414141c1c442c0000000000000103040504020000000101010407050607110a000000008080c100c000000000000040010101418181818502201020300000000000000000001020202020204040404041805)
  | 4,2 => (1,60,145,0xc041400000000000000000000000000000808040c000000000000000000000000000204060306000000000000000000000000000002838103800000000000000000000000000181c200c200000000000000000000000000a0c0e10081200000000000000000000000004040609040a00000000000000000000000002830485020500000000000000000000000001010202c102c0000000000000000000000000008101606180000000000000000000000000304060a040d0000000000000000000000000003850681868000000000000000000000000001820300c3800000000000000000000000000040e18061e00000000000000000000000003070b0e040f0000000000000000000000000001850601880000000000000000000000000141c3038104000000000000000000000080a181a1e1e0c1e000000000000000000000404080b0e1006100000000000000000000000000284868802088000000000000000000000000141c303810480000000000000000000000000c14182208240000000000000000000000000607090f041300000000000000000000000001040507020a000000000000000000000001420282c4c1450000000000000000000000812101618200c2a0000000000000000020607090b0c0d1308150000000000000004040485860688898a048a0000000000000141c1c2828343434444828540000000000000a0c1012161818181c1c142c0000000000000507070a0b0a0a0d0f130a1600000000000000030304848404068788048b8000000000000080c202018202430344c285c000000000604080c0e0e0e14181c262a182c000000000002020101060407090e0f110b1700000000000000000000030485870809830b80000000000000000080028303c3c484c20580000000000000c1212141a1e20242628142800000000000000000006090b0d0f1010071500000000000000000000820486068788838b00000000000000000000418242c3844441c58000000000000000000000a0e10141c1e0c2e000000000000000000000405080b0f11061700000000000000000000040486880889830b0000000000000000000000008241c3c44145c00000000000000000000000006101c22082e00000000000000000000000608080f12051600000000000000000002030485878888838a0000000000000000000081018242c38401c5400000000000000000006080a1414181c0e2a0000000000000000040505060a0a0a0e08140000000000820202030303030484858686090040c101014101014181818242c343434403c00000406060606040000060a0c1212121c20000101010200000000000004050405060f1080008000000000000001000001018203888780000000000000000000000000c14181c10340000000000000000000004080c0c0c0a0c14000000000000020002020204040403010a06)
  | 4,3 => (7,91,107,0x2e02380000000000000000000405c0874000000000000000007898a818f00000000000000d1114151b051e0000000000014181c242a320c3e0000000181c203c48505470207c000003040708090a0c0d8f048f0000006070a0f0f1215191c091f00000000c10181a20282a30104000000000000202c38444c5c18840000000000048607090a8e831080000000000070a0d1014190622000000000000000121a282e08460000000000000202c445474148c000000000000000488088a02120000000000000000c0f121d04240000000000000161c263a440a46000000000000020283c5c7414900000000000000004868a0e82128000000000000080a0e151d05250000000000000000018282e064c000000000000000003050740c9800000000000005878a8e0e82928000000000000090c14171e05260000000000000161c28303c0a4c0000000002c38485460787c1c94000606880a0b0b8f0f90910511800070b0b0f1215171a1f1f0a240000e0e0c2022242a2e3c3e144a00000000c34404048547480209800000005060788898c8e8f841300000000000040f0e11151d0627000000000000008141c243a0a500000000000000002844748410a0000000000000000507088e82148000000000000000910171d042900000000000001a20323a460a500000000000000283854647414a400000000000000050a0a8e82150000000000000000b14141d042a00000000000000012181c2e08560000000000000002030505c10ac00000000000305080a8e8f83150000000000004090e14161c062b0000000000010182028343a0c560000000182c38405c64748420a8050587880a0b8d0f10921285940010c0d0e1014171d1e22230b2901012161a202426323a3c3e1654c10243040444c5c6468707c30a8000586070809098a8b0c8d85158090c0c0e101011111516180b2b0101a1c1c1c1e202828323a165401c34242c24343c404c585c2caf0302030386040688098a8b8615a03060203070d0f131516190c2a00000081a1e20262c323a4212500000000000000404c54647414a400000000000000098a8c8e021480000000000001315171c1e0528000000000002a2e3838383c0c4c0004c5454545c7064707c80288c00000004098a890a8c0d8e0412000000004080d0e12131718082500000000010121a1e242a2c0e4a0000000000018243840484c18980000000000030506078809831300000000003070d0e1113150725000000000000a0c0e1e20260c4c00000000000000c3438404c1498000000000000000687898a8212800000000000d0e1315171a06230000000000000001a1c2a2e0848000000000000000000054540890000000000000000005898b81918000000000000090b0a151305210000000000e10182024282c0e3c0000000000814203040444c1c7c0000000001020486068789038f8000000020606080c0d0f12081e000000004081012141c1c14103a000000000000c101418241c187c00000000000000800182020290800000000000000000000020123)
  | 4,4 => (49,131,101,0x6a6e0492000000000002e3335373c0548000139619199b1b9d1e1e84a3008c94a0b8c0c4d8e0e8ec291fa3e424a54585a646a7072169001c1d232428292f3234380a49b8c901091929597189b9c85a4805c6c7880909ca8b4ccd4292802a2c363842444c525c62149741417191d202226292c2e0b4b00000000b8e0f1093141583a6000000000000748494a4b8153000000000000465056626e0a96000000000000020262c31044c00000000000000e109316022680000000000000000094a4093400000000000000000000000000000000000000000000000000000000000000000001397012680000000000000000000000000000000000000000000000000000000000000000000252b024d000000000000012949718822580000000000000849cacb4113000000000000003a444c52089a000000000000000002527024d000000000000000000000000000000000000000000000000000000000000000000004c52049a0000000000000000000000000000000000000000000000000000000000000000000098b0093400000000000004a565e620896000000000000022272a2d044c000000000000f9112941682a60000000000008894a8b8c4152c0000000444c52585c64680e93f24252a2a2d2e333737380b460109093141595979a1a1a8523807c7c8890a4a4acc0c8cc292003c3e40424e4e545a5c6214920191c1d202323292a2b2c0a4900b8c0d0f9090931415958525005458586c7c7c8890a4a4292e426262e383a40404a4c561696000000016181c1e212428074c000000000000c8e10129402a6000000000000748894a0ac152c00000000000003a40465008980000000000000191b1f25044d000000000000000000f120126800000000000000000000000000000000000000000000000000000000000000000002124024d00000000000000000000000000000000000000000000000000000000000000000000464a049a00000000000002124282d044b00000000000000e8f9194822600000000000000647084941134000000000000000003e4a049a00000000000000000000000000000000000000000000000000000000000000000000708c0934000000000000000000000000000000000000000000000000000000000000000000010928126800000000000007890a4b8112c0000000000000323c485408980000000000013191f2227054c000000000000e1092949682a5800000007c8890a4b0b8cc1d2783c424850545a62666c6c168c0191c212428292e2f34350a4700a8b8e901193151617998524444c64707c949ca4a8c4cc2d200242c303642444c4e5a5c149311215181d1e2025292b2d0b4900788090a0c8d0e111293852580003438404c505c60788c2534000000000001c262a2e380a9e0000000000000000013150251)
  | 4,5 => (179,180,23,0x4a019b)
  | 5,1 => (1,62,186,0x201030000000000000000000000000000000000000000c10081000000000000000000000000000000000000000040502050000000000000000000000000000000000000001014081800000000000000000000000000000000000006060603060000000000000000000000000000000000010141c1c101c00000000000000000000000000000000050506070805080000000000000000000000000000000000014141c201024000000000000000000000000000000000005060808040a0000000000000000000000000000000001c202428281428000000000000000000000000000000000606080b0b050b00000000000000000000000000000000000181c28301030000000000000000000000000000000000007080a0b040d00000000000000000000000000000001c1c20242c341834000000000000000000000000000000000808090b0d050e0000000000000000000000000000000001c20242834143c00000000000000000000000000000007080a0b0c0f060f0000000000000000000000000000000002024282c301440000000000000000000000000000000090a0b0c0d0d061000000000000000000000000001c202c2c303038383c243c0000000000000000000000000007080a0b0b0d0f1008100000000000000000000000000000000242828303c44184400000000000000000000000000000000030b0d1010051200000000000000000000000000000002c3040404848184800000000000000000000000000000a0c0f0f1112130713000000000000000000000000000242428344040404c20500000000000000000000000000808080b101012121409140000000000000000000000000001c20304048484c4c2054000000000000000000000005070c0f0f11111214140a150000000000000000000002830343c3c3c484c5050502c5000000000000000000001060a0e0f0f0e0f121315150c15000000000000000000008081c282c34383c40444c5030580000000000000000000203080b0b0c0d100e1212150c160000000000000000000000c0c20202830343438444c2c5c0000000000000000000404030707090b0c0d0f12140c170000000000000000c0c0c0c0c182430303440485058385800000000000000000002000102070a0b0c0e1212130c17000000000000000000000000c041c242c3040404850285c00000000000000000001010307080c0f10111314150c16000000000000000000004142834384048484c4c505030500000000000000000000005070c0d0d0f100f1112150b15000000000000000000000141c242c3438343c4044542c5800000000000000000002040807070d0b0c0d1010140c160000000000000000000081018181818242434343450305c00000000000000000204060504050509090a0c0f140d170000000000000080c0c000000080c181c24304c50543c5800000000000003020000000000020305080a0d10130f17000000000000000000000000000000c18242834404c1c5c0000000000000000000000000104070a0b0c1113150916000000000000000000000081c2c2c303044485050502c50000000000000000000000208090b0b0b0d0d1111110b1500000000000000000001c1c2828242c2c3030303044305400000000000007070509080a0b0c0c0c0c0c0d110f0f14000000c0c080c1c20242c2c2c28282430302c3438404c480105060809090b08070709090b090b0b0b0c0d0e0e150f0080c04181820201c10101428182024242424242428544300000004050604010001000006060606060709090a161000010040c040000000000000000000010141c202424503c000000000000000000000000000102060606080909080d0000000000000000000000000000000001818181c1c14280000000000000000000000000000000001040404050509)
  | 5,2 => (7,95,132,0x1901190000000000000000000000000161a021a00000000000000000000000141619031b00000000000000000000010131819041c000000000000000000e1116171a1c061c0000000000000000b0f141515191b071d000000000000006070e101214191a081e0000000000005080b101314161a1b091e000000000000007080d101214181a081f0000000000000080b0e1014161b1b081f00000000007070d0d1318191b1d1e0a1e000000000000008091015161a1e1e081f000000000000000070d1315171c1c072000000000000000000081013151a1a06210000000000000000a0c141517191d07210000000000000000809121417191b072200000000000000000090f1114171a0623000000000000000000b0f12151b1d062300000000000000000000c1013191c052400000000000000000000d10171d1e05240000000000000000b0e151b1b1e2307230000000000000000a0f1316191c1d0724000000000000000000c0f17181c1e06250000000000000000c0e15191c1d2007250000000000000000b0d12181b1d1f07260000000000000000d1316181a1c200726000000000000f111116181b1e1f2409250000000000d0e0f1012141a1b1d1f0a260000000000d0d0e111217191b1c1f0a26000000000000e1113181a1b1d1f2009250000000001216181b1b1d1d2020200a230000000000012151719191a1e1e240924000000000000f11121716171b1d24092500000000000000005141114181d1e0726000000000000004070c15181a1c240826000000000000000060c1215181a24072700000000000000007090f1114161d0728000000000000003060b0e11161a2408280000000000000000006090e151724062900000000000000000080c12181b240629000000000000007090f17191d242608280000000000000000a0e15191b1f240729000000000000000090c1218191e21072a0000000000000070b0f16171d1d25082a0000000000000000a0d141b1d1e24072b0000000000000080b1a1a1a1d1e25082b000000000061417181b1b1c2425260a2a0000000001211161714181c1e24250a2b000000000101212111a1b1c1f21270a2b000000000121514181d1e202427280a2a0000f13151b1e1e1f1f24252728280d280000d0f161b1b1c1d1e20202424250d2900000091618191a1b1b1c1e1f1f200c2a000080a1419171718191d1e2020250d2a000000b101614131418191b1c1d1f0c2b0000b0f131111101515181a1b1c210d2ba0e0d00000013131615191a1c1e230f2ab09000000000000001415171a1a1d0f2b00000000000000000001516171b1d052b000000000000000111214151a1d22072a0000000000010121316191b1f22250928000000000000c0c0c1214181a1b1e09290000000000909090c0d1317171b1b0a2900000000000090a10131417181c1f09280000000000a10121617191a1e20220a260000b0d0f1315181b1b1e202020210d23000080a0c10131418191a1b1b1b1d0d240000000090d1112141615151618190b2500000000c0f10111212111315161a0b250000000090e0d0c0c0d0e111314170b2600000000b070707090c10111214180b260000000000005070c0d0f12151517092500000000000000000080b11131315062600000000000000000000c101012140526000000000000000000d0c0d0f13150625000000000000905080c0e11141619092300000000000000000050a0d121416062400000000000000000010a0c1012130624000000000000000030a0d0d10121707230000000000004090b0d0f1316181c09210000000060b0d10121318191a1b1b0b1e000000000080a0b0f1014141517170a1f0000000060b0b0b0b0e0f111313130b1f0000000080909090b0c0c101010110b1f00000000007070507070a0b0b0c0c0a2100000000000030000020308090b090923000000000000000000000000408090325000000000000000000000000000060127)
  | 5,3 => (53,137,94,0xf4052000000000000003a3b3f0348000000000000d4e4ecf411240000000323334383a3f064900a4bcbcc8dce4f0fd0025224262c2d2e3335383c3e0a498c94a8b4bcc8d0dce4f829240282d2f3135373a3e3f0948acb0c4c8d8f4f501010029180282d2e3238383e3e3f09470090a0a4bcd4dce4f0f0252000000002a3133373d3d06490000000000c0d0e8e8f81524000000000003238383a044a000000000000b8ccd4dc112c000000000000033353b034b0000000000000000c8d809300000000000000303436034c000000000000c0c4dcec112c000000000002e2e3137044c000000000000b0b0bcd411340000000000000002e34024d000000000000000000000000000000000000000000000000000000000000000c8dc0934000000000000000000000000000000000000000000000000000000000000003438024d000000000000cce4ecf0112c0000000000030343638044c000000000000bcc4d0d411340000000000000323238034d0000000000000000c0cc093800000000000002d323a034e000000000000c0d4dce01134000000000002d323334044e0000000000a8c4c8ccd8153800000002e3031333437064d00b0b8b8c0c4ccdce0ec252c02c2c2c2f2f31333436094ca4a4a4a8b4bcc8c8ccdc29300002a2a2d3232333737084b0000b4b4c4c8c8dce8e82126d31323235373a3b3b3b0a4600b8c0c4ccd4d4e0e0e0251c0292c2d313334363638094800000000b4c0c4ccd0d819240000000002e3132333a0549000000000000c0c4c8dc1128000000000002c2d2f34044b00000000000000a8c8dc0d2c0000000000000003134024c00000000000000b0c8c80d30000000000002f303335044b000000000000b0b8c0d011300000000000028292b31044d0000000000000000b0c00934000000000000000000000000000000000000000000000000000000000000002d32024d000000000000000000000000000000000000000000000000000000000000000c0d80934000000000002f353838044b000000000000b4ccd8d8113000000000000292d3334044d00000000000000b8c0d00d340000000000000002e32024e00000000000000a4bcc40d38000000000002d2f3136044d000000000000a8b0b0c81138000000000262a2a3034054e000000009c9cb4c4cce81934028282b2d2f353b3c40094b00949898b0b0c8d8dcf025324242427272e323338390a4c009498a8b4bcccd4dcf0252e62b2d303235373a3f410a4998a0b0bcc4d8dce0f900292402425282b2d3235353b094b0000000094a8b0c0c4c819340000000000027292b2f044f0000000000000094a4a80d4400000000000000000270153)
  | 5,4 => (189,190,23,0x64019b)
  | 6,1 => (6,95,125,0x191902190000000000000000000000d0d0d018d000000000000000000006868686c106c0000000000000000032363636360a3800000000000001a1a1a1b1b1c1c071c000000000000d0d0d0d0d0d0e0e840e800000000060686c6c6c6c6c6c74247800000000032363838383838383c123c000000000001a1c1c1c1c1d1d1d081f0000000000d8d8e8e8e8e8f0f0f048f800000000070747478787878787824780000000000038383c3e3e3e3e3e103e000000000001d1d1d1f20202020082000000000000000e8f0f10101010039080000000000070787c7c84848484208400000000000343a3e404042424410440000000000000001e202020202206230000000000000000f90909090918311800000000000000074808484888818900000000000000003c40404446460c48000000000001e1e1e21232323230823000000000000f8f8f8f91121212041200000000000000808080808c90901c9400000000000404042424246464a104a000000000002121212121212124082600000000010909111111111111284930000000000888c8c8c8c8c8c949424940000000000000464646464646460e4c000000000000024242424242424072600000000012121212121212121204928000000000788c888c8c8c8c8c8c248c000000000001a3e4448484848481048000000000000c0e20232525252508250000000000000068e9090929292839300000000000034486478989898982098000000000001c1c2e364c4c4c4e104e000000000000000141b1f2525270628000000000000000078d0f8f93138314000000000000000038407878849418a40000000000000001e383842444e0c52000000000000f141b1d2225282808280000000000008080c8e911293130414800000000000004458788c90989c1ca800000000000222c3e404a4a4e5010540000000000012171e2023252628082b0000000000f0f0e101012121314049580000000006480808484949ca8a824a800000000000283e42444c5050501056000000000132120222729292929092b0000000109010929414949494948515008888888898a0a0a0a0a0a0a0a034a0042444444464c4c4e52525252521a5201f2121232323232728292929290d2a00f8f91119192121393941414150695007070808c8890909090989898a434af0303a0044464646464646464e541c56000000000242424242424282a2a092a0000000000000121212129294140395800000000000008c8c94949494a41cac0000000004242484c4c4c4c525212540000000002526262626262828280928000000000000012929292929292839480000000000000989890989898981ca4000000000484c4c4a4c4c4c4c4c12500000000242325252525252525250a2601191919191919191919191919106918080808088889090908490907878349000038384040442848482c2c2c2c184a016161d121212121212121415150d2500b8b878787878808080808888a06930000000034343438383c3c404454289800000000018181c1c1e22242626124a00000000000000c0f0f10101010072600000000000000686868707078783930000000000282828303038383c4424940000000001414181e1e20202224124600000000000000b0d0d0f0f1012072400000000000000506068808088983920000000000242c2c384444484864248c000000014181e1e24242c3e3e3e144200a0c0d0f12141b1b1b1e1e1e1b0d1e00505868689098989898d0d0d0a068f802c30383c3c3c4448484c48504c347c018181a1a1a1a1c1c22242426221a400000a0a0a0b0b0c0c0d0e1013100c220000000000004848585860706888412000000000000000000243030342c14980000000000000000000001414140650000000000000000000000000808022a)
  | 6,2 => (54,139,87,0x46460246000000000000868888068e0000000001050911141120000001e9f21a1a2a303240000353c3e4143444607496262747c7c8484888c1292dcf8f8fcfd0d15151c25200001e9fa02222222303a480003e40414445454507497c7e82888a8a8c8c8c1291050d1519191919191825180002122a3a3a3a3a383a380000043464647474706480000008088888c8c8c0c92000000010511111124152400000000020a0a0a40225000000000042424246044b0000000000848486940896000000000105051120113000000001f9fa222a502a6000000000045484b4b044b00000000000000929204980000000000000001180534000000000000023a581268000000000000000000000000000000000000000000000000000000001293009340000000000000002480a700000000000000484a024e00000000008e8e9696089a0000000121212d2d2c152c000000000242424240226000000000047494949044d000000000090929294089a0000000001192121281138000000023232324a502a700000043434749494b064d0000007e7e8c8e8e940c9c0000e4e511191919241d39d1d20a2222223a3a504a6804545454548484a4a084b000000008c8c8c90900a980000000000c8c9191811300000000181819191902a5802e2e30303333333308495c62626868686e7c7c128c0000bcc8c8c8d0fcfc1d1c00000171898991c9c83240000002d2f2f3135350649000000005c5e6464640a920000000000b8c0c0c8112800000000017179798022580000000002f2f2f31044b000000000060606060089800000000b4b4b4c0c01530000000000169698988225800000000000002e30024c00000000000000005e029a00000000000000b0b809340000000000000000000000000000000000000000000000000000000005a62049a0000000000000000c8053800000000000001797812700000000002d2d3033044d000000005c666872720a960000000000c0d0dcdc1130000000000171a9b1b0226800000000032363636044d0000000000606e6e6e089c00000000bcd0d0d0dc1538000001919191a1a1c0326800000313131323235064e00006262626262666c0e9cc8c8c8c8c8c8ccd4dc25359191919999a1b9c9d04a580003333333437383a074c0000646868687072760e98c4ccccd4e4e4e8e904252d91a1b1b1d1d1f23a384a50000323435373a3c43074c00000064666a6a74760c9c0000000000ccd0d8dc1140000000000001a1a1a81a90000000000000032320254)
  | 6,3 => (192,193,23,0x78019b)
  | 7,1 => (53,137,95,0x8e0290000000000000011919200d2000000000000222222238224800000004545454545480649008a8c8c8c8c8c8c909012911111191919191919191829262a2a3a3a3a3a3a3a3a385248047474747474747474709488c8c8c8c8c8c8c8c8c8c148c011d1d1d1d1d1d1d1d1c251c024242424242424242404a4000000004848484848480649000000000092929292920a92000000000001252525281128000000000002424242502258000000000000049494b034b00000000000000009494049800000000000001292d2c0d300000000000025a5a5a582258000000000004a4c4c4c044c00000000000090969898089a00000000000000012d3409340000000000000000000000000000000000000000000000000000000000000009a9a049a0000000000000000000000000000000000000000000000000000000000000004c4c024d00000000000096969696089600000000000131313130113000000000000262626260226800000000000004b4b4d034d00000000000000009298049c000000000000011929340d380000000000023a5a6a6822680000000000048484b4b044e000000000090909090980a9c000000012525252531301934024a4a4a4a4a4a5a5a584a580484848484848484848094c92929292929292929292149800012525252525252524212c0001e9e9e9e9e9e9e9e8424bd3d3d3d3d3d3d3d3d3d0a46007c7c7c7c7c7c7c7c7c128e00ecececf4f4f4f4f4f4252000000001d1d1e9e9e9e832480000000003a3e3e3e3e054900000000000076767c7c0894000000000000e4e4ecfc112c00000000000001c9e2001a580000000000000003a3d024c000000000000007276760698000000000000e8e8e8e8112c000000000001d1d1d1d02260000000000003b3b3b3b044d00000000000000007474049a0000000000000000000000000000000000000000000000000000000000000003939024d0000000000000000000000000000000000000000000000000000000000000001c9d81268000000000003a3a3b3e044b000000000000747474780898000000000000ecececec113400000000000001d9d9e01a680000000000000003c3c024e00000000000000767a7a069c000000000000f0f8f8f81134000000000001e1e9e9e822700000000003d3d3d3d3d054e000000007c7c7c7c7c7c0c9a00f8f8f8f8f8f8f8f8f8252c01f9f9f9f9f9f9f9f9f84a6404040404040404040400a4c007e7e7e7e7e7e7e7e7e1296fcfcfcfcfcfcfcfd0504292602020202020202021210524803e3e40404040404041094b000000007c82828282820c9a000000000000fd090908113c00000000000001f202001a88000000000000000003f0153)
  | 7,2 => (189,190,24,0x86019b)
  | 8,1 => (178,179,24,0x8f019b)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 4 rfl
    (every_append 4 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 8 rfl
    (every_append 8 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 16 rfl
    (every_append 16 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 30 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 30 rfl
    (every_append 30 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 52 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 52 rfl
    (every_append 52 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 82 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 82 rfl
    (every_append 82 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 103 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_1 : Holds (everyFrom (RO 1 6) 103 16 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 119 rfl
    (every_append 119 (every_append 103 (every_zero (RO 1 6)) v_1_6_0.out rfl) v_1_6_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 159 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 159 rfl
    (every_append 159 (every_zero (RO 1 7)) v_1_7_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_1_0
  · exact v_1_1
  · exact v_1_2
  · exact v_1_3
  · exact v_1_4
  · exact v_1_5
  · exact v_1_6
  · exact v_1_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 74 14 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 88 rfl
    (every_append 88 (every_append 74 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 99 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 99 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_2 : Holds (everyFrom (RO 2 5) 122 6 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 128 rfl
    (every_append 128 (every_append 122 (every_append 99 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl) v_2_5_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 171 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 171 rfl
    (every_append 171 (every_zero (RO 2 6)) v_2_6_0.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5
  · exact v_2_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 61 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 61 rfl
    (every_append 61 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 50 49 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 99 rfl
    (every_append 99 (every_append 50 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 80 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 80 46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 126 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 139 6 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 145 rfl
    (every_append 145 (every_append 139 (every_append 126 (every_append 80 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 203 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 203 rfl
    (every_append 203 (every_zero (RO 3 5)) v_3_5_0.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · exact v_3_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 34 26 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 34 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 40 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 63 28 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_append 63 (every_append 40 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 63 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 96 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 124 7 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_append 124 (every_append 96 (every_append 63 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 180 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 180 rfl
    (every_append 180 (every_zero (RO 4 4)) v_4_4_0.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · exact v_4_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 21 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 34 28 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_append 34 (every_append 21 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 33 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 44 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 60 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 79 16 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 95 rfl
    (every_append 95 (every_append 79 (every_append 60 (every_append 44 (every_append 33 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 81 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 81 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 107 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 131 6 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 137 rfl
    (every_append 137 (every_append 131 (every_append 107 (every_append 81 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 190 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 190 rfl
    (every_append 190 (every_zero (RO 5 3)) v_5_3_0.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · exact v_5_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 27 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 42 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 56 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 75 20 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 95 rfl
    (every_append 95 (every_append 75 (every_append 56 (every_append 42 (every_append 27 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 74 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 107 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 132 7 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 139 rfl
    (every_append 139 (every_append 132 (every_append 107 (every_append 74 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 193 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 193 rfl
    (every_append 193 (every_zero (RO 6 2)) v_6_2_0.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · exact v_6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 81 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 81 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 107 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_3 : Holds (everyFrom (RO 7 0) 131 6 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_append 131 (every_append 107 (every_append 81 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 190 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 190 rfl
    (every_append 190 (every_zero (RO 7 1)) v_7_1_0.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · exact v_7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 179 rfl
    (every_append 179 (every_zero (RO 8 0)) v_8_0_0.out rfl)

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_8_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

end St0

namespace N155

def cut : ℕ → ℕ
  | 1 => 158 | 2 => 170 | 3 => 202 | 4 => 179 | 5 => 189 | 6 => 192 | 7 => 189 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 2 | 2 => 25 | 3 => 44 | 4 => 74 | 5 => 100 | 6 => 120 | 7 => 134 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 155 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 2)

theorem comp1 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 2 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 2) (Nat.pow 2 25)

theorem comp2 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44)

theorem comp3 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74)

theorem comp4 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100)

theorem comp5 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 100 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100) (Nat.pow 2 120)

theorem comp6 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 100 from rfl, show cb 6 = 120 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100) (Nat.pow 2 120) (Nat.pow 2 134)

theorem comp7 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 100 from rfl, show cb 6 = 120 from rfl, show cb 7 = 134 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))



set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_131_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_131_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b143_134_131 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b143_134_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_134_131_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_134_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b143_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      exact R5 c b143_134_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b143_134_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_134_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b143_134_c3.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 131 := by omega
        exact b143_134_131 c hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b143_134_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_134_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_135_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b143_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c b143_135_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b143_135_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_135_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b143_135_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_135_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b143_135_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_135_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_136_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b143_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c b143_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b143_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b143_136_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_136_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b143_136_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_136_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b143_136_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b143_136_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_136_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_131_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 122) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_131_c1 : Holds (levelK K4 (Nat.pow 2 122) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b143_137_131 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  ·
    exact R4 c b143_137_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_137_131_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_137_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b143_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b143_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b143_137_c2.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 131 := by omega
        exact b143_137_131 c hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b143_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_137_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b143_137_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_137_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_133_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b143_138_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b143_138_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_138_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b143_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b143_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b143_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b143_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b143_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b143_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b143_138_133 c hst
        ·
          exact R5 c b143_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b143_138_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b143_138_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_138_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_139_c12 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b143_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b143_139_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b143_139_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_139_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b143_139_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b143_139_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_139_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b143_139_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b143_139_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_139_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b143_139_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_139_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b143_139_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_139_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b143_140_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b143_140_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_140_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_140_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b143_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b143_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b143_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b143_140_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b143_140_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_140_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b143_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b143_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_140_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b143_140_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b143_140_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b143_140_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_140_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_139_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b143_141_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b143_141_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_141_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_141_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b143_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b143_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b143_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b143_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b143_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b143_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b143_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b143_141_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_141_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b143_141_139 c hst
        ·
          exact R5 c b143_141_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_141_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b143_142_141_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b143_142_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b143_142_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b143_142_141_c1.out (by omega) (by omega) hf hst

theorem b143_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b143_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b143_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b143_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b143_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b143_142_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b143_142_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_142_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b143_142_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b143_142_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b143_142_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 141 := by omega
          exact b143_142_141 c hst

theorem s143 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 143)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 155 (insert 143 C), ∃ T ⊆ insert 155 (insert 143 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 143 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 134 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b143_134 c hst
      ·
        obtain rfl : a = 135 := by omega
        exact b143_135 c hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        obtain rfl : a = 136 := by omega
        exact b143_136 c hst
      ·
        obtain rfl : a = 137 := by omega
        exact b143_137 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        obtain rfl : a = 138 := by omega
        exact b143_138 c hst
      ·
        obtain rfl : a = 139 := by omega
        exact b143_139 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact b143_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b143_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b143_142 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_134_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_134_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b144_134_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_134_133_c1.out (by omega) (by omega) hf hst

theorem b144_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      exact R5 c b144_134_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b144_134_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_134_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b144_134_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_134_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b144_134_c5.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 133 := by omega
        exact b144_134_133 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_135_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b144_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      exact R5 c b144_135_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b144_135_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_135_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b144_135_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_135_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b144_135_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_135_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_133_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_136_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b144_136_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_136_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_136_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b144_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b144_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b144_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b144_136_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_136_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b144_136_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_136_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        obtain rfl : a = 133 := by omega
        exact b144_136_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b144_136_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_136_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_137_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b144_137_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_137_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_137_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b144_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b144_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b144_137_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_137_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b144_137_c4.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 133 := by omega
        exact b144_137_133 c hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b144_137_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b144_137_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_137_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_133_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_138_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b144_138_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_138_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b144_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b144_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b144_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b144_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b144_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b144_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b144_138_133 c hst
        ·
          exact R5 c b144_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b144_138_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b144_138_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_138_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_139_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b144_139_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_139_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_134_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_134_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b144_139_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b144_139_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_139_134_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_139_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b144_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b144_139_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b144_139_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_139_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b144_139_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b144_139_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_139_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        obtain rfl : a = 133 := by omega
        exact b144_139_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b144_139_134 c hst
        ·
          exact R5 c b144_139_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b144_139_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b144_139_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_139_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_136_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b144_140_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b144_140_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_140_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_140_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b144_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b144_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b144_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b144_140_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b144_140_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_140_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b144_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b144_140_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 136 := by omega
          exact b144_140_136 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b144_140_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b144_140_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_140_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_138_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_138_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b144_141_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b144_141_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_141_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_141_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b144_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b144_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b144_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b144_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b144_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b144_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b144_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b144_141_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 138 := by omega
          exact b144_141_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b144_141_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_141_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_133_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_142_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b144_142_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_142_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_140_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b144_142_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b144_142_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_142_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_142_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b144_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b144_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b144_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b144_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b144_142_c5.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 133 := by omega
          exact b144_142_133 c hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b144_142_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_142_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b144_142_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_142_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b144_142_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_142_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b144_142_140 c hst
        ·
          exact R5 c b144_142_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b144_143_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b144_143_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_143_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_142_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b144_143_142_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b144_143_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b144_143_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b144_143_142_c1.out (by omega) (by omega) hf hst

theorem b144_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b144_143_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b144_143_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b144_143_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b144_143_133 c hst
        ·
          exact R5 c b144_143_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b144_143_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b144_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b144_143_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b144_143_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b144_143_c14.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b144_143_142 c hst

theorem s144 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 144)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 155 (insert 144 C), ∃ T ⊆ insert 155 (insert 144 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 144 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 134 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b144_134 c hst
      ·
        obtain rfl : a = 135 := by omega
        exact b144_135 c hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        obtain rfl : a = 136 := by omega
        exact b144_136 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b144_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact b144_138 c hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        obtain rfl : a = 139 := by omega
        exact b144_139 c hst
      ·
        obtain rfl : a = 140 := by omega
        exact b144_140 c hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        obtain rfl : a = 141 := by omega
        exact b144_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b144_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact b144_143 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_134_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b145_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      exact R5 c b145_134_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b145_134_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_134_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b145_134_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_134_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b145_134_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_134_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c3 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c4 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c5 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_130_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_130_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem b145_135_130 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b145_135_130_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_135_130_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_135_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        exact R5 c b145_135_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b145_135_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_135_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b145_135_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b145_135_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_135_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b145_135_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b145_135_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 130 := by omega
          exact b145_135_130 c hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b145_135_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_135_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b145_135_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_135_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_136_135_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_136_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b145_136_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_136_135_c1.out (by omega) (by omega) hf hst

theorem b145_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b145_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b145_136_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_136_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b145_136_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_136_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b145_136_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b145_136_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 135 := by omega
          exact b145_136_135 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_137_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b145_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b145_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b145_137_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_137_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b145_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_137_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b145_137_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b145_137_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_137_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_135_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_138_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b145_138_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_138_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b145_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b145_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b145_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b145_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b145_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b145_138_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        obtain rfl : a = 135 := by omega
        exact b145_138_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b145_138_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_138_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_139_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b145_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b145_139_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b145_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b145_139_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_139_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b145_139_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b145_139_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_139_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b145_139_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b145_139_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_139_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 115) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_135_c1 : Holds (levelK K4 (Nat.pow 2 115) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_135_c2 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_135_c3 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_140_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    ·
      exact R4 c b145_140_135_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b145_140_135_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R4 c b145_140_135_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b145_140_135_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_140_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b145_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b145_140_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b145_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b145_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b145_140_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_140_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b145_140_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b145_140_135 c hst
        ·
          exact R5 c b145_140_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b145_140_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b145_140_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_140_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_137_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b145_141_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b145_141_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_141_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b145_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b145_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b145_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b145_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b145_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b145_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b145_141_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b145_141_137 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b145_141_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b145_141_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_141_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_135_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_142_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b145_142_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_142_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_139_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b145_142_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b145_142_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_142_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_142_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b145_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b145_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b145_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b145_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b145_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b145_142_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 135 := by omega
          exact b145_142_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b145_142_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_142_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b145_142_c11.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 139 := by omega
          exact b145_142_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b145_142_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_142_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_141_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_141_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b145_143_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b145_143_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_143_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_143_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b145_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b145_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b145_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b145_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b145_143_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b145_143_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b145_143_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b145_143_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_143_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b145_143_141 c hst
        ·
          exact R5 c b145_143_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b145_144_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b145_144_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_144_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_135_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b145_144_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b145_144_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_144_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_c15 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_143_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b145_144_143_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b145_144_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b145_144_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b145_144_143_c1.out (by omega) (by omega) hf hst

theorem b145_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b145_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b145_144_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b145_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b145_144_133 c hst
        ·
          exact R5 c b145_144_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b145_144_135 c hst
        ·
          exact R5 c b145_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b145_144_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_144_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b145_144_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b145_144_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b145_144_c14.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            exact R5 c b145_144_c15.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 143 := by omega
            exact b145_144_143 c hst

theorem s145 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 145)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 155 (insert 145 C), ∃ T ⊆ insert 155 (insert 145 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 145 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 134 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b145_134 c hst
      ·
        obtain rfl : a = 135 := by omega
        exact b145_135 c hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        obtain rfl : a = 136 := by omega
        exact b145_136 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b145_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact b145_138 c hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        obtain rfl : a = 139 := by omega
        exact b145_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b145_140 c hst
        ·
          obtain rfl : a = 141 := by omega
          exact b145_141 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact b145_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b145_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b145_144 c hst


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_134_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b146_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      exact R5 c b146_134_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b146_134_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_134_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b146_134_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_134_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b146_134_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_134_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_135_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b146_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b146_135_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b146_135_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_135_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b146_135_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_135_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b146_135_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_135_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_136_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b146_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b146_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b146_136_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_136_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b146_136_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b146_136_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b146_136_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b146_136_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_136_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c3 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c4 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_134_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_134_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b146_137_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_137_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_137_134_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_135_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b146_137_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_137_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_137_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_136_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_137_136_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b146_137_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_137_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_137_136_c1.out (by omega) (by omega) hf hst

theorem b146_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        exact R5 c b146_137_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b146_137_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_137_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b146_137_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_137_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b146_137_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_137_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b146_137_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_137_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_137_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_137_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b146_137_c11.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 134 := by omega
          exact b146_137_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b146_137_135 c hst
        ·
          obtain rfl : a = 136 := by omega
          exact b146_137_136 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_138_137_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_138_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_138_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_138_137_c1.out (by omega) (by omega) hf hst

theorem b146_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b146_138_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b146_138_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_138_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b146_138_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b146_138_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_138_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b146_138_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b146_138_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_138_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b146_138_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b146_138_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_138_137 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_137_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_139_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_139_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_139_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b146_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b146_139_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b146_139_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_139_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b146_139_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_139_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_139_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b146_139_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b146_139_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_139_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b146_139_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b146_139_137 c hst
        ·
          exact R5 c b146_139_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_134_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_134_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b146_140_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b146_140_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_140_134_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_137_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_140_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b146_140_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_140_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c12 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140_c13 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b146_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b146_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b146_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b146_140_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_140_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_140_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_140_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b146_140_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b146_140_134 c hst
        ·
          exact R5 c b146_140_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b146_140_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_140_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b146_140_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_140_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_136_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b146_141_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b146_141_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_141_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_137_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_141_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b146_141_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_141_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b146_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b146_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b146_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b146_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b146_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b146_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b146_141_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_141_137 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b146_141_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b146_141_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_141_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_137_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_142_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_142_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_142_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_138_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_138_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b146_142_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_142_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_142_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b146_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b146_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b146_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b146_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b146_142_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_142_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b146_142_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_142_137 c hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b146_142_138 c hst
        ·
          exact R5 c b146_142_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b146_142_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_142_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_131_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_131_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b146_143_131 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b146_143_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_143_131_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_143_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_143_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_143_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_140_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_140_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b146_143_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b146_143_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_143_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143_142_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b146_143_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  exact R4 c b146_143_142_c0.out (by omega) (by omega) hf hst

theorem b146_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b146_143_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_143_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b146_143_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_143_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b146_143_c4.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 131 := by omega
          exact b146_143_131 c hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b146_143_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_143_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b146_143_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_143_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b146_143_137 c hst
        ·
          exact R5 c b146_143_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b146_143_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact b146_143_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b146_143_c14.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b146_143_142 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_133_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b146_144_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_144_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_144_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_144_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_144_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_144_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_142_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_142_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b146_144_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b146_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_144_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b146_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b146_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b146_144_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b146_144_133 c hst
        ·
          exact R5 c b146_144_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b146_144_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_144_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b146_144_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_144_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b146_144_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_144_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b146_144_142 c hst
        ·
          exact R5 c b146_144_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_135_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b146_145_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_145_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_145_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b146_145_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b146_145_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_145_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_141_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_141_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b146_145_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b146_145_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_145_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c15 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_c16 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_144_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145_144_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b146_145_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b146_145_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b146_145_144_c1.out (by omega) (by omega) hf hst

theorem b146_145 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b146_145_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_145_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b146_145_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_145_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b146_145_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_145_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b146_145_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            exact R5 c b146_145_c7.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 135 := by omega
            exact b146_145_135 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b146_145_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b146_145_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b146_145_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b146_145_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b146_145_c13.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 141 := by omega
          exact b146_145_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b146_145_c15.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 144 with g | g
          ·
            exact R5 c b146_145_c16.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 144 := by omega
            exact b146_145_144 c hst

theorem s146 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 146)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 155 (insert 146 C), ∃ T ⊆ insert 155 (insert 146 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 146 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 134 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b146_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b146_135 c hst
        ·
          obtain rfl : a = 136 := by omega
          exact b146_136 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b146_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b146_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact b146_139 c hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact b146_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b146_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b146_142 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact b146_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b146_144 c hst
        ·
          obtain rfl : a = 145 := by omega
          exact b146_145 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_134_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b147_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      exact R5 c b147_134_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b147_134_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_134_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b147_134_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_134_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b147_134_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_134_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_135_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b147_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      exact R5 c b147_135_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c b147_135_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_135_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b147_135_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_135_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b147_135_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_135_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_136_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b147_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b147_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b147_136_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_136_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b147_136_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_136_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b147_136_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b147_136_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_136_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_137_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b147_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b147_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b147_137_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_137_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b147_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_137_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b147_137_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b147_137_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_137_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b147_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b147_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b147_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b147_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b147_138_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b147_138_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b147_138_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_138_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c3 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c4 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_134_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_134_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b147_139_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b147_139_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_139_134_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_135_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_135_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b147_139_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b147_139_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_139_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_136_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b147_139_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b147_139_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_139_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_137_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b147_139_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b147_139_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_139_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_138_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_139_138_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b147_139_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b147_139_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_139_138_c1.out (by omega) (by omega) hf hst

theorem b147_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b147_139_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b147_139_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b147_139_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b147_139_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b147_139_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b147_139_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_139_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b147_139_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact b147_139_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b147_139_136 c hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            obtain rfl : a = 137 := by omega
            exact b147_139_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact b147_139_138 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_140_139_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_140_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b147_140_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_140_139_c1.out (by omega) (by omega) hf hst

theorem b147_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b147_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b147_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b147_140_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b147_140_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_140_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b147_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b147_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_140_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b147_140_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b147_140_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 139 := by omega
          exact b147_140_139 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_139_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_141_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b147_141_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_141_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b147_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b147_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b147_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b147_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b147_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b147_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b147_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b147_141_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b147_141_139 c hst
        ·
          exact R5 c b147_141_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b147_142_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b147_142_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_142_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_139_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_142_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b147_142_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_142_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_142_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b147_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b147_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b147_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b147_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b147_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b147_142_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_142_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b147_142_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b147_142_137 c hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b147_142_c11.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 139 := by omega
          exact b147_142_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b147_142_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_142_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 122) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_139_c1 : Holds (levelK K4 (Nat.pow 2 122) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_139_c2 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_143_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  ·
    exact R4 c b147_143_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R4 c b147_143_139_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b147_143_139_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_143_c12 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b147_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b147_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b147_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b147_143_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b147_143_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_143_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b147_143_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b147_143_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_143_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b147_143_139 c hst
        ·
          exact R5 c b147_143_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b147_143_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_143_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_133_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_133_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b147_144_133 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b147_144_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_144_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_139_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_144_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b147_144_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_144_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_141_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_141_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b147_144_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b147_144_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_144_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_144_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b147_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b147_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b147_144_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b147_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact b147_144_133 c hst
        ·
          exact R5 c b147_144_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b147_144_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b147_144_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 139 := by omega
          exact b147_144_139 c hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b147_144_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 141 := by omega
          exact b147_144_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b147_144_c14.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_144_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_139_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_145_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b147_145_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_145_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_142_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b147_145_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b147_145_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_145_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_143_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_143_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b147_145_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b147_145_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_145_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_144_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_145_144_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b147_145_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b147_145_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_145_144_c1.out (by omega) (by omega) hf hst

theorem b147_145 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b147_145_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_145_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b147_145_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_145_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b147_145_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_145_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b147_145_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_145_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b147_145_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_145_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b147_145_139 c hst
        ·
          exact R5 c b147_145_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b147_145_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b147_145_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b147_145_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b147_145_144 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_137_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_137_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b147_146_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b147_146_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_146_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_139_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_139_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b147_146_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b147_146_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_146_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_142_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b147_146_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b147_146_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_146_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c16 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_c17 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_145_c0 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b147_146_145_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b147_146_145 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 100 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b147_146_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b147_146_145_c1.out (by omega) (by omega) hf hst

theorem b147_146 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b147_146_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_146_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b147_146_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_146_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b147_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b147_146_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b147_146_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            exact R5 c b147_146_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b147_146_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b147_146_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b147_146_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b147_146_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b147_146_139 c hst
          ·
            exact R5 c b147_146_c13.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b147_146_c14.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b147_146_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b147_146_c16.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            exact R5 c b147_146_c17.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 145 := by omega
            exact b147_146_145 c hst

theorem s147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 155 (insert 147 C), ∃ T ⊆ insert 155 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 147 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 134 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b147_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b147_135 c hst
        ·
          obtain rfl : a = 136 := by omega
          exact b147_136 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b147_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b147_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact b147_139 c hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact b147_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b147_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b147_142 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b147_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b147_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b147_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact b147_146 c hst


end N155

end OMA.SumDistinct9

theorem erdos1Case1Proof : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N155.s143 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
    · exact OMA.SumDistinct9.N155.s144 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
    · exact OMA.SumDistinct9.N155.s145 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)


theorem erdos1Case2Proof : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N155.s146 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
    · exact OMA.SumDistinct9.N155.s147 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)


theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.main erdos1Case1Proof erdos1Case2Proof
